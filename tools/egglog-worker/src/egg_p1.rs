use std::collections::BTreeSet;
use std::time::Instant;

use egglog::ast::Literal;
use egglog::proof::{Justification, ProofId, ProofStore};
use egglog::{CommandOutput, EGraph, Term, TermDag, TermId};

use crate::protocol::{
    Budgets, EggP1Request, Expr, Hypothesis, ProducerStats, ProofGoal, Response,
};

/// Emits ONLY the self-contained Lean 4.35 helper lemmas actually referenced by `body`.
/// Keeps kernel proof-node counts tiny for Noble's bounded `MC1_NODE_LIMIT` exporter.
pub fn emit_needed_datalog_helpers(body: &str) -> String {
    let mut out = String::new();
    let need_to_int = body.contains("bv64_toInt_ofInt_eq")
        || body.contains("bv64_range_of_le")
        || body.contains("bv64_le_lo_of_range")
        || body.contains("bv64_le_hi_of_range")
        || body.contains("bv64_eq_of_singleton_range");
    if need_to_int {
        out.push_str(
            "private theorem bv64_toInt_ofInt_eq (k : Int) \
(hlo : -((2 ^ 64 : Nat) / 2 : Int) ≤ k) (hhi : k < ((2 ^ 64 : Nat) / 2 : Int)) : \
BitVec.toInt (BitVec.ofInt 64 k) = k :=\n  \
Eq.trans (@BitVec.toInt_ofInt 64 k) (Int.bmod_eq_of_le hlo hhi)\n\n",
        );
    }
    if body.contains("bv64_range_weaken") {
        out.push_str(
            "private theorem bv64_range_weaken (a : BitVec 64) (lo1 hi1 lo2 hi2 : Int) \
(ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) : \
lo2 ≤ a.toInt ∧ a.toInt ≤ hi2 :=\n  \
⟨Int.le_trans hlo ha.1, Int.le_trans ha.2 hhi⟩\n\n",
        );
    }
    if body.contains("bv64_range_of_le") {
        out.push_str(
            "private theorem bv64_range_of_le (a : BitVec 64) (lo hi : Int) \
(h1 : BitVec.toInt (BitVec.ofInt 64 lo) ≤ a.toInt) \
(h2 : a.toInt ≤ BitVec.toInt (BitVec.ofInt 64 hi)) \
(hlo1 : -((2 ^ 64 : Nat) / 2 : Int) ≤ lo) (hlo2 : lo < ((2 ^ 64 : Nat) / 2 : Int)) \
(hhi1 : -((2 ^ 64 : Nat) / 2 : Int) ≤ hi) (hhi2 : hi < ((2 ^ 64 : Nat) / 2 : Int)) : \
lo ≤ a.toInt ∧ a.toInt ≤ hi :=\n  \
⟨Eq.subst (motive := fun v => v ≤ a.toInt) (bv64_toInt_ofInt_eq lo hlo1 hlo2) h1, \
Eq.subst (motive := fun v => a.toInt ≤ v) (bv64_toInt_ofInt_eq hi hhi1 hhi2) h2⟩\n\n",
        );
    }
    if body.contains("bv64_le_lo_of_range") {
        out.push_str(
            "private theorem bv64_le_lo_of_range (a : BitVec 64) (lo hi : Int) \
(ha : lo ≤ a.toInt ∧ a.toInt ≤ hi) \
(hlo1 : -((2 ^ 64 : Nat) / 2 : Int) ≤ lo) (hlo2 : lo < ((2 ^ 64 : Nat) / 2 : Int)) : \
BitVec.toInt (BitVec.ofInt 64 lo) ≤ a.toInt :=\n  \
Eq.subst (motive := fun v => v ≤ a.toInt) (bv64_toInt_ofInt_eq lo hlo1 hlo2).symm ha.1\n\n",
        );
    }
    if body.contains("bv64_le_hi_of_range") {
        out.push_str(
            "private theorem bv64_le_hi_of_range (a : BitVec 64) (lo hi : Int) \
(ha : lo ≤ a.toInt ∧ a.toInt ≤ hi) \
(hhi1 : -((2 ^ 64 : Nat) / 2 : Int) ≤ hi) (hhi2 : hi < ((2 ^ 64 : Nat) / 2 : Int)) : \
a.toInt ≤ BitVec.toInt (BitVec.ofInt 64 hi) :=\n  \
Eq.subst (motive := fun v => a.toInt ≤ v) (bv64_toInt_ofInt_eq hi hhi1 hhi2).symm ha.2\n\n",
        );
    }
    if body.contains("bv64_eq_of_singleton_range") {
        out.push_str(
            "private theorem bv64_eq_of_singleton_range (a : BitVec 64) (c : Int) \
(ha : c ≤ a.toInt ∧ a.toInt ≤ c) \
(hlo : -((2 ^ 64 : Nat) / 2 : Int) ≤ c) (hhi : c < ((2 ^ 64 : Nat) / 2 : Int)) : \
a = BitVec.ofInt 64 c :=\n  \
BitVec.eq_of_toInt_eq (Eq.trans (Int.le_antisymm ha.2 ha.1) (bv64_toInt_ofInt_eq c hlo hhi).symm)\n\n",
        );
    }
    if body.contains("bv64_range_add") {
        out.push_str(
            "private theorem bv64_range_add (a b : BitVec 64) (lo1 hi1 lo2 hi2 : Int) \
(ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2) \
(hmin : -((2 ^ 64 : Nat) / 2 : Int) ≤ lo1 + lo2) \
(hmax : hi1 + hi2 < ((2 ^ 64 : Nat) / 2 : Int)) : \
lo1 + lo2 ≤ (a + b).toInt ∧ (a + b).toInt ≤ hi1 + hi2 :=\n  \
let hlo : lo1 + lo2 ≤ a.toInt + b.toInt := Int.add_le_add ha.1 hb.1\n  \
let hhi : a.toInt + b.toInt ≤ hi1 + hi2 := Int.add_le_add ha.2 hb.2\n  \
let hsum : (a + b).toInt = a.toInt + b.toInt :=\n    \
Eq.trans (@BitVec.toInt_add 64 a b) (Int.bmod_eq_of_le (Int.le_trans hmin hlo) (Int.lt_of_le_of_lt hhi hmax))\n  \
⟨Eq.subst (motive := fun v => lo1 + lo2 ≤ v) hsum.symm hlo, \
Eq.subst (motive := fun v => v ≤ hi1 + hi2) hsum.symm hhi⟩\n\n",
        );
    }
    if body.contains("bv64_range_sub") {
        out.push_str(
            "private theorem bv64_range_sub (a b : BitVec 64) (lo1 hi1 lo2 hi2 : Int) \
(ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2) \
(hmin : -((2 ^ 64 : Nat) / 2 : Int) ≤ lo1 - hi2) \
(hmax : hi1 - lo2 < ((2 ^ 64 : Nat) / 2 : Int)) : \
lo1 - hi2 ≤ (a - b).toInt ∧ (a - b).toInt ≤ hi1 - lo2 :=\n  \
let hlo : lo1 - hi2 ≤ a.toInt - b.toInt := Int.sub_le_sub ha.1 hb.2\n  \
let hhi : a.toInt - b.toInt ≤ hi1 - lo2 := Int.sub_le_sub ha.2 hb.1\n  \
let hsub : (a - b).toInt = a.toInt - b.toInt :=\n    \
Eq.trans (@BitVec.toInt_sub 64 a b) (Int.bmod_eq_of_le (Int.le_trans hmin hlo) (Int.lt_of_le_of_lt hhi hmax))\n  \
⟨Eq.subst (motive := fun v => lo1 - hi2 ≤ v) hsub.symm hlo, \
Eq.subst (motive := fun v => v ≤ hi1 - lo2) hsub.symm hhi⟩\n\n",
        );
    }
    if body.contains("bv64_range_mul_nonneg") {
        out.push_str(
            r#"private theorem bv64_range_mul_nonneg (a b : BitVec 64) (lo1 hi1 lo2 hi2 loP hiP : Int)
    (ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2)
    (hlo1 : (0 : Int) ≤ lo1) (hlo2 : (0 : Int) ≤ lo2)
    (hloP : loP ≤ lo1 * lo2) (hhiP : hi1 * hi2 ≤ hiP)
    (hmin : -((2 ^ 64 : Nat) / 2 : Int) ≤ loP)
    (hmax : hiP < ((2 ^ 64 : Nat) / 2 : Int)) :
    loP ≤ (a * b).toInt ∧ (a * b).toInt ≤ hiP :=
  let ha0 : (0 : Int) ≤ a.toInt := Int.le_trans hlo1 ha.1
  let hb0 : (0 : Int) ≤ b.toInt := Int.le_trans hlo2 hb.1
  let hlo : loP ≤ a.toInt * b.toInt :=
    Int.le_trans hloP (Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.1 hlo2) (Int.mul_le_mul_of_nonneg_left hb.1 ha0))
  let hhi : a.toInt * b.toInt ≤ hiP :=
    Int.le_trans (Int.le_trans (Int.mul_le_mul_of_nonneg_left hb.2 ha0) (Int.mul_le_mul_of_nonneg_right ha.2 (Int.le_trans hb0 hb.2))) hhiP
  let hmul : (a * b).toInt = a.toInt * b.toInt :=
    Eq.trans (@BitVec.toInt_mul 64 a b) (Int.bmod_eq_of_le (Int.le_trans hmin hlo) (Int.lt_of_le_of_lt hhi hmax))
  ⟨Eq.subst (motive := fun v => loP ≤ v) hmul.symm hlo,
   Eq.subst (motive := fun v => v ≤ hiP) hmul.symm hhi⟩

"#,
        );
    }
    if body.contains("bv64_range_mul ") {
        out.push_str(
            r#"private theorem bv64_range_mul (a b : BitVec 64) (lo1 hi1 lo2 hi2 loP hiP : Int)
    (ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1)
    (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2)
    (h1 : loP ≤ lo1 * lo2 ∧ lo1 * lo2 ≤ hiP)
    (h2 : loP ≤ lo1 * hi2 ∧ lo1 * hi2 ≤ hiP)
    (h3 : loP ≤ hi1 * lo2 ∧ hi1 * lo2 ≤ hiP)
    (h4 : loP ≤ hi1 * hi2 ∧ hi1 * hi2 ≤ hiP)
    (hmin : -((2 ^ 64 : Nat) / 2 : Int) ≤ loP)
    (hmax : hiP < ((2 ^ 64 : Nat) / 2 : Int)) :
    loP ≤ (a * b).toInt ∧ (a * b).toInt ≤ hiP := by
  have hprod : loP ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ hiP := by
    constructor
    · by_cases ha0 : 0 ≤ a.toInt
      · have hstep : a.toInt * lo2 ≤ a.toInt * b.toInt := Int.mul_le_mul_of_nonneg_left hb.1 ha0
        by_cases hlo2 : 0 ≤ lo2
        · have : lo1 * lo2 ≤ a.toInt * lo2 := Int.mul_le_mul_of_nonneg_right ha.1 hlo2
          exact Int.le_trans h1.1 (Int.le_trans this hstep)
        · have : hi1 * lo2 ≤ a.toInt * lo2 := Int.mul_le_mul_of_nonpos_right ha.2 (Int.le_of_not_le hlo2)
          exact Int.le_trans h3.1 (Int.le_trans this hstep)
      · have hstep : a.toInt * hi2 ≤ a.toInt * b.toInt := Int.mul_le_mul_of_nonpos_left (Int.le_of_not_le ha0) hb.2
        by_cases hhi2 : 0 ≤ hi2
        · have : lo1 * hi2 ≤ a.toInt * hi2 := Int.mul_le_mul_of_nonneg_right ha.1 hhi2
          exact Int.le_trans h2.1 (Int.le_trans this hstep)
        · have : hi1 * hi2 ≤ a.toInt * hi2 := Int.mul_le_mul_of_nonpos_right ha.2 (Int.le_of_not_le hhi2)
          exact Int.le_trans h4.1 (Int.le_trans this hstep)
    · by_cases ha0 : 0 ≤ a.toInt
      · have hstep : a.toInt * b.toInt ≤ a.toInt * hi2 := Int.mul_le_mul_of_nonneg_left hb.2 ha0
        by_cases hhi2 : 0 ≤ hi2
        · have : a.toInt * hi2 ≤ hi1 * hi2 := Int.mul_le_mul_of_nonneg_right ha.2 hhi2
          exact Int.le_trans hstep (Int.le_trans this h4.2)
        · have : a.toInt * hi2 ≤ lo1 * hi2 := Int.mul_le_mul_of_nonpos_right ha.1 (Int.le_of_not_le hhi2)
          exact Int.le_trans hstep (Int.le_trans this h2.2)
      · have hstep : a.toInt * b.toInt ≤ a.toInt * lo2 := Int.mul_le_mul_of_nonpos_left (Int.le_of_not_le ha0) hb.1
        by_cases hlo2 : 0 ≤ lo2
        · have : a.toInt * lo2 ≤ hi1 * lo2 := Int.mul_le_mul_of_nonneg_right ha.2 hlo2
          exact Int.le_trans hstep (Int.le_trans this h3.2)
        · have : a.toInt * lo2 ≤ lo1 * lo2 := Int.mul_le_mul_of_nonpos_right ha.1 (Int.le_of_not_le hlo2)
          exact Int.le_trans hstep (Int.le_trans this h1.2)
  have hmul : (a * b).toInt = a.toInt * b.toInt :=
    Eq.trans (@BitVec.toInt_mul 64 a b)
      (Int.bmod_eq_of_le (Int.le_trans hmin hprod.1) (Int.lt_of_le_of_lt hprod.2 hmax))
  exact ⟨Eq.subst (motive := fun v => loP ≤ v) hmul.symm hprod.1,
         Eq.subst (motive := fun v => v ≤ hiP) hmul.symm hprod.2⟩

"#,
        );
    }
    if body.contains("bv64_lt_of_ranges") {
        out.push_str(
            "private theorem bv64_lt_of_ranges (a b : BitVec 64) (lo1 hi1 lo2 hi2 : Int) \
(ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2) \
(hlt : hi1 < lo2) : a.toInt < b.toInt :=\n  \
Int.lt_of_le_of_lt ha.2 (Int.lt_of_lt_of_le hlt hb.1)\n\n",
        );
    }
    if body.contains("bv64_le_of_ranges") {
        out.push_str(
            "private theorem bv64_le_of_ranges (a b : BitVec 64) (lo1 hi1 lo2 hi2 : Int) \
(ha : lo1 ≤ a.toInt ∧ a.toInt ≤ hi1) (hb : lo2 ≤ b.toInt ∧ b.toInt ≤ hi2) \
(hle : hi1 ≤ lo2) : a.toInt ≤ b.toInt :=\n  \
Int.le_trans ha.2 (Int.le_trans hle hb.1)\n\n",
        );
    }
    if body.contains("bv64_bit_of_range") {
        out.push_str(
            "private theorem bv64_bit_of_range (a : BitVec 64) (h : (0 : Int) ≤ a.toInt ∧ a.toInt ≤ 1) : \
a = BitVec.ofInt 64 0 ∨ a = BitVec.ofInt 64 1 := by\n  \
by_cases h0 : a.toInt = 0\n  \
· exact Or.inl (BitVec.eq_of_toInt_eq h0)\n  \
· have h1 : a.toInt = 1 := by omega\n    \
exact Or.inr (BitVec.eq_of_toInt_eq h1)\n\n",
        );
    }
    if body.contains("bv64_bit_to_range") {
        out.push_str(
            "private theorem bv64_bit_to_range (a : BitVec 64) \
(h : a = BitVec.ofInt 64 0 ∨ a = BitVec.ofInt 64 1) : \
(0 : Int) ≤ a.toInt ∧ a.toInt ≤ 1 := by\n  \
cases h with\n  | inl h0 => subst h0; exact ⟨by decide, by decide⟩\n  \
| inr h1 => subst h1; exact ⟨by decide, by decide⟩\n\n",
        );
    }
    if body.contains("bv64_bit_mul") && body.contains("bv64_bit_mul ") {
        out.push_str(
            "private theorem bv64_bit_mul (a b : BitVec 64) \
(ha : a = BitVec.ofInt 64 0 ∨ a = BitVec.ofInt 64 1) \
(hb : b = BitVec.ofInt 64 0 ∨ b = BitVec.ofInt 64 1) : \
a * b = BitVec.ofInt 64 0 ∨ a * b = BitVec.ofInt 64 1 := by\n  \
cases ha with\n  | inl h0 => subst h0; exact Or.inl (@BitVec.zero_mul 64 b)\n  \
| inr h1 => subst h1; cases hb with\n    | inl hb0 => subst hb0; exact Or.inl (by decide)\n    \
| inr hb1 => subst hb1; exact Or.inr (by decide)\n\n",
        );
    }
    if body.contains("bv64_bit_mul_self") {
        out.push_str(
            "private theorem bv64_bit_mul_self (a : BitVec 64) \
(ha : a = BitVec.ofInt 64 0 ∨ a = BitVec.ofInt 64 1) : a * a = a := by\n  \
cases ha with\n  | inl h0 => subst h0; decide\n  | inr h1 => subst h1; decide\n\n",
        );
    }
    let need_grid = body.contains("bv64_grid_");
    if need_grid {
        out.push_str(
            r#"private theorem bv64_pow2_dvd_pow2 (k m : Nat) (h : k ≤ m) :
    ((2 : Int) ^ k) ∣ ((2 : Int) ^ m) := by
  refine ⟨(2 : Int) ^ (m - k), ?_⟩
  rw [← Int.pow_add, Nat.add_sub_cancel' h]

private theorem bv64_dvd_bmod (x : Int) (k : Nat) (hk : k ≤ 63) (hx : ((2 : Int) ^ k) ∣ x) :
    ((2 : Int) ^ k) ∣ Int.bmod x (2 ^ 64) := by
  have hdvd : ((2 : Int) ^ k) ∣ ((2 : Int) ^ 64) := bv64_pow2_dvd_pow2 k 64 (by omega)
  have hm : ((2 : Int) ^ k) ∣ x % ((2 : Int) ^ 64) := by
    have hq := Int.emod_add_mul_ediv x ((2 : Int) ^ 64)
    have h1 : ((2 : Int) ^ k) ∣ ((2 : Int) ^ 64) * (x / ((2 : Int) ^ 64)) :=
      Int.dvd_mul_of_dvd_left hdvd
    have h2 : ((2 : Int) ^ k) ∣ x - ((2 : Int) ^ 64) * (x / ((2 : Int) ^ 64)) := Int.dvd_sub hx h1
    have heq : x - ((2 : Int) ^ 64) * (x / ((2 : Int) ^ 64)) = x % ((2 : Int) ^ 64) := by omega
    rwa [heq] at h2
  rw [Int.bmod_def]
  split
  · exact hm
  · exact Int.dvd_sub hm hdvd

private theorem bv64_grid_add (a b : BitVec 64) (k : Nat) (hk : k ≤ 63)
    (ha : ((2 : Int) ^ k) ∣ a.toInt) (hb : ((2 : Int) ^ k) ∣ b.toInt) :
    ((2 : Int) ^ k) ∣ (a + b).toInt := by
  rw [BitVec.toInt_add]
  exact bv64_dvd_bmod (a.toInt + b.toInt) k hk (Int.dvd_add ha hb)

private theorem bv64_grid_sub (a b : BitVec 64) (k : Nat) (hk : k ≤ 63)
    (ha : ((2 : Int) ^ k) ∣ a.toInt) (hb : ((2 : Int) ^ k) ∣ b.toInt) :
    ((2 : Int) ^ k) ∣ (a - b).toInt := by
  rw [BitVec.toInt_sub]
  exact bv64_dvd_bmod (a.toInt - b.toInt) k hk (Int.dvd_sub ha hb)

private theorem bv64_grid_mul_combine (a b : BitVec 64) (k1 k2 k3 : Nat)
    (hk : k3 ≤ 63) (hsum : k3 ≤ k1 + k2)
    (ha : ((2 : Int) ^ k1) ∣ a.toInt) (hb : ((2 : Int) ^ k2) ∣ b.toInt) :
    ((2 : Int) ^ k3) ∣ (a * b).toInt := by
  rw [BitVec.toInt_mul]
  have hmul : ((2 : Int) ^ (k1 + k2)) ∣ (a.toInt * b.toInt) := by
    rw [Int.pow_add]
    exact Int.mul_dvd_mul ha hb
  have hcoarsen : ((2 : Int) ^ k3) ∣ (a.toInt * b.toInt) :=
    Int.dvd_trans (bv64_pow2_dvd_pow2 k3 (k1 + k2) hsum) hmul
  exact bv64_dvd_bmod (a.toInt * b.toInt) k3 hk hcoarsen

private theorem bv64_grid_mul_left (a b : BitVec 64) (k : Nat) (hk : k ≤ 63)
    (ha : ((2 : Int) ^ k) ∣ a.toInt) : ((2 : Int) ^ k) ∣ (a * b).toInt := by
  rw [BitVec.toInt_mul]
  exact bv64_dvd_bmod (a.toInt * b.toInt) k hk (Int.dvd_mul_of_dvd_left ha)

private theorem bv64_grid_mul_right (a b : BitVec 64) (k : Nat) (hk : k ≤ 63)
    (hb : ((2 : Int) ^ k) ∣ b.toInt) : ((2 : Int) ^ k) ∣ (a * b).toInt := by
  rw [BitVec.toInt_mul]
  exact bv64_dvd_bmod (a.toInt * b.toInt) k hk (Int.dvd_mul_of_dvd_right hb)

private theorem bv64_grid_coarsen (a : BitVec 64) (k1 k2 : Nat) (hle : k2 ≤ k1)
    (ha : ((2 : Int) ^ k1) ∣ a.toInt) : ((2 : Int) ^ k2) ∣ a.toInt :=
  Int.dvd_trans (bv64_pow2_dvd_pow2 k2 k1 hle) ha

"#,
        );
    }
    out
}

/// Checks if an expression stays strictly within the pure `BitVec 64` fragment.
pub fn check_expr_profile(expr: &Expr, target: &str) -> Result<(), String> {
    match expr {
        Expr::Var { .. } | Expr::Lit { .. } => Ok(()),
        Expr::Add { left, right } | Expr::Sub { left, right } | Expr::Mul { left, right } => {
            check_expr_profile(left, target)?;
            check_expr_profile(right, target)
        }
        Expr::Div { .. } => Err("division is partial/trapping and outside EGG-P1".to_string()),
        Expr::Effect { name } => Err(format!("host effect `{name}` is outside EGG-P1")),
        Expr::Pair { .. } => Err(format!(
            "Pair sort is outside `{target}` EGG-P1 fragment (Sort3 admits only I64 and Bool)"
        )),
    }
}

pub fn expr_to_egglog(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => format!("(Var \"{name}\")"),
        Expr::Lit { value } => format!("(Lit {value})"),
        Expr::Add { left, right } => {
            format!("(Add {} {})", expr_to_egglog(left), expr_to_egglog(right))
        }
        Expr::Sub { left, right } => {
            format!("(Sub {} {})", expr_to_egglog(left), expr_to_egglog(right))
        }
        Expr::Mul { left, right } => {
            format!("(Mul {} {})", expr_to_egglog(left), expr_to_egglog(right))
        }
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}

pub fn expr_to_lean(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => name.clone(),
        Expr::Lit { value } => format!("(BitVec.ofInt 64 ({value}))"),
        Expr::Add { left, right } => {
            format!("({} + {})", expr_to_lean(left), expr_to_lean(right))
        }
        Expr::Sub { left, right } => {
            format!("({} - {})", expr_to_lean(left), expr_to_lean(right))
        }
        Expr::Mul { left, right } => {
            format!("({} * {})", expr_to_lean(left), expr_to_lean(right))
        }
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}

fn collect_lits(expr: &Expr, out: &mut BTreeSet<i64>) {
    match expr {
        Expr::Lit { value } => {
            out.insert(*value);
        }
        Expr::Add { left, right } | Expr::Sub { left, right } | Expr::Mul { left, right } => {
            collect_lits(left, out);
            collect_lits(right, out);
        }
        _ => {}
    }
}

fn term_to_lean(dag: &TermDag, id: TermId) -> Result<String, String> {
    match dag.get(id) {
        Term::App(head, args) => match (head.as_str(), args.as_slice()) {
            ("Var", [v]) => match dag.get(*v) {
                Term::Lit(Literal::String(s)) => Ok(s.clone()),
                other => Err(format!("unexpected Var arg: {other:?}")),
            },
            ("Lit", [v]) => match dag.get(*v) {
                Term::Lit(Literal::Int(n)) => Ok(format!("(BitVec.ofInt 64 ({n}))")),
                other => Err(format!("unexpected Lit arg: {other:?}")),
            },
            ("Add", [a, b]) => Ok(format!(
                "({} + {})",
                term_to_lean(dag, *a)?,
                term_to_lean(dag, *b)?
            )),
            ("Sub", [a, b]) => Ok(format!(
                "({} - {})",
                term_to_lean(dag, *a)?,
                term_to_lean(dag, *b)?
            )),
            ("Mul", [a, b]) => Ok(format!(
                "({} * {})",
                term_to_lean(dag, *a)?,
                term_to_lean(dag, *b)?
            )),
            _ => Err(format!("unsupported term constructor `{head}`")),
        },
        other => Err(format!("unexpected non-App term in ProofStore: {other:?}")),
    }
}

fn term_to_i64(dag: &TermDag, id: TermId) -> Result<i64, String> {
    match dag.get(id) {
        Term::Lit(Literal::Int(n)) => Ok(*n),
        other => Err(format!("expected i64 literal in ProofStore, got {other:?}")),
    }
}

fn term_to_preuse(dag: &TermDag, id: TermId) -> Result<String, String> {
    match dag.get(id) {
        Term::App(head, args) => match (head.as_str(), args.as_slice()) {
            ("Var", [v]) => match dag.get(*v) {
                Term::Lit(Literal::String(s)) => Ok(s.clone()),
                other => Err(format!("unexpected Var arg: {other:?}")),
            },
            ("Lit", [v]) => match dag.get(*v) {
                Term::Lit(Literal::Int(n)) => Ok(format!("{n}")),
                other => Err(format!("unexpected Lit arg: {other:?}")),
            },
            ("Add", [a, b]) => Ok(format!(
                "(add {} {})",
                term_to_preuse(dag, *a)?,
                term_to_preuse(dag, *b)?
            )),
            ("Sub", [a, b]) => Ok(format!(
                "(sub {} {})",
                term_to_preuse(dag, *a)?,
                term_to_preuse(dag, *b)?
            )),
            ("Mul", [a, b]) => Ok(format!(
                "(mul {} {})",
                term_to_preuse(dag, *a)?,
                term_to_preuse(dag, *b)?
            )),
            _ => Err(format!("unsupported term constructor `{head}`")),
        },
        other => Err(format!("unexpected non-App term in ProofStore: {other:?}")),
    }
}

/// Core egglog program defining wrapping `BitVec 64` algebra + Datalog `Lt`/`Le` relations.
const BITVEC64_PRELUDE: &str = r#"
(datatype Expr
  (Var String)
  (Lit i64)
  (Add Expr Expr)
  (Sub Expr Expr)
  (Mul Expr Expr))

(datatype Goal (GoalReached))
(datatype OrderFact (LtRel Expr Expr) (LeRel Expr Expr))
(datatype DomainFact
  (RangeFact Expr i64 i64)
  (BitFact Expr)
  (GridFact Expr i64))

; Core total BitVec 64 ring equations
(rule ((= e (Add a b))) ((union e (Add b a))) :name "bv64_add_comm")
(rule ((= e (Add (Add a b) c))) ((union e (Add a (Add b c)))) :name "bv64_add_assoc_ltr")
(rule ((= e (Add a (Add b c)))) ((union e (Add (Add a b) c))) :name "bv64_add_assoc_rtl")
(rule ((= e (Add a (Lit 0)))) ((union e a)) :name "bv64_add_zero")
(rule ((= e (Add (Lit 0) a))) ((union e a)) :name "bv64_zero_add")
(rule ((= e (Mul a b))) ((union e (Mul b a))) :name "bv64_mul_comm")
(rule ((= e (Mul (Mul a b) c))) ((union e (Mul a (Mul b c)))) :name "bv64_mul_assoc_ltr")
(rule ((= e (Mul a (Mul b c)))) ((union e (Mul (Mul a b) c))) :name "bv64_mul_assoc_rtl")
(rule ((= e (Mul a (Lit 1)))) ((union e a)) :name "bv64_mul_one")
(rule ((= e (Mul (Lit 1) a))) ((union e a)) :name "bv64_one_mul")
(rule ((= e (Mul a (Lit 0)))) ((union e (Lit 0))) :name "bv64_mul_zero")
(rule ((= e (Mul (Lit 0) a))) ((union e (Lit 0))) :name "bv64_zero_mul")
(rule ((= e (Mul a (Add b c)))) ((union e (Add (Mul a b) (Mul a c)))) :name "bv64_mul_add_ltr")
(rule ((= e (Add (Mul a b) (Mul a c)))) ((union e (Mul a (Add b c)))) :name "bv64_mul_add_rtl")
(rule ((= e (Mul (Add a b) c))) ((union e (Add (Mul a c) (Mul b c)))) :name "bv64_add_mul_ltr")
(rule ((= e (Add (Mul a c) (Mul b c)))) ((union e (Mul (Add a b) c))) :name "bv64_add_mul_rtl")
(rule ((= e (Sub a (Lit 0)))) ((union e a)) :name "bv64_sub_zero")
(rule ((= e (Sub a a))) ((union e (Lit 0))) :name "bv64_sub_self")
(rule ((= e (Sub (Add a b) b))) ((union e a)) :name "bv64_add_sub_cancel")

; Datalog order relations closed under e-graph equivalence
(rule ((LtRel a b)) ((LeRel a b)) :name "order_lt_implies_le")
(rule ((LtRel a b) (LtRel b c)) ((LtRel a c)) :name "order_lt_trans")
(rule ((LeRel a b) (LeRel b c)) ((LeRel a c)) :name "order_le_trans")
(rule ((LtRel a b) (LeRel b c)) ((LtRel a c)) :name "order_lt_le_trans")
(rule ((LeRel a b) (LtRel b c)) ((LtRel a c)) :name "order_le_lt_trans")
"#;

/// Datalog `InRange` / `IsBit` / `OnGrid` transfer rules (loaded when domain facts or order bounds are active).
const DATALOG_THEORIES_PRELUDE: &str = r#"
; Datalog range / interval transfer rules (non-overflowing 64-bit signed arithmetic)
(rule ((= e (Lit k))) ((RangeFact e k k)) :name "range_const")
(rule ((LeRel (Lit lo) e) (LeRel e (Lit hi)) (<= lo hi))
      ((RangeFact e lo hi)) :name "range_of_le")
(rule ((RangeFact e lo hi)) ((LeRel (Lit lo) e)) :name "le_lo_of_range")
(rule ((RangeFact e lo hi)) ((LeRel e (Lit hi))) :name "le_hi_of_range")
(rule ((RangeFact e c c)) ((union e (Lit c))) :name "range_singleton_eq")
(rule ((= e (Add a b)) (RangeFact a lo1 hi1) (RangeFact b lo2 hi2)
       (<= -4000000000000000000 lo1) (<= hi1 4000000000000000000)
       (<= -4000000000000000000 lo2) (<= hi2 4000000000000000000))
      ((RangeFact e (+ lo1 lo2) (+ hi1 hi2))) :name "range_add")
(rule ((= e (Sub a b)) (RangeFact a lo1 hi1) (RangeFact b lo2 hi2)
       (<= -4000000000000000000 lo1) (<= hi1 4000000000000000000)
       (<= -4000000000000000000 lo2) (<= hi2 4000000000000000000))
      ((RangeFact e (- lo1 hi2) (- hi1 lo2))) :name "range_sub")
(rule ((= e (Mul a b)) (RangeFact a lo1 hi1) (RangeFact b lo2 hi2)
       (<= -1000000000 lo1) (<= hi1 1000000000)
       (<= -1000000000 lo2) (<= hi2 1000000000))
      ((RangeFact e
          (min (min (* lo1 lo2) (* lo1 hi2)) (min (* hi1 lo2) (* hi1 hi2)))
          (max (max (* lo1 lo2) (* lo1 hi2)) (max (* hi1 lo2) (* hi1 hi2)))))
      :name "range_mul")
(rule ((RangeFact a lo1 hi1) (RangeFact b lo2 hi2) (< hi1 lo2))
      ((LtRel a b)) :name "lt_of_ranges")
(rule ((RangeFact a lo1 hi1) (RangeFact b lo2 hi2) (<= hi1 lo2))
      ((LeRel a b)) :name "le_of_ranges")

; Datalog exact-bit rules
(rule ((= e (Lit 0))) ((BitFact e)) :name "bit_zero")
(rule ((= e (Lit 1))) ((BitFact e)) :name "bit_one")
(rule ((BitFact e)) ((RangeFact e 0 1)) :name "bit_to_range")
(rule ((RangeFact e 0 1)) ((BitFact e)) :name "range_to_bit")
(rule ((= e (Mul a b)) (BitFact a) (BitFact b)) ((BitFact e)) :name "bit_mul_bit")
(rule ((= e (Mul a a)) (BitFact a)) ((union e a)) :name "bit_mul_self")

; Datalog power-of-2 grid alignment rules (exact under wrapping BitVec 64 for 0 <= k <= 63)
(rule ((= e (Add a b)) (GridFact a k1) (GridFact b k2))
      ((GridFact e (min k1 k2))) :name "grid_add")
(rule ((= e (Sub a b)) (GridFact a k1) (GridFact b k2))
      ((GridFact e (min k1 k2))) :name "grid_sub")
(rule ((= e (Mul a b)) (GridFact a k1) (GridFact b k2))
      ((GridFact e (min (+ k1 k2) 63))) :name "grid_mul_combine")
(rule ((= e (Mul a b)) (GridFact a k))
      ((GridFact e k)) :name "grid_mul_left")
(rule ((= e (Mul a b)) (GridFact b k))
      ((GridFact e k)) :name "grid_mul_right")
"#;

/// Rule subset strictly available in `preuse-r3` (either built-in `Rule3` or `bv64-algebra@1` lemmas).
const PREUSE_PRELUDE: &str = r#"
(datatype Expr
  (Var String)
  (Lit i64)
  (Add Expr Expr)
  (Sub Expr Expr)
  (Mul Expr Expr))

(datatype Goal (GoalReached))
(datatype OrderFact (LtRel Expr Expr) (LeRel Expr Expr))

; Built-in Rule3 rules in named_v3.rs
(rule ((= e (Add a b))) ((union e (Add b a))) :name "bv64_add_comm")
(rule ((= e (Add (Add a b) c))) ((union e (Add a (Add b c)))) :name "bv64_add_assoc_ltr")
(rule ((= e (Add a (Add b c)))) ((union e (Add (Add a b) c))) :name "bv64_add_assoc_rtl")
(rule ((= e (Mul a (Add b c)))) ((union e (Add (Mul a b) (Mul a c)))) :name "bv64_mul_add_ltr")
(rule ((= e (Add (Mul a b) (Mul a c)))) ((union e (Mul a (Add b c)))) :name "bv64_mul_add_rtl")
; Reviewed lemma-backed rules (imported via `(use <lemma_module>.<name>)`)
(rule ((= e (Mul a b))) ((union e (Mul b a))) :name "bv64_mul_comm")
(rule ((= e (Mul (Add a b) c))) ((union e (Add (Mul a c) (Mul b c)))) :name "bv64_add_mul_ltr")
(rule ((= e (Add (Mul a c) (Mul b c)))) ((union e (Mul (Add a b) c))) :name "bv64_add_mul_rtl")
(rule ((= e (Add a (Lit 0)))) ((union e a)) :name "bv64_add_zero")
(rule ((= e (Mul a (Lit 1)))) ((union e a)) :name "bv64_mul_one")

; Datalog order closure over local facts
(rule ((LtRel a b)) ((LeRel a b)) :name "order_lt_implies_le")
(rule ((LtRel a b) (LtRel b c)) ((LtRel a c)) :name "order_lt_trans")
(rule ((LeRel a b) (LeRel b c)) ((LeRel a c)) :name "order_le_trans")
"#;

struct HypIndex {
    eq_lean: Vec<(String, String, String)>,
    order_lean: Vec<(String, String, String, String)>,
    range_lean: Vec<(String, String, i64, i64)>,
    bit_lean: Vec<(String, String)>,
    grid_lean: Vec<(String, String, u32)>,
}

fn lower_rule_to_lean(
    name: &str,
    lookup: &dyn Fn(&str) -> Option<TermId>,
    premise_proofs: &[ProofId],
    store: &ProofStore,
    hyps: &HypIndex,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(String, String, String), String> {
    let dag = store.term_dag();
    rules_used.insert(name.to_string());
    let arg = |k: &str| -> Result<String, String> {
        let tid = lookup(k).ok_or_else(|| format!("rule `{name}` missing substitution `{k}`"))?;
        term_to_lean(dag, tid)
    };
    let (pat_l, pat_r, proof) = match name {
        "bv64_add_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("({a} + {b})"),
                format!("({b} + {a})"),
                format!("(@BitVec.add_comm 64 {a} {b})"),
            )
        }
        "bv64_add_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} + {b}) + {c})"),
                format!("({a} + ({b} + {c}))"),
                format!("(@BitVec.add_assoc 64 {a} {b} {c})"),
            )
        }
        "bv64_add_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} + ({b} + {c}))"),
                format!("(({a} + {b}) + {c})"),
                format!("(Eq.symm (@BitVec.add_assoc 64 {a} {b} {c}))"),
            )
        }
        "bv64_add_zero" => {
            let a = arg("a")?;
            (
                format!("({a} + (BitVec.ofInt 64 (0)))"),
                a.clone(),
                format!("(@BitVec.add_zero 64 {a})"),
            )
        }
        "bv64_zero_add" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (0)) + {a})"),
                a.clone(),
                format!("(@BitVec.zero_add 64 {a})"),
            )
        }
        "bv64_mul_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("({a} * {b})"),
                format!("({b} * {a})"),
                format!("(@BitVec.mul_comm 64 {a} {b})"),
            )
        }
        "bv64_mul_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {b}) * {c})"),
                format!("({a} * ({b} * {c}))"),
                format!("(@BitVec.mul_assoc 64 {a} {b} {c})"),
            )
        }
        "bv64_mul_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} * ({b} * {c}))"),
                format!("(({a} * {b}) * {c})"),
                format!("(Eq.symm (@BitVec.mul_assoc 64 {a} {b} {c}))"),
            )
        }
        "bv64_mul_one" => {
            let a = arg("a")?;
            (
                format!("({a} * (BitVec.ofInt 64 (1)))"),
                a.clone(),
                format!("(@BitVec.mul_one 64 {a})"),
            )
        }
        "bv64_one_mul" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (1)) * {a})"),
                a.clone(),
                format!("(@BitVec.one_mul 64 {a})"),
            )
        }
        "bv64_mul_zero" => {
            let a = arg("a")?;
            (
                format!("({a} * (BitVec.ofInt 64 (0)))"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.mul_zero 64 {a})"),
            )
        }
        "bv64_zero_mul" => {
            let a = arg("a")?;
            (
                format!("((BitVec.ofInt 64 (0)) * {a})"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.zero_mul 64 {a})"),
            )
        }
        "bv64_mul_add_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("({a} * ({b} + {c}))"),
                format!("(({a} * {b}) + ({a} * {c}))"),
                format!("(@BitVec.mul_add 64 {a} {b} {c})"),
            )
        }
        "bv64_mul_add_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {b}) + ({a} * {c}))"),
                format!("({a} * ({b} + {c}))"),
                format!("(Eq.symm (@BitVec.mul_add 64 {a} {b} {c}))"),
            )
        }
        "bv64_add_mul_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} + {b}) * {c})"),
                format!("(({a} * {c}) + ({b} * {c}))"),
                format!("(@BitVec.add_mul 64 {a} {b} {c})"),
            )
        }
        "bv64_add_mul_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(({a} * {c}) + ({b} * {c}))"),
                format!("(({a} + {b}) * {c})"),
                format!("(Eq.symm (@BitVec.add_mul 64 {a} {b} {c}))"),
            )
        }
        "bv64_sub_zero" => {
            let a = arg("a")?;
            (
                format!("({a} - (BitVec.ofInt 64 (0)))"),
                a.clone(),
                format!("(@BitVec.sub_zero 64 {a})"),
            )
        }
        "bv64_sub_self" => {
            let a = arg("a")?;
            (
                format!("({a} - {a})"),
                "(BitVec.ofInt 64 (0))".to_string(),
                format!("(@BitVec.sub_self 64 {a})"),
            )
        }
        "bv64_add_sub_cancel" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(({a} + {b}) - {b})"),
                a.clone(),
                format!("(@BitVec.add_sub_cancel 64 {a} {b})"),
            )
        }
        "range_singleton_eq" => {
            let e = arg("e")?;
            let c_id = lookup("c").ok_or_else(|| "range_singleton_eq missing c".to_string())?;
            let c = term_to_i64(dag, c_id)?;
            let range_pid = find_fact_premise(store, premise_proofs, "RangeFact")
                .ok_or_else(|| "range_singleton_eq missing RangeFact premise".to_string())?;
            let pr = lower_fact_proof_to_lean(store, range_pid, hyps, rules_used, depth + 1)?;
            (
                e.clone(),
                format!("(BitVec.ofInt 64 ({c}))"),
                format!("(bv64_eq_of_singleton_range {e} ({c}) {pr} (by decide) (by decide))"),
            )
        }
        "bit_mul_self" => {
            let a = arg("a")?;
            let bit_pid = find_fact_premise(store, premise_proofs, "BitFact")
                .ok_or_else(|| "bit_mul_self missing BitFact premise".to_string())?;
            let pb = lower_fact_proof_to_lean(store, bit_pid, hyps, rules_used, depth + 1)?;
            (
                format!("({a} * {a})"),
                a.clone(),
                format!("(bv64_bit_mul_self {a} {pb})"),
            )
        }
        other => return Err(format!("unmapped rule `{other}` in ProofStore")),
    };
    Ok((pat_l, pat_r, proof))
}

fn find_fact_premise(store: &ProofStore, premises: &[ProofId], head_name: &str) -> Option<ProofId> {
    let dag = store.term_dag();
    for &pid in premises {
        if let Term::App(h, _) = dag.get(store.get(pid).lhs()) {
            if h == head_name {
                return Some(pid);
            }
        }
    }
    None
}

fn find_fact_premises(store: &ProofStore, premises: &[ProofId], head_name: &str) -> Vec<ProofId> {
    let dag = store.term_dag();
    premises
        .iter()
        .copied()
        .filter(|&pid| matches!(dag.get(store.get(pid).lhs()), Term::App(h, _) if h == head_name))
        .collect()
}

fn find_expr_eq_premise(store: &ProofStore, premises: &[ProofId]) -> Option<ProofId> {
    let dag = store.term_dag();
    for &pid in premises {
        if let Term::App(h, _) = dag.get(store.get(pid).lhs()) {
            if matches!(h.as_str(), "Var" | "Lit" | "Add" | "Sub" | "Mul") {
                return Some(pid);
            }
        }
    }
    None
}

fn lower_proof_to_lean(
    store: &ProofStore,
    pid: ProofId,
    hyps: &HypIndex,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    let lhs = proof.lhs();
    let rhs = proof.rhs();
    if lhs == rhs {
        return Ok(format!("(Eq.refl {})", term_to_lean(dag, lhs)?));
    }
    match proof.justification() {
        Justification::Fiat => {
            let ls = term_to_lean(dag, lhs)?;
            let rs = term_to_lean(dag, rhs)?;
            if ls == rs {
                return Ok(format!("(Eq.refl {ls})"));
            }
            for (hname, hl, hr) in &hyps.eq_lean {
                if *hl == ls && *hr == rs {
                    return Ok(hname.clone());
                }
                if *hl == rs && *hr == ls {
                    return Ok(format!("(Eq.symm {hname})"));
                }
            }
            Err(format!("unexpected Fiat equality `{ls} = {rs}`"))
        }
        Justification::Sym(inner) => {
            let inner_s = lower_proof_to_lean(store, *inner, hyps, rules_used, depth + 1)?;
            Ok(format!("(Eq.symm {inner_s})"))
        }
        Justification::Trans(p1, p2) => {
            let s1 = lower_proof_to_lean(store, *p1, hyps, rules_used, depth + 1)?;
            let s2 = lower_proof_to_lean(store, *p2, hyps, rules_used, depth + 1)?;
            Ok(format!("(Eq.trans {s1} {s2})"))
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_s = lower_proof_to_lean(store, *base, hyps, rules_used, depth + 1)?;
            let child_s = lower_proof_to_lean(store, *child_proof, hyps, rules_used, depth + 1)?;
            let ctx = match dag.get(base_p.rhs()) {
                Term::App(head, args) => match (head.as_str(), args.as_slice(), *child_index) {
                    ("Add", [_, b], 0) => format!("(fun _v => _v + {})", term_to_lean(dag, *b)?),
                    ("Add", [a, _], 1) => format!("(fun _v => {} + _v)", term_to_lean(dag, *a)?),
                    ("Sub", [_, b], 0) => format!("(fun _v => _v - {})", term_to_lean(dag, *b)?),
                    ("Sub", [a, _], 1) => format!("(fun _v => {} - _v)", term_to_lean(dag, *a)?),
                    ("Mul", [_, b], 0) => format!("(fun _v => _v * {})", term_to_lean(dag, *b)?),
                    ("Mul", [a, _], 1) => format!("(fun _v => {} * _v)", term_to_lean(dag, *a)?),
                    _ => {
                        return Err(format!(
                            "unsupported Congr head `{head}` index {child_index}"
                        ))
                    }
                },
                other => return Err(format!("unexpected Congr rhs term: {other:?}")),
            };
            let step = format!("(congrArg {ctx} {child_s})");
            if base_p.lhs() == base_p.rhs() {
                Ok(step)
            } else {
                Ok(format!("(Eq.trans {base_s} {step})"))
            }
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } => {
            let (pat_l, pat_r, rule_eq) = lower_rule_to_lean(
                name,
                &|k| substitution.get(k).copied(),
                premise_proofs,
                store,
                hyps,
                rules_used,
                depth + 1,
            )?;
            let ls = term_to_lean(dag, lhs)?;
            let rs = term_to_lean(dag, rhs)?;
            let (chain_l, chain_r, chain_proof) =
                if let Some(prem_id) = find_expr_eq_premise(store, premise_proofs) {
                    let prem = store.get(prem_id);
                    let pl = term_to_lean(dag, prem.lhs())?;
                    let pr = term_to_lean(dag, prem.rhs())?;
                    if pl == pr {
                        (pat_l, pat_r, rule_eq)
                    } else if pr == pat_l {
                        let ps = lower_proof_to_lean(store, prem_id, hyps, rules_used, depth + 1)?;
                        (pl, pat_r, format!("(Eq.trans {ps} {rule_eq})"))
                    } else if pl == pat_l {
                        let ps = lower_proof_to_lean(store, prem_id, hyps, rules_used, depth + 1)?;
                        (pr, pat_r, format!("(Eq.trans (Eq.symm {ps}) {rule_eq})"))
                    } else {
                        (pat_l, pat_r, rule_eq)
                    }
                } else {
                    (pat_l, pat_r, rule_eq)
                };
            if ls == chain_l && rs == chain_r {
                Ok(chain_proof)
            } else if ls == chain_r && rs == chain_l {
                Ok(format!("(Eq.symm {chain_proof})"))
            } else {
                Err(format!(
                    "rule `{name}` orientation mismatch: expected `{ls} = {rs}`, built `{chain_l} = {chain_r}`"
                ))
            }
        }
        other => Err(format!("unsupported ProofStore justification: {other:?}")),
    }
}

/// Helper: wraps a proof of `P(pat_e)` into `P(actual_e)` using an optional equality premise.
fn rewrite_expr_prop(
    store: &ProofStore,
    premises: &[ProofId],
    pat_e: &str,
    actual_e: &str,
    motive_body: &str,
    inner_proof: String,
    hyps: &HypIndex,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if pat_e == actual_e {
        return Ok(inner_proof);
    }
    let dag = store.term_dag();
    let Some(eq_pid) = find_expr_eq_premise(store, premises) else {
        return Ok(inner_proof);
    };
    let prem = store.get(eq_pid);
    let pl = term_to_lean(dag, prem.lhs())?;
    let pr = term_to_lean(dag, prem.rhs())?;
    let ps = lower_proof_to_lean(store, eq_pid, hyps, rules_used, depth + 1)?;
    let oriented = if pl == pat_e && pr == actual_e {
        ps
    } else if pl == actual_e && pr == pat_e {
        format!("(Eq.symm {ps})")
    } else {
        return Ok(inner_proof);
    };
    Ok(format!(
        "(@Eq.subst (BitVec 64) (fun _v : BitVec 64 => {motive_body}) {pat_e} {actual_e} {oriented} {inner_proof})"
    ))
}

/// Lowers a Datalog `DomainFact` (`RangeFact`, `BitFact`, `GridFact`) or `OrderFact` (`LtRel`, `LeRel`)
/// proof tree from `egglog 3.0.0`'s `ProofStore` into a self-contained Lean 4.35 proof term.
fn lower_fact_proof_to_lean(
    store: &ProofStore,
    pid: ProofId,
    hyps: &HypIndex,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("fact proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    match proof.justification() {
        Justification::Fiat => {
            if let Term::App(head, args) = dag.get(proof.lhs()) {
                match (head.as_str(), args.as_slice()) {
                    ("LtRel", [a, b]) | ("LeRel", [a, b]) => {
                        let ls = term_to_lean(dag, *a)?;
                        let rs = term_to_lean(dag, *b)?;
                        let kind = if head == "LtRel" { "lt" } else { "le" };
                        for (hname, hkind, hl, hr) in &hyps.order_lean {
                            if hkind == kind && *hl == ls && *hr == rs {
                                return Ok(hname.clone());
                            }
                        }
                    }
                    ("RangeFact", [e, lo_id, hi_id]) => {
                        let es = term_to_lean(dag, *e)?;
                        let lo = term_to_i64(dag, *lo_id)?;
                        let hi = term_to_i64(dag, *hi_id)?;
                        for (hname, he, hlo, hhi) in &hyps.range_lean {
                            if *he == es && *hlo == lo && *hhi == hi {
                                return Ok(hname.clone());
                            }
                        }
                    }
                    ("BitFact", [e]) => {
                        let es = term_to_lean(dag, *e)?;
                        for (hname, he) in &hyps.bit_lean {
                            if *he == es {
                                return Ok(hname.clone());
                            }
                        }
                    }
                    ("GridFact", [e, k_id]) => {
                        let es = term_to_lean(dag, *e)?;
                        let k = term_to_i64(dag, *k_id)?;
                        for (hname, he, hk) in &hyps.grid_lean {
                            if *he == es && i64::from(*hk) == k {
                                return Ok(hname.clone());
                            }
                        }
                        // Seeded constant grid fact: `GridFact (Lit c) k`
                        if let Term::App(ch, cargs) = dag.get(*e) {
                            if ch == "Lit" && cargs.len() == 1 {
                                let c = term_to_i64(dag, cargs[0])?;
                                if (0..=63).contains(&k) {
                                    let ku = k as u32;
                                    let div = 1i128 << ku;
                                    let q = (c as i128) / div;
                                    if q * div == (c as i128) {
                                        return Ok(format!("(⟨({q}), by decide⟩ : ((2 : Int) ^ ({ku} : Nat)) ∣ BitVec.toInt (BitVec.ofInt 64 ({c})))"));
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Err(format!("unmatched fact Fiat: {:?}", dag.get(proof.lhs())))
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } => {
            rules_used.insert(name.clone());
            let sub_lean = |k: &str| -> Result<String, String> {
                let tid = substitution
                    .get(k)
                    .copied()
                    .ok_or_else(|| format!("fact rule `{name}` missing `{k}`"))?;
                term_to_lean(dag, tid)
            };
            let sub_i64 = |k: &str| -> Result<i64, String> {
                let tid = substitution
                    .get(k)
                    .copied()
                    .ok_or_else(|| format!("fact rule `{name}` missing `{k}`"))?;
                term_to_i64(dag, tid)
            };
            match name.as_str() {
                "order_lt_implies_le" => {
                    let p = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[0],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.le_of_lt {p})"))
                }
                "order_lt_trans" => {
                    let p1 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[0],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[1],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_trans {p1} {p2})"))
                }
                "order_le_trans" => {
                    let p1 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[0],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[1],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.le_trans {p1} {p2})"))
                }
                "order_lt_le_trans" => {
                    let p1 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[0],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[1],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_of_lt_of_le {p1} {p2})"))
                }
                "order_le_lt_trans" => {
                    let p1 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[0],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    let p2 = lower_fact_proof_to_lean(
                        store,
                        premise_proofs[1],
                        hyps,
                        rules_used,
                        depth + 1,
                    )?;
                    Ok(format!("(Int.lt_of_le_of_lt {p1} {p2})"))
                }
                "range_const" => {
                    let e = sub_lean("e")?;
                    let k = sub_i64("k")?;
                    let pat = format!("(BitVec.ofInt 64 ({k}))");
                    let base = format!(
                        "(⟨by decide, by decide⟩ : ({k} : Int) ≤ BitVec.toInt {pat} ∧ BitVec.toInt {pat} ≤ ({k} : Int))"
                    );
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("({k} : Int) ≤ _v.toInt ∧ _v.toInt ≤ ({k} : Int)"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "range_of_le" => {
                    let e = sub_lean("e")?;
                    let lo = sub_i64("lo")?;
                    let hi = sub_i64("hi")?;
                    let les = find_fact_premises(store, premise_proofs, "LeRel");
                    if les.len() < 2 {
                        return Err("range_of_le missing LeRel premises".to_string());
                    }
                    let p1 = lower_fact_proof_to_lean(store, les[0], hyps, rules_used, depth + 1)?;
                    let p2 = lower_fact_proof_to_lean(store, les[1], hyps, rules_used, depth + 1)?;
                    Ok(format!(
                        "(bv64_range_of_le {e} ({lo}) ({hi}) {p1} {p2} (by decide) (by decide) (by decide) (by decide))"
                    ))
                }
                "le_lo_of_range" => {
                    let e = sub_lean("e")?;
                    let lo = sub_i64("lo")?;
                    let hi = sub_i64("hi")?;
                    let rpid = find_fact_premise(store, premise_proofs, "RangeFact")
                        .ok_or_else(|| "le_lo_of_range missing RangeFact".to_string())?;
                    let pr = lower_fact_proof_to_lean(store, rpid, hyps, rules_used, depth + 1)?;
                    Ok(format!(
                        "(bv64_le_lo_of_range {e} ({lo}) ({hi}) {pr} (by decide) (by decide))"
                    ))
                }
                "le_hi_of_range" => {
                    let e = sub_lean("e")?;
                    let lo = sub_i64("lo")?;
                    let hi = sub_i64("hi")?;
                    let rpid = find_fact_premise(store, premise_proofs, "RangeFact")
                        .ok_or_else(|| "le_hi_of_range missing RangeFact".to_string())?;
                    let pr = lower_fact_proof_to_lean(store, rpid, hyps, rules_used, depth + 1)?;
                    Ok(format!(
                        "(bv64_le_hi_of_range {e} ({lo}) ({hi}) {pr} (by decide) (by decide))"
                    ))
                }
                "range_add" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let (lo1, hi1, lo2, hi2) = (
                        sub_i64("lo1")?,
                        sub_i64("hi1")?,
                        sub_i64("lo2")?,
                        sub_i64("hi2")?,
                    );
                    let rs = find_fact_premises(store, premise_proofs, "RangeFact");
                    if rs.len() < 2 {
                        return Err("range_add missing RangeFact premises".to_string());
                    }
                    let pa = lower_fact_proof_to_lean(store, rs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, rs[1], hyps, rules_used, depth + 1)?;
                    let lo_sum = lo1 + lo2;
                    let hi_sum = hi1 + hi2;
                    let pat = format!("({a} + {b})");
                    let base = format!(
                        "(bv64_range_add {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) {pa} {pb} (by decide) (by decide))"
                    );
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("({lo_sum} : Int) ≤ _v.toInt ∧ _v.toInt ≤ ({hi_sum} : Int)"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "range_sub" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let (lo1, hi1, lo2, hi2) = (
                        sub_i64("lo1")?,
                        sub_i64("hi1")?,
                        sub_i64("lo2")?,
                        sub_i64("hi2")?,
                    );
                    let rs = find_fact_premises(store, premise_proofs, "RangeFact");
                    if rs.len() < 2 {
                        return Err("range_sub missing RangeFact premises".to_string());
                    }
                    let pa = lower_fact_proof_to_lean(store, rs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, rs[1], hyps, rules_used, depth + 1)?;
                    let lo_res = lo1 - hi2;
                    let hi_res = hi1 - lo2;
                    let pat = format!("({a} - {b})");
                    let base = format!(
                        "(bv64_range_sub {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) {pa} {pb} (by decide) (by decide))"
                    );
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("({lo_res} : Int) ≤ _v.toInt ∧ _v.toInt ≤ ({hi_res} : Int)"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "range_mul" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let (lo1, hi1, lo2, hi2) = (
                        sub_i64("lo1")?,
                        sub_i64("hi1")?,
                        sub_i64("lo2")?,
                        sub_i64("hi2")?,
                    );
                    let rs = find_fact_premises(store, premise_proofs, "RangeFact");
                    if rs.len() < 2 {
                        return Err("range_mul missing RangeFact premises".to_string());
                    }
                    let pa = lower_fact_proof_to_lean(store, rs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, rs[1], hyps, rules_used, depth + 1)?;
                    let corners = [lo1 * lo2, lo1 * hi2, hi1 * lo2, hi1 * hi2];
                    let lo_p = *corners.iter().min().unwrap();
                    let hi_p = *corners.iter().max().unwrap();
                    let pat = format!("({a} * {b})");
                    let base = if lo1 >= 0 && lo2 >= 0 {
                        format!(
                            "(bv64_range_mul_nonneg {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) ({lo_p}) ({hi_p}) {pa} {pb} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))"
                        )
                    } else {
                        format!(
                            "(bv64_range_mul {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) ({lo_p}) ({hi_p}) {pa} {pb} ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide))"
                        )
                    };
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("({lo_p} : Int) ≤ _v.toInt ∧ _v.toInt ≤ ({hi_p} : Int)"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "lt_of_ranges" => {
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let (lo1, hi1, lo2, hi2) = (
                        sub_i64("lo1")?,
                        sub_i64("hi1")?,
                        sub_i64("lo2")?,
                        sub_i64("hi2")?,
                    );
                    let rs = find_fact_premises(store, premise_proofs, "RangeFact");
                    let pa = lower_fact_proof_to_lean(store, rs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, rs[1], hyps, rules_used, depth + 1)?;
                    Ok(format!(
                        "(bv64_lt_of_ranges {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) {pa} {pb} (by decide))"
                    ))
                }
                "le_of_ranges" => {
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let (lo1, hi1, lo2, hi2) = (
                        sub_i64("lo1")?,
                        sub_i64("hi1")?,
                        sub_i64("lo2")?,
                        sub_i64("hi2")?,
                    );
                    let rs = find_fact_premises(store, premise_proofs, "RangeFact");
                    let pa = lower_fact_proof_to_lean(store, rs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, rs[1], hyps, rules_used, depth + 1)?;
                    Ok(format!(
                        "(bv64_le_of_ranges {a} {b} ({lo1}) ({hi1}) ({lo2}) ({hi2}) {pa} {pb} (by decide))"
                    ))
                }
                "bit_zero" => {
                    let e = sub_lean("e")?;
                    let pat = "(BitVec.ofInt 64 (0))";
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        pat,
                        &e,
                        "_v = BitVec.ofInt 64 0 ∨ _v = BitVec.ofInt 64 1",
                        "(Or.inl rfl)".to_string(),
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "bit_one" => {
                    let e = sub_lean("e")?;
                    let pat = "(BitVec.ofInt 64 (1))";
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        pat,
                        &e,
                        "_v = BitVec.ofInt 64 0 ∨ _v = BitVec.ofInt 64 1",
                        "(Or.inr rfl)".to_string(),
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "bit_to_range" => {
                    let e = sub_lean("e")?;
                    let bpid = find_fact_premise(store, premise_proofs, "BitFact")
                        .ok_or_else(|| "bit_to_range missing BitFact".to_string())?;
                    let pb = lower_fact_proof_to_lean(store, bpid, hyps, rules_used, depth + 1)?;
                    Ok(format!("(bv64_bit_to_range {e} {pb})"))
                }
                "range_to_bit" => {
                    let e = sub_lean("e")?;
                    let rpid = find_fact_premise(store, premise_proofs, "RangeFact")
                        .ok_or_else(|| "range_to_bit missing RangeFact".to_string())?;
                    let pr = lower_fact_proof_to_lean(store, rpid, hyps, rules_used, depth + 1)?;
                    Ok(format!("(bv64_bit_of_range {e} {pr})"))
                }
                "bit_mul_bit" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let bs = find_fact_premises(store, premise_proofs, "BitFact");
                    if bs.len() < 2 {
                        return Err("bit_mul_bit missing BitFact premises".to_string());
                    }
                    let pa = lower_fact_proof_to_lean(store, bs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, bs[1], hyps, rules_used, depth + 1)?;
                    let pat = format!("({a} * {b})");
                    let base = format!("(bv64_bit_mul {a} {b} {pa} {pb})");
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        "_v = BitVec.ofInt 64 0 ∨ _v = BitVec.ofInt 64 1",
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "grid_add" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let k1 = sub_i64("k1")?;
                    let k2 = sub_i64("k2")?;
                    let k = k1.min(k2);
                    let gs = find_fact_premises(store, premise_proofs, "GridFact");
                    let pa0 = lower_fact_proof_to_lean(store, gs[0], hyps, rules_used, depth + 1)?;
                    let pb0 = lower_fact_proof_to_lean(store, gs[1], hyps, rules_used, depth + 1)?;
                    let pa = if k1 == k {
                        pa0
                    } else {
                        format!(
                            "(bv64_grid_coarsen {a} ({k1} : Nat) ({k} : Nat) (by decide) {pa0})"
                        )
                    };
                    let pb = if k2 == k {
                        pb0
                    } else {
                        format!(
                            "(bv64_grid_coarsen {b} ({k2} : Nat) ({k} : Nat) (by decide) {pb0})"
                        )
                    };
                    let pat = format!("({a} + {b})");
                    let base = format!("(bv64_grid_add {a} {b} ({k} : Nat) (by decide) {pa} {pb})");
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("((2 : Int) ^ ({k} : Nat)) ∣ _v.toInt"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "grid_sub" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let k1 = sub_i64("k1")?;
                    let k2 = sub_i64("k2")?;
                    let k = k1.min(k2);
                    let gs = find_fact_premises(store, premise_proofs, "GridFact");
                    let pa0 = lower_fact_proof_to_lean(store, gs[0], hyps, rules_used, depth + 1)?;
                    let pb0 = lower_fact_proof_to_lean(store, gs[1], hyps, rules_used, depth + 1)?;
                    let pa = if k1 == k {
                        pa0
                    } else {
                        format!(
                            "(bv64_grid_coarsen {a} ({k1} : Nat) ({k} : Nat) (by decide) {pa0})"
                        )
                    };
                    let pb = if k2 == k {
                        pb0
                    } else {
                        format!(
                            "(bv64_grid_coarsen {b} ({k2} : Nat) ({k} : Nat) (by decide) {pb0})"
                        )
                    };
                    let pat = format!("({a} - {b})");
                    let base = format!("(bv64_grid_sub {a} {b} ({k} : Nat) (by decide) {pa} {pb})");
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("((2 : Int) ^ ({k} : Nat)) ∣ _v.toInt"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "grid_mul_combine" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let k1 = sub_i64("k1")?;
                    let k2 = sub_i64("k2")?;
                    let k3 = (k1 + k2).min(63);
                    let gs = find_fact_premises(store, premise_proofs, "GridFact");
                    let pa = lower_fact_proof_to_lean(store, gs[0], hyps, rules_used, depth + 1)?;
                    let pb = lower_fact_proof_to_lean(store, gs[1], hyps, rules_used, depth + 1)?;
                    let pat = format!("({a} * {b})");
                    let base = format!(
                        "(bv64_grid_mul_combine {a} {b} ({k1} : Nat) ({k2} : Nat) ({k3} : Nat) (by decide) (by decide) {pa} {pb})"
                    );
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("((2 : Int) ^ ({k3} : Nat)) ∣ _v.toInt"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "grid_mul_left" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let k = sub_i64("k")?;
                    let gpid = find_fact_premise(store, premise_proofs, "GridFact")
                        .ok_or_else(|| "grid_mul_left missing GridFact".to_string())?;
                    let pa = lower_fact_proof_to_lean(store, gpid, hyps, rules_used, depth + 1)?;
                    let pat = format!("({a} * {b})");
                    let base = format!("(bv64_grid_mul_left {a} {b} ({k} : Nat) (by decide) {pa})");
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("((2 : Int) ^ ({k} : Nat)) ∣ _v.toInt"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                "grid_mul_right" => {
                    let e = sub_lean("e")?;
                    let a = sub_lean("a")?;
                    let b = sub_lean("b")?;
                    let k = sub_i64("k")?;
                    let gpid = find_fact_premise(store, premise_proofs, "GridFact")
                        .ok_or_else(|| "grid_mul_right missing GridFact".to_string())?;
                    let pb = lower_fact_proof_to_lean(store, gpid, hyps, rules_used, depth + 1)?;
                    let pat = format!("({a} * {b})");
                    let base =
                        format!("(bv64_grid_mul_right {a} {b} ({k} : Nat) (by decide) {pb})");
                    rewrite_expr_prop(
                        store,
                        premise_proofs,
                        &pat,
                        &e,
                        &format!("((2 : Int) ^ ({k} : Nat)) ∣ _v.toInt"),
                        base,
                        hyps,
                        rules_used,
                        depth + 1,
                    )
                }
                _ => Err(format!("unsupported fact rule `{name}`")),
            }
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_s = lower_fact_proof_to_lean(store, *base, hyps, rules_used, depth + 1)?;
            let eq_s = lower_proof_to_lean(store, *child_proof, hyps, rules_used, depth + 1)?;
            let (op_head, args) = match dag.get(base_p.rhs()) {
                Term::App(h, a) => (h.as_str(), a.as_slice()),
                other => return Err(format!("unexpected fact Congr term: {other:?}")),
            };
            let motive = match (op_head, args, *child_index) {
                ("LtRel", [_, b], 0) => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt _v < BitVec.toInt {})",
                    term_to_lean(dag, *b)?
                ),
                ("LtRel", [a, _], 1) => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt {} < BitVec.toInt _v)",
                    term_to_lean(dag, *a)?
                ),
                ("LeRel", [_, b], 0) => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt _v ≤ BitVec.toInt {})",
                    term_to_lean(dag, *b)?
                ),
                ("LeRel", [a, _], 1) => format!(
                    "(fun _v : BitVec 64 => BitVec.toInt {} ≤ BitVec.toInt _v)",
                    term_to_lean(dag, *a)?
                ),
                ("RangeFact", [_, lo_id, hi_id], 0) => format!(
                    "(fun _v : BitVec 64 => ({} : Int) ≤ BitVec.toInt _v ∧ BitVec.toInt _v ≤ ({} : Int))",
                    term_to_i64(dag, *lo_id)?,
                    term_to_i64(dag, *hi_id)?
                ),
                ("BitFact", [_], 0) => {
                    "(fun _v : BitVec 64 => _v = BitVec.ofInt 64 0 ∨ _v = BitVec.ofInt 64 1)"
                        .to_string()
                }
                ("GridFact", [_, k_id], 0) => format!(
                    "(fun _v : BitVec 64 => ((2 : Int) ^ ({} : Nat)) ∣ BitVec.toInt _v)",
                    term_to_i64(dag, *k_id)?
                ),
                _ => {
                    return Err(format!(
                        "invalid fact Congr head `{op_head}` child index {child_index}"
                    ));
                }
            };
            Ok(format!(
                "(@Eq.subst (BitVec 64) {motive} _ _ {eq_s} {base_s})"
            ))
        }
        Justification::Trans(p1, p2) => {
            let first = store.get(*p1);
            if first.lhs() == first.rhs() {
                lower_fact_proof_to_lean(store, *p2, hyps, rules_used, depth + 1)
            } else {
                lower_fact_proof_to_lean(store, *p1, hyps, rules_used, depth + 1)
            }
        }
        Justification::Sym(inner) => {
            lower_fact_proof_to_lean(store, *inner, hyps, rules_used, depth + 1)
        }
        other => Err(format!("unsupported fact justification: {other:?}")),
    }
}

fn preuse_symm(lhs: &str, proof: &str) -> String {
    format!("(subst (motive (_v I64) (eq _v {lhs})) {proof} (refl {lhs}))")
}

fn preuse_trans(lhs: &str, p1: &str, p2: &str) -> String {
    format!("(subst (motive (_v I64) (eq {lhs} _v)) {p2} {p1})")
}

fn lower_rule_to_preuse(
    name: &str,
    lookup: &dyn Fn(&str) -> Option<TermId>,
    dag: &TermDag,
    lemma_mod: Option<&str>,
    rules_used: &mut BTreeSet<String>,
) -> Result<(String, String, String), String> {
    rules_used.insert(name.to_string());
    let arg = |k: &str| -> Result<String, String> {
        let tid = lookup(k).ok_or_else(|| format!("rule `{name}` missing substitution `{k}`"))?;
        term_to_preuse(dag, tid)
    };
    let lm = lemma_mod.unwrap_or("bv64-algebra@1");
    let (pl, pr, proof) = match name {
        "bv64_add_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(add {a} {b})"),
                format!("(add {b} {a})"),
                format!("(bv-add-comm {a} {b})"),
            )
        }
        "bv64_add_assoc_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(add (add {a} {b}) {c})"),
                format!("(add {a} (add {b} {c}))"),
                format!("(bv-add-assoc {a} {b} {c})"),
            )
        }
        "bv64_add_assoc_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(add (add {a} {b}) {c})");
            let r = format!("(add {a} (add {b} {c}))");
            (
                r,
                l.clone(),
                preuse_symm(&l, &format!("(bv-add-assoc {a} {b} {c})")),
            )
        }
        "bv64_mul_add_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(mul {a} (add {b} {c}))"),
                format!("(add (mul {a} {b}) (mul {a} {c}))"),
                format!("(bv-mul-add {a} {b} {c})"),
            )
        }
        "bv64_mul_add_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(mul {a} (add {b} {c}))");
            let r = format!("(add (mul {a} {b}) (mul {a} {c}))");
            (
                r,
                l.clone(),
                preuse_symm(&l, &format!("(bv-mul-add {a} {b} {c})")),
            )
        }
        "bv64_mul_comm" => {
            let (a, b) = (arg("a")?, arg("b")?);
            (
                format!("(mul {a} {b})"),
                format!("(mul {b} {a})"),
                format!("(apply (apply (use {lm}.mul-comm) {a}) {b})"),
            )
        }
        "bv64_add_mul_ltr" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            (
                format!("(mul (add {a} {b}) {c})"),
                format!("(add (mul {a} {c}) (mul {b} {c}))"),
                format!("(apply (apply (apply (use {lm}.add-mul) {a}) {b}) {c})"),
            )
        }
        "bv64_add_mul_rtl" => {
            let (a, b, c) = (arg("a")?, arg("b")?, arg("c")?);
            let l = format!("(mul (add {a} {b}) {c})");
            let r = format!("(add (mul {a} {c}) (mul {b} {c}))");
            let p = format!("(apply (apply (apply (use {lm}.add-mul) {a}) {b}) {c})");
            (r, l.clone(), preuse_symm(&l, &p))
        }
        "bv64_add_zero" => {
            let a = arg("a")?;
            (
                format!("(add {a} 0)"),
                a.clone(),
                format!("(apply (use {lm}.add-zero) {a})"),
            )
        }
        "bv64_mul_one" => {
            let a = arg("a")?;
            (
                format!("(mul {a} 1)"),
                a.clone(),
                format!("(apply (use {lm}.mul-one) {a})"),
            )
        }
        other => return Err(format!("rule `{other}` is not in the preuse-r3 slice")),
    };
    Ok((pl, pr, proof))
}

fn lower_proof_to_preuse(
    store: &ProofStore,
    pid: ProofId,
    eq_hyps: &[(String, String, String)],
    lemma_mod: Option<&str>,
    rules_used: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if depth > 256 {
        return Err("proof recursion depth exceeded".to_string());
    }
    let proof = store.get(pid);
    let dag = store.term_dag();
    let lhs = proof.lhs();
    let rhs = proof.rhs();
    let ls = term_to_preuse(dag, lhs)?;
    if lhs == rhs {
        return Ok(format!("(refl {ls})"));
    }
    match proof.justification() {
        Justification::Fiat => {
            let rs = term_to_preuse(dag, rhs)?;
            if ls == rs {
                return Ok(format!("(refl {ls})"));
            }
            for (hname, hl, hr) in eq_hyps {
                if *hl == ls && *hr == rs {
                    return Ok(format!("(use {hname})"));
                }
                if *hl == rs && *hr == ls {
                    return Ok(preuse_symm(hl, &format!("(use {hname})")));
                }
            }
            Err(format!("unexpected Fiat equality `{ls} = {rs}`"))
        }
        Justification::Sym(inner) => {
            let inner_p = store.get(*inner);
            let inner_lhs = term_to_preuse(dag, inner_p.lhs())?;
            let inner_s =
                lower_proof_to_preuse(store, *inner, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            Ok(preuse_symm(&inner_lhs, &inner_s))
        }
        Justification::Trans(p1, p2) => {
            let s1 = lower_proof_to_preuse(store, *p1, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            let s2 = lower_proof_to_preuse(store, *p2, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            Ok(preuse_trans(&ls, &s1, &s2))
        }
        Justification::Congr {
            proof: base,
            child_index,
            child_proof,
        } => {
            let base_p = store.get(*base);
            let base_lhs = term_to_preuse(dag, base_p.lhs())?;
            let base_s =
                lower_proof_to_preuse(store, *base, eq_hyps, lemma_mod, rules_used, depth + 1)?;
            let child_s = lower_proof_to_preuse(
                store,
                *child_proof,
                eq_hyps,
                lemma_mod,
                rules_used,
                depth + 1,
            )?;
            let motive_rhs = match dag.get(base_p.rhs()) {
                Term::App(head, args) => match (head.as_str(), args.as_slice(), *child_index) {
                    ("Add", [_, b], 0) => format!("(add _v {})", term_to_preuse(dag, *b)?),
                    ("Add", [a, _], 1) => format!("(add {} _v)", term_to_preuse(dag, *a)?),
                    ("Sub", [_, b], 0) => format!("(sub _v {})", term_to_preuse(dag, *b)?),
                    ("Sub", [a, _], 1) => format!("(sub {} _v)", term_to_preuse(dag, *a)?),
                    ("Mul", [_, b], 0) => format!("(mul _v {})", term_to_preuse(dag, *b)?),
                    ("Mul", [a, _], 1) => format!("(mul {} _v)", term_to_preuse(dag, *a)?),
                    _ => return Err(format!("unsupported Congr head `{head}`")),
                },
                other => return Err(format!("unexpected Congr rhs term: {other:?}")),
            };
            Ok(format!(
                "(subst (motive (_v I64) (eq {base_lhs} {motive_rhs})) {child_s} {base_s})"
            ))
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } => {
            let (pat_l, pat_r, rule_eq) = lower_rule_to_preuse(
                name,
                &|k| substitution.get(k).copied(),
                dag,
                lemma_mod,
                rules_used,
            )?;
            let rs = term_to_preuse(dag, rhs)?;
            let (chain_l, chain_r, chain_proof) = if let Some(&prem_id) = premise_proofs.first() {
                let prem = store.get(prem_id);
                let pl = term_to_preuse(dag, prem.lhs())?;
                let pr = term_to_preuse(dag, prem.rhs())?;
                if pl == pr {
                    (pat_l, pat_r, rule_eq)
                } else if pr == pat_l {
                    let ps = lower_proof_to_preuse(
                        store,
                        prem_id,
                        eq_hyps,
                        lemma_mod,
                        rules_used,
                        depth + 1,
                    )?;
                    (pl.clone(), pat_r, preuse_trans(&pl, &ps, &rule_eq))
                } else if pl == pat_l {
                    let ps = lower_proof_to_preuse(
                        store,
                        prem_id,
                        eq_hyps,
                        lemma_mod,
                        rules_used,
                        depth + 1,
                    )?;
                    let sym_p = preuse_symm(&pl, &ps);
                    (pr.clone(), pat_r, preuse_trans(&pr, &sym_p, &rule_eq))
                } else {
                    (pat_l, pat_r, rule_eq)
                }
            } else {
                (pat_l, pat_r, rule_eq)
            };
            if ls == chain_l && rs == chain_r {
                Ok(chain_proof)
            } else if ls == chain_r && rs == chain_l {
                Ok(preuse_symm(&chain_l, &chain_proof))
            } else {
                Err(format!(
                    "preuse rule `{name}` orientation mismatch: expected `{ls} = {rs}`, built `{chain_l} = {chain_r}`"
                ))
            }
        }
        other => Err(format!("unsupported ProofStore justification: {other:?}")),
    }
}

fn count_enodes(egraph: &mut EGraph) -> usize {
    match egraph.parse_and_run_program(None, "(print-size)") {
        Ok(outputs) => outputs
            .into_iter()
            .filter_map(|o| match o {
                CommandOutput::PrintAllFunctionsSize(v) => {
                    Some(v.into_iter().map(|(_, n)| n).sum::<usize>())
                }
                _ => None,
            })
            .sum(),
        Err(_) => 0,
    }
}

pub struct SingleProofResult {
    pub lean_term: String,
    pub uses_datalog_helpers: bool,
    pub rules_used: Vec<String>,
    pub iterations: usize,
    pub enodes: usize,
}

fn needs_datalog_theories(goal: &ProofGoal, hypotheses: &[Hypothesis]) -> bool {
    if matches!(
        goal,
        ProofGoal::InRange { .. }
            | ProofGoal::IsBit { .. }
            | ProofGoal::OnGrid { .. }
            | ProofGoal::Lt { .. }
            | ProofGoal::Le { .. }
    ) {
        return true;
    }
    hypotheses.iter().any(|h| {
        matches!(
            h,
            Hypothesis::InRange { .. } | Hypothesis::IsBit { .. } | Hypothesis::OnGrid { .. }
        )
    })
}

/// Core reusable `EGG-P1` solver for a single Lean 4.35 goal (used by both `egg-p1` and `contract-prove`).
pub fn prove_goal_to_lean(
    goal: &ProofGoal,
    hypotheses: &[Hypothesis],
    budgets: &Budgets,
) -> Result<SingleProofResult, (String, String)> {
    // Handle trivial reflexivity for Le directly
    if let ProofGoal::Le { lhs, rhs } = goal {
        if lhs == rhs {
            return Ok(SingleProofResult {
                lean_term: format!("(Int.le_refl (BitVec.toInt {}))", expr_to_lean(lhs)),
                uses_datalog_helpers: false,
                rules_used: vec![],
                iterations: 0,
                enodes: 0,
            });
        }
    }

    let mut egraph = EGraph::new_with_proofs();
    let enable_datalog = needs_datalog_theories(goal, hypotheses);
    if let Err(err) = egraph.parse_and_run_program(None, BITVEC64_PRELUDE) {
        return Err((
            "producer-internal".into(),
            format!("egglog prelude failed: {err}"),
        ));
    }
    if enable_datalog {
        if let Err(err) = egraph.parse_and_run_program(None, DATALOG_THEORIES_PRELUDE) {
            return Err((
                "producer-internal".into(),
                format!("egglog datalog prelude failed: {err}"),
            ));
        }
    }

    let mut hyps = HypIndex {
        eq_lean: Vec::new(),
        order_lean: Vec::new(),
        range_lean: Vec::new(),
        bit_lean: Vec::new(),
        grid_lean: Vec::new(),
    };
    let mut lits = BTreeSet::new();
    let mut setup = String::new();

    for hyp in hypotheses {
        match hyp {
            Hypothesis::Eq { name, lhs, rhs } => {
                collect_lits(lhs, &mut lits);
                collect_lits(rhs, &mut lits);
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(union {le} {re})\n"));
                hyps.eq_lean
                    .push((name.clone(), expr_to_lean(lhs), expr_to_lean(rhs)));
            }
            Hypothesis::Lt { name, lhs, rhs } => {
                collect_lits(lhs, &mut lits);
                collect_lits(rhs, &mut lits);
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(LtRel {le} {re})\n"));
                hyps.order_lean.push((
                    name.clone(),
                    "lt".to_string(),
                    expr_to_lean(lhs),
                    expr_to_lean(rhs),
                ));
            }
            Hypothesis::Le { name, lhs, rhs } => {
                collect_lits(lhs, &mut lits);
                collect_lits(rhs, &mut lits);
                let le = expr_to_egglog(lhs);
                let re = expr_to_egglog(rhs);
                setup.push_str(&format!("(LeRel {le} {re})\n"));
                hyps.order_lean.push((
                    name.clone(),
                    "le".to_string(),
                    expr_to_lean(lhs),
                    expr_to_lean(rhs),
                ));
            }
            Hypothesis::InRange { name, expr, lo, hi } => {
                collect_lits(expr, &mut lits);
                let ee = expr_to_egglog(expr);
                setup.push_str(&format!("(RangeFact {ee} {lo} {hi})\n"));
                hyps.range_lean
                    .push((name.clone(), expr_to_lean(expr), *lo, *hi));
            }
            Hypothesis::IsBit { name, expr } => {
                collect_lits(expr, &mut lits);
                let ee = expr_to_egglog(expr);
                setup.push_str(&format!("(BitFact {ee})\n"));
                hyps.bit_lean.push((name.clone(), expr_to_lean(expr)));
            }
            Hypothesis::OnGrid { name, expr, log2 } => {
                collect_lits(expr, &mut lits);
                let ee = expr_to_egglog(expr);
                setup.push_str(&format!("(GridFact {ee} {log2})\n"));
                hyps.grid_lean
                    .push((name.clone(), expr_to_lean(expr), *log2));
            }
        }
    }

    let goal_trigger = match goal {
        ProofGoal::Eq { lhs, rhs } => {
            collect_lits(lhs, &mut lits);
            collect_lits(rhs, &mut lits);
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            format!("(rule ((= {le} {re})) ((GoalReached)) :name \"goal_done\")\n")
        }
        ProofGoal::Lt { lhs, rhs } => {
            collect_lits(lhs, &mut lits);
            collect_lits(rhs, &mut lits);
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            format!("(rule ((LtRel {le} {re})) ((GoalReached)) :name \"goal_done\")\n")
        }
        ProofGoal::Le { lhs, rhs } => {
            collect_lits(lhs, &mut lits);
            collect_lits(rhs, &mut lits);
            let le = expr_to_egglog(lhs);
            let re = expr_to_egglog(rhs);
            setup.push_str(&format!("(let __goal_lhs {le})\n(let __goal_rhs {re})\n"));
            format!(
                "(rule ((LeRel {le} {re})) ((GoalReached)) :name \"goal_done\")\n(rule ((= {le} {re})) ((GoalReached)) :name \"goal_le_eq\")\n"
            )
        }
        ProofGoal::InRange { expr, lo, hi } => {
            collect_lits(expr, &mut lits);
            let ee = expr_to_egglog(expr);
            setup.push_str(&format!("(let __goal_expr {ee})\n"));
            format!(
                "(rule ((RangeFact {ee} rlo rhi) (<= {lo} rlo) (<= rhi {hi})) ((GoalReached)) :name \"goal_range_done\")\n"
            )
        }
        ProofGoal::IsBit { expr } => {
            collect_lits(expr, &mut lits);
            let ee = expr_to_egglog(expr);
            setup.push_str(&format!("(let __goal_expr {ee})\n"));
            format!("(rule ((BitFact {ee})) ((GoalReached)) :name \"goal_done\")\n")
        }
        ProofGoal::OnGrid { expr, log2 } => {
            collect_lits(expr, &mut lits);
            let ee = expr_to_egglog(expr);
            setup.push_str(&format!("(let __goal_expr {ee})\n"));
            format!(
                "(rule ((GridFact {ee} rk) (<= {log2} rk)) ((GoalReached)) :name \"goal_grid_done\")\n"
            )
        }
    };

    if enable_datalog {
        for lit in &lits {
            let k = if *lit == 0 {
                63u32
            } else {
                lit.unsigned_abs().trailing_zeros().min(63)
            };
            if k > 0 {
                setup.push_str(&format!("(GridFact (Lit {lit}) {k})\n"));
            }
        }
    }
    setup.push_str(&goal_trigger);

    if let Err(err) = egraph.parse_and_run_program(None, &setup) {
        return Err((
            "producer-internal".into(),
            format!("egglog setup failed: {err}"),
        ));
    }

    let mut iterations = 0usize;
    let mut enodes = count_enodes(&mut egraph);
    let mut proved_pair: Option<(ProofStore, ProofId)> = None;

    for iter in 0..=budgets.max_iterations {
        if let Ok(outputs) = egraph.parse_and_run_program(None, "(prove-exists GoalReached)") {
            for out in outputs {
                if let CommandOutput::ProveExists {
                    proof_store,
                    proof_id,
                } = out
                {
                    proved_pair = Some((proof_store, proof_id));
                    break;
                }
            }
            if proved_pair.is_some() {
                break;
            }
        }
        if iter == budgets.max_iterations {
            break;
        }
        if enodes > budgets.max_enodes {
            return Err((
                "producer-exhausted".into(),
                format!(
                    "egglog enode budget exceeded ({enodes} > {})",
                    budgets.max_enodes
                ),
            ));
        }
        if let Err(err) = egraph.parse_and_run_program(None, "(run 1)") {
            return Err((
                "producer-internal".into(),
                format!("egglog run failed: {err}"),
            ));
        }
        iterations += 1;
        enodes = count_enodes(&mut egraph);
        if enodes > budgets.max_enodes {
            return Err((
                "producer-exhausted".into(),
                format!(
                    "egglog enode budget exceeded ({enodes} > {})",
                    budgets.max_enodes
                ),
            ));
        }
    }

    let Some((store, root_id)) = proved_pair else {
        return Err((
            "producer-exhausted".into(),
            format!(
                "goal not reached within {} iterations ({enodes} enodes)",
                budgets.max_iterations
            ),
        ));
    };

    let mut rules_used = BTreeSet::new();
    let mut uses_datalog_helpers = false;

    let lean_term = match store.get(root_id).justification() {
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } if name == "goal_range_done" => {
            uses_datalog_helpers = true;
            let ProofGoal::InRange { expr, lo, hi } = goal else {
                unreachable!()
            };
            let dag = store.term_dag();
            let rlo = term_to_i64(dag, *substitution.get("rlo").unwrap())
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            let rhi = term_to_i64(dag, *substitution.get("rhi").unwrap())
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            let rpid = find_fact_premise(&store, premise_proofs, "RangeFact")
                .ok_or_else(|| ("producer-trace-invalid".into(), "missing RangeFact".into()))?;
            let pr = lower_fact_proof_to_lean(&store, rpid, &hyps, &mut rules_used, 0)
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            if rlo == *lo && rhi == *hi {
                pr
            } else {
                format!(
                    "(bv64_range_weaken {} ({rlo}) ({rhi}) ({lo}) ({hi}) {pr} (by decide) (by decide))",
                    expr_to_lean(expr)
                )
            }
        }
        Justification::Rule {
            name,
            premise_proofs,
            substitution,
        } if name == "goal_grid_done" => {
            uses_datalog_helpers = true;
            let ProofGoal::OnGrid { expr, log2 } = goal else {
                unreachable!()
            };
            let dag = store.term_dag();
            let rk = term_to_i64(dag, *substitution.get("rk").unwrap())
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            let gpid = find_fact_premise(&store, premise_proofs, "GridFact")
                .ok_or_else(|| ("producer-trace-invalid".into(), "missing GridFact".into()))?;
            let pg = lower_fact_proof_to_lean(&store, gpid, &hyps, &mut rules_used, 0)
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            if rk == i64::from(*log2) {
                pg
            } else {
                format!(
                    "(bv64_grid_coarsen {} ({rk} : Nat) ({log2} : Nat) (by decide) {pg})",
                    expr_to_lean(expr)
                )
            }
        }
        Justification::Rule {
            name,
            premise_proofs,
            ..
        } if name == "goal_le_eq" && !premise_proofs.is_empty() => {
            let peq = lower_proof_to_lean(&store, premise_proofs[0], &hyps, &mut rules_used, 0)
                .map_err(|e| ("producer-trace-invalid".into(), e))?;
            format!("(Int.le_of_eq (congrArg BitVec.toInt {peq}))")
        }
        _ => {
            let premise_id = match store.get(root_id).justification() {
                Justification::Rule {
                    name,
                    premise_proofs,
                    ..
                } if name == "goal_done" && !premise_proofs.is_empty() => premise_proofs[0],
                _ => root_id,
            };
            match goal {
                ProofGoal::Eq { .. } => {
                    lower_proof_to_lean(&store, premise_id, &hyps, &mut rules_used, 0)
                        .map_err(|e| ("producer-trace-invalid".into(), e))?
                }
                ProofGoal::InRange { expr, lo, hi } => {
                    uses_datalog_helpers = true;
                    let pr =
                        lower_fact_proof_to_lean(&store, premise_id, &hyps, &mut rules_used, 0)
                            .map_err(|e| ("producer-trace-invalid".into(), e))?;
                    // Check if derived range was tighter than requested (lo, hi)
                    let dag = store.term_dag();
                    if let Term::App(h, args) = dag.get(store.get(premise_id).lhs()) {
                        if h == "RangeFact" && args.len() == 3 {
                            let rlo = term_to_i64(dag, args[1]).unwrap_or(*lo);
                            let rhi = term_to_i64(dag, args[2]).unwrap_or(*hi);
                            if rlo != *lo || rhi != *hi {
                                format!(
                                    "(bv64_range_weaken {} ({rlo}) ({rhi}) ({lo}) ({hi}) {pr} (by decide) (by decide))",
                                    expr_to_lean(expr)
                                )
                            } else {
                                pr
                            }
                        } else {
                            pr
                        }
                    } else {
                        pr
                    }
                }
                ProofGoal::OnGrid { expr, log2 } => {
                    uses_datalog_helpers = true;
                    let pg =
                        lower_fact_proof_to_lean(&store, premise_id, &hyps, &mut rules_used, 0)
                            .map_err(|e| ("producer-trace-invalid".into(), e))?;
                    let dag = store.term_dag();
                    if let Term::App(h, args) = dag.get(store.get(premise_id).lhs()) {
                        if h == "GridFact" && args.len() == 2 {
                            let rk = term_to_i64(dag, args[1]).unwrap_or(i64::from(*log2));
                            if rk != i64::from(*log2) {
                                format!(
                                    "(bv64_grid_coarsen {} ({rk} : Nat) ({log2} : Nat) (by decide) {pg})",
                                    expr_to_lean(expr)
                                )
                            } else {
                                pg
                            }
                        } else {
                            pg
                        }
                    } else {
                        pg
                    }
                }
                ProofGoal::Lt { .. } | ProofGoal::Le { .. } | ProofGoal::IsBit { .. } => {
                    let s = lower_fact_proof_to_lean(&store, premise_id, &hyps, &mut rules_used, 0)
                        .map_err(|e| ("producer-trace-invalid".into(), e))?;
                    if rules_used.iter().any(|r| {
                        r.starts_with("range_")
                            || r.starts_with("le_lo_")
                            || r.starts_with("le_hi_")
                            || r.starts_with("lt_of_ranges")
                            || r.starts_with("le_of_ranges")
                            || r.starts_with("bit_")
                            || r.starts_with("grid_")
                    }) {
                        uses_datalog_helpers = true;
                    }
                    s
                }
            }
        }
    };

    if rules_used.iter().any(|r| {
        r.starts_with("range_")
            || r.starts_with("le_lo_")
            || r.starts_with("le_hi_")
            || r.starts_with("lt_of_ranges")
            || r.starts_with("le_of_ranges")
            || r.starts_with("bit_")
            || r.starts_with("grid_")
    }) {
        uses_datalog_helpers = true;
    }

    Ok(SingleProofResult {
        lean_term,
        uses_datalog_helpers,
        rules_used: rules_used.into_iter().collect(),
        iterations,
        enodes,
    })
}

pub fn handle(req: &EggP1Request) -> Response {
    let start = Instant::now();
    if req.target != "mc1" && req.target != "preuse-r3" {
        return Response::unsupported(
            "outside-profile",
            format!(
                "unknown EGG-P1 target `{}`; expected `mc1` or `preuse-r3`",
                req.target
            ),
        );
    }

    // Step 1: Profile check BEFORE invoking egglog (EGG-CASE-05)
    let goal_exprs: Vec<&Expr> = match &req.goal {
        ProofGoal::Eq { lhs, rhs } | ProofGoal::Lt { lhs, rhs } | ProofGoal::Le { lhs, rhs } => {
            vec![lhs, rhs]
        }
        ProofGoal::InRange { expr, .. }
        | ProofGoal::IsBit { expr }
        | ProofGoal::OnGrid { expr, .. } => vec![expr],
    };
    for expr in goal_exprs {
        if let Err(msg) = check_expr_profile(expr, &req.target) {
            return Response::unsupported("outside-profile", msg);
        }
    }
    if let ProofGoal::OnGrid { log2, .. } = &req.goal {
        if *log2 > 63 {
            return Response::unsupported("outside-profile", "OnGrid log2 must be <= 63");
        }
    }
    for hyp in &req.hypotheses {
        let exprs: Vec<&Expr> = match hyp {
            Hypothesis::Eq { lhs, rhs, .. }
            | Hypothesis::Lt { lhs, rhs, .. }
            | Hypothesis::Le { lhs, rhs, .. } => vec![lhs, rhs],
            Hypothesis::InRange { expr, .. }
            | Hypothesis::IsBit { expr, .. }
            | Hypothesis::OnGrid { expr, .. } => vec![expr],
        };
        for e in exprs {
            if let Err(msg) = check_expr_profile(e, &req.target) {
                return Response::unsupported("outside-profile", msg);
            }
        }
        if let Hypothesis::OnGrid { log2, .. } = hyp {
            if *log2 > 63 {
                return Response::unsupported("outside-profile", "OnGrid log2 must be <= 63");
            }
        }
    }

    if req.target == "mc1" {
        let solved = match prove_goal_to_lean(&req.goal, &req.hypotheses, &req.budgets) {
            Ok(s) => s,
            Err((cat, msg)) => {
                return Response::unknown(
                    &cat,
                    msg,
                    ProducerStats {
                        iterations: 0,
                        enodes: 0,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        rules_used: vec![],
                    },
                );
            }
        };
        let mut binders = String::new();
        for v in &req.vars {
            binders.push_str(&format!(" ({v} : BitVec 64)"));
        }
        for hyp in &req.hypotheses {
            match hyp {
                Hypothesis::Eq { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : {} = {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
                Hypothesis::Lt { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : BitVec.toInt {} < BitVec.toInt {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
                Hypothesis::Le { name, lhs, rhs } => {
                    binders.push_str(&format!(
                        " ({name} : BitVec.toInt {} ≤ BitVec.toInt {})",
                        expr_to_lean(lhs),
                        expr_to_lean(rhs)
                    ));
                }
                Hypothesis::InRange { name, expr, lo, hi } => {
                    binders.push_str(&format!(
                        " ({name} : ({lo} : Int) ≤ BitVec.toInt {} ∧ BitVec.toInt {} ≤ ({hi} : Int))",
                        expr_to_lean(expr),
                        expr_to_lean(expr)
                    ));
                }
                Hypothesis::IsBit { name, expr } => {
                    binders.push_str(&format!(
                        " ({name} : {} = BitVec.ofInt 64 0 ∨ {} = BitVec.ofInt 64 1)",
                        expr_to_lean(expr),
                        expr_to_lean(expr)
                    ));
                }
                Hypothesis::OnGrid { name, expr, log2 } => {
                    binders.push_str(&format!(
                        " ({name} : ((2 : Int) ^ ({log2} : Nat)) ∣ BitVec.toInt {})",
                        expr_to_lean(expr)
                    ));
                }
            }
        }
        let goal_prop = match &req.goal {
            ProofGoal::Eq { lhs, rhs } => {
                format!("{} = {}", expr_to_lean(lhs), expr_to_lean(rhs))
            }
            ProofGoal::Lt { lhs, rhs } => format!(
                "BitVec.toInt {} < BitVec.toInt {}",
                expr_to_lean(lhs),
                expr_to_lean(rhs)
            ),
            ProofGoal::Le { lhs, rhs } => format!(
                "BitVec.toInt {} ≤ BitVec.toInt {}",
                expr_to_lean(lhs),
                expr_to_lean(rhs)
            ),
            ProofGoal::InRange { expr, lo, hi } => format!(
                "({lo} : Int) ≤ BitVec.toInt {} ∧ BitVec.toInt {} ≤ ({hi} : Int)",
                expr_to_lean(expr),
                expr_to_lean(expr)
            ),
            ProofGoal::IsBit { expr } => format!(
                "{} = BitVec.ofInt 64 0 ∨ {} = BitVec.ofInt 64 1",
                expr_to_lean(expr),
                expr_to_lean(expr)
            ),
            ProofGoal::OnGrid { expr, log2 } => format!(
                "((2 : Int) ^ ({log2} : Nat)) ∣ BitVec.toInt {}",
                expr_to_lean(expr)
            ),
        };
        let prefix = if solved.uses_datalog_helpers {
            emit_needed_datalog_helpers(&solved.lean_term)
        } else {
            String::new()
        };
        let lean_theorem = format!(
            "{prefix}theorem egg_p1_bridge{binders} : {goal_prop} :=\n  {}\n",
            solved.lean_term
        );
        return Response {
            schema: "noble-egglog-worker/v1".to_string(),
            status: "ok".to_string(),
            category: "checked-candidate".to_string(),
            message: None,
            lean_proof: Some(solved.lean_term),
            lean_theorem: Some(lean_theorem),
            preuse_term: None,
            ngraph_cert_steps: None,
            scoped_cert_steps: None,
            prune_unreachable: None,
            optimized_wire: None,
            wire_steps: None,
            cost_summary: None,
            babble_result: None,
            stats: ProducerStats {
                iterations: solved.iterations,
                enodes: solved.enodes,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: solved.rules_used,
            },
        };
    }

    // `preuse-r3` path
    let ProofGoal::Eq { lhs, rhs } = &req.goal else {
        return Response::unsupported(
            "outside-profile",
            "preuse-r3 term synthesis currently lowers equality bridges; use mc1 target for order/range/bit/grid",
        );
    };
    let mut egraph = EGraph::new_with_proofs();
    if let Err(err) = egraph.parse_and_run_program(None, PREUSE_PRELUDE) {
        return Response::unknown(
            "producer-internal",
            format!("egglog prelude failed: {err}"),
            ProducerStats::default(),
        );
    }
    let mut eq_hyps_preuse = Vec::new();
    let mut setup = String::new();
    for hyp in &req.hypotheses {
        if let Hypothesis::Eq {
            name,
            lhs: hl,
            rhs: hr,
        } = hyp
        {
            setup.push_str(&format!(
                "(union {} {})\n",
                expr_to_egglog(hl),
                expr_to_egglog(hr)
            ));
            eq_hyps_preuse.push((
                name.clone(),
                expr_to_preuse_direct(hl),
                expr_to_preuse_direct(hr),
            ));
        }
    }
    let le = expr_to_egglog(lhs);
    let re = expr_to_egglog(rhs);
    setup.push_str(&format!(
        "(let __goal_lhs {le})\n(let __goal_rhs {re})\n(rule ((= {le} {re})) ((GoalReached)) :name \"goal_done\")\n"
    ));
    if let Err(err) = egraph.parse_and_run_program(None, &setup) {
        return Response::unknown(
            "producer-internal",
            format!("egglog setup failed: {err}"),
            ProducerStats::default(),
        );
    }
    let mut iterations = 0usize;
    let mut enodes = count_enodes(&mut egraph);
    let mut proved_pair = None;
    for iter in 0..=req.budgets.max_iterations {
        if let Ok(outputs) = egraph.parse_and_run_program(None, "(prove-exists GoalReached)") {
            for out in outputs {
                if let CommandOutput::ProveExists {
                    proof_store,
                    proof_id,
                } = out
                {
                    proved_pair = Some((proof_store, proof_id));
                    break;
                }
            }
            if proved_pair.is_some() {
                break;
            }
        }
        if iter == req.budgets.max_iterations {
            break;
        }
        if enodes > req.budgets.max_enodes {
            return Response::unknown(
                "producer-exhausted",
                format!(
                    "egglog enode budget exceeded ({enodes} > {})",
                    req.budgets.max_enodes
                ),
                ProducerStats {
                    iterations,
                    enodes,
                    elapsed_ms: start.elapsed().as_millis() as u64,
                    rules_used: vec![],
                },
            );
        }
        if let Err(err) = egraph.parse_and_run_program(None, "(run 1)") {
            return Response::unknown(
                "producer-internal",
                format!("egglog run failed: {err}"),
                ProducerStats::default(),
            );
        }
        iterations += 1;
        enodes = count_enodes(&mut egraph);
    }
    let Some((store, root_id)) = proved_pair else {
        return Response::unknown(
            "producer-exhausted",
            format!(
                "goal not reached within {} iterations ({enodes} enodes)",
                req.budgets.max_iterations
            ),
            ProducerStats {
                iterations,
                enodes,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: vec![],
            },
        );
    };
    let premise_id = match store.get(root_id).justification() {
        Justification::Rule {
            name,
            premise_proofs,
            ..
        } if name == "goal_done" && !premise_proofs.is_empty() => premise_proofs[0],
        _ => root_id,
    };
    let mut rules_used = BTreeSet::new();
    match lower_proof_to_preuse(
        &store,
        premise_id,
        &eq_hyps_preuse,
        req.lemma_module.as_deref(),
        &mut rules_used,
        0,
    ) {
        Ok(term) => Response {
            schema: "noble-egglog-worker/v1".to_string(),
            status: "ok".to_string(),
            category: "checked-candidate".to_string(),
            message: None,
            lean_proof: None,
            lean_theorem: None,
            preuse_term: Some(term),
            ngraph_cert_steps: None,
            scoped_cert_steps: None,
            prune_unreachable: None,
            optimized_wire: None,
            wire_steps: None,
            cost_summary: None,
            babble_result: None,
            stats: ProducerStats {
                iterations,
                enodes,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: rules_used.into_iter().collect(),
            },
        },
        Err(err) => Response::unknown(
            "producer-trace-invalid",
            err,
            ProducerStats {
                iterations,
                enodes,
                elapsed_ms: start.elapsed().as_millis() as u64,
                rules_used: rules_used.into_iter().collect(),
            },
        ),
    }
}

fn expr_to_preuse_direct(expr: &Expr) -> String {
    match expr {
        Expr::Var { name } => name.clone(),
        Expr::Lit { value } => format!("{value}"),
        Expr::Add { left, right } => format!(
            "(add {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Sub { left, right } => format!(
            "(sub {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Mul { left, right } => format!(
            "(mul {} {})",
            expr_to_preuse_direct(left),
            expr_to_preuse_direct(right)
        ),
        Expr::Div { .. } | Expr::Effect { .. } | Expr::Pair { .. } => unreachable!(),
    }
}
