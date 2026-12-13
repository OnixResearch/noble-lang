import NobleMyersEdges
import NobleMyersClear
import NobleMyersSingle
import NobleMyersTable
import NobleMyersDouble
import NobleMyersLong

/-!
Every valid call to the compiled Myers kernel (`kernels/search/levenshtein.nssa`,
superopt build) returns the edit distance. The region theorems run the exact
image from `entry` through the cut contracts of `NobleMyersFrame`:

* m = 0 and m = 1 exit early (`entry_zero`, `entry_one`);
* otherwise the table is cleared (`clear_run`), and one word (`single_run`),
  two words (`multi_setup`, `double_run`) or more (`multi_setup`, `long_run`)
  run every text byte;
* `done_run` and `exit_run` store the score and return.

No checker or certificate is executed: the fragment bound below is a closed
form in the lengths, and any fuel at or above it returns the same state.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-- Fragments sufficient for every valid call: the sum of all region bounds. -/
def fragmentBound (a : Call) : Nat :=
  (3 * a.n + 8) + 4 + (4 * (a.m + a.n) + 320 * words a + 16) + (4 * a.m + 6 * a.n + 16) +
    (4 * a.m + 5 * words a + 16) + (14 * a.n + 8) + ((10 * words a + 10) * a.n + 8) + 2

private theorem distance_lt {a : Call} (hv : valid layout a = true) : D a.x a.y < 2^64 := by
  obtain ⟨hx, hy, _, hn⟩ := valid_extent hv
  have := bounded_cell a.x a.y (by omega) (by omega)
  omega

/-- From the epilogue cut: one more fragment returns the distance. -/
private theorem finish {a : Call} {s : Cpu} {k : Nat} (hv : valid layout a = true)
    (p : Path layout a k (entry layout a) s) (h : Exiting a s (w (D a.x a.y)))
    (hk : k + 1 ≤ fragmentBound a) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine layout a f (entry layout a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  obtain ⟨t, adv, back, rax, ret⟩ := exit_run hv h
  have val : (t.r .rax).toNat = D a.x a.y := by rw [rax, toNat_w (distance_lt hv)]
  refine ⟨t, fun f hf => path_run p (run_step adv (run_done ret 0) (Nat.le_refl 1)) (by omega),
    back, val, ?_⟩
  rw [val]
  exact D_optimal a.x a.y

/-- Two or more pattern bytes reach the score handoff. -/
private theorem body {a : Call} (hv : valid layout a = true) (hm : 2 ≤ a.m) :
    ∃ k s, Path layout a k (entry layout a) s ∧ Done a s ∧ k + 2 ≤ fragmentBound a := by
  obtain ⟨s1, p1, h1⟩ := entry_setup hv hm
  obtain ⟨s2, p2, h2⟩ := clear_run hv h1
  have hw : 1 ≤ words a := by unfold words; omega
  unfold fragmentBound
  generalize hl : (10 * words a + 10) * a.n = long at *
  rcases Nat.lt_or_ge (words a) 2 with one | many
  · obtain ⟨s3, p3, h3⟩ := single_run hv h2 (by omega)
    exact ⟨_, s3, (p1.cat p2).cat p3, h3, by omega⟩
  obtain ⟨s3, p3, h3⟩ := multi_setup hv h2 many
  rcases Nat.lt_or_ge (words a) 3 with two | more
  · obtain ⟨s4, p4, h4⟩ := double_run hv h3 (by omega)
    exact ⟨_, s4, ((p1.cat p2).cat p3).cat p4, h4, by omega⟩
  · obtain ⟨s4, p4, h4⟩ := long_run hv h3 more
    refine ⟨_, s4, ((p1.cat p2).cat p3).cat p4, h4, ?_⟩
    rw [hl]
    omega

/-- Every valid call returns the edit distance within `fragmentBound`, restoring the
callee-saved registers and the stack pointer, and the result is optimal. -/
theorem valid_run {a : Call} (hv : valid layout a = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine layout a f (entry layout a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  rcases Nat.lt_or_ge a.m 2 with small | hm
  · rcases Nat.lt_or_ge a.m 1 with zero | one
    · obtain ⟨s, p, h⟩ := entry_zero hv (by omega)
      exact finish hv p h (by unfold fragmentBound; omega)
    · obtain ⟨s, p, h⟩ := entry_one hv (by omega)
      exact finish hv p h (by unfold fragmentBound; omega)
  · obtain ⟨k, s, p, h, hk⟩ := body hv hm
    obtain ⟨t, q, e⟩ := done_run h
    exact finish hv (p.cat q) e (by omega)

end NobleByteLev.Myers.Native
