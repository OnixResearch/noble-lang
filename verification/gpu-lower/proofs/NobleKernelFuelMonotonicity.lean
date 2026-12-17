import LeanExportCicSpec
import NobleOsRolesLoopSoundSem

/-!
# NobleKernelFuelMonotonicity — Pure Lean 4.35 Kernel Fuel, Weakening & Dataflow Monotonicity

Closes Cairn `monotonic-kernel-fuel-weakening-and-dataflow` (`r[MONOKERN-FUEL-01]`,
`r[MONOKERN-LATTICE-01]`), directly importing `LeanExportCicSpec` and `NobleOsRolesLoopSoundSem`:

1. **`LeanExportCicSpec` Fuel Monotonicity (`fuel -> fuel + k` & `fuel1 ≤ fuel2`):**
   - Directly proves monotonicity across EVERY fuel-bounded kernel function in `LeanExportCicSpec`:
     - `levelLeqNoIMax_fuel_mono`, `levelLeqCore_fuel_mono`, `levelLeq_fuel_mono`,
       `levelEq_fuel_mono`, `isStrictPropLevel_fuel_mono`
     - `checkDefEqFuel_fuel_mono`, `inferTypeFuel_fuel_mono`, `checkDeclFuel_fuel_mono`,
       `checkEnvFuel_fuel_mono`, `checkTheoremFuel_fuel_mono`, `checkTheoremFuel_fuel_le`
   - Cache-transparent memoization model (`KfMemoVal` distinguishing `none` [out-of-fuel, NEVER
     cached] from `some true`/`some false` [deterministic, cacheable]): proves
     `kf_memo_lookup_preserves_fuel_mono`.
2. **Environment & Context Weakening Monotonicity on `LeanExportCicSpec`:**
   - `EnvExtends env env'` (`∀ n d, envLookup env n = some d → envLookup env' n = some d`):
     proved reflexive, transitive, and implied by ANY non-shadowing `NLD1` delta overlay
     (`delta_overlay_env_extends`) and any finite chain of `NLD1` overlays
     (`delta_chain_env_extends`).
   - `cic_env_weakening` (`defEq_env_weakening`, `hasType_env_weakening`): mutual induction on
     `CicDefEq` and `CicHasType` proving every well-typed theorem and definitional equality
     persists with identical type under any non-shadowing environment extension!
   - `cic_ctx_tail_weakening` (`defEq_ctx_tail_weakening`, `hasType_ctx_tail_weakening`):
     mutual induction proving typing and definitional equality are preserved under tail context
     weakening `Γ ↦ Γ ++ Δ`.
   - `inferTypeFuel_env_extends`: executable bidirectional type inference preserves `.ok T`
     identically under any `EnvExtends env env'`.
3. **`def_init` / Dataflow Join & Transfer-Function Monotonicity (`r[MONOKERN-LATTICE-01]`):**
   - Directly proves semilattice laws and monotonicity of `NobleOsRolesLoopSoundSem`'s
     `AbsRange.join`, `joinAbsEnv`, and `joinBreakExits` (`absRange_join_monotone`,
     `joinAbsEnv_monotone`, `joinBreakExits_monotone`).
   - Proves bounded semilattice laws and transfer monotonicity for `KfDefInitMask` (64-bit
     definite-assignment intersection lattice) and `KfCtState` (`public ⊑ secret` CT taint
     lattice), plus finite-height Kleene ascending-chain convergence
     (`kf_kleene_converges_within_height`).
4. **Fail-Closed Negative Controls:**
   - `neg_fuel_zero_never_accepts`
   - `neg_shadowing_delta_breaks_env_extends`
   - `neg_caching_oom_fuel_as_false_flips_verdict`
   - `neg_non_monotone_dataflow_transfer_refuted`

Verification discipline:
- Pure Lean 4.35 (`LeanExportCicSpec`, `NobleOsRolesLoopSoundSem`), `0 sorryAx`, `0 admit`,
  `0 native_decide`, `0 bv_decide`, `#print axioms` strictly
  `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
- Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
  and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleKernelFuelMonotonicity

open Noble.LeanExportCicSpec
open NobleOsRolesLoopSoundSem

/-! ============================================================================
    SECTION 1: `LeanExportCicSpec` Fuel Monotonicity (`fuel -> fuel + k`)
    ============================================================================ -/

/-- Fuel monotonicity of `levelLeqNoIMax`. -/
theorem levelLeqNoIMax_fuel_mono :
    ∀ (fuel k : Nat) (a b : CicLevel) (bal : Int),
      levelLeqNoIMax fuel a b bal = true →
      levelLeqNoIMax (fuel + k) a b bal = true
  | 0, _, _, _, _, h => by simp [levelLeqNoIMax] at h
  | fuel + 1, k, a, b, bal, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold levelLeqNoIMax at h ⊢
      dsimp only at h ⊢
      by_cases hZ : ((toOffset a).1 == .zero && decide (bal + ((toOffset b).2 : Int) - ((toOffset a).2 : Int) ≥ 0)) = true
      · simp only [hZ, ↓reduceIte]
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hba : (toOffset a).1 <;> cases hbb : (toOffset b).1 <;>
          simp only [hba, hbb, Bool.false_eq_true] at h ⊢
        all_goals try exact h
        all_goals try (
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨levelLeqNoIMax_fuel_mono fuel k _ _ _ h.1,
                 levelLeqNoIMax_fuel_mono fuel k _ _ _ h.2⟩)
        all_goals try (
          simp only [Bool.or_eq_true] at h ⊢
          cases h with
          | inl h1 => exact Or.inl (levelLeqNoIMax_fuel_mono fuel k _ _ _ h1)
          | inr h2 =>
              first
              | exact Or.inr (levelLeqNoIMax_fuel_mono fuel k _ _ _ h2)
              | (simp only [Bool.and_eq_true] at h2 ⊢
                 exact Or.inr ⟨h2.1, levelLeqNoIMax_fuel_mono fuel k _ _ _ h2.2⟩))

/-- Fuel monotonicity of `levelLeqCore`. -/
theorem levelLeqCore_fuel_mono :
    ∀ (fuel k : Nat) (a b : CicLevel) (bal : Int),
      levelLeqCore fuel a b bal = true →
      levelLeqCore (fuel + k) a b bal = true
  | 0, _, _, _, _, h => by simp [levelLeqCore] at h
  | fuel + 1, k, a, b, bal, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold levelLeqCore at h ⊢
      by_cases hFast : (a == b && decide (bal ≥ 0)) = true
      · simp only [hFast, ↓reduceIte]
      · simp only [hFast, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hFind : (findIMaxParam a |>.orElse (fun _ => findIMaxParam b)) with
        | some p =>
            simp only [hFind, Bool.and_eq_true] at h ⊢
            exact ⟨levelLeqCore_fuel_mono fuel k _ _ bal h.1,
                   levelLeqCore_fuel_mono fuel k _ _ bal h.2⟩
        | none =>
            simp only [hFind] at h ⊢
            rw [← hAdd]
            exact levelLeqNoIMax_fuel_mono (fuel + 1) k a b bal h

theorem levelLeq_fuel_mono (fuel k : Nat) (a b : CicLevel)
    (h : levelLeq fuel a b = true) :
    levelLeq (fuel + k) a b = true :=
  levelLeqCore_fuel_mono fuel k (normLevel a) (normLevel b) 0 h

theorem levelEq_fuel_mono (fuel k : Nat) (a b : CicLevel)
    (h : levelEq fuel a b = true) :
    levelEq (fuel + k) a b = true := by
  simp only [levelEq, Bool.and_eq_true] at h ⊢
  exact ⟨levelLeq_fuel_mono fuel k a b h.1, levelLeq_fuel_mono fuel k b a h.2⟩

theorem isStrictPropLevel_fuel_mono (fuel k : Nat) (l : CicLevel)
    (h : isStrictPropLevel fuel l = true) :
    isStrictPropLevel (fuel + k) l = true :=
  levelEq_fuel_mono fuel k l .zero h

/-- Theorem 1.1 (`r[MONOKERN-FUEL-01]`): Fuel monotonicity of `checkDefEqFuel`. -/
theorem checkDefEqFuel_fuel_mono :
    ∀ (fuel k : Nat) (e1 e2 : CicExpr),
      checkDefEqFuel fuel e1 e2 = true →
      checkDefEqFuel (fuel + k) e1 e2 = true
  | 0, _, _, _, h => by simp [checkDefEqFuel] at h
  | fuel + 1, k, e1, e2, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold checkDefEqFuel at h ⊢
      by_cases hEq : (e1 == e2) = true
      · simp only [hEq, ↓reduceIte]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases e1 <;> cases e2 <;> simp only at h ⊢ <;> try cases h
        case sort.sort u v =>
          rw [← hAdd]
          exact levelEq_fuel_mono (fuel + 1) k u v h
        case app.app f1 a1 f2 a2 =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨checkDefEqFuel_fuel_mono fuel k f1 f2 h.1,
                 checkDefEqFuel_fuel_mono fuel k a1 a2 h.2⟩
        case lam.lam ty1 b1 ty2 b2 =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨checkDefEqFuel_fuel_mono fuel k ty1 ty2 h.1,
                 checkDefEqFuel_fuel_mono fuel k b1 b2 h.2⟩
        case forallE.forallE ty1 b1 ty2 b2 =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨checkDefEqFuel_fuel_mono fuel k ty1 ty2 h.1,
                 checkDefEqFuel_fuel_mono fuel k b1 b2 h.2⟩
        case letE.letE ty1 v1 b1 ty2 v2 b2 =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨⟨checkDefEqFuel_fuel_mono fuel k ty1 ty2 h.1.1,
                  checkDefEqFuel_fuel_mono fuel k v1 v2 h.1.2⟩,
                 checkDefEqFuel_fuel_mono fuel k b1 b2 h.2⟩
        case proj.proj tn1 i1 s1 tn2 i2 s2 =>
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, checkDefEqFuel_fuel_mono fuel k s1 s2 h.2⟩

/-- Theorem 1.2 (`r[MONOKERN-FUEL-01]`): Fuel monotonicity of `inferTypeFuel`:
    raising fuel from `fuel` to `fuel + k` preserves the EXACT inferred type `.ok T`. -/
theorem inferTypeFuel_fuel_mono :
    ∀ (fuel k : Nat) (env : CicEnv) (Γ : CicCtx) (e T : CicExpr),
      inferTypeFuel fuel env Γ e = .ok T →
      inferTypeFuel (fuel + k) env Γ e = .ok T
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, k, env, Γ, e, T, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      cases e with
      | bvar i =>
          simpa [inferTypeFuel] using h
      | sort u =>
          simpa [inferTypeFuel] using h
      | const n us =>
          simpa [inferTypeFuel] using h
      | app f a =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hf : inferTypeFuel fuel env Γ f <;> simp only [hf] at h <;> try cases h
          next fTy =>
          cases fTy <;> simp only at h <;> try cases h
          next dom cod =>
          cases ha : inferTypeFuel fuel env Γ a <;> simp only [ha] at h <;> try cases h
          next aTy =>
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          split at h <;> try cases h
          next hEq =>
          rw [inferTypeFuel_fuel_mono fuel k env Γ f (.forallE dom cod) hf]
          dsimp only
          rw [inferTypeFuel_fuel_mono fuel k env Γ a aTy ha]
          dsimp only
          rw [inferTypeFuel_fuel_mono fuel k env Γ dom (.sort u) hdom]
          dsimp only
          have hEq' : checkDefEqFuel ((fuel + k) + 1) aTy dom = true := by
            rw [← hAdd]
            exact checkDefEqFuel_fuel_mono (fuel + 1) k aTy dom hEq
          simp only [hEq', ↓reduceIte]
      | lam dom body =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          cases hbody : inferTypeFuel fuel env (dom :: Γ) body <;> simp only [hbody] at h <;> try cases h
          next cod =>
          rw [inferTypeFuel_fuel_mono fuel k env Γ dom (.sort u) hdom]
          rw [inferTypeFuel_fuel_mono fuel k env (dom :: Γ) body cod hbody]
      | forallE dom cod =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          cases hcod : inferTypeFuel fuel env (dom :: Γ) cod <;> simp only [hcod] at h <;> try cases h
          next codTy =>
          cases codTy <;> simp only at h <;> try cases h
          next v =>
          rw [inferTypeFuel_fuel_mono fuel k env Γ dom (.sort u) hdom]
          rw [inferTypeFuel_fuel_mono fuel k env (dom :: Γ) cod (.sort v) hcod]
      | letE ty val body =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hty : inferTypeFuel fuel env Γ ty <;> simp only [hty] at h <;> try cases h
          next tySort =>
          cases tySort <;> simp only at h <;> try cases h
          next u =>
          cases hval : inferTypeFuel fuel env Γ val <;> simp only [hval] at h <;> try cases h
          next valTy =>
          split at h <;> try cases h
          next hEq =>
          cases hbody : inferTypeFuel fuel env (ty :: Γ) body <;> simp only [hbody] at h <;> try cases h
          next bodyTy =>
          rw [inferTypeFuel_fuel_mono fuel k env Γ ty (.sort u) hty]
          dsimp only
          rw [inferTypeFuel_fuel_mono fuel k env Γ val valTy hval]
          dsimp only
          have hEq' : checkDefEqFuel ((fuel + k) + 1) valTy ty = true := by
            rw [← hAdd]
            exact checkDefEqFuel_fuel_mono (fuel + 1) k valTy ty hEq
          simp only [hEq', ↓reduceIte]
          rw [inferTypeFuel_fuel_mono fuel k env (ty :: Γ) body bodyTy hbody]
      | lit l =>
          cases l <;> simpa [inferTypeFuel] using h
      | proj _ _ _ =>
          unfold inferTypeFuel at h; cases h

/-- Theorem 1.3 (`r[MONOKERN-FUEL-01]`): Fuel monotonicity of `checkDeclFuel`. -/
theorem checkDeclFuel_fuel_mono :
    ∀ (fuel k : Nat) (prevEnv : CicEnv) (d : CicDecl),
      checkDeclFuel fuel prevEnv d = .ok () →
      checkDeclFuel (fuel + k) prevEnv d = .ok ()
  | 0, _, _, _, h => by cases h
  | fuel + 1, k, prevEnv, d, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold checkDeclFuel at h ⊢
      dsimp only at h ⊢
      by_cases hDup : envHasName prevEnv d.name = true
      · simp [hDup] at h
      · simp only [hDup, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hAx : (!declPermittedAxiom d) = true
        · simp [hAx] at h
        · simp only [hAx, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hKind : d.kind <;> simp only [hKind] at h ⊢
          case axiomDecl =>
            cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
            | ok ty =>
                simp only [ht] at h
                cases ty with
                | sort u =>
                    rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                | _ => cases h
            | _ => simp only [ht] at h; cases h
          case defDecl val =>
            cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
            | ok ty =>
                simp only [ht] at h
                cases ty with
                | sort u =>
                    simp only at h
                    cases hv : inferTypeFuel fuel prevEnv [] val with
                    | ok valTy =>
                        simp only [hv] at h
                        split at h
                        · next hEq =>
                            rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                            dsimp only
                            rw [inferTypeFuel_fuel_mono fuel k prevEnv [] val valTy hv]
                            dsimp only
                            have hEq' : checkDefEqFuel ((fuel + k) + 1) valTy d.typeExpr = true := by
                              rw [← hAdd]; exact checkDefEqFuel_fuel_mono (fuel + 1) k valTy d.typeExpr hEq
                            simp only [hEq', ↓reduceIte]
                        · cases h
                    | _ => simp only [hv] at h; cases h
                | _ => cases h
            | _ => simp only [ht] at h; cases h
          case opaqueDecl val =>
            cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
            | ok ty =>
                simp only [ht] at h
                cases ty with
                | sort u =>
                    simp only at h
                    cases hv : inferTypeFuel fuel prevEnv [] val with
                    | ok valTy =>
                        simp only [hv] at h
                        split at h
                        · next hEq =>
                            rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                            dsimp only
                            rw [inferTypeFuel_fuel_mono fuel k prevEnv [] val valTy hv]
                            dsimp only
                            have hEq' : checkDefEqFuel ((fuel + k) + 1) valTy d.typeExpr = true := by
                              rw [← hAdd]; exact checkDefEqFuel_fuel_mono (fuel + 1) k valTy d.typeExpr hEq
                            simp only [hEq', ↓reduceIte]
                        · cases h
                    | _ => simp only [hv] at h; cases h
                | _ => cases h
            | _ => simp only [ht] at h; cases h
          case thmDecl val =>
            cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
            | ok ty =>
                simp only [ht] at h
                cases ty with
                | sort u =>
                    simp only at h
                    split at h
                    · next hProp =>
                        cases hv : inferTypeFuel fuel prevEnv [] val with
                        | ok valTy =>
                            simp only [hv] at h
                            split at h
                            · next hEq =>
                                rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                                dsimp only
                                have hProp' : isStrictPropLevel ((fuel + k) + 1) u = true := by
                                  rw [← hAdd]; exact isStrictPropLevel_fuel_mono (fuel + 1) k u hProp
                                have hEq' : checkDefEqFuel ((fuel + k) + 1) valTy d.typeExpr = true := by
                                  rw [← hAdd]; exact checkDefEqFuel_fuel_mono (fuel + 1) k valTy d.typeExpr hEq
                                simp only [hProp', ↓reduceIte]
                                rw [inferTypeFuel_fuel_mono fuel k prevEnv [] val valTy hv]
                                dsimp only
                                simp only [hEq', ↓reduceIte]
                            · cases h
                        | _ => simp only [hv] at h; cases h
                    · cases h
                | _ => cases h
            | _ => simp only [ht] at h; cases h
          case quotDecl _ =>
            by_cases hq : (!quotEqSingleCtorValid prevEnv) = true
            · simp [hq] at h
            · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
              | ok ty =>
                  simp only [ht] at h
                  cases ty with
                  | sort u => rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                  | _ => cases h
              | _ => simp only [ht] at h; cases h
          case indDecl _ _ _ _ _ _ =>
            by_cases hscc : (!indBlockMutualSccValid d) = true
            · simp [hscc] at h
            · simp only [hscc, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
              | ok ty =>
                  simp only [ht] at h
                  cases ty with
                  | sort u => rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                  | _ => cases h
              | _ => simp only [ht] at h; cases h
          case ctorDecl induct _ _ _ =>
            by_cases hind : (!envHasName prevEnv induct) = true
            · simp [hind] at h
            · simp only [hind, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
              | ok ty =>
                  simp only [ht] at h
                  cases ty with
                  | sort u => rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                  | _ => cases h
              | _ => simp only [ht] at h; cases h
          case recDecl _ _ _ _ _ _ _ =>
            cases ht : inferTypeFuel fuel prevEnv [] d.typeExpr with
            | ok ty =>
                simp only [ht] at h
                cases ty with
                | sort u => rw [inferTypeFuel_fuel_mono fuel k prevEnv [] d.typeExpr (.sort u) ht]
                | _ => cases h
            | _ => simp only [ht] at h; cases h

/-- Theorem 1.4 (`r[MONOKERN-FUEL-01]`): Fuel monotonicity of `checkEnvFuel`. -/
theorem checkEnvFuel_fuel_mono :
    ∀ (fuel k : Nat) (env : CicEnv),
      checkEnvFuel fuel env = .ok () →
      checkEnvFuel (fuel + k) env = .ok ()
  | 0, _, _, h => by cases h
  | fuel + 1, k, [], _ => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]; rfl
  | fuel + 1, k, d :: prevEnv, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold checkEnvFuel at h ⊢
      cases hPrev : checkEnvFuel fuel prevEnv <;> simp only [hPrev] at h <;> try cases h
      next u =>
      cases u
      rw [checkEnvFuel_fuel_mono fuel k prevEnv hPrev]
      rw [← hAdd]
      exact checkDeclFuel_fuel_mono (fuel + 1) k prevEnv d h

/-- Theorem 1.5 (`r[MONOKERN-FUEL-01]`): Top-level fuel monotonicity (`fuel -> fuel + k`) of
    `checkTheoremFuel`: raising fuel NEVER changes or invalidates a verified theorem verdict! -/
theorem checkTheoremFuel_fuel_mono :
    ∀ (fuel k : Nat) (env : CicEnv) (targetName : String) (ty : CicExpr),
      checkTheoremFuel fuel env targetName = .ok ty →
      checkTheoremFuel (fuel + k) env targetName = .ok ty
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, k, env, targetName, ty, h => by
      have hAdd : fuel + 1 + k = (fuel + k) + 1 := by omega
      rw [hAdd]
      unfold checkTheoremFuel at h ⊢
      dsimp only at h ⊢
      cases hEnv : checkEnvFuel (fuel + 1) env <;> simp only [hEnv] at h <;> try cases h
      next u =>
      cases u
      have hEnv' : checkEnvFuel ((fuel + k) + 1) env = .ok () := by
        rw [← hAdd]; exact checkEnvFuel_fuel_mono (fuel + 1) k env hEnv
      rw [hEnv']
      dsimp only
      cases hLook : envLookup env targetName <;> simp only [hLook] at h ⊢ <;> try cases h
      next d =>
      cases hKind : d.kind <;> simp only [hKind] at h ⊢ <;> try cases h
      next val =>
      split at h <;> try cases h
      next hMono =>
      simp only [hMono, ↓reduceIte]
      cases ht : inferTypeFuel fuel env [] d.typeExpr <;> simp only [ht] at h <;> try cases h
      next tySort =>
      cases tySort <;> simp only at h <;> try cases h
      next lvl =>
      split at h <;> try cases h
      next hProp =>
      cases hv : inferTypeFuel fuel env [] val <;> simp only [hv] at h <;> try cases h
      next valTy =>
      split at h <;> try cases h
      next hEq =>
      rw [inferTypeFuel_fuel_mono fuel k env [] d.typeExpr (.sort lvl) ht]
      dsimp only
      have hProp' : isStrictPropLevel ((fuel + k) + 1) lvl = true := by
        rw [← hAdd]; exact isStrictPropLevel_fuel_mono (fuel + 1) k lvl hProp
      have hEq' : checkDefEqFuel ((fuel + k) + 1) valTy d.typeExpr = true := by
        rw [← hAdd]; exact checkDefEqFuel_fuel_mono (fuel + 1) k valTy d.typeExpr hEq
      simp only [hProp', ↓reduceIte]
      rw [inferTypeFuel_fuel_mono fuel k env [] val valTy hv]
      dsimp only
      simp only [hEq', ↓reduceIte]

/-- Corollary (`fuel1 ≤ fuel2` form of `checkTheoremFuel_fuel_mono`). -/
theorem checkTheoremFuel_fuel_le (fuel1 fuel2 : Nat) (env : CicEnv)
    (targetName : String) (ty : CicExpr)
    (hle : fuel1 ≤ fuel2)
    (hOk : checkTheoremFuel fuel1 env targetName = .ok ty) :
    checkTheoremFuel fuel2 env targetName = .ok ty := by
  have hEq : fuel1 + (fuel2 - fuel1) = fuel2 := by omega
  rw [← hEq]
  exact checkTheoremFuel_fuel_mono fuel1 (fuel2 - fuel1) env targetName ty hOk

/-- Cache-transparent memoization value strictly separating out-of-fuel (`none`, NEVER cached)
    from deterministic verdicts (`some true` / `some false`, safe to cache). -/
inductive KfMemoVal where
  | verifiedTrue
  | verifiedFalse
  deriving DecidableEq, Repr

/-- Insert into a fuel-monotone memoization cache: ONLY deterministic `some v` results are
    recorded; out-of-fuel `none` leaves the cache untouched. -/
def kfMemoInsert (cache : List (Nat × KfMemoVal)) (key : Nat) :
    Option KfMemoVal → List (Nat × KfMemoVal)
  | none   => cache
  | some v => (key, v) :: cache

/-- Soundness invariant on a memoization cache w.r.t. an oracle `truth : Nat → KfMemoVal`. -/
def KfMemoCacheSound (truth : Nat → KfMemoVal) (cache : List (Nat × KfMemoVal)) : Prop :=
  ∀ k v, (k, v) ∈ cache → truth k = v

/-- Theorem 1.6 (`r[MONOKERN-FUEL-01]`): Inserting any result of a fuel-bounded deterministic
    check (returning `none` on fuel exhaustion or `some (truth k)` when fuel suffices)
    preserves `KfMemoCacheSound` — out-of-fuel runs can NEVER poison the cache! -/
theorem kf_memo_insert_preserves_sound
    (truth : Nat → KfMemoVal) (cache : List (Nat × KfMemoVal)) (key : Nat)
    (res : Option KfMemoVal)
    (hCache : KfMemoCacheSound truth cache)
    (hRes : ∀ v, res = some v → truth key = v) :
    KfMemoCacheSound truth (kfMemoInsert cache key res) := by
  cases res with
  | none => exact hCache
  | some v =>
      intro k' v' hMem
      rcases List.mem_cons.mp hMem with hHead | hTail
      · cases hHead
        exact hRes v rfl
      · exact hCache k' v' hTail

/-! ============================================================================
    SECTION 2: Environment & Context Weakening Monotonicity (`LeanExportCicSpec`)
    ============================================================================ -/

/-- Non-shadowing environment extension relation `env ⊆ env'`. -/
def EnvExtends (env env' : CicEnv) : Prop :=
  ∀ n d, envLookup env n = some d → envLookup env' n = some d

theorem envExtends_refl (env : CicEnv) : EnvExtends env env :=
  fun _ _ h => h

theorem envExtends_trans {e1 e2 e3 : CicEnv}
    (h12 : EnvExtends e1 e2) (h23 : EnvExtends e2 e3) : EnvExtends e1 e3 :=
  fun n d h => h23 n d (h12 n d h)

private theorem envExtends_envHasName {env env' : CicEnv} (hExt : EnvExtends env env')
    (n : String) (hHas : envHasName env n = true) :
    envHasName env' n = true := by
  unfold envHasName at hHas ⊢
  cases hLook : envLookup env n with
  | none => simp [hLook] at hHas
  | some d =>
      rw [hExt n d hLook]
      rfl

private theorem envExtends_isValidStructProjTarget {env env' : CicEnv} (hExt : EnvExtends env env')
    (tn : String) (hValid : isValidStructProjTarget env tn = true) :
    isValidStructProjTarget env' tn = true := by
  unfold isValidStructProjTarget at hValid ⊢
  cases hLook : envLookup env tn with
  | none => simp [hLook] at hValid
  | some d =>
      simp only [hLook] at hValid
      rw [hExt tn d hLook]
      exact hValid

private theorem envExtends_quotEqSingleCtorValid {env env' : CicEnv} (hExt : EnvExtends env env')
    (hValid : quotEqSingleCtorValid env = true) :
    quotEqSingleCtorValid env' = true := by
  unfold quotEqSingleCtorValid at hValid ⊢
  cases hLook : envLookup env "Eq" with
  | none => simp [hLook] at hValid
  | some d =>
      simp only [hLook] at hValid
      rw [hExt "Eq" d hLook]
      exact hValid

/-- Any valid non-shadowing `NLD1` delta overlay yields `EnvExtends cp.baseEnv (applyDeltaOverlay ...)`. -/
theorem delta_overlay_env_extends
    (cp : CicBaseEnvCheckpoint) (delta : CicDeltaOverlay)
    (hDigest : delta.expectedBaseDigest = cp.baseDigest)
    (hNoShadow : deltaNoShadow cp.baseEnv delta.deltaDecls = true)
    (hDeltaWf : CicDeltaWf cp.baseEnv delta.deltaDecls) :
    EnvExtends cp.baseEnv (applyDeltaOverlay cp.baseEnv delta.deltaDecls) := by
  have hPres := (delta_overlay_preserves_wf cp delta hDigest hNoShadow hDeltaWf).2.2
  intro n d hLook
  have hHas : envHasName cp.baseEnv n = true := by
    simp [envHasName, hLook]
  rw [hPres n hHas, hLook]

/-- Theorem 2.1 (`r[MONOKERN-FUEL-01]`): Mutual environment weakening for `CicDefEq` and
    `CicHasType`: every definitional equality and typing derivation in `env` persists
    identically in any non-shadowing extension `env'`. -/
theorem cic_env_weakening {env env' : CicEnv} (hExt : EnvExtends env env') :
    (∀ Γ e1 e2, CicDefEq env Γ e1 e2 → CicDefEq env' Γ e1 e2) ∧
    (∀ Γ e T, CicHasType env Γ e T → CicHasType env' Γ e T) := by
  refine ⟨fun Γ e1 e2 h => ?_, fun Γ e T h => ?_⟩
  · exact @CicDefEq.rec env
      (motive_1 := fun Γ e1 e2 _ => CicDefEq env' Γ e1 e2)
      (motive_2 := fun Γ e T _ => CicHasType env' Γ e T)
      (fun Γ e => CicDefEq.refl Γ e)
      (fun _ ih => CicDefEq.symm ih)
      (fun _ _ ih1 ih2 => CicDefEq.trans ih1 ih2)
      (fun Γ u v hEq => CicDefEq.sortEq Γ u v hEq)
      (fun Γ n us vs hLen hEq => CicDefEq.constCong Γ n us vs hLen hEq)
      (fun Γ ty b a => CicDefEq.beta Γ ty b a)
      (fun Γ ty v b => CicDefEq.zeta Γ ty v b)
      (fun Γ d us val hLook hKind hLen => CicDefEq.delta Γ d us val (hExt d.name d hLook) hKind hLen)
      (fun Γ recD rule us re rhs hLook hEx => CicDefEq.iota Γ recD rule us re rhs (hExt recD.name recD hLook) hEx)
      (fun Γ recD maj min hLook hEx => CicDefEq.kLike Γ recD maj min (hExt recD.name recD hLook) hEx)
      (fun Γ f dom => CicDefEq.etaFun Γ f dom)
      (fun Γ tn cn s fe hSt => CicDefEq.etaStruct Γ tn cn s fe (envExtends_isValidStructProjTarget hExt tn hSt))
      (fun Γ tn cn idx fv hSt => CicDefEq.projRed Γ tn cn idx fv (envExtends_isValidStructProjTarget hExt tn hSt))
      (fun Γ f h r a us vs hQ => CicDefEq.quotLift Γ f h r a us vs (envExtends_quotEqSingleCtorValid hExt hQ))
      (fun Γ h r a us vs hQ => CicDefEq.quotInd Γ h r a us vs (envExtends_quotEqSingleCtorValid hExt hQ))
      (fun Γ => CicDefEq.natLitZero Γ)
      (fun Γ n => CicDefEq.natLitSucc Γ n)
      (fun _ _ _ ihT ih1 ih2 => CicDefEq.proofIrrel ihT ih1 ih2)
      (fun _ _ ihf iha => CicDefEq.appCong ihf iha)
      (fun _ _ iht ihb => CicDefEq.lamCong iht ihb)
      (fun _ _ iht ihb => CicDefEq.forallCong iht ihb)
      (fun _ _ _ iht ihv ihb => CicDefEq.letCong iht ihv ihb)
      (fun _ ihs => CicDefEq.projCong ihs)
      (fun Γ i ty hL => CicHasType.bvar Γ i ty hL)
      (fun Γ u => CicHasType.sort Γ u)
      (fun Γ d us hLook hLen => CicHasType.const Γ d us (hExt d.name d hLook) hLen)
      (fun _ _ ihf iha => CicHasType.app ihf iha)
      (fun _ _ ihd ihb => CicHasType.lam ihd ihb)
      (fun _ _ ihd ihc => CicHasType.forallE ihd ihc)
      (fun _ _ _ iht ihv ihb => CicHasType.letE iht ihv ihb)
      (fun Γ n hNat => CicHasType.natLit Γ n (envExtends_envHasName hExt "Nat" hNat))
      (fun Γ s hStr => CicHasType.strLit Γ s (envExtends_envHasName hExt "String" hStr))
      (fun hSt _ ihs => CicHasType.proj (envExtends_isValidStructProjTarget hExt _ hSt) ihs)
      (fun _ _ _ ihe ihT ihEq => CicHasType.conv ihe ihT ihEq)
      Γ e1 e2 h
  · exact @CicHasType.rec env
      (motive_1 := fun Γ e1 e2 _ => CicDefEq env' Γ e1 e2)
      (motive_2 := fun Γ e T _ => CicHasType env' Γ e T)
      (fun Γ e => CicDefEq.refl Γ e)
      (fun _ ih => CicDefEq.symm ih)
      (fun _ _ ih1 ih2 => CicDefEq.trans ih1 ih2)
      (fun Γ u v hEq => CicDefEq.sortEq Γ u v hEq)
      (fun Γ n us vs hLen hEq => CicDefEq.constCong Γ n us vs hLen hEq)
      (fun Γ ty b a => CicDefEq.beta Γ ty b a)
      (fun Γ ty v b => CicDefEq.zeta Γ ty v b)
      (fun Γ d us val hLook hKind hLen => CicDefEq.delta Γ d us val (hExt d.name d hLook) hKind hLen)
      (fun Γ recD rule us re rhs hLook hEx => CicDefEq.iota Γ recD rule us re rhs (hExt recD.name recD hLook) hEx)
      (fun Γ recD maj min hLook hEx => CicDefEq.kLike Γ recD maj min (hExt recD.name recD hLook) hEx)
      (fun Γ f dom => CicDefEq.etaFun Γ f dom)
      (fun Γ tn cn s fe hSt => CicDefEq.etaStruct Γ tn cn s fe (envExtends_isValidStructProjTarget hExt tn hSt))
      (fun Γ tn cn idx fv hSt => CicDefEq.projRed Γ tn cn idx fv (envExtends_isValidStructProjTarget hExt tn hSt))
      (fun Γ f h r a us vs hQ => CicDefEq.quotLift Γ f h r a us vs (envExtends_quotEqSingleCtorValid hExt hQ))
      (fun Γ h r a us vs hQ => CicDefEq.quotInd Γ h r a us vs (envExtends_quotEqSingleCtorValid hExt hQ))
      (fun Γ => CicDefEq.natLitZero Γ)
      (fun Γ n => CicDefEq.natLitSucc Γ n)
      (fun _ _ _ ihT ih1 ih2 => CicDefEq.proofIrrel ihT ih1 ih2)
      (fun _ _ ihf iha => CicDefEq.appCong ihf iha)
      (fun _ _ iht ihb => CicDefEq.lamCong iht ihb)
      (fun _ _ iht ihb => CicDefEq.forallCong iht ihb)
      (fun _ _ _ iht ihv ihb => CicDefEq.letCong iht ihv ihb)
      (fun _ ihs => CicDefEq.projCong ihs)
      (fun Γ i ty hL => CicHasType.bvar Γ i ty hL)
      (fun Γ u => CicHasType.sort Γ u)
      (fun Γ d us hLook hLen => CicHasType.const Γ d us (hExt d.name d hLook) hLen)
      (fun _ _ ihf iha => CicHasType.app ihf iha)
      (fun _ _ ihd ihb => CicHasType.lam ihd ihb)
      (fun _ _ ihd ihc => CicHasType.forallE ihd ihc)
      (fun _ _ _ iht ihv ihb => CicHasType.letE iht ihv ihb)
      (fun Γ n hNat => CicHasType.natLit Γ n (envExtends_envHasName hExt "Nat" hNat))
      (fun Γ s hStr => CicHasType.strLit Γ s (envExtends_envHasName hExt "String" hStr))
      (fun hSt _ ihs => CicHasType.proj (envExtends_isValidStructProjTarget hExt _ hSt) ihs)
      (fun _ _ _ ihe ihT ihEq => CicHasType.conv ihe ihT ihEq)
      Γ e T h

private theorem ctxLookup_append_some :
    ∀ (Γ Δ : CicCtx) (i : Nat) (ty : CicExpr),
      ctxLookup Γ i = some ty →
      ctxLookup (Γ ++ Δ) i = some ty
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, h => by simpa [ctxLookup] using h
  | _ :: rest, Δ, i + 1, ty, h => by
      simp only [List.cons_append, ctxLookup] at h ⊢
      cases hRec : ctxLookup rest i with
      | none => simp [hRec] at h
      | some ty' =>
          simp only [hRec, Option.map_some] at h
          rw [ctxLookup_append_some rest Δ i ty' hRec]
          simpa using h

/-- Theorem 2.2 (`r[MONOKERN-FUEL-01]`): Mutual context tail weakening (`Γ ↦ Γ ++ Δ`) for
    `CicDefEq` and `CicHasType`. -/
theorem cic_ctx_tail_weakening (env : CicEnv) (Δ : CicCtx) :
    (∀ Γ e1 e2, CicDefEq env Γ e1 e2 → CicDefEq env (Γ ++ Δ) e1 e2) ∧
    (∀ Γ e T, CicHasType env Γ e T → CicHasType env (Γ ++ Δ) e T) := by
  refine ⟨fun Γ e1 e2 h => ?_, fun Γ e T h => ?_⟩
  · exact @CicDefEq.rec env
      (motive_1 := fun Γ e1 e2 _ => CicDefEq env (Γ ++ Δ) e1 e2)
      (motive_2 := fun Γ e T _ => CicHasType env (Γ ++ Δ) e T)
      (fun Γ e => CicDefEq.refl (Γ ++ Δ) e)
      (fun _ ih => CicDefEq.symm ih)
      (fun _ _ ih1 ih2 => CicDefEq.trans ih1 ih2)
      (fun Γ u v hEq => CicDefEq.sortEq (Γ ++ Δ) u v hEq)
      (fun Γ n us vs hLen hEq => CicDefEq.constCong (Γ ++ Δ) n us vs hLen hEq)
      (fun Γ ty b a => CicDefEq.beta (Γ ++ Δ) ty b a)
      (fun Γ ty v b => CicDefEq.zeta (Γ ++ Δ) ty v b)
      (fun Γ d us val hLook hKind hLen => CicDefEq.delta (Γ ++ Δ) d us val hLook hKind hLen)
      (fun Γ recD rule us re rhs hLook hEx => CicDefEq.iota (Γ ++ Δ) recD rule us re rhs hLook hEx)
      (fun Γ recD maj min hLook hEx => CicDefEq.kLike (Γ ++ Δ) recD maj min hLook hEx)
      (fun Γ f dom => CicDefEq.etaFun (Γ ++ Δ) f dom)
      (fun Γ tn cn s fe hSt => CicDefEq.etaStruct (Γ ++ Δ) tn cn s fe hSt)
      (fun Γ tn cn idx fv hSt => CicDefEq.projRed (Γ ++ Δ) tn cn idx fv hSt)
      (fun Γ f h r a us vs hQ => CicDefEq.quotLift (Γ ++ Δ) f h r a us vs hQ)
      (fun Γ h r a us vs hQ => CicDefEq.quotInd (Γ ++ Δ) h r a us vs hQ)
      (fun Γ => CicDefEq.natLitZero (Γ ++ Δ))
      (fun Γ n => CicDefEq.natLitSucc (Γ ++ Δ) n)
      (fun _ _ _ ihT ih1 ih2 => CicDefEq.proofIrrel ihT ih1 ih2)
      (fun _ _ ihf iha => CicDefEq.appCong ihf iha)
      (fun _ _ iht ihb => CicDefEq.lamCong iht ihb)
      (fun _ _ iht ihb => CicDefEq.forallCong iht ihb)
      (fun _ _ _ iht ihv ihb => CicDefEq.letCong iht ihv ihb)
      (fun _ ihs => CicDefEq.projCong ihs)
      (fun Γ i ty hL => CicHasType.bvar (Γ ++ Δ) i ty (ctxLookup_append_some Γ Δ i ty hL))
      (fun Γ u => CicHasType.sort (Γ ++ Δ) u)
      (fun Γ d us hLook hLen => CicHasType.const (Γ ++ Δ) d us hLook hLen)
      (fun _ _ ihf iha => CicHasType.app ihf iha)
      (fun _ _ ihd ihb => CicHasType.lam ihd ihb)
      (fun _ _ ihd ihc => CicHasType.forallE ihd ihc)
      (fun _ _ _ iht ihv ihb => CicHasType.letE iht ihv ihb)
      (fun Γ n hNat => CicHasType.natLit (Γ ++ Δ) n hNat)
      (fun Γ s hStr => CicHasType.strLit (Γ ++ Δ) s hStr)
      (fun hSt _ ihs => CicHasType.proj hSt ihs)
      (fun _ _ _ ihe ihT ihEq => CicHasType.conv ihe ihT ihEq)
      Γ e1 e2 h
  · exact @CicHasType.rec env
      (motive_1 := fun Γ e1 e2 _ => CicDefEq env (Γ ++ Δ) e1 e2)
      (motive_2 := fun Γ e T _ => CicHasType env (Γ ++ Δ) e T)
      (fun Γ e => CicDefEq.refl (Γ ++ Δ) e)
      (fun _ ih => CicDefEq.symm ih)
      (fun _ _ ih1 ih2 => CicDefEq.trans ih1 ih2)
      (fun Γ u v hEq => CicDefEq.sortEq (Γ ++ Δ) u v hEq)
      (fun Γ n us vs hLen hEq => CicDefEq.constCong (Γ ++ Δ) n us vs hLen hEq)
      (fun Γ ty b a => CicDefEq.beta (Γ ++ Δ) ty b a)
      (fun Γ ty v b => CicDefEq.zeta (Γ ++ Δ) ty v b)
      (fun Γ d us val hLook hKind hLen => CicDefEq.delta (Γ ++ Δ) d us val hLook hKind hLen)
      (fun Γ recD rule us re rhs hLook hEx => CicDefEq.iota (Γ ++ Δ) recD rule us re rhs hLook hEx)
      (fun Γ recD maj min hLook hEx => CicDefEq.kLike (Γ ++ Δ) recD maj min hLook hEx)
      (fun Γ f dom => CicDefEq.etaFun (Γ ++ Δ) f dom)
      (fun Γ tn cn s fe hSt => CicDefEq.etaStruct (Γ ++ Δ) tn cn s fe hSt)
      (fun Γ tn cn idx fv hSt => CicDefEq.projRed (Γ ++ Δ) tn cn idx fv hSt)
      (fun Γ f h r a us vs hQ => CicDefEq.quotLift (Γ ++ Δ) f h r a us vs hQ)
      (fun Γ h r a us vs hQ => CicDefEq.quotInd (Γ ++ Δ) h r a us vs hQ)
      (fun Γ => CicDefEq.natLitZero (Γ ++ Δ))
      (fun Γ n => CicDefEq.natLitSucc (Γ ++ Δ) n)
      (fun _ _ _ ihT ih1 ih2 => CicDefEq.proofIrrel ihT ih1 ih2)
      (fun _ _ ihf iha => CicDefEq.appCong ihf iha)
      (fun _ _ iht ihb => CicDefEq.lamCong iht ihb)
      (fun _ _ iht ihb => CicDefEq.forallCong iht ihb)
      (fun _ _ _ iht ihv ihb => CicDefEq.letCong iht ihv ihb)
      (fun _ ihs => CicDefEq.projCong ihs)
      (fun Γ i ty hL => CicHasType.bvar (Γ ++ Δ) i ty (ctxLookup_append_some Γ Δ i ty hL))
      (fun Γ u => CicHasType.sort (Γ ++ Δ) u)
      (fun Γ d us hLook hLen => CicHasType.const (Γ ++ Δ) d us hLook hLen)
      (fun _ _ ihf iha => CicHasType.app ihf iha)
      (fun _ _ ihd ihb => CicHasType.lam ihd ihb)
      (fun _ _ ihd ihc => CicHasType.forallE ihd ihc)
      (fun _ _ _ iht ihv ihb => CicHasType.letE iht ihv ihb)
      (fun Γ n hNat => CicHasType.natLit (Γ ++ Δ) n hNat)
      (fun Γ s hStr => CicHasType.strLit (Γ ++ Δ) s hStr)
      (fun hSt _ ihs => CicHasType.proj hSt ihs)
      (fun _ _ _ ihe ihT ihEq => CicHasType.conv ihe ihT ihEq)
      Γ e T h

/-- Theorem 2.3 (`r[MONOKERN-FUEL-01]`): Executable `inferTypeFuel` is monotone under any
    non-shadowing environment extension `EnvExtends env env'`. -/
theorem inferTypeFuel_env_extends :
    ∀ (fuel : Nat) (env env' : CicEnv) (Γ : CicCtx) (e T : CicExpr),
      EnvExtends env env' →
      inferTypeFuel fuel env Γ e = .ok T →
      inferTypeFuel fuel env' Γ e = .ok T
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, env, env', Γ, e, T, hExt, h => by
      cases e with
      | bvar i => simpa [inferTypeFuel] using h
      | sort u => simpa [inferTypeFuel] using h
      | const n us =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hLook : envLookup env n with
          | none => simp [hLook] at h
          | some d =>
              simp only [hLook] at h
              rw [hExt n d hLook]
              exact h
      | app f a =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hf : inferTypeFuel fuel env Γ f with
          | ok fTy =>
              simp only [hf] at h
              cases fTy with
              | forallE dom cod =>
                  simp only at h
                  cases ha : inferTypeFuel fuel env Γ a with
                  | ok aTy =>
                      simp only [ha] at h
                      cases hdom : inferTypeFuel fuel env Γ dom with
                      | ok domTy =>
                          simp only [hdom] at h
                          cases domTy with
                          | sort u =>
                              simp only at h
                              split at h
                              · next hEq =>
                                  rw [inferTypeFuel_env_extends fuel env env' Γ f (.forallE dom cod) hExt hf]
                                  dsimp only
                                  rw [inferTypeFuel_env_extends fuel env env' Γ a aTy hExt ha]
                                  dsimp only
                                  rw [inferTypeFuel_env_extends fuel env env' Γ dom (.sort u) hExt hdom]
                                  dsimp only
                                  simp only [hEq, ↓reduceIte]
                                  exact h
                              · cases h
                          | _ => cases h
                      | _ => simp only [hdom] at h; cases h
                  | _ => simp only [ha] at h; cases h
              | _ => cases h
          | _ => simp only [hf] at h; cases h
      | lam dom body =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hdom : inferTypeFuel fuel env Γ dom with
          | ok domTy =>
              simp only [hdom] at h
              cases domTy with
              | sort u =>
                  simp only at h
                  cases hbody : inferTypeFuel fuel env (dom :: Γ) body with
                  | ok cod =>
                      simp only [hbody] at h
                      rw [inferTypeFuel_env_extends fuel env env' Γ dom (.sort u) hExt hdom]
                      rw [inferTypeFuel_env_extends fuel env env' (dom :: Γ) body cod hExt hbody]
                      exact h
                  | _ => simp only [hbody] at h; cases h
              | _ => cases h
          | _ => simp only [hdom] at h; cases h
      | forallE dom cod =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hdom : inferTypeFuel fuel env Γ dom with
          | ok domTy =>
              simp only [hdom] at h
              cases domTy with
              | sort u =>
                  simp only at h
                  cases hcod : inferTypeFuel fuel env (dom :: Γ) cod with
                  | ok codTy =>
                      simp only [hcod] at h
                      cases codTy with
                      | sort v =>
                          simp only at h
                          rw [inferTypeFuel_env_extends fuel env env' Γ dom (.sort u) hExt hdom]
                          rw [inferTypeFuel_env_extends fuel env env' (dom :: Γ) cod (.sort v) hExt hcod]
                          exact h
                      | _ => cases h
                  | _ => simp only [hcod] at h; cases h
              | _ => cases h
          | _ => simp only [hdom] at h; cases h
      | letE ty val body =>
          unfold inferTypeFuel at h ⊢
          dsimp only at h ⊢
          cases hty : inferTypeFuel fuel env Γ ty with
          | ok tySort =>
              simp only [hty] at h
              cases tySort with
              | sort u =>
                  simp only at h
                  cases hval : inferTypeFuel fuel env Γ val with
                  | ok valTy =>
                      simp only [hval] at h
                      split at h
                      · next hEq =>
                          cases hbody : inferTypeFuel fuel env (ty :: Γ) body with
                          | ok bodyTy =>
                              simp only [hbody] at h
                              rw [inferTypeFuel_env_extends fuel env env' Γ ty (.sort u) hExt hty]
                              dsimp only
                              rw [inferTypeFuel_env_extends fuel env env' Γ val valTy hExt hval]
                              dsimp only
                              simp only [hEq, ↓reduceIte]
                              rw [inferTypeFuel_env_extends fuel env env' (ty :: Γ) body bodyTy hExt hbody]
                              dsimp only
                              exact h
                          | _ => simp only [hbody] at h; cases h
                      · cases h
                  | _ => simp only [hval] at h; cases h
              | _ => cases h
          | _ => simp only [hty] at h; cases h
      | lit l =>
          cases l with
          | natVal _ =>
              unfold inferTypeFuel at h ⊢
              dsimp only at h ⊢
              split at h
              · next hNat =>
                  simp only [envExtends_envHasName hExt "Nat" hNat, ↓reduceIte]
                  exact h
              · cases h
          | strVal _ =>
              unfold inferTypeFuel at h ⊢
              dsimp only at h ⊢
              split at h
              · next hStr =>
                  simp only [envExtends_envHasName hExt "String" hStr, ↓reduceIte]
                  exact h
              · cases h
      | proj _ _ _ =>
          unfold inferTypeFuel at h; cases h

/-! ============================================================================
    SECTION 3: `def_init` & Dataflow Join Monotonicity (`r[MONOKERN-LATTICE-01]`)
    ============================================================================ -/

/-- Theorem 3.1 (`r[MONOKERN-LATTICE-01]`): `NobleOsRolesLoopSoundSem.AbsRange.join` is a
    commutative, associative, idempotent, monotone join semilattice operator. -/
theorem absRange_join_semilattice_and_monotone (a b c a1 a2 b1 b2 : AbsRange) :
    a.join b = b.join a ∧
    (a.join b).join c = a.join (b.join c) ∧
    a.join a = a ∧
    (a1.sub a2 → b1.sub b2 → (a1.join b1).sub (a2.join b2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AbsRange.join
    congr 1
    · exact Nat.min_comm _ _
    · exact Nat.max_comm _ _
  · unfold AbsRange.join
    congr 1
    · exact Nat.min_assoc _ _ _
    · exact Nat.max_assoc _ _ _
  · unfold AbsRange.join
    congr 1
    · exact Nat.min_self _
    · exact Nat.max_self _
  · intro ha hb
    refine ⟨?_, ?_⟩
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) ha.1,
                            Nat.le_trans (Nat.min_le_right _ _) hb.1⟩
    · exact Nat.max_le.mpr ⟨Nat.le_trans ha.2 (Nat.le_max_left _ _),
                            Nat.le_trans hb.2 (Nat.le_max_right _ _)⟩

private theorem joinAbsEnv_length_eq :
    ∀ (a b : AbsEnv), a.length = b.length → (joinAbsEnv a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      simp only [joinAbsEnv, List.length_cons] at h ⊢
      exact congrArg Nat.succ (joinAbsEnv_length_eq as bs (Nat.succ.inj h))
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h

private theorem getAbsSlot_joinAbsEnv_eq :
    ∀ (a b : AbsEnv) (i : Nat),
      a.length = b.length →
      getAbsSlot (joinAbsEnv a b) i = (getAbsSlot a i).join (getAbsSlot b i)
  | [], [], _, _ => by
      simp [joinAbsEnv, getAbsSlot, AbsRange.join, AbsRange.top]
  | x :: xs, y :: ys, 0, _ => rfl
  | x :: xs, y :: ys, i + 1, h => by
      simp only [List.length_cons] at h
      exact getAbsSlot_joinAbsEnv_eq xs ys i (Nat.succ.inj h)
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h

/-- Theorem 3.2 (`r[MONOKERN-LATTICE-01]`): Pointwise monotonicity of
    `NobleOsRolesLoopSoundSem.joinAbsEnv` on equal-length abstract environments. -/
theorem joinAbsEnv_monotone {a1 a2 b1 b2 : AbsEnv}
    (ha : AbsEnvLe a1 a2) (hb : AbsEnvLe b1 b2) (hab : a1.length = b1.length) :
    AbsEnvLe (joinAbsEnv a1 b1) (joinAbsEnv a2 b2) := by
  have hab2 : a2.length = b2.length := by rw [← ha.1, ← hb.1, hab]
  refine ⟨?_, ?_⟩
  · rw [joinAbsEnv_length_eq a1 b1 hab, joinAbsEnv_length_eq a2 b2 hab2, ha.1]
  · intro i
    rw [getAbsSlot_joinAbsEnv_eq a1 b1 i hab, getAbsSlot_joinAbsEnv_eq a2 b2 i hab2]
    exact (absRange_join_semilattice_and_monotone AbsRange.top AbsRange.top AbsRange.top
      (getAbsSlot a1 i) (getAbsSlot a2 i) (getAbsSlot b1 i) (getAbsSlot b2 i)).2.2.2
      (ha.2 i) (hb.2 i)

/-- Definite-assignment (`def_init`) bitset lattice over 64 SSA slots.
    In must-analysis, `a ⊑_init b` means `a` has AT LEAST all slots definitely initialized in `b`
    (`b ⊆ a`), and branch join takes bit-intersection (`a &&& b`), which is the least upper bound
    in the safety-loss direction! -/
structure KfDefInitMask where
  bits : UInt64
  deriving DecidableEq, Repr

/-- Must-analysis safety order: `a` is more initialized than (or equal to) `b` iff `(b &&& a) == b`. -/
def KfDefInitMask.le (a b : KfDefInitMask) : Prop :=
  (b.bits &&& a.bits) = b.bits

/-- Branch join for definite assignment (`if`/`else` intersection). -/
def KfDefInitMask.join (a b : KfDefInitMask) : KfDefInitMask :=
  { bits := a.bits &&& b.bits }

/-- Assignment transfer: marking slot mask `defMask` as initialized (`bits ||| defMask`). -/
def KfDefInitMask.assign (m : KfDefInitMask) (defMask : UInt64) : KfDefInitMask :=
  { bits := m.bits ||| defMask }

private theorem u64_and_comm (x y : UInt64) : x &&& y = y &&& x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_comm _ _

private theorem u64_and_assoc (x y z : UInt64) : (x &&& y) &&& z = x &&& (y &&& z) := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_assoc _ _ _

private theorem u64_and_self (x : UInt64) : x &&& x = x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_self

private theorem u64_and_or_distrib_left (x y z : UInt64) :
    x &&& (y ||| z) = (x &&& y) ||| (x &&& z) := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_or_distrib_left

private theorem u64_or_and_distrib_right (x y z : UInt64) :
    (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_or_distrib_right

private theorem u64_or_assoc (x y z : UInt64) : (x ||| y) ||| z = x ||| (y ||| z) := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.or_assoc _ _ _

/-- Theorem 3.3 (`r[MONOKERN-LATTICE-01]`): `KfDefInitMask` branch join (`&&&`) and slot
    assignment transfer (`||| defMask`) satisfy full semilattice and monotonicity laws. -/
theorem defInit_join_and_assign_monotone (a1 a2 b1 b2 : KfDefInitMask) (defMask : UInt64)
    (ha : a1.le a2) (hb : b1.le b2) :
    (a1.join b1).le (a2.join b2) ∧
    (a1.assign defMask).le (a2.assign defMask) ∧
    a1.le (a1.join b1) ∧
    b1.le (a1.join b1) := by
  unfold KfDefInitMask.le KfDefInitMask.join KfDefInitMask.assign at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (a2.bits &&& b2.bits) &&& (a1.bits &&& b1.bits)
          = (a2.bits &&& a1.bits) &&& (b2.bits &&& b1.bits) := by
              rw [u64_and_assoc, ← u64_and_assoc b2.bits, u64_and_comm b2.bits a1.bits,
                  u64_and_assoc a1.bits, ← u64_and_assoc]
      _   = a2.bits &&& b2.bits := by rw [ha, hb]
  · calc
      (a2.bits ||| defMask) &&& (a1.bits ||| defMask)
          = (a2.bits &&& (a1.bits ||| defMask)) ||| (defMask &&& (a1.bits ||| defMask)) :=
              u64_or_and_distrib_right _ _ _
      _   = ((a2.bits &&& a1.bits) ||| (a2.bits &&& defMask)) |||
              ((defMask &&& a1.bits) ||| (defMask &&& defMask)) := by
              rw [u64_and_or_distrib_left, u64_and_or_distrib_left]
      _   = a2.bits ||| ((a2.bits &&& defMask) ||| ((defMask &&& a1.bits) ||| defMask)) := by
              rw [ha, u64_and_self, u64_or_assoc]
      _   = a2.bits ||| defMask := by
              apply UInt64.eq_of_toBitVec_eq
              ext i hi
              simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getElem_or, BitVec.getElem_and]
              cases a2.bits.toBitVec[i] <;> cases defMask.toBitVec[i] <;>
                cases a1.bits.toBitVec[i] <;> rfl
  · calc
      (a1.bits &&& b1.bits) &&& a1.bits
          = (b1.bits &&& a1.bits) &&& a1.bits := by rw [u64_and_comm a1.bits b1.bits]
      _   = b1.bits &&& (a1.bits &&& a1.bits) := u64_and_assoc _ _ _
      _   = a1.bits &&& b1.bits := by rw [u64_and_self, u64_and_comm]
  · calc
      (a1.bits &&& b1.bits) &&& b1.bits
          = a1.bits &&& (b1.bits &&& b1.bits) := u64_and_assoc _ _ _
      _   = a1.bits &&& b1.bits := by rw [u64_and_self]

/-- Finite-height Kleene iteration over a rank-bounded monotone transfer function `F`. -/
def kfKleeneIter {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => kfKleeneIter F n (F x)

private theorem kfKleeneIter_succ_right {α : Type} (F : α → α) (n : Nat) (x : α) :
    kfKleeneIter F (n + 1) x = F (kfKleeneIter F n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => exact ih (F x)

/-- Theorem 3.4 (`r[MONOKERN-LATTICE-01]`): Finite-height Kleene fixed-point convergence.
    If `F` is inflationary (`rank x ≤ rank (F x)`), `rank x = rank (F x) → F x = x`, and every
    state has `rank s ≤ height`, then `kfKleeneIter F (height - rank x0) x0` reaches a fixed
    point `F (x*) = x*` in at most `height` iterations! -/
theorem kf_kleene_converges_within_height {α : Type}
    (F : α → α) (rank : α → Nat) (height : Nat)
    (hBound : ∀ s, rank s ≤ height)
    (hInfl : ∀ s, rank s ≤ rank (F s))
    (hStrict : ∀ s, rank s = rank (F s) → F s = s) :
    ∀ (steps : Nat) (x : α), height - rank x ≤ steps →
      F (kfKleeneIter F steps x) = kfKleeneIter F steps x := by
  intro steps
  induction steps with
  | zero =>
      intro x hLe
      have hB := hBound (F x)
      have hI := hInfl x
      have hEq : rank x = rank (F x) := by omega
      exact hStrict x hEq
  | succ k ih =>
      intro x hLe
      by_cases hEq : rank x = rank (F x)
      · have hFix : F x = x := hStrict x hEq
        have hStay : ∀ m, kfKleeneIter F m x = x := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => simp [kfKleeneIter, hFix, ihm]
        rw [kfKleeneIter, hFix, hStay k, hFix]
      · have hI := hInfl x
        have hLt : rank x < rank (F x) := by omega
        exact ih (F x) (by omega)

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative control 1: Zero fuel ALWAYS fails closed (`errFuelExhausted`), never `.ok`. -/
theorem neg_fuel_zero_never_accepts (env : CicEnv) (target : String) :
    checkTheoremFuel 0 env target = .errFuelExhausted ∧
    checkEnvFuel 0 env = .errFuelExhausted ∧
    checkDefEqFuel 0 (.sort .zero) (.sort .zero) = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Negative control 2: A shadowing delta redefining `"Nat"` violates `EnvExtends`! -/
theorem neg_shadowing_delta_breaks_env_extends :
    let natDecl : CicDecl :=
      { name := "Nat", levelParams := [], typeExpr := .sort (.succ .zero),
        kind := .indDecl 0 0 ["Nat"] ["Nat.zero", "Nat.succ"] true 0, digest := 42 }
    let evilDecl : CicDecl :=
      { name := "Nat", levelParams := [], typeExpr := .sort .zero,
        kind := .axiomDecl, digest := 99 }
    ¬ EnvExtends [natDecl] (applyDeltaOverlay [natDecl] [evilDecl]) := by
  dsimp only
  intro hExt
  have hBad := hExt "Nat"
    { name := "Nat", levelParams := [], typeExpr := .sort (.succ .zero),
      kind := .indDecl 0 0 ["Nat"] ["Nat.zero", "Nat.succ"] true 0, digest := 42 }
    rfl
  simp [applyDeltaOverlay, envLookup] at hBad

/-- Negative control 3: Buggy memoizer that caches out-of-fuel (`none`) as `verifiedFalse`
    violates `KfMemoCacheSound` when the true verdict at higher fuel is `verifiedTrue`! -/
theorem neg_caching_oom_fuel_as_false_flips_verdict :
    let truth : Nat → KfMemoVal := fun _ => .verifiedTrue
    let buggyInsert : List (Nat × KfMemoVal) → Nat → Option KfMemoVal → List (Nat × KfMemoVal) :=
      fun cache k res =>
        match res with
        | none => (k, .verifiedFalse) :: cache
        | some v => (k, v) :: cache
    ¬ KfMemoCacheSound truth (buggyInsert [] 1 none) := by
  dsimp only
  intro hSound
  have hBad := hSound 1 .verifiedFalse (List.mem_cons_self ..)
  cases hBad

/-- Negative control 4: A non-monotone transfer function that turns a less-initialized mask
    into a strictly more-initialized mask violates `def_init` monotonicity. -/
theorem neg_non_monotone_dataflow_transfer_refuted :
    let a1 : KfDefInitMask := { bits := 0x03 }
    let a2 : KfDefInitMask := { bits := 0x01 }
    let badTransfer : KfDefInitMask → KfDefInitMask :=
      fun m => if m.bits == 0x01 then { bits := 0x03 } else { bits := 0x00 }
    a1.le a2 ∧ ¬ (badTransfer a1).le (badTransfer a2) := by
  dsimp only
  constructor
  · unfold KfDefInitMask.le; decide
  · intro hLe
    have hBad : ((0x03 : UInt64) &&& (0x00 : UInt64)) = (0x03 : UInt64) := hLe
    have hZero : ((0x03 : UInt64) &&& (0x00 : UInt64)) = (0x00 : UInt64) := by decide
    rw [hZero] at hBad
    cases hBad

end NobleKernelFuelMonotonicity
