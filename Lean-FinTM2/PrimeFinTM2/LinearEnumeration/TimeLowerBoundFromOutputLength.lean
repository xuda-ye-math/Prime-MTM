import PrimeFinTM2.Model.MainStatements
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength

/-!
# Universal `Ω(N)` Time Lower Bound for Binary Prime Enumeration

Every deterministic `Turing.FinTM2` that outputs `encodeNatList (primesUpTo N)` needs `Ω(N)`
steps: one step pushes at most the machine constant `maxOutputPush tm` symbols onto the output
stack `tm.k₁`, and the output has `Ω(N)` symbols. This is the lower-bound half of the `Θ(N)`
time of Theorem 1 (`thm:linear` of `Paper/main.tex`).
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeFinTM2.Model PrimeFinTM2.NumberTheory

namespace PrimeFinTM2.TM2.Main

/-! ## The lower bound `PrimeEnumerationTimeLowerBound` -/

/-- Upper bound on the number of `.push k` operations executed by a single `TM2.Stmt`. -/
def stmtPushCountOn {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k : K) :
    TM2.Stmt Γ Λ σ → ℕ
  | .push k' _ q => (if k' = k then 1 else 0) + stmtPushCountOn k q
  | .peek _ _ q => stmtPushCountOn k q
  | .pop _ _ q => stmtPushCountOn k q
  | .load _ q => stmtPushCountOn k q
  | .branch _ q₁ q₂ => max (stmtPushCountOn k q₁) (stmtPushCountOn k q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len_le_add_stmtPushCountOn {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (stk : ∀ j, List (Γ j)) :
    ((TM2.stepAux q v stk).stk k).length ≤ (stk k).length + stmtPushCountOn k q := by
  induction q generalizing v stk with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushCountOn]
    have h1 := ih v (Function.update stk k' (f v :: stk k'))
    by_cases h : k' = k
    · subst h
      simp only [Function.update_self, List.length_cons, ↓reduceIte] at h1 ⊢
      omega
    · have hne : k ≠ k' := Ne.symm h
      rw [Function.update_of_ne hne] at h1
      simp only [h, ↓reduceIte, zero_add]
      exact h1
  | peek _ _ _ ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushCountOn]
    have h1 := ih (f v (stk k').head?) (Function.update stk k' (stk k').tail)
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail] at h1
      omega
    · rw [Function.update_of_ne h] at h1
      exact h1
  | load _ _ ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushCountOn]
    cases f v
    · exact le_trans (ih₂ v stk) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih₁ v stk) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => exact Nat.le_add_right _ _
  | halt => exact Nat.le_add_right _ _

/-- Machine constant: maximum number of symbols pushed onto `tm.k₁` in a single `FinTM2` step. -/
def maxOutputPush (tm : FinTM2) : ℕ :=
  letI := tm.kDecidableEq
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushCountOn tm.k₁ (tm.m l))

lemma iter_step_output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    ∀ n : ℕ, ∀ c : tm.Cfg,
      (flip Bind.bind tm.step)^[n] (some (initList tm l)) = some c →
      (c.stk tm.k₁).length ≤ l.length + n * maxOutputPush tm := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  have hcast_len : ∀ {k₁ k₂ : tm.K} (heq : k₁ = k₂) (xs : List (tm.Γ k₂)),
      (by rw [heq]; exact xs : List (tm.Γ k₁)).length = xs.length := by
    rintro _ _ rfl _; rfl
  intro n
  induction n with
  | zero =>
    intro c hc
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hc
    subst hc
    simp only [zero_mul, add_zero, initList]
    by_cases h : tm.k₁ = tm.k₀
    · simp only [h, ↓reduceDIte]
      exact le_of_eq (hcast_len h l)
    · simp [h]
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    cases hprev : (flip Bind.bind tm.step)^[n] (some (initList tm l)) with
    | none => rw [hprev] at hc; cases hc
    | some c₀ =>
      rw [hprev] at hc
      have hprev_le := ih c₀ hprev
      have hstep : tm.step c₀ = some c := hc
      rcases c₀ with ⟨cl, cv, cstk⟩
      dsimp only at hprev_le
      cases cl with
      | none => cases hstep
      | some lbl =>
        have hceq : TM2.stepAux (tm.m lbl) cv cstk = c := Option.some.inj hstep
        subst hceq
        have h1 := stepAux_len_le_add_stmtPushCountOn tm.k₁ (tm.m lbl) cv cstk
        have h2 : stmtPushCountOn tm.k₁ (tm.m lbl) ≤ maxOutputPush tm := by
          unfold maxOutputPush
          exact Finset.le_sup (f := fun l : tm.Λ => stmtPushCountOn tm.k₁ (tm.m l)) (Finset.mem_univ lbl)
        have hmul : (n + 1) * maxOutputPush tm = n * maxOutputPush tm + maxOutputPush tm := by ring
        omega

/-- **Universal `Ω(N)` Bit-Time Lower Bound (`PrimeEnumerationTimeLowerBound`)**:
Every deterministic `Turing.FinTM2` enumerating `encodeNatList (primesUpTo N)` from
`encodingNatBool.encode N` satisfies `(fun N : ℕ => (N : ℝ)) =O[atTop] (fun N => M.time (|N|₂))`. -/
theorem primesUpTo_finTM2_time_lower_bound : Model.PrimeEnumerationTimeLowerBound := by
  intro M
  obtain ⟨c₁, hc₁, hlo⟩ := PrimeFinTM2.NumberTheory.encodeNatList_primesUpTo_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := c₁ * Real.log 2 / 4
  have hα_pos : 0 < α := by positivity
  set B : ℝ := 1 + |Real.log α| / Real.log 2
  have hB_nonneg : 0 ≤ B := by positivity
  set N₀ : ℕ := max 4 (Nat.ceil (4 * B / c₁) + 1)
  set K : ℝ := (2 * ((maxOutputPush M.tm : ℝ) + 1)) / c₁
  have hK_pos : 0 < K := by positivity
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hout := M.outputsFun N
  have hstep_bd :
      (encodeNatList (primesUpTo N)).length ≤
        (encodingNatBool.encode N).length +
          M.time (encodingNatBool.encode N).length * maxOutputPush M.tm := by
    have heval :
        (flip Bind.bind M.tm.step)^[hout.steps]
          (some (initList M.tm (List.map M.inputAlphabet.invFun (encodingNatBool.encode N)))) =
        some (haltList M.tm (List.map M.outputAlphabet.invFun (encodeNatList (primesUpTo N)))) := by
      simpa [Option.map] using hout.evals_in_steps
    have hlen := iter_step_output_len_le M.tm
      (List.map M.inputAlphabet.invFun (encodingNatBool.encode N))
      hout.steps _ heval
    simp [haltList] at hlen
    have hm : hout.steps * maxOutputPush M.tm ≤
        M.time (encodingNatBool.encode N).length * maxOutputPush M.tm :=
      Nat.mul_le_mul_right _ hout.steps_le_m
    omega
  -- Upper bound input bit length by `(c₁ / 2) * N` for `N ≥ N₀`:
  have hin_le_log : ((encodingNatBool.encode N).length : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 :=
    PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hN1
  have hlog_le : Real.log (N : ℝ) ≤ α * (N : ℝ) + |Real.log α| := by
    have h1 : Real.log (α * (N : ℝ)) ≤ α * (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hα_pos hN_pos)
    rw [Real.log_mul hα_pos.ne' hN_pos.ne'] at h1
    have h2 : -Real.log α ≤ |Real.log α| := neg_le_abs _
    linarith
  have hin_le_half : ((encodingNatBool.encode N).length : ℝ) ≤ (c₁ / 2) * (N : ℝ) := by
    have hdiv : Real.log (N : ℝ) / Real.log 2 ≤
        (α * (N : ℝ) + |Real.log α|) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    have hα_simp : α * (N : ℝ) / Real.log 2 = (c₁ / 4) * (N : ℝ) := by
      dsimp only [α]
      field_simp [hlog2_pos.ne']
    have hB_le : B ≤ (c₁ / 4) * (N : ℝ) := by
      have hceil : (Nat.ceil (4 * B / c₁) : ℝ) < (N : ℝ) := by
        have : Nat.ceil (4 * B / c₁) + 1 ≤ N := le_trans (le_max_right _ _) hN
        exact_mod_cast (show Nat.ceil (4 * B / c₁) < N by omega)
      have h4B : 4 * B / c₁ ≤ (N : ℝ) := le_trans (Nat.le_ceil _) hceil.le
      rw [div_le_iff₀ hc₁] at h4B
      linarith
    have hsplit : (α * (N : ℝ) + |Real.log α|) / Real.log 2 + 1 =
        α * (N : ℝ) / Real.log 2 + B := by
      dsimp only [B]; ring
    linarith
  have hloN : c₁ * (N : ℝ) ≤ ((encodeNatList (primesUpTo N)).length : ℝ) := hlo N hN4
  have hstep_real :
      ((encodeNatList (primesUpTo N)).length : ℝ) ≤
        ((encodingNatBool.encode N).length : ℝ) +
          (M.time (encodingNatBool.encode N).length : ℝ) * ((maxOutputPush M.tm : ℝ) + 1) := by
    have hc : ((encodeNatList (primesUpTo N)).length : ℝ) ≤
        ((encodingNatBool.encode N).length : ℝ) +
          (M.time (encodingNatBool.encode N).length : ℝ) * (maxOutputPush M.tm : ℝ) := by
      exact_mod_cast hstep_bd
    have ht_nn : (0 : ℝ) ≤ (M.time (encodingNatBool.encode N).length : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hhalf : (c₁ / 2) * (N : ℝ) ≤
      (M.time (encodingNatBool.encode N).length : ℝ) * ((maxOutputPush M.tm : ℝ) + 1) := by
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hfinal : (N : ℝ) ≤ K * (M.time (encodingNatBool.encode N).length : ℝ) := by
    dsimp only [K]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  exact hfinal

end PrimeFinTM2.TM2.Main
