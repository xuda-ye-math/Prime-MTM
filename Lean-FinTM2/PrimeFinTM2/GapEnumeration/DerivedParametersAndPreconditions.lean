import PrimeFinTM2.GapEnumeration.SieveParametersAndSetupMachine
import PrimeFinTM2.GapEnumeration.BlockDecodeCertifyRepair
import PrimeFinTM2.GapEnumeration.GapStreamSyndromeXor
import PrimeFinTM2.CompressedConvolution.OddSquarePrimeIndicator
import PrimeFinTM2.PrimeCounting.BatchPrimeCounting
import PrimeFinTM2.SquareMultipleElimination.AmortizedGapEncodedElimination
import Mathlib.Data.ZMod.Basic

/-!
# Theorem 2 Derived Parameters, CRT Quadratic-Residue Sparsity & Precondition Discharge

Establishes the concrete parameter wiring between `SieveParams` (`SieveParametersAndSetupMachine.lean`) and all downstream
verified `FinTM2` engines (`tmBatchPrimeCount`, `tmGenHigherPowerTriples`, `tmEvalCompressedSegment`,
`tmEliminateOddSquares`, `tmXorGapStreamIntoTape`, `tmDecodeCertifyInterval`):

1. **CRT Quadratic-Residue Sparsity (`Section 1`)**:
   - `card_squares_zmod_odd_squarefree`: for odd squarefree `U`, `# {a^2 : a ∈ ZMod U} = PrimeMTM.rho U`.
   - `stage1HalfFastFn_tags_card_le_of_zmod`: for any `oddSquaresShifted`, `scaledSquaresShiftedTight`,
     or `h3ReversedSquares` list, Stage 1 emits `≤ PrimeMTM.rho W₃` occupied tags.
   - `stage2PackUTags_card_le_of_zmod` & `h3DyadicStage1Fn_alphas_card_le_rhoW1`: Stage 2 and
     dyadic `H₃` Stage 1 emit `≤ PrimeMTM.rho W₁` occupied residue classes modulo `W₁`.
2. **Concrete Theorem 2 Parameters & Decidable Guard (`Section 2`)**:
   - `thm2BatchT`, `thm2SmallCutoffN0`, `thm2OuterConvParams`, `thm2NearE`, `thm2NearP`,
     `thm2NearL2`, `thm2NearConvParams`, `thm2WorkW`, `thm2WorkWs`.
   - `thm2S0EpochsRev` / `thm2S0Epochs`: geometric `W₃`-aligned partition of `[n₀, L₁)` with
     `X_{t+1} ≤ 5 * X_t < 9 * X_t`.
   - `thm2FastGuard`: decidable check discharging ALL preconditions of all engines.
3. **Precondition Discharge & Eventual Validity (`Sections 3–4`)**:
   - `thm2FastGuard_implies_batch_preconds`
   - `thm2FastGuard_implies_evalPrec` (`EvalIntervalPrec` for every segment `s < R₁`)
   - `thm2FastGuard_implies_evalSizeHyp` (`EvalIntervalSizeHyp` for every segment `s < R₁`)
   - `thm2S0EpochsRev_spec`
   - `eventually_thm2FastGuard : ∀ᶠ N : ℕ in atTop, thm2FastGuard N (computeSieveParams N) = true`
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

lemma tendsto_natCast_log1 : Tendsto (fun N : ℕ => log1 (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_natCast_log2 : Tendsto (fun N : ℕ => log2 (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_log1

lemma tendsto_natCast_log3 : Tendsto (fun N : ℕ => log3 (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_log2

/-! ## Section 1: CRT Quadratic-Residue Sparsity for Stage 1, Stage 2 & Dyadic `H₃` -/

/-- For coprime `a, b`, squares in `ZMod (a * b)` correspond bijectively to pairs of squares in
`ZMod a × ZMod b` via the Chinese Remainder Theorem. -/
private lemma card_squares_zmod_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
    (Finset.univ.image (fun x : ZMod (a * b) => x ^ 2)).card =
      (Finset.univ.image (fun x : ZMod a => x ^ 2)).card *
      (Finset.univ.image (fun x : ZMod b => x ^ 2)).card := by
  classical
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  have h1 : (Finset.univ.image (fun x : ZMod (a * b) => x ^ 2)).card =
      ((Finset.univ.image (fun x : ZMod (a * b) => x ^ 2)).image e).card :=
    (Finset.card_image_of_injective _ e.injective).symm
  rw [h1]
  have him : (Finset.univ.image (fun x : ZMod (a * b) => x ^ 2)).image e =
      (Finset.univ.image (fun x : ZMod a => x ^ 2)) ×ˢ
      (Finset.univ.image (fun x : ZMod b => x ^ 2)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, heq⟩
      have hfst : (e x).1 ^ 2 = u := by
        have h := congrArg Prod.fst heq
        rw [map_pow] at h; exact h
      have hsnd : (e x).2 ^ 2 = v := by
        have h := congrArg Prod.snd heq
        rw [map_pow] at h; exact h
      exact ⟨⟨(e x).1, hfst⟩, ⟨(e x).2, hsnd⟩⟩
    · rintro ⟨⟨xa, rfl⟩, ⟨xb, rfl⟩⟩
      refine ⟨(e.symm (xa, xb)) ^ 2, ⟨e.symm (xa, xb), rfl⟩, ?_⟩
      rw [map_pow, e.apply_symm_apply]; rfl
  rw [him, Finset.card_product]

/-- Exact CRT square count modulo any odd squarefree `U`:
`#{x^2 : x ∈ ZMod U} = PrimeMTM.rho U`. -/
theorem card_squares_zmod_odd_squarefree {U : ℕ} [NeZero U] (hsq : Squarefree U) (hodd : Odd U) :
    (Finset.univ.image (fun a : ZMod U => a ^ 2)).card = PrimeMTM.rho U := by
  classical
  have hU0 : U ≠ 0 := hsq.ne_zero
  -- Induction on the number of prime factors of `U`
  generalize hk : U.primeFactors.card = k
  induction k generalizing U with
  | zero =>
    have hpf : U.primeFactors = ∅ := Finset.card_eq_zero.mp hk
    have hU1 : U = 1 := by
      by_contra hne
      have hge2 : 2 ≤ U := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : U ≠ 1)
      have hmem : p ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hU0⟩
      rw [hpf] at hmem; exact Finset.notMem_empty p hmem
    subst hU1
    simp [PrimeMTM.rho]
  | succ k ih =>
    have hne : U.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp_mem⟩
    rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp, hpdvd, _⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨m, hm⟩
      rcases hpdvd with ⟨t, ht⟩; omega
    set V := U / p
    have hUV : p * V = U := Nat.mul_div_cancel' hpdvd
    have hVsq : Squarefree V := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpdvd)
    have hVodd : Odd V := by
      rcases hodd with ⟨m, hm⟩
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      rcases hnot with ⟨r, hr⟩
      have : U = 2 * (p * r) := by rw [← hUV, hr]; ring
      omega
    have hcop : Nat.Coprime p V := by
      refine hp.coprime_iff_not_dvd.mpr fun h => ?_
      have hmul : p * p ∣ U := by
        rcases h with ⟨t, ht⟩
        exact ⟨t, by rw [← hUV, ht]; ring⟩
      exact hp.not_isUnit (hsq p hmul)
    have hpfV : V.primeFactors = U.primeFactors.erase p :=
      PrimeMTM.primeFactors_div_prime_of_squarefree hsq hp hpdvd
    have hcardV : V.primeFactors.card = k := by
      rw [hpfV, Finset.card_erase_of_mem hp_mem, hk]; omega
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have _ : NeZero V := ⟨hVsq.ne_zero⟩
    have hih := @ih V _ hVsq hVodd hVsq.ne_zero hcardV
    have _ : Fact p.Prime := ⟨hp⟩
    have hcard_p : (Finset.univ.image (fun a : ZMod p => a ^ 2)).card = (p + 1) / 2 :=
      PrimeMTM.card_squares_zmod_odd_prime p hp2
    have heq_card : (Finset.univ.image (fun a : ZMod U => a ^ 2)).card =
        (Finset.univ.image (fun a : ZMod (p * V) => a ^ 2)).card := by
      have haux : ∀ {A B : ℕ} [NeZero A] [NeZero B], A = B →
          (Finset.univ.image (fun a : ZMod A => a ^ 2)).card =
          (Finset.univ.image (fun a : ZMod B => a ^ 2)).card := by
        intro A B _ _ h; subst h; rfl
      exact haux hUV.symm
    rw [heq_card, card_squares_zmod_mul_of_coprime hcop, hcard_p, hih]
    unfold PrimeMTM.rho
    rw [hpfV, ← Finset.mul_prod_erase _ _ hp_mem]

/-- Any affine image `a ↦ c * a^2 + s` in `ZMod U` (for odd squarefree `U`) has at most
`PrimeMTM.rho U` distinct values. -/
theorem card_affine_squares_zmod_le {U : ℕ} [NeZero U] (hsq : Squarefree U) (hodd : Odd U) (c s : ZMod U) :
    (Finset.univ.image (fun a : ZMod U => c * a ^ 2 + s)).card ≤ PrimeMTM.rho U := by
  classical
  have hcomp : Finset.univ.image (fun a : ZMod U => c * a ^ 2 + s) =
      (Finset.univ.image (fun a : ZMod U => a ^ 2)).image (fun y => c * y + s) := by
    ext z; simp [Finset.mem_image]
  rw [hcomp]
  exact le_trans Finset.card_image_le (le_of_eq (card_squares_zmod_odd_squarefree hsq hodd))

/-- Every tag emitted by `stage1HalfFastFn` equals `stage1Tag isX W1 Q (x % W3)` for some `x ∈ xs`. -/
lemma stage1HalfFastFn_tags_mem_exists (cp : ConvParams) (isX isW : Bool) (ω : FxComplex)
    (xs : List ℕ) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hxs : ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp) :
    let tags := (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1
    tags.Pairwise (· < ·) ∧
    ∀ tag ∈ tags, ∃ x ∈ xs, tag = stage1Tag isX (cpW1 cp) (cpQ cp) (x % cpW3 cp) := by
  intro tags
  have heq := stage1HalfFastFn_eq_stage1HalfFn cp isX isW ω xs hP hPJ
  have htags_eq : tags = stage1PackTags (cpP cp)
      (stage1Collapse (CompressedConvolution.mergeSortNatPair (xs.map (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpP cp) isX isW)))) := by
    dsimp only [tags]; rw [heq]; rfl
  rw [htags_eq]
  set recs := xs.map (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpP cp) isX isW)
  set sorted := CompressedConvolution.mergeSortNatPair recs
  set kv := stage1Collapse sorted
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := CompressedConvolution.mergeSortNatPair_sorted recs
  obtain ⟨hkv_pw, hkv_mem, _⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨ht_pw, ht_mem, _, _, _⟩ := stage1Pack_spec hP kv hkv_pw
  refine ⟨ht_pw, fun tag htag => ?_⟩
  rcases ht_mem tag htag with ⟨p, hp_kv, rfl⟩
  rcases hkv_mem p hp_kv with ⟨q, hq_sort, hq_eq⟩
  have hq_recs : q ∈ recs := (CompressedConvolution.mergeSortNatPair_perm recs).subset hq_sort
  rcases List.mem_map.mp hq_recs with ⟨x, hx_xs, rfl⟩
  refine ⟨x, hx_xs, ?_⟩
  rw [← hq_eq]
  dsimp only [stage1MakeRec, cpW3]
  have hx_lt : x < cpP cp * cpB2 cp * (cpQ cp * cpW1 cp) := hxs x hx_xs
  have hk_lt : (x / (cpQ cp * cpW1 cp)) / cpB2 cp < cpP cp := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by
      have hcomm : cpQ cp * cpW1 cp * cpB2 cp * cpP cp = cpP cp * cpB2 cp * (cpQ cp * cpW1 cp) := by ring
      omega)
  rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hk_lt, add_zero]

/-- If every `x ∈ xs` has `(x : ZMod W3) ∈ S`, then Stage 1 emits at most `S.card` distinct tags. -/
lemma stage1HalfFastFn_tags_card_le_of_zmod (cp : ConvParams) (isX isW : Bool) (ω : FxComplex)
    (xs : List ℕ) (S : Finset (ZMod (cpW3 cp)))
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hxs : ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp)
    (hmod : ∀ x ∈ xs, ((x : ℕ) : ZMod (cpW3 cp)) ∈ S) :
    (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length ≤ S.card := by
  classical
  have hspec := stage1HalfFastFn_tags_mem_exists cp isX isW ω xs hP hPJ hxs
  set tags := (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1
  have hnodup : tags.Nodup := hspec.1.imp (fun {a b} h => Nat.ne_of_lt h)
  have hW3_pos : 0 < cpW3 cp := Nat.mul_pos hQ hW1
  have _ : NeZero (cpW3 cp) := ⟨Nat.ne_of_gt hW3_pos⟩
  -- Map each `tag ∈ tags` to the unique `u < W3` with `stage1Tag isX W1 Q u = tag`, then to `(u : ZMod W3)`.
  let unTag : ℕ → ℕ := fun tag =>
    if isX then (tag % cpQ cp) * cpW1 cp + (tag / cpQ cp) else tag
  have hunTag_eq : ∀ u < cpW3 cp, unTag (stage1Tag isX (cpW1 cp) (cpQ cp) u) = u := by
    intro u hu
    dsimp only [unTag, stage1Tag, cpW3] at hu ⊢
    cases isX
    · rfl
    · simp only [↓reduceIte]
      have hd : u / cpW1 cp < cpQ cp := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmod_q : ((u % cpW1 cp) * cpQ cp + u / cpW1 cp) % cpQ cp = u / cpW1 cp := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      have hdiv_q : ((u % cpW1 cp) * cpQ cp + u / cpW1 cp) / cpQ cp = u % cpW1 cp := by
        rw [Nat.mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero]
      rw [hmod_q, hdiv_q, mul_comm, Nat.div_add_mod]
  have hcard_eq : tags.length = tags.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard_eq]
  refine Finset.card_le_card_of_injOn (fun tag => ((unTag tag : ℕ) : ZMod (cpW3 cp))) ?_ ?_
  · intro tag htag
    have htag' : tag ∈ tags := List.mem_toFinset.mp htag
    rcases hspec.2 tag htag' with ⟨x, hx, rfl⟩
    have hlt : x % cpW3 cp < cpW3 cp := Nat.mod_lt x hW3_pos
    dsimp only
    rw [hunTag_eq (x % cpW3 cp) hlt]
    have hcast : ((x % cpW3 cp : ℕ) : ZMod (cpW3 cp)) = (x : ZMod (cpW3 cp)) := by
      rw [← ZMod.natCast_mod x (cpW3 cp)]
    rw [hcast]
    exact hmod x hx
  · intro t1 ht1 t2 ht2 heq
    rcases hspec.2 t1 (List.mem_toFinset.mp ht1) with ⟨x1, hx1, rfl⟩
    rcases hspec.2 t2 (List.mem_toFinset.mp ht2) with ⟨x2, hx2, rfl⟩
    have hlt1 : x1 % cpW3 cp < cpW3 cp := Nat.mod_lt x1 hW3_pos
    have hlt2 : x2 % cpW3 cp < cpW3 cp := Nat.mod_lt x2 hW3_pos
    dsimp only at heq
    rw [hunTag_eq _ hlt1, hunTag_eq _ hlt2] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    rw [hval]

/-- Every element of `stage2PackUTags Q uTags` equals `t / Q` for some `t ∈ uTags`, and when
`uTags` is strictly ascending, `stage2PackUTags Q uTags` is strictly ascending. -/
lemma stage2PackUTags_strict_and_mem {Q : ℕ} (uTags : List ℕ) (hpw : uTags.Pairwise (· < ·)) :
    (stage2PackUTags Q uTags).Pairwise (· < ·) ∧
    ∀ α ∈ stage2PackUTags Q uTags, ∃ t ∈ uTags, α = t / Q := by
  have hgen : ∀ (xs : List ℕ) (hasCur : Bool) (curAlpha : ℕ),
      xs.Pairwise (· < ·) →
      (hasCur = true → ∀ t ∈ xs, curAlpha ≤ t / Q) →
      let out := (PrimeCounting.listScanRev stage2PackUTagStep (Q, (hasCur, curAlpha)) xs).2.reverse
      out.Pairwise (· < ·) ∧
      (hasCur = true → ∀ α ∈ out, curAlpha < α) ∧
      (∀ α ∈ out, ∃ t ∈ xs, α = t / Q) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _ _
      simp [PrimeCounting.listScanRev]
    | cons t rest ih =>
      intro hasCur curAlpha hpw' hcur
      have hpw_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw').2
      have ht_lt : ∀ y ∈ rest, t < y := (List.pairwise_cons.mp hpw').1
      have ht_div_le : ∀ y ∈ rest, t / Q ≤ y / Q := fun y hy => Nat.div_le_div_right (le_of_lt (ht_lt y hy))
      dsimp only [PrimeCounting.listScanRev]
      by_cases hhc : hasCur = false
      · subst hhc
        have hstep : stage2PackUTagStep ((Q, (false, curAlpha)), t) = ([t / Q], (Q, (true, t / Q))) := rfl
        rw [hstep]; dsimp only
        have hrec := ih true (t / Q) hpw_rest (fun _ y hy => ht_div_le y hy)
        dsimp only at hrec ⊢
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        refine ⟨List.pairwise_cons.mpr ⟨fun α hα => hrec.2.1 rfl α hα, hrec.1⟩,
                fun h => absurd h (by decide), fun α hα => ?_⟩
        rcases List.mem_cons.mp hα with rfl | hα'
        · exact ⟨t, List.mem_cons_self, rfl⟩
        · rcases hrec.2.2 α hα' with ⟨y, hy, rfl⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
      · have hhc' : hasCur = true := by cases hasCur <;> simp_all
        subst hhc'
        have hle_cur : curAlpha ≤ t / Q := hcur rfl t List.mem_cons_self
        by_cases heq : t / Q = curAlpha
        · have hstep : stage2PackUTagStep ((Q, (true, curAlpha)), t) = ([], (Q, (true, curAlpha))) := by
            simp [stage2PackUTagStep, heq]
          rw [hstep]; dsimp only; rw [List.append_nil]
          have hrec := ih true curAlpha hpw_rest (fun _ y hy => le_trans hle_cur (ht_div_le y hy))
          dsimp only at hrec
          refine ⟨hrec.1, hrec.2.1, fun α hα => ?_⟩
          rcases hrec.2.2 α hα with ⟨y, hy, rfl⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
        · have hlt_cur : curAlpha < t / Q := by omega
          have hstep : stage2PackUTagStep ((Q, (true, curAlpha)), t) = ([t / Q], (Q, (true, t / Q))) := by
            simp [stage2PackUTagStep, heq]
          rw [hstep]; dsimp only
          have hrec := ih true (t / Q) hpw_rest (fun _ y hy => ht_div_le y hy)
          dsimp only at hrec
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          refine ⟨List.pairwise_cons.mpr ⟨fun α hα => hrec.2.1 rfl α hα, hrec.1⟩,
                  fun _ α hα => ?_, fun α hα => ?_⟩
          · rcases List.mem_cons.mp hα with rfl | hα'
            · exact hlt_cur
            · exact lt_trans hlt_cur (hrec.2.1 rfl α hα')
          · rcases List.mem_cons.mp hα with rfl | hα'
            · exact ⟨t, List.mem_cons_self, rfl⟩
            · rcases hrec.2.2 α hα' with ⟨y, hy, rfl⟩
              exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
  have h := hgen uTags false 0 hpw (fun h => absurd h (by decide))
  exact ⟨h.1, h.2.2⟩

/-- If every `x ∈ xs` has `(x : ZMod W1) ∈ S`, then `stage2PackUTags Q` on the `isX = true`
Stage 1 output emits at most `S.card` distinct `W₁`-residues. -/
lemma stage2PackUTags_card_le_of_zmod (cp : ConvParams) (isW : Bool) (ω : FxComplex)
    (xs : List ℕ) (S : Finset (ZMod (cpW1 cp)))
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hxs : ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp)
    (hmod : ∀ x ∈ xs, ((x : ℕ) : ZMod (cpW1 cp)) ∈ S) :
    (stage2PackUTags (cpQ cp) (stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1).length ≤ S.card := by
  classical
  have hspec := stage1HalfFastFn_tags_mem_exists cp true isW ω xs hP hPJ hxs
  have h2 := stage2PackUTags_strict_and_mem (Q := cpQ cp) _ hspec.1
  set alphas := stage2PackUTags (cpQ cp) (stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1
  have hnodup : alphas.Nodup := h2.1.imp (fun {a b} h => Nat.ne_of_lt h)
  have hW1_pos : 0 < cpW1 cp := hW1
  have hW3_pos : 0 < cpQ cp * cpW1 cp := Nat.mul_pos hQ hW1
  have _ : NeZero (cpW1 cp) := ⟨Nat.ne_of_gt hW1_pos⟩
  have hα_spec : ∀ α ∈ alphas, ∃ x ∈ xs, α = x % cpW1 cp := by
    intro α hα
    rcases h2.2 α hα with ⟨tag, htag, rfl⟩
    rcases hspec.2 tag htag with ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    dsimp only [stage1Tag, cpW3]
    simp only [↓reduceIte]
    have hu_lt : x % (cpQ cp * cpW1 cp) < cpW1 cp * cpQ cp := by
      rw [Nat.mul_comm (cpW1 cp) (cpQ cp)]; exact Nat.mod_lt x hW3_pos
    have hd : (x % (cpQ cp * cpW1 cp)) / cpW1 cp < cpQ cp := Nat.div_lt_of_lt_mul hu_lt
    rw [Nat.mul_comm (x % (cpQ cp * cpW1 cp) % cpW1 cp), Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero,
        Nat.mod_mul_left_mod x (cpQ cp) (cpW1 cp)]
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_le_card_of_injOn (fun α => ((α : ℕ) : ZMod (cpW1 cp))) ?_ ?_
  · intro α hα
    rcases hα_spec α (List.mem_toFinset.mp hα) with ⟨x, hx, rfl⟩
    dsimp only
    rw [ZMod.natCast_mod x (cpW1 cp)]
    exact hmod x hx
  · intro a1 ha1 a2 ha2 heq
    rcases hα_spec a1 (List.mem_toFinset.mp ha1) with ⟨x1, _, rfl⟩
    rcases hα_spec a2 (List.mem_toFinset.mp ha2) with ⟨x2, _, rfl⟩
    dsimp only at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt x1 hW1_pos),
        ZMod.val_natCast_of_lt (Nat.mod_lt x2 hW1_pos)] at hval
    exact hval

/-- CRT sparsity for `oddSquaresShifted lo hi` modulo any odd squarefree `U`. -/
lemma oddSquaresShifted_zmod_subset {U lo hi : ℕ} (hsq : Squarefree U) (hodd : Odd U) :
    ∃ S : Finset (ZMod U), S.card ≤ PrimeMTM.rho U ∧
      ∀ x ∈ oddSquaresShifted lo hi, ((x : ℕ) : ZMod U) ∈ S := by
  classical
  have _ : NeZero U := ⟨hsq.ne_zero⟩
  refine ⟨Finset.univ.image (fun a : ZMod U => (1 : ZMod U) * a ^ 2 + (-(lo : ZMod U))),
    card_affine_squares_zmod_le hsq hodd 1 (-(lo : ZMod U)), fun x hx => ?_⟩
  rcases (oddSquaresShifted_mem_iff lo hi x).mp hx with ⟨a, _, hlo, _, rfl⟩
  refine Finset.mem_image.mpr ⟨(a : ZMod U), Finset.mem_univ _, ?_⟩
  rw [Nat.cast_sub hlo, Nat.cast_pow]; ring

/-- CRT sparsity for `scaledSquaresShiftedTight c lo hi` modulo any odd squarefree `U`. -/
lemma scaledSquaresShiftedTight_zmod_subset {U c lo hi : ℕ} (hc : 1 ≤ c)
    (hsq : Squarefree U) (hodd : Odd U) :
    ∃ S : Finset (ZMod U), S.card ≤ PrimeMTM.rho U ∧
      ∀ x ∈ scaledSquaresShiftedTight c lo hi, ((x : ℕ) : ZMod U) ∈ S := by
  classical
  have _ : NeZero U := ⟨hsq.ne_zero⟩
  refine ⟨Finset.univ.image (fun b : ZMod U => (c : ZMod U) * b ^ 2 + (-(lo : ZMod U))),
    card_affine_squares_zmod_le hsq hodd (c : ZMod U) (-(lo : ZMod U)), fun x hx => ?_⟩
  rw [scaledSquaresShiftedTight_eq hc] at hx
  rcases (scaledSquaresShifted_mem_iff hc lo hi x).mp hx with ⟨b, _, hlo, _, rfl⟩
  refine Finset.mem_image.mpr ⟨(b : ZMod U), Finset.mem_univ _, ?_⟩
  rw [Nat.cast_sub hlo, Nat.cast_mul, Nat.cast_pow]; ring

/-- CRT sparsity for `h3ReversedSquares lo hi` modulo any odd squarefree `U`. -/
lemma h3ReversedSquares_zmod_subset {U lo hi : ℕ} (hhi_ev : 2 ∣ hi)
    (hsq : Squarefree U) (hodd : Odd U) :
    ∃ S : Finset (ZMod U), S.card ≤ PrimeMTM.rho U ∧
      ∀ x ∈ h3ReversedSquares lo hi, ((x : ℕ) : ZMod U) ∈ S := by
  classical
  have _ : NeZero U := ⟨hsq.ne_zero⟩
  refine ⟨Finset.univ.image (fun b : ZMod U => (-(2 : ZMod U)) * b ^ 2 + ((hi / 2 : ℕ) : ZMod U)),
    card_affine_squares_zmod_le hsq hodd (-(2 : ZMod U)) ((hi / 2 : ℕ) : ZMod U), fun x hx => ?_⟩
  rcases (h3ReversedSquares_mem_iff hhi_ev x).mp hx with ⟨b, _, _, hhi, rfl⟩
  have hle : 2 * b ^ 2 ≤ hi / 2 := by omega
  refine Finset.mem_image.mpr ⟨(b : ZMod U), Finset.mem_univ _, ?_⟩
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Dyadic `H₃` Stage 1 collects at most `PrimeMTM.rho W₁` occupied `W₁`-residues when `W₁ ∣ yI`,
`W₁ ∣ L2`, and `W₁` is odd squarefree. -/
lemma h3DyadicStage1Fn_alphas_card_le_rhoW1 (cp : ConvParams) (X L yI e L2 : ℕ) (ω : FxComplex)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hW1_sq : Squarefree (cpW1 cp)) (hW1_odd : Odd (cpW1 cp))
    (hW1_yI : cpW1 cp ∣ yI) (hW1_L2 : cpW1 cp ∣ L2)
    (hL2_eq : L2 = cpP cp * cpB2 cp * cpW3 cp) :
    (h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, ω)))).1.1.length ≤ PrimeMTM.rho (cpW1 cp) := by
  classical
  set alphas := (h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, ω)))).1.1
  have hpw : alphas.Pairwise (· < ·) := sortDedupNat_strict _
  have hnodup : alphas.Nodup := hpw.imp (fun {a b} h => Nat.ne_of_lt h)
  have hW1_pos : 0 < cpW1 cp := hW1
  have hW3_pos : 0 < cpW3 cp := Nat.mul_pos hQ hW1
  have _ : NeZero (cpW1 cp) := ⟨Nat.ne_of_gt hW1_pos⟩
  set Sq := Finset.univ.image (fun a : ZMod (cpW1 cp) => a ^ 2)
  have hSq_card : Sq.card = PrimeMTM.rho (cpW1 cp) := card_squares_zmod_odd_squarefree hW1_sq hW1_odd
  rw [← hSq_card, ← List.toFinset_card_of_nodup hnodup]
  -- Every `α ∈ alphas` is `< W₁` and `(α : ZMod W₁) ∈ Sq`!
  have hα_mem : ∀ α ∈ alphas, α < cpW1 cp ∧ ((α : ℕ) : ZMod (cpW1 cp)) ∈ Sq := by
    intro α hα
    dsimp only [alphas, h3DyadicStage1Fn, dyadicCollectAlphasFn] at hα
    rw [sortDedupNat_mem, List.mem_map] at hα
    rcases hα with ⟨tag, htag_fl, rfl⟩
    rcases List.mem_flatten.mp htag_fl with ⟨ts, hts_app, htag_ts⟩
    have hts_one : ∃ (isW : Bool) (σ : ℕ), σ < 2 ^ e ∧
        ts = (stage1HalfFastFn ((cp, (true, isW)), (ω,
          oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))))).1 := by
      rcases List.mem_append.mp hts_app with h1 | h2
      · dsimp only [dyadicS1HalfBuildFn] at h1
        rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        dsimp only [h3NearUsFn] at hxs
        rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
        have hsum : yI + σ * L2 + L2 = yI + (σ + 1) * L2 := by ring
        refine ⟨true, σ, List.mem_range.mp hσ, ?_⟩
        dsimp only [h3NearUsStepFn]; rw [hsum]
      · dsimp only [dyadicS1HalfBuildFn] at h2
        rcases List.mem_map.mp h2 with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        dsimp only [h3NearUsFn] at hxs
        rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
        have hsum : yI + σ * L2 + L2 = yI + (σ + 1) * L2 := by ring
        refine ⟨false, σ, List.mem_range.mp hσ, ?_⟩
        dsimp only [h3NearUsStepFn]; rw [hsum]
    rcases hts_one with ⟨isW, σ, _, rfl⟩
    set lo := yI + σ * L2
    set hi := min (yI + (σ + 1) * L2) (2 * X + 2 * L)
    have hxs_lt : ∀ x ∈ oddSquaresShifted lo hi, x < cpP cp * cpB2 cp * cpW3 cp := by
      intro x hx
      rcases (oddSquaresShifted_mem_iff lo hi x).mp hx with ⟨a, _, hlo, hhi, rfl⟩
      have : hi ≤ lo + L2 := by
        have h1 : yI + (σ + 1) * L2 = lo + L2 := by dsimp only [lo]; ring
        exact le_trans (min_le_left _ _) (le_of_eq h1)
      rw [← hL2_eq]; omega
    have hspec := stage1HalfFastFn_tags_mem_exists cp true isW ω (oddSquaresShifted lo hi) hP hPJ hxs_lt
    rcases hspec.2 tag htag_ts with ⟨x, hx, rfl⟩
    dsimp only [stage1Tag, cpW3]
    simp only [↓reduceIte]
    have hW3_pos' : 0 < cpQ cp * cpW1 cp := hW3_pos
    have hu_lt : x % (cpQ cp * cpW1 cp) < cpW1 cp * cpQ cp := by
      rw [Nat.mul_comm (cpW1 cp) (cpQ cp)]; exact Nat.mod_lt x hW3_pos'
    have hd : (x % (cpQ cp * cpW1 cp)) / cpW1 cp < cpQ cp := Nat.div_lt_of_lt_mul hu_lt
    have hdiv_eq : ((x % (cpQ cp * cpW1 cp) % cpW1 cp) * cpQ cp +
        (x % (cpQ cp * cpW1 cp)) / cpW1 cp) / cpQ cp = x % cpW1 cp := by
      rw [Nat.mul_comm (x % (cpQ cp * cpW1 cp) % cpW1 cp), Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero,
          Nat.mod_mul_left_mod x (cpQ cp) (cpW1 cp)]
    rw [hdiv_eq]
    refine ⟨Nat.mod_lt x hW1_pos, ?_⟩
    rcases (oddSquaresShifted_mem_iff lo hi x).mp hx with ⟨a, _, hlo, _, rfl⟩
    have hlo_dvd : cpW1 cp ∣ lo := dvd_add hW1_yI (dvd_mul_of_dvd_right hW1_L2 σ)
    have hlo_zero : ((lo : ℕ) : ZMod (cpW1 cp)) = 0 := (ZMod.natCast_eq_zero_iff lo (cpW1 cp)).mpr hlo_dvd
    rw [ZMod.natCast_mod (a ^ 2 - lo) (cpW1 cp), Nat.cast_sub hlo, hlo_zero, sub_zero, Nat.cast_pow]
    exact Finset.mem_image.mpr ⟨(a : ZMod (cpW1 cp)), Finset.mem_univ _, rfl⟩
  refine Finset.card_le_card_of_injOn (fun α => ((α : ℕ) : ZMod (cpW1 cp))) ?_ ?_
  · intro α hα; exact (hα_mem α (List.mem_toFinset.mp hα)).2
  · intro a1 ha1 a2 ha2 heq
    have h1 := (hα_mem a1 (List.mem_toFinset.mp ha1)).1
    have h2 := (hα_mem a2 (List.mem_toFinset.mp ha2)).1
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hval

/-! ## Section 2: Concrete Theorem 2 Parameters & Decidable Guard -/

/-- Bit-width proxy `|p.n| + 1` for `p : SieveParams`. -/
def thm2ConvBitN (p : SieveParams) : ℕ := (natEnc p.n).length + 1

/-- Batch prime-counting precision parameter `T ≈ n / 2^(60 * |N1hat|) = Θ(n / N₁^60)`. -/
def thm2BatchT (p : SieveParams) : ℕ :=
  let L := thm2ConvBitN p
  let denom := 2 ^ (60 * (natEnc p.N1hat).length)
  min p.n (max (2 * L + 4) (p.n / denom + 1))

/-- Small-prime bootstrap cutoff `n₀`: smallest multiple of `p.W3` that is `≥ max 3 (√n + 1)`. -/
def thm2SmallCutoffN0 (p : SieveParams) : ℕ :=
  if p.W3 = 0 then 0
  else
    let target := max 3 (Nat.sqrt p.n + 1)
    ((target + p.W3 - 1) / p.W3) * p.W3

/-- Common convolution fixed-point precision `B = 12 * bitN + 2 * B₂ * R₄ + 80` (`= O(N₁)`). -/
def thm2ConvB (p : SieveParams) : ℕ :=
  12 * thm2ConvBitN p + 2 * p.B2 * p.R4 + 80

/-- Common convolution Kronecker width `B₃ = 2 * B + 20 * bitN + 4 * B₂ * R₄ + 100` (`= O(N₁)`). -/
def thm2ConvB3 (p : SieveParams) : ℕ :=
  2 * thm2ConvB p + 20 * thm2ConvBitN p + 4 * p.B2 * p.R4 + 100

/-- Outer convolution parameters (`cp`) for segments of length `L₁`. -/
def thm2OuterConvParams (p : SieveParams) : ConvParams :=
  let denom := p.B2 * p.W3
  let P := if denom = 0 then 1 else max 1 ((2 * p.L1) / denom)
  let s := max 2 (natEnc (2 * P)).length
  let B := thm2ConvB p
  let B3 := thm2ConvB3 p
  ((((p.W1, p.Q), (p.B2, p.R4)), ((P, s), (B, B3))), ((p.B1, p.R2), (p.irredF2, p.W2)))

/-- Dyadic depth `e = max 1 (10 * |N1hat| + 2)` for `H₃` near-diagonal (`h = 2^e = Θ(N₁^10)`). -/
def thm2NearE (p : SieveParams) : ℕ :=
  max 1 (10 * (natEnc p.N1hat).length + 2)

/-- Even `P_near ≥ 2` such that `2^e * (P_near * B₂ * W₃) ≥ 4 * L₁`. -/
def thm2NearP (p : SieveParams) : ℕ :=
  let e := thm2NearE p
  let unit := 2 * 2 ^ e * p.B2 * p.W3
  if unit = 0 then 2
  else 2 * max 1 ((4 * p.L1 + unit - 1) / unit)

/-- Near-diagonal dyadic block length `L₂ = P_near * B₂ * W₃` (divisible by `2 * W₃`). -/
def thm2NearL2 (p : SieveParams) : ℕ :=
  thm2NearP p * p.B2 * p.W3

/-- Inner `H₃` near-diagonal dyadic convolution parameters (`cpNear`). -/
def thm2NearConvParams (p : SieveParams) : ConvParams :=
  let P := thm2NearP p
  let s := max 2 (natEnc (2 * P)).length
  let B := thm2ConvB p
  let B3 := thm2ConvB3 p
  ((((p.W1, p.Q), (p.B2, p.R4)), ((P, s), (B, B3))), ((p.B1, p.R2), (p.irredF2, p.W2)))

/-- Uniform bit-width parameter `W = O(N₁)` for `EvalIntervalSizeHyp`, `tmXorGapStreamIntoTape`, `tmDecodeCertifyInterval`. -/
def thm2WorkW (p : SieveParams) : ℕ :=
  600 * thm2ConvBitN p + 120 * p.B2 * p.R4 + 4000

/-- Small bit-width parameter `Ws = O(N₂)` for `tmXorGapStreamIntoTape` (`W₁, B₁, R₂, irredF2`). -/
def thm2WorkWs (p : SieveParams) : ℕ :=
  (natEnc p.W1).length + (natEnc p.B1).length + (natEnc p.R2).length + (natEnc p.irredF2).length + 4

/-- Geometric `W₃`-aligned epoch partition of `[lo, L₁)` emitted in **descending** order
`[(X_{m-1}, L₁), ..., (X_0, X_1)]` so right-to-left tape peeling is a geometric series `O(|T₀|)`. -/
def thm2S0EpochsRevAux (lo L1 : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | fuel + 1 =>
      if lo = 0 ∨ L1 ≤ lo then []
      else if L1 ≤ 5 * lo then [(lo, L1)]
      else thm2S0EpochsRevAux (4 * lo) L1 fuel ++ [(lo, 4 * lo)]

/-- Descending geometric epochs partitioning `[n₀, L₁)`. -/
def thm2S0EpochsRev (n0 L1 : ℕ) : List (ℕ × ℕ) :=
  thm2S0EpochsRevAux n0 L1 ((natEnc L1).length + 2)

/-- Ascending geometric epochs partitioning `[n₀, L₁)`. -/
def thm2S0Epochs (n0 L1 : ℕ) : List (ℕ × ℕ) :=
  (thm2S0EpochsRev n0 L1).reverse

/-- Decidable fast-path guard for Theorem 2: checked at runtime by the `FinTM2` machine (falling
back to `tmPrimesUpToSmall` when false, which happens only for boundedly many small `N`). -/
def thm2FastGuard (N : ℕ) (p : SieveParams) : Bool :=
  let T := thm2BatchT p
  let Lbit := thm2ConvBitN p
  let Δ₀ := disagreementRadius p.n Lbit T
  let n0 := thm2SmallCutoffN0 p
  let cp := thm2OuterConvParams p
  let cpNear := thm2NearConvParams p
  let e := thm2NearE p
  let L2 := thm2NearL2 p
  let W := thm2WorkW p
  decide (
    100 ≤ N ∧ N < p.n ∧
    1 ≤ p.N1hat ∧ 1 ≤ p.W1 ∧ 2 ≤ p.W2 ∧ 1 ≤ p.W3 ∧ 1 ≤ p.Q ∧
    1 ≤ p.R1 ∧ 2 ≤ p.R2 ∧ 1 ≤ p.R3 ∧ 1 ≤ p.R4 ∧ 1 ≤ p.B1 ∧ 1 ≤ p.B2 ∧ 2 ≤ p.L1 ∧
    p.Q * p.W1 = p.W3 ∧ p.B1 = 2 * p.R2 * p.R3 ∧ p.n = p.R1 * p.L1 ∧
    p.W2 ≤ p.n ∧
    2 * Lbit + 4 ≤ T ∧ T ≤ p.n ∧ 2 * Δ₀ + 1 < p.W2 ∧
    3 ≤ n0 ∧ Nat.sqrt p.n + 1 ≤ n0 ∧ n0 < p.L1 ∧
    2 * p.B2 * p.W3 ∣ p.L1 ∧
    2 ^ e ≤ p.n ∧ L2 ≤ 2 * p.L1 ∧ 2 ^ e * L2 ≤ 16 * p.L1 ∧
    cpJ cp ≤ 4 * p.n ∧ cpJ cpNear ≤ 4 * p.n ∧
    (convParamsEnc cp).length + (convParamsEnc cpNear).length + 200 ≤ W ∧
    (natEnc (100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 + 100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100)).length ≤ W ∧
    thm2WorkWs p ≤ W ∧
    p.B2 * p.R4 ≤ p.N1hat ∧ p.N1hat ≤ 2 * Lbit
  )

/-! ## Section 3: Geometric Epoch & Precondition Discharge Lemmas -/

/-- Exact structural specification and geometric decay of `thm2S0EpochsRevAux`:
`lo * 4 ^ es.length ≤ 4 * L1` and `(es.getD i (0, 0)).2 * 4 ^ i ≤ 4 * L1`. -/
lemma thm2S0EpochsRevAux_full (W3 L1 : ℕ) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo < L1 → W3 ∣ lo → W3 ∣ L1 → L1 < lo * 4 ^ fuel →
      let es := thm2S0EpochsRevAux lo L1 fuel
      es.length ≤ fuel ∧
      es ≠ [] ∧
      lo * 4 ^ es.length ≤ 4 * L1 ∧
      (∀ ab ∈ es, lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ L1 ∧ ab.2 ≤ 5 * ab.1 ∧ W3 ∣ ab.1 ∧ W3 ∣ ab.2) ∧
      (es.reverse.map fun ab => List.range' ab.1 (ab.2 - ab.1)).flatten = List.range' lo (L1 - lo) ∧
      (∀ i < es.length, (es.getD i (0, 0)).2 * 4 ^ i ≤ 4 * L1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo _ hlt _ _ hpow
    simp only [pow_zero, mul_one] at hpow; omega
  | succ fuel ih =>
    intro lo hlo hlt hWlo hWL1 hpow
    dsimp only [thm2S0EpochsRevAux]
    have hne0 : ¬ (lo = 0 ∨ L1 ≤ lo) := by omega
    simp only [hne0, ↓reduceIte]
    by_cases h5 : L1 ≤ 5 * lo
    · simp only [h5, ↓reduceIte]
      refine ⟨by simp, by simp, by simp; omega, ?_, by simp, ?_⟩
      · intro ab hab; simp only [List.mem_singleton] at hab; subst hab
        exact ⟨le_rfl, hlt, le_rfl, h5, hWlo, hWL1⟩
      · intro i hi; simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0; simp; omega
    · simp only [h5, ↓reduceIte]
      have h4lo_lt : 4 * lo < L1 := by omega
      have hW4lo : W3 ∣ 4 * lo := dvd_mul_of_dvd_right hWlo 4
      have hpow' : L1 < (4 * lo) * 4 ^ fuel := by
        have : (4 * lo) * 4 ^ fuel = lo * 4 ^ (fuel + 1) := by rw [pow_succ]; ring
        omega
      have hrec := ih (4 * lo) (by omega) h4lo_lt hW4lo hWL1 hpow'
      dsimp only at hrec
      set rest := thm2S0EpochsRevAux (4 * lo) L1 fuel
      have hpow_tot : lo * 4 ^ (rest ++ [(lo, 4 * lo)]).length ≤ 4 * L1 := by
        simp only [List.length_append, List.length_singleton, pow_succ]
        have : lo * (4 ^ rest.length * 4) = (4 * lo) * 4 ^ rest.length := by ring
        rw [this]; exact hrec.2.2.1
      refine ⟨by simp; omega, by simp, hpow_tot, ?_, ?_, ?_⟩
      · intro ab hab
        rcases List.mem_append.mp hab with h1 | h2
        · have h := hrec.2.2.2.1 ab h1
          exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨le_rfl, by omega, by omega, by omega, hWlo, hW4lo⟩
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.flatten_cons, hrec.2.2.2.2.1]
        dsimp only
        have h1 : 4 * lo - lo + (L1 - 4 * lo) = L1 - lo := by omega
        have h2 : lo + 1 * (4 * lo - lo) = 4 * lo := by omega
        have h3 := List.range'_append (s := lo) (m := 4 * lo - lo) (n := L1 - 4 * lo) (step := 1)
        rw [h2, h1] at h3; exact h3
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_r : i < rest.length
        · have hget : (rest ++ [(lo, 4 * lo)]).getD i (0, 0) = rest.getD i (0, 0) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_r]
          rw [hget]
          exact hrec.2.2.2.2.2 i hlt_r
        · have hi_eq : i = rest.length := by omega
          subst hi_eq
          have hget : (rest ++ [(lo, 4 * lo)]).getD rest.length (0, 0) = (lo, 4 * lo) := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget]; exact hrec.2.2.1

/-- Complete specification of `thm2S0EpochsRev` / `thm2S0Epochs` on `[n₀, L₁)`. -/
theorem thm2S0EpochsRev_spec {W3 n0 L1 : ℕ}
    (hn0 : 1 ≤ n0) (hlt : n0 < L1) (hWn0 : W3 ∣ n0) (hWL1 : W3 ∣ L1) :
    let es := thm2S0EpochsRev n0 L1
    es.length ≤ (natEnc L1).length + 2 ∧
    es ≠ [] ∧
    (∀ ab ∈ es, n0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ L1 ∧ ab.2 ≤ 5 * ab.1 ∧ W3 ∣ ab.1 ∧ W3 ∣ ab.2) ∧
    ((thm2S0Epochs n0 L1).map fun ab => List.range' ab.1 (ab.2 - ab.1)).flatten =
      List.range' n0 (L1 - n0) ∧
    (∀ i < es.length, (es.getD i (0, 0)).2 * 4 ^ i ≤ 4 * L1) := by
  have hpow : L1 < n0 * 4 ^ ((natEnc L1).length + 2) := by
    have h1 : L1 < 2 ^ (natEnc L1).length := TapeSubroutines.lt_two_pow_natEnc_length L1
    have h2 : 2 ^ (natEnc L1).length ≤ 4 ^ ((natEnc L1).length + 2) := by
      calc 2 ^ (natEnc L1).length ≤ 2 ^ ((natEnc L1).length + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 4 ^ ((natEnc L1).length + 2) := Nat.pow_le_pow_left (by decide) _
    have h3 : 4 ^ ((natEnc L1).length + 2) ≤ n0 * 4 ^ ((natEnc L1).length + 2) := Nat.le_mul_of_pos_left _ hn0
    omega
  have h := thm2S0EpochsRevAux_full W3 L1 ((natEnc L1).length + 2) n0 hn0 hlt hWn0 hWL1 hpow
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Unpack `thm2FastGuard N p = true` into its propositional conjunction. -/
lemma thm2FastGuard_eq_true_iff (N : ℕ) (p : SieveParams) :
    thm2FastGuard N p = true ↔
      let T := thm2BatchT p
      let Lbit := thm2ConvBitN p
      let Δ₀ := disagreementRadius p.n Lbit T
      let n0 := thm2SmallCutoffN0 p
      let cp := thm2OuterConvParams p
      let cpNear := thm2NearConvParams p
      let e := thm2NearE p
      let L2 := thm2NearL2 p
      let W := thm2WorkW p
      100 ≤ N ∧ N < p.n ∧
      1 ≤ p.N1hat ∧ 1 ≤ p.W1 ∧ 2 ≤ p.W2 ∧ 1 ≤ p.W3 ∧ 1 ≤ p.Q ∧
      1 ≤ p.R1 ∧ 2 ≤ p.R2 ∧ 1 ≤ p.R3 ∧ 1 ≤ p.R4 ∧ 1 ≤ p.B1 ∧ 1 ≤ p.B2 ∧ 2 ≤ p.L1 ∧
      p.Q * p.W1 = p.W3 ∧ p.B1 = 2 * p.R2 * p.R3 ∧ p.n = p.R1 * p.L1 ∧
      p.W2 ≤ p.n ∧
      2 * Lbit + 4 ≤ T ∧ T ≤ p.n ∧ 2 * Δ₀ + 1 < p.W2 ∧
      3 ≤ n0 ∧ Nat.sqrt p.n + 1 ≤ n0 ∧ n0 < p.L1 ∧
      2 * p.B2 * p.W3 ∣ p.L1 ∧
      2 ^ e ≤ p.n ∧ L2 ≤ 2 * p.L1 ∧ 2 ^ e * L2 ≤ 16 * p.L1 ∧
      cpJ cp ≤ 4 * p.n ∧ cpJ cpNear ≤ 4 * p.n ∧
      (convParamsEnc cp).length + (convParamsEnc cpNear).length + 200 ≤ W ∧
      (natEnc (100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 + 100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100)).length ≤ W ∧
      thm2WorkWs p ≤ W ∧
      p.B2 * p.R4 ≤ p.N1hat ∧ p.N1hat ≤ 2 * Lbit := by
  unfold thm2FastGuard
  simp only [decide_eq_true_eq]

/-- Helper bound: every `packWeightedCoeff` and `packUnweightedCoeff` and weighted sum of a list
`xs` with `xs.length ≤ M` is bounded by `M * 2^(B2 * R4)`. -/
private lemma packCoeffs_le_len_mul_pow {B2 W3 : ℕ} (hB2 : 1 ≤ B2) (hW3 : 1 ≤ W3) (R4 : ℕ) (xs : List ℕ) (u k : ℕ) :
    packWeightedCoeff B2 W3 R4 xs u k ≤ xs.length * 2 ^ (B2 * R4) ∧
    packUnweightedCoeff B2 W3 xs u k ≤ xs.length * 2 ^ (B2 * R4) ∧
    (xs.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum ≤ xs.length * 2 ^ (B2 * R4) := by
  have hsum_le : ∀ (ls : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ x ∈ ls, f x ≤ B) → (ls.map f).sum ≤ ls.length * B := by
    intro ls f B hf
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      omega
  have hterm : ∀ x ∈ xs, 2 ^ (R4 * ((x / W3) % B2)) ≤ 2 ^ (B2 * R4) := fun x _ => by
    apply Nat.pow_le_pow_right (by decide)
    have hlt : (x / W3) % B2 < B2 := Nat.mod_lt _ hB2
    have h1 : R4 * ((x / W3) % B2) ≤ R4 * B2 := Nat.mul_le_mul_left R4 (le_of_lt hlt)
    rw [mul_comm R4 B2] at h1; exact h1
  have h3 : (xs.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum ≤ xs.length * 2 ^ (B2 * R4) :=
    hsum_le xs _ _ hterm
  have hcnt_sum : ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) ≤ xs.length := by
    clear hterm h3
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
      have hbeq : ∑ j ∈ Finset.range B2, (if (a == (k * B2 + j) * W3 + u) then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ j0 ∈ Finset.range B2, a = (k * B2 + j0) * W3 + u
        · rcases hex with ⟨j0, hj0, ha⟩
          rw [Finset.sum_eq_single j0]
          · simp [ha]
          · intro j _ hne
            have hne' : a ≠ (k * B2 + j) * W3 + u := by
              rw [ha]; intro heq
              have h1 : (k * B2 + j0) * W3 = (k * B2 + j) * W3 := by omega
              have h2 : k * B2 + j0 = k * B2 + j := Nat.eq_of_mul_eq_mul_right hW3 h1
              exact hne (by omega)
            simp [beq_iff_eq, hne']
          · intro h; exact absurd hj0 h
        · push Not at hex
          have h0 : ∑ j ∈ Finset.range B2, (if (a == (k * B2 + j) * W3 + u) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [beq_iff_eq, hex j hj]
          omega
      exact Nat.add_le_add ih hbeq
  have h1 : packWeightedCoeff B2 W3 R4 xs u k ≤ xs.length * 2 ^ (B2 * R4) := by
    unfold packWeightedCoeff
    have hpt : ∀ j ∈ Finset.range B2,
        xs.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j ≤
          xs.count ((k * B2 + j) * W3 + u) * 2 ^ (B2 * R4) := by
      intro j hj
      have hj_lt : j < B2 := Finset.mem_range.mp hj
      refine Nat.mul_le_mul_left _ ?_
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc R4 * j ≤ R4 * B2 := Nat.mul_le_mul_left R4 (le_of_lt hj_lt)
        _ = B2 * R4 := mul_comm R4 B2
    calc ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j
        ≤ ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * 2 ^ (B2 * R4) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u)) * 2 ^ (B2 * R4) := (Finset.sum_mul _ _ _).symm
      _ ≤ xs.length * 2 ^ (B2 * R4) := Nat.mul_le_mul_right _ hcnt_sum
  have h2 : packUnweightedCoeff B2 W3 xs u k ≤ xs.length * 2 ^ (B2 * R4) := by
    unfold packUnweightedCoeff
    exact le_trans hcnt_sum (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  exact ⟨h1, h2, h3⟩

/-- Length bound for `oddSquaresShifted lo hi`: `≤ hi + 2`. -/
private lemma oddSquaresShifted_length_le_hi (lo hi : ℕ) :
    (oddSquaresShifted lo hi).length ≤ hi + 2 := by
  have h := oddSquaresShifted_length_le lo hi
  have hsq : Nat.sqrt hi ≤ hi := Nat.sqrt_le_self hi
  omega

/-- Length bound for `scaledSquaresShiftedTight c lo hi`: `≤ hi + 2`. -/
private lemma scaledSquaresShiftedTight_length_le_hi (c lo hi : ℕ) :
    (scaledSquaresShiftedTight c lo hi).length ≤ hi + 2 := by
  have h := scaledSquaresShiftedTight_length_le c lo hi
  have hsq : Nat.sqrt (hi / max 1 c) ≤ hi := le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)
  omega

/-- Length bound for `h3ReversedSquares lo hi`: `≤ hi + 2`. -/
private lemma h3ReversedSquares_length_le_hi (lo hi : ℕ) :
    (h3ReversedSquares lo hi).length ≤ hi + 2 := by
  have h := h3ReversedSquares_length_le lo hi
  have hsq : Nat.sqrt (hi / 4) ≤ hi := le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)
  omega

/-- Uniform precision certificate: `thm2ConvB` and `thm2ConvB3` satisfy `MultiConvPrec` for any
pair list of length `≤ 2 * n` whose lists all have length `≤ 4 * n + 2`. -/
private lemma thm2Outer_multiConvPrec (p : SieveParams) (pairs : List (List ℕ × List ℕ))
    (hW1 : 1 ≤ p.W1) (hQ : 1 ≤ p.Q) (hB2 : 1 ≤ p.B2) (hR4 : 1 ≤ p.R4)
    (_hL1 : 2 ≤ p.L1) (hQW1 : p.Q * p.W1 = p.W3) (_h2B2W3 : 2 * p.B2 * p.W3 ∣ p.L1)
    (hW3_le_n : p.W3 ≤ p.n) (_hn : 1 ≤ p.n)
    (hJ_le : cpJ (thm2OuterConvParams p) ≤ 4 * p.n)
    (hK_le : pairs.length ≤ 2 * p.n)
    (hLen : ∀ pr ∈ pairs, pr.1.length ≤ 4 * p.n + 2 ∧ pr.2.length ≤ 4 * p.n + 2) :
    MultiConvPrec (thm2OuterConvParams p) pairs ((4 * p.n + 2) * 2 ^ (p.B2 * p.R4)) := by
  set cp := thm2OuterConvParams p
  set bitN := thm2ConvBitN p
  set A := (4 * p.n + 2) * 2 ^ (p.B2 * p.R4)
  have hbitN_lt : p.n < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have hle : 2 ^ (natEnc p.n).length ≤ 2 ^ bitN := Nat.pow_le_pow_right (by decide) (by dsimp only [bitN, thm2ConvBitN]; omega)
    omega
  have hW3_pos : 1 ≤ p.W3 := by rw [← hQW1]; exact Nat.mul_pos hQ hW1
  have hB2W3_pos : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2 hW3_pos
  have hP_ge1 : 1 ≤ cpP cp := by
    dsimp only [cp, thm2OuterConvParams, cpP]
    simp only [Nat.ne_of_gt hB2W3_pos, ↓reduceIte]; exact le_max_left _ _
  have h2PJ : 2 * cpP cp ≤ cpJ cp := by
    dsimp only [cp, thm2OuterConvParams, cpP, cpJ, cpS]
    set P := if p.B2 * p.W3 = 0 then 1 else max 1 (2 * p.L1 / (p.B2 * p.W3))
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hW1_le_n : p.W1 ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n
  have hA1_le : A + 1 ≤ 2 ^ (bitN + 3 + p.B2 * p.R4) := by
    dsimp only [A]
    have h1 : 4 * p.n + 3 ≤ 2 ^ (bitN + 3) := by
      have : 2 ^ (bitN + 3) = 8 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    have h2 : (4 * p.n + 2) * 2 ^ (p.B2 * p.R4) + 1 ≤ (4 * p.n + 3) * 2 ^ (p.B2 * p.R4) := by
      have : 1 ≤ 2 ^ (p.B2 * p.R4) := Nat.one_le_two_pow; nlinarith
    calc A + 1 ≤ (4 * p.n + 3) * 2 ^ (p.B2 * p.R4) := h2
      _ ≤ 2 ^ (bitN + 3) * 2 ^ (p.B2 * p.R4) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (bitN + 3 + p.B2 * p.R4) := (pow_add 2 _ _).symm
  have hK1_le : pairs.length + 1 ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW3_1 : cpW3 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have hcpW3 : cpW3 cp = p.W3 := hQW1
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW1_1 : cpW1 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm2OuterConvParams, cpW1]; omega
  have hJ_pow : cpJ cp ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hQ_pow : cpQ cp ≤ 2 ^ (bitN + 2) := by
    have hQ_le_n : p.Q ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm2OuterConvParams, cpQ]; omega
  have hB_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB3_eq : cpB3 cp = 2 * cpB cp + 20 * bitN + 4 * p.B2 * p.R4 + 100 := rfl
  have hPrecB : 2 ^ 25 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) *
      (cpJ cp) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ cpB cp := by
    calc 2 ^ 25 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) * (cpJ cp) ^ 4 * (A + 1) ^ 2
        ≤ 2 ^ 25 * 2 ^ (bitN + 2) * (2 ^ (bitN + 1)) ^ 2 * 2 ^ (bitN + 1) *
            (2 ^ (bitN + 2)) ^ 4 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by
          gcongr
      _ = 2 ^ (10 * bitN + 2 * p.B2 * p.R4 + 44) := by
          simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) (by rw [hB_eq]; omega)
  have hMk_le : 2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp ≤
      2 ^ (cpB cp + 7 * bitN + 2 * p.B2 * p.R4 + 25) := by
    calc 2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp
        ≤ 2 ^ 6 * 2 ^ (bitN + 2) * (2 ^ (bitN + 1)) ^ 2 * (2 ^ (bitN + 2)) ^ 2 *
            (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 * 2 ^ cpB cp := by
          gcongr
      _ = 2 ^ (cpB cp + 7 * bitN + 2 * p.B2 * p.R4 + 20) := by
          simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (cpB cp + 7 * bitN + 2 * p.B2 * p.R4 + 25) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hW1, hQ, hB2, hR4, hP_ge1, by rw [hB_eq]; omega, by dsimp only [cp, thm2OuterConvParams, cpS]; exact le_max_left _ _,
    h2PJ, fun pr hpr u _ k _ => ?_, hPrecB, ?_, ?_⟩
  · have hl := hLen pr hpr
    have hcpW3_pos : 1 ≤ cpW3 cp := Nat.mul_pos hQ hW1
    have hc1 := packCoeffs_le_len_mul_pow hB2 hcpW3_pos p.R4 pr.1 u k
    have hc2 := packCoeffs_le_len_mul_pow hB2 hcpW3_pos p.R4 pr.2 u k
    exact ⟨le_trans hc1.1 (Nat.mul_le_mul_right _ hl.1),
           le_trans hc2.1 (Nat.mul_le_mul_right _ hl.2),
           le_trans hc1.2.1 (Nat.mul_le_mul_right _ hl.1),
           le_trans hc2.2.1 (Nat.mul_le_mul_right _ hl.2)⟩
  · exact le_trans hMk_le (Nat.pow_le_pow_right (by decide) (by rw [hB3_eq]; omega))
  · have hmax : max (cpJ cp) (cpQ cp) ≤ 2 ^ (bitN + 2) := max_le hJ_pow hQ_pow
    calc max (cpJ cp) (cpQ cp) * (2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp) ^ 2
        ≤ 2 ^ (bitN + 2) * (2 ^ (cpB cp + 7 * bitN + 2 * p.B2 * p.R4 + 25)) ^ 2 := by gcongr
      _ = 2 ^ (2 * cpB cp + 15 * bitN + 4 * p.B2 * p.R4 + 52) := by
          simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq]; omega)

/-- Uniform precision certificate for `DyadicConvPrec (thm2NearConvParams p)`. -/
private lemma thm2Near_dyadicConvPrec (p : SieveParams)
    (hW1 : 1 ≤ p.W1) (hQ : 1 ≤ p.Q) (hB2 : 1 ≤ p.B2) (hR4 : 1 ≤ p.R4)
    (hQW1 : p.Q * p.W1 = p.W3) (hW3_le_n : p.W3 ≤ p.n) (hn : 1 ≤ p.n)
    (he_pow : 2 ^ thm2NearE p ≤ p.n) (hJ_le : cpJ (thm2NearConvParams p) ≤ 4 * p.n) :
    DyadicConvPrec (thm2NearConvParams p) (thm2NearE p)
      ((4 * p.n + 2) * 2 ^ (p.B2 * p.R4)) ((4 * p.n + 2) * 2 ^ (p.B2 * p.R4)) := by
  set cp := thm2NearConvParams p
  set e := thm2NearE p
  set bitN := thm2ConvBitN p
  set A := (4 * p.n + 2) * 2 ^ (p.B2 * p.R4)
  have hbitN_lt : p.n < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have hle : 2 ^ (natEnc p.n).length ≤ 2 ^ bitN := Nat.pow_le_pow_right (by decide) (by dsimp only [bitN, thm2ConvBitN]; omega)
    omega
  have hP_ge2 : 2 ≤ cpP cp := by
    dsimp only [cp, thm2NearConvParams, cpP, thm2NearP]
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left 2 (le_max_left 1 _)
  have h2PJ : 2 * cpP cp ≤ cpJ cp := by
    dsimp only [cp, thm2NearConvParams, cpP, cpJ, cpS]
    set P := thm2NearP p
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hW1_le_n : p.W1 ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n
  have hQ_le_n : p.Q ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n
  have he_le_n : e + 1 ≤ 2 ^ (bitN + 1) := by
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have h2e1_le : 2 ^ e + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW3_1 : cpW3 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have hcpW3 : cpW3 cp = p.W3 := hQW1
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW1_1 : cpW1 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm2NearConvParams, cpW1]; omega
  have hJ_pow : cpJ cp ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hQ_pow : cpQ cp ≤ 2 ^ bitN := by dsimp only [cp, thm2NearConvParams, cpQ]; omega
  have hA1_le : A + 1 ≤ 2 ^ (bitN + 3 + p.B2 * p.R4) := by
    dsimp only [A]
    have h1 : 4 * p.n + 3 ≤ 2 ^ (bitN + 3) := by
      have : 2 ^ (bitN + 3) = 8 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    have h2 : (4 * p.n + 2) * 2 ^ (p.B2 * p.R4) + 1 ≤ (4 * p.n + 3) * 2 ^ (p.B2 * p.R4) := by
      have : 1 ≤ 2 ^ (p.B2 * p.R4) := Nat.one_le_two_pow; nlinarith
    calc A + 1 ≤ (4 * p.n + 3) * 2 ^ (p.B2 * p.R4) := h2
      _ ≤ 2 ^ (bitN + 3) * 2 ^ (p.B2 * p.R4) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (bitN + 3 + p.B2 * p.R4) := (pow_add 2 _ _).symm
  have hB_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB3_eq : cpB3 cp = 2 * cpB cp + 20 * bitN + 4 * p.B2 * p.R4 + 100 := rfl
  have hbr2 : 2 * p.B2 * p.R4 = 2 * (p.B2 * p.R4) := by ring
  have hbr4 : 4 * p.B2 * p.R4 = 4 * (p.B2 * p.R4) := by ring
  refine ⟨by rw [hB_eq]; omega, by dsimp only [cp, thm2NearConvParams, cpS]; exact le_max_left _ _,
    hW1, hQ, hB2, hR4, by omega, by dsimp only [e, thm2NearE]; exact le_max_left _ _, h2PJ, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ 27 * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) * (e + 1) * (cpJ cp) ^ 4 * (A + 1) ^ 2
        ≤ 2 ^ 27 * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 * 2 ^ (bitN + 1) * 2 ^ (bitN + 1) *
            (2 ^ (bitN + 2)) ^ 4 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by gcongr
      _ = 2 ^ (11 * bitN + 2 * (p.B2 * p.R4) + 46) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) (by rw [hB_eq, hbr2]; omega)
  · calc cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1))
        ≤ 2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) := by gcongr; omega
      _ = 2 ^ (cpB cp + 4 * bitN + p.B2 * p.R4 + 12) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB3 cp := Nat.pow_le_pow_right (by decide) (by rw [hB3_eq, hB_eq, hbr2, hbr4]; omega)
  · calc (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1)) ^ 2
        ≤ (4 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by gcongr
      _ = (2 ^ 2 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 26) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)
  · have h2e_le : 2 ^ e ≤ 2 ^ bitN := le_trans he_pow (le_of_lt hbitN_lt)
    have hW1_le_pow : cpW1 cp ≤ 2 ^ (bitN + 1) := le_trans (Nat.le_succ _) hW1_1
    calc (4 * cpQ cp * 2 ^ e) * (cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1))) ^ 2
        ≤ (4 * 2 ^ bitN * 2 ^ bitN) * (2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4))) ^ 2 := by
          gcongr
      _ = (2 ^ 2 * 2 ^ bitN * 2 ^ bitN) * (2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4))) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 10 * bitN + 2 * (p.B2 * p.R4) + 26) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)
  · calc (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2) ^ 2
        ≤ (4 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 *
            (2 ^ (bitN + 2)) ^ 2 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2) ^ 2 := by gcongr
      _ = (2 ^ 2 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 *
            (2 ^ (bitN + 2)) ^ 2 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 15 * bitN + 4 * (p.B2 * p.R4) + 38) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)

/-- Discharge `tmBatchPrimeCount` preconditions from `thm2FastGuard N p = true`. -/
theorem thm2FastGuard_implies_batch_preconds (N : ℕ) (p : SieveParams)
    (hg : thm2FastGuard N p = true) :
    1 ≤ p.n ∧ 2 ≤ p.W2 ∧ p.W2 ≤ p.n ∧
    2 * ((natEnc p.n).length + 1) + 4 ≤ thm2BatchT p ∧
    thm2BatchT p ≤ p.n ∧
    2 * disagreementRadius p.n ((natEnc p.n).length + 1) (thm2BatchT p) + 1 < p.W2 := by
  have h := (thm2FastGuard_eq_true_iff N p).mp hg
  dsimp only [thm2ConvBitN] at h
  rcases h with ⟨hN100, hNn, _, _, hW2, _, _, _, _, _, _, _, _, _, _, _, _, hW2n, hTlo, hTn, h2Δ, _⟩
  exact ⟨by omega, hW2, hW2n, hTlo, hTn, h2Δ⟩

/-- Discharge `EvalIntervalPrec` for every segment `s < p.R1` of `p = computeSieveParams N` when
`thm2FastGuard N p = true`. -/
theorem thm2FastGuard_implies_evalPrec (N : ℕ)
    (hg : thm2FastGuard N (computeSieveParams N) = true) (s : ℕ) (hs : s < (computeSieveParams N).R1) :
    let p := computeSieveParams N
    let A := (4 * p.n + 2) * 2 ^ (p.B2 * p.R4)
    EvalIntervalPrec (thm2OuterConvParams p) (thm2NearConvParams p)
      (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p) p.n A A A := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p
  set cpNear := thm2NearConvParams p
  set e := thm2NearE p
  set L2 := thm2NearL2 p
  set A := (4 * p.n + 2) * 2 ^ (p.B2 * p.R4)
  have h := (thm2FastGuard_eq_true_iff N p).mp hg
  rcases h with ⟨hN100, hNn, hN1hat, hW1, hW2, hW3, hQ, hR1, hR2, hR3, hR4, hB1, hB2, hL1,
    hQW1, hB1eq, hneq, hW2n, _, _, _, _, _, _, h2B2W3_L1, he_pow, hL2_le, h2eL2_le,
    hJ_le, hJn_le, _, _, _, _, _⟩
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) h2B2W3_L1
  have h2W3_L1 : 2 * p.W3 ∣ p.L1 := by
    rcases h2B2W3_L1 with ⟨k, hk⟩
    exact ⟨p.B2 * k, by rw [hk]; ring⟩
  have hL1_ev : 2 ∣ p.L1 := dvd_trans (dvd_mul_right 2 p.W3) h2W3_L1
  have hsXL_le_n : s * p.L1 + p.L1 ≤ p.n := by
    have h1 : s + 1 ≤ p.R1 := hs
    calc s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
      _ ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 h1
      _ = p.n := hneq.symm
  have hW3_le_n : p.W3 ≤ p.n := by
    have h1 : p.W3 ≤ p.L1 := Nat.le_of_dvd (by omega) hW3_L1
    have h2 : p.L1 ≤ p.n := by rw [hneq]; exact Nat.le_mul_of_pos_left p.L1 hR1
    omega
  have h2L1_cap : 2 * p.L1 ≤ cpP cp * cpB2 cp * cpW3 cp := by
    have hB2W3_pos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
    have hB2W3_dvd : p.B2 * p.W3 ∣ 2 * p.L1 := by
      rcases h2B2W3_L1 with ⟨k, hk⟩
      exact ⟨4 * k, by rw [hk]; ring⟩
    dsimp only [cp, thm2OuterConvParams, cpP, cpB2, cpW3, cpQ, cpW1]
    rw [hQW1]; simp only [Nat.ne_of_gt hB2W3_pos, ↓reduceIte]
    have h1 : 2 * p.L1 / (p.B2 * p.W3) ≤ max 1 (2 * p.L1 / (p.B2 * p.W3)) := le_max_right _ _
    calc 2 * p.L1 = (2 * p.L1 / (p.B2 * p.W3)) * (p.B2 * p.W3) := (Nat.div_mul_cancel hB2W3_dvd).symm
      _ ≤ max 1 (2 * p.L1 / (p.B2 * p.W3)) * (p.B2 * p.W3) := Nat.mul_le_mul_right _ h1
      _ = max 1 (2 * p.L1 / (p.B2 * p.W3)) * p.B2 * p.W3 := by ring
  have hPnear_ev : 2 ∣ thm2NearP p := by
    dsimp only [thm2NearP]; split_ifs
    · exact dvd_refl 2
    · exact dvd_mul_right 2 _
  have h2W3_L2 : 2 * cpW3 cpNear ∣ L2 := by
    have hcpW3 : cpW3 cpNear = p.W3 := hQW1
    rw [hcpW3]; dsimp only [L2, thm2NearL2]
    rcases hPnear_ev with ⟨k, hk⟩
    exact ⟨k * p.B2, by rw [hk]; ring⟩
  have hNear_cov : (if 2 * p.L1 ≤ 2 * (s * p.L1) then 2 * (s * p.L1) / p.L1 - 1 else 0) * p.L1 + 2 ^ e * L2 ≥
      2 * (s * p.L1) + 2 * p.L1 := by
    have h4L1 : 4 * p.L1 ≤ 2 ^ e * L2 := by
      dsimp only [L2, thm2NearL2, thm2NearP]
      set unit := 2 * 2 ^ e * p.B2 * p.W3
      have hunit_pos : 0 < unit := by
        have h1 : 0 < 2 ^ e := Nat.one_le_two_pow
        have h2 : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
        dsimp only [unit]; positivity
      simp only [Nat.ne_of_gt hunit_pos, ↓reduceIte]
      have hq : (4 * p.L1 + unit - 1) / unit ≤ max 1 ((4 * p.L1 + unit - 1) / unit) := le_max_right _ _
      have hceil : 4 * p.L1 ≤ ((4 * p.L1 + unit - 1) / unit) * unit := by
        have hmod := Nat.div_add_mod (4 * p.L1 + unit - 1) unit
        have hlt := Nat.mod_lt (4 * p.L1 + unit - 1) hunit_pos
        rw [mul_comm] at hmod; omega
      have hmul : 2 ^ e * (2 * max 1 ((4 * p.L1 + unit - 1) / unit) * p.B2 * p.W3) =
          max 1 ((4 * p.L1 + unit - 1) / unit) * unit := by dsimp only [unit]; ring
      rw [hmul]; exact le_trans hceil (Nat.mul_le_mul_right unit hq)
    by_cases hs0 : s = 0
    · subst hs0; simp; omega
    · have hcond : 2 * p.L1 ≤ 2 * (s * p.L1) := by
        have : 1 * p.L1 ≤ s * p.L1 := Nat.mul_le_mul_right p.L1 (by omega); omega
      simp only [hcond, ↓reduceIte]
      have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
        rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv]
      have h1 : (2 * s - 1) * p.L1 + p.L1 = 2 * (s * p.L1) := by
        have : 1 ≤ 2 * s := by omega
        calc (2 * s - 1) * p.L1 + p.L1 = (2 * s - 1 + 1) * p.L1 := by ring
          _ = (2 * s) * p.L1 := by rw [Nat.sub_add_cancel this]
          _ = 2 * (s * p.L1) := by ring
      omega
  have hPnear_ge1 : 1 ≤ cpP cpNear := by
    dsimp only [cpNear, thm2NearConvParams, cpP, thm2NearP]; split_ifs <;> omega
  have hPJ_near : cpP cpNear ≤ cpJ cpNear := by
    dsimp only [cpNear, thm2NearConvParams, cpP, cpJ, cpS]
    set P := thm2NearP p
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hn_pos : 1 ≤ p.n := by omega
  have hL1_le_n : p.L1 ≤ p.n := by rw [hneq]; exact Nat.le_mul_of_pos_left p.L1 hR1
  have hX_div : (s * p.L1) / p.L1 = s := Nat.mul_div_cancel s (by omega)
  have hcpW3_eq : cpW3 cp = p.W3 := by dsimp only [cp, thm2OuterConvParams, cpW3, cpQ, cpW1]; exact hQW1
  have hcpNW3_eq : cpW3 cpNear = p.W3 := by dsimp only [cpNear, thm2NearConvParams, cpW3, cpQ, cpW1]; exact hQW1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn_pos, hsXL_le_n, hL1, hL1_ev,
    hW1, hQ, hB1, hB2, hR4, hW1_W2, by rw [hcpW3_eq]; exact hW2_W3,
    by rw [hcpW3_eq]; exact dvd_mul_of_dvd_right hW3_L1 s,
    by rw [hcpW3_eq]; exact h2W3_L1,
    h2L1_cap, by dsimp only [e, thm2NearE]; exact le_max_left _ _, hPnear_ge1, hPJ_near,
    h2W3_L2, by rw [hcpNW3_eq]; rfl,
    hNear_cov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- H1 interior
    intro _
    refine thm2Outer_multiConvPrec p _ hW1 hQ hB2 hR4 hL1 hQW1 h2B2W3_L1 hW3_le_n hn_pos hJ_le ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range, hX_div]
      have : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < s := by rw [List.mem_range, hX_div] at hi; exact hi
      have h1 : (i + 1) * p.L1 ≤ p.n := by
        calc (i + 1) * p.L1 ≤ s * p.L1 := Nat.mul_le_mul_right p.L1 hi_lt
          _ ≤ p.n := by omega
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H1 boundary
    refine thm2Outer_multiConvPrec p _ hW1 hQ hB2 hR4 hL1 hQW1 h2B2W3_L1 hW3_le_n hn_pos hJ_le
      (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
           le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H2 interior
    intro _
    refine thm2Outer_multiConvPrec p _ hW1 hQ hB2 hR4 hL1 hQW1 h2B2W3_L1 hW3_le_n hn_pos hJ_le ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range, hX_div]
      have : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < s := by rw [List.mem_range, hX_div] at hi; exact hi
      have h1 : (i + 1) * p.L1 ≤ p.n := by
        calc (i + 1) * p.L1 ≤ s * p.L1 := Nat.mul_le_mul_right p.L1 hi_lt
          _ ≤ p.n := by omega
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H2 boundary
    refine thm2Outer_multiConvPrec p _ hW1 hQ hB2 hR4 hL1 hQW1 h2B2W3_L1 hW3_le_n hn_pos hJ_le
      (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
           le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H3 off-diagonal
    intro _
    refine thm2Outer_multiConvPrec p _ hW1 hQ hB2 hR4 hL1 hQW1 h2B2W3_L1 hW3_le_n hn_pos hJ_le ?_ ?_
    · simp only [h3OffDiagPairs, List.length_map, List.length_range]
      have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
        rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
      have hs_le_n : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      (split_ifs; omega)
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hj_lt : j < 2 * s := by
        have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
        (split_ifs at hj; omega)
      have hhi1 : s * p.L1 + (j + 3) * (p.L1 / 2) ≤ 4 * p.n := by
        have h1 : (j + 3) * (p.L1 / 2) ≤ (2 * s + 2) * p.L1 := by
          have : p.L1 / 2 ≤ p.L1 := Nat.div_le_self _ _
          calc (j + 3) * (p.L1 / 2) ≤ (2 * s + 2) * (p.L1 / 2) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (2 * s + 2) * p.L1 := Nat.mul_le_mul_left _ this
        have h2 : (2 * s + 2) * p.L1 = 2 * (s * p.L1 + p.L1) := by ring
        omega
      have hhi2 : (j + 1) * p.L1 ≤ 4 * p.n := by
        have h1 : (j + 1) * p.L1 ≤ 2 * (s * p.L1) := by
          calc (j + 1) * p.L1 ≤ (2 * s) * p.L1 := Nat.mul_le_mul_right p.L1 hj_lt
            _ = 2 * (s * p.L1) := by ring
        omega
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (h3ReversedSquares_length_le_hi _ _) (by omega)⟩
  · -- DyadicConvPrec
    exact thm2Near_dyadicConvPrec p hW1 hQ hB2 hR4 hQW1 hW3_le_n hn_pos he_pow hJn_le
  · -- hus_A
    intro yI σ hσ u _ k _
    rw [h3NearUsFn_getD _ _ _ _ _ _ hσ]
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4
      (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1))) u k
    have hlen : (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1))).length ≤ 4 * p.n + 2 :=
      le_trans (oddSquaresShifted_length_le_hi _ _) (by have := min_le_right (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1); clear * - this hsXL_le_n; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_right _ hlen), le_trans hc.2.1 (Nat.mul_le_mul_right _ hlen)⟩
  · -- hvs_A
    intro yI σ' hσ' v _ k _
    rw [h3NearVsFn_getD _ _ _ _ hσ']
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4
      (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)) v k
    have hyI_le : yI ≤ 2 * (s * p.L1) := by
      dsimp only [yI]; split_ifs
      · have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by clear * - hL1; omega)]
        rw [hdiv]
        have : (2 * s - 1) * p.L1 ≤ (2 * s) * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        linarith
      · simp
    have hhi_le : yI + (σ' + 1) * L2 ≤ 2 * p.n + 16 * p.L1 := by
      have h1 : (σ' + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ'
      have h2 : 2 ^ e * L2 ≤ 16 * p.L1 := h2eL2_le
      clear * - hyI_le h1 hsXL_le_n h2; omega
    have hlen : (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)).length ≤ 4 * p.n + 2 := by
      have h1 := h3ReversedSquares_length_le (yI + σ' * L2) (yI + (σ' + 1) * L2)
      have h2 : Nat.sqrt ((yI + (σ' + 1) * L2) / 4) ≤ 4 * p.n := by
        have h5 : (yI + (σ' + 1) * L2) / 4 ≤ 5 * p.n := by clear * - hhi_le hL1_le_n; omega
        calc Nat.sqrt ((yI + (σ' + 1) * L2) / 4) ≤ Nat.sqrt (5 * p.n) := Nat.sqrt_le_sqrt h5
          _ ≤ 4 * p.n := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn_pos; nlinarith))
      clear * - h1 h2; omega
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_right _ hlen), le_trans hc.2.1 (Nat.mul_le_mul_right _ hlen)⟩
  · -- hus_sum
    intro yI σ hσ
    rw [h3NearUsFn_getD _ _ _ _ _ _ hσ]
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4
      (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1))) 0 0
    have hlen : (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1))).length ≤ 4 * p.n + 2 :=
      le_trans (oddSquaresShifted_length_le_hi _ _) (by have := min_le_right (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1); clear * - this hsXL_le_n; omega)
    exact ⟨le_trans hc.2.2 (Nat.mul_le_mul_right _ hlen),
           le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)⟩
  · -- hvs_sum
    intro yI σ' hσ'
    rw [h3NearVsFn_getD _ _ _ _ hσ']
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4
      (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)) 0 0
    have hyI_le : yI ≤ 2 * (s * p.L1) := by
      dsimp only [yI]; split_ifs
      · have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by clear * - hL1; omega)]
        rw [hdiv]
        have : (2 * s - 1) * p.L1 ≤ (2 * s) * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        linarith
      · simp
    have hhi_le : yI + (σ' + 1) * L2 ≤ 2 * p.n + 16 * p.L1 := by
      have h1 : (σ' + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ'
      have h2 : 2 ^ e * L2 ≤ 16 * p.L1 := h2eL2_le
      clear * - hyI_le h1 hsXL_le_n h2; omega
    have hlen : (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)).length ≤ 4 * p.n + 2 := by
      have h1 := h3ReversedSquares_length_le (yI + σ' * L2) (yI + (σ' + 1) * L2)
      have h5 : (yI + (σ' + 1) * L2) / 4 ≤ 5 * p.n := by clear * - hhi_le hL1_le_n; omega
      have h2 : Nat.sqrt ((yI + (σ' + 1) * L2) / 4) ≤ 4 * p.n :=
        le_trans (Nat.sqrt_le_sqrt h5) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn_pos; nlinarith)))
      clear * - h1 h2; omega
    exact ⟨le_trans hc.2.2 (Nat.mul_le_mul_right _ hlen),
           le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)⟩

/-- Helper: bit-length of `(4 * n + 2) * 2^(B2 * R4)` is `≤ bitN + B2 * R4 + 4`. -/
private lemma natEnc_A_le (p : SieveParams) (hn : 1 ≤ p.n) :
    (natEnc ((4 * p.n + 2) * 2 ^ (p.B2 * p.R4))).length ≤ thm2ConvBitN p + p.B2 * p.R4 + 4 := by
  set bitN := thm2ConvBitN p
  have hbitN_lt : p.n < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have hle : 2 ^ (natEnc p.n).length ≤ 2 ^ bitN := Nat.pow_le_pow_right (by decide) (by dsimp only [bitN, thm2ConvBitN]; omega)
    omega
  have hlt : (4 * p.n + 2) * 2 ^ (p.B2 * p.R4) < 2 ^ (bitN + p.B2 * p.R4 + 4) := by
    have h1 : 4 * p.n + 2 < 2 ^ (bitN + 4) := by
      have : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    calc (4 * p.n + 2) * 2 ^ (p.B2 * p.R4)
        < 2 ^ (bitN + 4) * 2 ^ (p.B2 * p.R4) := Nat.mul_lt_mul_of_pos_right h1 Nat.one_le_two_pow
      _ = 2 ^ (bitN + p.B2 * p.R4 + 4) := by rw [← pow_add]; congr 1; ring
  rw [natEnc_length]; exact Nat.size_le.mpr hlt

private lemma sq_le_two_pow_of_ge_8 {k : ℕ} (hk : 8 ≤ k) : 4 * (k * k) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; nlinarith only [hm, ih]

private lemma approxLog_le_self {x : ℕ} (hx : 1 ≤ x) : approxLog x ≤ x := by
  unfold approxLog
  have hlog : Nat.log 2 x < x := by
    have h1 : Nat.log 2 x < 2 ^ Nat.log 2 x := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    omega
  omega

private lemma thm2_convParamsEnc_le (p : SieveParams) (c : ConvParams)
    (h100 : 100 < p.n) (hW1_n : p.W1 ≤ p.n) (hQ_n : p.Q ≤ p.n) (hW2_n : p.W2 ≤ p.n)
    (hB2_pos : 1 ≤ p.B2) (hR4_pos : 1 ≤ p.R4)
    (hB2R4 : p.B2 * p.R4 ≤ p.N1hat) (hN1_2L : p.N1hat ≤ 2 * thm2ConvBitN p)
    (hR2_le : p.R2 ≤ thm2ConvBitN p + 2) (hR3_le : p.R3 ≤ 400 * thm2ConvBitN p)
    (hB1eq : p.B1 = 2 * p.R2 * p.R3) (hPf2_lt : p.irredF2 < 2 ^ (p.R2 + 1))
    (hc1 : cpW1 c = p.W1) (hc2 : cpQ c = p.Q) (hc3 : cpB2 c = p.B2) (hc4 : cpR4 c = p.R4)
    (hc5 : cpB c = thm2ConvB p) (hc6 : cpB3 c = thm2ConvB3 p)
    (hc7 : cpB1 c = p.B1) (hc8 : cpR2 c = p.R2) (hc9 : cpPf2 c = p.irredF2) (hc10 : cpW2 c = p.W2)
    (hPJ : cpP c ≤ cpJ c) (hJ : cpJ c ≤ 4 * p.n) :
    (convParamsEnc c).length ≤ 63 * (thm2ConvBitN p + 8) + 62 := by
  set bitN := thm2ConvBitN p
  have hbitN_lt : p.n < 2 ^ bitN := by
    have h1 := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have h2 : 2 ^ (natEnc p.n).length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [bitN, thm2ConvBitN]; omega)
    omega
  have hbit8 : 8 ≤ bitN := by
    have hsz : 7 ≤ (natEnc p.n).length := by
      rw [natEnc_length]; by_contra hlt; push Not at hlt
      have : p.n < 2 ^ 6 := lt_of_lt_of_le (Nat.lt_size_self p.n) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    dsimp only [bitN, thm2ConvBitN]; omega
  have h256 : 2 ^ (bitN + 8) = 256 * 2 ^ bitN := by rw [pow_add]; ring
  have hlt_bit : bitN < 2 ^ bitN := Nat.lt_two_pow_self
  have hS_le : cpS c ≤ bitN + 4 := by
    by_contra hge; push Not at hge
    have h1 : 2 ^ (bitN + 4) ≤ 2 ^ cpS c := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
    have h3 : 2 ^ cpS c = cpJ c := rfl
    omega
  have hW1_l : (natEnc (cpW1 c)).length ≤ bitN + 8 := by
    rw [hc1]; exact le_trans (natEnc_length_mono hW1_n) (by dsimp only [bitN, thm2ConvBitN]; omega)
  have hQ_l : (natEnc (cpQ c)).length ≤ bitN + 8 := by
    rw [hc2]; exact le_trans (natEnc_length_mono hQ_n) (by dsimp only [bitN, thm2ConvBitN]; omega)
  have hB2_l : (natEnc (cpB2 c)).length ≤ bitN + 8 := by
    rw [hc3]
    have hle : p.B2 ≤ p.B2 * p.R4 := Nat.le_mul_of_pos_right _ hR4_pos
    rw [natEnc_length, Nat.size_le]; omega
  have hR4_l : (natEnc (cpR4 c)).length ≤ bitN + 8 := by
    rw [hc4]
    have hle : p.R4 ≤ p.B2 * p.R4 := Nat.le_mul_of_pos_left _ hB2_pos
    rw [natEnc_length, Nat.size_le]; omega
  have hP_l : (natEnc (cpP c)).length ≤ bitN + 8 := by
    rw [natEnc_length, Nat.size_le]; omega
  have hS_l : (natEnc (cpS c)).length ≤ bitN + 8 := by
    rw [natEnc_length, Nat.size_le]
    exact lt_of_le_of_lt hS_le (by have := Nat.lt_two_pow_self (n := bitN + 8); omega)
  have hB_l : (natEnc (cpB c)).length ≤ bitN + 8 := by
    rw [hc5, natEnc_length, Nat.size_le]
    have hbr2 : 2 * p.B2 * p.R4 = 2 * (p.B2 * p.R4) := by ring
    dsimp only [thm2ConvB]; change 12 * bitN + 2 * p.B2 * p.R4 + 80 < 2 ^ (bitN + 8); omega
  have hB3_l : (natEnc (cpB3 c)).length ≤ bitN + 8 := by
    rw [hc6, natEnc_length, Nat.size_le]
    have h1 : thm2ConvB3 p = 44 * bitN + 8 * (p.B2 * p.R4) + 260 := by
      dsimp only [thm2ConvB3, thm2ConvB, bitN]; ring
    rw [h1]; omega
  have hB1_l : (natEnc (cpB1 c)).length ≤ bitN + 8 := by
    rw [hc7, natEnc_length, Nat.size_le, hB1eq]
    have hpow := sq_le_two_pow_of_ge_8 hbit8
    have hmul : 2 * p.R2 * p.R3 ≤ 2 * (bitN + 2) * (400 * bitN) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hR2_le) hR3_le
    nlinarith only [hmul, hpow, h256, hbit8, hlt_bit]
  have hR2_l : (natEnc (cpR2 c)).length ≤ bitN + 8 := by
    rw [hc8, natEnc_length, Nat.size_le]
    exact lt_of_le_of_lt hR2_le (by have := Nat.lt_two_pow_self (n := bitN + 8); omega)
  have hPf2_l : (natEnc (cpPf2 c)).length ≤ bitN + 8 := by
    rw [hc9, natEnc_length, Nat.size_le]
    exact lt_of_lt_of_le hPf2_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hW2_l : (natEnc (cpW2 c)).length ≤ bitN + 8 := by
    rw [hc10]; exact le_trans (natEnc_length_mono hW2_n) (by dsimp only [bitN, thm2ConvBitN]; omega)
  dsimp only [convParamsEnc, CompressedConvolution.nat4Enc, nat2Enc]
  simp only [pairBitEnc_length]
  dsimp only [cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3, cpB1, cpR2, cpPf2, cpW2] at hW1_l hQ_l hB2_l hR4_l hP_l hS_l hB_l hB3_l hB1_l hR2_l hPf2_l hW2_l
  clear * - hW1_l hQ_l hB2_l hR4_l hP_l hS_l hB_l hB3_l hB1_l hR2_l hPf2_l hW2_l
  omega

/-- Discharge `EvalIntervalSizeHyp` for every segment `s < p.R1` of `p = computeSieveParams N`
when `thm2FastGuard N p = true`, with `ρ₁ = PrimeMTM.rho p.W1` and `ρ₃ = PrimeMTM.rho p.W3`! -/
theorem thm2FastGuard_implies_evalSizeHyp (N : ℕ)
    (hg : thm2FastGuard N (computeSieveParams N) = true) (s : ℕ) (hs : s < (computeSieveParams N).R1) :
    let p := computeSieveParams N
    EvalIntervalSizeHyp (thm2OuterConvParams p) (thm2NearConvParams p)
      (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p) (thm2WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) (genHigherPowerTriples p.n) := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p
  set cpNear := thm2NearConvParams p
  set e := thm2NearE p
  set L2 := thm2NearL2 p
  set W := thm2WorkW p
  set bitN := thm2ConvBitN p
  have h := (thm2FastGuard_eq_true_iff N p).mp hg
  rcases h with ⟨hN100, hNn, hN1hat, hW1, hW2, hW3, hQ, hR1, hR2, hR3, hR4, hB1, hB2, hL1,
    hQW1, hB1eq, hneq, hW2n, _, _, _, _, _, _, h2B2W3_L1, he_pow, hL2_le, h2eL2_le,
    hJ_le, hJn_le, hEncW, hBigW, hWsW, hB2R4_N1, hN1_bitN⟩
  have hW1_sq := computeSieveParams_W1_squarefree N
  have hW1_odd := computeSieveParams_W1_odd N
  have hW3_sq := computeSieveParams_W3_squarefree N
  have hW3_odd := computeSieveParams_W3_odd N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) h2B2W3_L1
  have hW1_L1 : p.W1 ∣ p.L1 := dvd_trans (by rw [← hQW1]; exact dvd_mul_left p.W1 p.Q) hW3_L1
  have h2W3_L1 : 2 * p.W3 ∣ p.L1 := by rcases h2B2W3_L1 with ⟨k, hk⟩; exact ⟨p.B2 * k, by rw [hk]; ring⟩
  have hL1_ev : 2 ∣ p.L1 := dvd_trans (dvd_mul_right 2 p.W3) h2W3_L1
  have hn_pos : 1 ≤ p.n := by omega
  have hL1_le_n : p.L1 ≤ p.n := by rw [hneq]; exact Nat.le_mul_of_pos_left p.L1 hR1
  have hsXL_le_n : s * p.L1 + p.L1 ≤ p.n := by
    calc s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
      _ ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 hs
      _ = p.n := hneq.symm
  have hW3_le_n : p.W3 ≤ p.n := le_trans (Nat.le_of_dvd (by omega) hW3_L1) hL1_le_n
  have hW1_le_n : p.W1 ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n
  have hbitN_lt : p.n < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have hle : 2 ^ (natEnc p.n).length ≤ 2 ^ bitN := Nat.pow_le_pow_right (by decide) (by dsimp only [bitN, thm2ConvBitN]; omega)
    omega
  have hBig : ∀ m : ℕ, m ≤ 100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 +
      100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100 → (natEnc m).length ≤ W :=
    fun m hm => le_trans (natEnc_length_mono hm) hBigW
  have hEncW' : (convParamsEnc cp).length + (convParamsEnc cpNear).length + 200 ≤ W := hEncW
  have hcp_W : (convParamsEnc cp).length ≤ W := by clear * - hEncW'; omega
  have hcpNear_W : (convParamsEnc cpNear).length ≤ W := by clear * - hEncW'; omega
  have h2L1_cap : 2 * p.L1 ≤ cpP cp * cpB2 cp * cpW3 cp :=
    (thm2FastGuard_implies_evalPrec N hg s hs).h2L_le_cap
  have hP_ge1 : 1 ≤ cpP cp := by
    dsimp only [cp, thm2OuterConvParams, cpP]
    have hpos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]; exact le_max_left _ _
  have hPJ : cpP cp ≤ cpJ cp := by
    have h1 : 2 * cpP cp ≤ cpJ cp := (thm2FastGuard_implies_evalPrec N hg s hs).hPrec_H1Bnd.h2PJ
    clear * - h1; omega
  have hB_cp_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB_cpN_eq : cpB cpNear = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hJ_le' : cpJ cp ≤ 4 * p.n := hJ_le
  have hJn_le' : cpJ cpNear ≤ 4 * p.n := hJn_le
  have hBJ : 1000 * (cpJ cp) ^ 2 ≤ 2 ^ cpB cp := by
    have hJ : cpJ cp ≤ 2 ^ (bitN + 2) := by
      have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
      clear * - hJ_le' hbitN_lt this; omega
    have h1 : 1000 * (cpJ cp) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := by
      calc 1000 * (cpJ cp) ^ 2 ≤ 2 ^ 10 * (cpJ cp) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ 2)
    have h2 : 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 = 2 ^ (2 * bitN + 14) := by
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : 2 * bitN + 14 ≤ cpB cp := by rw [hB_cp_eq]; clear * -; omega
    calc 1000 * (cpJ cp) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := h1
      _ = 2 ^ (2 * bitN + 14) := h2
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) h3
  have hBJ_near : 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ cpB cpNear := by
    have hJ : cpJ cpNear ≤ 2 ^ (bitN + 2) := by
      have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
      clear * - hJn_le' hbitN_lt this; omega
    have h1 : 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := by
      calc 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ 10 * (cpJ cpNear) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ 2)
    have h2 : 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 = 2 ^ (2 * bitN + 14) := by
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : 2 * bitN + 14 ≤ cpB cpNear := by rw [hB_cpN_eq]; clear * -; omega
    calc 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 := h1
      _ = 2 ^ (2 * bitN + 14) := h2
      _ ≤ 2 ^ cpB cpNear := Nat.pow_le_pow_right (by decide) h3
  have hS_le : cpS cp ≤ bitN + 4 := by
    have h1 : 2 ^ cpS cp = cpJ cp := rfl
    have hlt : cpS cp < bitN + 4 := by
      by_contra hge
      have h2 : 2 ^ (bitN + 4) ≤ 2 ^ cpS cp := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    omega
  have hSn_le : cpS cpNear ≤ bitN + 4 := by
    have h1 : 2 ^ cpS cpNear = cpJ cpNear := rfl
    have hlt : cpS cpNear < bitN + 4 := by
      by_contra hge
      have h2 : 2 ^ (bitN + 4) ≤ 2 ^ cpS cpNear := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    omega
  have hQ_le_n : p.Q ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n
  have hR2_le_b : p.R2 ≤ bitN + 2 := by
    have hR2_def : p.R2 = max 2 ((natEnc p.W1).length + 1) := rfl
    have h1 : (natEnc p.W1).length ≤ bitN := le_trans (natEnc_length_mono hW1_le_n) (by dsimp only [bitN, thm2ConvBitN]; omega)
    clear * - hR2_def h1; omega
  have hR3_le_b : p.R3 ≤ 400 * bitN := by
    have hR1_def : p.R1 = max 1 (approxLog p.N1hat) := rfl
    have hR3_def : p.R3 = 135 * p.R1 := rfl
    have ha := approxLog_le_self hN1hat
    clear * - hR1_def hR3_def ha hN1_bitN hN1hat; omega
  have hW_eq : W = 600 * bitN + 120 * (p.B2 * p.R4) + 4000 := by dsimp only [W, thm2WorkW]; ring
  have hB_cp_eq' : cpB cp = 12 * bitN + 2 * (p.B2 * p.R4) + 80 := by dsimp only [cp, thm2OuterConvParams, cpB, thm2ConvB]; ring
  have hB3_cp_eq' : cpB3 cp = 44 * bitN + 8 * (p.B2 * p.R4) + 260 := by dsimp only [cp, thm2OuterConvParams, cpB3, thm2ConvB3, thm2ConvB]; ring
  have hB_cpN_eq' : cpB cpNear = 12 * bitN + 2 * (p.B2 * p.R4) + 80 := by dsimp only [cpNear, thm2NearConvParams, cpB, thm2ConvB]; ring
  have hB3_cpN_eq' : cpB3 cpNear = 44 * bitN + 8 * (p.B2 * p.R4) + 260 := by dsimp only [cpNear, thm2NearConvParams, cpB3, thm2ConvB3, thm2ConvB]; ring
  have hW3_cp : cpW3 cp = p.W3 := hQW1
  have hW3_cpN : cpW3 cpNear = p.W3 := hQW1
  have hmul100 : 100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 = 100 * ((cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3) := by ring
  have he_pow' : 2 ^ e ≤ p.n := he_pow
  have hL2_le' : L2 ≤ 2 * p.L1 := hL2_le
  have h2eL2_le' : 2 ^ e * L2 ≤ 16 * p.L1 := h2eL2_le
  have hEnc_cp_le : (convParamsEnc cp).length ≤ 100 * bitN + 600 := by
    have hc := thm2_convParamsEnc_le p cp (by omega) hW1_le_n hQ_le_n hW2n hB2 hR4 hB2R4_N1 hN1_bitN
      hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) hJ_le
    clear * - hc; omega
  have hEnc_cpN_le : (convParamsEnc cpNear).length ≤ 100 * bitN + 600 := by
    have hPJn := (thm2FastGuard_implies_evalPrec N hg s hs).hPJ_near
    have hc := thm2_convParamsEnc_le p cpNear (by omega) hW1_le_n hQ_le_n hW2n hB2 hR4 hB2R4_N1 hN1_bitN
      hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) hJn_le
    clear * - hc; omega
  -- Helper builder for `MultiConvSizeHyp` on outer `pairs`:
  have hMakeMC : ∀ (x0 : ℕ) (pairs : List (List ℕ × List ℕ)),
      x0 ≤ p.n →
      pairs.length ≤ 2 * p.n →
      (∀ pr ∈ pairs,
        (∀ x ∈ pr.1, x < 2 * p.L1) ∧ (∀ y ∈ pr.2, y < 2 * p.L1) ∧
        pr.1.length ≤ 4 * p.n + 2 ∧ pr.2.length ≤ 4 * p.n + 2 ∧
        (∃ S3 : Finset (ZMod (cpW3 cp)), S3.card ≤ PrimeMTM.rho p.W3 ∧ ∀ x ∈ pr.1, ((x : ℕ) : ZMod (cpW3 cp)) ∈ S3) ∧
        (∃ S3' : Finset (ZMod (cpW3 cp)), S3'.card ≤ PrimeMTM.rho p.W3 ∧ ∀ y ∈ pr.2, ((y : ℕ) : ZMod (cpW3 cp)) ∈ S3') ∧
        (∃ S1 : Finset (ZMod (cpW1 cp)), S1.card ≤ PrimeMTM.rho p.W1 ∧ ∀ x ∈ pr.1, ((x : ℕ) : ZMod (cpW1 cp)) ∈ S1)) →
      MultiConvSizeHyp cp (s * p.L1) p.L1 x0 pairs W (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) := by
    intro x0 pairs hx0 hK hpairs
    have hKW1_len : (natEnc ((pairs.length + 1) * p.W1 + 1)).length ≤ 3 * bitN + 4 := by
      have h1 : (pairs.length + 1) * p.W1 + 1 < 2 ^ (3 * bitN + 4) := by
        have ha : pairs.length + 1 ≤ 4 * 2 ^ bitN := by clear * - hK hbitN_lt; omega
        have hb : p.W1 < 2 ^ bitN := by clear * - hW1_le_n hbitN_lt; omega
        have hc : (pairs.length + 1) * p.W1 ≤ 4 * 2 ^ bitN * 2 ^ bitN := Nat.mul_le_mul ha (le_of_lt hb)
        have hd : 2 ^ (3 * bitN + 4) = 16 * (2 ^ bitN * 2 ^ bitN) * 2 ^ bitN := by
          rw [pow_add, show 3 * bitN = bitN + bitN + bitN by ring, pow_add, pow_add]; ring
        have he : 1 ≤ 2 ^ bitN := Nat.one_le_two_pow
        have hsq : 2 ^ bitN * 2 ^ bitN ≤ (2 ^ bitN * 2 ^ bitN) * 2 ^ bitN := Nat.le_mul_of_pos_right _ he
        have hsq1 : 1 ≤ 2 ^ bitN * 2 ^ bitN := Nat.mul_pos he he
        have hc' : (pairs.length + 1) * p.W1 ≤ 4 * (2 ^ bitN * 2 ^ bitN) := by linarith only [hc]
        linarith only [hc', hd, hsq, hsq1]
      rw [natEnc_length, Nat.size_le]; exact h1
    have hA_len := natEnc_A_le p hn_pos
    refine ⟨hW1, hQ, hB1, hB2, hP_ge1, hPJ, by rw [hB_cp_eq']; clear * -; omega,
      by dsimp only [cp, thm2OuterConvParams, cpS]; exact le_max_left _ _, hBJ,
      by rw [hW3_cp]; exact hW3_L1, ?_,
      hBig _ (by clear * - hsXL_le_n hL1_le_n; omega), hBig _ (by clear * - hL1_le_n; omega), hBig _ (by clear * - hx0; omega),
      by rw [hW3_cp]; exact hBig _ (by clear * - hW3_le_n; omega),
      by rw [hW3_cp]; exact hBig _ (by
        have h1 : p.B2 * p.W3 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          have : 1 ≤ cpJ cp + cpJ cpNear + 1 := Nat.succ_pos _
          calc p.B2 * p.W3 = 1 * p.B2 * p.W3 := by ring
            _ ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 this)
        change cpB2 cp * p.W3 ≤ _
        have : cpB2 cp = p.B2 := rfl
        rw [this, hmul100]; clear * - h1; omega),
      hBig _ (by clear * - hJ_le' hsXL_le_n hL1_le_n; omega),
      by exact hBig _ (by
        have h1 : (cpJ cp + 1) * p.B2 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          calc (cpJ cp + 1) * p.B2 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := Nat.le_mul_of_pos_right _ hW3
        have hB2_cp : cpB2 cp = p.B2 := rfl
        rw [hB2_cp, hmul100]; clear * - h1; omega),
      by rw [hW3_cp]; exact hBig _ (by
        have h1 : cpJ cp * (p.B2 * p.W3) ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          have : cpJ cp * (p.B2 * p.W3) = cpJ cp * p.B2 * p.W3 := by ring
          rw [this]; exact Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega))
        have h2 : (p.B2 + p.B2) * p.W3 ≤ 2 * ((cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3) := by
          have : (p.B2 + p.B2) * p.W3 = 2 * (1 * p.B2 * p.W3) := by ring
          rw [this]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega)))
        have hB2_cp : cpB2 cp = p.B2 := rfl
        have hQ_cp : cpQ cp = p.Q := rfl
        have hW1_cp : cpW1 cp = p.W1 := rfl
        rw [hB2_cp, hQ_cp, hW1_cp, show 2 * p.Q * p.W1 = 2 * (p.Q * p.W1) by ring, hQW1, hmul100]
        clear * - h1 h2 hx0 hsXL_le_n hL1_le_n hW3_le_n; omega),
      ?_, ?_⟩
    · change (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + p.B2 * p.R4 +
          6 * (natEnc ((pairs.length + 1) * p.W1 + 1)).length + 200 ≤ W
      rw [hW_eq, hB_cp_eq', hB3_cp_eq']; clear * - hEnc_cp_le hS_le hKW1_len; omega
    · intro pr hpr
      rcases hpairs pr hpr with ⟨h1, h2, hlen1, hlen2, _, _, _⟩
      have hcpW3_pos : 1 ≤ cpW3 cp := Nat.mul_pos hQ hW1
      have hsum1 := (packCoeffs_le_len_mul_pow hB2 hcpW3_pos p.R4 pr.1 0 0).2.2
      have hsum2 := (packCoeffs_le_len_mul_pow hB2 hcpW3_pos p.R4 pr.2 0 0).2.2
      have hs1_le : (natEnc ((pr.1.map fun x => 2 ^ (p.R4 * ((x / cpW3 cp) % p.B2))).sum)).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hsum1 (Nat.mul_le_mul_right _ hlen1))) hA_len
      have hs2_le : (natEnc ((pr.2.map fun y => 2 ^ (p.R4 * ((y / cpW3 cp) % p.B2))).sum)).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hsum2 (Nat.mul_le_mul_right _ hlen2))) hA_len
      have hl1_le : (natEnc pr.1.length).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hlen1 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))) hA_len
      have hl2_le : (natEnc pr.2.length).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hlen2 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))) hA_len
      have hB2_cp : cpB2 cp = p.B2 := rfl
      have hR4_cp : cpR4 cp = p.R4 := rfl
      refine ⟨fun x hx => ⟨hBig x (by have := h1 x hx; clear * - this hL1_le_n; omega), lt_of_lt_of_le (h1 x hx) h2L1_cap⟩,
              fun y hy => ⟨hBig y (by have := h2 y hy; clear * - this hL1_le_n; omega), lt_of_lt_of_le (h2 y hy) h2L1_cap⟩,
              by rw [hB2_cp, hR4_cp, hW_eq, hB_cp_eq']; clear * - hs1_le; omega,
              by rw [hB2_cp, hR4_cp, hW_eq, hB_cp_eq']; clear * - hs2_le; omega,
              by rw [hW_eq, hB_cp_eq']; clear * - hl1_le; omega,
              by rw [hW_eq, hB_cp_eq']; clear * - hl2_le; omega⟩
    · intro pr hpr isW
      rcases hpairs pr hpr with ⟨h1, h2, _, _, ⟨S3, hS3c, hS3m⟩, ⟨S3', hS3'c, hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
      dsimp only [stage1PairFastFn]
      refine ⟨le_trans (stage1HalfFastFn_tags_card_le_of_zmod cp true isW (omegaOfCp cp) pr.1 S3 hW1 hQ hP_ge1 hPJ
                (fun x hx => lt_of_lt_of_le (h1 x hx) h2L1_cap) hS3m) hS3c,
              le_trans (stage1HalfFastFn_tags_card_le_of_zmod cp false isW (omegaOfCp cp) pr.2 S3' hW1 hQ hP_ge1 hPJ
                (fun y hy => lt_of_lt_of_le (h2 y hy) h2L1_cap) hS3'm) hS3'c,
              le_trans (stage2PackUTags_card_le_of_zmod cp isW (omegaOfCp cp) pr.1 S1 hW1 hQ hP_ge1 hPJ
                (fun x hx => lt_of_lt_of_le (h1 x hx) h2L1_cap) hS1m) hS1c⟩
  have hX_div : (s * p.L1) / p.L1 = s := Nat.mul_div_cancel s (by omega)
  have hcpW3_eq : cpW3 cp = p.W3 := hQW1
  have hcpW3_sq : Squarefree (cpW3 cp) := by rw [hcpW3_eq]; exact hW3_sq
  have hcpW3_odd : Odd (cpW3 cp) := by rw [hcpW3_eq]; exact hW3_odd
  have hcpW1_sq : Squarefree (cpW1 cp) := hW1_sq
  have hcpW1_odd : Odd (cpW1 cp) := hW1_odd
  refine ⟨rfl, rfl, rfl, rfl, rfl, hL1, hL1_ev, hW1, hB1, hB2, hW1_L1,
    by dsimp only [e, thm2NearE]; exact le_max_left _ _, by dsimp only [W, thm2WorkW]; omega,
    hcp_W, hcpNear_W, hBig _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- higherPowerTriples element width
    intro x hx
    have hlt := genHigherPowerTriplesFromPrimes_lt p.n (Model.primesUpTo (Nat.sqrt p.n)) x hx
    exact hBig x (by clear * - hlt; omega)
  · -- H1 interior
    intro _
    refine hMakeMC (s * p.L1 - p.L1) _ (by omega) ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range, hX_div]
      have : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < s := by rw [List.mem_range, hX_div] at hi; exact hi
      have hhi1 : (i + 1) * p.L1 ≤ p.n := le_trans (Nat.mul_le_mul_right p.L1 hi_lt) (by omega)
      have hhi2 : s * p.L1 + p.L1 - i * p.L1 ≤ p.n := by omega
      have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := i * p.L1) (hi := (i + 1) * p.L1) hcpW3_sq hcpW3_odd
      have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 4) (lo := s * p.L1 - (i + 1) * p.L1) (hi := s * p.L1 + p.L1 - i * p.L1) (by decide) hcpW3_sq hcpW3_odd
      have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := i * p.L1) (hi := (i + 1) * p.L1) hcpW1_sq hcpW1_odd
      have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * p.L1 = i * p.L1 + p.L1 := (by ring); omega,
              fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * p.L1 = i * p.L1 + p.L1 := (by ring); omega,
              le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
              le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega),
              ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H1 boundary
    refine hMakeMC ((s * p.L1 / p.L1) * p.L1) _ (by rw [hX_div]; omega) (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    rw [hX_div]
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := s * p.L1) (hi := s * p.L1 + p.L1) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 4) (lo := 0) (hi := s * p.L1 + p.L1 - s * p.L1) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := s * p.L1) (hi := s * p.L1 + p.L1) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H2 interior
    intro _
    refine hMakeMC (s * p.L1 - p.L1) _ (by omega) ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range, hX_div]
      have : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < s := by rw [List.mem_range, hX_div] at hi; exact hi
      have hhi1 : (i + 1) * p.L1 ≤ p.n := le_trans (Nat.mul_le_mul_right p.L1 hi_lt) (by omega)
      have hhi2 : s * p.L1 + p.L1 - i * p.L1 ≤ p.n := by omega
      have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := i * p.L1) (hi := (i + 1) * p.L1) hcpW3_sq hcpW3_odd
      have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 2) (lo := s * p.L1 - (i + 1) * p.L1) (hi := s * p.L1 + p.L1 - i * p.L1) (by decide) hcpW3_sq hcpW3_odd
      have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := i * p.L1) (hi := (i + 1) * p.L1) hcpW1_sq hcpW1_odd
      have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * p.L1 = i * p.L1 + p.L1 := (by ring); omega,
              fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * p.L1 = i * p.L1 + p.L1 := (by ring); omega,
              le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
              le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega),
              ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H2 boundary
    refine hMakeMC ((s * p.L1 / p.L1) * p.L1) _ (by rw [hX_div]; omega) (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    rw [hX_div]
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := s * p.L1) (hi := s * p.L1 + p.L1) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 2) (lo := 0) (hi := s * p.L1 + p.L1 - s * p.L1) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := s * p.L1) (hi := s * p.L1 + p.L1) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H3 off-diagonal
    intro _
    refine hMakeMC (s * p.L1 - p.L1 / 2) _ (by omega) ?_ ?_
    · simp only [h3OffDiagPairs, List.length_map, List.length_range]
      have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
        rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
      have hs_le_n : s ≤ p.n := le_trans (le_of_lt hs) (by rw [hneq]; exact Nat.le_mul_of_pos_right p.R1 (by omega))
      (split_ifs; omega)
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hj_lt : j < 2 * s := by
        have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
        (split_ifs at hj; omega)
      have hhi1 : s * p.L1 + (j + 3) * (p.L1 / 2) ≤ 4 * p.n := by
        have h1 : (j + 3) * (p.L1 / 2) ≤ (2 * s + 2) * p.L1 :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
        have h2 : (2 * s + 2) * p.L1 = 2 * (s * p.L1 + p.L1) := by ring
        omega
      have hhi2 : (j + 1) * p.L1 ≤ 4 * p.n := by
        have h1 : (j + 1) * p.L1 ≤ 2 * (s * p.L1) := by
          calc (j + 1) * p.L1 ≤ (2 * s) * p.L1 := Nat.mul_le_mul_right p.L1 hj_lt
            _ = 2 * (s * p.L1) := by ring
        omega
      have hhi2_ev : 2 ∣ (j + 1) * p.L1 := dvd_mul_of_dvd_right hL1_ev (j + 1)
      have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := s * p.L1 + j * (p.L1 / 2)) (hi := s * p.L1 + (j + 3) * (p.L1 / 2)) hcpW3_sq hcpW3_odd
      have ⟨S3', hS3'c, hS3'm⟩ := h3ReversedSquares_zmod_subset (U := cpW3 cp) (lo := j * p.L1) (hi := (j + 1) * p.L1) hhi2_ev hcpW3_sq hcpW3_odd
      have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := s * p.L1 + j * (p.L1 / 2)) (hi := s * p.L1 + (j + 3) * (p.L1 / 2)) hcpW1_sq hcpW1_odd
      have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
      refine ⟨fun x hx => by
                rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩
                have : (j + 3) * (p.L1 / 2) = j * (p.L1 / 2) + 3 * (p.L1 / 2) := by ring
                omega,
              fun y hy => by
                rcases (h3ReversedSquares_mem_iff hhi2_ev y).mp hy with ⟨b, _, hlo, hhi, rfl⟩
                have : 2 * b ^ 2 ≥ j * p.L1 / 2 := by omega
                have h1 : (j + 1) * p.L1 = j * p.L1 + p.L1 := by ring
                omega,
              le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
              le_trans (h3ReversedSquares_length_le_hi _ _) (by omega),
              ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H3DyadicSizeHyp
    set yI := (if 2 * p.L1 ≤ 2 * (s * p.L1) then 2 * (s * p.L1) / p.L1 - 1 else 0) * p.L1
    have hPrec := thm2FastGuard_implies_evalPrec N hg s hs
    have hyI_ev : 2 ∣ yI := dvd_mul_of_dvd_right hL1_ev _
    have hL2_ev : 2 ∣ L2 := dvd_trans (dvd_mul_right 2 (cpW3 cpNear)) hPrec.h2W3L2
    have hW1_L2 : 2 * cpW1 cpNear ∣ L2 := by
      have h1 : cpW1 cpNear ∣ cpW3 cpNear := dvd_mul_left _ _
      exact dvd_trans (Nat.mul_dvd_mul_left 2 h1) hPrec.h2W3L2
    have hW3_L2 : cpW3 cpNear ∣ L2 := dvd_trans (dvd_mul_left _ 2) hPrec.h2W3L2
    have hyI_le : yI ≤ 2 * (s * p.L1) := by
      dsimp only [yI]; split_ifs
      · have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv]
        have : (2 * s - 1) * p.L1 ≤ (2 * s) * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        linarith
      · simp
    have hShift_le : s * p.L1 ≤ yI / 2 + p.L1 := by
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have hcond : 2 * p.L1 ≤ 2 * (s * p.L1) := by
          have : 1 * p.L1 ≤ s * p.L1 := Nat.mul_le_mul_right p.L1 (by omega); omega
        dsimp only [yI]; simp only [hcond, ↓reduceIte]
        have hdiv : 2 * (s * p.L1) / p.L1 = 2 * s := by
          rw [show 2 * (s * p.L1) = (2 * s) * p.L1 by ring, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv]
        have h1 : (2 * s - 1) * p.L1 + p.L1 = 2 * (s * p.L1) := by
          have : 1 ≤ 2 * s := by omega
          calc (2 * s - 1) * p.L1 + p.L1 = (2 * s - 1 + 1) * p.L1 := by ring
            _ = (2 * s) * p.L1 := by rw [Nat.sub_add_cancel this]
            _ = 2 * (s * p.L1) := by ring
        omega
    have h2e_len : (natEnc (2 ^ e)).length ≤ bitN + 2 := le_trans (natEnc_length_mono he_pow) (by dsimp only [bitN, thm2ConvBitN]; omega)
    have hA_len := natEnc_A_le p hn_pos
    refine ⟨hW1, hQ, hB1, hB2, by rw [hB3_cpN_eq']; clear * -; omega,
      hPrec.hP_near, hPrec.hPJ_near, by rw [hB_cpN_eq']; clear * -; omega,
      by dsimp only [cpNear, thm2NearConvParams, cpS]; exact le_max_left _ _, hBJ_near,
      hPrec.he, hyI_ev, hL2_ev, hW1_L2, hW3_L2,
      by rw [hW3_cpN]; exact hW3_L1,
      hPrec.hL2_eq, hShift_le, ?_,
      hBig _ (by clear * - hsXL_le_n hL1_le_n; omega), hBig _ (by clear * - hL1_le_n; omega), hBig _ (by clear * - hyI_le hsXL_le_n; omega),
      hBig _ (by have h1 : e < 2 ^ e := Nat.lt_two_pow_self; clear * - h1 he_pow'; omega),
      hBig _ (by clear * - he_pow'; omega), hBig _ (by clear * - hL2_le' hL1_le_n; omega),
      hBig _ (by change yI + 2 ^ e * L2 ≤ _; clear * - hyI_le hsXL_le_n h2eL2_le' hL1_le_n; omega),
      hBig _ (by clear * - hsXL_le_n hL1_le_n; omega),
      by rw [hW3_cpN]; exact hBig _ (by clear * - hW3_le_n; omega),
      by rw [hW3_cpN]; exact hBig _ (by
        have h1 : p.B2 * p.W3 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          calc p.B2 * p.W3 = 1 * p.B2 * p.W3 := by ring
            _ ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega))
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        rw [hB2_eq, hmul100]; clear * - h1; omega),
      hBig _ (by clear * - hJn_le' hsXL_le_n hL1_le_n; omega),
      by exact hBig _ (by
        have h1 : (cpJ cpNear + 1) * p.B2 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          calc (cpJ cpNear + 1) * p.B2 ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := Nat.le_mul_of_pos_right _ hW3
        change (cpJ cpNear + 1) * cpB2 cpNear + 1 ≤ _
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        rw [hB2_eq, hmul100]; clear * - h1; omega),
      by rw [hW3_cpN]; exact hBig _ (by
        have h1 : cpJ cpNear * (p.B2 * p.W3) ≤ (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 := by
          have : cpJ cpNear * (p.B2 * p.W3) = cpJ cpNear * p.B2 * p.W3 := by ring
          rw [this]; exact Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega))
        have h2 : (p.B2 + p.B2) * p.W3 ≤ 2 * ((cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3) := by
          have : (p.B2 + p.B2) * p.W3 = 2 * (1 * p.B2 * p.W3) := by ring
          rw [this]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega)))
        have h3 : (yI + 2 * 2 ^ e * L2) / 2 ≤ yI + 2 ^ e * L2 := by
          have h2a : 2 * 2 ^ e * L2 = 2 * (2 ^ e * L2) := by ring
          rw [h2a]; clear * -; omega
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        have hQ_eq : cpQ cpNear = p.Q := rfl
        have hW1_eq : cpW1 cpNear = p.W1 := rfl
        change (yI + 2 * 2 ^ e * L2) / 2 + 2 * cpQ cpNear * cpW1 cpNear +
            cpJ cpNear * (cpB2 cpNear * p.W3) + (cpB2 cpNear + cpB2 cpNear) * p.W3 ≤ _
        rw [hB2_eq, hQ_eq, hW1_eq, show 2 * p.Q * p.W1 = 2 * (p.Q * p.W1) by ring, hQW1, hmul100]
        clear * - h1 h2 h3 hyI_le h2eL2_le' hsXL_le_n hL1_le_n hW3_le_n; omega),
      ?_, ?_⟩
    · change (convParamsEnc cpNear).length + 4 * cpB cpNear + 4 * cpB3 cpNear + cpS cpNear +
          p.B2 * p.R4 + (natEnc (2 ^ e)).length + 200 ≤ W
      rw [hW_eq, hB_cpN_eq', hB3_cpN_eq']; clear * - hEnc_cpN_le hSn_le h2e_len; omega
    · -- hblk
      intro isX isW σ hσ
      have hcpNW3 : cpW3 cpNear = p.W3 := hQW1
      have hcpNW3_sq : Squarefree (cpW3 cpNear) := by rw [hcpNW3]; exact hW3_sq
      have hcpNW3_odd : Odd (cpW3 cpNear) := by rw [hcpNW3]; exact hW3_odd
      cases isX
      · simp only [Bool.false_eq_true, ↓reduceIte]
        set xs := h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2)
        have hhi_ev : 2 ∣ yI + (σ + 1) * L2 := dvd_add hyI_ev (dvd_mul_of_dvd_right hL2_ev _)
        have hhi_le : yI + (σ + 1) * L2 ≤ 2 * p.n + 16 * p.L1 := by
          have hmul : (σ + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ
          clear * - hmul h2eL2_le' hyI_le hsXL_le_n; omega
        have hlen : xs.length ≤ 4 * p.n + 2 := by
          have h1 : xs.length ≤ Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2 :=
            h3ReversedSquares_length_le (yI + σ * L2) (yI + (σ + 1) * L2)
          have h5 : (yI + (σ + 1) * L2) / 4 ≤ 5 * p.n := by clear * - hhi_le hL1_le_n; omega
          have h2 : Nat.sqrt ((yI + (σ + 1) * L2) / 4) ≤ 4 * p.n :=
            le_trans (Nat.sqrt_le_sqrt h5) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn_pos; nlinarith only [hn_pos])))
          clear * - h1 h2; omega
        have hxs_lt : ∀ x ∈ xs, x < cpP cpNear * cpB2 cpNear * cpW3 cpNear := by
          intro x hx; rw [← hPrec.hL2_eq]
          rcases (h3ReversedSquares_mem_iff hhi_ev x).mp hx with ⟨b, _, hlo, hhi, rfl⟩
          have hadd : yI + (σ + 1) * L2 = (yI + σ * L2) + L2 := by ring
          change (yI + (σ + 1) * L2) / 2 - 2 * b ^ 2 < L2
          clear * - hlo hhi hadd; omega
        have ⟨S3, hS3c, hS3m⟩ := h3ReversedSquares_zmod_subset (U := cpW3 cpNear)
          (lo := yI + σ * L2) (hi := yI + (σ + 1) * L2) hhi_ev hcpNW3_sq hcpNW3_odd
        have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpNW3))
        refine ⟨?_, le_trans (stage1HalfFastFn_tags_card_le_of_zmod cpNear false isW (omegaOfCp cpNear) xs S3
          hW1 hQ hPrec.hP_near hPrec.hPJ_near hxs_lt hS3m) hS3c'⟩
        have hcpNW3_pos : 1 ≤ cpW3 cpNear := Nat.mul_pos hQ hW1
        have hsum_le := (packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4 xs 0 0).2.2
        have hval_le : (if isW then (xs.map fun x => 2 ^ (p.R4 * ((x / cpW3 cpNear) % p.B2))).sum else xs.length) ≤
            (4 * p.n + 2) * 2 ^ (p.B2 * p.R4) := by
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
          · simp only [↓reduceIte]
            exact le_trans hsum_le (Nat.mul_le_mul_right _ hlen)
        have hnl := le_trans (natEnc_length_mono hval_le) hA_len
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        have hR4_eq : cpR4 cpNear = p.R4 := rfl
        have hB_t : cpB (thm2NearConvParams p) = cpB cpNear := rfl
        have hW_t : thm2WorkW p = W := rfl
        have hB2_t : cpB2 (thm2NearConvParams p) = p.B2 := rfl
        have hR4_t : cpR4 (thm2NearConvParams p) = p.R4 := rfl
        have hW3_t : cpW3 (thm2NearConvParams p) = cpW3 cpNear := rfl
        rw [hB2_t, hR4_t, hW3_t, hB_t, hW_t, hW_eq, hB_cpN_eq']; clear * - hnl; omega
      · simp only [↓reduceIte]
        set xs := oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1))
        have hlen : xs.length ≤ 4 * p.n + 2 :=
          le_trans (oddSquaresShifted_length_le_hi _ _)
            (by have := min_le_right (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1); omega)
        have hxs_lt : ∀ x ∈ xs, x < cpP cpNear * cpB2 cpNear * cpW3 cpNear := by
          intro x hx; rw [← hPrec.hL2_eq]
          rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨a, _, hlo, hhi, rfl⟩
          have h1 : min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1) ≤ yI + (σ + 1) * L2 := min_le_left _ _
          have h2 : yI + (σ + 1) * L2 = (yI + σ * L2) + L2 := by ring
          have hhi' : a ^ 2 < yI + (σ + 1) * L2 := lt_of_lt_of_le hhi h1
          change a ^ 2 - (yI + σ * L2) < L2
          clear * - hlo hhi' h2; omega
        have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cpNear)
          (lo := yI + σ * L2) (hi := min (yI + (σ + 1) * L2) (2 * (s * p.L1) + 2 * p.L1)) hcpNW3_sq hcpNW3_odd
        have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpNW3))
        refine ⟨?_, le_trans (stage1HalfFastFn_tags_card_le_of_zmod cpNear true isW (omegaOfCp cpNear) xs S3
          hW1 hQ hPrec.hP_near hPrec.hPJ_near hxs_lt hS3m) hS3c'⟩
        have hcpNW3_pos : 1 ≤ cpW3 cpNear := Nat.mul_pos hQ hW1
        have hsum_le := (packCoeffs_le_len_mul_pow hB2 hcpNW3_pos p.R4 xs 0 0).2.2
        have hval_le : (if isW then (xs.map fun x => 2 ^ (p.R4 * ((x / cpW3 cpNear) % p.B2))).sum else xs.length) ≤
            (4 * p.n + 2) * 2 ^ (p.B2 * p.R4) := by
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
          · simp only [↓reduceIte]
            exact le_trans hsum_le (Nat.mul_le_mul_right _ hlen)
        have hnl := le_trans (natEnc_length_mono hval_le) hA_len
        have hB_t : cpB (thm2NearConvParams p) = cpB cpNear := rfl
        have hW_t : thm2WorkW p = W := rfl
        have hB2_t : cpB2 (thm2NearConvParams p) = p.B2 := rfl
        have hR4_t : cpR4 (thm2NearConvParams p) = p.R4 := rfl
        have hW3_t : cpW3 (thm2NearConvParams p) = cpW3 cpNear := rfl
        rw [hB2_t, hR4_t, hW3_t, hB_t, hW_t, hW_eq, hB_cpN_eq']; clear * - hnl; omega
    · -- hAlLen
      have hW1_yI : cpW1 cpNear ∣ yI := dvd_mul_of_dvd_right hW1_L1 _
      have hW1_L2' : cpW1 cpNear ∣ L2 := dvd_trans (dvd_mul_left _ 2) hW1_L2
      exact h3DyadicStage1Fn_alphas_card_le_rhoW1 cpNear (s * p.L1) p.L1 yI e L2 (omegaOfCp cpNear)
        hW1 hQ hPrec.hP_near hPrec.hPJ_near hW1_sq hW1_odd hW1_yI hW1_L2' hPrec.hL2_eq

/-! ## Section 4: Eventual Validity (`eventually_thm2FastGuard`) -/

private lemma real_log_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma two_pow_natEnc_length_le_two_mul {x : ℕ} (hx : 1 ≤ x) :
    2 ^ (natEnc x).length ≤ 2 * x := by
  have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds hx
  have h1 : 1 ≤ (natEnc x).length := hb.1
  have h2 : 2 ^ ((natEnc x).length - 1) ≤ x := hb.2.1
  have h3 : 2 ^ (natEnc x).length = 2 * 2 ^ ((natEnc x).length - 1) := by
    conv_lhs => rw [show (natEnc x).length = ((natEnc x).length - 1) + 1 by omega, pow_succ, mul_comm]
  omega

private lemma rpow_quarter_le_div_100 {N : ℕ} (hN : 10 ^ 10 ≤ N) :
    (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 100 := by
  have hN_ge : (10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 : ((100 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : ((10 ^ 10 : ℝ) ^ 3) ^ (1 / 4 : ℝ) = (10 ^ 10 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_trans (by rw [← h4, ← h3]; exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by positivity) hN_ge (by norm_num))
  rw [le_div_iff₀ (by norm_num)]
  have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have := mul_le_mul_of_nonneg_left h100 hpos.le
  linarith only [this, hmul]

private lemma rpow_quarter_le_self {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
  calc (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _

/-- For all sufficiently large `N`, `thm2FastGuard N (computeSieveParams N) = true`. -/
theorem eventually_thm2FastGuard :
    ∀ᶠ N : ℕ in atTop, thm2FastGuard N (computeSieveParams N) = true := by
  have hlog2_sq_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsmall_L2 : ∀ᶠ N : ℕ in atTop, (log2 (N : ℝ)) ^ 2 / log1 (N : ℝ) < (1 / 10000 : ℝ) :=
    (hlog2_sq_div.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num))
  have hlog_pow70 : Tendsto (fun x : ℝ => (Real.log x) ^ 70 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 70 one_ne_zero
  have hsmall_70 : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 70 / (N : ℝ) < (1 / 10 ^ 30 : ℝ) :=
    (hlog_pow70.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num))
  have hpow2_log : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hN_big_log : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 400 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
      tendsto_natCast_log1.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with N h1 hl1 hN2
    simp only [one_mul] at h1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at h1
    change (Real.log (N : ℝ)) ^ 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ)
    calc (Real.log (N : ℝ)) ^ 100
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 400)) ^ 100 := pow_le_pow_left₀ hlog_nn h1 100
      _ = (N : ℝ) ^ ((1 : ℝ) / 400 * (100 : ℕ)) := (Real.rpow_natCast _ 100).symm.trans (Real.rpow_mul (by positivity) _ _).symm
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  filter_upwards [computeSieveParams_n_bounds, computeSieveParams_W1_bounds,
    computeSieveParams_W2_bounds, computeSieveParams_W3_bounds,
    hsmall_L2, hsmall_70, hN_big_log,
    tendsto_natCast_log1.eventually (eventually_ge_atTop (10 ^ 6)),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 1000),
    tendsto_natCast_log3.eventually (eventually_ge_atTop 10),
    eventually_ge_atTop (10 ^ 10)] with N hn_bd hW1_bd hW2_bd hW3_bd hsm2 hsm70 hlog100 hl1 hl2 hl3 hN10
  rw [thm2FastGuard_eq_true_iff]
  set p := computeSieveParams N
  set Lbit := thm2ConvBitN p
  set T := thm2BatchT p
  set Δ₀ := disagreementRadius p.n Lbit T
  set n0 := thm2SmallCutoffN0 p
  set cp := thm2OuterConvParams p
  set cpNear := thm2NearConvParams p
  set e := thm2NearE p
  set L2 := thm2NearL2 p
  set W := thm2WorkW p
  have hW1_pos : 1 ≤ p.W1 := Nat.pos_of_ne_zero (computeSieveParams_W1_squarefree N).ne_zero
  have hW2_pos : 1 ≤ p.W2 := Nat.pos_of_ne_zero (computeSieveParams_W2_squarefree N).ne_zero
  have hW3_pos : 1 ≤ p.W3 := Nat.pos_of_ne_zero (computeSieveParams_W3_squarefree N).ne_zero
  have hQW1 : p.Q * p.W1 = p.W3 := by rw [mul_comm]; exact computeSieveParams_W1_mul_Q N
  have hQ_pos : 1 ≤ p.Q := by
    by_contra h0; have : p.Q = 0 := by omega
    rw [this, zero_mul] at hQW1; omega
  have hR1_pos : 1 ≤ p.R1 := by dsimp only [p, computeSieveParams]; exact le_max_left _ _
  have hR2_ge2 : 2 ≤ p.R2 := by dsimp only [p, computeSieveParams]; exact le_max_left _ _
  have hR3_pos : 1 ≤ p.R3 := by dsimp only [p, computeSieveParams, cParam]; omega
  have hR4_pos : 1 ≤ p.R4 := by dsimp only [p, computeSieveParams, cParam]; omega
  have hB1_eq : p.B1 = 2 * p.R2 * p.R3 := rfl
  have hB1_pos : 1 ≤ p.B1 := by rw [hB1_eq]; nlinarith
  have hB2_pos : 1 ≤ p.B2 := by dsimp only [p, computeSieveParams]; exact le_max_left _ _
  have hn_eq : p.n = p.R1 * p.L1 := rfl
  have hN1_bd := approxLog_bounds (x := N) (by omega)
  have hN1_eq : p.N1hat = approxLog N := rfl
  have hN1_R_lo : (10 ^ 6 : ℝ) ≤ (p.N1hat : ℝ) := by rw [hN1_eq]; exact le_trans hl1 hN1_bd.1
  have hN1_R_hi : (p.N1hat : ℝ) ≤ 2 * log1 (N : ℝ) := by
    rw [hN1_eq]; dsimp only [log1] at hl1 ⊢; linarith only [hl1, hN1_bd.2]
  have hN1_ge : 10 ^ 6 ≤ p.N1hat := by exact_mod_cast hN1_R_lo
  have hN2_bd := approxLog_bounds (x := p.N1hat) (by omega)
  have hN2_eq : p.N2hat = approxLog p.N1hat := rfl
  have hN2_R_hi : (p.N2hat : ℝ) ≤ 2 * log2 (N : ℝ) := by
    have hlogN1 : Real.log (p.N1hat : ℝ) ≤ log2 (N : ℝ) + Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hN1_R_hi
      rw [Real.log_mul (by norm_num) (by linarith only [hl1])] at h1
      dsimp only [log2, log1] at h1 ⊢; linarith only [h1]
    have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    rw [hN2_eq]; linarith only [hN2_bd.2, hlogN1, hlog2_lt, hl2]
  have hN3_R_hi : (p.N3hat : ℝ) ≤ 2 * log3 (N : ℝ) := by
    have hN2_ge1 : 1 ≤ p.N2hat := by rw [hN2_eq]; unfold approxLog; omega
    have hN3_bd := approxLog_bounds (x := p.N2hat) hN2_ge1
    have hN3_eq : p.N3hat = approxLog p.N2hat := rfl
    have hlogN2 : Real.log (p.N2hat : ℝ) ≤ log3 (N : ℝ) + Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hN2_R_hi
      rw [Real.log_mul (by norm_num) (by linarith only [hl2])] at h1
      dsimp only [log3, log2, log1] at h1 ⊢; linarith only [h1]
    have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    rw [hN3_eq]; linarith only [hN3_bd.2, hlogN2, hlog2_lt, hl3]
  -- Bound `Lbit` in terms of `log1 N`
  have hLbit_lo : log1 (N : ℝ) ≤ (Lbit : ℝ) := by
    have h1 : (N : ℝ) < (2 : ℝ) ^ (natEnc p.n).length := by
      exact_mod_cast lt_trans hn_bd.1 (TapeSubroutines.lt_two_pow_natEnc_length p.n)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hnn : (0 : ℝ) ≤ ((natEnc p.n).length : ℝ) := Nat.cast_nonneg _
    have hmul : ((natEnc p.n).length : ℝ) * Real.log 2 ≤ ((natEnc p.n).length : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt.le hnn
    have hLbit_eq : (Lbit : ℝ) = ((natEnc p.n).length : ℝ) + 1 := by dsimp only [Lbit, thm2ConvBitN]; push_cast; rfl
    dsimp only [log1]; linarith only [h2, hmul, hLbit_eq]
  have hLbit_hi : (Lbit : ℝ) ≤ 2 * log1 (N : ℝ) := by
    have h1 : ((natEnc p.n).length : ℝ) ≤ Real.log (p.n : ℝ) / Real.log 2 + 1 :=
      PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega)
    have hlogn : Real.log (p.n : ℝ) ≤ log1 (N : ℝ) + Real.log 2 := by
      have hle : (p.n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_bd.2
      have hpn_pos : (0 : ℝ) < (p.n : ℝ) := by exact_mod_cast (show 0 < p.n by omega)
      have h := Real.log_le_log hpn_pos hle
      rw [Real.log_mul (by norm_num) (by positivity)] at h; dsimp only [log1]; linarith only [h]
    have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hdiv : Real.log (p.n : ℝ) / Real.log 2 ≤ 1.5 * (log1 (N : ℝ) + 1) := by
      rw [div_le_iff₀ (by linarith only [hlog2_lo])]
      have hl1_nn : (0 : ℝ) ≤ log1 (N : ℝ) := by linarith only [hl1]
      nlinarith only [hlogn, hlog2_lo, hlog2_hi, hl1_nn]
    have hLbit_eq : (Lbit : ℝ) = ((natEnc p.n).length : ℝ) + 1 := by dsimp only [Lbit, thm2ConvBitN]; push_cast; rfl
    linarith only [h1, hdiv, hLbit_eq, hl1]
  have hN1_le_2Lbit : p.N1hat ≤ 2 * Lbit := by
    exact_mod_cast (by linarith only [hN1_R_hi, hLbit_lo] : (p.N1hat : ℝ) ≤ 2 * (Lbit : ℝ))
  -- `12 * R4 ≤ N1hat`, hence `B2 * R4 ≤ N1hat`
  have hR1_R_hi : (p.R1 : ℝ) ≤ 2 * log2 (N : ℝ) := by
    have h1 : (p.R1 : ℝ) ≤ max (1 : ℝ) (p.N2hat : ℝ) := by dsimp only [p, computeSieveParams]; push_cast; rfl
    linarith only [h1, max_le (show (1 : ℝ) ≤ 2 * log2 (N : ℝ) by linarith only [hl2]) hN2_R_hi]
  have hR4_R_hi : (p.R4 : ℝ) ≤ 300 * log2 (N : ℝ) := by
    have : p.R4 = 142 * p.R1 := rfl
    rw [this]; push_cast; linarith only [hR1_R_hi]
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith only [hl1]
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith only [hl2]
  have h21 : log2 (N : ℝ) ≤ log1 (N : ℝ) := real_log_le_self hl1_pos
  have h32 : log3 (N : ℝ) ≤ log2 (N : ℝ) := real_log_le_self hl2_pos
  have hN1_lo_l1 : log1 (N : ℝ) ≤ (p.N1hat : ℝ) := by rw [hN1_eq]; exact hN1_bd.1
  have h12R4_le_N1 : 12 * p.R4 ≤ p.N1hat := by
    have hR : (12 * p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by
      have h1 : (log2 (N : ℝ)) ^ 2 < 1 / 10000 * log1 (N : ℝ) := (div_lt_iff₀ hl1_pos).mp hsm2
      have h2 : log2 (N : ℝ) ≤ (log2 (N : ℝ)) ^ 2 := by nlinarith only [hl2]
      linarith only [hR4_R_hi, h1, h2, hN1_lo_l1, hl1_pos]
    exact_mod_cast hR
  have hB2R4_le_N1 : p.B2 * p.R4 ≤ p.N1hat := by
    have hB2_eq : p.B2 = p.N1hat / (12 * p.R4) := by
      have hge1 : 1 ≤ p.N1hat / (12 * p.R4) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      change max 1 (p.N1hat / (12 * p.R4)) = _
      exact max_eq_right hge1
    rw [hB2_eq]
    have := Nat.div_mul_le_self p.N1hat (12 * p.R4)
    have h12 : p.N1hat / (12 * p.R4) * (12 * p.R4) = 12 * (p.N1hat / (12 * p.R4) * p.R4) := by ring
    omega
  -- Bound `W3 ≤ N^(1/4)` (from `W3 ≤ exp(45 N2 N3)`) and `W2 ≥ N1^91`
  have hW3_le_N4 : (p.W3 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hlogW3 : Real.log (p.W3 : ℝ) ≤ 45 * (log2 (N : ℝ)) ^ 2 := by
      have h1 := Real.log_le_log (by positivity) hW3_bd.2
      rw [Real.log_exp] at h1
      nlinarith only [h1, h32, hl2]
    have hlt : 45 * (log2 (N : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * log1 (N : ℝ) := by
      have h1 : (log2 (N : ℝ)) ^ 2 < 1 / 10000 * log1 (N : ℝ) := (div_lt_iff₀ hl1_pos).mp hsm2
      linarith only [h1, hl1_pos]
    calc (p.W3 : ℝ) = Real.exp (Real.log (p.W3 : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((1 / 4 : ℝ) * log1 (N : ℝ)) := Real.exp_le_exp.mpr (le_trans hlogW3 hlt)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [log1]; ring_nf
  have hW2_ge : (log1 (N : ℝ)) ^ 91 ≤ (p.W2 : ℝ) := by
    have := hW2_bd.1; dsimp only [cParam] at this; norm_num at this; exact this
  have hW2_ge2 : 2 ≤ p.W2 := by
    have h1 : (2 : ℝ) ≤ (p.W2 : ℝ) := le_trans (by
      have : (2 : ℝ) ≤ log1 (N : ℝ) := by linarith only [hl1]
      calc (2 : ℝ) ≤ log1 (N : ℝ) := this
        _ ≤ (log1 (N : ℝ)) ^ 91 := le_self_pow₀ (by linarith only [hl1]) (by decide)) hW2_ge
    exact_mod_cast h1
  have hW2_le_n : p.W2 ≤ p.n := by
    have h1 : p.W2 ≤ p.W3 := Nat.le_of_dvd hW3_pos (computeSieveParams_W2_dvd_W3 N)
    have h2 : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans hW3_le_N4 (rpow_quarter_le_self (by omega))
    have h3 : p.W3 ≤ N := by exact_mod_cast h2
    omega
  -- `L1 = n / R1 ≥ N / (2 log2 N)`
  have hL1_R_lo : (N : ℝ) / (2 * log2 (N : ℝ)) ≤ (p.L1 : ℝ) := by
    rw [div_le_iff₀ (by linarith only [hl2])]
    have h1 : (N : ℝ) ≤ (p.R1 : ℝ) * (p.L1 : ℝ) := by
      have : N ≤ p.R1 * p.L1 := by rw [← hn_eq]; omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right hR1_R_hi (Nat.cast_nonneg p.L1)
    linarith only [h1, h2]
  have hL1_ge2 : 2 ≤ p.L1 := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) / (2 * log2 (N : ℝ)) := by
      rw [le_div_iff₀ (by linarith only [hl2])]
      have hl1_N : log1 (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        le_trans (le_self_pow₀ (by linarith only [hl1]) (by decide)) hlog100
      have hN4_le := rpow_quarter_le_div_100 hN10
      linarith only [h21, hl1_N, hN4_le]
    exact_mod_cast le_trans h1 hL1_R_lo
  -- `2 * B2 * W3 ∣ L1` directly from `computeSieveParams`
  have h2B2W3_L1 : 2 * p.B2 * p.W3 ∣ p.L1 := by
    dsimp only [p, computeSieveParams]
    exact dvd_mul_right _ _
  -- Batch prime counting bounds (`2 * Lbit + 4 ≤ T ≤ n`, `2 * Δ₀ + 1 < W2`)
  have h2_60_le : ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (4 * log1 (N : ℝ)) ^ 60 := by
    have h1 : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := two_pow_natEnc_length_le_two_mul (by omega)
    have h1R : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 4 * log1 (N : ℝ) := by
      have : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 2 * (p.N1hat : ℝ) := by exact_mod_cast h1
      linarith only [this, hN1_R_hi]
    calc ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ)
        = (((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ)) ^ 60 := by rw [mul_comm, pow_mul]; push_cast; rfl
      _ ≤ (4 * log1 (N : ℝ)) ^ 60 := pow_le_pow_left₀ (by positivity) h1R 60
  have hT_gt : 2 * Lbit + 4 ≤ T ∧ T ≤ p.n := by
    dsimp only [T, thm2BatchT]
    have h1 : 2 * Lbit + 4 ≤ p.n := by
      have hR : (2 * Lbit + 4 : ℝ) ≤ (N : ℝ) := by
        have hl1_N : log1 (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans (le_self_pow₀ (by linarith only [hl1]) (by decide)) hlog100
        have hN4 := rpow_quarter_le_div_100 hN10
        have hN_ge : (10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
        linarith only [hLbit_hi, hl1_N, hN4, hN_ge]
      have : 2 * Lbit + 4 ≤ N := by exact_mod_cast hR
      omega
    exact ⟨le_min h1 (le_max_left _ _), min_le_left _ _⟩
  have h2Δ_lt_W2 : 2 * Δ₀ + 1 < p.W2 := by
    have hT_ge : p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1 ≤ T := by
      dsimp only [T, thm2BatchT]
      refine le_min ?_ (le_max_right _ _)
      have hpos : 2 ≤ 2 ^ (60 * (natEnc p.N1hat).length) := by
        have hlen : 1 ≤ (natEnc p.N1hat).length := by rw [natEnc_length]; exact Nat.size_pos.mpr (by omega)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (60 * (natEnc p.N1hat).length) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv_lt : p.n / 2 ^ (60 * (natEnc p.N1hat).length) ≤ p.n / 2 := Nat.div_le_div_left hpos (by decide)
      omega
    have hΔ_le : Δ₀ ≤ 6 * (Lbit + 1) * 2 ^ (60 * (natEnc p.N1hat).length) + 2 := by
      dsimp only [Δ₀, disagreementRadius]
      set D := 2 ^ (60 * (natEnc p.N1hat).length)
      have hD_pos : 0 < D := Nat.one_le_two_pow
      have hmul : p.n < T * D := by
        have h1 : p.n < (p.n / D + 1) * D := by
          have hm := Nat.div_add_mod p.n D
          have hl := Nat.mod_lt p.n hD_pos
          have hr : (p.n / D + 1) * D = D * (p.n / D) + D := by ring
          omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right D hT_ge)
      have hdiv : (6 * p.n * (Lbit + 1)) / T ≤ 6 * (Lbit + 1) * D := by
        have hT_pos : 0 < T := by omega
        refine (Nat.div_le_iff_le_mul_add_pred hT_pos).mpr ?_
        have h1 : 6 * p.n * (Lbit + 1) ≤ 6 * (T * D) * (Lbit + 1) :=
          Nat.mul_le_mul_right (Lbit + 1) (Nat.mul_le_mul_left 6 (le_of_lt hmul))
        have h2 : 6 * (T * D) * (Lbit + 1) = T * (6 * (Lbit + 1) * D) := by ring
        rw [h2] at h1
        exact le_trans h1 (Nat.le_add_right _ _)
      omega
    have hR : (2 * Δ₀ + 1 : ℝ) < (p.W2 : ℝ) := by
      have h1 : (Δ₀ : ℝ) ≤ 6 * ((Lbit : ℝ) + 1) * ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) + 2 := by
        exact_mod_cast hΔ_le
      have h2 : (2 * Δ₀ + 1 : ℝ) ≤ 10 ^ 40 * (log1 (N : ℝ)) ^ 61 := by
        have h4_60 : (4 : ℝ) ^ 60 ≤ 10 ^ 37 := by norm_num
        have hpow_eq : (4 * log1 (N : ℝ)) ^ 60 = (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 60 := mul_pow _ _ _
        have hprod : 6 * ((Lbit : ℝ) + 1) * ((4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 60) ≤
            18 * (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 61 := by
          have hL : (Lbit : ℝ) + 1 ≤ 3 * log1 (N : ℝ) := by linarith only [hLbit_hi, hl1]
          have hnn : 0 ≤ (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 60 := by positivity
          calc 6 * ((Lbit : ℝ) + 1) * ((4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 60)
              ≤ 6 * (3 * log1 (N : ℝ)) * ((4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 60) :=
                mul_le_mul_of_nonneg_right (by linarith only [hL]) hnn
            _ = 18 * (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 61 := by ring
        have h61 : (1 : ℝ) ≤ (log1 (N : ℝ)) ^ 61 := one_le_pow₀ (by linarith only [hl1])
        have h3 : (Δ₀ : ℝ) ≤ 18 * (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 61 + 2 :=
          le_trans h1 (by linarith only [hprod, mul_le_mul_of_nonneg_left (hpow_eq ▸ h2_60_le) (show (0 : ℝ) ≤ 6 * ((Lbit : ℝ) + 1) by positivity)])
        have h4 : 18 * (4 : ℝ) ^ 60 * (log1 (N : ℝ)) ^ 61 ≤ 18 * 10 ^ 37 * (log1 (N : ℝ)) ^ 61 :=
          mul_le_mul_of_nonneg_right (by linarith only [h4_60]) (by positivity)
        linarith only [h3, h4, h61]
      have h3 : 10 ^ 40 * (log1 (N : ℝ)) ^ 61 < (log1 (N : ℝ)) ^ 91 := by
        have h30 : (10 ^ 40 : ℝ) < (log1 (N : ℝ)) ^ 30 := by
          calc (10 ^ 40 : ℝ) < (10 ^ 6 : ℝ) ^ 30 := by norm_num
            _ ≤ (log1 (N : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) hl1 30
        have h61 : (0 : ℝ) < (log1 (N : ℝ)) ^ 61 := by positivity
        have hsplit : (log1 (N : ℝ)) ^ 91 = (log1 (N : ℝ)) ^ 30 * (log1 (N : ℝ)) ^ 61 := by rw [← pow_add]
        rw [hsplit]; exact mul_lt_mul_of_pos_right h30 h61
      linarith only [h2, h3, hW2_ge]
    exact_mod_cast hR
  -- `n0` bounds: `3 ≤ n0`, `√n + 1 ≤ n0`, `n0 < L1`
  have hn0_spec : 3 ≤ n0 ∧ Nat.sqrt p.n + 1 ≤ n0 ∧ n0 < p.L1 := by
    have hdef : n0 = ((max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) / p.W3) * p.W3 := by
      dsimp only [n0, thm2SmallCutoffN0]; simp [Nat.ne_of_gt hW3_pos]
    have hge : max 3 (Nat.sqrt p.n + 1) ≤ n0 := by
      rw [hdef]
      have hmod := Nat.div_add_mod (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
      have hlt := Nat.mod_lt (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) hW3_pos
      rw [mul_comm] at hmod; omega
    have hle : n0 ≤ max 3 (Nat.sqrt p.n + 1) + p.W3 := by
      rw [hdef]
      have hdiv := Nat.div_mul_le_self (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
      omega
    have hlt_L1 : n0 < p.L1 := by
      have hR : (n0 : ℝ) < (p.L1 : ℝ) := by
        have hsq : (Nat.sqrt p.n : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
          have h1 : ((Nat.sqrt p.n : ℕ) : ℝ) ^ 2 ≤ (p.n : ℝ) := by
            rw [sq]; exact_mod_cast Nat.sqrt_le p.n
          have h2 : (p.n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_bd.2
          exact Real.le_sqrt_of_sq_le (le_trans h1 h2)
        have h1 : (n0 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) + (p.W3 : ℝ) + 4 := by
          have : (n0 : ℝ) ≤ (Nat.sqrt p.n : ℝ) + (p.W3 : ℝ) + 4 := by exact_mod_cast (show n0 ≤ Nat.sqrt p.n + p.W3 + 4 by omega)
          linarith only [this, hsq]
        have hN4 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hle1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          have hle2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [show (0 : ℝ) < (N : ℝ) by positivity]) (by norm_num)
          exact le_trans hle1 hle2
        have hsqrt_lt : 2 * Real.sqrt (2 * (N : ℝ)) + 4 < (N : ℝ) / (2 * log2 (N : ℝ)) := by
          rw [lt_div_iff₀ (by linarith only [hl2])]
          have hl2_N4 : 2 * log2 (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
            have h1 : 2 * log2 (N : ℝ) ≤ (log1 (N : ℝ)) ^ 100 := by
              have hsq' : log1 (N : ℝ) * 2 ≤ (log1 (N : ℝ)) ^ 2 := by nlinarith only [hl1]
              have h2_100 : (log1 (N : ℝ)) ^ 2 ≤ (log1 (N : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
              linarith only [h21, hsq', h2_100]
            exact le_trans h1 hlog100
          have hN_ge : (10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
          have hsq2 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity)]
            have h2s : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr (by norm_num)
            exact mul_le_mul_of_nonneg_right h2s (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
            have h4 : ((10 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 10 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [← h4]; exact Real.rpow_le_rpow (by positivity) (by linarith only [hN_ge]) (by norm_num)
          have hprod : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
          have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          have hN14_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          have hN12_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          have hA : 2 * Real.sqrt (2 * (N : ℝ)) + 4 ≤ 8 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hsq2, hN12]
          have hB := mul_le_mul hA hl2_N4 (by linarith only [hl2]) (by positivity)
          have hC : 8 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) := by
            have h8lt : (8 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := by linarith only [h10]
            have hmul := mul_lt_mul_of_pos_left h8lt (mul_pos hN12_pos hN14_pos)
            linarith only [hmul, hprod]
          linarith only [hB, hC]
        linarith only [h1, hW3_le_N4, hN4, hsqrt_lt, hL1_R_lo]
      exact_mod_cast hR
    exact ⟨le_trans (le_max_left _ _) hge, le_trans (le_max_right _ _) hge, hlt_L1⟩
  -- Near-diagonal bounds: `2^e ≤ n`, `L2 ≤ 2*L1`, `2^e * L2 ≤ 16 * L1`, `cpJ cp ≤ 4*n`, `cpJ cpNear ≤ 4*n`
  have h2e_R_le : ((2 ^ e : ℕ) : ℝ) ≤ 4 * (4 * log1 (N : ℝ)) ^ 10 := by
    have he_eq : e = 10 * (natEnc p.N1hat).length + 2 := by dsimp only [e, thm2NearE]; omega
    have h1 : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := two_pow_natEnc_length_le_two_mul (by omega)
    have h1R : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 4 * log1 (N : ℝ) := by
      have : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 2 * (p.N1hat : ℝ) := by exact_mod_cast h1
      linarith only [this, hN1_R_hi]
    rw [he_eq, pow_add, mul_comm 10 _, pow_mul]
    push_cast
    have hpow10 : ((2 : ℝ) ^ (natEnc p.N1hat).length) ^ 10 ≤ (4 * log1 (N : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by push_cast at h1R; exact h1R) 10
    have h4eq : (2 : ℝ) ^ 2 = 4 := by norm_num
    linarith only [hpow10, h4eq]
  have h2e_le_n : 2 ^ e ≤ p.n := by
    have hR : ((2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 : 4 * (4 * log1 (N : ℝ)) ^ 10 ≤ (log1 (N : ℝ)) ^ 100 := by
        have h4 : 4 * (4 : ℝ) ^ 10 ≤ (log1 (N : ℝ)) ^ 90 := by
          calc 4 * (4 : ℝ) ^ 10 ≤ (10 ^ 6 : ℝ) ^ 90 := by norm_num
            _ ≤ (log1 (N : ℝ)) ^ 90 := pow_le_pow_left₀ (by norm_num) hl1 90
        rw [mul_pow, show (log1 (N : ℝ)) ^ 100 = (log1 (N : ℝ)) ^ 90 * (log1 (N : ℝ)) ^ 10 by rw [← pow_add]]
        have := mul_le_mul_of_nonneg_right h4 (pow_nonneg (by linarith only [hl1]) 10)
        linarith only [this]
      have hN4 := rpow_quarter_le_self (by omega : 1 ≤ N)
      linarith only [h2e_R_le, h1, hlog100, hN4]
    have : 2 ^ e ≤ N := by exact_mod_cast hR
    omega
  have hunit_le_4L1 : 2 * 2 ^ e * p.B2 * p.W3 ≤ 4 * p.L1 := by
    have hR : ((2 * 2 ^ e * p.B2 * p.W3 : ℕ) : ℝ) ≤ 4 * (p.L1 : ℝ) := by
      have hB2_le : (p.B2 : ℝ) ≤ (p.N1hat : ℝ) := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right p.B2 hR4_pos) hB2R4_le_N1
      have h2e_N4 : ((2 ^ e : ℕ) : ℝ) * (p.B2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : 4 * (4 * log1 (N : ℝ)) ^ 10 * (2 * log1 (N : ℝ)) ≤ (log1 (N : ℝ)) ^ 100 := by
          have h4 : 8 * (4 : ℝ) ^ 10 ≤ (log1 (N : ℝ)) ^ 89 := by
            calc 8 * (4 : ℝ) ^ 10 ≤ (10 ^ 6 : ℝ) ^ 89 := by norm_num
              _ ≤ (log1 (N : ℝ)) ^ 89 := pow_le_pow_left₀ (by norm_num) hl1 89
          rw [mul_pow, show (log1 (N : ℝ)) ^ 100 = (log1 (N : ℝ)) ^ 89 * (log1 (N : ℝ)) ^ 11 by rw [← pow_add]]
          have h11 : (log1 (N : ℝ)) ^ 11 = (log1 (N : ℝ)) ^ 10 * log1 (N : ℝ) := by ring
          have hm := mul_le_mul_of_nonneg_right h4 (pow_nonneg (by linarith only [hl1]) 11)
          rw [h11] at hm; linarith only [hm]
        calc ((2 ^ e : ℕ) : ℝ) * (p.B2 : ℝ)
            ≤ 4 * (4 * log1 (N : ℝ)) ^ 10 * (2 * log1 (N : ℝ)) := mul_le_mul h2e_R_le (le_trans hB2_le hN1_R_hi) (by positivity) (by positivity)
          _ ≤ (log1 (N : ℝ)) ^ 100 := h1
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hlog100
      have hprod : ((2 * 2 ^ e * p.B2 * p.W3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ((2 ^ e : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul h2e_N4 hW3_le_N4 (by positivity) (by positivity)
        have h2 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        push_cast at h1 ⊢
        linarith only [h1, h2]
      have hN12_lt : 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * ((N : ℝ) / (2 * log2 (N : ℝ))) := by
        rw [show 4 * ((N : ℝ) / (2 * log2 (N : ℝ))) = 2 * (N : ℝ) / log2 (N : ℝ) by ring,
            le_div_iff₀ (by linarith only [hl2])]
        have hl2_N4 : log2 (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans (le_trans h21 (le_self_pow₀ (by linarith only [hl1]) (by decide))) hlog100
        have hN4 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
          calc (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        have hm := mul_le_mul_of_nonneg_left hl2_N4 (show (0 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) by positivity)
        linarith only [hm, hN4]
      linarith only [hprod, hN12_lt, hL1_R_lo]
    exact_mod_cast hR
  have h2eL2_le : 2 ^ e * L2 ≤ 16 * p.L1 := by
    dsimp only [L2, thm2NearL2, thm2NearP]
    set unit := 2 * 2 ^ e * p.B2 * p.W3
    have hunit_pos : 0 < unit := by
      have : 0 < 2 ^ e := Nat.one_le_two_pow
      have : 0 < p.B2 * p.W3 := Nat.mul_pos hB2_pos hW3_pos
      dsimp only [unit]; positivity
    simp only [Nat.ne_of_gt hunit_pos, ↓reduceIte]
    have hq_le : max 1 ((4 * p.L1 + unit - 1) / unit) * unit ≤ 8 * p.L1 := by
      by_cases h1 : (4 * p.L1 + unit - 1) / unit ≤ 1
      · rw [max_eq_left h1, one_mul]; omega
      · rw [max_eq_right (by omega)]
        have hdiv := Nat.div_mul_le_self (4 * p.L1 + unit - 1) unit
        omega
    have hr : 2 ^ e * (2 * max 1 ((4 * p.L1 + unit - 1) / unit) * p.B2 * p.W3) =
        max 1 ((4 * p.L1 + unit - 1) / unit) * unit := by dsimp only [unit]; ring
    rw [hr]; omega
  have hL2_le_2L1 : L2 ≤ 2 * p.L1 := by
    have h8 : 8 ≤ 2 ^ e := by
      have hlen1 : 1 ≤ (natEnc p.N1hat).length := by rw [natEnc_length]; exact Nat.size_pos.mpr (by omega)
      have he3 : 3 ≤ e := by dsimp only [e, thm2NearE]; omega
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he3
    have : 8 * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 h8
    omega
  have hJ_le : cpJ cp ≤ 4 * p.n := by
    dsimp only [cp, thm2OuterConvParams, cpJ, cpS]
    have hpos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2_pos hW3_pos
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]
    set P := max 1 (2 * p.L1 / (p.B2 * p.W3))
    have hP_le : P ≤ 2 * p.L1 := max_le (by omega) (Nat.div_le_self _ _)
    have hP_le_n : P ≤ p.n := by
      have h2B2W3 : 2 ≤ p.B2 * p.W3 := by
        have : 2 ≤ p.W3 := le_trans hW2_ge2 (Nat.le_of_dvd hW3_pos (computeSieveParams_W2_dvd_W3 N))
        have : p.W3 ≤ p.B2 * p.W3 := Nat.le_mul_of_pos_left p.W3 hB2_pos
        omega
      have hL1_le : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
      have hdiv : 2 * p.L1 / (p.B2 * p.W3) ≤ 2 * p.L1 / 2 := Nat.div_le_div_left h2B2W3 (by decide)
      dsimp only [P]; omega
    have h2P_pow : 2 ^ max 2 (natEnc (2 * P)).length ≤ max 4 (4 * P) := by
      by_cases h2 : (natEnc (2 * P)).length ≤ 2
      · rw [max_eq_left h2]; exact le_max_left _ _
      · rw [max_eq_right (by omega)]
        have hle := two_pow_natEnc_length_le_two_mul (x := 2 * P) (by dsimp only [P]; omega)
        exact le_trans (by omega : 2 ^ (natEnc (2 * P)).length ≤ 4 * P) (le_max_right _ _)
    omega
  have hJn_le : cpJ cpNear ≤ 4 * p.n := by
    dsimp only [cpNear, thm2NearConvParams, cpJ, cpS]
    set P := thm2NearP p
    have hP_pos : 1 ≤ P := by dsimp only [P, thm2NearP]; split_ifs <;> omega
    have hP_le_n : P ≤ p.n := by
      have h1 : P ≤ L2 := by
        dsimp only [L2, thm2NearL2]
        have : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2_pos hW3_pos
        calc P = P * 1 := (mul_one P).symm
          _ ≤ P * (p.B2 * p.W3) := Nat.mul_le_mul_left P this
          _ = P * p.B2 * p.W3 := by ring
      have h2 : L2 ≤ 2 * p.L1 := hL2_le_2L1
      have hR1_ge2 : 2 ≤ p.R1 := by
        have h2le : (2 : ℝ) ≤ (p.N2hat : ℝ) := by
          rw [hN2_eq]
          have hlog1 : (2 : ℝ) ≤ Real.log (p.N1hat : ℝ) := by
            have : Real.exp 2 ≤ (p.N1hat : ℝ) := by
              have h1 : Real.exp 2 ≤ (10 : ℝ) := by
                have hlt := Real.exp_one_lt_d9
                have hnn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
                have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
                nlinarith only [hlt, hnn, he]
              linarith only [h1, hN1_R_lo]
            calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
              _ ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log (Real.exp_pos 2) this
          linarith only [hlog1, hN2_bd.1]
        have : 2 ≤ p.N2hat := by exact_mod_cast h2le
        change 2 ≤ max 1 p.N2hat; omega
      have h2L1_le_n : 2 * p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.mul_le_mul_right p.L1 hR1_ge2
      omega
    have h2P_pow : 2 ^ max 2 (natEnc (2 * P)).length ≤ max 4 (4 * P) := by
      by_cases h2 : (natEnc (2 * P)).length ≤ 2
      · rw [max_eq_left h2]; exact le_max_left _ _
      · rw [max_eq_right (by omega)]
        have hle := two_pow_natEnc_length_le_two_mul (x := 2 * P) (by omega)
        exact le_trans (by omega : 2 ^ (natEnc (2 * P)).length ≤ 4 * P) (le_max_right _ _)
    omega
  -- Encoding width bounds (`W = 600 * Lbit + 120 * B2 * R4 + 4000`)
  have hbitN_lt : p.n < 2 ^ Lbit := by
    have := TapeSubroutines.lt_two_pow_natEnc_length p.n
    have hle : 2 ^ (natEnc p.n).length ≤ 2 ^ Lbit := Nat.pow_le_pow_right (by decide) (by dsimp only [Lbit, thm2ConvBitN]; omega)
    omega
  have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
  have hW3_le_n : p.W3 ≤ p.n := by
    have : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans hW3_le_N4 (rpow_quarter_le_self (by omega))
    have : p.W3 ≤ N := by exact_mod_cast this
    omega
  have hBigW : (natEnc (100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 +
      100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100)).length ≤ W := by
    have hB2_le_n : p.B2 ≤ p.n := by
      have : p.B2 ≤ p.N1hat := le_trans (Nat.le_mul_of_pos_right p.B2 hR4_pos) hB2R4_le_N1
      have h1 : (p.N1hat : ℝ) ≤ (N : ℝ) := by
        have hl1_N : log1 (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := le_trans (le_self_pow₀ (by linarith only [hl1]) (by decide)) hlog100
        have hN4 := rpow_quarter_le_div_100 hN10
        linarith only [hN1_R_hi, hl1_N, hN4]
      have : p.N1hat ≤ N := by exact_mod_cast h1
      omega
    have hlt : 100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 +
        100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100 < 2 ^ (3 * Lbit + 20) := by
      have h1 : 100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 ≤ 900 * p.n * p.n * p.n := by
        have ha : cpJ cp + cpJ cpNear + 1 ≤ 9 * p.n := by omega
        calc 100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3
            ≤ 100 * (9 * p.n) * p.n * p.n :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 ha) hB2_le_n) hW3_le_n
          _ = 900 * p.n * p.n * p.n := by ring
      have h2 : 100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 + 100 ≤ 1000 * p.n := by omega
      have h3 : 1000 * p.n + 900 * p.n * p.n * p.n < 2000 * (2 ^ Lbit) ^ 3 := by
        have hn1 : 1 ≤ p.n := by omega
        have hn3 : p.n ≤ p.n * p.n * p.n := by nlinarith only [hn1]
        have hpow3 : p.n * p.n * p.n < (2 ^ Lbit) ^ 3 := by
          have : p.n ^ 3 < (2 ^ Lbit) ^ 3 := Nat.pow_lt_pow_left hbitN_lt (by decide)
          linarith only [this, show p.n ^ 3 = p.n * p.n * p.n by ring]
        linarith only [hn3, hpow3]
      have h4 : 2000 * (2 ^ Lbit) ^ 3 ≤ 2 ^ (3 * Lbit + 20) := by
        have : 2 ^ (3 * Lbit + 20) = 2 ^ 20 * (2 ^ Lbit) ^ 3 := by
          rw [pow_add, mul_comm 3 Lbit, pow_mul, mul_comm]
        rw [this]; exact Nat.mul_le_mul_right _ (by decide)
      omega
    have hsz : (natEnc (100 * p.n + 100 * p.L1 + 100 * p.W3 + 100 * L2 +
        100 * (cpJ cp + cpJ cpNear + 1) * p.B2 * p.W3 + 100)).length ≤ 3 * Lbit + 20 := by
      rw [natEnc_length, Nat.size_le]; exact hlt
    dsimp only [W, thm2WorkW]; omega
  have hW1_le_n : p.W1 ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ_pos) hW3_le_n
  have hQ_le_n : p.Q ≤ p.n := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1_pos) hW3_le_n
  have hR2_le_b : p.R2 ≤ Lbit + 2 := by
    have hR2_def : p.R2 = max 2 ((natEnc p.W1).length + 1) := rfl
    have h1 : (natEnc p.W1).length ≤ Lbit := le_trans (natEnc_length_mono hW1_le_n) (by dsimp only [Lbit, thm2ConvBitN]; omega)
    clear * - hR2_def h1; omega
  have hR3_le_b : p.R3 ≤ 400 * Lbit := by
    have hR1_le : p.R1 ≤ 2 * Lbit := by
      have hR : (p.R1 : ℝ) ≤ 2 * (Lbit : ℝ) := by linarith only [hR1_R_hi, h21, hLbit_lo]
      exact_mod_cast hR
    have hR3_def : p.R3 = 135 * p.R1 := rfl
    clear * - hR3_def hR1_le; omega
  have hEncW : (convParamsEnc cp).length + (convParamsEnc cpNear).length + 200 ≤ W := by
    have hPJ1 : cpP cp ≤ cpJ cp := by
      dsimp only [cp, thm2OuterConvParams, cpP, cpJ, cpS]
      set P := if p.B2 * p.W3 = 0 then 1 else max 1 (2 * p.L1 / (p.B2 * p.W3))
      have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
      have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      clear * - h1 h2; omega
    have hPJ2 : cpP cpNear ≤ cpJ cpNear := by
      dsimp only [cpNear, thm2NearConvParams, cpP, cpJ, cpS]
      set P := thm2NearP p
      have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
      have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      clear * - h1 h2; omega
    have hc1 := thm2_convParamsEnc_le p cp (by omega) hW1_le_n hQ_le_n hW2_le_n hB2_pos hR4_pos
      hB2R4_le_N1 hN1_le_2Lbit hR2_le_b hR3_le_b hB1_eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPJ1 hJ_le
    have hc2 := thm2_convParamsEnc_le p cpNear (by omega) hW1_le_n hQ_le_n hW2_le_n hB2_pos hR4_pos
      hB2R4_le_N1 hN1_le_2Lbit hR2_le_b hR3_le_b hB1_eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPJ2 hJn_le
    have hW_def : W = 600 * Lbit + 120 * p.B2 * p.R4 + 4000 := rfl
    clear * - hc1 hc2 hW_def; omega
  have hWsW : thm2WorkWs p ≤ W := by
    have hW1_l : (natEnc p.W1).length ≤ Lbit := le_trans (natEnc_length_mono hW1_le_n) (by dsimp only [Lbit, thm2ConvBitN]; omega)
    have hR2_l : (natEnc p.R2).length ≤ Lbit + 4 := by
      have : p.R2 < 2 ^ (Lbit + 4) := lt_of_le_of_lt hR2_le_b (by have := Nat.lt_two_pow_self (n := Lbit + 4); omega)
      rw [natEnc_length, Nat.size_le]; exact this
    have hPf2_l : (natEnc p.irredF2).length ≤ Lbit + 8 := by
      have hir : p.irredF2 < 2 ^ (p.R2 + 1) := (computeSieveParams_irredF2_spec N).2.1
      rw [natEnc_length, Nat.size_le]; exact lt_of_lt_of_le hir (Nat.pow_le_pow_right (by decide) (by clear * - hR2_le_b; omega))
    have hB1_l : (natEnc p.B1).length ≤ 2 * Lbit + 8 := by
      have h1 : p.B1 ≤ 800 * (Lbit + 2) * Lbit := by
        rw [hB1_eq]
        have hmul : 2 * p.R2 * p.R3 ≤ 2 * (Lbit + 2) * (400 * Lbit) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hR2_le_b) hR3_le_b
        linarith only [hmul]
      have hLbit8 : 8 ≤ Lbit := by
        have h100 : 100 < p.n := by omega
        have hsz : 7 ≤ (natEnc p.n).length := by
          rw [natEnc_length]; by_contra hlt; push Not at hlt
          have : p.n < 2 ^ 6 := lt_of_lt_of_le (Nat.lt_size_self p.n) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        dsimp only [Lbit, thm2ConvBitN]; omega
      have hpow_bit := sq_le_two_pow_of_ge_8 hLbit8
      have h2 : 800 * (Lbit + 2) * Lbit < 2 ^ (2 * Lbit + 8) := by
        have h4 : 2 ^ (2 * Lbit + 8) = 256 * 2 ^ Lbit * 2 ^ Lbit := by rw [pow_add, two_mul, pow_add]; ring
        have hlt : Lbit < 2 ^ Lbit := Nat.lt_two_pow_self
        have hsq : Lbit * Lbit ≤ 2 ^ Lbit * 2 ^ Lbit := Nat.mul_le_mul hlt.le hlt.le
        nlinarith only [h4, hlt, hsq, hpow_bit, hLbit8]
      rw [natEnc_length, Nat.size_le]; clear * - h1 h2; omega
    have hWs_def : thm2WorkWs p = (natEnc p.W1).length + (natEnc p.B1).length + (natEnc p.R2).length + (natEnc p.irredF2).length + 4 := rfl
    have hW_def : W = 600 * Lbit + 120 * p.B2 * p.R4 + 4000 := rfl
    clear * - hW1_l hR2_l hPf2_l hB1_l hWs_def hW_def; omega
  exact ⟨by omega, hn_bd.1, by omega, hW1_pos, hW2_ge2, hW3_pos, hQ_pos, hR1_pos, hR2_ge2,
    hR3_pos, hR4_pos, hB1_pos, hB2_pos, hL1_ge2, hQW1, hB1_eq, hn_eq, hW2_le_n,
    hT_gt.1, hT_gt.2, h2Δ_lt_W2, hn0_spec.1, hn0_spec.2.1, hn0_spec.2.2, h2B2W3_L1,
    h2e_le_n, hL2_le_2L1, h2eL2_le, hJ_le, hJn_le, hEncW, hBigW, hWsW, hB2R4_le_N1, hN1_le_2Lbit⟩

end PrimeFinTM2.TM2.Main
