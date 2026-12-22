/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.TowerFibre

/-!
# The split substitution of a kernel chart

Let `c` be `j` series in the `j` base variables and `q` a positive integer. The split
substitution `kernelSplitSubst hj c q` of the series in `n ≥ j` variables sends a base variable
`X_m` to `c_m`, read in all `n` variables, and a fibre variable `X_l` to `X_l^q`. This file
computes the frame coefficients of a substitution by it: the coefficient at the fibre exponent
`q • I` is `c` substituted into the coefficient at `I`, and the coefficients at fibre exponents
that are not multiples of `q` vanish. This is item F36 (Vis) of the plan for Statement F
(issue #1434), step 2 of the model from a kernel chart.

## Main results

* `Singularity.Model.kernelSplitSubst`: the split substitution.
* `Singularity.Model.frameCoeff_subst_kernelSplitSubst_nsmul`: the frame coefficient at `q • I`.
* `Singularity.Model.frameCoeff_subst_kernelSplitSubst_of_ne`: the frame coefficients off the
  multiples of `q`.
* `Singularity.Model.subst_kernelSplitSubst_extendVars`: on a series in the base variables the
  split substitution is the substitution of `c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Split

variable {P : Type*} [Field P] {n j : ℕ} (hj : j ≤ n)

/-- Multiplying by a series in the base variables multiplies every frame coefficient by it. -/
theorem frameCoeff_extendVars_mul (g : MvPowerSeries (Fin j) P) (f : MvPowerSeries (Fin n) P)
    (I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (extendVars hj g * f) I = g * frameCoeff hj f I := by
  classical
  rw [frameCoeff_mul, Finset.sum_eq_single ((0 : FibreIndex n j →₀ ℕ), I)]
  · rw [frameCoeff_extendVars, ite_eq_left rfl]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = I := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by rw [← hab', zero_add])
    rw [frameCoeff_extendVars, ite_eq_right ha, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

/-- The frame coefficients of a monomial in the fibre variables. -/
theorem frameCoeff_monomial_frameExp (K I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (monomial (frameExp hj 0 K) (1 : P)) I = if I = K then 1 else 0 := by
  classical
  have hJ : ∀ J : Fin j →₀ ℕ, frameExp hj J I = frameExp hj 0 K ↔ J = 0 ∧ I = K := fun J => by
    constructor
    · intro h
      exact ⟨by rw [← baseExp_frameExp hj J I, h, baseExp_frameExp],
        by rw [← fibreExp_frameExp hj J I, h, fibreExp_frameExp]⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  ext J
  rw [coeff_frameCoeff_eq, coeff_monomial]
  by_cases hIK : I = K
  · subst hIK
    rw [ite_eq_left (rfl : I = I), coeff_one]
    simp only [(hJ J).trans (and_iff_left rfl)]
  · simp [hJ, hIK]

private theorem baseExp_zero' : baseExp hj (0 : Fin n →₀ ℕ) = 0 := by ext; rfl

private theorem fibreExp_zero' : fibreExp hj (0 : Fin n →₀ ℕ) = 0 := by ext; rfl

private theorem frameExp_zero_zero :
    frameExp hj (0 : Fin j →₀ ℕ) (0 : FibreIndex n j →₀ ℕ) = 0 := by
  simp [frameExp]

private theorem frameExp_zero_add (K K' : FibreIndex n j →₀ ℕ) :
    frameExp hj 0 (K + K') = frameExp hj 0 K + frameExp hj 0 K' := by
  simpa using frameExp_add hj 0 0 K K'

private theorem frameExp_zero_single (s : FibreIndex n j) (b : ℕ) :
    frameExp hj 0 (Finsupp.single s b) = Finsupp.single s.1 b := by
  rw [frameExp, Finsupp.mapDomain_zero, zero_add, Finsupp.mapDomain_single]

private theorem baseExp_single_castLE (m : Fin j) (b : ℕ) :
    baseExp hj (Finsupp.single (Fin.castLE hj m) b) = Finsupp.single m b := by
  classical
  ext m'
  change Finsupp.single (Fin.castLE hj m) b (Fin.castLE hj m') = Finsupp.single m b m'
  simp only [Finsupp.single_apply, (Fin.castLE_injective hj).eq_iff]

private theorem fibreExp_single_castLE (m : Fin j) (b : ℕ) :
    fibreExp hj (Finsupp.single (Fin.castLE hj m) b) = 0 := by
  classical
  ext s
  change Finsupp.single (Fin.castLE hj m) b s.1 = 0
  rw [Finsupp.single_apply, ite_eq_right]
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castLE] at h'
  exact absurd s.2 (by omega)

private theorem baseExp_single_fibre (s : FibreIndex n j) (b : ℕ) :
    baseExp hj (Finsupp.single s.1 b) = 0 := by
  classical
  ext m
  change Finsupp.single s.1 b (Fin.castLE hj m) = 0
  rw [Finsupp.single_apply, ite_eq_right]
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castLE] at h'
  exact absurd s.2 (by omega)

private theorem fibreExp_single_fibre (s : FibreIndex n j) (b : ℕ) :
    fibreExp hj (Finsupp.single s.1 b) = Finsupp.single s b := by
  classical
  ext s'
  change Finsupp.single s.1 b s'.1 = Finsupp.single s b s'
  rw [Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

private theorem extendVars_one : extendVars hj (1 : MvPowerSeries (Fin j) P) = 1 := by
  rw [extendVars_eq_rename, map_one]

private theorem extendVars_mul (f g : MvPowerSeries (Fin j) P) :
    extendVars hj (f * g) = extendVars hj f * extendVars hj g := by
  rw [extendVars_eq_rename, extendVars_eq_rename, extendVars_eq_rename, map_mul]

private theorem extendVars_pow (f : MvPowerSeries (Fin j) P) (b : ℕ) :
    extendVars hj (f ^ b) = extendVars hj f ^ b := by
  rw [extendVars_eq_rename, extendVars_eq_rename, map_pow]

/-- **The split substitution.** The base variable `X_m`, `m < j`, goes to the series `c_m` read in
all `n` variables, and the fibre variable `X_l`, `l ≥ j`, goes to `X_l^q`. -/
def kernelSplitSubst (c : Fin j → MvPowerSeries (Fin j) P) (q : ℕ) :
    Fin n → MvPowerSeries (Fin n) P := fun l =>
  if h : (l : ℕ) < j then extendVars hj (c ⟨l, h⟩) else X l ^ q

variable (c : Fin j → MvPowerSeries (Fin j) P) (q : ℕ)

theorem kernelSplitSubst_castLE (m : Fin j) :
    kernelSplitSubst hj c q (Fin.castLE hj m) = extendVars hj (c m) := by
  rw [kernelSplitSubst, dite_eq_left (by simp only [Fin.val_castLE]; exact m.2)]
  rfl

theorem kernelSplitSubst_fibre (s : FibreIndex n j) :
    kernelSplitSubst hj c q s.1 = X s.1 ^ q := by
  rw [kernelSplitSubst, dite_eq_right (not_lt.2 s.2)]

variable {c q}

theorem constantCoeff_kernelSplitSubst (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0)
    (l : Fin n) : constantCoeff (kernelSplitSubst hj c q l) = 0 := by
  unfold kernelSplitSubst
  split_ifs with h
  · have e := coeff_extendVars hj (c ⟨l, h⟩) 0
    rw [Finsupp.mapDomain_zero] at e
    rw [← coeff_zero_eq_constantCoeff_apply, e, coeff_zero_eq_constantCoeff_apply, hc]
  · rw [map_pow, constantCoeff_X, zero_pow hq]

theorem hasSubst_kernelSplitSubst (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0) :
    HasSubst (kernelSplitSubst hj c q) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_kernelSplitSubst hj hc hq)

/-- The split substitution of integral series is integral. -/
theorem valuation_coeff_kernelSplitSubst_le {w : Valuation P ℝ≥0}
    (hc : ∀ m u, w (coeff u (c m)) ≤ 1) (l : Fin n) (u : Fin n →₀ ℕ) :
    w (coeff u (kernelSplitSubst hj c q l)) ≤ 1 := by
  classical
  unfold kernelSplitSubst
  split_ifs with h
  · rw [← frameExp_baseExp_fibreExp hj u, ← coeff_frameCoeff_eq, frameCoeff_extendVars]
    split_ifs
    · exact hc _ _
    · simp
  · rw [X_pow_eq, coeff_monomial]
    split_ifs <;> simp

/-- The monomial `X^d` after the split substitution: the base part of `d` goes to a power product
of the `c_m`, and the fibre part is multiplied by `q`. -/
theorem prod_pow_kernelSplitSubst (d : Fin n →₀ ℕ) :
    (d.prod fun l e => kernelSplitSubst hj c q l ^ e) =
      extendVars hj ((baseExp hj d).prod fun m e => c m ^ e) *
        monomial (frameExp hj 0 (q • fibreExp hj d)) (1 : P) := by
  classical
  have hm : ∀ A B : Fin n →₀ ℕ, monomial (A + B) (1 : P) = monomial A 1 * monomial B 1 :=
    fun A B => by rw [monomial_mul_monomial, mul_one]
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.prod_zero_index, baseExp_zero', Finsupp.prod_zero_index, fibreExp_zero', smul_zero,
      frameExp_zero_zero, extendVars_one, monomial_zero_one, one_mul]
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hf, hg,
      baseExp_add, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      fibreExp_add, smul_add, frameExp_zero_add, hm, extendVars_mul]
    ring
  | single a b =>
    by_cases ha : (a : ℕ) < j
    · obtain ⟨m, rfl⟩ : ∃ m : Fin j, Fin.castLE hj m = a := ⟨⟨a, ha⟩, Fin.ext rfl⟩
      rw [baseExp_single_castLE, fibreExp_single_castLE, smul_zero, frameExp_zero_zero,
        monomial_zero_one, mul_one]
      simp only [Finsupp.prod_single_index, pow_zero, kernelSplitSubst_castLE, extendVars_pow]
    · obtain ⟨s, rfl⟩ : ∃ s : FibreIndex n j, s.1 = a := ⟨⟨a, not_lt.1 ha⟩, rfl⟩
      rw [baseExp_single_fibre, Finsupp.prod_zero_index, extendVars_one, one_mul,
        fibreExp_single_fibre, Finsupp.smul_single, smul_eq_mul, frameExp_zero_single]
      simp only [Finsupp.prod_single_index, pow_zero]
      rw [kernelSplitSubst_fibre, ← pow_mul, X_pow_eq]

/-- The coefficients of `X^d` after the split substitution, at an exponent split into its base
part `J` and fibre part `I`. -/
theorem coeff_frameExp_prod_pow_kernelSplitSubst (d : Fin n →₀ ℕ) (J : Fin j →₀ ℕ)
    (I : FibreIndex n j →₀ ℕ) :
    coeff (frameExp hj J I) (d.prod fun l e => kernelSplitSubst hj c q l ^ e) =
      if I = q • fibreExp hj d then coeff J ((baseExp hj d).prod fun m e => c m ^ e) else 0 := by
  rw [← coeff_frameCoeff_eq, prod_pow_kernelSplitSubst, frameCoeff_extendVars_mul,
    frameCoeff_monomial_frameExp]
  split_ifs <;> simp

private theorem finsum_eq_finsum_comp_of_support_subset_range {α β M : Type*} [AddCommMonoid M]
    (f : α → M) {g : β → α} (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ a, f a = ∑ᶠ b, f (g b) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

/-- **The frame coefficient at a multiple of `q`.** After the split substitution, the
coefficient at the fibre exponent `q • I` is `c` substituted into the coefficient at `I`. -/
theorem frameCoeff_subst_kernelSplitSubst_nsmul (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0)
    (g : MvPowerSeries (Fin n) P) (I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (subst (kernelSplitSubst hj c q) g) (q • I) = subst c (frameCoeff hj g I) := by
  classical
  have hs := hasSubst_kernelSplitSubst hj hc hq
  have hc' : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have hinj : Function.Injective fun J' : Fin j →₀ ℕ => frameExp hj J' I := fun J₁ J₂ h => by
    rw [← baseExp_frameExp hj J₁ I, ← baseExp_frameExp hj J₂ I]
    exact congrArg (baseExp hj) h
  ext J
  rw [coeff_frameCoeff_eq, coeff_subst hs, coeff_subst hc']
  have key : ∀ d : Fin n →₀ ℕ, coeff d g • coeff (frameExp hj J (q • I))
      (d.prod fun l e => kernelSplitSubst hj c q l ^ e) =
        if fibreExp hj d = I then
          coeff d g • coeff J ((baseExp hj d).prod fun m e => c m ^ e) else 0 := fun d => by
    rw [coeff_frameExp_prod_pow_kernelSplitSubst]
    by_cases h : fibreExp hj d = I
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (smul_right_injective _ hq h').symm), ite_eq_right h, smul_zero]
  rw [finsum_congr key, finsum_eq_finsum_comp_of_support_subset_range _ hinj]
  · refine finsum_congr fun J' => ?_
    rw [fibreExp_frameExp, ite_eq_left rfl, baseExp_frameExp, coeff_frameCoeff_eq]
  · intro d hd
    by_cases h : fibreExp hj d = I
    · exact ⟨baseExp hj d, by rw [← h]; exact frameExp_baseExp_fibreExp hj d⟩
    · exact absurd (ite_eq_right h) hd

/-- **The frame coefficients off the multiples of `q`** vanish after the split substitution. -/
theorem frameCoeff_subst_kernelSplitSubst_of_ne (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0)
    (g : MvPowerSeries (Fin n) P) {I' : FibreIndex n j →₀ ℕ} (hI' : ∀ I, q • I ≠ I') :
    frameCoeff hj (subst (kernelSplitSubst hj c q) g) I' = 0 := by
  classical
  ext J
  rw [coeff_frameCoeff_eq, coeff_subst (hasSubst_kernelSplitSubst hj hc hq), map_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [coeff_frameExp_prod_pow_kernelSplitSubst, ite_eq_right (fun h => hI' _ h.symm), smul_zero]

/-- On a series in the base variables, the split substitution is the substitution of `c`. -/
theorem subst_kernelSplitSubst_extendVars (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0)
    (f : MvPowerSeries (Fin j) P) :
    subst (kernelSplitSubst hj c q) (extendVars hj f) = extendVars hj (subst c f) := by
  rw [subst_extendVars hj (hasSubst_kernelSplitSubst hj hc hq),
    extendVars_subst hj (hasSubst_of_constantCoeff_zero hc)]
  congr 1
  funext m
  exact kernelSplitSubst_castLE hj c q m

/-- A fibre variable goes to its `q`-th power. -/
theorem subst_kernelSplitSubst_X_fibre (hc : ∀ m, constantCoeff (c m) = 0) (hq : q ≠ 0)
    (s : FibreIndex n j) :
    subst (kernelSplitSubst hj c q) (X s.1 : MvPowerSeries (Fin n) P) = X s.1 ^ q := by
  rw [subst_X (hasSubst_kernelSplitSubst hj hc hq), kernelSplitSubst_fibre]

end Split

end Model

end Singularity
