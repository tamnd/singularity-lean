/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.KernelSplitNorm

/-!
# Powers lift through the split substitution of a kernel chart

Let `P` have exponential characteristic `p` and write `q = p^N`. The `q`-th power of a series is
its expansion by `q` with every coefficient raised to the power `q`. So the coefficient of `f^q`
at `q • u` is the `q`-th power of the coefficient of `f` at `u`, and the coefficient vanishes at
any exponent with an entry not divisible by `q`.

Two consequences follow for a kernel chart `c` of level `N` along `i` of a Taylor map `T`.

* Every `q`-th power `a^q` is killed along `i` up to `q`, since `T(a^q) = T(a)^q` and the exponent
  `n • e_i` with `0 < n < q` has an entry not divisible by `q`.
* For a bounded series `f` in `n ≥ j` variables, `f^q` is the split substitution of a bounded
  series `g`. The frame coefficient of `f^q` at `q • I` is `f_I^q`, which is killed along `i`, so
  the kernel chart writes it as `b_I(c)` with `b_I` bounded and of sup norm at most `|f|^q`.
  Put `g_I = b_I`. The frame coefficients of `f^q` and of `g(C_q)` then agree at the multiples of
  `q`, and both vanish elsewhere.

This is item F36 (Vis) of the plan for Statement F (issue #1434), step 3 of the model from a
kernel chart.

## Main results

* `Singularity.Model.isKilledAlong_pow_char_pow`: a `q`-th power is killed along every direction.
* `Singularity.Model.frameCoeff_pow_char_pow_nsmul` and
  `Singularity.Model.frameCoeff_pow_char_pow_of_ne`: the frame coefficients of `f^q`.
* `Singularity.Model.IsKernelChart.exists_pow_eq_subst_kernelSplitSubst`: `f^q = g(C_q)` with `g`
  bounded.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull

section Coeff

variable {R σ : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

/-- The coefficient of a `p^N`-th power at a multiple of `p^N`. -/
theorem mvCoeff_nsmul_pow_expChar_pow (f : MvPowerSeries σ R) (N : ℕ) (u : σ →₀ ℕ) :
    coeff (p ^ N • u) (f ^ p ^ N) = coeff u f ^ p ^ N := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p) f N, coeff_map, coeff_expand_smul,
    iterateFrobenius_def]

/-- The coefficient of a `p^N`-th power vanishes at an exponent with an entry not divisible by
`p^N`. -/
theorem mvCoeff_pow_expChar_pow_of_not_dvd (f : MvPowerSeries σ R) (N : ℕ) {u : σ →₀ ℕ}
    {l : σ} (h : ¬ p ^ N ∣ u l) : coeff u (f ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p) f N, coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

end Coeff

/-- An exponent that is not a multiple of `k` has an entry not divisible by `k`. -/
private theorem exists_not_dvd_of_forall_nsmul_ne {α : Type*} {k : ℕ} {d : α →₀ ℕ}
    (h : ∀ d' : α →₀ ℕ, k • d' ≠ d) : ∃ a, ¬ k ∣ d a := by
  by_contra hd
  push Not at hd
  refine h (d.mapRange (· / k) (Nat.zero_div k)) ?_
  ext a
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact Nat.mul_div_cancel' (hd a)

section Frame

variable {P : Type*} [Field P] (p : ℕ) [ExpChar P p] {n j : ℕ} (hj : j ≤ n)

/-- A `p^N`-th power is killed along every direction up to `p^N`. -/
theorem isKilledAlong_pow_char_pow
    (T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P))
    (i : Fin j) (N : ℕ) (a : MvPowerSeries (Fin j) P) : IsKilledAlong T i (p ^ N) (a ^ p ^ N) := by
  intro m hm hmq
  have : ExpChar (MvPowerSeries (Fin j) P) p :=
    expChar_of_injective_ringHom (f := (C : P →+* MvPowerSeries (Fin j) P)) C_injective p
  rw [map_pow]
  refine mvCoeff_pow_expChar_pow_of_not_dvd p _ N (l := i) ?_
  rw [Finsupp.single_eq_same]
  exact fun h => absurd (Nat.le_of_dvd hm h) (not_le.2 hmq)

private theorem frameExp_nsmul (k : ℕ) (J : Fin j →₀ ℕ) (I : FibreIndex n j →₀ ℕ) :
    frameExp hj (k • J) (k • I) = k • frameExp hj J I := by
  rw [frameExp, frameExp, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, smul_add]

/-- The frame coefficient of `f^(p^N)` at `p^N • I` is the `p^N`-th power of the one at `I`. -/
theorem frameCoeff_pow_char_pow_nsmul (f : MvPowerSeries (Fin n) P) (N : ℕ)
    (I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (f ^ p ^ N) (p ^ N • I) = frameCoeff hj f I ^ p ^ N := by
  classical
  ext J
  rw [coeff_frameCoeff_eq]
  by_cases hJ : ∃ J', p ^ N • J' = J
  · obtain ⟨J', rfl⟩ := hJ
    rw [frameExp_nsmul, mvCoeff_nsmul_pow_expChar_pow, mvCoeff_nsmul_pow_expChar_pow,
      coeff_frameCoeff_eq]
  · push Not at hJ
    obtain ⟨m, hm⟩ := exists_not_dvd_of_forall_nsmul_ne hJ
    rw [mvCoeff_pow_expChar_pow_of_not_dvd p _ N (u := frameExp hj J (p ^ N • I))
      (l := Fin.castLE hj m) (by rwa [frameExp_castLE]),
      mvCoeff_pow_expChar_pow_of_not_dvd p _ N hm]

/-- The frame coefficients of `f^(p^N)` off the multiples of `p^N` vanish. -/
theorem frameCoeff_pow_char_pow_of_ne (f : MvPowerSeries (Fin n) P) (N : ℕ)
    {I' : FibreIndex n j →₀ ℕ} (hI' : ∀ I, p ^ N • I ≠ I') :
    frameCoeff hj (f ^ p ^ N) I' = 0 := by
  ext J
  rw [coeff_frameCoeff_eq, map_zero]
  obtain ⟨s, hs⟩ := exists_not_dvd_of_forall_nsmul_ne hI'
  exact mvCoeff_pow_expChar_pow_of_not_dvd p f N (l := s.1) (by rwa [frameExp_val])

end Frame

section Chart

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [ExpChar P p] {n j : ℕ}
  (hj : j ≤ n) {β : Fin j → MvPowerSeries (Fin j) P}
  {T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P)}
  {i : Fin j} {N : ℕ} {c : Fin j → MvPowerSeries (Fin j) P}

/-- **Powers lift.** For a kernel chart `c` of level `N`, the `p^N`-th power of a bounded series in
`n` variables is the split substitution of a bounded series. -/
theorem IsKernelChart.exists_pow_eq_subst_kernelSplitSubst (hK : IsKernelChart w p β T i N c)
    {f : MvPowerSeries (Fin n) P} (hf : IsUnitBounded w f) :
    ∃ g, IsUnitBounded w g ∧ f ^ p ^ N = subst (kernelSplitSubst hj c (p ^ N)) g := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N (expChar_ne_zero P p)
  have hb : ∀ I, IsUnitBounded w (frameCoeff hj f I ^ p ^ N) ∧
      unitNorm w (frameCoeff hj f I ^ p ^ N) ≤ unitNorm w f ^ p ^ N := fun I => by
    obtain ⟨h1, h2⟩ := isUnitBounded_frameCoeff hj hf I
    obtain ⟨h3, h4⟩ := h1.unitNorm_pow (p ^ N)
    refine ⟨h3, ?_⟩
    rw [h4]
    exact pow_le_pow_left₀ (unitNorm_nonneg _) h2 _
  choose b hb1 hb2 using fun I =>
    (hK.killed_iff _ (hb I).1).1 (isKilledAlong_pow_char_pow p T i N (frameCoeff hj f I))
  let g : MvPowerSeries (Fin n) P := fun t => coeff (baseExp hj t) (b (fibreExp hj t))
  have hg : ∀ I, frameCoeff hj g I = b I := fun I => by
    ext J
    rw [coeff_frameCoeff_eq]
    change coeff (baseExp hj (frameExp hj J I)) (b (fibreExp hj (frameExp hj J I))) = _
    rw [baseExp_frameExp, fibreExp_frameExp]
  have hgb : IsUnitBounded w g := isUnitBounded_of_forall (M := unitNorm w f ^ p ^ N) fun t => by
    rw [← frameExp_baseExp_fibreExp hj t, ← coeff_frameCoeff_eq, hg]
    refine ((hb1 _).coeff_le _).trans ?_
    rw [← hK.unitNorm_subst _ (hb1 _), ← hb2]
    exact (hb _).2
  refine ⟨g, hgb, ?_⟩
  ext u
  rw [← frameExp_baseExp_fibreExp hj u, ← coeff_frameCoeff_eq, ← coeff_frameCoeff_eq]
  congr 1
  by_cases hI : ∃ I, p ^ N • I = fibreExp hj u
  · obtain ⟨I, hI⟩ := hI
    rw [← hI, frameCoeff_pow_char_pow_nsmul,
      frameCoeff_subst_kernelSplitSubst_nsmul hj hK.constantCoeff_eq hq, hg, hb2]
  · push Not at hI
    rw [frameCoeff_pow_char_pow_of_ne p hj f N hI,
      frameCoeff_subst_kernelSplitSubst_of_ne hj hK.constantCoeff_eq hq _ hI]

end Chart

end Model

end Singularity
