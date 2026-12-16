/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Singularity.Flows.Proof.Wound.GenericPoint

/-!
# Generic points with coefficients in a larger field

This file is the first part of item D3-a of the split of item F33 of the plan for the proof of Statement F (issue #1434): finite orbits of wound stabilisers over a field with a finite `p`-basis. It adds the following facts to the generic points of `Proof/Wound/GenericPoint.lean`.

* A generic point can be chosen where a polynomial that vanishes nowhere on the family does not vanish (`Singularity.Wound.exists_generic_point_ne`). The proof adjoins one coordinate, the inverse of the value of that polynomial.
* A polynomial over an extension field `K₁` of `κ` is a finite sum `∑ b_β Q_β` with `b_β ∈ K₁` linearly independent over `κ` and `Q_β` polynomials over `κ` (`Singularity.Wound.exists_sum_C_mul_map`).
* So a polynomial identity over `K₁` that holds on a family of points over `κ` holds at every point of a `K₁`-algebra at which the identities over `κ` of the family hold (`Singularity.Wound.aeval_eq_zero_of_forall`).
* The same holds for identities in the values `a(s) / μ(s)` of rational functions with a denominator `μ` that does not vanish (`Singularity.Wound.aeval_div_eq_zero_of_forall`). The proof clears the denominator in the localization away from `μ`.

The file also records the ring map between Hahn series given by a ring map of coefficients (`Singularity.Wound.hahnMap`), which carries the generic point to Hahn series over `K₁`, and the coefficients of `∑ b_β v_β` for Hahn series `v_β` over `κ` (`Singularity.Wound.coeff_sum_C_mul_hahnMap`): if the `b_β` are linearly independent over `κ`, such a sum vanishes, or has a vanishing coefficient, only if every `v_β` does.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section GenericPointNe

variable {κ : Type*} [Field κ] {σ : Type*} [Finite σ]

/-- **Generic points avoiding a hypersurface.** In the setting of `exists_generic_point`, if the
polynomial `f₀` vanishes at no point of `S`, the generic point can be chosen with `f₀(z) ≠ 0`. -/
theorem exists_generic_point_ne {M : Type*} [Field M] [IsAlgClosed M] [Algebra κ M] {t : M}
    (ht : Transcendental κ t) {S : Set (σ → κ)} {i₀ : σ}
    (hS : ((fun s => s i₀) '' S).Infinite) (f₀ : MvPolynomial σ κ)
    (hf₀ : ∀ s ∈ S, eval s f₀ ≠ 0) :
    ∃ z : σ → M, z i₀ = t ∧ aeval z f₀ ≠ 0 ∧
      ∀ f : MvPolynomial σ κ, (∀ s ∈ S, eval s f = 0) → aeval z f = 0 := by
  -- Adjoin the coordinate `1 / f₀(s)`.
  let ext : (σ → κ) → Option σ → κ := fun s o => o.elim (eval s f₀)⁻¹ s
  have hext : ∀ s, ext s ∘ some = s := fun _ => rfl
  have hS' : ((fun s => s (some i₀)) '' (ext '' S)).Infinite := by
    rw [Set.image_image]
    exact hS
  obtain ⟨z', hz't, hz'⟩ := exists_generic_point (M := M) ht hS'
  have hvan : ∀ f : MvPolynomial σ κ, (∀ s ∈ S, eval s f = 0) → aeval (z' ∘ some) f = 0 := by
    intro f hf
    rw [← aeval_rename]
    refine hz' _ ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [eval_rename, hext]
    exact hf s hs
  refine ⟨z' ∘ some, hz't, fun h0 => ?_, hvan⟩
  have h1 := hz' (rename some f₀ * X none - 1) (by
    rintro _ ⟨s, hs, rfl⟩
    rw [map_sub, map_mul, eval_rename, hext, eval_X, map_one]
    exact sub_eq_zero.2 (mul_inv_cancel₀ (hf₀ s hs)))
  rw [map_sub, map_mul, aeval_rename, h0, zero_mul, map_one, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

end GenericPointNe

section Decomposition

variable {κ K₁ : Type*} [Field κ] [Field K₁] [Algebra κ K₁] {σ : Type*}

/-- A polynomial over `K₁` is `∑ b_β Q_β` with `b_β ∈ K₁` linearly independent over `κ` and `Q_β`
polynomials over `κ`. -/
theorem exists_sum_C_mul_map (P : MvPolynomial σ K₁) :
    ∃ (r : ℕ) (b : Fin r → K₁) (Q : Fin r → MvPolynomial σ κ), LinearIndependent κ b ∧
      P = ∑ β, C (b β) * map (algebraMap κ K₁) (Q β) := by
  classical
  set W := Submodule.span κ (P.coeffs : Set K₁)
  have hmem : ∀ ν ∈ P.support, P.coeff ν ∈ W := fun ν hν =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hν))
  let B := Module.finBasis κ W
  refine ⟨Module.finrank κ W, fun β => (B β : K₁),
    fun β => ∑ ν ∈ P.support.attach, monomial ν.1 (B.repr ⟨P.coeff ν.1, hmem _ ν.2⟩ β),
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  ext ν
  simp only [coeff_sum, coeff_C_mul, coeff_map, map_sum, coeff_monomial]
  by_cases hν : ν ∈ P.support
  · have : ∀ β : Fin (Module.finrank κ W), (∑ x ∈ P.support.attach,
        algebraMap κ K₁ (if x.1 = ν then B.repr ⟨P.coeff x.1, hmem _ x.2⟩ β else 0)) =
        algebraMap κ K₁ (B.repr ⟨P.coeff ν, hmem _ hν⟩ β) := by
      intro β
      rw [Finset.sum_eq_single ⟨ν, hν⟩]
      · simp
      · rintro ⟨x, hx⟩ - hne
        have hxν : x ≠ ν := fun h => hne (Subtype.ext h)
        simp [hxν]
      · exact fun h => absurd (Finset.mem_attach _ _) h
    simp only [this]
    have hrepr := B.sum_repr ⟨P.coeff ν, hmem _ hν⟩
    have := congrArg W.subtype hrepr
    rw [map_sum] at this
    simp only [map_smul, Submodule.subtype_apply, Algebra.smul_def] at this
    exact this.symm.trans (Finset.sum_congr rfl fun β _ => mul_comm _ _)
  · rw [notMem_support_iff.1 hν]
    refine (Finset.sum_eq_zero fun β _ => ?_).symm
    rw [Finset.sum_eq_zero, mul_zero]
    rintro ⟨x, hx⟩ -
    have hxν : x ≠ ν := by
      rintro rfl
      exact hν hx
    simp [hxν]

/-- **Transfer of identities to a larger field of coefficients.** Let `S` be a set of points over
`κ` and `y` a point of a `K₁`-algebra `R` at which every polynomial over `κ` vanishing on `S`
vanishes. Then every polynomial over `K₁` vanishing on `S` vanishes at `y`. -/
theorem aeval_eq_zero_of_forall {R : Type*} [CommRing R] [Algebra κ R] [Algebra K₁ R]
    [IsScalarTower κ K₁ R] {S : Set (σ → κ)} {y : σ → R}
    (hy : ∀ f : MvPolynomial σ κ, (∀ s ∈ S, eval s f = 0) → aeval y f = 0)
    (P : MvPolynomial σ K₁) (hP : ∀ s ∈ S, aeval (fun i => algebraMap κ K₁ (s i)) P = 0) :
    aeval y P = 0 := by
  obtain ⟨r, b, Q, hb, rfl⟩ := exists_sum_C_mul_map (κ := κ) P
  have hQ : ∀ β, ∀ s ∈ S, eval s (Q β) = 0 := by
    intro β s hs
    have h := hP s hs
    simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self,
      RingHom.id_apply] at h
    have h' : ∑ β, eval s (Q β) • b β = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Algebra.smul_def, mul_comm, ← Function.comp_def (algebraMap κ K₁) s,
        aeval_algebraMap_apply]
      rfl
    exact Fintype.linearIndependent_iff.1 hb _ h' β
  simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap, hy _ (hQ _), mul_zero,
    Finset.sum_const_zero]

end Decomposition

section Division

variable {κ K₁ : Type*} [Field κ] [Field K₁] [Algebra κ K₁] {τ σ : Type*}

/-- The map sending the variable `j` of `σ` to `a_j / μ` and the variable `i` of `τ` to `X_i`,
with values in the localization of the polynomial ring away from `μ`. -/
noncomputable def divMap (μ : MvPolynomial τ K₁) (a : σ → MvPolynomial τ K₁) :
    MvPolynomial (σ ⊕ τ) K₁ →ₐ[K₁] Localization.Away μ :=
  aeval (Sum.elim
    (fun j => algebraMap (MvPolynomial τ K₁) (Localization.Away μ) (a j) *
      IsLocalization.Away.invSelf μ)
    fun i => algebraMap (MvPolynomial τ K₁) (Localization.Away μ) (X i))

/-- Evaluating `divMap μ a P` at a point `w` with `μ(w) ≠ 0` is evaluating `P` at
`(a(w) / μ(w), w)`, multiplied by a power of `μ(w)` after clearing denominators. -/
theorem aeval_eq_mul_of_divMap {F : Type*} [Field F] [Algebra K₁ F] {μ : MvPolynomial τ K₁}
    {a : σ → MvPolynomial τ K₁} (w : τ → F) (hw : aeval w μ ≠ 0) {P : MvPolynomial (σ ⊕ τ) K₁}
    {n : ℕ} {Q : MvPolynomial τ K₁}
    (hQ : divMap μ a P * algebraMap _ (Localization.Away μ) μ ^ n = algebraMap _ _ Q) :
    aeval w Q = aeval (Sum.elim (fun j => aeval w (a j) / aeval w μ) w) P * aeval w μ ^ n := by
  set g : MvPolynomial τ K₁ →+* F := (aeval w : MvPolynomial τ K₁ →ₐ[K₁] F).toRingHom
  have hg : IsUnit (g μ) := Ne.isUnit hw
  set ℓ := IsLocalization.Away.lift (S := Localization.Away μ) μ hg
  have hℓ : ∀ q, ℓ (algebraMap (MvPolynomial τ K₁) (Localization.Away μ) q) = aeval w q :=
    fun q => IsLocalization.Away.lift_eq μ hg q
  have hinv : ℓ (IsLocalization.Away.invSelf μ) = (aeval w μ)⁻¹ := by
    have h := congrArg ℓ (IsLocalization.Away.mul_invSelf (S := Localization.Away μ) μ)
    rw [map_mul, map_one, hℓ] at h
    exact eq_inv_of_mul_eq_one_right h
  have hcomp : ℓ.comp (divMap μ a : MvPolynomial (σ ⊕ τ) K₁ →+* Localization.Away μ) =
      (aeval (Sum.elim (fun j => aeval w (a j) / aeval w μ) w) :
        MvPolynomial (σ ⊕ τ) K₁ →ₐ[K₁] F) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · have h1 := (divMap μ a).commutes r
      rw [MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K₁ (MvPolynomial τ K₁)
        (Localization.Away μ), MvPolynomial.algebraMap_eq] at h1
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, aeval_C]
      rw [h1, hℓ, aeval_C]
    · rcases i with j | i
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, divMap, aeval_X, Sum.elim_inl,
          map_mul, hinv]
        rw [hℓ, div_eq_mul_inv]
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, divMap, aeval_X, Sum.elim_inr]
        rw [hℓ, aeval_X]
  have hP := DFunLike.congr_fun hcomp P
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom] at hP
  have h := congrArg ℓ hQ
  rw [map_mul, map_pow, hℓ, hℓ, hP] at h
  exact h.symm

/-- **Transfer of identities through a division.** Let `S` be a set of points over `κ` and `y` a
point of a field `R` over `K₁` at which every polynomial over `κ` vanishing on `S` vanishes. Let
`μ` and `a_j` be polynomials over `K₁` with `μ` nonzero on `S` and at `y`. If a polynomial `P`
over `K₁` vanishes at `(a(s) / μ(s), s)` for every `s ∈ S`, then it vanishes at
`(a(y) / μ(y), y)`. -/
theorem aeval_div_eq_zero_of_forall {R : Type*} [Field R] [Algebra κ R] [Algebra K₁ R]
    [IsScalarTower κ K₁ R] {S : Set (τ → κ)} {y : τ → R}
    (hy : ∀ f : MvPolynomial τ κ, (∀ s ∈ S, eval s f = 0) → aeval y f = 0)
    {μ : MvPolynomial τ K₁} {a : σ → MvPolynomial τ K₁}
    (hμ : ∀ s ∈ S, aeval (fun i => algebraMap κ K₁ (s i)) μ ≠ 0) (hμy : aeval y μ ≠ 0)
    (P : MvPolynomial (σ ⊕ τ) K₁)
    (hP : ∀ s ∈ S, aeval (Sum.elim (fun j => aeval (fun i => algebraMap κ K₁ (s i)) (a j) /
      aeval (fun i => algebraMap κ K₁ (s i)) μ) fun i => algebraMap κ K₁ (s i)) P = 0) :
    aeval (Sum.elim (fun j => aeval y (a j) / aeval y μ) y) P = 0 := by
  obtain ⟨n, Q, hQ⟩ := IsLocalization.Away.surj (S := Localization.Away μ) μ (divMap μ a P)
  have hQS : ∀ s ∈ S, aeval (fun i => algebraMap κ K₁ (s i)) Q = 0 := fun s hs => by
    rw [aeval_eq_mul_of_divMap _ (hμ s hs) hQ, hP s hs, zero_mul]
  have hQy := aeval_eq_zero_of_forall hy Q hQS
  rw [aeval_eq_mul_of_divMap y hμy hQ] at hQy
  exact (mul_eq_zero.1 hQy).resolve_right (pow_ne_zero _ hμy)

end Division

section HahnMap

variable {Γ : Type*} [PartialOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  {R S : Type*} [CommRing R] [CommRing S]

/-- The ring map between Hahn series given by a ring map of the coefficients. -/
noncomputable def hahnMap (f : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (f : R →*₀ S)
  map_mul' _ _ := HahnSeries.map_mul (f : R →ₙ+* S)
  map_zero' := HahnSeries.map_zero (f : ZeroHom R S)
  map_add' _ _ := HahnSeries.map_add (f : R →+ S)

theorem coeff_hahnMap (f : R →+* S) (x : HahnSeries Γ R) (g : Γ) :
    (hahnMap f x).coeff g = f (x.coeff g) :=
  rfl

theorem hahnMap_C (f : R →+* S) (r : R) :
    hahnMap (Γ := Γ) f (HahnSeries.C r) = HahnSeries.C (f r) :=
  HahnSeries.map_C r f

end HahnMap

section Coefficients

variable {Γ : Type*} [PartialOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  {κ K₁ : Type*} [Field κ] [Field K₁] [Algebra κ K₁] {ι : Type*} [Fintype ι]

/-- The coefficients of `∑ b_β v_β`, with `b_β ∈ K₁` and `v_β` Hahn series over `κ`. -/
theorem coeff_sum_C_mul_hahnMap (b : ι → K₁) (v : ι → HahnSeries Γ κ) (g : Γ) :
    (∑ β, HahnSeries.C (b β) * hahnMap (algebraMap κ K₁) (v β)).coeff g =
      ∑ β, (v β).coeff g • b β := by
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_hahnMap, smul_eq_mul,
    Algebra.smul_def, mul_comm]

/-- If the `b_β` are linearly independent over `κ`, a coefficient of `∑ b_β v_β` vanishes only
if that coefficient of every `v_β` vanishes. -/
theorem coeff_eq_zero_of_coeff_sum_C_mul_hahnMap {b : ι → K₁} (hb : LinearIndependent κ b)
    {v : ι → HahnSeries Γ κ} {g : Γ}
    (h : (∑ β, HahnSeries.C (b β) * hahnMap (algebraMap κ K₁) (v β)).coeff g = 0) (β : ι) :
    (v β).coeff g = 0 := by
  rw [coeff_sum_C_mul_hahnMap] at h
  exact Fintype.linearIndependent_iff.1 hb _ h β

/-- If the `b_β` are linearly independent over `κ` and some `v_β` is nonzero, then
`∑ b_β v_β ≠ 0`. -/
theorem sum_C_mul_hahnMap_ne_zero {b : ι → K₁} (hb : LinearIndependent κ b)
    {v : ι → HahnSeries Γ κ} {β : ι} (hv : v β ≠ 0) :
    ∑ β, HahnSeries.C (b β) * hahnMap (algebraMap κ K₁) (v β) ≠ 0 := by
  intro h
  refine hv (HahnSeries.ext (funext fun g => ?_))
  exact coeff_eq_zero_of_coeff_sum_C_mul_hahnMap hb (by rw [h, HahnSeries.coeff_zero]) β

end Coefficients

end Wound

end Singularity
