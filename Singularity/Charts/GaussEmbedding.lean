/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Singularity.Charts.GaussTuple
import Singularity.Charts.Large

/-!
# Isometric embeddings along Gauss tuples

The first step of the proof of Proposition 20.2.4(c) in Volume 10 of the handbook, which also serves Steps 2 and 3 of the proof of Theorem 5.2.5(b). Let `F` be a subfield of `Ω = κ((t^ℝ))`, `σ : F → Ω` an isometric embedding, `a` a Gauss tuple of radii `c` over `F` and `a'` a tuple that is Gauss of radii `c` over `σ(F)`, that is, `|P^σ(a')| = ‖P‖_c` for every polynomial `P` over `F`, where `P^σ` applies `σ` to the coefficients. Then `P(a) ↦ P^σ(a')` is an isometric embedding of `F[a]`, and it extends to an isometric embedding of the field `F(a)`.

## Main results

* `Charts.gaussNorm_eq_zero_iff`: the Gauss norm of radii `c > 0` vanishes only at `0`.
* `Charts.IsGaussTuple.algebraicIndependent`: a Gauss tuple of positive radii is algebraically independent.
* `Charts.exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent`: the same for any
  algebraically independent tuple `a` with `|P^σ(a')| = |P(a)|` for every polynomial `P`.
* `Charts.exists_isIsometricEmbedding_adjoinTuple`: the isometric embedding of `F(a)` with `F ↦ σ(F)` and `a ↦ a'`.

## The choices

The image `σ(F)` need not contain `k`, since `σ` need not fix `k`, so it is not a subfield in the sense of `Charts.IsGaussTuple`. The condition that `a'` is Gauss over `σ(F)` is therefore stated directly, as `|P^σ(a')| = ‖P‖_c` for `P` over `F`. When `σ` is the inclusion this is `Charts.IsGaussTuple F a' c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

/-- The Gauss norm `‖P‖_c` with all radii `c_i > 0` vanishes only for `P = 0`. -/
theorem gaussNorm_eq_zero_iff {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i) {P : MvPolynomial ι F} :
    gaussNorm P c = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, gaussNorm]⟩
  by_contra hP
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP
  have hle := Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) *
    d.prod fun i e => c i ^ e) (MvPolynomial.mem_support_iff.2 hd)
  change _ ≤ gaussNorm P c at hle
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h1 | h1
  · rw [Valuation.zero_iff] at h1
    exact hd (by exact_mod_cast h1)
  · rw [Finsupp.prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, hi⟩ := h1
    exact (pow_ne_zero _ (hc i).ne') hi

/-- A Gauss tuple of positive radii over `F` is algebraically independent over `F`: `|P(a)| = ‖P‖_c`, which is `0` only for `P = 0`. -/
theorem IsGaussTuple.algebraicIndependent {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (h : IsGaussTuple F a c) (hc : ∀ i, 0 < c i) : AlgebraicIndependent F a :=
  algebraicIndependent_iff.2 fun P hP => (gaussNorm_eq_zero_iff hc).1 <| by
    have := h P
    rw [hP, map_zero] at this
    exact this.symm

/-- **Isometric embeddings along algebraically independent tuples.** Let `σ : F → Ω` be an
embedding, which need not fix `k`, `a` a tuple algebraically independent over `F`, and `a'` a tuple
with `|P^σ(a')| = |P(a)|` for every polynomial `P` over `F`. Then there is an isometric embedding
`τ` of `F(a)` that extends `σ` and sends `a` to `a'`. -/
theorem exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent
    {σ : F →+* HahnSeries ℝ κ} {a a' : ι → HahnSeries ℝ κ} (hind : AlgebraicIndependent F a)
    (ha' : ∀ P : MvPolynomial ι F,
      absVal (MvPolynomial.eval₂ σ a' P) = absVal (MvPolynomial.aeval a P)) :
    ∃ τ : adjoinTuple F a →+* HahnSeries ℝ κ, IsIsometricEmbedding τ ∧
      (∀ f : F, τ ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩ = σ f) ∧
      ∀ i, τ ⟨a i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ = a' i := by
  set ψ : MvPolynomial ι F →+* HahnSeries ℝ κ := MvPolynomial.eval₂Hom σ a'
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun P hP =>
    algebraicIndependent_iff.1 hind P <| (Valuation.zero_iff _).1 <| by
      rw [← ha' P, show MvPolynomial.eval₂ σ a' P = ψ P from rfl, hP, map_zero]
  set Fa := IntermediateField.adjoin F (Set.range a)
  have hle : adjoinTuple F a ≤ Fa.restrictScalars k := by
    rw [adjoinTuple, ← IntermediateField.restrictScalars_adjoin]
  let R : Fa →ₐ[F] FractionRing (MvPolynomial ι F) := AlgebraicIndependent.reprField hind
  let L : FractionRing (MvPolynomial ι F) →+* HahnSeries ℝ κ :=
    IsFractionRing.lift (K := FractionRing (MvPolynomial ι F)) hψ
  have hτ₀ : ∀ z : Fa, absVal (L (R z)) = absVal (z : HahnSeries ℝ κ) := by
    intro z
    have hz := AlgebraicIndependent.lift_reprField hind z
    obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial ι F)) (R z)
    dsimp only at hPQ
    rw [← hz]
    change absVal (L (R z)) = absVal (IsFractionRing.lift _ (R z))
    rw [← hPQ, IsFractionRing.lift_mk',
      IsFractionRing.lift_mk' (algebraicIndependent_iff_injective_aeval.2 hind), map_div₀,
      map_div₀]
    exact congrArg₂ (· / ·) (ha' P) (ha' Q)
  let e : adjoinTuple F a →+* Fa :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨L.comp ((R : Fa →+* FractionRing (MvPolynomial ι F)).comp e), fun x => hτ₀ (e x),
    fun f => ?_, fun i => ?_⟩
  · have h1 : e ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩ = algebraMap F Fa f := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, RingHom.coe_coe, AlgHom.commutes,
      IsScalarTower.algebraMap_apply F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)),
      IsFractionRing.lift_algebraMap]
    simp [ψ, MvPolynomial.algebraMap_eq]
  · have h1 : e ⟨a i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ =
        AlgebraicIndependent.aevalEquivField hind (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by
        rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]; rfl)
    have h2 : R (AlgebraicIndependent.aevalEquivField hind
        (algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι F))) =
        algebraMap _ (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i : MvPolynomial ι F) :=
      (AlgebraicIndependent.aevalEquivField hind).symm_apply_apply _
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, RingHom.coe_coe, h2,
      IsFractionRing.lift_algebraMap]
    simp [ψ]

/-- **Isometric embeddings along Gauss tuples** (Volume 10, the proof of Proposition 20.2.4(c), and Steps 2 and 3 of the proof of Theorem 5.2.5(b)). Let `σ : F → Ω` be an embedding, which need not fix `k`, `a` a Gauss tuple of radii `c > 0` over `F`, and `a'` a tuple with `|P^σ(a')| = ‖P‖_c` for every polynomial `P` over `F`. Taking `P` constant shows that `σ` is isometric, so this is not a separate hypothesis. Then there is an isometric embedding `τ` of `F(a)` that extends `σ` and sends `a` to `a'`. -/
theorem exists_isIsometricEmbedding_adjoinTuple {σ : F →+* HahnSeries ℝ κ}
    {a a' : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (ha : IsGaussTuple F a c) (hc : ∀ i, 0 < c i)
    (ha' : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ σ a' P) = gaussNorm P c) :
    ∃ τ : adjoinTuple F a →+* HahnSeries ℝ κ, IsIsometricEmbedding τ ∧
      (∀ f : F, τ ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩ = σ f) ∧
      ∀ i, τ ⟨a i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ = a' i :=
  exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent (ha.algebraicIndependent hc)
    fun P => (ha' P).trans (ha P).symm

end Singularity.Charts
