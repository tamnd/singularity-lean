/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.Proof.PolydiscAut

/-!
# Extending a generic flow by a twist

Plan item SC-twistext of Statement C (issue #1435), step 1 of the twisted Lemma F. Let `a` be a
Gauss tuple of radius `1` over `F`, `g` a generic flow over `(F, a)`, and `b` a Gauss tuple of
positive radii `c` over `F(a)`. Let `φ` be an automorphism of the `c`-polydisc with coefficients in
`F(a)^h` (`Charts.IsPolydiscAut`). Then the map that is `g` on `F(a)^h` and sends `b` to `φ(b)` is
isometric on `F(a)^h(b)` and extends to a generic flow over `(F(b), a)`. Lemma 21.1.7(b)
(`Charts.IsGenericFlow.exists_extend`) is the case of a scaling `φ_i = ε_i Y_i`.

## Main results

* `Charts.aeval_mem_subfield`: a polynomial with coefficients in a subfield `E` of `Ω`, evaluated at
  elements of a subfield containing `E`, lies in that subfield.
* `Charts.IsGenericFlow.exists_extend_twist`: the extension.

## The proof

It is the proof of Lemma 21.1.7(b) with `ε b` replaced by `φ(b)`. The tuple `φ(b)` is a Gauss
tuple of radii `c` over `F(a)^h` because `φ` preserves the Gauss norm
(`Charts.IsGaussTuple.aeval_of_isPolydiscAut`), and so is `b'' = g⁻¹(φ(b))`. Hence
`P(b) ↦ P(b'')` is an isometric embedding of `K = F(a)^h(b)`, which largeness extends to an
isometric automorphism `τ`, and `g' = g ∘ τ` sends `b` to `φ(b)`. It maps `K` onto `K`: `φ(b) ∈ K`,
and `b = ψ(φ(b))` for the inverse `ψ` of `φ`, with coefficients in `F(a)^h = g'(F(a)^h)`. No
non-tightness enters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

/-- A polynomial with coefficients in a subfield `E` of `Ω`, evaluated at elements of a subfield
`K'` that contains `E`, lies in `K'`. -/
theorem aeval_mem_subfield {E : IntermediateField k (HahnSeries ℝ κ)}
    {K' : Subfield (HahnSeries ℝ κ)}
    (hE : ∀ x ∈ E, x ∈ K') {T : ι → HahnSeries ℝ κ} (hT : ∀ i, T i ∈ K') (P : MvPolynomial ι E) :
    aeval T P ∈ K' := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    rw [aeval_C]
    exact hE _ x.2
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hT i)

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **SC-twistext, step 1 of the twisted Lemma F.** Let `Ω` be large over `k`, `F` a subfield with
`trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F`, `g` a generic flow over `(F, a)` and
`b` a finite Gauss tuple of positive radii `c` over `F(a)`. Let `φ` be an automorphism of the
`c`-polydisc with coefficients in `F(a)^h`. Then `a` is a Gauss tuple of radius `1` over `F(b)`,
and some generic flow `g'` over `(F(b), a)` agrees with `g` on `F(a)^h` and has `g'(b) = φ(b)`.
This generalizes Lemma 21.1.7(b) of Volume 10 (`Charts.IsGenericFlow.exists_extend`). -/
theorem IsGenericFlow.exists_extend_twist (hk : IsLarge k κ)
    (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple F a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G F a g) [Finite ι]
    {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hb : IsGaussTuple (adjoinTuple F a) b c)
    {φ : ι → MvPolynomial ι (henselizationField (adjoinTuple F a))} (hφ : IsPolydiscAut c φ) :
    IsGaussTuple (adjoinTuple F b) a (fun _ => 1) ∧
      ∃ g', IsGenericFlow G (adjoinTuple F b) a g' ∧
        (∀ x ∈ henselization (adjoinTuple F a), g' x = g x) ∧ ∀ i, g' (b i) = aeval b (φ i) := by
  classical
  have hab := ha.sumElim hb
  refine ⟨?_, ?_⟩
  · have h := hab.comp Sum.swap_leftInverse.injective
    rw [Sum.elim_swap, Sum.elim_swap] at h
    exact h.of_sumElim
  obtain ⟨ψ, hφψ⟩ : ∃ ψ : ι → MvPolynomial ι (henselizationField (adjoinTuple F a)),
      ∀ i, bind₁ φ (ψ i) = X i := ⟨_, hφ.2.2.choose_spec.2.1⟩
  let A := adjoinTuple F a
  let H := henselizationField A
  have hH : H = henselizationField A := rfl
  have hgiso := hGiso g hg.1
  have hmemH : ∀ x, x ∈ H ↔ x ∈ henselization A := fun x => by
    rw [← SetLike.mem_coe, hH, coe_henselizationField]
  have hgH : g '' (H : Set (HahnSeries ℝ κ)) = H := by
    rw [hH, coe_henselizationField]
    exact hg.2.2
  have hgH' : ∀ x ∈ H, g x ∈ H := fun x hx => by
    rw [← SetLike.mem_coe, ← hgH]
    exact ⟨x, hx, rfl⟩
  have hgH'' : ∀ x ∈ H, g.symm x ∈ H := fun x hx => by
    rw [← SetLike.mem_coe, ← image_symm_eq_of_image_eq hgH]
    exact ⟨x, hx, rfl⟩
  -- `b` and `b'' = g⁻¹(φ(b))` are Gauss tuples of radii `c` over `F(a)^h`
  have hbH : IsGaussTuple H b c := hab.of_sumElim_henselization
  set b'' : ι → HahnSeries ℝ κ := fun i => g.symm (aeval b (φ i)) with hb''
  have hGb'' : IsGaussTuple H b'' c := by
    refine IsGaussTuple.of_comp hgiso hgH' ?_
    convert hbH.aeval_of_isPolydiscAut hφ using 1
    funext i
    simp [hb'']
  -- the field `K = F(a)^h(b)` and the isometric embedding `σ : K → Ω` with `σ(b) = b''`
  set K := adjoinTuple H b with hK
  have hHK : H ≤ K := le_adjoinTuple H b
  have hbK : ∀ i, b i ∈ K := mem_adjoinTuple H b
  let ev : MvPolynomial ι H →+* K :=
    (MvPolynomial.aeval b : MvPolynomial ι H →ₐ[H] HahnSeries ℝ κ).toRingHom.codRestrict K
      (aeval_mem_of_le hHK hbK)
  let _ : Algebra (MvPolynomial ι H) K := ev.toAlgebra
  have hev : ∀ P, (algebraMap (MvPolynomial ι H) K P : HahnSeries ℝ κ) = MvPolynomial.aeval b P :=
    fun _ => rfl
  have hdiv : ∀ z : K, ∃ P Q : MvPolynomial ι H,
      z = algebraMap (MvPolynomial ι H) K P / algebraMap (MvPolynomial ι H) K Q := fun z => by
    obtain ⟨P, Q, -, hz⟩ := exists_eq_div_of_mem_adjoinTuple z.2
    exact ⟨P, Q, Subtype.ext (by rw [IntermediateField.coe_div, hev, hev, hz])⟩
  have : FaithfulSMul (MvPolynomial ι H) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero _).2 fun P hP =>
      by_contra fun h => hbH.aeval_ne_zero hc h (by rw [← hev, hP]; rfl)
  have : IsFractionRing (MvPolynomial ι H) K := IsFractionRing.of_field _ _ hdiv
  have hinj : Function.Injective
      (MvPolynomial.aeval b'' : MvPolynomial ι H →ₐ[H] HahnSeries ℝ κ).toRingHom :=
    (injective_iff_map_eq_zero _).2 fun P hP => by_contra fun h => hGb''.aeval_ne_zero hc h hP
  have hσ : ∀ P, IsFractionRing.lift hinj (algebraMap (MvPolynomial ι H) K P) =
      MvPolynomial.aeval b'' P := IsFractionRing.lift_algebraMap hinj
  have hσiso : IsIsometricEmbedding (IsFractionRing.lift hinj) := fun z => by
    obtain ⟨P, Q, rfl⟩ := hdiv z
    rw [map_div₀, hσ, hσ, IntermediateField.coe_div, hev, hev, map_div₀, map_div₀, hGb'' P, hGb'' Q,
      hbH P, hbH Q]
  -- `K` has transcendence degree at most `ℵ₀`: it is algebraic over `F(a, b)`
  have hKtr : Algebra.trdeg k K ≤ Cardinal.aleph0 := by
    have hAab : A ≤ adjoinTuple F (Sum.elim a b) := IntermediateField.adjoin_le_iff.2
      (Set.union_subset (le_adjoinTuple F _) (Set.range_subset_iff.2 fun i =>
        mem_adjoinTuple F (Sum.elim a b) (Sum.inl i)))
    refine (trdeg_le_of_isAlgebraic (F := adjoinTuple F (Sum.elim a b)) (G := K) fun y hy =>
      isAlgebraic_of_mem_adjoin ?_ hy).trans (trdeg_adjoinTuple_le_aleph0 hF _)
    rintro t (ht | ⟨i, rfl⟩)
    · exact isAlgebraic_of_le hAab (mem_henselizationField.1 ht).1.isIntegral.isAlgebraic
    · exact isAlgebraic_algebraMap
        (⟨b i, mem_adjoinTuple F (Sum.elim a b) (Sum.inr i)⟩ : adjoinTuple F (Sum.elim a b))
  -- extend `σ` to an isometric automorphism `τ`, and put `g' = g ∘ τ`
  obtain ⟨τ, hτ, hτσ⟩ := (hk K hKtr).1 _ hσiso
  have hτH : ∀ x ∈ H, τ x = x := fun x hx => by
    have h := (hτσ (algebraMap (MvPolynomial ι H) K (MvPolynomial.C ⟨x, hx⟩))).trans (hσ _)
    rwa [hev, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at h
  have hτb : ∀ i, τ (b i) = b'' i := fun i => by
    have h := (hτσ (algebraMap (MvPolynomial ι H) K (MvPolynomial.X i))).trans (hσ _)
    rwa [hev, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
  have hg'H : ∀ x ∈ H, τ.trans g x = g x := fun x hx => by
    rw [RingEquiv.trans_apply, hτH x hx]
  have hg'b : ∀ i, τ.trans g (b i) = aeval b (φ i) := fun i => by
    rw [RingEquiv.trans_apply, hτb i, hb'', g.apply_symm_apply]
  have hg'iso : IsIsometric (τ.trans g) := fun f => (hgiso _).trans (hτ f)
  -- `g'(K) = K`, as `K` is the subfield generated by `F(a)^h` and `b`
  have hKS : (K : Set (HahnSeries ℝ κ)) =
      Subfield.closure ((H : Set (HahnSeries ℝ κ)) ∪ Set.range b) := by
    rw [← IntermediateField.coe_toSubfield, hK, adjoinTuple, IntermediateField.adjoin_toSubfield,
      (Set.union_eq_right (s := Set.range (algebraMap k (HahnSeries ℝ κ)))).2]
    rintro _ ⟨r, rfl⟩
    exact Or.inl (IntermediateField.algebraMap_mem H r)
  have hHS : ∀ x ∈ H, x ∈ τ.trans g '' ((H : Set (HahnSeries ℝ κ)) ∪ Set.range b) := fun x hx =>
    ⟨g.symm x, Or.inl (hgH'' x hx), by rw [hg'H _ (hgH'' x hx), g.apply_symm_apply]⟩
  have hgK : τ.trans g '' (K : Set (HahnSeries ℝ κ)) = K := by
    rw [hKS, ← RingEquiv.coe_toRingHom, ← Subfield.coe_map, RingHom.map_field_closure]
    refine congrArg _ (le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_))
    · rintro _ ⟨x, hx | ⟨i, rfl⟩, rfl⟩
      · rw [RingEquiv.coe_toRingHom, hg'H x hx]
        exact Subfield.subset_closure (Or.inl (hgH' x hx))
      · rw [RingEquiv.coe_toRingHom, hg'b i]
        exact aeval_mem_subfield (fun x hx => Subfield.subset_closure (Or.inl hx))
          (fun j => Subfield.subset_closure (Or.inr ⟨j, rfl⟩)) (φ i)
    · rintro x (hx | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (hHS x hx)
      · have hbi : b i = aeval (fun j => τ.trans g (b j)) (ψ i) := by
          simp only [hg'b]
          rw [← aeval_bind₁, hφψ i, aeval_X]
        rw [hbi]
        exact aeval_mem_subfield (fun x hx => Subfield.subset_closure (hHS x hx))
          (fun j => Subfield.subset_closure ⟨b j, Or.inr ⟨j, rfl⟩, rfl⟩) (ψ i)
  -- `F(b)(a) ⊆ K ⊆ F(b)(a)^h`, so `K^h = F(b)(a)^h`
  set B := adjoinTuple (adjoinTuple F b) a
  have hAB : A ≤ B := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    ((le_adjoinTuple F b).trans (le_adjoinTuple _ a))
    (Set.range_subset_iff.2 (mem_adjoinTuple _ a)))
  have hBK : B ≤ K := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (((le_adjoinTuple F a).trans (le_henselizationField A)).trans hHK)
      (Set.range_subset_iff.2 hbK)))
    (Set.range_subset_iff.2 fun i => hHK (le_henselizationField A (mem_adjoinTuple F a i))))
  have hKB : K ≤ henselizationField B := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (henselizationField_mono hAB)
    (Set.range_subset_iff.2 fun i => le_henselizationField B
      (le_adjoinTuple _ a (mem_adjoinTuple F b i))))
  refine ⟨τ.trans g, ⟨hG g τ hg.1 hτ fun r => hτH _ (IntermediateField.algebraMap_mem H r),
    fun i => ?_, ?_⟩, fun x hx => hg'H x ((hmemH x).2 hx), hg'b⟩
  · rw [hg'H _ (le_henselizationField A (mem_adjoinTuple F a i)), hg.2.1 i]
  · rw [← henselization_eq_of_le hBK hKB]
    exact image_henselization hg'iso hgK

end Singularity.Charts
