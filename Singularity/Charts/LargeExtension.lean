/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Correction
import Singularity.Charts.GaussRadius
import Singularity.Charts.LargeClosure
import Singularity.Charts.LargeKaplansky
import Singularity.Monomialization.Main.PositiveDistance

/-!
# Isometric embeddings extend to the model

Theorem 5.2.5(b) of Volume 10 of the handbook, as Proposition 20.2.4(a) uses it. Let `κ` be algebraically closed of characteristic `p`, with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Every isometric embedding `σ : F → Ω` of a subfield `F` of `Ω = κ((t^ℝ))` with `trdeg_k F ≤ ℵ₀`, which need not fix `k`, extends to an isometric automorphism of `Ω`.

## Main results

* `Charts.exists_isIsometric_of_cardinalMk_le`: Theorem 5.2.5(b) for `#F ≤ #k ⊔ ℵ₀`.
* `Charts.exists_isIsometric_of_trdeg_le`: Theorem 5.2.5(b), part (i) of Definition 20.2.3(b) for the model.

## Named inputs

* `Singularity.Monomialization.KaplanskyUniqueness`: Kaplansky's uniqueness theorem, Appendix A.4.15 [Kap42, Theorem 5], the first statement of Theorem 5.2.4.
* `Singularity.Charts.ConjugationTheorem`: the conjugation theorem, Appendix A.4.8 [EP, Theorem 3.2.15].

## The proof

Characteristic `p` is the standing convention, as in `Singularity/Charts/LargeKaplansky.lean`. The book runs Step 1 (extension and correction) first and after each of Steps 2 and 3. Here Step 2 (`Charts.exists_isIsometricEmbedding_residueBasis`) and Step 3 (`Charts.exists_isIsometricEmbedding_valueGroup`) are applied to `F` itself, giving `F₃ = F(ω)(t^δ)`, and Step 1 (`Charts.exists_isIsometricEmbedding_algebraicClosure`) is applied once, to `F₃`. The algebraic closure `F₄` of `F₃` in `Ω` has value group `ℝ`, since the orders of `F₃` span `ℝ` over `ℚ` (`Charts.exists_absVal_eq_of_span`). Its residue field is `κ`, since `κ` is algebraic over the residues of `F` and `ω` and the residue field of `F₄` is algebraically closed in `κ` (`Charts.mem_residueSubfield_of_isAlgebraic`). The same holds for the image of `F₄`, through the residues of `σ(F)` and `ω'`. Step 4 (`Charts.exists_isIsometric_of_kaplanskyUniqueness`) then extends the embedding of `F₄` to `Ω`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* [EP] A. J. Engler, A. Prestel, Valued Fields, Springer (2005).
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An intermediate field that is algebraically closed is algebraically closed as a subfield. -/
theorem isAlgClosed_toSubfield {E : IntermediateField k (HahnSeries ℝ κ)} [IsAlgClosed E] :
    IsAlgClosed E.toSubfield :=
  IsAlgClosed.of_ringEquiv E _
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- **Theorem 5.2.5(b)** (Volume 10), for subfields of small cardinality, under Kaplansky's uniqueness theorem (`Monomialization.KaplanskyUniqueness`, Appendix A.4.15) and the conjugation theorem (`Charts.ConjugationTheorem`, Appendix A.4.8). Let `κ` be algebraically closed of characteristic `p`, the standing convention, with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `F` be a subfield of `Ω` with `#F ≤ #k ⊔ ℵ₀` and `σ : F → Ω` an isometric embedding, which need not fix `k`. Then `σ` extends to an isometric automorphism of `Ω`. -/
theorem exists_isIsometric_of_cardinalMk_le (hK : Monomialization.KaplanskyUniqueness.{u})
    (hC : ConjugationTheorem.{u}) {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : #F ≤ #k ⊔ ℵ₀)
    {σ : F →+* HahnSeries ℝ κ} (hσ : IsIsometricEmbedding σ) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ ∀ f : F, g f = σ f := by
  obtain ⟨ι, ω, ω', hω, hω', τ₂, hτ₂, hτ₂F, hτ₂ω⟩ :=
    exists_isIsometricEmbedding_residueBasis h0 h1 hF hσ
  obtain ⟨J, δ, hspan, τ₃, hτ₃, hτ₃F, -⟩ := exists_isIsometricEmbedding_valueGroup hτ₂
  let F₂ := adjoinTuple F fun i => HahnSeries.C (ω i)
  let F₃ := adjoinTuple F₂ fun j => HahnSeries.single (δ j) (1 : κ)
  let E := (algebraicClosure F₃ (HahnSeries ℝ κ)).restrictScalars k
  obtain ⟨σ₁, hσ₁, hσ₁F⟩ := exists_isIsometricEmbedding_algebraicClosure hC τ₃ hτ₃
  have hF₂F₃ : ∀ {x}, x ∈ F₂ → x ∈ F₃ := fun hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hFF₂ : ∀ {x}, x ∈ F → x ∈ F₂ := fun hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hF₃E : ∀ {x}, x ∈ F₃ → x ∈ E := fun hx => le_algebraicClosure_restrictScalars F₃ hx
  have hFE : ∀ {x}, x ∈ F → x ∈ E := fun hx => hF₃E (hF₂F₃ (hFF₂ hx))
  have hωF₂ : ∀ i, HahnSeries.C (ω i) ∈ F₂ := fun i =>
    IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have hσ₁σ : ∀ f : F, σ₁ ⟨f, hFE f.2⟩ = σ f := fun f =>
    (hσ₁F ⟨f, hF₂F₃ (hFF₂ f.2)⟩).trans ((hτ₃F ⟨f, hFF₂ f.2⟩).trans (hτ₂F f))
  have hσ₁ω : ∀ i, σ₁ ⟨HahnSeries.C (ω i), hF₃E (hF₂F₃ (hωF₂ i))⟩ = HahnSeries.C (ω' i) := fun i =>
    (hσ₁F ⟨_, hF₂F₃ (hωF₂ i)⟩).trans ((hτ₃F ⟨_, hωF₂ i⟩).trans (hτ₂ω i))
  have : IsAlgClosed (HahnSeries ℝ κ) := isAlgClosed_model.1
  have : IsAlgClosed E := Monomialization.isAlgClosed_algebraicClosure F₃
  have : IsAlgClosed E.toSubfield := isAlgClosed_toSubfield
  -- the value group of `E` is `ℝ`
  have hval : ∀ x : HahnSeries ℝ κ, x ≠ 0 → ∃ a : E, absVal (a : HahnSeries ℝ κ) = absVal x := by
    intro x hx
    obtain ⟨a, ha, h⟩ := exists_absVal_eq_of_span (S := E.toSubfield) (T := F₃)
      (fun _ hy => hF₃E hy) hspan hx
    exact ⟨⟨a, ha⟩, h⟩
  -- the residue field of `E` is `κ`
  set R := residueSubfield E.toSubfield
  have hkR : ∀ a : k, algebraMap k κ a ∈ R := fun a =>
    ⟨algebraMap k (HahnSeries ℝ κ) a, E.algebraMap_mem a,
      by rw [HahnSeries.algebraMap_apply]; exact absVal_C_le_one _,
      by rw [HahnSeries.algebraMap_apply]; exact Monomialization.residue_C _⟩
  set K₀ := IntermediateField.adjoin k (residueSet F)
  have hK₀ : K₀ ≤ R.toIntermediateField hkR := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    exact ⟨f, hFE hf, hf1, rfl⟩
  have hA : IntermediateField.adjoin K₀ (Set.range ω) ≤
      R.toIntermediateField (K := K₀) fun a => hK₀ a.2 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨HahnSeries.C (ω i), hF₃E (hF₂F₃ (hωF₂ i)), absVal_C_le_one _,
      Monomialization.residue_C _⟩
  have hres : ∀ c : κ, ∃ e : E, absVal (e : HahnSeries ℝ κ) ≤ 1 ∧
      residue (e : HahnSeries ℝ κ) = c := by
    intro c
    have := hω.isAlgebraic_field
    obtain ⟨e, he, he1, rfl⟩ := mem_residueSubfield_of_isAlgebraic (S := E.toSubfield)
      (algebraMap (IntermediateField.adjoin K₀ (Set.range ω)) κ).injective (fun a => hA a.2)
      (Algebra.IsAlgebraic.isAlgebraic c)
    exact ⟨⟨e, he⟩, he1, rfl⟩
  -- the residue field of the image of `E` is `κ`
  set S' := σ₁.fieldRange
  have : IsAlgClosed S' := IsAlgClosed.of_ringEquiv E S' σ₁.rangeRestrictFieldEquiv
  set R' := residueSubfield S'
  set K₀' := Subfield.closure (residue '' {x | x ∈ Set.range σ ∧ absVal x ≤ 1})
  have hK₀' : K₀' ≤ R' := by
    rw [Subfield.closure_le]
    rintro _ ⟨_, ⟨⟨f, rfl⟩, hx1⟩, rfl⟩
    exact ⟨σ f, RingHom.mem_fieldRange.2 ⟨_, hσ₁σ f⟩, hx1, rfl⟩
  have hA' : IntermediateField.adjoin K₀' (Set.range ω') ≤
      R'.toIntermediateField (K := K₀') fun a => hK₀' a.2 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨HahnSeries.C (ω' i), RingHom.mem_fieldRange.2 ⟨_, hσ₁ω i⟩, absVal_C_le_one _,
      Monomialization.residue_C _⟩
  have hres' : ∀ c : κ, ∃ e : E, absVal (σ₁ e) ≤ 1 ∧ residue (σ₁ e) = c := by
    intro c
    have := hω'.isAlgebraic_field
    obtain ⟨y, hy, hy1, rfl⟩ := mem_residueSubfield_of_isAlgebraic (S := S')
      (algebraMap (IntermediateField.adjoin K₀' (Set.range ω')) κ).injective (fun a => hA' a.2)
      (Algebra.IsAlgebraic.isAlgebraic c)
    obtain ⟨e, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact ⟨e, hy1, rfl⟩
  obtain ⟨g, hg, hgE⟩ := exists_isIsometric_of_kaplanskyUniqueness hK hval hres hσ₁ hres'
  exact ⟨g, hg, fun f => (hgE ⟨f, hFE f.2⟩).trans (hσ₁σ f)⟩

/-- **Theorem 5.2.5(b)** (Volume 10), part (i) of Definition 20.2.3(b) for the model, under Kaplansky's uniqueness theorem and the conjugation theorem. Let `κ` be algebraically closed of characteristic `p`, the standing convention, with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Every isometric embedding `σ : F → Ω` of a subfield `F` with `trdeg_k F ≤ ℵ₀`, which need not fix `k`, extends to an isometric automorphism of `Ω`. -/
theorem exists_isIsometric_of_trdeg_le (hK : Monomialization.KaplanskyUniqueness.{u})
    (hC : ConjugationTheorem.{u}) {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀)
    {σ : F →+* HahnSeries ℝ κ} (hσ : IsIsometricEmbedding σ) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ ∀ f : F, g f = σ f :=
  exists_isIsometric_of_cardinalMk_le hK hC h0 h1 (cardinalMk_le_of_trdeg_le_aleph0 hF) hσ

end Singularity.Charts
