/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.GaussFlow
import Singularity.Charts.GaussRadius
import Singularity.Charts.LargeExtension

/-!
# The model is large

Proposition 20.2.4 of Volume 10 of the handbook. Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed, with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Then the model `Ω = κ((t^ℝ))` is large over `k` (Definition 20.2.3(b)), and an isometric automorphism of `Ω` can be prescribed on a small subfield `F` and on a finite Gauss tuple over it.

These are the fields `κ` over which Statement C, `Charts.StableChartWith`, is quantified. So for `k` of characteristic `p` the model is large for every `κ` in its range, and `isLarge_model` discharges the hypothesis `IsLarge k κ` of Lemma 21.1.7 (`Charts.IsGenericFlow.exists_extend` and the other results of `Singularity/Charts/GaussFlow.lean`) there.

## Main results

* `Charts.isLarge_model`: Proposition 20.2.4(a) and (b), the model is large.
* `Charts.IsLarge.exists_isIsometric_of_isGaussTuple`: Proposition 20.2.4(c), for any large model.

## Named inputs

* `Singularity.Monomialization.KaplanskyUniqueness`: Kaplansky's uniqueness theorem, Appendix A.4.15 [Kap42, Theorem 5].
* `Singularity.Charts.ConjugationTheorem`: the conjugation theorem, Appendix A.4.8 [EP, Theorem 3.2.15].

## The proof

Characteristic `p` is the standing convention. Part (a) is Theorem 5.2.5(b) for embeddings that need not fix `k` (`Charts.exists_isIsometric_of_trdeg_le`), and part (b) is Theorem 5.2.6 (`Charts.exists_isGaussTuple`). For (c), `P(a) ↦ P^σ(a')` is an isometric embedding of `F(a)` (`Charts.exists_isIsometricEmbedding_adjoinTuple`), the field `F(a)` has transcendence degree at most `ℵ₀` (`Charts.trdeg_adjoinTuple_le_aleph0`), and part (i) of largeness extends it to an isometric automorphism.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* [EP] A. J. Engler, A. Prestel, Valued Fields, Springer (2005).
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Proposition 20.2.4(a) and (b)** (Volume 10), under Kaplansky's uniqueness theorem (`Monomialization.KaplanskyUniqueness`, Appendix A.4.15) and the conjugation theorem (`Charts.ConjugationTheorem`, Appendix A.4.8). Let `k` have characteristic `p`, the standing convention, and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Then the model `Ω = κ((t^ℝ))` is large over `k`: over every subfield `F` with `trdeg_k F ≤ ℵ₀`, every isometric embedding of `F`, which need not fix `k`, extends to an isometric automorphism of `Ω`, and there are Gauss tuples of all radii. -/
theorem isLarge_model (hK : Monomialization.KaplanskyUniqueness.{u})
    (hC : ConjugationTheorem.{u}) {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) : IsLarge k κ := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  intro F hF
  refine ⟨fun σ hσ => exists_isIsometric_of_trdeg_le hK hC h0 h1 hF hσ, fun N _ c hc => ?_⟩
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 hF c hc
  exact ⟨_, hω⟩

/-- **Proposition 20.2.4(c)** (Volume 10), for a large model. Let `Ω` be large over `k`, `F` a subfield with `trdeg_k F ≤ ℵ₀`, `σ : F → Ω` an embedding, which need not fix `k`, `a` a finite Gauss tuple of positive radii `c` over `F`, and `a'` a Gauss tuple of radii `c` over `σ(F)`: `|P^σ(a')| = ‖P‖_c` for every polynomial `P` over `F`. Then there is an isometric automorphism `j` of `Ω` with `j = σ` on `F` and `j(a) = a'`. The hypothesis on `a'` makes `σ` isometric. -/
theorem IsLarge.exists_isIsometric_of_isGaussTuple (hk : IsLarge k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀)
    {ι : Type*} [Finite ι] {σ : F →+* HahnSeries ℝ κ} {a a' : ι → HahnSeries ℝ κ}
    {c : ι → ℝ≥0} (ha : IsGaussTuple F a c) (hc : ∀ i, 0 < c i)
    (ha' : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ σ a' P) = gaussNorm P c) :
    ∃ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j ∧ (∀ f : F, j f = σ f) ∧
      ∀ i, j (a i) = a' i := by
  obtain ⟨τ, hτ, hτF, hτa⟩ := exists_isIsometricEmbedding_adjoinTuple ha hc ha'
  obtain ⟨j, hj, hjτ⟩ := (hk _ (trdeg_adjoinTuple_le_aleph0 hF a)).1 τ hτ
  exact ⟨j, hj, fun f => (hjτ _).trans (hτF f), fun i => (hjτ _).trans (hτa i)⟩

/-- **Proposition 20.2.4(c)** (Volume 10), under Kaplansky's uniqueness theorem (`Monomialization.KaplanskyUniqueness`, Appendix A.4.15) and the conjugation theorem (`Charts.ConjugationTheorem`, Appendix A.4.8). Let `k` have characteristic `p`, the standing convention, and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `F` be a subfield of `Ω` with `trdeg_k F ≤ ℵ₀`, `σ : F → Ω` an embedding, which need not fix `k`, `a` a finite Gauss tuple of positive radii `c` over `F`, and `a'` a Gauss tuple of radii `c` over `σ(F)`. Then there is an isometric automorphism `j` of `Ω` with `j = σ` on `F` and `j(a) = a'`. -/
theorem exists_isIsometric_of_isGaussTuple (hK : Monomialization.KaplanskyUniqueness.{u})
    (hC : ConjugationTheorem.{u}) {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀)
    {ι : Type*} [Finite ι] {σ : F →+* HahnSeries ℝ κ} {a a' : ι → HahnSeries ℝ κ}
    {c : ι → ℝ≥0} (ha : IsGaussTuple F a c) (hc : ∀ i, 0 < c i)
    (ha' : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ σ a' P) = gaussNorm P c) :
    ∃ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j ∧ (∀ f : F, j f = σ f) ∧
      ∀ i, j (a i) = a' i :=
  (isLarge_model hK hC h0 h1).exists_isIsometric_of_isGaussTuple hF ha hc ha'

end Singularity.Charts
