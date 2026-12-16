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

These are the fields `κ` over which Statement C, `Charts.StableChartWith`, is quantified. So for `k` of characteristic `p` the model is large for every `κ` in its range, and `isLarge_model` discharges the hypothesis `IsLarge k κ` of Lemma 21.1.7 (`Charts.IsGenericFlow.exists_extend` and the other results of `Singularity/Charts/GaussFlow.lean`) there. The results with the `_model` suffix below are Lemma 21.1.7(b) and (c) with that hypothesis filled, as the book states them.

## Main results

* `Charts.isLarge_model`: Proposition 20.2.4(a) and (b), the model is large.
* `Charts.IsLarge.exists_isIsometric_of_isGaussTuple`: Proposition 20.2.4(c), for any large model.
* `Charts.IsGenericFlow.exists_extend_model`, `Charts.IsGenericFlow.exists_extend_fixing_model`, `Charts.exists_isTorusFlow_model` and `Charts.exists_isTorusFlow_of_isGaussTuple_model`: Lemma 21.1.7(b) and (c) in the model, with no hypothesis `IsLarge k κ`.

## The proof

Characteristic `p` is the standing convention. Part (a) is Theorem 5.2.5(b) for embeddings that need not fix `k` (`Charts.exists_isIsometric_of_trdeg_le`), and part (b) is Theorem 5.2.6 (`Charts.exists_isGaussTuple`). For (c), `P(a) ↦ P^σ(a')` is an isometric embedding of `F(a)` (`Charts.exists_isIsometricEmbedding_adjoinTuple`), the field `F(a)` has transcendence degree at most `ℵ₀` (`Charts.trdeg_adjoinTuple_le_aleph0`), and part (i) of largeness extends it to an isometric automorphism.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* [EP] A. J. Engler, A. Prestel, Valued Fields, Springer (2005).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Proposition 20.2.4(a) and (b)** (Volume 10), from Kaplansky's uniqueness theorem (`Monomialization.kaplanskyUniqueness`, Appendix A.4.15). Let `k` have characteristic `p`, the standing convention, and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Then the model `Ω = κ((t^ℝ))` is large over `k`: over every subfield `F` with `trdeg_k F ≤ ℵ₀`, every isometric embedding of `F`, which need not fix `k`, extends to an isometric automorphism of `Ω`, and there are Gauss tuples of all radii. -/
theorem isLarge_model
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) : IsLarge k κ := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  intro F hF
  refine ⟨fun σ hσ => exists_isIsometric_of_trdeg_le h0 h1 hF hσ, fun N _ c hc => ?_⟩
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

/-- **Proposition 20.2.4(c)** (Volume 10), from Kaplansky's uniqueness theorem (`Monomialization.kaplanskyUniqueness`, Appendix A.4.15). Let `k` have characteristic `p`, the standing convention, and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `F` be a subfield of `Ω` with `trdeg_k F ≤ ℵ₀`, `σ : F → Ω` an embedding, which need not fix `k`, `a` a finite Gauss tuple of positive radii `c` over `F`, and `a'` a Gauss tuple of radii `c` over `σ(F)`. Then there is an isometric automorphism `j` of `Ω` with `j = σ` on `F` and `j(a) = a'`. -/
theorem exists_isIsometric_of_isGaussTuple
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀)
    {ι : Type*} [Finite ι] {σ : F →+* HahnSeries ℝ κ} {a a' : ι → HahnSeries ℝ κ}
    {c : ι → ℝ≥0} (ha : IsGaussTuple F a c) (hc : ∀ i, 0 < c i)
    (ha' : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ σ a' P) = gaussNorm P c) :
    ∃ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j ∧ (∀ f : F, j f = σ f) ∧
      ∀ i, j (a i) = a' i :=
  (isLarge_model h0 h1).exists_isIsometric_of_isGaussTuple hF ha hc ha'

section GenericFlow

/-! ### Lemma 21.1.7(b) and (c) in the model

The results of `Singularity/Charts/GaussFlow.lean` take the hypothesis `IsLarge k κ`, Definition 20.2.3(b). The book states Lemma 21.1.7 for the model `Ω`, which is large by Proposition 20.2.4. These are those results with `IsLarge k κ` filled by `isLarge_model`. -/

open Monomialization

variable {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
  {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **Lemma 21.1.7(b)** (Volume 10), in the model, with Proposition 20.2.4 proved. Let `k` have characteristic `p`, the standing convention, and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `F` be a subfield of `Ω` with `trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F` and `g` a generic flow over `(F, a)`, for a class of isometric automorphisms closed under composition on the right with isometric automorphisms that fix `k`. Let `b` be a finite Gauss tuple of positive radii `c` over `F(a)`, and `ε_i ∈ F(a)^h` with `|ε_i| = 1`. Then `a` is a Gauss tuple of radius `1` over `F(b)`, and there is a generic flow `g'` over `(F(b), a)` that agrees with `g` on `F(a)^h` and has `g'(b_i) = ε_i b_i` for every `i`. -/
theorem IsGenericFlow.exists_extend_model
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hF : Algebra.trdeg k F ≤ ℵ₀) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple F a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G F a g) [Finite ι]
    {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hb : IsGaussTuple (adjoinTuple F a) b c) {ε : ι → HahnSeries ℝ κ}
    (hε : ∀ i, ε i ∈ henselization (adjoinTuple F a)) (hε1 : ∀ i, absVal (ε i) = 1) :
    IsGaussTuple (adjoinTuple F b) a (fun _ => 1) ∧
      ∃ g', IsGenericFlow G (adjoinTuple F b) a g' ∧
        (∀ x ∈ henselization (adjoinTuple F a), g' x = g x) ∧ ∀ i, g' (b i) = ε i * b i :=
  hg.exists_extend (isLarge_model h0 h1) hF hGiso hG ha hc hb hε hε1

/-- **Lemma 21.1.7(c), a generic flow extends** (Volume 10), in the model, with Proposition 20.2.4 proved. Under the hypotheses of `Charts.IsGenericFlow.exists_extend_model`, every generic flow `g` over `(F, a)` extends to a generic flow over `(F(b), a)` that agrees with `g` on `F(a)^h` and fixes every `b_i`. -/
theorem IsGenericFlow.exists_extend_fixing_model
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hF : Algebra.trdeg k F ≤ ℵ₀) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple F a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G F a g) [Finite ι]
    {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hb : IsGaussTuple (adjoinTuple F a) b c) :
    ∃ g', IsGenericFlow G (adjoinTuple F b) a g' ∧
      (∀ x ∈ henselization (adjoinTuple F a), g' x = g x) ∧ ∀ i, g' (b i) = b i :=
  hg.exists_extend_fixing (isLarge_model h0 h1) hF hGiso hG ha hc hb

/-- **Lemma 21.1.7(c), torus flows** (Volume 10), in the model, with Proposition 20.2.4 proved. Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `F` be a subfield of `Ω` with `trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F` and `b` a Gauss tuple of positive radii over `F(a)`, for a class of isometric automorphisms that contains the identity and is closed under composition on the right with isometric automorphisms that fix `k`. Then for every `i` and `l` there is a generic flow over `(F(b), a)` that is a torus flow for `b_i` over `F` with `b_i ↦ b_i (1 + a_l)`. -/
theorem exists_isTorusFlow_model
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hF : Algebra.trdeg k F ≤ ℵ₀) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple F a fun _ => 1) {j : ℕ} {b : Fin j → HahnSeries ℝ κ} {c : Fin j → ℝ≥0}
    (hc : ∀ i, 0 < c i) (hb : IsGaussTuple (adjoinTuple F a) b c) (i : Fin j) (l : Fin N) :
    ∃ g, IsGenericFlow G (adjoinTuple F b) a g ∧ IsTorusFlow F b i a g ∧
      g (b i) = b i * (1 + a l) :=
  exists_isTorusFlow (isLarge_model h0 h1) hF hGiso hG hG1 ha hc hb i l

/-- **Lemma 21.1.7(c)** (Volume 10), as in the book, in the model, with Proposition 20.2.4 proved. Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `K₀` be a subfield of `Ω` with `trdeg_k K₀ ≤ ℵ₀`, `T` a Gauss tuple of positive radii over `K₀`, `K = K₀(T)` and `a` a Gauss tuple of radius `1` over `K`. Then for every `i` and `l` there is a generic flow over `(K, a)` that is a torus flow for `T_i` over `K₀` with `T_i ↦ T_i (1 + a_l)`. -/
theorem exists_isTorusFlow_of_isGaussTuple_model
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hF : Algebra.trdeg k F ≤ ℵ₀) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {j : ℕ} {T : Fin j → HahnSeries ℝ κ} {c : Fin j → ℝ≥0}
    (hc : ∀ i, 0 < c i) (hT : IsGaussTuple F T c) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple (adjoinTuple F T) a fun _ => 1) (i : Fin j) (l : Fin N) :
    ∃ g, IsGenericFlow G (adjoinTuple F T) a g ∧ IsTorusFlow F T i a g ∧
      g (T i) = T i * (1 + a l) :=
  exists_isTorusFlow_of_isGaussTuple (isLarge_model h0 h1) hF hGiso hG hG1 hc hT ha i l

end GenericFlow

end Singularity.Charts
