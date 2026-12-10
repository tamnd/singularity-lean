/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.ModelLarge
import Singularity.Charts.Stable

/-!
# The model and embeddings near the identity on `k`

This file states Definition 20.2.1 and Definition 20.3.6 of Volume 10 of the handbook and proves the remarks that follow them.

**Definition 20.2.1 (the model).** Let `κ ⊇ k` be an algebraically closed field whose transcendence degree over `k` is larger than `ℵ₀` and larger than the cardinality of `k`. The model is the Hahn field `Ω = κ((t^ℝ))` with the absolute value `|f| = e^{-min supp f}`. A subfield is a field `L` with `k ⊆ L ⊆ Ω`, and an isometric automorphism is an automorphism `g` of `Ω` with `|g(f)| = |f|` for all `f`.

In Lean the model is `HahnSeries ℝ κ` with the absolute value `Charts.absVal`. A subfield is an `IntermediateField k (HahnSeries ℝ κ)`, an isometric automorphism is a ring automorphism with `Charts.IsIsometric`, and an isometric embedding of a subfield `F` is a ring map `F → Ω` with `Charts.IsIsometricEmbedding`. The conditions on `κ` are `Charts.IsModelField k κ`. Statement C, `Charts.StableChartWith`, is quantified over exactly these fields (`Charts.stableChartWith_iff`). For `k` of characteristic `p` the model over such a `κ` is large (`Charts.IsModelField.isLarge`, Proposition 20.2.4).

**Definition 20.3.6(a) (near the identity on `k`).** Let `F ⊇ k` be a subfield of `Ω`. An isometric embedding `σ : F → Ω` is near the identity on `k` if there is `ϑ < 1` with `|σ(c) - c| ≤ ϑ` for all `c ∈ k`. This is `Charts.IsNearIdentityEmbedding σ`. For an automorphism `g` of `Ω`, the restriction of `g` to any subfield `F` is near the identity on `k` exactly when `g` is, in the sense `Charts.IsNearIdentityOn k g` of Definitions 8.3.5(4) and 20.2.7(a) (`Charts.isNearIdentityEmbedding_restrict_iff`). For `F = Ω` this is the sentence of the book that the condition is the one of Definition 20.2.7(a) (`Charts.isNearIdentityEmbedding_top_iff`). So the definition for automorphisms is not repeated: `Charts.IsNearIdentityOn` is the case `F = Ω`.

**Definition 20.3.6(b)** fixes which maps may move `k`. In Lean these conventions are part of the vocabulary of Statement C. The generic flows of the F-finite form are `Charts.nearIdentityFlows`, the isometric automorphisms near the identity on `k`. The embeddings `Q` of local monomialization at all embeddings (`Charts.HasLMAtAllEmbeddings`) are `k`-algebra maps, and so are the coordinate translations (`Charts.IsCoordinateTranslation`). A `k`-embedding is near the identity on `k` with `ϑ = 0` (`Charts.isNearIdentityEmbedding_algHom`).

## Main definitions

* `Charts.IsModelField k κ`: the field `κ` of Definition 20.2.1.
* `Charts.IsNearIdentityEmbedding σ`: an embedding `σ : F → Ω` of a subfield `F ⊇ k` is near the identity on `k` (Definition 20.3.6(a)).

## Main results

* `Charts.stableChartWith_iff`: Statement C is quantified over the fields `κ` of Definition 20.2.1.
* `Charts.IsModelField.isLarge`: Proposition 20.2.4(a) and (b) for these fields.
* `Charts.isNearIdentityEmbedding_restrict_iff`, `Charts.isNearIdentityEmbedding_top_iff`: Definition 20.3.6(a) agrees with Definition 20.2.7(a) for automorphisms.
* `Charts.IsLarge.exists_isNearIdentityOn_extend`: the remark after Definition 20.3.6, from Proposition 20.2.4(a). An isometric embedding near the identity on `k` of a subfield `F` with `trdeg_k F ≤ ℵ₀` extends to an isometric automorphism of `Ω`, and the extension is near the identity on `k`.
* `Charts.IsNearIdentityEmbedding.residue_eq`: the remark after Definition 20.3.6. The residue of `σ(c)` is `c`.
* `Charts.IsNearIdentityEmbedding.map_algebraMap_eq`: Lemma 20.3.7(a). Over a perfect field an embedding near the identity on `k` fixes `k`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

section Model

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- The field `κ` of the model (Definition 20.2.1): `κ ⊇ k` is algebraically closed, and its transcendence degree over `k` is larger than `ℵ₀` and larger than the cardinality of `k`. The model is then the Hahn field `HahnSeries ℝ κ` with the absolute value `Charts.absVal`. -/
structure IsModelField : Prop where
  isAlgClosed : IsAlgClosed κ
  aleph0_lt_trdeg : ℵ₀ < Algebra.trdeg k κ
  card_lt_trdeg : #k < Algebra.trdeg k κ

variable {k κ}

/-- For `k` of characteristic `p`, the model over a field `κ` of Definition 20.2.1 is large over `k` (Proposition 20.2.4(a) and (b), `Charts.isLarge_model`). -/
theorem IsModelField.isLarge {p : ℕ} [Fact p.Prime] [CharP k p] (h : IsModelField k κ) :
    IsLarge k κ :=
  haveI := h.isAlgClosed
  isLarge_model h.aleph0_lt_trdeg h.card_lt_trdeg

/-- Over a field `κ` of Definition 20.2.1, the model `HahnSeries ℝ κ` is algebraically closed (Proposition 20.2.2(a)). -/
theorem IsModelField.isAlgClosed_model (h : IsModelField k κ) :
    IsAlgClosed (HahnSeries ℝ κ) :=
  haveI := h.isAlgClosed
  Charts.isAlgClosed_model.1

variable (k) in
/-- Statement C over `k`, `Charts.StableChartWith`, asks its conclusion for every field `κ` of Definition 20.2.1. -/
theorem stableChartWith_iff (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    StableChartWith k n G ↔ ∀ (κ : Type u) [Field κ] [Algebra k κ], IsModelField k κ →
      ∀ D : Datum k κ, D.IsDatum (G κ) n → ∃ S : D.Solution, S.IsSolution (G κ) := by
  constructor
  · intro h κ _ _ hκ D hD
    have := hκ.isAlgClosed
    exact h κ hκ.aleph0_lt_trdeg hκ.card_lt_trdeg D hD
  · intro h κ _ _ _ h0 h1 D hD
    exact h κ ⟨inferInstance, h0, h1⟩ D hD

end Model

section NearIdentity

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The ring map `σ : F → Ω` from a subfield `F ⊇ k` is near the identity on `k` (Definition 20.3.6(a)): there is `ϑ < 1` with `|σ(c) - c| ≤ ϑ` for all `c ∈ k`. The book defines this for isometric embeddings (`Charts.IsIsometricEmbedding`), and the results below assume it where they use it. For an automorphism of `Ω` it is `Charts.IsNearIdentityOn` (`Charts.isNearIdentityEmbedding_restrict_iff`). -/
def IsNearIdentityEmbedding {F : IntermediateField k (HahnSeries ℝ κ)}
    (σ : F →+* HahnSeries ℝ κ) : Prop :=
  ∃ ϑ : ℝ≥0, ϑ < 1 ∧
    ∀ c : k, absVal (σ (algebraMap k F c) - algebraMap k (HahnSeries ℝ κ) c) ≤ ϑ

/-- An element `c` of `k`, read in a subfield `F ⊇ k` and then in `Ω`, is `c` in `Ω`. -/
theorem coe_algebraMap_intermediateField (F : IntermediateField k (HahnSeries ℝ κ)) (c : k) :
    ((algebraMap k F c : F) : HahnSeries ℝ κ) = algebraMap k (HahnSeries ℝ κ) c :=
  rfl

/-- The restriction of an automorphism `g` of `Ω` to a subfield `F` is near the identity on `k` exactly when `g` is near the identity on `k` (Definitions 8.3.5(4), 20.2.7(a) and 20.3.6(a)): both conditions only involve the values of `g` on `k ⊆ F`. -/
theorem isNearIdentityEmbedding_restrict_iff (F : IntermediateField k (HahnSeries ℝ κ))
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) :
    IsNearIdentityEmbedding ((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp
      (algebraMap F (HahnSeries ℝ κ))) ↔ IsNearIdentityOn k g :=
  Iff.rfl

/-- **Definition 20.3.6(a) for `F = Ω`.** An automorphism `g` of `Ω`, as an embedding of the subfield `Ω`, is near the identity on `k` exactly when it satisfies the condition of Definition 20.2.7(a), `Charts.IsNearIdentityOn k g`. -/
theorem isNearIdentityEmbedding_top_iff (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) :
    IsNearIdentityEmbedding ((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp
      (algebraMap (⊤ : IntermediateField k (HahnSeries ℝ κ)) (HahnSeries ℝ κ))) ↔
      IsNearIdentityOn k g :=
  isNearIdentityEmbedding_restrict_iff ⊤ g

/-- The restriction of an isometric automorphism of `Ω` to a subfield is an isometric embedding. -/
theorem IsIsometric.isIsometricEmbedding_restrict {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (F : IntermediateField k (HahnSeries ℝ κ)) :
    IsIsometricEmbedding ((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp
      (algebraMap F (HahnSeries ℝ κ))) :=
  fun f => hg f

/-- A `k`-embedding of a subfield `F ⊇ k` into `Ω` is near the identity on `k`, with `ϑ = 0` (Definition 20.3.6(b)): the maps of the theory that fix `k` are among those near the identity on `k`. -/
theorem isNearIdentityEmbedding_algHom {F : IntermediateField k (HahnSeries ℝ κ)}
    (Q : F →ₐ[k] HahnSeries ℝ κ) : IsNearIdentityEmbedding (Q : F →+* HahnSeries ℝ κ) :=
  ⟨0, zero_lt_one, fun c => by
    rw [RingHom.coe_coe, AlgHom.commutes, sub_self, map_zero]⟩

/-- An embedding `σ : F → Ω` near the identity on `k` induces the identity on `k` modulo the maximal ideal (the remark after Definition 20.3.6): the residue of `σ(c)` is `c` for `c ∈ k`, since `|σ(c) - c| < 1`. -/
theorem IsNearIdentityEmbedding.residue_eq {F : IntermediateField k (HahnSeries ℝ κ)}
    {σ : F →+* HahnSeries ℝ κ} (h : IsNearIdentityEmbedding σ) (c : k) :
    residue (σ (algebraMap k F c)) = algebraMap k κ c := by
  obtain ⟨ϑ, hϑ, hle⟩ := h
  rw [Monomialization.residue_eq_of_absVal_sub_lt_one ((hle c).trans_lt hϑ),
    HahnSeries.algebraMap_apply, Monomialization.residue_C]

/-- **The remark after Definition 20.3.6**, from Proposition 20.2.4(a). Let the model be large over `k` and let `F` be a subfield with `trdeg_k F ≤ ℵ₀`. An isometric embedding `σ : F → Ω` near the identity on `k` extends to an isometric automorphism `g` of `Ω`, and `g` is near the identity on `k`, with the constant of `σ`. -/
theorem IsLarge.exists_isNearIdentityOn_extend (hk : IsLarge k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀)
    {σ : F →+* HahnSeries ℝ κ} (hσ : IsIsometricEmbedding σ) (hn : IsNearIdentityEmbedding σ) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ IsNearIdentityOn k g ∧
      ∀ f : F, g f = σ f := by
  obtain ⟨g, hg, hgσ⟩ := (hk F hF).1 σ hσ
  refine ⟨g, hg, (isNearIdentityEmbedding_restrict_iff F g).1 ?_, hgσ⟩
  obtain ⟨ϑ, hϑ, hle⟩ := hn
  refine ⟨ϑ, hϑ, fun c => ?_⟩
  have e : ((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (algebraMap F (HahnSeries ℝ κ)))
      (algebraMap k F c) = σ (algebraMap k F c) := hgσ _
  rw [e]
  exact hle c

/-- **The remark after Definition 20.3.6** in the model of Definition 20.2.1, for `k` of characteristic `p`: an isometric embedding near the identity on `k` of a subfield `F` with `trdeg_k F ≤ ℵ₀` extends to an isometric automorphism of `Ω` near the identity on `k`, that is, to a generic flow of the F-finite form (`Charts.nearIdentityFlows`). -/
theorem IsModelField.exists_nearIdentityFlows_extend {p : ℕ} [Fact p.Prime] [CharP k p]
    (hκ : IsModelField k κ) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : Algebra.trdeg k F ≤ ℵ₀) {σ : F →+* HahnSeries ℝ κ} (hσ : IsIsometricEmbedding σ)
    (hn : IsNearIdentityEmbedding σ) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, nearIdentityFlows k κ g ∧ ∀ f : F, g f = σ f := by
  obtain ⟨g, hg, hgk, hgσ⟩ := hκ.isLarge.exists_isNearIdentityOn_extend hF hσ hn
  exact ⟨g, ⟨hg, hgk⟩, hgσ⟩

/-- **Lemma 20.3.7(a).** Let `k` be perfect of characteristic `p`, `F ⊇ k` a subfield of `Ω` and `σ : F → Ω` an embedding near the identity on `k`. Then `σ(c) = c` for every `c ∈ k`. The book asks `σ` to be isometric; the proof, `Charts.map_algebraMap_eq_of_nearIdentity`, does not use this. -/
theorem IsNearIdentityEmbedding.map_algebraMap_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {F : IntermediateField k (HahnSeries ℝ κ)} {σ : F →+* HahnSeries ℝ κ}
    (h : IsNearIdentityEmbedding σ) (c : k) :
    σ (algebraMap k F c) = algebraMap k (HahnSeries ℝ κ) c := by
  obtain ⟨ϑ, hϑ, hle⟩ := h
  exact map_algebraMap_eq_of_nearIdentity p σ hϑ hle c

/-- **Lemma 20.3.7(a)**, with its converse. Over a perfect field `k` of characteristic `p`, an embedding `σ : F → Ω` of a subfield `F ⊇ k` is near the identity on `k` exactly when it fixes `k`. -/
theorem isNearIdentityEmbedding_iff_forall_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {F : IntermediateField k (HahnSeries ℝ κ)} (σ : F →+* HahnSeries ℝ κ) :
    IsNearIdentityEmbedding σ ↔
      ∀ c : k, σ (algebraMap k F c) = algebraMap k (HahnSeries ℝ κ) c := by
  refine ⟨fun h => h.map_algebraMap_eq p, fun h => ⟨0, zero_lt_one, fun c => ?_⟩⟩
  rw [h c, sub_self, map_zero]

end NearIdentity

end Singularity.Charts
