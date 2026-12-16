/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Large
import Singularity.Charts.Translation
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Letter.Equivariant.Basic

/-!
# The Gauss family of an isometric family

Let `K` be a subfield of `Ω = κ((t^ℝ))` and `a` a Gauss tuple of radius `1` over `K`. An
isometric family `Φ` over `(K, a)` is an isometric automorphism `g` of `Ω` over `k` that fixes
each `a_i` and maps the henselization `E` of `K(a)` onto itself. Its restriction to `E` is a Gauss
family over `K` inside `E`, with the inclusion of `K` and the tuple `a`.

If `Ω` is large over `k` and `K` is finitely generated over `k`, then the moves of `Φ` are the
transformed embeddings of this Gauss family: an isometric `k`-embedding of `E` extends to an
isometric automorphism of `Ω`, because `E` has countable transcendence degree over `k`.

## Main definitions

* `Singularity.Charts.Bridge.IsometricFamily.toGaussFamily`: the Gauss family of `Φ` in the
  henselization of `K(a)`.

## Main results

* `Singularity.Charts.IsGaussTuple.absVal_coeff_le`: over a Gauss tuple of radius `1`, no
  coefficient of a polynomial is larger than its value.
* `Singularity.Charts.Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff`: the
  transformed embeddings of the Gauss family of `Φ` are the moves of `Φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set NNReal

namespace Singularity.Charts

universe u

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

namespace IsGaussTuple

/-- Over a Gauss tuple `a` of radius `1`, no coefficient of a polynomial `f` over `K` is larger
than `|f(a)|`. -/
theorem absVal_coeff_le (ha : IsGaussTuple K a 1) (f : MvPolynomial (Fin N) K)
    (m : Fin N →₀ ℕ) : absVal (f.coeff m : HahnSeries ℝ κ) ≤ absVal (MvPolynomial.aeval a f) := by
  by_cases hm : f.coeff m = 0
  · simp [hm]
  rw [ha f]
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun d => absVal
    (f.coeff d : HahnSeries ℝ κ) * d.prod fun i e => (1 : Fin N → ℝ≥0) i ^ e)
    (MvPolynomial.mem_support_iff.2 hm))
  simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]

/-- The entries of a Gauss tuple of radius `1` have absolute value at most `1`. -/
theorem absVal_le_one (ha : IsGaussTuple K a 1) (j : Fin N) : absVal (a j) ≤ 1 := by
  have h := ha (MvPolynomial.X j)
  rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton,
    MvPolynomial.coeff_X] at h
  rw [h]
  simp [Finsupp.prod]

end IsGaussTuple

variable (K a) in
/-- `K` lies in the henselization of `K(a)`. -/
theorem le_henselizationField_adjoinTuple : K ≤ henselizationField (adjoinTuple K a) :=
  fun _ hx => le_henselizationField _ (IntermediateField.subset_adjoin k _ (Or.inl hx))

variable (K) in
/-- Each `a_i` lies in the henselization of `K(a)`. -/
theorem mem_henselizationField_adjoinTuple (i : Fin N) :
    a i ∈ henselizationField (adjoinTuple K a) :=
  le_henselizationField _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩))

namespace Bridge.IsometricFamily

/-- The automorphism of an isometric family maps the henselization of `K(a)` onto itself. -/
theorem map_henselizationField (Φ : IsometricFamily K a) :
    (henselizationField (adjoinTuple K a)).map Φ.toAlgEquiv.toAlgHom =
      henselizationField (adjoinTuple K a) :=
  SetLike.coe_injective (by
    rw [IntermediateField.coe_map, coe_henselizationField]
    exact Φ.image_henselization)

/-- **The Gauss family of an isometric family.** For a Gauss tuple `a` of radius `1` over `K`,
the restriction of an isometric family `Φ` over `(K, a)` to the henselization `E` of `K(a)` is a
Gauss family over `K` inside `E`, with the inclusion of `K` and the tuple `a`. -/
noncomputable def toGaussFamily (Φ : IsometricFamily K a) (ha : IsGaussTuple K a 1) :
    Letter.GaussFamily (henselizationField (adjoinTuple K a)) K N where
  ι := IntermediateField.inclusion (le_henselizationField_adjoinTuple K a)
  a i := ⟨a i, mem_henselizationField_adjoinTuple K i⟩
  Φ := (IntermediateField.intermediateFieldMap Φ.toAlgEquiv _).trans
    (IntermediateField.equivOfEq Φ.map_henselizationField)
  norm_ι _ := rfl
  gauss := by
    refine ⟨fun j => ha.absVal_le_one j, fun f m => (ha.absVal_coeff_le f m).trans_eq ?_⟩
    change absVal (MvPolynomial.aeval a f) =
      absVal ((henselizationField (adjoinTuple K a)).val.toRingHom (MvPolynomial.eval₂ _ _ f))
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    congr 2
  dense x ε hε := by
    obtain ⟨c, hc, hxc⟩ := (mem_henselizationField.1 x.2).2 ε hε
    have hle : adjoinTuple K a ≤ (IntermediateField.adjoin k
        (range (IntermediateField.inclusion (le_henselizationField_adjoinTuple K a)) ∪
          range fun i => (⟨a i, mem_henselizationField_adjoinTuple K i⟩ :
            henselizationField (adjoinTuple K a)))).map
        (henselizationField (adjoinTuple K a)).val := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro f (hf | ⟨i, rfl⟩)
      · exact (IntermediateField.mem_map _).2
          ⟨_, IntermediateField.subset_adjoin k _ (Or.inl ⟨⟨f, hf⟩, rfl⟩), rfl⟩
      · exact (IntermediateField.mem_map _).2
          ⟨_, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩), rfl⟩
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 (hle hc)
    exact ⟨y, hy, hxc⟩
  norm_Φ x := Φ.isIsometric x
  Φ_a j := Subtype.ext (Φ.map_param j)

variable (Φ : IsometricFamily K a) (ha : IsGaussTuple K a 1)

theorem toGaussFamily_Φ_apply (x : henselizationField (adjoinTuple K a)) :
    ((Φ.toGaussFamily ha).Φ x : HahnSeries ℝ κ) = Φ.g x :=
  rfl

theorem toGaussFamily_Φ_symm_apply (x : henselizationField (adjoinTuple K a)) :
    ((Φ.toGaussFamily ha).Φ.symm x : HahnSeries ℝ κ) = Φ.g.symm x := by
  apply Φ.g.injective
  rw [RingEquiv.apply_symm_apply, ← toGaussFamily_Φ_apply Φ ha, AlgEquiv.apply_symm_apply]

/-- The automorphism of the Gauss family of `Φ` in the direction `b` is `Φ.flow b` on `E`. -/
theorem toGaussFamily_flow_apply (b : Bool) (x : henselizationField (adjoinTuple K a)) :
    (((if b then (Φ.toGaussFamily ha).Φ else (Φ.toGaussFamily ha).Φ.symm) x :
      henselizationField (adjoinTuple K a)) : HahnSeries ℝ κ) = Φ.flow b x := by
  cases b <;> simp [Bridge.IsometricFamily.flow, toGaussFamily_Φ_apply, toGaussFamily_Φ_symm_apply]

/-- **Moves are transformed embeddings.** If `Ω` is large over `k` and `K` is finitely generated
over `k`, then `Φ` moves `Q` by `a'` to `Q'` in the direction `b` exactly when `Q'` is the
transformed embedding of `Q` by `a'` for the Gauss family of `Φ`. A transformed embedding comes
with an isometric `k`-embedding of the henselization `E` of `K(a)`, which extends to an isometric
automorphism of `Ω` since `trdeg_k E` is countable; conversely, the automorphism of a move fixes
`k` because it agrees on `K` with the `k`-embedding `Q`, and its restriction to `E` is a
transformed embedding. -/
theorem toGaussFamily_isTransformedEmbedding_iff (hL : IsLarge k κ) (hK : K.FG) {b : Bool}
    {a' : Fin N → HahnSeries ℝ κ} {Q Q' : K →ₐ[k] HahnSeries ℝ κ} :
    (Φ.toGaussFamily ha).IsTransformedEmbedding b a' Q Q' ↔ Φ.Moves b a' Q Q' := by
  dsimp only [Bridge.IsometricFamily.Moves, Charts.Moves]
  constructor
  · rintro ⟨j, hj, hjι, hja, hQ'⟩
    obtain ⟨g, hg, hgj⟩ := (hL _ (Letter.trdeg_henselizationField_adjoinTuple_le hK a)).1
      (j : henselizationField (adjoinTuple K a) →+* HahnSeries ℝ κ) hj
    refine ⟨g, hg, fun f hf => ?_,
      fun i => (hgj ⟨a i, mem_henselizationField_adjoinTuple K i⟩).trans (hja i), fun f hf => ?_⟩
    · rw [ofAmbient_of_mem hf]
      exact (hgj ⟨f, le_henselizationField_adjoinTuple K a hf⟩).trans (hjι ⟨f, hf⟩)
    · rw [ofAmbient_of_mem hf, hQ' ⟨f, hf⟩]
      have h := hgj ((if b then (Φ.toGaussFamily ha).Φ else (Φ.toGaussFamily ha).Φ.symm)
        ((Φ.toGaussFamily ha).ι ⟨f, hf⟩))
      rw [toGaussFamily_flow_apply] at h
      exact h.symm
  · rintro ⟨j, hj, hjQ, hja, hQ'⟩
    have hk : ∀ c : k, j (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k _ c := fun c => by
      rw [hjQ _ (K.algebraMap_mem c), ofAmbient_of_mem (K.algebraMap_mem c)]
      exact Q.commutes c
    refine ⟨((AlgEquiv.ofRingEquiv hk : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) :
        HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp (henselizationField (adjoinTuple K a)).val,
      fun x => hj x, fun f => ?_, hja, fun f => ?_⟩
    · show j f = Q f
      rw [hjQ f f.2, ofAmbient_coe]
    · have h : Q' f = j (Φ.flow b f) := by rw [← hQ' f f.2, ofAmbient_coe]
      exact h.trans (congrArg j (toGaussFamily_flow_apply Φ ha b ((Φ.toGaussFamily ha).ι f)).symm)

end Bridge.IsometricFamily

end Singularity.Charts
