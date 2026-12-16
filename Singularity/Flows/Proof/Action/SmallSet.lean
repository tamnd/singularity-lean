/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.SetTheory.Cardinal.Subfield
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Large.Extension

/-!
# Gauss points and extension of isometries for small sets

This file is a step of item F41 of the plan for Statement F (issue #1434). It proves two of the
hypotheses of the curve setting of a level (`Singularity.Arc.CurveSetting.ofLevel`) from the
smallness of the closed field `N` of the hull setting (`Singularity.Hull.IsSmallSet`): `N` has
fewer elements than the residue field of `P`, which is uncountable.

* Gauss points. A set `S` of at most `#N + ℵ₀` elements generates over `k` a field `L` that is
  small too, so the residue field of `P` has a transcendence basis over the residues of `L` with
  as many elements as the residue field. Lifts of this basis are generic over `L` by the Gauss
  formula (`Singularity.LargeField.valuation_eval₂_eq_sup_of_res`).
* Extension of isometries. A subfield `M ⊆ N` has transcendence degree over `k` at most `#M`,
  which is less than the transcendence degree of the residue field of `P` over the residues of
  `k`, so isometric embeddings of `M` extend to isometric automorphisms of a large valued field
  (`Singularity.LargeField.exists_algEquiv_of_trdeg_lt`).

## Main results

* `Singularity.Arc.hasGaussPoints_of_isSmallSet`: a small set containing `k` has Gauss points.
* `Singularity.Arc.extendsIsometries_of_isSmallSet`: isometric embeddings of subfields of a
  small subfield extend to isometric automorphisms of a large valued field.
* `Singularity.Hull.TangentSetting.hasGaussPoints`,
  `Singularity.Hull.HullSetting.extendsIsometries`: the Gauss points and extension hypotheses
  of `Singularity.Arc.CurveSetting.ofLevel` for the field `N` of a hull setting.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal NNReal

noncomputable section

universe u

namespace Singularity

namespace LargeField

section Cardinal

/-- The cardinality of a field is at most the maximum of the cardinality of the base field, of a
transcendence basis and of `ℵ₀`. -/
theorem cardinalMk_le_max_of_isTranscendenceBasis {R K ι : Type u} [Field R] [Field K]
    [Algebra R K] {x : ι → K} (hx : IsTranscendenceBasis R x) : #K ≤ #R ⊔ #ι ⊔ ℵ₀ := by
  have := hx.isAlgebraic
  calc #K ≤ max #(Algebra.adjoin R (Set.range x)) ℵ₀ :=
        Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin R (Set.range x)) K
    _ = max #(MvPolynomial ι R) ℵ₀ := by rw [Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
    _ ≤ max (#R ⊔ #ι ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
    _ = #R ⊔ #ι ⊔ ℵ₀ := max_eq_left le_sup_right

/-- An uncountable field has a transcendence basis of its own cardinality over a subfield of
smaller cardinality. -/
theorem le_cardinalMk_of_isTranscendenceBasis {R K ι : Type u} [Field R] [Field K] [Algebra R K]
    {x : ι → K} (hx : IsTranscendenceBasis R x) (hR : #R < #K) (hK : ℵ₀ < #K) : #K ≤ #ι := by
  by_contra hlt
  exact (cardinalMk_le_max_of_isTranscendenceBasis hx).not_gt
    (sup_lt_iff.2 ⟨sup_lt_iff.2 ⟨hR, not_le.1 hlt⟩, hK⟩)

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0}

/-- The residues of a subfield have at most as many elements as the subfield. -/
theorem cardinalMk_resSubfield_le (S : Subfield P) : #(resSubfield w S) ≤ #S := by
  have hc : ∀ c : resSubfield w S, ∃ e : S, res w (e : P) = c := fun c => by
    obtain ⟨e, he, -, hec⟩ := c.2
    exact ⟨⟨e, he⟩, hec⟩
  choose f hf using hc
  exact Cardinal.mk_le_of_injective (f := f) fun a b hab => Subtype.ext (by rw [← hf a, ← hf b, hab])

/-- **Residually transcendental points over a small subfield.** If a subfield `L` of `P` has
fewer elements than the uncountable residue field of `P`, there is an uncountable set of elements
of absolute value `1` such that for distinct points `z_1, ..., z_r` of the set, every polynomial
`G` with coefficients in `L` has `|G(z)|` at least the absolute value of each of its
coefficients: lifts of a transcendence basis of the residue field over the residues of `L`. -/
theorem exists_residueTranscendental_of_cardinalMk_lt (L : Subfield P)
    (hL : #L < #(ResidueField w)) (hK : ℵ₀ < #(ResidueField w)) :
    ∃ S : Set P, ¬ S.Countable ∧ (∀ z ∈ S, w z = 1) ∧
      ∀ (r : ℕ) (z : Fin r → P), Function.Injective z → (∀ s, z s ∈ S) →
        ∀ G : MvPolynomial (Fin r) P, (∀ I, G.coeff I ∈ L) →
          ∀ I, w (G.coeff I) ≤ w (MvPolynomial.eval z G) := by
  set σ : L →+* P := L.subtype
  set R := resSubfield w σ.fieldRange
  have hσ : #σ.fieldRange ≤ #L := Cardinal.mk_le_of_surjective
    (f := fun x : L => (⟨σ x, RingHom.mem_fieldRange.2 ⟨x, rfl⟩⟩ : σ.fieldRange)) fun y => by
      obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩
  have hR : #R < #(ResidueField w) := ((cardinalMk_resSubfield_le _).trans hσ).trans_lt hL
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Type u) (b : ι → ResidueField w), IsTranscendenceBasis R b :=
    exists_isTranscendenceBasis' _ _
  have hι := le_cardinalMk_of_isTranscendenceBasis hb hR hK
  choose ℓ hℓ1 hℓ using fun i => exists_res_eq (v := w) (b i)
  have hℓv : ∀ i, w (ℓ i) = 1 := fun i =>
    (res_ne_zero_iff (hℓ1 i)).1 (by rw [hℓ i]; exact hb.1.ne_zero i)
  have hℓinj : Function.Injective ℓ := fun i j hij =>
    hb.1.injective (by rw [← hℓ i, ← hℓ j, hij])
  refine ⟨Set.range ℓ, ?_, ?_, ?_⟩
  · have h : ℵ₀ < #(Set.range ℓ) := by
      rw [Cardinal.mk_range_eq ℓ hℓinj]
      exact hK.trans_le hι
    rwa [← not_le, Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff] at h
  · rintro _ ⟨i, rfl⟩
    exact hℓv i
  · intro r z hz hzS G hG I
    choose idx hidx using hzS
    have hidx_inj : Function.Injective idx := fun s t hst =>
      hz (by rw [← hidx s, ← hidx t, hst])
    have hz1 : ∀ s, w (z s) ≤ 1 := fun s => by
      rw [← hidx s]
      exact hℓ1 _
    have hind : AlgebraicIndependent R fun s => res w (z s) := by
      have he : (fun s => res w (z s)) = b ∘ idx := funext fun s => by
        rw [← hidx s, Function.comp_apply, hℓ]
      rw [he]
      exact hb.1.comp idx hidx_inj
    have hGr : G ∈ Set.range (MvPolynomial.map σ) := by
      refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨G.coeff d, hG d⟩, rfl⟩
    obtain ⟨G', rfl⟩ := hGr
    rw [MvPolynomial.coeff_map, MvPolynomial.eval_map,
      valuation_eval₂_eq_sup_of_res σ hz1 hind G']
    by_cases hI : I ∈ G'.support
    · exact Finset.le_sup (f := fun d => w (σ (G'.coeff d))) hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, map_zero, map_zero]
      exact zero_le

end Cardinal

section Trdeg

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {k : Type*} [Field k] [Algebra k P]

/-- **Small intermediate fields have small transcendence degree.** An intermediate field `M`
over `k` with fewer elements than the residue field, which is uncountable, has transcendence
degree over `k` less than the transcendence degree of the residue field over the residues of
`k`: the first is at most `#M`, and the residue field, of cardinality at most the maximum of
`#M`, `ℵ₀` and the second, is larger than `#M` and `ℵ₀`. -/
theorem trdeg_lt_of_isSmallSet {M : IntermediateField k P}
    (hM : Hull.IsSmallSet w (M : Set P)) :
    Algebra.trdeg k M < Algebra.trdeg (resBase w k) (ResidueField w) := by
  obtain ⟨ι, x, hx⟩ : ∃ (ι : Type u) (x : ι → M), IsTranscendenceBasis k x :=
    exists_isTranscendenceBasis' _ _
  obtain ⟨ι', y, hy⟩ : ∃ (ι' : Type u) (y : ι' → ResidueField w),
      IsTranscendenceBasis (resBase w k) y :=
    exists_isTranscendenceBasis' _ _
  rw [← hx.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  have hMk : #M < #(ResidueField w) := hM.1
  have hR : #(resBase w k) < #(ResidueField w) := by
    refine ((cardinalMk_resSubfield_le _).trans ?_).trans_lt hMk
    exact Cardinal.mk_le_mk_of_subset (s := ((algebraMap k P).fieldRange : Set P))
      (t := (M : Set P)) fun _ hz => by
        obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hz
        exact M.algebraMap_mem c
  exact (Cardinal.mk_le_of_injective hx.1.injective).trans_lt
    (hMk.trans_le (le_cardinalMk_of_isTranscendenceBasis hy hR hM.2))

end Trdeg

end LargeField

namespace Arc

open LargeField

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- A set with at most `#N + ℵ₀` elements generates over `k` a field with fewer elements than the
residue field, when `N` is small and contains `k`. -/
theorem cardinalMk_adjoin_lt_of_isSmallSet {N : Set P} (hN : Hull.IsSmallSet w N)
    (hk : ∀ c : k, algebraMap k P c ∈ N) {S : Set P} (hS : #S ≤ #N + ℵ₀) :
    #(IntermediateField.adjoin k S) < #(ResidueField w) := by
  have hc : ℵ₀ ≤ #(ResidueField w) := hN.2.le
  have hr : #(Set.range (algebraMap k P)) ≤ #N := Cardinal.mk_le_mk_of_subset fun _ hz => by
    obtain ⟨c, rfl⟩ := hz
    exact hk c
  have hu : #((Set.range (algebraMap k P) ∪ S : Set P)) < #(ResidueField w) :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hc (hr.trans_lt hN.1)
      (hS.trans_lt (Cardinal.add_lt_of_lt hc hN.1 hN.2)))
  change #(IntermediateField.adjoin k S).toSubfield < _
  rw [IntermediateField.adjoin_toSubfield]
  exact (Subfield.cardinalMk_closure_le_max _).trans_lt (max_lt hu hN.2)

/-- **A small set containing `k` has Gauss points.** If `N` has fewer elements than the uncountable
residue field of `P` and contains `k`, then every set `S` of at most `#N + ℵ₀` elements has
uncountable residue transcendence, and there is `z` with `|z| = 1` generic over `S`: lifts of a
transcendence basis of the residue field over the residues of the field generated by `S`. -/
theorem hasGaussPoints_of_isSmallSet {N : Set P} (hN : Hull.IsSmallSet w N)
    (hk : ∀ c : k, algebraMap k P c ∈ N) : HasGaussPoints (k := k) w N := by
  intro S hS
  set L := IntermediateField.adjoin k S
  obtain ⟨S', hS', hS'1, hG⟩ := exists_residueTranscendental_of_cardinalMk_lt L.toSubfield
    (cardinalMk_adjoin_lt_of_isSmallSet hN hk hS) hN.2
  refine ⟨⟨S', hS', fun r z hz hzS G hGc I => hG r z hz hzS G hGc I⟩, ?_⟩
  obtain ⟨z₀, hz₀⟩ : S'.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hS' (h ▸ Set.countable_empty)
  refine ⟨z₀, hS'1 z₀ hz₀, fun G hGc i => ?_⟩
  classical
  set H : MvPolynomial (Fin 1) P :=
    ∑ n ∈ G.support, MvPolynomial.monomial (Finsupp.single 0 n) (G.coeff n)
  have hHc : H.coeff (Finsupp.single 0 i) = G.coeff i := by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro n _ hn
      exact ite_eq_right_iff.2 fun h => absurd ((Finsupp.single_injective 0) h) hn
    · intro hi
      rw [Polynomial.notMem_support_iff.1 hi]
      simp
  have hHL : ∀ d, H.coeff d ∈ L.toSubfield := fun d => by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine sum_mem fun n _ => ?_
    split_ifs
    exacts [hGc n, zero_mem _]
  have hHe : MvPolynomial.eval (fun _ => z₀) H = G.eval z₀ := by
    rw [map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_single_index (h := fun (_ : Fin 1) (e : ℕ) => z₀ ^ e) (pow_zero z₀)]
  have h := hG 1 (fun _ => z₀) (Function.injective_of_subsingleton _) (fun _ => hz₀) H hHL
    (Finsupp.single 0 i)
  rwa [hHc, hHe] at h

/-- **Isometric embeddings of subfields of a small subfield extend.** In a large valued field of
characteristic `p`, let `N` be a subfield with fewer elements than the residue field. Then every
isometric embedding over `k` of a subfield `M ⊆ N` containing `k` extends to an isometric
automorphism of `P` over `k`: the transcendence degree of `M` over `k` is less than that of the
residue field over the residues of `k` (`Singularity.LargeField.trdeg_lt_of_isSmallSet`). -/
theorem extendsIsometries_of_isSmallSet (p : ℕ) [Fact p.Prime] [CharP P p]
    (h : IsLargeValuedField k w) {N : Subfield P} (hN : Hull.IsSmallSet w (N : Set P)) :
    ExtendsIsometries k w N := by
  intro M x hMN hk hx hxk
  let M' : IntermediateField k P := M.toIntermediateField hk
  let e : M' →+* M :=
    { toFun := fun z => ⟨z.1, z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let σ : M' →ₐ[k] P :=
    { x.comp e with
      commutes' := fun c => hxk c (hk c) }
  have hsmall : Hull.IsSmallSet w (M' : Set P) :=
    ⟨(Cardinal.mk_le_mk_of_subset fun _ hz => hMN hz).trans_lt hN.1, hN.2⟩
  obtain ⟨g, hg, hgM⟩ := exists_algEquiv_of_trdeg_lt h h p rfl (trdeg_lt_of_isSmallSet hsmall)
    σ fun z => hx (e z)
  exact ⟨g, hg, fun z => hgM ⟨z.1, z.2⟩⟩

end Arc

namespace Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}

/-- **The Gauss points of a tangent setting.** The closed small field `N` of a tangent setting
has Gauss points: it is small and contains `k`. This is the hypothesis `hgauss` of
`Singularity.Arc.CurveSetting.ofLevel`. -/
theorem TangentSetting.hasGaussPoints {n n' j : ℕ} (T : TangentSetting p w η n n' j) :
    Arc.HasGaussPoints (k := k) w (T.KK : Set P) :=
  Arc.hasGaussPoints_of_isSmallSet T.isSmallSet fun c => T.K'_le (T.P₀_le (T.algebraMap_mem c))

/-- **The extension of isometries of a hull setting.** Isometric embeddings over `k` of subfields
of the closed small field `N` of a hull setting extend to isometric automorphisms of `P`. This is
the hypothesis `hext` of `Singularity.Arc.CurveSetting.ofLevel`. -/
theorem HullSetting.extendsIsometries [Fact p.Prime] {n n' j m : ℕ}
    (T : HullSetting p w η n n' j m) : Arc.ExtendsIsometries k w T.KK :=
  haveI : CharP P p := (expChar_prime_iff P Fact.out).1 inferInstance
  Arc.extendsIsometries_of_isSmallSet p T.isLarge T.isSmallSet

end Hull

end Singularity
