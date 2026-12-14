/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FarFirstCoordinate
import Singularity.Valuation.T1PropertyM
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T5SettingSMain
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T5PerfectDescent

/-!
# A finite immediate extension of the first level, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the named statement `Singularity.T5FarFirstCoordinate.FirstLevelOfFiniteExtension`, which is Proposition 9.24.26, part 2, of the handbook (Volume 9), at the base `N₁`.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of rank one of `F = k(x, t₁, t₂)`, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `K₀ = k(x)`, `E = K₀(t₁)` and `N₁ = h(E)` in `Ω`. Let `L ⊇ N₁` be a finite immediate extension of `N₁`.

## Main results

* `henselianLocalRing_comap_toAlgHom`: let `S` be an intermediate field of `Ω/K` that contains each element of `Ω` that is separable over `S`, and let `H` be a henselian intermediate field of `Ω/k`. Then `H ∩ S` is henselian.
* `exists_le_henselization_of_isT1Setting`: in the setting of Target T1, there is `s ∈ K` such that `x, s` are algebraically independent over `k` and `K ⊆ k(x, s)^h`. This is Theorem 4.1.2 of the handbook in the form of Theorem 4.6.15, part 1.
* `exists_generator_of_finiteDimensional`: the statement in `Ω` alone.
* `firstLevelOfFiniteExtension_holds`: the statement `FirstLevelOfFiniteExtension p` holds.
* `exists_isHenselianGoodPair_of_isCenterChain`, `exists_isHenselianGoodPair_of_finAtE`, `not_finAtE_and_centerConditionE` and `end_of_isCenterChain_of_finAtE`: Proposition 9.63.6, part 2, and Corollary 9.63.7 of `Singularity.Valuation.T5FarFirstCoordinate` without the hypothesis `FirstLevelOfFiniteExtension`. The last two also have `TwoAgainstOne` discharged.
* `separableNoGoodPairTauOne_of_perfectDensityOfClosure` and the four top theorems of `Singularity.Valuation.T5PerfectDescent` without the hypothesis `FirstLevelOfFiniteExtension`: (SEP-NG) at `τ = 1` follows from `PerfectDensityOfClosure` alone.

## The proof

Let `b_1, ..., b_n` be a basis of `L` over `N₁`, and let `F₁ = E(b_1, ..., b_n)`. Each `b_i` is algebraic over `N₁`, and `N₁` is algebraic over `E`. So `F₁` is algebraic over `E`, and `trdeg_k F₁ = m + 1`. The field `F₁` is finitely generated over `k`. It is in `L`, so it is immediate over `K₀`, because `N₁ ⊆ N₂ = h(F)` is immediate over `K₀`. So the values of `x` are a basis of the value group of `W ∩ F₁`, the residue field of `W ∩ F₁` is `k`, and `W ∩ F₁` has rank one. These are the data of Target T1 for `F₁` with the rational rank `m` (`Singularity.Valuation.T4RationalField`).

Let `S` be the algebraic closure of `F₁` in `Ω`. Then `S` is algebraically closed and algebraic over `F₁`. Theorem 4.1.2 (in the form of `Singularity.T1PropertyM.descentHypotheses_holds`) gives `s ∈ F₁` with `x, s` algebraically independent over `k` and `F₁ ⊆ k(x, s)^h`, with the henselization in `S`. The henselization in `Ω` meets `S` in a henselian field (`henselianLocalRing_comap_toAlgHom`). So `F₁ ⊆ H = k(x, s)^h` in `Ω`.

The field `L` is henselian, because it is algebraic over the henselian field `N₁`. It contains `k(x, s)`, so `H ⊆ L`. Conversely, `N₁ = h(E) ⊆ h(F₁) ⊆ H` and each `b_i` is in `F₁ ⊆ H`, so `L ⊆ H`. So `L = H` is the henselization of `k(x, s)`, and `s` is transcendental over `K₀`.

## The scope

* The proof does not use the finite distance of `t₁`. The descent of Target T1 covers the two cases of the distance.
* The proof uses the proved descent of Target T1 (`Singularity.T1PropertyM.descentHypotheses_holds`). It adds no hypothesis.

## References

* The handbook, Volume 9, Proposition 9.24.26, part 2.
* The handbook, Volume 9, Theorem 4.1.2 and Theorem 4.6.15, part 1.
-/

universe u

open IntermediateField Polynomial IsLocalRing

namespace Singularity

namespace T5FirstLevelExtension

open T1DescentAssembly T5FirstLevel T5FarFirstCoordinate

/-! ### A henselian field meets a relatively closed field in a henselian field -/

section Henselian

variable {k K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω]

/-- Let `S` be an intermediate field of `Ω/K` that contains each element of `Ω` that is separable over `S`, and let `H` be an intermediate field of `Ω/k` with a henselian valuation ring. Then the valuation ring of `H ∩ S` is henselian. This is `Singularity.henselianLocalRing_comap_comap` for fields `S` and `H` over different bases. A simple root of a polynomial over `H ∩ S` has a root in `H`, and this root is separable over `S`, so it is in `S`. -/
theorem henselianLocalRing_comap_toAlgHom (W : ValuationSubring Ω) (S : IntermediateField K Ω)
    [IsScalarTower k S Ω] (hS : ∀ x : Ω, IsSeparable S x → x ∈ S) (H : IntermediateField k Ω)
    [hE : HenselianLocalRing (W.comap (algebraMap H Ω))] :
    HenselianLocalRing ((W.comap (algebraMap S Ω)).comap
      (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S)) :=
  { (inferInstance : IsLocalRing ((W.comap (algebraMap S Ω)).comap
      (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      let f' : (W.comap (algebraMap S Ω)).comap
          (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S) →+* Ω :=
        (algebraMap S Ω).comp ((algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S).comp
          (algebraMap _ _))
      have hmem : ∀ a, f' a ∈ W := fun a => a.2
      have hmemE : ∀ a, f' a ∈ H := fun a => (a : H.comap (IsScalarTower.toAlgHom k S Ω)).2
      let κ : (W.comap (algebraMap S Ω)).comap
          (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S) →+* W.comap (algebraMap H Ω) :=
        { toFun := fun a => ⟨⟨f' a, hmemE a⟩, hmem a⟩
          map_one' := Subtype.ext (Subtype.ext (map_one f'))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul f' a b))
          map_zero' := Subtype.ext (Subtype.ext (map_zero f'))
          map_add' := fun a b => Subtype.ext (Subtype.ext (map_add f' a b)) }
      let j : W.comap (algebraMap H Ω) →+* Ω := (algebraMap H Ω).comp (algebraMap _ H)
      have hjκ : j.comp κ = f' := RingHom.ext fun _ => rfl
      have hltA' : ∀ a, a ∈ maximalIdeal ((W.comap (algebraMap S Ω)).comap
          (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S)) ↔
            W.valuation (f' a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, Singularity.valuation_comap_lt_one_iff,
          Singularity.valuation_comap_lt_one_iff]
        rfl
      have hltE : ∀ a, a ∈ maximalIdeal (W.comap (algebraMap H Ω)) ↔
          W.valuation (j a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, Singularity.valuation_comap_lt_one_iff]
        rfl
      have heqA' : ∀ a : (W.comap (algebraMap S Ω)).comap
          (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S),
          IsUnit a ↔ W.valuation (f' a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, Singularity.valuation_comap_eq_one_iff,
          Singularity.valuation_comap_eq_one_iff]
        rfl
      have heqE : ∀ a : W.comap (algebraMap H Ω), IsUnit a ↔ W.valuation (j a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, Singularity.valuation_comap_eq_one_iff]
        rfl
      have hjev : ∀ (P : Polynomial ((W.comap (algebraMap S Ω)).comap
          (algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S))) a,
          j ((P.map κ).eval (κ a)) = f' (P.eval a) := by
        intro P a
        rw [eval_map, eval₂_at_apply, ← RingHom.comp_apply, hjκ]
      obtain ⟨b, hb, hbm⟩ := hE.is_henselian (g.map κ) (hg.map κ) (κ a₀)
        (by rw [hltE, hjev]; exact (hltA' _).1 h₁)
        (by rw [heqE, derivative_map, hjev]; exact (heqA' _).1 h₂)
      have hβW : j b ∈ W := b.2
      have hβE : j b ∈ H := (b : H).2
      have hβlt : W.valuation (j b - f' a₀) < 1 := by
        have := (hltE _).1 hbm
        rwa [map_sub] at this
      have hGc : ∀ i, (g.map f').coeff i ∈ W := fun i => by rw [coeff_map]; exact hmem _
      have hGev : ∀ a, (g.map f').eval (f' a) = f' (g.eval a) := fun a => by
        rw [eval_map, eval₂_at_apply]
      have hGβ : (g.map f').eval (j b) = 0 := by
        have h0 : j ((g.map κ).eval b) = 0 := by rw [hb.eq_zero, map_zero]
        rw [eval_map, hom_eval₂, hjκ] at h0
        rw [eval_map]
        exact h0
      have hd₀ : W.valuation ((derivative (g.map f')).eval (f' a₀)) = 1 := by
        rw [derivative_map, eval_map, eval₂_at_apply, ← heqA']
        exact h₂
      have hdβ : W.valuation ((derivative (g.map f')).eval (j b)) = 1 :=
        valuation_derivative_eval_eq_one W _ hGc hβW (hmem a₀) hβlt hd₀
      have hgSv : ∀ x : Ω,
          aeval x (g.map ((algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S).comp
            (algebraMap _ _))) = (g.map f').eval x := fun x => by
        rw [aeval_def, eval₂_map, eval_map]
      have hgSd : ∀ x : Ω,
          aeval x (derivative (g.map ((algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S).comp
            (algebraMap _ _)))) = (derivative (g.map f')).eval x := fun x => by
        rw [aeval_def, derivative_map, eval₂_map, derivative_map, eval_map]
      have hsepS : IsSeparable S (j b) := by
        refine isSeparable_of_aeval_eq_algebraMap _ (c := 0) (by rw [hgSv, map_zero, hGβ]) ?_
        rw [hgSd]
        intro h0
        rw [h0, map_zero] at hdβ
        exact zero_ne_one hdβ
      have hβS : j b ∈ S := hS _ hsepS
      have hβE' : (⟨j b, hβS⟩ : S) ∈ H.comap (IsScalarTower.toAlgHom k S Ω) := hβE
      refine ⟨⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩, ?_, ?_⟩
      · have hinj : Function.Injective f' := (algebraMap S Ω).injective.comp
          ((algebraMap (H.comap (IsScalarTower.toAlgHom k S Ω)) S).injective.comp
            Subtype.val_injective)
        have h0 : f' (g.eval ⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩) = 0 := by
          rw [← hGev]
          exact hGβ
        exact (map_eq_zero_iff f' hinj).1 h0
      · rw [hltA', map_sub]
        exact hβlt }

end Henselian

/-! ### The descent of Target T1 -/

section Descent

variable {r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **Theorem 4.1.2 of the handbook** (Volume 9), in the form of Theorem 4.6.15, part 1. In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group. Then there is `s ∈ K` such that `x, s` are algebraically independent over `k` and `K ⊆ k(x, s)^h`. Take `t` of the `p`-basis. If `t` is a limit of elements of `k(x)`, then `s = t` (the complete case). Otherwise the chain of Section 4.5 gives `s` (`Singularity.T1DescentAssembly.exists_point_of_finite_distance`). The hypotheses of the descent are proved (`Singularity.T1PropertyM.descentHypotheses_holds`). -/
theorem exists_le_henselization_of_isT1Setting {p : ℕ} [Fact p.Prime] [CharP k p] (hS : IsT1Setting r k K Ω V W) {x : Fin r → K}
    (hx : IsValueBasis V x) :
    ∃ s : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim s x) ∧
      (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
        ((adjoin k (insert s (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) := by
  have h := T1PropertyM.descentHypotheses_holds.{u} p r
  obtain ⟨t, hind, hsep⟩ := h.pBasis k K V hS.data x hx
  by_cases hΛ : ∀ y : K, y ≠ 0 →
      ∃ c ∈ adjoin k (Set.range x), V.valuation (t - c) < V.valuation y
  · exact ⟨t, hind, h.complete k K Ω V W hS x t hx hind hsep hΛ⟩
  · push Not at hΛ
    obtain ⟨s, hind', hle, -⟩ := exists_point_of_finite_distance h hS hx hind hsep hΛ
    exact ⟨s, hind', hle⟩

end Descent

/-! ### The finite immediate extension -/

section Extension

/-- **Proposition 9.24.26, part 2, in `Ω`** (Volume 9 of the handbook). Let the values of `X_1, ..., X_m` be linearly independent, let `t` be transcendental over `K₀ = k(X)`, and let `N₁ = h(k(X, t))` be immediate over `K₀`. Let `L ⊇ N₁` be a finite immediate extension of `N₁`. Then there is `y ∈ L`, transcendental over `K₀`, with `L = h(k(X, y))`. The proof is in the docstring of the module. -/
theorem exists_generator_of_finiteDimensional {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    (hkW : ∀ a : k, algebraMap k Ω a ∈ W) (hWdim : ringKrullDim W = 1) {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω} (hXW : IsValueIndependent W X) {t : Ω}
    (ht : Transcendental (adjoin k (Set.range X)) t)
    (himm₁ : IsImmediateOver W (adjoin k (Set.range X)) (firstLevel k W X t))
    {L : IntermediateField k Ω} (hL : firstLevel k W X t ≤ L)
    (hfin : FiniteDimensional (firstLevel k W X t) (extendScalars hL))
    (himmL : IsImmediateOver W (firstLevel k W X t) L) :
    ∃ y ∈ L, Transcendental (adjoin k (Set.range X)) y ∧
      IsHenselizationIn W.valuation (adjoin k (insert y (Set.range X))) L := by
  classical
  let _ : Algebra k W := ((algebraMap k Ω).codRestrict W.toSubring hkW).toAlgebra
  have _ : IsScalarTower k W Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := adjoin k (insert t (Set.range X)) with hE₁
  set N₁ := firstLevel k W X t with hN₁
  have hE₁N₁ : E₁ ≤ N₁ := (isHenselizationIn_henselization W.valuation E₁).le
  have hN₁h : IsHenselianIn W.valuation N₁ :=
    (isHenselizationIn_henselization W.valuation E₁).isHenselianIn
  -- A basis of `L` over `N₁`.
  have _ := hfin
  have _ : Module.Free N₁ (extendScalars hL) := Module.Free.of_divisionRing _ _
  set B := Module.finBasis N₁ (extendScalars hL) with hB
  set b : Fin (Module.finrank N₁ (extendScalars hL)) → Ω :=
    fun i => (extendScalars hL).val (B i) with hb
  have hbL : ∀ i, b i ∈ L := fun i => (B i).2
  have hLle : ∀ H : IntermediateField k Ω, N₁ ≤ H → (∀ i, b i ∈ H) → L ≤ H := by
    intro H hNH hbH l hl
    have h1 := congrArg (extendScalars hL).val (B.sum_repr ⟨l, hl⟩)
    rw [map_sum] at h1
    have h2 : (extendScalars hL).val (∑ i, B.repr ⟨l, hl⟩ i • B i) ∈ extendScalars hNH := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact (extendScalars hNH).toSubalgebra.smul_mem (hbH i) _
    rw [map_sum, h1] at h2
    exact h2
  -- The field `F₁ = E(b)`.
  set G : IntermediateField E₁ Ω := adjoin E₁ (Set.range b) with hG
  set F₁ : IntermediateField k Ω := G.restrictScalars k with hF₁
  have hbalg : ∀ z ∈ Set.range b, IsAlgebraic E₁ z := by
    rintro _ ⟨i, rfl⟩
    have hbN : IsAlgebraic N₁ (b i) :=
      ((IsIntegral.of_finite N₁ (B i)).map (extendScalars hL).val).isAlgebraic
    exact isAlgebraic_trans (A := E₁) (B := N₁)
      (fun z hz => T5ExchangeBase.isAlgebraic_of_mem_henselization W hz) hbN
  have _ : Algebra.IsAlgebraic E₁ G := (isAlgebraic_adjoin_iff_isAlgebraic E₁ Ω).2 hbalg
  have hE₁tr : Algebra.trdeg k E₁ = (m + 1 : ℕ) := T4RationalField.trdeg_eq hXW ht
  have hF₁tr : Algebra.trdeg k F₁ = (m + 1 : ℕ) := by
    have h2 : Algebra.trdeg E₁ G = 0 := trdeg_eq_zero
    have h3 := trdeg_add_eq (R := k) (S := E₁) (A := G)
    rw [hE₁tr, h2, add_zero] at h3
    exact h3.symm
  have hF₁eq : F₁ = adjoin k (insert t (Set.range X) ∪ Set.range b) := by
    rw [hF₁, hG, restrictScalars_adjoin_eq_sup, hE₁, adjoin_union]
  have hFF : IsFunctionField k F₁ := by
    rw [hF₁eq]
    exact T3RationalSetting.isFunctionField_adjoin
      (((Set.finite_range X).insert t).union (Set.finite_range b))
  have hE₁F₁ : E₁ ≤ F₁ := by
    rw [hF₁eq]
    exact adjoin.mono k _ _ Set.subset_union_left
  have hbF₁ : ∀ i, b i ∈ F₁ := fun i => by
    rw [hF₁eq]
    exact subset_adjoin k _ (Set.mem_union_right _ (Set.mem_range_self i))
  have h₀ : adjoin k (Set.range X) ≤ F₁ :=
    (adjoin.mono k _ _ (Set.subset_insert t _)).trans hE₁F₁
  have hF₁L : F₁ ≤ L := by
    rw [hF₁eq, adjoin_le_iff]
    rintro z (hz | ⟨i, rfl⟩)
    · exact hL (hE₁N₁ (subset_adjoin k _ hz))
    · exact hbL i
  have himmF : IsImmediateOver W (adjoin k (Set.range X)) F₁ :=
    T5FirstLevel.isImmediateOver_of_le (T5ExchangeBase.isImmediateOver_trans himm₁ himmL) hF₁L
  -- The field `L` is henselian.
  have _ : Algebra.IsAlgebraic N₁ (extendScalars hL) := Algebra.IsAlgebraic.of_finite _ _
  have hLh : IsHenselianIn W.valuation L :=
    isHenselianIn_restrictScalars_of_isAlgebraic W.valuation hN₁h (extendScalars hL)
  -- The data of Target T1 for `F₁`.
  let _ : Algebra k (W.comap (algebraMap F₁ Ω)) :=
    ((algebraMap k F₁).codRestrict (W.comap (algebraMap F₁ Ω)).toSubring fun a => hkW a).toAlgebra
  have _ : IsScalarTower k (W.comap (algebraMap F₁ Ω)) F₁ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsAlgClosed (algebraicClosure F₁ Ω) := IsAlgClosure.isAlgClosed F₁
  have _ : IsScalarTower k F₁ (algebraicClosure F₁ Ω) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower k (algebraicClosure F₁ Ω) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hS : IsT1Setting m k F₁ (algebraicClosure F₁ Ω) (W.comap (algebraMap F₁ Ω))
      (W.comap (algebraMap (algebraicClosure F₁ Ω) Ω)) := by
    refine ⟨⟨hFF, hF₁tr, T4RationalField.ringKrullDim_comap_eq_one hWdim hXW h₀ hm,
      T4RationalField.algebraMap_residueField_surjective hXW himmF,
      T4RationalField.module_finite hXW h₀ himmF,
      T4RationalField.rationalRank_comap_eq hXW h₀ himmF⟩, ?_⟩
    ext z
    exact Iff.rfl
  have hBV : IsValueBasis (W.comap (algebraMap F₁ Ω)) (T4RationalField.elem h₀) := by
    refine ⟨T4RationalField.elem_ne_zero hXW h₀, fun a ha => hXW.2 a ?_, fun z hz => ?_⟩
    · have h1 := (T4RationalField.valuation_comap_eq_iff (V := W) (E := F₁) _ 1).1
        (ha.trans (map_one _).symm)
      rw [T4RationalField.coe_laurentMonomial_elem, OneMemClass.coe_one, map_one] at h1
      exact h1
    · obtain ⟨c, hc, hzc⟩ := himmF.1 z z.2
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, Valuation.zero_iff] at hzc
        exact hz (Subtype.ext hzc)
      obtain ⟨a, ha⟩ := T4PBasis.exists_value_eq_of_mem_adjoin hXW hc hc0
      refine ⟨a, (T4RationalField.valuation_comap_eq_iff (V := W) (E := F₁) _ _).2 ?_⟩
      rw [T4RationalField.coe_laurentMonomial_elem]
      exact hzc.trans ha
  -- Theorem 4.1.2 gives `s`.
  obtain ⟨s, hind, hle⟩ := exists_le_henselization_of_isT1Setting (p := p) hS hBV
  set y : Ω := (s : Ω) with hy
  set H := henselization W.valuation (adjoin k (insert y (Set.range X))) with hH
  have hHh : IsHenselianIn W.valuation H :=
    (isHenselizationIn_henselization W.valuation _).isHenselianIn
  have hsepS : ∀ z : Ω, IsSeparable (algebraicClosure F₁ Ω) z → z ∈ algebraicClosure F₁ Ω := by
    intro z hz
    have hmem : z ∈ algebraicClosure (algebraicClosure F₁ Ω) Ω :=
      mem_algebraicClosure_iff.2 hz.isIntegral.isAlgebraic
    rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
    obtain ⟨w, rfl⟩ := hmem
    exact w.2
  have hEh : IsHenselianIn (W.comap (algebraMap (algebraicClosure F₁ Ω) Ω)).valuation
      (H.comap (IsScalarTower.toAlgHom k (algebraicClosure F₁ Ω) Ω)) := by
    have _ : HenselianLocalRing (W.comap (algebraMap H Ω)) := by
      have h1 := hHh
      unfold IsHenselianIn at h1
      rwa [ValuationSubring.valuationSubring_valuation] at h1
    unfold IsHenselianIn
    rw [ValuationSubring.valuationSubring_valuation]
    exact henselianLocalRing_comap_toAlgHom W _ hsepS H
  have hFE : (IsScalarTower.toAlgHom k F₁ (algebraicClosure F₁ Ω)).fieldRange ≤
      H.comap (IsScalarTower.toAlgHom k (algebraicClosure F₁ Ω) Ω) := by
    refine hle.trans ((isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hEh ?_)
    rw [map_adjoin_insert_range, adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨?_, ?_⟩
    · exact (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ (Set.mem_insert _ _))
    · rintro _ ⟨i, rfl⟩
      exact (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hF₁H : F₁ ≤ H := fun z hz => hFE (AlgHom.mem_fieldRange.2 ⟨⟨z, hz⟩, rfl⟩)
  -- The element `y` is transcendental over `K₀`.
  have hind' : AlgebraicIndependent k (fun o : Option (Fin m) => o.elim y X) := by
    have h1 := hind.map' (f := F₁.val) Subtype.val_injective
    have h2 : (F₁.val ∘ fun o : Option (Fin m) => o.elim s (T4RationalField.elem h₀)) =
        fun o => o.elim y X := by
      funext o
      cases o <;> rfl
    rwa [h2] at h1
  have hyL : y ∈ L := hF₁L s.2
  refine ⟨y, hyL, transcendental_adjoin_of_algebraicIndependent hind', ?_⟩
  -- The field `L` is the henselization of `k(X, y)`.
  have hadj : adjoin k (insert y (Set.range X)) ≤ L := by
    rw [adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨hyL, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hL (hE₁N₁ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have hHL : H ≤ L :=
    (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn L hLh hadj
  have hN₁H : N₁ ≤ H := henselization_le (hE₁F₁.trans hF₁H)
  have hLH : L ≤ H := hLle H hN₁H fun i => hF₁H (hbF₁ i)
  exact (henselization_eq_iff W.valuation _ L).1 (le_antisymm hHL hLH)

/-- **Proposition 9.24.26, part 2, at the base `N₁`** (Volume 9 of the handbook). The named statement `Singularity.T5FarFirstCoordinate.FirstLevelOfFiniteExtension p` holds. The values of `ι x` are linearly independent, `W` has rank one, `m > 0` and `ι t₁` is transcendental over `K₀`. The field `N₁` is in `N₂ = h(ι F)`, and `N₂` is immediate over `K₀`, so `N₁` is immediate over `K₀`. Then `exists_generator_of_finiteDimensional` gives the generator. -/
theorem firstLevelOfFiniteExtension_holds (p : ℕ) : FirstLevelOfFiniteExtension.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd _ L hL hfin himmL
  have _ : Fact p.Prime := ⟨hp⟩
  have hkW : ∀ a : k, algebraMap k Ω a ∈ W := fun a => by
    rw [IsScalarTower.algebraMap_apply k F Ω, ← ValuationSubring.mem_comap, hW]
    exact hk a
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  have hm : 0 < m := T5Bridge.pos_of_isRationalSecondLevel hk hV hd
  have hWdim : ringKrullDim W = 1 :=
    T5SettingSMain.ringKrullDim_eq_one_of_isValueIndependent W
      (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) hm hXW
  have hN₁N₂ : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselizationIn_henselization W.valuation _).isHenselianIn
      (T5Exchange.adjoin_insert_le_henselization (x := x)
        (T5Termination.algebraMap_mem_henselization (k := k) t₁))
  have himm₁ := T5FirstLevel.isImmediateOver_of_le (isImmediateOver_N₂ hW hV hd) hN₁N₂
  exact exists_generator_of_finiteDimensional (p := p) hkW hWdim hm hXW (transcendental_one hd)
    himm₁ hL hfin himmL

end Extension

/-! ### The theorems of Section 9.63 without `FirstLevelOfFiniteExtension` -/

section CenterChain

open T5Bridge T5Assembly T5CellThree T5ClassO T5HenselDescent T5ExchangeTauOne Module

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Proposition 9.63.6, part 2, the end of the chain** (Volume 9 of the handbook). This is `Singularity.T5FarFirstCoordinate.exists_isHenselianGoodPair_of_isCenterChain` with the proved statement `FirstLevelOfFiniteExtension`. -/
theorem exists_isHenselianGoodPair_of_isCenterChain
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) (hF : FinAtE k W x t₁)
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w)
    (hg : IsGoodOver W L w) :
    ∃ y ∈ L, IsHenselizationIn W.valuation (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) L ∧
      IsHenselianGoodPair k W x y w :=
  T5FarFirstCoordinate.exists_isHenselianGoodPair_of_isCenterChain
    (firstLevelOfFiniteExtension_holds p) hp hW hk hV hd hlam hF h hg

/-- **Proposition 9.63.6, part 2** (Volume 9 of the handbook). This is `Singularity.T5FarFirstCoordinate.exists_isHenselianGoodPair_of_finAtE` with the proved statement `FirstLevelOfFiniteExtension`. Let the data be data of T5-R with `λ₁ < ∞`, and assume FIN at `E` and (CN_E). Then `N₂` has a henselian good pair. -/
theorem exists_isHenselianGoodPair_of_finAtE
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) (hF : FinAtE k W x t₁)
    (hC : CenterConditionE k W x t₁) :
    ∃ y w, IsHenselianGoodPair k W x y w :=
  T5FarFirstCoordinate.exists_isHenselianGoodPair_of_finAtE
    (firstLevelOfFiniteExtension_holds p) hp hW hk hV hd hlam hF hC

/-- **Corollary 9.63.7, part 1, on side `E`** (Volume 9 of the handbook). This is `Singularity.T5FarFirstCoordinate.not_finAtE_and_centerConditionE` with the proved statements `TwoAgainstOne` and `FirstLevelOfFiniteExtension`. Let `F` lie in (O2). Then FIN at `E` and (CN_E) do not both hold. -/
theorem not_finAtE_and_centerConditionE (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) :
    ¬ (FinAtE k W x t₁ ∧ CenterConditionE k W x t₁) :=
  T5FarFirstCoordinate.not_finAtE_and_centerConditionE (T5TwoAgainstOne.twoAgainstOne_holds p)
    (firstLevelOfFiniteExtension_holds p) hp hW hk hV hO

/-- **Corollary 9.63.7, part 2, on side `E`** (Volume 9 of the handbook). This is `Singularity.T5FarFirstCoordinate.end_of_isCenterChain_of_finAtE` with the proved statements `TwoAgainstOne` and `FirstLevelOfFiniteExtension`. Let `F` lie in (O2), and assume FIN at `E`. Let `(L, w)` be a term of index `j` of a center chain on side `E` that cannot be prolonged. Then `j ≤ [A(E) : N₁]`, `w` is not good over `L`, `w` has no center over `L`, the distance of `w` from `L` is finite, the type of `w` over `L` is not transcendental, and `ν(w - L)` has no largest element. -/
theorem end_of_isCenterChain_of_finAtE (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) (hF : FinAtE k W x t₁)
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w)
    (hend : IsGoodOver W L w ∨
      ¬ ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
        L w β) :
    (∃ A : IntermediateField k Ω, ∃ hA : firstLevel k W (algebraMap F Ω ∘ x)
      (algebraMap F Ω t₁) ≤ A, (∀ z, z ∈ A ↔
        z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
        IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      j ≤ finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hA)) ∧
    ¬ IsGoodOver W L w ∧
    (¬ ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L w β) ∧
    HasFiniteDistance W L w ∧ ¬ HasTranscendentalApproximationType W L w ∧
    T5Isoclinic.HasNoBestApprox W.valuation L w :=
  T5FarFirstCoordinate.end_of_isCenterChain_of_finAtE (T5TwoAgainstOne.twoAgainstOne_holds p)
    (firstLevelOfFiniteExtension_holds p) hp hW hk hV hO hF h hend

end CenterChain

/-! ### The theorems of Section 9.112 without `FirstLevelOfFiniteExtension` -/

section Top

open T5SepNG T5PerfectDescent

/-- **(SEP-NG) at `τ = 1` from perfect density** (Volume 9, Theorem 9.112.9 of the handbook). This is `Singularity.T5PerfectDescent.separableNoGoodPairTauOne_of_perfectDensity` with the proved statement `FirstLevelOfFiniteExtension`. The hypothesis `PerfectDensityOfClosure` is not proved. -/
theorem separableNoGoodPairTauOne_of_perfectDensityOfClosure {p : ℕ}
    (hPD : PerfectDensityOfClosure.{u} p) : SeparableNoGoodPairTauOne.{u} p :=
  separableNoGoodPairTauOne_of_perfectDensity hPD (firstLevelOfFiniteExtension_holds p)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2`, `CoordinateStepIn` and perfect density.** This is `Singularity.T5PerfectDescent.targetT5HR_of_sep_of_perfectDensity` with the proved statement `FirstLevelOfFiniteExtension`. The hypotheses are not proved. -/
theorem targetT5HR_of_sep_of_perfectDensityOfClosure {p : ℕ}
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p) : HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_perfectDensity hCS hS h₂ hPD (firstLevelOfFiniteExtension_holds p)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CoordinateStepIn`, the open statements of T5-R and perfect density.** This is `Singularity.T5PerfectDescent.targetT5_of_sep_of_perfectDensity` with the proved statement `FirstLevelOfFiniteExtension`. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_sep_of_perfectDensityOfClosure {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_perfectDensity hO2 hN1 hN2 hCS hS h₂ hPD (firstLevelOfFiniteExtension_holds p)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2`, `CompletionCoordinateIn` and perfect density.** This is `Singularity.T5PerfectDescent.targetT5HR_of_sep_of_completion_of_perfectDensity` with the proved statement `FirstLevelOfFiniteExtension`. The hypotheses are not proved. -/
theorem targetT5HR_of_sep_of_completion_of_perfectDensityOfClosure {p : ℕ}
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p) : HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_completion_of_perfectDensity hCC hS h₂ hPD
    (firstLevelOfFiniteExtension_holds p)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CompletionCoordinateIn`, the open statements of T5-R and perfect density.** This is `Singularity.T5PerfectDescent.targetT5_of_sep_of_completion_of_perfectDensity` with the proved statement `FirstLevelOfFiniteExtension`. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_sep_of_completion_of_perfectDensityOfClosure {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_completion_of_perfectDensity hO2 hN1 hN2 hCC hS h₂ hPD
    (firstLevelOfFiniteExtension_holds p)

end Top

end T5FirstLevelExtension

end Singularity
