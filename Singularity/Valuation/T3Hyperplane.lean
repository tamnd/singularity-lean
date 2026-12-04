/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SeparableBase
import Singularity.Valuation.T3FrobeniusLink
import Singularity.Valuation.T1PBasisExists
import Singularity.Valuation.T3PBasisValues

/-!
# The hyperplane `N = M'^p(u)` and a new separating element

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Steps 3 and 4 of the proof of Proposition 7.4.18 of Volume 9 of the handbook (Proposition 6.9.8 in Chapter 6), in the part that is algebra. Let `M'` be separable over `k(u)` with `t`. The hyperplane `N = M'^p(u)` has `[M' : N] = p`. If `T' ∉ N`, then `M' = M'^p(u, T')`, and `M'` is separable over `k(u, T')`. The element `T' = T'_0 + a^{pe} t` is not in `N` when `T'_0` is in `N`.

## Main results

* `Singularity.T3Hyperplane.relfinrank_towerField_one`: Step 3, `[M' : N] = p` for `N = M'^p(u)`, with fact (F3) and Lemma 6.2.2.
* `Singularity.T3Hyperplane.not_mem_towerField_one`: Step 3, `t ∉ N`.
* `Singularity.T3Hyperplane.not_mem_add_pow_mul`: Step 3, the choice of `T'`. If `T'_0 ∈ N`, `q ∉ N` and `a ≠ 0`, then `T'_0 + a^{pe} q ∉ N`.
* `Singularity.T3Hyperplane.closure_pthPowers_union_eq_top`: Step 4, if `T' ∉ N`, then `M' = M'^p(u, T')`.
* `Singularity.T3Hyperplane.isSeparatingWith_of_not_mem`: Step 4. If `M'` is finitely generated over `k` and `T' ∉ N`, then `M'` is separable over `k(u)` with `T'`: the family `(u, T')` is algebraically independent over `k`, and `M'` is separable over `k(u, T')`.
* `Singularity.T3Hyperplane.exists_isSeparable_adjoin`: Steps 3 and 4 for an intermediate field `M'` of `Ω | k`. One of `T'_0` and `T'_0 + a^{pe} t` is an element `T'` such that `(u, T')` is algebraically independent over `k` and each element of `M'` is separable over `k(u, T')`.

## The proof

By fact (F3) and Lemma 6.2.2, `(u, t)` is a `p`-basis of `M'` (`IsSeparatingWith.isPBasis`), so `[M' : M'^p] = p^(m+1)` and `[M' : N] = p` (`IsSeparatingWith.towerField_link`). The element `T'` has `T'^p ∈ N`, so `T' ∉ N` gives `[N(T') : N] = p`, and so `N(T') = M'`. Thus `M' = M'^p(u, T')`. The set `{u, T'}` has at most `m + 1` elements and generates `M'` over `M'^p`, so it is a `p`-basis (Lemma 7.3.9, Step 1). A finite `p`-basis of a finitely generated field is a separating transcendence basis (Lemma 3.55.5, part 2). The transcendence degree of `M'` over `k` is `m + 1`, so `(u, T')` is algebraically independent.

For the choice of `T'`, the element `a^{pe}` is a nonzero `p`-th power, so it lies in `M'^p ⊆ N`. If `T'_0 ∈ N` and `T'_0 + a^{pe} q ∈ N`, then `q ∈ N`.

## The scope

* The field `N` is `towerField p u 1`, the field `E_1` of the family `u` in `M'`.
* In the handbook, Step 3 takes `q ∈ B` with `q ∉ N`, from `B ⊄ N`. Here `q = t`, which lies in `F ⊆ B` and is not in `N`. So the claims `l₀ ⊆ N` and `B ⊄ N` are not needed.
* The valuation part of Step 3, `ν(T' - T) > ρ`, is in the proof of Proposition 7.4.18.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Proposition 7.4.18, Steps 3 and 4, fact (F3) and Lemma 7.4.21.
* The handbook, Volume 9, Section 6.2: Lemma 6.2.2.
* The handbook, Volume 9, Section 3.55: Lemma 3.55.5, part 2.
* The handbook, Volume 9, Section 6.9: Proposition 6.9.8.
-/

open IntermediateField Singularity.Algebra

namespace Singularity

namespace T3Hyperplane

open T3CompletionDegree T3InseparableBase T3SeparableTower

section Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP k p] [PerfectRing k p] {m : ℕ} {x : Fin m → K} {t : K}

/-- **The hyperplane has index `p`** (Volume 9, Proposition 7.4.18, Step 3, of the handbook, with fact (F3) and Lemma 6.2.2). If `K` is separable over `k(x)` with `t`, then `[K : K^p(x)] = p`. -/
theorem relfinrank_towerField_one (h : IsSeparatingWith k x t) :
    (towerField p x 1).relfinrank ⊤ = p := by
  have h0 := (h.towerField_link (p := p) 0).2.2.1
  rwa [towerField_zero] at h0

/-- **The element `t` is not in the hyperplane** (Volume 9, Proposition 7.4.18, Step 3, of the handbook). If `K` is separable over `k(x)` with `t`, then `t ∉ K^p(x)`. -/
theorem not_mem_towerField_one (h : IsSeparatingWith k x t) : t ∉ towerField p x 1 := by
  have h0 := (h.towerField_link (p := p) 0).2.2.2.2.1
  rwa [pow_zero, pow_one] at h0

omit [CharP k p] [PerfectRing k p] in
/-- **The choice of `T'`** (Volume 9, Proposition 7.4.18, Step 3, of the handbook). Let `s₀ ∈ K^p(x)`, `q ∉ K^p(x)` and `a ≠ 0`. Then `s₀ + a^{pe} q ∉ K^p(x)` for each `e`. -/
theorem not_mem_add_pow_mul {s₀ q a : K} (hs₀ : s₀ ∈ towerField p x 1)
    (hq : q ∉ towerField p x 1) (ha : a ≠ 0) (e : ℕ) :
    s₀ + a ^ (p * e) * q ∉ towerField p x 1 := by
  intro hmem
  have hpow : a ^ (p * e) ∈ towerField p x 1 := by
    have h1 : a ^ (p * e) = (a ^ e) ^ p ^ 1 := by rw [pow_one, ← pow_mul, mul_comm]
    rw [h1]
    exact powField_le_towerField 1 (pow_mem_powField 1 _)
  have hne : a ^ (p * e) ≠ 0 := pow_ne_zero _ ha
  have hprod : a ^ (p * e) * q ∈ towerField p x 1 := by
    have := sub_mem hmem hs₀
    rwa [add_sub_cancel_left] at this
  apply hq
  have : q = (a ^ (p * e))⁻¹ * (a ^ (p * e) * q) := by
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [this]
  exact mul_mem (inv_mem hpow) hprod

/-- **A new element generates over the hyperplane** (Volume 9, Proposition 7.4.18, Step 4, of the handbook). If `K` is separable over `k(x)` with `t` and `s ∉ K^p(x)`, then `K = K^p(x)(s)`. -/
theorem closure_insert_eq_top (h : IsSeparatingWith k x t) {s : K} (hs : s ∉ towerField p x 1) :
    Subfield.closure (insert s (towerField p x 1 : Set K)) = ⊤ := by
  set A := towerField p x 1
  set A' := Subfield.closure (insert s (A : Set K))
  have hsp : s ^ p ∈ A := by
    have := powField_le_towerField (x := x) 1 (pow_mem_powField (p := p) 1 s)
    rwa [pow_one] at this
  have h1 : A.relfinrank A' = p := T3SeparableBase.relfinrank_closure_insert_eq hsp hs
  have hle : A ≤ A' := fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have h2 := Subfield.relfinrank_mul_relfinrank hle (le_top : A' ≤ ⊤)
  rw [h1, relfinrank_towerField_one h] at h2
  have h3 : A'.relfinrank ⊤ = 1 := by
    have hp0 : 0 < p := hp.out.pos
    have : p * A'.relfinrank ⊤ = p * 1 := by rw [h2, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  exact eq_top_iff.2 (Subfield.relfinrank_eq_one_iff.1 h3)

/-- **The generators after the change** (Volume 9, Proposition 7.4.18, Step 4, of the handbook). If `K` is separable over `k(x)` with `t` and `s ∉ K^p(x)`, then `K = K^p(x, s)`. -/
theorem closure_pthPowers_union_eq_top (h : IsSeparatingWith k x t) {s : K}
    (hs : s ∉ towerField p x 1) :
    Subfield.closure ((pthPowers K p : Set K) ∪ insert s (Set.range x)) = ⊤ := by
  rw [eq_top_iff, ← closure_insert_eq_top h hs]
  refine Subfield.closure_le.2 ?_
  rintro a (rfl | ha)
  · exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))
  · refine (Subfield.closure_le.2 ?_) ha
    rintro b (hb | ⟨i, rfl⟩)
    · obtain ⟨c, rfl⟩ := mem_powField.1 hb
      rw [pow_one]
      exact Subfield.subset_closure (Or.inl (mem_pthPowers_iff.2 ⟨c, rfl⟩))
    · exact Subfield.subset_closure (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- **The new family is a `p`-basis** (Volume 9, Proposition 7.4.18, Step 4, of the handbook, with Lemma 7.3.9, Step 1). If `K` is separable over `k(x)` with `t` and `s ∉ K^p(x)`, then `(x, s)` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_not_mem [DecidableEq K] (h : IsSeparatingWith k x t) {s : K}
    (hs : s ∉ towerField p x 1) : IsPBasis k p (insert s (Finset.univ.image x)) := by
  set B := insert s (Finset.univ.image x)
  have hC := h.isPBasis (p := p)
  have htop : IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) (B : Set K) = ⊤ := by
    apply IntermediateField.toSubfield_injective
    rw [adjoin_toSubfield, range_algebraMap_pSubring, IntermediateField.top_toSubfield]
    simpa only [B, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      closure_pthPowers_union_eq_top h hs
  have htx : t ∉ Finset.univ.image x := by
    intro ht
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ht
    have := h.algebraicIndependent.injective (a₁ := some i) (a₂ := none) hi
    exact Option.some_ne_none i this
  have hcard : B.card ≤ (insert t (Finset.univ.image x)).card := by
    rw [Finset.card_insert_of_notMem htx]
    exact Finset.card_insert_le _ _
  have hB := T3PBasisValues.isPBasis_of_adjoin_eq_top_of_card_le hC htop hcard
  have key : ∀ S T : Subring K, S = T →
      (LinearIndependent S (pMonomial (p := p) B) ∧
        ⊤ ≤ Submodule.span S (Set.range (pMonomial (p := p) B))) →
      (LinearIndependent T (pMonomial (p := p) B) ∧
        ⊤ ≤ Submodule.span T (Set.range (pMonomial (p := p) B))) := by
    rintro S T rfl h
    exact h
  exact key _ _ (pSubring_eq_pSubring_bot (k := k)).symm hB

/-- **The new element is separating** (Volume 9, Proposition 7.4.18, Step 4, of the handbook, with fact (F3) and Lemma 3.55.5, part 2). Let `K` be finitely generated over `k` and separable over `k(x)` with `t`. If `s ∉ K^p(x)`, then `K` is separable over `k(x)` with `s`. -/
theorem isSeparatingWith_of_not_mem [Algebra.EssFiniteType k K] (h : IsSeparatingWith k x t)
    {s : K} (hs : s ∉ towerField p x 1) : IsSeparatingWith k x s := by
  classical
  have hsep := T1PBasisExists.isSeparable_adjoin_of_isPBasis (isPBasis_of_not_mem h hs)
  rw [← image_pairFamily, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hsep
  exact ⟨T3FrobeniusLink.algebraicIndependent_of_isAlgebraic
    (T3FrobeniusLink.trdeg_eq_of_isSeparatingWith h)
    fun a => (Algebra.IsSeparable.isSeparable _ a).isIntegral.isAlgebraic, hsep⟩

end Field

/-! ### Steps 3 and 4 in `Ω` -/

section Omega

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

/-- Let `ι : F → Ω` and `R ⊆ F`. If `a` is separable over `R`, then `ι a` is separable over `ι(R)`. -/
theorem isSeparable_map {F : Type*} [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω]
    (R : IntermediateField k F) {a : F} (h : IsSeparable R a) :
    IsSeparable (R.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a) := by
  set ι := IsScalarTower.toAlgHom k F Ω
  set e := R.equivMap ι
  set q := (minpoly R a).map ((e : R ≃+* R.map ι) : R →+* R.map ι)
  have hcomp : (algebraMap (R.map ι) Ω).comp ((e : R ≃+* R.map ι) : R →+* R.map ι) =
      (algebraMap F Ω).comp (algebraMap R F) := by
    ext s
    rfl
  have hq : Polynomial.aeval (algebraMap F Ω a) q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hf : (minpoly R a).Separable := h
  exact (hf.map (f := ((e : R ≃+* R.map ι) : R →+* R.map ι))).of_dvd (minpoly.dvd _ _ hq)

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **Steps 3 and 4 of Proposition 7.4.18** (Volume 9 of the handbook, Proposition 6.9.8 in Chapter 6). Let `M'` be an intermediate field of `Ω | k` that is finitely generated over `k`. Let `u ∈ M'^m` and `t ∈ M'` with `(u, t)` algebraically independent over `k`, and let each element of `M'` be separable over `k(u, t)`. Let `T₀ ∈ M'`, let `a ∈ M'` be nonzero, and let `e ≥ 0`. Then `T' = T₀` or `T' = T₀ + a^{pe} t` has these properties: `(u, T')` is algebraically independent over `k`, and each element of `M'` is separable over `k(u, T')`. -/
theorem exists_isSeparable_adjoin (M' : IntermediateField k Ω) (hfg : M'.FG) {u : Fin m → Ω}
    (hu : ∀ i, u i ∈ M') {t : Ω} (ht : t ∈ M')
    (hind : AlgebraicIndependent k (pairFamily u t))
    (hsep : ∀ z ∈ M', IsSeparable (adjoin k (insert t (Set.range u))) z) {T₀ a : Ω}
    (hT₀ : T₀ ∈ M') (ha : a ∈ M') (ha0 : a ≠ 0) (e : ℕ) :
    ∃ T' ∈ ({T₀, T₀ + a ^ (p * e) * t} : Set Ω), AlgebraicIndependent k (pairFamily u T') ∧
      ∀ z ∈ M', IsSeparable (adjoin k (insert T' (Set.range u))) z := by
  have : Algebra.EssFiniteType k M' := IntermediateField.essFiniteType_iff.2 hfg
  have : CharP M' p := charP_of_injective_algebraMap (algebraMap k M').injective p
  obtain ⟨u', hu'⟩ : ∃ u' : Fin m → M', ∀ i, algebraMap M' Ω (u' i) = u i :=
    ⟨fun i => ⟨u i, hu i⟩, fun _ => rfl⟩
  have hfam : ∀ s : M', (M'.val ∘ pairFamily u' s) = pairFamily u (algebraMap M' Ω s) :=
    fun s => funext fun o => by
      cases o
      · rfl
      · exact hu' _
  have hadj : ∀ s : M', (adjoin k (Set.range (pairFamily u' s))).map
      (IsScalarTower.toAlgHom k M' Ω) = adjoin k (insert (algebraMap M' Ω s) (Set.range u)) := by
    intro s
    rw [← T3FrobeniusLink.adjoin_insert_eq_map]
    congr 3
    exact funext hu'
  have hS : IsSeparatingWith k u' ⟨t, ht⟩ := by
    refine ⟨AlgebraicIndependent.of_comp M'.val (by rw [hfam]; exact hind), ⟨fun z => ?_⟩⟩
    apply T3FrobeniusLink.isSeparable_of_map (Ω := Ω)
    rw [hadj]
    exact hsep z z.2
  -- The transfer back to `Ω`.
  have hback : ∀ s : M', s ∉ towerField p u' 1 →
      AlgebraicIndependent k (pairFamily u (algebraMap M' Ω s)) ∧
        ∀ z ∈ M', IsSeparable (adjoin k (insert (algebraMap M' Ω s) (Set.range u))) z := by
    intro s hs
    have hS' := isSeparatingWith_of_not_mem hS hs
    refine ⟨by rw [← hfam]; exact hS'.algebraicIndependent.map' M'.val.injective, fun z hz => ?_⟩
    have := hS'.isSeparable
    have h1 := isSeparable_map (Ω := Ω) _ (Algebra.IsSeparable.isSeparable
      (adjoin k (Set.range (pairFamily u' s))) (⟨z, hz⟩ : M'))
    rw [hadj] at h1
    exact h1
  obtain ⟨s, hs, hmem⟩ : ∃ s : M', s ∉ towerField p u' 1 ∧
      algebraMap M' Ω s ∈ ({T₀, T₀ + a ^ (p * e) * t} : Set Ω) := by
    by_cases h₀ : (⟨T₀, hT₀⟩ : M') ∈ towerField p u' 1
    · have ha0' : (⟨a, ha⟩ : M') ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      refine ⟨_, not_mem_add_pow_mul h₀ (not_mem_towerField_one hS) ha0' e, Or.inr ?_⟩
      simp only [map_add, map_mul, map_pow]
      rfl
    · exact ⟨_, h₀, Or.inl rfl⟩
  exact ⟨_, hmem, hback s hs⟩

end Omega

end T3Hyperplane

end Singularity
