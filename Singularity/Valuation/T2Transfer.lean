/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly

/-!
# The transfer of the property M along a dense finite separable extension

This file is a step to Target T2 of the milestone HR2 (issue #580). It proves the hypothesis `Singularity.T2Assembly.Transfer` (field `transfer` of `Singularity.T2Assembly.T2Hypotheses`). This is Volume 9, Theorem 5.10.3 of the handbook: let `E` be a subfield of `K` that contains `k`, such that `K/E` is finite and separable and `E` is dense in `K`. If `E` has the property M for `V ∩ E`, then `K` has the property M for `V`.

## The proof

Write `v` for the valuation of `V`, and let `V₀ = V ∩ E`.

1. **The property M from charts** (Lemma 5.9.3). Suppose that for each finite set `Σ` of nonzero elements of `K` there is a state `(R, D)` of `K` in which each element of `Σ` is a monomial and `Σ` is totally ordered by divisibility. Then `K` has the property M. For a state `(A₀, D₀)` of `K`, write `A₀` as a localization of `k[σ]` with `σ` finite, and apply the hypothesis to `Σ ∪ D₀ ∪ σ ∪ {1}`. The rules (U) and (C) after Definition 3.45.2 give `A₀ ⊆ R`.
2. **The étale generator.** The merged theorem `Singularity.T1EtaleLift.exists_isEtaleGenerator` gives `β ∈ V` with `K = E(β)`, such that the minimal polynomial `P` of `β` over `E` has coefficients in `V₀` and `v(P'(β)) = 1`.
3. **The étale chart** (Lemma 5.10.1). Let `(A, D)` be a state of `E` such that `A` contains the coefficients of `P`. Let `R` be the localization of `A[β]` at the center of `V`. Then `R` is a regular local ring, and each regular system of parameters of `A` is a regular system of parameters of `R`. So `(R, D)` is a state of `K`. The proof uses that `A[X]/(P)` is standard étale over `A` at the center, as in `Singularity.isRegularLocalRing_localization_adjoinRoot`, and the squeeze `Singularity.isRegularSystemOfParameters_union_of_card_le`.
4. **The claim** (Steps 1 to 6 of the proof of Theorem 5.10.3). Let `Σ` be finite. For `s ∈ Σ` the density gives `c_s ∈ E` with `v(s - c_s) < v(s)`. Then `u_s = s / c_s` has `v(u_s) = 1`, and `u_s = p_s(β) / q_s(β)` with `p_s, q_s` over `V₀` and `v(q_s(β)) = 1` (`Singularity.IsEtaleGenerator.exists_mul_eq`). One use of M(`E`) gives a state `(A, D)` of `E` in which the `c_s`, the coefficients of `P`, `p_s`, `q_s` and `1` are monomials and totally ordered by divisibility. The coefficients lie in `A` by rule (C). The étale chart gives the state `(R, D)` of `K`. Each `u_s` is a unit of `R`, so `s = c_s u_s` is a monomial of `(R, D)`, and `Σ` is totally ordered by divisibility in `R` because the `c_s` are.

## Main results

* `Singularity.T2Transfer.hasPropertyM_of_forall_finset`: the property M from charts (Lemma 5.9.3).
* `Singularity.T2Transfer.isPart_localization_adjoinRoot`: the parameters of the étale chart (Lemma 5.10.1, part 3).
* `Singularity.T2Transfer.exists_isState_of_isEtaleGenerator`: the étale chart (Lemma 5.10.1, parts 3 and 4).
* `Singularity.T2Transfer.hasPropertyM_of_denseSubfield`: the transfer of the property M (Theorem 5.10.3).
* `Singularity.T2Transfer.transfer_holds`: the hypothesis `Singularity.T2Assembly.Transfer p` holds for each `p`.

## Comparison with the handbook

The handbook builds the chart from the polynomial `g(Y) = f(a + hY) / (h f'(a))` and bounds its coefficients with real numbers. So it needs rank one. The proof here takes the étale generator of `Singularity.T1EtaleLift`, which needs only the density, and writes each `s` as `c_s` times a unit. The proof does not use the rank, the residue field, the characteristic or the finite generation of `K`. The hypothesis `Transfer` has these conditions, and the proof does not use them.

## What is not proved

* The other thirteen hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.
* The file does not prove Corollary 5.10.4 (the transfer to a finite extension inside the henselization). The density of `E'` in `K` for `K ⊆ E'^h` is `Singularity.T2Assembly.finite_separable_dense_of_le_henselization`.
* The file does not prove that the property M gives local uniformization (Lemma 3.45.6).

## References

* The handbook, Volume 9, Section 5.10 (Lemma 5.10.1 and Theorem 5.10.3), Lemma 5.9.3, and Definition 3.45.2 with the rules (U), (C) and (D).
* The handbook, Volume 5, Definition 1.3.2 and Theorem 1.3.4.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T2Transfer

universe u

/-! ### The rules of states -/

section Rules

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  {A : Subalgebra k F} {D : Finset A}

/-- Two elements of `V` with product `1` have value `1`. -/
theorem valuation_eq_one_of_mul_eq_one {x y : F} (hx : x ∈ V) (hy : y ∈ V) (h : x * y = 1) :
    V.valuation x = 1 := by
  have hx1 := (V.valuation_le_one_iff x).mpr hx
  have hy1 := (V.valuation_le_one_iff y).mpr hy
  have hm : V.valuation x * V.valuation y = 1 := by rw [← map_mul, h, map_one]
  refine le_antisymm hx1 (not_lt.mp fun hlt => ?_)
  have h2 : V.valuation x * V.valuation y ≤ V.valuation x * 1 := mul_le_mul' le_rfl hy1
  rw [hm, mul_one] at h2
  exact absurd (h2.trans_lt hlt) (lt_irrefl 1)

/-- The ring of a state lies in `V`. -/
theorem _root_.Singularity.IsState.mem (h : IsState V A D) {x : F} (hx : x ∈ A) : x ∈ V := by
  obtain ⟨_, -, -, hAV, -, -⟩ := h
  exact hAV ⟨x, hx⟩

/-- **Rule (U).** An element of value 1 of the ring of a state is a unit of the ring. -/
theorem _root_.Singularity.IsState.isUnit_of_valuation_eq_one (h : IsState V A D) {a : A}
    (ha : V.valuation (a : F) = 1) : IsUnit a := by
  obtain ⟨_, -, -, -, hdom, -⟩ := h
  by_contra hu
  exact absurd ha (hdom a hu).ne

/-- The inverse of an element of value 1 of the ring of a state is in the ring. -/
theorem _root_.Singularity.IsState.inv_mem (h : IsState V A D) {x : F} (hx : x ∈ A) (hx1 : V.valuation x = 1) :
    x⁻¹ ∈ A := by
  obtain ⟨w, hw⟩ := (h.isUnit_of_valuation_eq_one (a := ⟨x, hx⟩) hx1).exists_right_inv
  have hxw : x * (w : F) = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right hxw]
  exact w.2

/-- **Rule (C).** Let `x ∈ V` be nonzero, and let `x` and `1` be comparable by divisibility in the ring `A` of a state. Then `x ∈ A`. -/
theorem _root_.Singularity.IsState.mem_of_dividesIn (h : IsState V A D) {x : F} (hxV : x ∈ V) (hx0 : x ≠ 0)
    (hdiv : DividesIn A x 1 ∨ DividesIn A 1 x) : x ∈ A := by
  rcases hdiv with hd | hd
  · have hinv : x⁻¹ ∈ A := by
      have hd' : 1 / x ∈ A := hd
      rwa [one_div] at hd'
    have hx1 : V.valuation x = 1 :=
      valuation_eq_one_of_mul_eq_one hxV (h.mem hinv) (mul_inv_cancel₀ hx0)
    have hinv1 : V.valuation x⁻¹ = 1 := by rw [map_inv₀, hx1, inv_one]
    have := h.inv_mem hinv hinv1
    rwa [inv_inv] at this
  · have hd' : x / 1 ∈ A := hd
    rwa [div_one] at hd'

/-- The elements of a part of a regular system of parameters are not zero. -/
theorem ne_zero_of_isPart {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {t : Finset S}
    (h : IsPartOfRegularSystemOfParameters t) {x : S} (hx : x ∈ t) : x ≠ 0 := by
  obtain ⟨s, -, hspan, hcard⟩ := h
  rintro rfl
  have hmem : (0 : S) ∈ t ∪ s := Finset.mem_union_left _ hx
  have hspan' : Ideal.span (((t ∪ s).erase 0 : Finset S) : Set S) = maximalIdeal S := by
    rw [← hspan]
    conv_rhs => rw [← Finset.insert_erase hmem]
    rw [Finset.coe_insert, Ideal.span_insert_zero]
  have h1 : (maximalIdeal S).spanFinrank ≤ ((t ∪ s).erase 0).card := by
    rw [← hspan']
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((t ∪ s).erase 0).finite_toSet).trans_eq
      (Set.ncard_coe_finset _)
  have h2 : (((t ∪ s).card : ℕ) : WithBot ℕ∞) ≤
      ((maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [hcard]
    exact ringKrullDim_le_spanFinrank_maximalIdeal S
  have h3 : (t ∪ s).card ≤ (maximalIdeal S).spanFinrank := by exact_mod_cast h2
  rw [Finset.card_erase_of_mem hmem] at h1
  have : 0 < (t ∪ s).card := Finset.card_pos.2 ⟨0, hmem⟩
  omega

/-- The elements of the set `D` of a state are not zero. -/
theorem _root_.Singularity.IsState.ne_zero (h : IsState V A D) {x : A} (hx : x ∈ D) :
    (x : F) ≠ 0 := by
  obtain ⟨_, -, -, -, -, hpart⟩ := h
  exact fun h0 => ne_zero_of_isPart hpart hx (Subtype.ext h0)

end Rules

/-! ### The property M from charts -/

section Charts

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The property M from charts** (Volume 9, Lemma 5.9.3 of the handbook). Suppose that for each finite set `S` of nonzero elements of `F` there is a state `(A, D)` of `F` in which each element of `S` is a monomial and `S` is totally ordered by divisibility in `A`. Then `F` has the property M. -/
theorem hasPropertyM_of_forall_finset
    (h : ∀ S : Finset F, (∀ s ∈ S, s ≠ 0) → ∃ (A : Subalgebra k F) (D : Finset A),
      IsState V A D ∧ (∀ s ∈ S, IsMonomial A D s) ∧ IsTotallyOrderedByDivisibility A S) :
    HasPropertyM k V := by
  refine ⟨?_, fun A₀ D₀ h₀ S hS => ?_⟩
  · obtain ⟨A, D, hA, -, -⟩ := h ∅ (by simp)
    exact ⟨A, D, hA⟩
  have hD₀ : ∀ x ∈ D₀, (x : F) ≠ 0 := fun x hx => h₀.ne_zero hx
  have hA₀V : ∀ x ∈ A₀, x ∈ V := fun x hx => h₀.mem hx
  obtain ⟨_, hfin, -, -, -, -⟩ := h₀
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A₀).mp hfin
  set S' : Finset F := S ∪ D₀.image (fun x : A₀ => (x : F)) ∪
    (σ.image (fun x : A₀ => (x : F))).filter (· ≠ 0) ∪ {1} with hS'
  have hS'0 : ∀ s ∈ S', s ≠ 0 := by
    intro s hs
    simp only [hS', Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hs
    rcases hs with ((hs | ⟨x, hx, rfl⟩) | ⟨-, hs⟩) | rfl
    · exact hS s hs
    · exact hD₀ x hx
    · exact hs
    · exact one_ne_zero
  have h1 : (1 : F) ∈ S' := by simp [hS']
  obtain ⟨A, D, hA, hmono, hord⟩ := h S' hS'0
  have hσA : ∀ x ∈ σ, (x : F) ∈ A := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · rw [hx0]
      exact zero_mem A
    · have hxS : (x : F) ∈ S' := by
        simp only [hS', Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        exact Or.inl (Or.inr ⟨⟨x, hx, rfl⟩, hx0⟩)
      exact hA.mem_of_dividesIn (hA₀V _ x.2) hx0 (hord _ hxS 1 h1)
  have hadj : ∀ y ∈ Algebra.adjoin k (σ : Set A₀), (y : F) ∈ A := by
    have hle : (Algebra.adjoin k (σ : Set A₀)).map A₀.val ≤ A := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hσA x hx
    exact fun y hy => hle ⟨y, hy, rfl⟩
  have hle : A₀ ≤ A := by
    intro y hy
    obtain ⟨t, ht, htu, hyt⟩ := hσ ⟨y, hy⟩
    obtain ⟨w, hw⟩ := htu.exists_right_inv
    have htw : (t : F) * (w : F) = 1 := congrArg Subtype.val hw
    have ht1 : V.valuation (t : F) = 1 :=
      valuation_eq_one_of_mul_eq_one (hA₀V _ t.2) (hA₀V _ w.2) htw
    have ht0 : (t : F) ≠ 0 := left_ne_zero_of_mul_eq_one htw
    have hinv : (t : F)⁻¹ ∈ A := hA.inv_mem (hadj t ht) ht1
    have hyt' : (((⟨y, hy⟩ : A₀) * t : A₀) : F) ∈ A := hadj _ hyt
    have heq : y = (((⟨y, hy⟩ : A₀) * t : A₀) : F) * (t : F)⁻¹ := by
      rw [Subalgebra.coe_mul, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    rw [heq]
    exact mul_mem hyt' hinv
  refine ⟨A, D, ⟨hA, hle, fun x hx => hmono _ ?_⟩, fun s hs => hmono s ?_,
    fun s hs s' hs' => hord s ?_ s' ?_⟩
  · simp only [hS', Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  all_goals simp only [hS', Finset.mem_union]
  · exact Or.inl (Or.inl (Or.inl hs))
  · exact Or.inl (Or.inl (Or.inl hs))
  · exact Or.inl (Or.inl (Or.inl hs'))

end Charts

/-! ### The parameters of the étale chart -/

section Regular

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **The parameters of the étale chart** (Volume 9, Lemma 5.10.1, part 3 of the handbook). Let `A` be a Noetherian local ring, let `P ∈ A[X]` be monic, and let `Q` be a prime of `A[X]/(P)` over the maximal ideal of `A` with `P' ∉ Q`. Let `t ∪ s` be a regular system of parameters of `A`, with `t` and `s` disjoint. Then the image of `t` in the localization at `Q` is part of a regular system of parameters, and this localization is a regular local ring.

The ring `A[X]/(P)` is standard étale over `A` at `Q`, so the maximal ideal of `A` generates the maximal ideal of the localization. The ring is free over `A`, so going down gives `dim A ≤ dim (A[X]/(P))_Q`. The squeeze `Singularity.isRegularSystemOfParameters_union_of_card_le` ends the proof. -/
theorem isPart_localization_adjoinRoot {P : A[X]} (hP : P.Monic) (Q : Ideal (AdjoinRoot P))
    [Q.IsPrime] (hQ : AdjoinRoot.mk P (derivative P) ∉ Q)
    (hp : Q.comap (algebraMap A (AdjoinRoot P)) = maximalIdeal A) {t s : Finset A}
    (hds : Disjoint t s) (hrs : IsRegularSystemOfParameters (t ∪ s)) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      IsPartOfRegularSystemOfParameters (t.image (algebraMap A (Localization.AtPrime Q))) := by
  set S := AdjoinRoot P
  set g : S := AdjoinRoot.mk P (derivative P)
  let E : StandardEtalePair A := ⟨P, hP, derivative P, ⟨1, 0, 1, by ring⟩⟩
  have h1 : Algebra.FormallyUnramified A (Localization.Away g) :=
    Algebra.FormallyUnramified.of_equiv E.equivAwayAdjoinRoot
  have h2 : Algebra.IsUnramifiedAt A Q :=
    (Algebra.basicOpen_subset_unramifiedLocus_iff (R := A) (f := g)).mpr h1
      (show (⟨Q, inferInstance⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.basicOpen g from hQ)
  set p := Q.comap (algebraMap A S) with hpdef
  have : Q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : Module.Free A S := Module.Free.of_basis (AdjoinRoot.powerBasis' hP).basis
  have : Module.Finite A S := (AdjoinRoot.powerBasis' hP).finite
  have : Algebra.EssFiniteType A S := inferInstance
  obtain ⟨-, hmax⟩ := (Algebra.isUnramifiedAt_iff_map_eq A p Q).mp h2
  have : IsNoetherianRing S := inferInstance
  have hht : p.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q]
    exact le_self_add
  rw [hp] at hht
  set B := Localization.AtPrime Q
  have hmax' : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    rw [← hp]
    exact hmax
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing Q.primeCompl B inferInstance
  set t' := t.image (algebraMap A B)
  set s' := s.image (algebraMap A B)
  have hspan : Ideal.span ((t' ∪ s' : Finset B) : Set B) = maximalIdeal B := by
    rw [← hmax', ← hrs.1, Ideal.map_span, ← Finset.image_union, Finset.coe_image]
  have hdim : (((t ∪ s).card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    rw [hrs.2, IsLocalization.AtPrime.ringKrullDim_eq_height Q B,
      ← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast hht
  have hc1 : t'.card ≤ t.card := Finset.card_image_le
  have hc2 : s'.card ≤ s.card := Finset.card_image_le
  have hts : (t ∪ s).card = t.card + s.card := Finset.card_union_of_disjoint hds
  obtain ⟨hd, hr, hcard, hdimB⟩ :=
    isRegularSystemOfParameters_union_of_card_le hdim hspan (by omega)
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, ⟨s', hd, hr⟩⟩
  have h3 : (maximalIdeal B).spanFinrank ≤ (t' ∪ s').card := by
    rw [← hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (t' ∪ s').finite_toSet).trans_eq
      (Set.ncard_coe_finset _)
  rw [← hr.2]
  exact_mod_cast h3

end Regular

/-! ### The étale chart -/

section Chart

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {E : IntermediateField k K}
  {V : ValuationSubring K} {β : K}

/-- **The étale chart** (Volume 9, Lemma 5.10.1, parts 3 and 4 of the handbook). Let `β` be an étale generator of `K` over `E` for `V`, and let `(A, D)` be a state of `E` for `V ∩ E` such that `A` contains the coefficients of the minimal polynomial of `β`. Then there are a state `(R, D')` of `K` for `V` and a ring map `ι : A → R` over `K` with `D' = ι(D)`, such that `R` contains `r(β)` for each polynomial `r` with coefficients in `A`. The ring `R` is the localization of `A[β]` at the center of `V`. -/
theorem exists_isState_of_isEtaleGenerator (hβ : IsEtaleGenerator E V β) {A : Subalgebra k E}
    {D : Finset A} (hA : IsState (V.comap (algebraMap E K)) A D)
    (hcoeff : ∀ n, (minpoly E β).coeff n ∈ A) :
    ∃ (R : Subalgebra k K) (ι : A →+* R), (∀ a : A, (ι a : K) = ((a : E) : K)) ∧
      IsState V R (D.image ι) ∧ ∀ r : E[X], (∀ n, r.coeff n ∈ A) → aeval β r ∈ R := by
  set V₀ := V.comap (algebraMap E K) with hV₀
  have hV0 : ∀ c : E, c ∈ V₀ ↔ (c : K) ∈ V := fun c => Iff.rfl
  obtain ⟨hreg, hfin, hfrac, hAV, hdom, hpart⟩ := hA
  let ι₀ : A →+* K := (algebraMap E K).comp (algebraMap A E)
  have hlift : ∀ r : E[X], (∀ n, r.coeff n ∈ A) → ∃ r' : A[X], r'.map (algebraMap A E) = r :=
    fun r hr => (mem_lifts r).mp
      ((lifts_iff_coeff_lifts (f := algebraMap A E) r).mpr fun n => ⟨⟨_, hr n⟩, rfl⟩)
  -- The minimal polynomial of `β` over `A`, and the map `A[X]/(P) → K`.
  obtain ⟨P, hPmap, -, hPmon⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A E) _).mpr fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
    (minpoly.monic hβ.isIntegral)
  have hev : ∀ r' : A[X], r'.eval₂ ι₀ β = aeval β (r'.map (algebraMap A E)) := by
    intro r'
    rw [aeval_def, eval₂_map]
  have hPz : P.eval₂ ι₀ β = 0 := by rw [hev, hPmap, minpoly.aeval]
  let φ : AdjoinRoot P →+* K := AdjoinRoot.lift ι₀ β hPz
  have hφmk : ∀ r' : A[X], φ (AdjoinRoot.mk P r') = r'.eval₂ ι₀ β := fun r' =>
    AdjoinRoot.lift_mk hPz r'
  have hinj0 : Function.Injective (algebraMap A E) := Subtype.val_injective
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨r', rfl⟩ := AdjoinRoot.mk_surjective y
    rw [hφmk] at hy
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hPmon]
    have hr0 : (r' %ₘ P).eval₂ ι₀ β = 0 := by
      have h1 := modByMonic_add_div r' P
      rw [← h1, eval₂_add, eval₂_mul, hPz, zero_mul, add_zero] at hy
      exact hy
    have hrdeg : (r' %ₘ P).degree < P.degree := degree_modByMonic_lt r' hPmon
    by_contra hne
    have hmne : (r' %ₘ P).map (algebraMap A E) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff hinj0]
    have h2 := minpoly.degree_le_of_ne_zero E β hmne (by rw [← hev]; exact hr0)
    rw [← hPmap, degree_map_eq_of_injective hinj0, degree_map_eq_of_injective hinj0] at h2
    exact absurd hrdeg (not_lt.mpr h2)
  have hevmem : ∀ R : Subring K, (∀ a, ι₀ a ∈ R) → β ∈ R → ∀ r' : A[X], r'.eval₂ ι₀ β ∈ R := by
    intro R hR hβR r'
    rw [eval₂_eq_sum_range]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hR _) (Subring.pow_mem _ hβR _)
  have hφV : ∀ y, φ y ∈ V := by
    intro y
    obtain ⟨r', rfl⟩ := AdjoinRoot.mk_surjective y
    rw [hφmk]
    exact hevmem V.toSubring (fun a => hAV a) hβ.mem r'
  -- The center `Q` of `V` on `A[X]/(P)`. It lies over the maximal ideal of `A`, and `P'(β) ∉ Q`.
  set Q : Ideal (AdjoinRoot P) := (maximalIdeal V).comap (φ.codRestrict V hφV) with hQ
  have hmemQ : ∀ y, y ∈ Q ↔ V.valuation (φ y) < 1 := fun y =>
    V.valuation_lt_one_iff ⟨φ y, hφV y⟩
  have hQd : AdjoinRoot.mk P (derivative P) ∉ Q := by
    rw [hmemQ, hφmk, hev, ← derivative_map, hPmap, hβ.valuation_derivative]
    exact lt_irrefl _
  have hlt : ∀ c : E, V₀.valuation c < 1 ↔ V.valuation (c : K) < 1 := by
    intro c
    have h1 : ((c⁻¹ : E) : K) = (c : K)⁻¹ := map_inv₀ (algebraMap E K) c
    have h2 : (c : K) = 0 ↔ c = 0 := ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
    rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, hV0, h1, h2]
  have hcomap : Q.comap (algebraMap A (AdjoinRoot P)) = maximalIdeal A := by
    ext a
    rw [Ideal.mem_comap, hmemQ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hab : ι₀ a * ι₀ b = 1 := by rw [← map_mul, hb, map_one]
      have h1 := valuation_eq_one_of_mul_eq_one (V := V) (hAV a) (hAV b) hab
      exact absurd h1 h.ne
    · intro hu
      exact (hlt _).mp (hdom a hu)
  -- The ring `R`: the localization of `A[β]` at the center of `V`.
  let R : Subalgebra k K :=
    { centerSubring V φ.range with
      algebraMap_mem' := fun c => le_centerSubring _
        ⟨AdjoinRoot.of P (algebraMap k A c), by rw [AdjoinRoot.lift_of]; rfl⟩ }
  have hmemR : ∀ x : K, x ∈ R ↔ x ∈ centerSubring V φ.range := fun x => Iff.rfl
  have hφR : ∀ y, φ y ∈ R := fun y => le_centerSubring _ ⟨y, rfl⟩
  -- `K` is the fraction field of `R`.
  have hfracR : IsFractionRing R K := by
    refine IsFractionRing.of_field R K fun y => ?_
    have hy : y ∈ Algebra.adjoin E {β} := by
      rw [hβ.algebra_adjoin_eq_top]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) r
    set r' := IsLocalization.integerNormalization (nonZeroDivisors A) r
    have hb0 : ι₀ b ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hbM (Subtype.ext (Subtype.ext h0))
    have key : r'.eval₂ ι₀ β = ι₀ b * aeval β r := by
      rw [hev, hb, Subalgebra.smul_def, map_smul, Algebra.smul_def]
      rfl
    refine ⟨⟨r'.eval₂ ι₀ β, ?_⟩, ⟨ι₀ b, ?_⟩, ?_⟩
    · rw [← hφmk]
      exact hφR _
    · have := hφR (AdjoinRoot.of P b)
      rwa [AdjoinRoot.lift_of] at this
    · change aeval β r = r'.eval₂ ι₀ β / ι₀ b
      rw [key, mul_div_cancel_left₀ _ hb0]
  let j : AdjoinRoot P →+* R := φ.codRestrict R hφR
  let _ : Algebra (AdjoinRoot P) R := j.toAlgebra
  have hrangeV : φ.range ≤ V.toSubring := by
    rintro y ⟨y', rfl⟩
    exact hφV y'
  have hRV : ∀ x ∈ R, x ∈ V := fun x hx => centerSubring_le_toSubring hrangeV hx
  have hRinv : ∀ x ∈ R, V.valuation x = 1 → x⁻¹ ∈ R := fun x hx hx1 =>
    inv_mem_centerSubring hx hx1
  -- `R` is the localization of `A[X]/(P)` at `Q`.
  have hloc : IsLocalization Q.primeCompl R := by
    refine (isLocalization_iff Q.primeCompl R).mpr ⟨fun a => ?_, fun w => ?_,
      fun {a b} hab => ⟨1, ?_⟩⟩
    · have ha1 : V.valuation (φ a) = 1 := by
        have h2 := a.2
        rw [Ideal.mem_primeCompl_iff, hmemQ] at h2
        exact le_antisymm (V.valuation_le_one ⟨_, hφV a⟩) (not_lt.mp h2)
      have ha0 : φ a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at ha1
        exact zero_ne_one ha1
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv _ (hφR a) ha1⟩, Subtype.ext ?_⟩
      change φ a * (φ a)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc1, hz⟩ := mem_centerSubring.mp ((hmemR _).mp w.2)
      obtain ⟨b', rfl⟩ := RingHom.mem_range.mp hb
      obtain ⟨c', rfl⟩ := RingHom.mem_range.mp hc
      have hcq : c' ∈ Q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmemQ, hc1]
        exact lt_irrefl _
      exact ⟨(b', ⟨c', hcq⟩), Subtype.ext hz⟩
    · have hab' : φ a = φ b := congrArg (fun t : R => (t : K)) hab
      rw [hφinj hab']
  let e : Localization.AtPrime Q ≃ₐ[AdjoinRoot P] R :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) R
  -- The map `ι : A → R`.
  let ι : A →+* R := j.comp (algebraMap A (AdjoinRoot P))
  have hι : ∀ a : A, (ι a : K) = ((a : E) : K) := by
    intro a
    change φ (algebraMap A (AdjoinRoot P) a) = _
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    rfl
  have heι : ∀ a : A, e (algebraMap A (Localization.AtPrime Q) a) = ι a := by
    intro a
    change e (algebraMap (AdjoinRoot P) (Localization.AtPrime Q)
      (algebraMap A (AdjoinRoot P) a)) = ι a
    rw [e.commutes]
    rfl
  -- The parameters.
  obtain ⟨s, hds, hrs⟩ := hpart
  obtain ⟨hregQ, hpartQ⟩ := isPart_localization_adjoinRoot hPmon Q hQd hcomap hds hrs
  have hregR : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have hpartR : IsPartOfRegularSystemOfParameters (D.image ι) := by
    refine cast ?_ (hpartQ.map e.toRingEquiv)
    congr 1
    ext x
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (heι a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, heι a⟩
  -- `R` is essentially of finite type over `k`.
  have hscalar : IsScalarTower k (AdjoinRoot P) R := by
    refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
    change algebraMap k K c = φ (algebraMap k (AdjoinRoot P) c)
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, AdjoinRoot.lift_of]
    rfl
  have hfinS : Module.Finite A (AdjoinRoot P) := (AdjoinRoot.powerBasis' hPmon).finite
  have hfinR : Algebra.EssFiniteType k R := by
    have : IsScalarTower k A (AdjoinRoot P) := IsScalarTower.of_algebraMap_eq fun c => by
      rw [AdjoinRoot.algebraMap_eq', AdjoinRoot.algebraMap_eq]
      rfl
    have : Algebra.EssFiniteType k (AdjoinRoot P) := Algebra.EssFiniteType.comp k A _
    have : Algebra.EssFiniteType (AdjoinRoot P) R := .of_isLocalization R Q.primeCompl
    exact Algebra.EssFiniteType.comp k (AdjoinRoot P) R
  refine ⟨R, ι, hι, ⟨hregR, hfinR, hfracR, fun a => hRV a a.2, fun a ha => ?_, hpartR⟩,
    fun r hr => ?_⟩
  · refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (hRV a a.2)) fun ha1 => ha ?_
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv a a.2 ha1⟩, Subtype.ext ?_⟩
    have ha0 : (a : K) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at ha1
      exact zero_ne_one ha1
    change (a : K) * (a : K)⁻¹ = 1
    exact mul_inv_cancel₀ ha0
  · obtain ⟨r', rfl⟩ := hlift r hr
    rw [← hev, ← hφmk]
    exact hφR _

end Chart

/-! ### The transfer -/

/-- The coefficients in `Polynomial.coeffs` are not zero. -/
theorem ne_zero_of_mem_coeffs' {R : Type*} [Semiring R] {r : R[X]} {c : R} (hc : c ∈ r.coeffs) :
    c ≠ 0 := by
  obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
  exact mem_support_iff.mp hn

section Transfer

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {E : IntermediateField k K}
  {V : ValuationSubring K}

/-- **The transfer of the property M** (Volume 9, Theorem 5.10.3 of the handbook). Let `E` be a subfield of `K` that contains `k`, such that `K/E` is finite and separable and `E` is dense in `K` for `V`. If `E` has the property M for `V ∩ E`, then `K` has the property M for `V`. -/
theorem hasPropertyM_of_denseSubfield [FiniteDimensional E K] [Algebra.IsSeparable E K]
    (hE : DenseSubfield V.valuation E.toSubfield)
    (hM : HasPropertyM k (V.comap (algebraMap E K))) : HasPropertyM k V := by
  obtain ⟨β, hβ⟩ := T1EtaleLift.exists_isEtaleGenerator hE
  set V₀ := V.comap (algebraMap E K) with hV₀
  refine hasPropertyM_of_forall_finset fun S hS => ?_
  -- Step 1. An approximation `c s ∈ E` of each `s`, with `v(s - c s) < v(s)`.
  have hc : ∀ s : K, ∃ c : E, s ≠ 0 → (c : K) ≠ 0 ∧ V.valuation (s - c) < V.valuation s := by
    intro s
    by_cases hs : s = 0
    · exact ⟨0, fun h => absurd hs h⟩
    · obtain ⟨c, hcE, hlt, hv⟩ := DenseSubfield.exists_valuation_sub_lt hE hs
      refine ⟨⟨c, hcE⟩, fun _ => ⟨fun h0 => ?_, hlt⟩⟩
      change c = 0 at h0
      rw [h0, map_zero] at hv
      exact hs ((map_eq_zero _).mp hv.symm)
  choose c hc using hc
  -- Step 2. The quotient `u s = s / c s` has value 1, and it is `p(β) / q(β)`.
  have hu1 : ∀ s ∈ S, V.valuation (s / c s) = 1 := by
    intro s hs
    obtain ⟨hc0, hlt⟩ := hc s (hS s hs)
    have h1 : s / c s - 1 = (s - c s) / c s := by field_simp
    have hlt' : V.valuation (s / c s - 1) < 1 := by
      rw [h1, map_div₀, div_lt_one₀ (V.valuation.pos_iff.mpr hc0)]
      -- `v(c s) = v(s)`
      have hcs : V.valuation (c s : K) = V.valuation s := by
        have h2 : (c s : K) = s - (s - c s) := by ring
        rw [h2, Valuation.map_sub_eq_of_lt_left _ hlt]
      rw [hcs]
      exact hlt
    have h3 : s / c s = 1 + (s / c s - 1) := by ring
    rw [h3, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hpq : ∀ s : K, ∃ p q : E[X], s ∈ S → (∀ i, ((p.coeff i : E) : K) ∈ V) ∧
      (∀ i, ((q.coeff i : E) : K) ∈ V) ∧ V.valuation (aeval β q) = 1 ∧
      s / c s * aeval β q = aeval β p := by
    intro s
    by_cases hs : s ∈ S
    · have huV : s / c s ∈ V := (V.valuation_le_one_iff _).mp (hu1 s hs).le
      obtain ⟨p, q, hp, hq, hv, he⟩ := hβ.exists_mul_eq huV
      exact ⟨p, q, fun _ => ⟨hp, hq, hv, he⟩⟩
    · exact ⟨0, 0, fun h => absurd h hs⟩
  choose p q hpq using hpq
  -- Step 3. One use of M(`E`).
  set T : Finset E := S.image c ∪ (minpoly E β).coeffs ∪
    S.biUnion (fun s => (p s).coeffs ∪ (q s).coeffs) ∪ {1} with hT
  have hT0 : ∀ t ∈ T, t ≠ 0 := by
    intro t ht
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_singleton] at ht
    rcases ht with ((⟨s, hs, rfl⟩ | ht) | ⟨s, -, ht | ht⟩) | rfl
    · exact fun h0 => (hc s (hS s hs)).1 (by rw [h0]; rfl)
    · exact ne_zero_of_mem_coeffs' ht
    · exact ne_zero_of_mem_coeffs' ht
    · exact ne_zero_of_mem_coeffs' ht
    · exact one_ne_zero
  have h1T : (1 : E) ∈ T := by simp [hT]
  obtain ⟨A₀, D₀, h₀⟩ := hM.exists_isState
  obtain ⟨A, D, ⟨hA, -, -⟩, hmono, hord⟩ := hM.2 A₀ D₀ h₀ T hT0
  have hcoeffA : ∀ r : E[X], r.coeffs ⊆ T → (∀ n, ((r.coeff n : E) : K) ∈ V) →
      ∀ n, r.coeff n ∈ A := by
    intro r hrT hrV n
    by_cases hn : r.coeff n = 0
    · rw [hn]
      exact zero_mem A
    · have hnT : r.coeff n ∈ T := hrT (coeff_mem_coeffs hn)
      exact hA.mem_of_dividesIn (hrV n) (hT0 _ hnT) (hord _ hnT 1 h1T)
  have hPT : (minpoly E β).coeffs ⊆ T := fun t ht => by
    simp only [hT, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr ht))
  have hpT : ∀ s ∈ S, (p s).coeffs ⊆ T := fun s hs t ht => by
    simp only [hT, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨s, hs, Or.inl ht⟩)
  have hqT : ∀ s ∈ S, (q s).coeffs ⊆ T := fun s hs t ht => by
    simp only [hT, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨s, hs, Or.inr ht⟩)
  have hcT : ∀ s ∈ S, c s ∈ T := fun s hs => by
    simp only [hT, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩))
  -- Step 4. The étale chart.
  obtain ⟨R, ι, hι, hR, hRaeval⟩ :=
    exists_isState_of_isEtaleGenerator hβ hA (hcoeffA _ hPT hβ.coeff_mem)
  have hιinj : Function.Injective ι := fun a b hab => by
    have h := congrArg (fun x : R => (x : K)) hab
    simp only [hι] at h
    exact Subtype.ext (Subtype.ext h)
  -- Step 5. Each `u s` is in `R` and has an inverse in `R`.
  have huR : ∀ s ∈ S, s / c s ∈ R := by
    intro s hs
    obtain ⟨hp, hq, hv, he⟩ := hpq s hs
    have hpR := hRaeval (p s) (hcoeffA _ (hpT s hs) hp)
    have hqR := hRaeval (q s) (hcoeffA _ (hqT s hs) hq)
    have hq0 : aeval β (q s) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hv
      exact zero_ne_one hv
    have : s / c s = aeval β (p s) * (aeval β (q s))⁻¹ := by
      rw [← he, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    rw [this]
    exact mul_mem hpR (hR.inv_mem hqR hv)
  have huinv : ∀ s ∈ S, (s / c s)⁻¹ ∈ R := fun s hs => hR.inv_mem (huR s hs) (hu1 s hs)
  refine ⟨R, D.image ι, hR, fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · -- Step 6. The monomials.
    obtain ⟨w, hw, a, ha⟩ := hmono (c s) (hcT s hs)
    have hcK : ((c s : E) : K) = ((w : E) : K) * ∏ x ∈ D, ((x : E) : K) ^ a x := by
      have := congrArg (algebraMap E K) ha
      simp only [map_mul, map_prod, map_zpow₀] at this
      exact this
    have hunit : IsUnit (⟨s / c s, huR s hs⟩ : R) :=
      hR.isUnit_of_valuation_eq_one (a := ⟨s / c s, huR s hs⟩) (hu1 s hs)
    refine ⟨⟨s / c s, huR s hs⟩ * ι w, hunit.mul (hw.map ι), a ∘ Function.invFun ι, ?_⟩
    rw [Finset.prod_image fun x _ y _ h => hιinj h]
    have hprod : ∏ x ∈ D, ((ι x : R) : K) ^ (a ∘ Function.invFun ι) (ι x) =
        ∏ x ∈ D, ((x : E) : K) ^ a x := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Function.comp_apply, Function.leftInverse_invFun hιinj x, hι]
    rw [hprod, Subalgebra.coe_mul, hι, mul_assoc, ← hcK]
    have hc0 := (hc s (hS s hs)).1
    change s = s / c s * c s
    rw [div_mul_cancel₀ _ hc0]
  · -- Step 6. The order by divisibility.
    have hc0 := (hc s (hS s hs)).1
    have hc0' := (hc s' (hS s' hs')).1
    have hs0 := hS s hs
    have hs0' := hS s' hs'
    have key : ∀ x ∈ S, ∀ y ∈ S, DividesIn A (c x) (c y) → DividesIn R x y := by
      intro x hx y hy hxy
      have hcx := (hc x (hS x hx)).1
      have hcy := (hc y (hS y hy)).1
      have hx0 := hS x hx
      have hm : ((c y / c x : E) : K) ∈ R := by
        have := (ι ⟨_, hxy⟩).2
        rwa [hι] at this
      have heq : y / x = y / c y * (x / c x)⁻¹ * ((c y / c x : E) : K) := by
        rw [IntermediateField.coe_div]
        field_simp
      show y / x ∈ R
      rw [heq]
      exact mul_mem (mul_mem (huR y hy) (huinv x hx)) hm
    rcases hord (c s) (hcT s hs) (c s') (hcT s' hs') with h | h
    · exact Or.inl (key s hs s' hs' h)
    · exact Or.inr (key s' hs' s hs h)

/-- **The hypothesis `Transfer` holds** (Volume 9, Theorem 5.10.3 of the handbook). This proves the field `transfer` of `Singularity.T2Assembly.T2Hypotheses`. -/
theorem transfer_holds (p : ℕ) : T2Assembly.Transfer.{u} p := by
  intro k K _ _ _ _ _ V _ _ _ _ _ E hfd hsep hE hM
  exact hasPropertyM_of_denseSubfield hE hM

end Transfer

end T2Transfer

end Singularity
