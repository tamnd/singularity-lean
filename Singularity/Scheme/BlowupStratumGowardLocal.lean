/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonClosed
import Singularity.Link.SkeletonRetraction

/-!
# Proposition 6.3.7(4): the local invariants of Goward's theorem

This file prepares the proof of Proposition 6.3.7(4) of Volume 10 of the handbook, Goward's theorem: a monomial ideal along an snc divisor on a quasi-compact regular scheme becomes invertible after finitely many blowups of strata. The proof compares two invertible ideals `π_a` and `π_b` with the same support `D`, both monomial along `D`, so both snc pairs. Their difference along a component `D_i` of `D` is the integer `c_i = m_i(π_a) - m_i(π_b)`. A Goward centre is the generic point `η` of a codimension two stratum `D_k ∩ D_l` with `c_k > 0 > c_l`; its weight is the pair `(max(|c_k|, |c_l|), min(|c_k|, |c_l|))` in the lexicographic order. Blowing up a Goward centre of largest weight lowers the multiset of weights of the Goward centres, and when there is no Goward centre, `π_a` and `π_b` are comparable at every point.

The local facts proved here are:

* The components of the boundary, the strata and local equations depend only on the support of `π`.
* The multiplicity `m_D` of an snc pair along a component `D` is the same at all points of `D` (`boundaryMultiplicity_eq_of_specializes`).
* A point `x` is the generic point of a stratum if and only if some component passes through `x` and `dim 𝒪_{X,x}` is the number of components through `x` (`isStratumPoint_iff_ringKrullDim`).
* For every nonempty set `S` of components through `x`, there is the generic point of a stratum that specializes to `x`, with exactly the components in `S` through it (`IsLocalEquations.exists_isStratumPoint_of_subset`).
* The weights and their arithmetic, the Goward centres, the multiset of their weights, and comparability when there is no Goward centre (`stalkIdeal_le_or_le_of_forall_not_isGowardTriple`).

## Main definitions

* `Singularity.multDiff`: the difference `c_D(x) = m_D(π_a) - m_D(π_b)` at `x`.
* `Singularity.gowardValue`: the weight `(max(|a|, |b|), min(|a|, |b|))` of a pair of integers.
* `Singularity.IsGowardTriple`: a Goward centre `η` with its components `D` and `D'`, `c_D > 0 > c_{D'}`.
* `Singularity.gowardMeasure`: the multiset of the weights of the Goward centres.

## Main results

* `Singularity.boundaryMultiplicity_eq_of_specializes`: the multiplicity along a component is constant on it.
* `Singularity.isStratumPoint_iff_ringKrullDim`: the dimension criterion for the generic point of a stratum.
* `Singularity.IsLocalEquations.exists_isStratumPoint_of_subset`: the stratum with a given set of components near a point.
* `Singularity.gowardValue_add_lt_of_pos`, `Singularity.gowardValue_add_lt_of_neg`: the weights after a blowup drop.
* `Singularity.stalkIdeal_le_or_le_of_forall_not_isGowardTriple`: without Goward centres, the two ideals are comparable at every point.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

/-- Let `p` be a prime of a domain and `b` an element not divisible by `p`. The largest `n` with `(p^m b) ⊆ (p)^n` is `m`. -/
theorem sSup_setOf_span_pow_mul_le {R : Type*} [CommRing R] [IsDomain R] {p b : R} (hp : Prime p)
    (hb : ¬ p ∣ b) (m : ℕ) :
    sSup {n | Ideal.span {p ^ m * b} ≤ Ideal.span {p} ^ n} = m := by
  have hset : {n | Ideal.span {p ^ m * b} ≤ Ideal.span {p} ^ n} = Set.Iic m := by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_Iic, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton]
    constructor
    · intro h
      exact (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp (hp.pow_dvd_of_dvd_mul_right n hb h)
    · intro h
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  rw [hset, csSup_Iic]

variable {X : Scheme.{u}} {π π' : X.IdealSheafData}

section Support

/-- The components of the boundary depend only on its support. -/
theorem boundaryComponents_congr (h : π.support = π'.support) :
    boundaryComponents π = boundaryComponents π' := by
  unfold boundaryComponents
  rw [h]

/-- The components through a point depend only on the support of the boundary. -/
theorem componentsThrough_congr (h : π.support = π'.support) :
    componentsThrough π = componentsThrough π' := by
  funext x
  unfold componentsThrough
  rw [boundaryComponents_congr h]

/-- The strata depend only on the support of the boundary. -/
theorem isStratumPoint_congr (h : π.support = π'.support) {η : X} :
    IsStratumPoint π η ↔ IsStratumPoint π' η := by
  unfold IsStratumPoint
  rw [componentsThrough_congr h]

/-- Local equations of the components depend only on the support of the boundary. -/
theorem isLocalEquations_congr (h : π.support = π'.support) {x : X} {T : Finset (Set X)}
    {z : T → X.presheaf.stalk x} : IsLocalEquations π x T z ↔ IsLocalEquations π' x T z := by
  unfold IsLocalEquations
  rw [componentsThrough_congr h]

end Support

variable [IsLocallyNoetherian X]

/-- An snc pair has finitely many components through each point. -/
theorem finite_componentsThrough (hπ : IsSncPair π) (x : X) : (componentsThrough π x).Finite := by
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations x
  rw [← hz.1]
  exact T.finite_toSet

/-- Let `(X, π)` be an snc pair, `x'` a generization of `x` and `D` a component through `x'`. The multiplicity of `π` along `D` read at `x'` is the one read at `x`.

Let `z_i` be local equations at `x`. Their images `z'_i` in `𝒪_{X,x'}` generate the stalks at `x'` of the ideals of the components. The image `p` of the equation of `D` is a prime, and it divides no other `z'_i`: otherwise the stalk of the ideal of `D_i` would lie in that of `D`, and `D ⊆ D_i`. So `π_{x'} = (p^{m_D(x)} b)` with `p ∤ b`. -/
theorem boundaryMultiplicity_eq_of_specializes (hπ : IsSncPair π) {x' x : X} (h : x' ⤳ x)
    {D : Set X} (hD : D ∈ componentsThrough π x') :
    boundaryMultiplicity π x' D = boundaryMultiplicity π x D := by
  classical
  have hDx : D ∈ componentsThrough π x :=
    ⟨hD.1, h.mem_closed (isClosed_of_mem_boundaryComponents hD.1) hD.2⟩
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations x
  have hDT : D ∈ T := by
    rw [← Finset.mem_coe, hz.1]
    exact hDx
  set φ := (X.presheaf.stalkSpecializes h).hom with hφ
  have := hπ.isRegularScheme x'
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x')
  have hI : ∀ i : T, stalkIdeal (componentIdeal i.1) x' = Ideal.span {φ (z i)} := fun i => by
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hz.2 i, Ideal.map_span, Set.image_singleton]
  have hID : stalkIdeal (componentIdeal D) x' = Ideal.span {φ (z ⟨D, hDT⟩)} := hI ⟨D, hDT⟩
  -- the image of the equation of `D` is a prime
  have hp : Prime (φ (z ⟨D, hDT⟩)) := by
    obtain ⟨T', z', hz'⟩ := hπ.exists_isLocalEquations x'
    have hDT' : D ∈ T' := by
      rw [← Finset.mem_coe, hz'.1]
      exact hD
    obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz'.exists_isRegularSystemOfParameters hπ
    have h1 : Associated (φ (z ⟨D, hDT⟩)) (z' ⟨D, hDT'⟩) :=
      Ideal.span_singleton_eq_span_singleton.mp (by rw [← hID, hz'.2 ⟨D, hDT'⟩])
    exact (h1.trans (hassoc _)).symm.prime (hs.prime (hσs _))
  -- it divides no other local equation
  have hb : ¬ φ (z ⟨D, hDT⟩) ∣
      ∏ i ∈ Finset.univ.erase ⟨D, hDT⟩, φ (z i) ^ boundaryMultiplicity π x i.1 := by
    rw [hp.dvd_finsetProd_iff]
    rintro ⟨i, hi, hdvd⟩
    have hcl : ∀ j : T, IsClosed j.1 := fun j =>
      isClosed_of_mem_boundaryComponents (hz.mem_componentsThrough j).1
    have hDmax : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D := hD.1
    have himax : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) i.1 :=
      (hz.mem_componentsThrough i).1
    have hsub : D ⊆ i.1 := subset_of_stalkIdeal_vanishingIdeal_le (Z := ⟨D, hcl ⟨D, hDT⟩⟩)
      (Z' := ⟨i.1, hcl i⟩) hDmax.prop.1 hD.2 (by
        rw [← componentIdeal_eq_vanishingIdeal (hcl i),
          ← componentIdeal_eq_vanishingIdeal (hcl ⟨D, hDT⟩), hI, hI]
        exact Ideal.span_singleton_le_span_singleton.mpr (hp.dvd_of_dvd_pow hdvd))
    exact Finset.ne_of_mem_erase hi (Subtype.ext (hDmax.eq_of_subset himax.prop hsub).symm)
  have hx : stalkIdeal π x' = Ideal.span {(φ (z ⟨D, hDT⟩) ^ boundaryMultiplicity π x D *
      ∏ i ∈ Finset.univ.erase ⟨D, hDT⟩, φ (z i) ^ boundaryMultiplicity π x i.1)} := by
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hz.stalkIdeal_eq_span_prod_pow hπ, Ideal.map_span,
      Set.image_singleton, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨D, hDT⟩),
      map_mul, map_pow, map_prod]
    simp only [map_pow, hφ]
  change sSup {n | stalkIdeal π x' ≤ stalkIdeal (componentIdeal D) x' ^ n} = _
  rw [hx, hID]
  exact sSup_setOf_span_pow_mul_le hp hb _

/-- An snc pair has at most `dim 𝒪_{X,x}` components through `x`: their local equations are, up to units, distinct members of a regular system of parameters. -/
theorem ncard_componentsThrough_le_ringKrullDim (hπ : IsSncPair π) (x : X) :
    ((componentsThrough π x).ncard : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations x
  obtain ⟨s, hs, σ, hinj, hσs, -, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have hts : Finset.univ.image σ ⊆ s := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hσs i
  have hcard := Finset.card_le_card hts
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard
  rw [← hz.1, Set.ncard_coe_finset, ← hs.2]
  exact_mod_cast hcard

/-- A criterion for the generic point of a stratum: if some component passes through `x` and `dim 𝒪_{X,x}` is at most the number of components through `x`, then `x` is the generic point of a stratum. The local equations at `x` are, up to units, distinct members of a regular system of parameters, which has `dim 𝒪_{X,x}` members, so they generate the maximal ideal. -/
theorem isStratumPoint_of_ringKrullDim_le [NoetherianSpace X] (hπ : IsSncPair π) {x : X}
    (hne : (componentsThrough π x).Nonempty)
    (hd : ringKrullDim (X.presheaf.stalk x) ≤ (componentsThrough π x).ncard) :
    IsStratumPoint π x := by
  classical
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations x
  obtain ⟨s, hs, σ, hinj, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  have hT : T.Nonempty := by
    rw [← Finset.coe_nonempty, hz.1]
    exact hne
  have hts : Finset.univ.image σ ⊆ s := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hσs i
  have hcard : s.card ≤ (Finset.univ.image σ).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    have h2 : (s.card : WithBot ℕ∞) ≤ (T.card : WithBot ℕ∞) := by
      rw [hs.2, ← Set.ncard_coe_finset, hz.1]
      exact hd
    exact_mod_cast h2
  have heq := Finset.eq_of_subset_of_card_le hts hcard
  have hJ : Ideal.span (Set.range z) = Ideal.span (Set.range σ) := by
    rw [Ideal.span, Ideal.span, Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup]
    refine iSup_congr fun i => ?_
    rw [← Ideal.span, ← Ideal.span, Ideal.span_singleton_eq_span_singleton]
    exact hassoc i
  refine hz.isStratumPoint hπ hT ?_
  rw [hJ, ← hs.1, ← heq, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The dimension criterion for the generic point of a stratum: `x` is the generic point of a stratum if and only if some component passes through `x` and `dim 𝒪_{X,x}` is the number of components through `x`. -/
theorem isStratumPoint_iff_ringKrullDim [NoetherianSpace X] (hπ : IsSncPair π) {x : X} :
    IsStratumPoint π x ↔ (componentsThrough π x).Nonempty ∧
      ringKrullDim (X.presheaf.stalk x) = (componentsThrough π x).ncard := by
  refine ⟨fun hη => ⟨hη.1, ?_⟩, fun h => isStratumPoint_of_ringKrullDim_le hπ h.1 h.2.le⟩
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations x
  rw [(hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη).2, ← hz.1, Set.ncard_coe_finset,
    Fintype.card_coe]

namespace IsLocalEquations

variable {x : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk x}

/-- Let `z_i`, `i ∈ T_x`, be local equations at `x` of an snc pair, and `S ⊆ T_x` a nonempty set of components through `x`. There is the generic point `θ` of a stratum, a generization of `x`, with exactly the components in `S` through it.

The `z_i` with `i ∈ S` are, up to units, part of a regular system of parameters, so they generate a prime `P` of `𝒪_{X,x}` of height at most `|S|`. Its point `θ` of `X` lies on the components in `S`, and `dim 𝒪_{X,θ} = ht P ≤ |S|`. Since an snc pair has at most `dim 𝒪_{X,θ}` components through `θ`, these are the components in `S`, and the dimension criterion applies. -/
theorem exists_isStratumPoint_of_subset [NoetherianSpace X] (hπ : IsSncPair π)
    (hz : IsLocalEquations π x T z) {S : Finset (Set X)} (hST : S ⊆ T) (hS : S.Nonempty) :
    ∃ θ, θ ⤳ x ∧ IsStratumPoint π θ ∧ componentsThrough π θ = S := by
  classical
  obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  let ι : S → T := fun j => ⟨j.1, hST j.2⟩
  set P := Ideal.span (Set.range (z ∘ ι)) with hPdef
  have hPσ : P = Ideal.span (Set.range (σ ∘ ι)) := by
    rw [hPdef, Ideal.span, Ideal.span, Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup]
    refine iSup_congr fun j => ?_
    rw [← Ideal.span, ← Ideal.span, Ideal.span_singleton_eq_span_singleton]
    exact hassoc (ι j)
  -- the ideal `P` is prime
  have hP : P.IsPrime := by
    have himg : (fun a : s => (a : X.presheaf.stalk x)) ''
        {a : s | (a : X.presheaf.stalk x) ∈ Set.range (σ ∘ ι)} = Set.range (σ ∘ ι) := by
      ext b
      refine ⟨fun ⟨a, ha, hab⟩ => hab ▸ ha, fun hb => ⟨⟨b, ?_⟩, hb, rfl⟩⟩
      obtain ⟨j, rfl⟩ := hb
      exact hσs (ι j)
    have hrange : Ideal.span (Set.range fun a : s => (a : X.presheaf.stalk x)) =
        maximalIdeal (X.presheaf.stalk x) := by
      rw [← hs.1]
      congr 1
      ext b
      simp
    have hcard : ringKrullDim (X.presheaf.stalk x) = Fintype.card s := by
      rw [Fintype.card_coe]
      exact hs.2.symm
    rw [hPσ, ← himg]
    exact (Algebra.isPrime_and_height_span_image _ hrange hcard _).1
  have hPh : P.height ≤ Fintype.card S := Algebra.height_span_range_le_card _ hP.ne_top
  -- its point `θ`
  obtain ⟨θ, h, hc, -, -⟩ := exists_specializes_comap_maximalIdeal x P
  set φ := (X.presheaf.stalkSpecializes h).hom with hφ
  have hcθ : X.fromSpecStalk x (Spec.map (X.presheaf.stalkSpecializes h)
      (closedPoint (X.presheaf.stalk θ))) = θ :=
    (congrArg (fun g : Spec (X.presheaf.stalk θ) ⟶ X => g (closedPoint _))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)).trans Scheme.fromSpecStalk_closedPoint
  have hmem : ∀ j : S, θ ∈ j.1 := fun j => by
    rw [show j.1 = (ι j).1 from rfl, ← hcθ, hz.fromSpecStalk_mem_iff]
    change z (ι j) ∈ (maximalIdeal (X.presheaf.stalk θ)).comap φ
    rw [hc]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hSθ : (S : Set (Set X)) ⊆ componentsThrough π θ := fun D hD =>
    ⟨(hz.mem_componentsThrough (ι ⟨D, hD⟩)).1, hmem ⟨D, hD⟩⟩
  -- `dim 𝒪_{X,θ} = ht P`
  have hdim : ringKrullDim (X.presheaf.stalk θ) = P.height := by
    let := φ.toAlgebra
    have := isLocalization_atPrime_stalkSpecializes h P hc
    exact IsLocalization.AtPrime.ringKrullDim_eq_height P _
  have hdS : ringKrullDim (X.presheaf.stalk θ) ≤ S.card := by
    rw [hdim]
    have : P.height ≤ S.card := by rwa [Fintype.card_coe] at hPh
    exact_mod_cast this
  have hle : (componentsThrough π θ).ncard ≤ S.card := by
    have := (ncard_componentsThrough_le_ringKrullDim hπ θ).trans hdS
    exact_mod_cast this
  have heq : (S : Set (Set X)) = componentsThrough π θ :=
    Set.eq_of_subset_of_ncard_le hSθ (by rwa [Set.ncard_coe_finset])
      (finite_componentsThrough hπ θ)
  refine ⟨θ, h, isStratumPoint_of_ringKrullDim_le hπ ?_ ?_, heq.symm⟩
  · rw [← heq]
    exact hS
  · rw [← heq, Set.ncard_coe_finset]
    exact hdS

end IsLocalEquations

section Goward

variable (πa πb : X.IdealSheafData)

/-- The difference `c_D(x) = m_D(π_a) - m_D(π_b)` of the multiplicities of two ideals along `D`, read at `x`. -/
noncomputable def multDiff (x : X) (D : Set X) : ℤ :=
  (boundaryMultiplicity πa x D : ℤ) - boundaryMultiplicity πb x D

/-- A Goward centre for the pair `(π_a, π_b)`, with its two components: `t = (η, D, D')` where `η` is the generic point of a stratum of `π_a` whose components are exactly `D` and `D'`, with `c_D(η) > 0 > c_{D'}(η)`. -/
def IsGowardTriple (t : X × Set X × Set X) : Prop :=
  IsStratumPoint πa t.1 ∧ componentsThrough πa t.1 = {t.2.1, t.2.2} ∧
    0 < multDiff πa πb t.1 t.2.1 ∧ multDiff πa πb t.1 t.2.2 < 0

end Goward

/-- The weight `(max(|a|, |b|), min(|a|, |b|))` of a pair of integers, in the lexicographic order. -/
def gowardValue (a b : ℤ) : ℕ ×ₗ ℕ :=
  toLex (max a.natAbs b.natAbs, min a.natAbs b.natAbs)

/-- The weight is symmetric. -/
theorem gowardValue_comm (a b : ℤ) : gowardValue a b = gowardValue b a := by
  rw [gowardValue, gowardValue, max_comm, min_comm]

/-- The weight is strictly monotone in each argument for the absolute value. -/
theorem gowardValue_lt_of_natAbs_lt {a b : ℤ} (c : ℤ) (h : a.natAbs < b.natAbs) :
    gowardValue a c < gowardValue b c := by
  rw [gowardValue, gowardValue, Prod.Lex.toLex_lt_toLex]
  dsimp only
  omega

/-- If `b < 0 < a + b`, then the weight of `(a + b, c)` is less than that of `(a, c)`. -/
theorem gowardValue_add_lt_of_pos {a b : ℤ} (c : ℤ) (hb : b < 0) (hab : 0 < a + b) :
    gowardValue (a + b) c < gowardValue a c :=
  gowardValue_lt_of_natAbs_lt c (by omega)

/-- If `a + b < 0 < a`, then the weight of `(a + b, c)` is less than that of `(b, c)`. -/
theorem gowardValue_add_lt_of_neg {a b : ℤ} (c : ℤ) (ha : 0 < a) (hab : a + b < 0) :
    gowardValue (a + b) c < gowardValue b c :=
  gowardValue_lt_of_natAbs_lt c (by omega)

section Goward

variable (πa πb : X.IdealSheafData)

/-- The weight `gowardValue (c_D(η)) (c_{D'}(η))` of a Goward centre `t = (η, D, D')`. -/
noncomputable def gowardWeight (t : X × Set X × Set X) : ℕ ×ₗ ℕ :=
  gowardValue (multDiff πa πb t.1 t.2.1) (multDiff πa πb t.1 t.2.2)

omit [IsLocallyNoetherian X] in
/-- On a Noetherian space there are finitely many Goward centres: the generic points of strata and the components of the boundary are finite in number. -/
theorem finite_setOf_isGowardTriple [NoetherianSpace X] :
    {t | IsGowardTriple πa πb t}.Finite := by
  refine ((finite_setOf_isStratumPoint (π := πa)).prod ((finite_boundaryComponents (π := πa)).prod
    (finite_boundaryComponents (π := πa)))).subset ?_
  rintro ⟨η, D, D'⟩ ⟨hη, hc, -, -⟩
  have hD : D ∈ componentsThrough πa η := by
    rw [hc]
    exact Or.inl rfl
  have hD' : D' ∈ componentsThrough πa η := by
    rw [hc]
    exact Or.inr rfl
  exact ⟨hη, hD.1, hD'.1⟩

open scoped Classical in
/-- The multiset of the weights of the Goward centres, the invariant that drops under the blowup of a Goward centre of largest weight. It is `0` if there are infinitely many Goward centres, which does not happen on a Noetherian space. -/
noncomputable def gowardMeasure : Multiset (ℕ ×ₗ ℕ) :=
  if h : {t | IsGowardTriple πa πb t}.Finite then h.toFinset.val.map (gowardWeight πa πb) else 0

omit [IsLocallyNoetherian X] in
/-- On a Noetherian space, the measure is the multiset of the weights of the finitely many Goward centres. -/
theorem gowardMeasure_eq [NoetherianSpace X] :
    gowardMeasure πa πb =
      (finite_setOf_isGowardTriple πa πb).toFinset.val.map (gowardWeight πa πb) := by
  rw [gowardMeasure]
  split_ifs with h
  · rfl
  · exact absurd (finite_setOf_isGowardTriple πa πb) h

variable {πa πb}

/-- Let `π_a` and `π_b` be snc pairs with the same support, with no Goward centre. Then at every point `x` one of the stalks `π_{a,x}`, `π_{b,x}` contains the other.

In local equations `z_i` at `x`, `π_{a,x} = (∏ z_i^{a_i})` and `π_{b,x} = (∏ z_i^{b_i})`. If neither `a ≤ b` nor `b ≤ a`, take `a_j > b_j` and `a_i < b_i`. The stratum with the components `D_j` and `D_i` near `x` is a Goward centre, since the multiplicities are constant along the components. -/
theorem stalkIdeal_le_or_le_of_forall_not_isGowardTriple [NoetherianSpace X] (ha : IsSncPair πa)
    (hb : IsSncPair πb) (hs : πa.support = πb.support) (h : ∀ t, ¬ IsGowardTriple πa πb t)
    (x : X) : stalkIdeal πa x ≤ stalkIdeal πb x ∨ stalkIdeal πb x ≤ stalkIdeal πa x := by
  classical
  obtain ⟨T, z, hz⟩ := ha.exists_isLocalEquations x
  have hzb : IsLocalEquations πb x T z := (isLocalEquations_congr hs).mp hz
  rw [hz.stalkIdeal_eq_span_prod_pow ha, hzb.stalkIdeal_eq_span_prod_pow hb,
    Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  by_cases h1 : ∀ i : T, boundaryMultiplicity πb x i.1 ≤ boundaryMultiplicity πa x i.1
  · exact Or.inl (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h1 i))
  by_cases h2 : ∀ i : T, boundaryMultiplicity πa x i.1 ≤ boundaryMultiplicity πb x i.1
  · exact Or.inr (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h2 i))
  simp only [not_forall, not_le] at h1 h2
  obtain ⟨j, hj⟩ := h2
  obtain ⟨i, hi⟩ := h1
  have hST : ({j.1, i.1} : Finset (Set X)) ⊆ T := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact j.2
    · rw [Finset.mem_singleton.mp hD]
      exact i.2
  obtain ⟨θ, hθx, hθ, hθc⟩ := hz.exists_isStratumPoint_of_subset ha hST (Finset.insert_nonempty _ _)
  have hθc' : componentsThrough πa θ = {j.1, i.1} := by
    rw [hθc, Finset.coe_insert, Finset.coe_singleton]
  have hmem : ∀ D ∈ ({j.1, i.1} : Set (Set X)), boundaryMultiplicity πa θ D =
      boundaryMultiplicity πa x D ∧ boundaryMultiplicity πb θ D = boundaryMultiplicity πb x D :=
    fun D hD => by
      have hDa : D ∈ componentsThrough πa θ := hθc' ▸ hD
      have hDb : D ∈ componentsThrough πb θ := by
        rw [← componentsThrough_congr hs]
        exact hDa
      exact ⟨boundaryMultiplicity_eq_of_specializes ha hθx hDa,
        boundaryMultiplicity_eq_of_specializes hb hθx hDb⟩
  obtain ⟨hja, hjb⟩ := hmem j.1 (Or.inl rfl)
  obtain ⟨hia, hib⟩ := hmem i.1 (Or.inr rfl)
  refine (h (θ, j.1, i.1) ⟨hθ, hθc', ?_, ?_⟩).elim
  · show 0 < multDiff πa πb θ j.1
    rw [multDiff, hja, hjb]
    omega
  · show multDiff πa πb θ i.1 < 0
    rw [multDiff, hia, hib]
    omega

end Goward

end Singularity
