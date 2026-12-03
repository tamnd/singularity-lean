/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.SNCInduction
import Singularity.Scheme.Embedded
import Singularity.Algebra.QuadraticFactorization
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Simple normal crossings at the stalks of the blowup of a surface germ

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file states the induction of Volume 4, Theorem 3.1.8, Steps 3 and 4 of the handbook on the blowup scheme. The conclusion is the condition of node SG0000000V (Volume 4, Definition 3.1.2) at the stalks of the blowups.

The file `Singularity.Surface.Embedded.SNCInduction` works with the local ring `B_Q` of the chart `B = R[𝔪/x]` at a maximal ideal `Q` with `x ∈ Q`. Here we show that `B_Q` is the stalk of the blowup scheme `Bl_𝔪(Spec R)` at the image of `Q`. The chart `Spec B → Bl_𝔪(Spec R)` is an open immersion, so it is an isomorphism on stalks, and the stalk of `Spec B` at `Q` is `B_Q`. The isomorphism is compatible with the maps from `R`. The points of the chart `Spec R[𝔪/x]` that lie on the exceptional curve `E`, together with the points of the chart `Spec R[𝔪/y]` that lie on `E` and on `V(x/y)`, give all of `E` (B5.1). A point of a chart that is closed in the blowup is a maximal ideal of the chart. So for each closed point `q` of `E` the stalk of the blowup at `q` is the local ring of a blowup germ of B5.2b, and the image of the total transform of the curve in this stalk is a unit times the total transform of the blowup germ.

A sequence of such blowups is a chain of the induction of B5.2b. After at most `μ` steps the germ has simple normal crossings. Then the reduced curve, that is the product of the components without multiplicities, is generated at the point by the product of some members of a regular system of parameters. This is the condition `Singularity.IsSncAt` of node SG0000000V. It holds in the stalk of the blowup scheme at the point, by transport along the isomorphism of the stalk with the local ring of the germ.

## Main results

* `Singularity.Algebra.blowupSchemeStalkIso` and `Singularity.Algebra.blowupSchemeStalkEquiv`: the stalk of the blowup scheme `Bl_I(Spec A)` at the image of a prime `P` of the chart `A[I/x]` is the local ring `A[I/x]_P`.
* `Singularity.Algebra.blowupSchemeStalkEquiv_toStalk`: this isomorphism is compatible with the maps from `A`.
* `Singularity.Algebra.isMaximal_of_isClosed_singleton_blowupSchemeChartι`: a point of a chart that is closed in the blowup is a maximal ideal of the chart.
* `Singularity.IsSncAt.map_ringEquiv`: the condition of node SG0000000V is invariant under ring isomorphisms.
* `Singularity.Algebra.SurfaceGerm.isSncAt_reducedTotal`: a germ with simple normal crossings satisfies the condition of node SG0000000V for its reduced curve.
* `Singularity.Algebra.SurfaceGerm.exists_stalk`: for each closed point `q` of the exceptional curve of `Bl_𝔪(Spec R)`, the stalk of the blowup at `q` is the local ring of a blowup germ, and the total transforms agree up to a unit.
* `Singularity.Algebra.SurfaceGerm.exists_isSncAt_of_chain`: along each chain of blowups at closed points of the exceptional curves, some germ `Gᵢ` with `i ≤ μ(G₀)` has simple normal crossings. Its reduced curve satisfies the condition of node SG0000000V, in the local ring of the germ and in the stalk of the blowup scheme at the point.

## What is not proved

The blowups of this file are blowups of the spectrum of a local ring at its closed point. The chain is a chain of such local blowups: the germ `Gᵢ₊₁` is the stalk of `Bl_𝔪(Spec Gᵢ)` at a closed point of the exceptional curve. Mathlib has no blowup of a scheme that is not affine, and the identification of the stalk of the blowup `Bl_p S` of a surface `S` at a point `q` over `p` with the stalk of `Bl_𝔪(Spec 𝒪_{S,p})` at `q` (the blowup commutes with flat base change, and the blowups of the charts glue) is not proved. So the statement is not yet the statement of Theorem 3.1.8 for a curve on a whole surface, with a finite sequence of blowups and the divisor `IsSncDivisor` on the last surface. The points of the exceptional curve that are not closed, and the points of the blowup outside `E` (where the blowup is an isomorphism), are not treated here. The finiteness of the set of points where a total transform does not have simple normal crossings is not proved. The comparison of the reduced curve with the radical of the total transform is not proved. Steps 1 and 2 of the proof of Theorem 3.1.8 (the reduction to components of order `1`) are not formalized.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Annals of Mathematics 107 (1978), 151 to 207.
* [Kol07] J. Kollár, *Lectures on Resolution of Singularities*, Annals of Mathematics Studies 166, Princeton University Press, 2007, Chapter 1.
* [Har] R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Proposition II.2.2 (the stalks of an affine scheme) and Section II.3 (open subschemes and open immersions).
* [Sta] The Stacks project authors, *The Stacks project*, Tag 0BI9 (strict normal crossings divisors) and Tag 0805 (the blowup and flat base change).
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing Ideal

/-! ### The condition of node SG0000000V under ring isomorphisms -/

/-- The condition of node SG0000000V is invariant under ring isomorphisms: if `J` is generated by the product of some members of a regular system of parameters of `R`, then the same holds for the image of `J` in `T`. -/
theorem Singularity.IsSncAt.map_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] (e : R ≃+* T) {J : Ideal R} (h : Singularity.IsSncAt J) :
    Singularity.IsSncAt (J.map e) := by
  classical
  obtain ⟨s, ⟨hs1, hs2⟩, t, hts, rfl⟩ := h
  refine ⟨s.image e, ⟨?_, ?_⟩, t.image e, Finset.image_subset_image hts, ?_⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs1, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [Finset.card_image_of_injective _ e.injective, hs2, ringKrullDim_eq_of_ringEquiv e]
  · rw [Ideal.map_span, Set.image_singleton,
      Finset.prod_image (fun a _ b _ hab => e.injective hab), map_prod]

namespace Singularity.Algebra

/-! ### The stalks of the blowup scheme -/

section Stalk

variable {A : Type u} [CommRing A] {I : Ideal A} {x : A}

/-- The stalk of the blowup scheme `Bl_I(Spec A)` at the image of a prime `P` of the chart `A[I/x]` is the local ring `A[I/x]_P`. The chart is an open immersion, so it is an isomorphism on stalks, and the stalk of `Spec A[I/x]` at `P` is `A[I/x]_P`. -/
noncomputable def blowupSchemeStalkIso (hx : x ∈ I) (P : PrimeSpectrum (idealChart I x)) :
    (blowupScheme I).presheaf.stalk (blowupSchemeChartι hx P) ≅
      CommRingCat.of (Localization.AtPrime P.asIdeal) :=
  have : IsIso ((blowupSchemeChartι hx).stalkMap P) :=
    inferInstanceAs (IsIso ((blowupSchemeChartι hx).stalkMap
      (show Spec (CommRingCat.of (idealChart I x)) from P)))
  asIso ((blowupSchemeChartι hx).stalkMap P) ≪≫ Spec.stalkIso (CommRingCat.of (idealChart I x)) P

/-- The isomorphism `blowupSchemeStalkIso` as a ring isomorphism. -/
noncomputable def blowupSchemeStalkEquiv (hx : x ∈ I) (P : PrimeSpectrum (idealChart I x)) :
    (blowupScheme I).presheaf.stalk (blowupSchemeChartι hx P) ≃+*
      Localization.AtPrime P.asIdeal :=
  (blowupSchemeStalkIso hx P).commRingCatIsoToRingEquiv

variable (I) in
/-- The map from `A` to the stalk of the blowup scheme at a point `p`, as a morphism of commutative rings. It is the map on global sections of `Bl_I(Spec A) → Spec A`, followed by the germ at `p`. -/
noncomputable def blowupSchemeToStalkHom (p : blowupScheme I) :
    CommRingCat.of A ⟶ (blowupScheme I).presheaf.stalk p :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (blowupSchemeToSpec I).appTop ≫
    (blowupScheme I).presheaf.germ ⊤ p trivial

variable (I) in
/-- The map from `A` to the stalk of the blowup scheme at a point `p`. -/
noncomputable def blowupSchemeToStalk (p : blowupScheme I) :
    A →+* (blowupScheme I).presheaf.stalk p :=
  (blowupSchemeToStalkHom I p).hom

/-- The isomorphism of the stalk with `A[I/x]_P` is compatible with the maps from `A`. -/
theorem blowupSchemeToStalkHom_comp_stalkIso_hom (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeToStalkHom I (blowupSchemeChartι hx P) ≫ (blowupSchemeStalkIso hx P).hom =
      CommRingCat.ofHom (algebraMap A (Localization.AtPrime P.asIdeal)) := by
  have h1 : (blowupScheme I).presheaf.germ ⊤ (blowupSchemeChartι hx P) trivial ≫
      (blowupSchemeChartι hx).stalkMap P =
      (blowupSchemeChartι hx).appTop ≫
        (Spec (CommRingCat.of (idealChart I x))).presheaf.germ ⊤ P trivial :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have h2 : (blowupSchemeToSpec I).appTop ≫ (blowupSchemeChartι hx).appTop =
      (Spec.map (CommRingCat.ofHom (algebraMap A (idealChart I x)))).appTop := by
    rw [← Scheme.Hom.comp_appTop, blowupSchemeChartι_toSpec]
  simp only [blowupSchemeToStalkHom, blowupSchemeStalkIso, Iso.trans_hom, asIso_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, Spec.germ_stalkMapIso_hom,
    Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  ext a
  exact (IsScalarTower.algebraMap_apply A (idealChart I x)
    (Localization.AtPrime P.asIdeal) a).symm

/-- The ring isomorphism of the stalk with `A[I/x]_P` sends the image of `a ∈ A` to the image of `a` in `A[I/x]_P`. -/
theorem blowupSchemeStalkEquiv_toStalk (hx : x ∈ I) (P : PrimeSpectrum (idealChart I x))
    (a : A) :
    blowupSchemeStalkEquiv hx P (blowupSchemeToStalk I (blowupSchemeChartι hx P) a) =
      algebraMap A (Localization.AtPrime P.asIdeal) a := by
  have h := congrArg (fun f => f.hom a) (blowupSchemeToStalkHom_comp_stalkIso_hom hx P)
  exact h

/-- A point of the chart `Spec A[I/x]` that is closed in the blowup is a maximal ideal of `A[I/x]`. -/
theorem isMaximal_of_isClosed_singleton_blowupSchemeChartι (hx : x ∈ I)
    {P : PrimeSpectrum (idealChart I x)}
    (h : IsClosed ({blowupSchemeChartι hx P} : Set (blowupScheme I))) : P.asIdeal.IsMaximal := by
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  have hpre : (blowupSchemeChartι hx) ⁻¹' {blowupSchemeChartι hx P} = {P} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (blowupSchemeChartι hx).isOpenEmbedding.injective.eq_iff
  have h' := h.preimage (blowupSchemeChartι hx).continuous
  rw [hpre] at h'
  exact h'

end Stalk

/-! ### The reduced curve of a germ with simple normal crossings -/

/-- The point of the chart `Spec R[𝔪/x]` of the blowup given by a prime `Q` of `R[𝔪/x]`. -/
def blowupChartPoint {R : Type u} [CommRing R] [IsLocalRing R] {x : R}
    (Q : Ideal (blowupChart R x)) (hQ : Q.IsPrime) :
    PrimeSpectrum (idealChart (maximalIdeal R) x) :=
  ⟨Q, hQ⟩

namespace SurfaceGerm

variable (G : SurfaceGerm.{u})

/-- The reduced curve of the germ: the product of the components `aᵢ`, without the multiplicities. -/
def reducedTotal : G.carrier :=
  (G.comps.map Prod.fst).prod

/-- **The condition of node SG0000000V for a germ** (Volume 4, Definition 3.1.2 of the handbook). If the germ has simple normal crossings, then its reduced curve is generated by the product of some members of a regular system of parameters. -/
theorem isSncAt_reducedTotal (h : G.IsSNC) : IsSncAt (span {G.reducedTotal}) := by
  classical
  have hcomps := h
  unfold IsSNC IsSNCList at hcomps
  rcases hcomps with hlen | ⟨p, q, hpq, hm⟩
  · rcases hl : G.comps with _ | ⟨p, _ | ⟨r, l⟩⟩
    · have hred : G.reducedTotal = 1 := by
        simp only [reducedTotal, hl, List.map_nil, List.prod_nil]
      rw [hred, span_singleton_one]
      exact isSncAt_top
    · have hp : p ∈ G.comps := by
        rw [hl]
        exact List.mem_singleton_self p
      obtain ⟨s, hs, hps⟩ := exists_isRegularSystemOfParameters_mem (G.mem_maximalIdeal p hp)
        (G.notMem_maximalIdeal_sq p hp)
      refine ⟨s, hs, {p.1}, Finset.singleton_subset_iff.mpr hps, ?_⟩
      simp only [reducedTotal, hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Finset.prod_singleton]
    · rw [hl] at hlen
      simp only [List.length_cons] at hlen
      omega
  · have hspan : span (({p.1, q.1} : Finset G.carrier) : Set G.carrier) =
        maximalIdeal G.carrier := by
      rw [Finset.coe_pair, hm]
    have hle : (maximalIdeal G.carrier).spanFinrank ≤ ({p.1, q.1} : Finset G.carrier).card := by
      rw [← hspan]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _)
    have h2 : (maximalIdeal G.carrier).spanFinrank = 2 := by
      have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := G.carrier)
      rw [G.ringKrullDim_eq] at this
      exact_mod_cast this
    have hcard : ({p.1, q.1} : Finset G.carrier).card = 2 := by
      have := Finset.card_le_two (a := p.1) (b := q.1)
      omega
    have hne : p.1 ≠ q.1 := by
      intro hpq'
      rw [hpq', Finset.pair_eq_singleton] at hcard
      simp only [Finset.card_singleton] at hcard
      omega
    refine ⟨{p.1, q.1}, ⟨hspan, ?_⟩, {p.1, q.1}, subset_rfl, ?_⟩
    · rw [hcard, G.ringKrullDim_eq]
      norm_cast
    · rw [Finset.prod_pair hne]
      simp only [reducedTotal, hpq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]

/-! ### The stalks of the blowup of a germ -/

/-- The stalk of the blowup `Bl_𝔪(Spec R)` at the point of a maximal ideal `Q` of the chart `R[𝔪/x]` with `x ∈ Q` is the local ring of the blowup germ at `Q`. The image of the total transform of the curve in the stalk is a unit times the total transform of the blowup germ. -/
theorem exists_stalk_chart {x y : G.carrier} (hm : maximalIdeal G.carrier = span {x, y})
    (Q : Ideal (blowupChart G.carrier x)) (hQ : Q.IsMaximal)
    (hxQ : algebraMap G.carrier (blowupChart G.carrier x) x ∈ Q) :
    ∃ G' : SurfaceGerm.{u}, IsBlowupOf G' G ∧
      ∃ e : (blowupScheme (maximalIdeal G.carrier)).presheaf.stalk
          (blowupSchemeChartι (mem_maximalIdeal_of_span_pair_left hm)
            (blowupChartPoint Q hQ.isPrime)) ≃+* G'.carrier,
        ∃ u : G'.carrier, IsUnit u ∧
          e (blowupSchemeToStalk _ _ G.total) = u * G'.total := by
  have := hQ
  obtain ⟨u, hu, hul⟩ := exists_isUnit_algebraMap_compsProd_eq Q G.comps G.mem_maximalIdeal
  refine ⟨G.blowup x y hm Q hxQ, ⟨x, y, hm, Q, hQ, hxQ, rfl⟩,
    blowupSchemeStalkEquiv (mem_maximalIdeal_of_span_pair_left hm)
      (blowupChartPoint Q hQ.isPrime), u, hu, ?_⟩
  exact (blowupSchemeStalkEquiv_toStalk _ _ _).trans hul

/-- **The stalks of the blowup of a germ at the closed points of `E`** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the handbook). Let `q` be a closed point of the exceptional curve `E` of `Bl_𝔪(Spec R)`. Then the stalk of the blowup at `q` is the local ring of a blowup germ `G'` of `G` (in the sense of `IsBlowupOf`), and the image of the total transform of the curve in the stalk is a unit times the total transform of `G'`. -/
theorem exists_stalk (q : blowupScheme (maximalIdeal G.carrier))
    (hqE : q ∈ exceptionalLocus (maximalIdeal G.carrier))
    (hqc : IsClosed ({q} : Set (blowupScheme (maximalIdeal G.carrier)))) :
    ∃ G' : SurfaceGerm.{u}, IsBlowupOf G' G ∧
      ∃ e : (blowupScheme (maximalIdeal G.carrier)).presheaf.stalk q ≃+* G'.carrier,
        ∃ u : G'.carrier, IsUnit u ∧
          e (blowupSchemeToStalk _ q G.total) = u * G'.total := by
  obtain ⟨x, y, hm⟩ := exists_span_pair_eq_maximalIdeal G.ringKrullDim_eq
  have hx : x ∈ maximalIdeal G.carrier := mem_maximalIdeal_of_span_pair_left hm
  have hy : y ∈ maximalIdeal G.carrier := by
    rw [hm]
    exact subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  rw [exceptionalLocus_eq_union_of_span_pair hm.symm hx hy] at hqE
  rcases hqE with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
  · have hPm : P.asIdeal.IsMaximal := isMaximal_of_isClosed_singleton_blowupSchemeChartι hx hqc
    have hxP : algebraMap G.carrier (blowupChart G.carrier x) x ∈ P.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp hP (Set.mem_singleton _)
    exact G.exists_stalk_chart hm P.asIdeal hPm hxP
  · have hPm : P.asIdeal.IsMaximal := isMaximal_of_isClosed_singleton_blowupSchemeChartι hy hqc
    have hyP : algebraMap G.carrier (blowupChart G.carrier y) y ∈ P.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp hP (Set.mem_insert _ _)
    have hm' : maximalIdeal G.carrier = span {y, x} := by
      rw [hm, Set.pair_comm]
    exact G.exists_stalk_chart hm' P.asIdeal hPm hyP

/-- `G'` is the local ring of the blowup `Bl_𝔪(Spec R)` of `G` at a closed point `q` of the exceptional curve: `G'` is a blowup germ of `G`, its local ring is the stalk of the blowup at `q`, and the image of the total transform of `G` in the stalk is a unit times the total transform of `G'`. -/
def IsStalkBlowupOf (G' G : SurfaceGerm.{u}) : Prop :=
  IsBlowupOf G' G ∧ ∃ q ∈ exceptionalLocus (maximalIdeal G.carrier),
    IsClosed ({q} : Set (blowupScheme (maximalIdeal G.carrier))) ∧
      ∃ e : (blowupScheme (maximalIdeal G.carrier)).presheaf.stalk q ≃+* G'.carrier,
        ∃ u : G'.carrier, IsUnit u ∧ e (blowupSchemeToStalk _ q G.total) = u * G'.total

/-- Each closed point of the exceptional curve gives a germ `G'` with `IsStalkBlowupOf G' G`. -/
theorem exists_isStalkBlowupOf (q : blowupScheme (maximalIdeal G.carrier))
    (hqE : q ∈ exceptionalLocus (maximalIdeal G.carrier))
    (hqc : IsClosed ({q} : Set (blowupScheme (maximalIdeal G.carrier)))) :
    ∃ G' : SurfaceGerm.{u}, IsStalkBlowupOf G' G := by
  obtain ⟨G', hG', e, u, hu, he⟩ := G.exists_stalk q hqE hqc
  exact ⟨G', hG', q, hqE, hqc, e, u, hu, he⟩

/-- The measure `μ` goes down strictly from `G` to the local ring of the blowup at a closed point of `E`, when `G` does not have simple normal crossings. -/
theorem measure_lt_of_isStalkBlowupOf {G' G : SurfaceGerm.{u}} (hG : ¬G.IsSNC)
    (h : IsStalkBlowupOf G' G) : G'.measure < G.measure :=
  measure_lt_of_isBlowupOf hG h.1

/-- **Node SG0000000V along a chain of blowups** (Volume 4, Theorem 3.1.8 and Definition 3.1.2 of the handbook). Let `G₀, G₁, ...` be germs such that each `Gᵢ₊₁` is the local ring of the blowup `Bl_𝔪(Spec Gᵢ)` at a closed point of the exceptional curve. Then some `Gᵢ` with `i ≤ μ(G₀)` has simple normal crossings, and its reduced curve satisfies the condition `IsSncAt` of node SG0000000V. If `i = j + 1`, then the same holds in the stalk of `Bl_𝔪(Spec Gⱼ)` at the point. -/
theorem exists_isSncAt_of_chain (c : ℕ → SurfaceGerm.{u})
    (hc : ∀ i, IsStalkBlowupOf (c (i + 1)) (c i)) :
    ∃ i ≤ (c 0).measure, (c i).IsSNC ∧ IsSncAt (span {(c i).reducedTotal}) ∧
      ∀ j, i = j + 1 → ∃ q ∈ exceptionalLocus (maximalIdeal (c j).carrier),
        IsClosed ({q} : Set (blowupScheme (maximalIdeal (c j).carrier))) ∧
        ∃ e : (blowupScheme (maximalIdeal (c j).carrier)).presheaf.stalk q ≃+* (c i).carrier,
          IsSncAt (span {e.symm (c i).reducedTotal}) := by
  obtain ⟨i, hi, hsnc⟩ := exists_isSNC_of_chain c fun i => (hc i).1
  have hred := (c i).isSncAt_reducedTotal hsnc
  refine ⟨i, hi, hsnc, hred, fun j hij => ?_⟩
  subst hij
  obtain ⟨-, q, hqE, hqc, e, -⟩ := hc j
  refine ⟨q, hqE, hqc, e, ?_⟩
  have h := hred.map_ringEquiv e.symm
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

end SurfaceGerm

end Singularity.Algebra
