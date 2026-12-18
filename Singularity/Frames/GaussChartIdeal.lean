/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameGraded
import Singularity.Frames.ChartBlowup
import Singularity.Frames.InvariantGraded
import Singularity.Frames.MaximalExtension

/-!
# Stable ideals from ideals of the local ring closed under the flows and the torus

This file is item PC.8, fix (b), of Statement P on issue #1432. Let `A` be a link frame whose flows are all integral, `x` a point of `X` and `P` an ideal of the local ring `𝒪 = 𝒪_{X,x}`. Call `P` flow closed when the rescaled flows `∑ a^(N m) θ_{i,m}(F) T^m` have coefficients in `P` for every `F ∈ P`, where `a` generates `π` at `x` and `θ_i` is integral of level `N`, and torus closed when the homogeneous components of a section over the chart `U_x` with germ in `P` have germs in `P`.

For such a `P`, the ideal `Q = germ⁻¹(P)` of `Γ(U_x)` is graded, and it is closed under `t ↦ b θ_{i,m}(t)` for `b ∈ π(U_x)^(N m)`: this element is a section over `U_x`, since at each point `z` of `U_x` the section `b` is a multiple of `a_z^(N m)` and the flow is integral, and its germ at `x` lies in `P` because `P` is flow closed. So the push-forward `J` of the ideal sheaf of `Q` on `U_x` is a stable ideal of `A`, with `J(U_x) = Q`. The torus part is tested on the restriction of `A` to `U_x`, whose only chart is `U_x` itself, and the flows are tested at the points of `U_x` and carried to all of `X` by the saturation argument (`IsIntegralFlow.coeffsIn_map_lift_of_forall`).

With Lemma S (`LinkFrame.realizesChart_of_le`) this gives the chart ring of `(g, f)` at a valuative point `w` as the local ring of a normalized blowup along a stable ideal, as soon as `g R` is an intersection of powers `z_i^(e_i) R` of primes of `R = w.chartRing` whose inverse images in `𝒪` are flow and torus closed (Lemma Q, `span_mul_prod_pow_eq_iInf`).

## Main definitions

* `Singularity.LinkFrame.IsFlowClosed`: the ideal `P` of `𝒪_{X,x}` is closed under the rescaled flows.
* `Singularity.LinkFrame.IsTorusClosed`: the ideal `P` is closed under the weight decomposition of sections over `U_x`.
* `Singularity.LinkFrame.IsFlowClosedOff`: the stalks of `germ⁻¹(P)` on `U_x` are closed under the flows that are off at `x`.
* `Singularity.LinkFrame.sectionIdeal`: the ideal `germ⁻¹(P)` of `Γ(U_x)`.

## Main results

* `Singularity.LinkFrame.IsFlowClosed.iInf`, `Singularity.LinkFrame.IsTorusClosed.iInf`: both closure properties pass to intersections.
* `Singularity.LinkFrame.isGradedBy_map_stableSectionsMap`: a subgroup of `Γ(U_x)` closed under the weight decomposition has graded image in `K`.
* `Singularity.LinkFrame.coeffsIn_stalkIdeal_of_eq_map`: the rescaled flows preserve the stalks of `Q` at the points of `U_x`.
* `Singularity.LinkFrame.exists_isStable_of_isFlowClosed`: the saturation, a stable ideal `J` with `I₀ ≤ J(U_x) = germ⁻¹(P)`.
* `Singularity.span_mul_prod_pow_eq_iInf`: Lemma Q, `(u ∏ z_i^(e_i)) = ⋂ (z_i^(e_i))` for pairwise non associated primes in a domain.
* `Singularity.LinkFrame.exists_isStable_realizesChart`: the chart ring is realized by a stable ideal (generalized Lemma 8.4.7, first part).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries DirectSum Scheme.IdealSheafData

universe u

namespace Singularity

/-- **Lemma Q.** In a domain, let `z_i` be pairwise non associated primes, `u` a unit and `e_i` natural numbers. Then `(u ∏ z_i^(e_i)) = ⋂ (z_i^(e_i))`. If `z_a^(e_a)` and the product over a set `s ∌ a` both divide `b`, write `b = (∏_s) c`; the prime `z_a` does not divide `∏_s`, so `z_a^(e_a)` divides `c`. For `r = 0` both sides are the unit ideal. -/
theorem span_mul_prod_pow_eq_iInf {R : Type*} [CommRing R] [IsDomain R] {r : ℕ} (z : Fin r → R)
    (hz : ∀ i, Prime (z i)) (hzz : Pairwise fun i j => ¬Associated (z i) (z j)) (u : Rˣ)
    (e : Fin r → ℕ) :
    Ideal.span {(u : R) * ∏ i, z i ^ e i} = ⨅ i, Ideal.span {z i ^ e i} := by
  classical
  refine le_antisymm (le_iInf fun i => Ideal.span_singleton_le_span_singleton.2
    (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun j => z j ^ e j) (Finset.mem_univ i)) _)) ?_
  intro b hb
  have hdvd : ∀ i, z i ^ e i ∣ b := fun i => Ideal.mem_span_singleton.1 (Ideal.mem_iInf.1 hb i)
  have key : ∀ s : Finset (Fin r), ∏ i ∈ s, z i ^ e i ∣ b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨c, hc⟩ := ih
      have hnd : ¬z a ∣ ∏ i ∈ s, z i ^ e i := by
        intro hd
        obtain ⟨j, hj, hdj⟩ := ((hz a).dvd_finsetProd_iff _).1 hd
        exact hzz (fun h => ha (by rw [h]; exact hj))
          ((hz a).associated_of_dvd (hz j) ((hz a).dvd_of_dvd_pow hdj))
      obtain ⟨d, hd⟩ := (hz a).pow_dvd_of_dvd_mul_left (e a) hnd (hc ▸ hdvd a)
      exact ⟨d, by rw [hc, hd]; ring⟩
  rw [Ideal.mem_span_singleton]
  exact Units.mul_left_dvd.2 (key Finset.univ)

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The ideal `P` of `𝒪_{X,x}` is closed under the rescaled flows: for every flow `θ_i` integral of level `N` and on at `x`, every generator `a` of `π` at `x` and every `F ∈ P`, the series `∑ a^(N m) θ_{i,m}(F) T^m` has coefficients in `P`. -/
def IsFlowClosed (x : A.X) (P : Ideal (A.X.presheaf.stalk x)) : Prop :=
  ∀ i N, A.IsIntegralFlow i N → InDom A.flowDomain i x → ∀ a,
    stalkIdeal A.boundary x = Ideal.span {a} → ∀ F ∈ P,
      CoeffsIn P (rescale (algebraMap _ A.X.functionField a ^ N) (A.flow i (algebraMap _ _ F)))

/-- The ideal `P` of `𝒪_{X,x}` is closed under the weight decomposition of the sections over the chart `U_x`: if a section has its germ in `P`, so have its homogeneous components. -/
def IsTorusClosed (x : A.X) (P : Ideal (A.X.presheaf.stalk x)) : Prop :=
  ∀ f : Γ(A.X, A.stableOpen x),
    (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom f ∈ P → ∀ ℓ,
      (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom
        (decompose (A.sectionWeight x) f ℓ : Γ(A.X, A.stableOpen x)) ∈ P

/-- The ideal `Q = germ⁻¹(P)` of the sections over the chart `U_x`. -/
noncomputable abbrev sectionIdeal (x : A.X) (P : Ideal (A.X.presheaf.stalk x)) :
    Ideal Γ(A.X, A.stableOpen x) :=
  P.comap (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom

/-- The ideal `P` of `𝒪_{X,x}` is closed under the flows that are off at `x`: if `θ_i` is integral of level `N`, off at `x` and on at a point `u` of `U_x` with `π_u = (g)`, then for `F` in the ideal of `𝒪_{X,u}` generated by the germs of `germ⁻¹(P)`, the series `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in that ideal. While every flow is on everywhere, no flow is off at `x`, but a proof that only uses this is not a proof of the property: it fails once the flow domains are switched on, and it counts as a placeholder. -/
def IsFlowClosedOff (x : A.X) (P : Ideal (A.X.presheaf.stalk x)) : Prop :=
  ∀ i N, A.IsIntegralFlow i N → ¬InDom A.flowDomain i x →
    ∀ u (hu : u ∈ (A.stableOpen x : A.X.Opens)), InDom A.flowDomain i u →
    ∀ g : A.X.presheaf.stalk u, stalkIdeal A.boundary u = Ideal.span {g} →
    ∀ F ∈ (A.sectionIdeal x P).map (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) u hu).hom,
      CoeffsIn ((A.sectionIdeal x P).map (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) u hu).hom)
        (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F)))

variable {A}

/-- Flow closed ideals are closed under intersections. The coefficient `a^(N m) θ_{i,m}(F)` is the image of one germ, since the flow is integral, and that germ lies in each of the ideals. -/
theorem IsFlowClosed.iInf {x : A.X} {ι : Sort*} {P : ι → Ideal (A.X.presheaf.stalk x)}
    (hP : ∀ j, A.IsFlowClosed x (P j)) : A.IsFlowClosed x (⨅ j, P j) := by
  intro i N hN hx a ha F hF m
  obtain ⟨y, hy⟩ := hN.2 x hx a ha F m
  refine ⟨y, Ideal.mem_iInf.2 fun j => ?_, by rw [hy, coeff_rescale, ← pow_mul]⟩
  obtain ⟨y', hy', e⟩ := hP j i N hN hx a ha F (Ideal.mem_iInf.1 hF j) m
  have h : y' = y := IsFractionRing.injective _ A.X.functionField
    (e.trans (by rw [coeff_rescale, ← pow_mul, hy]))
  rwa [h] at hy'

variable (A) in
/-- The unit ideal is flow closed, since the flows are integral. -/
theorem isFlowClosed_top (x : A.X) : A.IsFlowClosed x ⊤ := fun _ _ hN hx a ha F _ m => by
  obtain ⟨y, hy⟩ := hN.2 x hx a ha F m
  exact ⟨y, Submodule.mem_top, by rw [hy, coeff_rescale, ← pow_mul]⟩

/-- Torus closed ideals are closed under intersections. -/
theorem IsTorusClosed.iInf {x : A.X} {ι : Sort*} {P : ι → Ideal (A.X.presheaf.stalk x)}
    (hP : ∀ j, A.IsTorusClosed x (P j)) : A.IsTorusClosed x (⨅ j, P j) := fun f hf ℓ =>
  Ideal.mem_iInf.2 fun j => hP j f (Ideal.mem_iInf.1 hf j) ℓ

variable (A) in
/-- The unit ideal is torus closed. -/
theorem isTorusClosed_top (x : A.X) : A.IsTorusClosed x ⊤ := fun _ _ _ => Submodule.mem_top

/-- A subgroup of the sections over `U_x` that contains the homogeneous components of its elements has graded image in `K`: every element is the sum of its components, and the image of the component of weight `ℓ` lies in `K_ℓ`. -/
theorem isGradedBy_map_stableSectionsMap {x : A.X} {S : AddSubgroup Γ(A.X, A.stableOpen x)}
    (hS : ∀ f ∈ S, ∀ ℓ, (decompose (A.sectionWeight x) f ℓ : Γ(A.X, A.stableOpen x)) ∈ S) :
    IsGradedBy A.weight (S.map (A.stableSectionsMap x).toAddMonoidHom) := by
  classical
  unfold IsGradedBy
  refine le_antisymm ?_ (iSup_le fun ℓ => inf_le_left)
  rintro _ ⟨f, hf, rfl⟩
  rw [← DirectSum.sum_support_decompose (A.sectionWeight x) f, map_sum]
  exact sum_mem fun ℓ _ => AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.mem_inf.2
    ⟨AddSubgroup.mem_map.2 ⟨_, hS f hf ℓ, rfl⟩,
      AddSubgroup.mem_comap.1 (decompose (A.sectionWeight x) f ℓ).2⟩)

/-- The image in `K` of a section over `U_x` is the image of its germ at any point of `U_x`. -/
theorem stableSectionsMap_eq_germ {x z : A.X} (hz : z ∈ (A.stableOpen x : A.X.Opens))
    (t : Γ(A.X, A.stableOpen x)) :
    A.stableSectionsMap x t = algebraMap _ A.X.functionField
      ((A.X.presheaf.germ (A.stableOpen x : A.X.Opens) z hz).hom t) := by
  show sectionsToFunctionField _ x _ t = _
  rw [sectionsToFunctionField_eq_of_mem _ (A.mem_stableOpen x) hz]
  rfl

/-- **The flow step on sections.** Let `P` be flow closed, `θ_i` integral of level `N` and on at every point of `U_x`, `q ∈ germ⁻¹(P)` and `b ∈ π(U_x)^(N m)`. Then `b θ_{i,m}(q)` is a section over `U_x` with germ in `P`. At a point `z` of `U_x` with `π_z = (a)`, the germ of `b` is `d a^(N m)`, and `a^(N m) θ_{i,m}(q)` is regular since the flow is integral. At `x` the same product is `d` times a coefficient of the rescaled flow of the germ of `q`, which lies in `P`. -/
theorem exists_mem_sectionIdeal_flow {x : A.X} {P : Ideal (A.X.presheaf.stalk x)}
    (hPf : A.IsFlowClosed x P) {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N)
    (hU : ∀ z ∈ (A.stableOpen x : A.X.Opens), InDom A.flowDomain i z)
    {q : Γ(A.X, A.stableOpen x)} (hq : q ∈ A.sectionIdeal x P) (m : ℕ)
    {b : Γ(A.X, A.stableOpen x)} (hb : b ∈ A.boundary.ideal (A.stableOpen x) ^ (N * m)) :
    ∃ s ∈ A.sectionIdeal x P, A.stableSectionsMap x s =
      A.stableSectionsMap x b * coeff m (A.flow i (A.stableSectionsMap x q)) := by
  have hfac : ∀ z (hz : z ∈ (A.stableOpen x : A.X.Opens)) (a : A.X.presheaf.stalk z),
      stalkIdeal A.boundary z = Ideal.span {a} → ∃ d, d * a ^ (N * m) =
        (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) z hz).hom b := fun z hz a ha => by
    have h := Ideal.mem_map_of_mem (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) z hz).hom hb
    rw [Ideal.map_pow, ← stalkIdeal_eq_map_germ A.boundary (A.stableOpen x) hz, ha,
      Ideal.span_singleton_pow] at h
    exact Ideal.mem_span_singleton'.1 h
  obtain ⟨s, hs⟩ := mem_range_sectionsToFunctionField_of_forall (A.stableOpen x)
    (A.mem_stableOpen x)
    (q := A.stableSectionsMap x b * coeff m (A.flow i (A.stableSectionsMap x q))) fun z hz => by
      obtain ⟨a, -, ha⟩ := A.boundary_invertible z
      obtain ⟨d, hd⟩ := hfac z hz a ha
      obtain ⟨c, hc⟩ := hN.2 z (hU z hz) a ha ((A.X.presheaf.germ _ z hz).hom q) m
      refine ⟨d * c, ?_⟩
      rw [map_mul, hc, stableSectionsMap_eq_germ hz b, stableSectionsMap_eq_germ hz q, ← hd,
        map_mul, map_pow]
      ring
  refine ⟨s, ?_, hs⟩
  obtain ⟨a, -, ha⟩ := A.boundary_invertible x
  obtain ⟨d, hd⟩ := hfac x (A.mem_stableOpen x) a ha
  obtain ⟨y, hy, hye⟩ := hPf i N hN (hU x (A.mem_stableOpen x)) a ha _ hq m
  have e : (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom s =
      d * y := by
    refine IsFractionRing.injective _ A.X.functionField ?_
    rw [← stableSectionsMap_eq_germ (A.mem_stableOpen x) s, hs, map_mul, hye, coeff_rescale,
      ← pow_mul, stableSectionsMap_eq_germ (A.mem_stableOpen x) b,
      stableSectionsMap_eq_germ (A.mem_stableOpen x) q, ← hd, map_mul, map_pow]
    ring
  show _ ∈ P
  rw [e]
  exact P.mul_mem_left d hy

/-- **The rescaled flows preserve the stalks of `germ⁻¹(P)` on `U_x`.** Let `P` be flow closed, `θ_i` integral of level `N` and on at every point of `U_x`, `y` a point of `U_x` with `π_y = (g)`, and `J` an ideal sheaf whose stalk at `y` is generated by the germs of `Q = germ⁻¹(P)`. Then for `F` in this stalk, `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in it. By `coeffsIn_of_forall_mem_span` it suffices to treat the germs of `q ∈ Q`. The germs `d` with `d θ_{i,m}(q)` the image of an element of the stalk form an ideal, which contains the germs of `π(U_x)^(N m)` by `exists_mem_sectionIdeal_flow`, hence `g^(N m)`. -/
theorem coeffsIn_stalkIdeal_of_eq_map {x : A.X} {P : Ideal (A.X.presheaf.stalk x)}
    (hPf : A.IsFlowClosed x P) {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N)
    (hU : ∀ z ∈ (A.stableOpen x : A.X.Opens), InDom A.flowDomain i z)
    {y : A.X} (hy : y ∈ (A.stableOpen x : A.X.Opens)) {g : A.X.presheaf.stalk y}
    (hg : stalkIdeal A.boundary y = Ideal.span {g}) {J : A.X.IdealSheafData}
    (hJ : stalkIdeal J y =
      (A.sectionIdeal x P).map (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom)
    {F : A.X.presheaf.stalk y} (hF : F ∈ stalkIdeal J y) :
    CoeffsIn (stalkIdeal J y)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  rw [hJ] at hF ⊢
  have hΘ : ∀ r : A.X.presheaf.stalk y, CoeffsIn (⊤ : Ideal _)
      (((rescale (algebraMap _ A.X.functionField g ^ N)).comp (A.flow i))
        (algebraMap _ _ r)) := fun r m => by
    obtain ⟨c, hc⟩ := hN.2 y (hU y hy) g hg r m
    exact ⟨c, Submodule.mem_top, by rw [hc, RingHom.comp_apply, coeff_rescale, ← pow_mul]⟩
  refine coeffsIn_of_forall_mem_span
    ((rescale (algebraMap _ A.X.functionField g ^ N)).comp (A.flow i)) hΘ ?_ hF
  rintro _ ⟨q, hq, rfl⟩ m
  let T : Ideal (A.X.presheaf.stalk y) :=
    { carrier := {d | ∃ y' ∈ (A.sectionIdeal x P).map
          (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom,
        algebraMap _ A.X.functionField y' = algebraMap _ A.X.functionField d *
          coeff m (A.flow i (algebraMap _ A.X.functionField
            ((A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom q)))}
      add_mem' := by
        rintro a b ⟨ya, hya, ea⟩ ⟨yb, hyb, eb⟩
        exact ⟨ya + yb, add_mem hya hyb, by rw [map_add, map_add, ea, eb, add_mul]⟩
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero, zero_mul]⟩
      smul_mem' := by
        rintro c a ⟨ya, hya, ea⟩
        exact ⟨c * ya, Ideal.mul_mem_left _ c hya,
          by rw [smul_eq_mul, map_mul, map_mul, ea, mul_assoc]⟩ }
  have hTmem : ∀ d, (∃ y' ∈ (A.sectionIdeal x P).map
      (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom,
        algebraMap _ A.X.functionField y' = algebraMap _ A.X.functionField d *
          coeff m (A.flow i (algebraMap _ A.X.functionField
            ((A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom q)))) → d ∈ T :=
    fun _ h => h
  have hT : (A.boundary.ideal (A.stableOpen x) ^ (N * m)).map
      (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom ≤ T :=
    Ideal.map_le_iff_le_comap.2 fun b hb => by
      obtain ⟨s, hs, e⟩ := exists_mem_sectionIdeal_flow hPf hN hU hq m hb
      refine Ideal.mem_comap.2 (hTmem _ ⟨_, Ideal.mem_map_of_mem _ hs, ?_⟩)
      rw [← stableSectionsMap_eq_germ hy, e, stableSectionsMap_eq_germ hy,
        stableSectionsMap_eq_germ hy]
  have hgm : g ^ (N * m) ∈ (A.boundary.ideal (A.stableOpen x) ^ (N * m)).map
      (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom := by
    rw [Ideal.map_pow, ← stalkIdeal_eq_map_germ A.boundary (A.stableOpen x) hy, hg]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self g) _
  obtain ⟨y', hy', e⟩ := hT hgm
  exact ⟨y', hy', by rw [e, RingHom.comp_apply, coeff_rescale, ← pow_mul, map_pow]⟩

/-- **The saturation** (PC.8 fix (b), section 1.4). Let every flow of `A` be integral, `x` a point of `X` and `P` a flow closed and torus closed ideal of `𝒪_{X,x}`, closed also under the flows off at `x`, where every flow on at `x` is on at every point of `U_x`. Let `I₀` be an ideal of `Γ(U_x)` with germs in `P` that contains a power of `π(U_x)`. Then there is a stable ideal `J` of `A` with `I₀ ≤ J(U_x)` and with the germs of `J(U_x)` in `P`.

Take `Q = germ⁻¹(P)` and the push-forward `J` of the ideal sheaf of `Q` on `U_x`, so that `J(U_x) = Q` and the stalk of `J` at a point of `U_x` is generated by `Q`. The ideal `Q` is graded since `P` is torus closed, so `J` restricted to `U_x` is invariant for the restriction of `A` to `U_x` (`StableOpen.ofGraded` with the single chart `U_x`), and `J` is invariant (`IsTorusExpansion.isInvariant_map`). The support of `J` is the closure of the points of `U_x` where `Q` is proper, which lie in the support of `π` since `Q` contains a power of `π(U_x)`. The flows preserve the stalks of `J` at the points of `U_x` (`coeffsIn_stalkIdeal_of_eq_map`), hence everywhere (`IsIntegralFlow.coeffsIn_map_lift_of_forall`), and `J` is stable by `isStable_of_coeffsIn_lift` for the identity of `X`. -/
theorem exists_isStable_of_isFlowClosed (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (x : A.X)
    {P : Ideal (A.X.presheaf.stalk x)} (hPf : A.IsFlowClosed x P) (hPt : A.IsTorusClosed x P)
    (hon : ∀ i, InDom A.flowDomain i x → ∀ z ∈ (A.stableOpen x : A.X.Opens), InDom A.flowDomain i z)
    (hPo : A.IsFlowClosedOff x P) {I₀ : Ideal Γ(A.X, A.stableOpen x)}
    (hI₀ : ∀ t ∈ I₀,
      (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom t ∈ P)
    {M : ℕ} (hM : A.boundary.ideal (A.stableOpen x) ^ M ≤ I₀) :
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧ I₀ ≤ I.ideal (A.stableOpen x) ∧
      ∀ t ∈ I.ideal (A.stableOpen x),
        (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).hom t ∈ P := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  let W : A.StableOpen := StableOpen.ofGraded (A.stableOpen x : A.X.Opens)
    ⟨x, A.mem_stableOpen x⟩ (fun _ _ => A.stableOpen x) (fun _ _ => le_rfl) (fun _ hz => hz)
    fun z hz => by
      show IsGradedBy A.weight
        (sectionsToFunctionField (A.stableOpen x : A.X.Opens) z hz).range.toAddSubgroup
      rw [← sectionsToFunctionField_eq_of_mem _ (A.mem_stableOpen x) hz]
      exact A.graded x
  let T : W.U.toScheme.IdealSheafData :=
    ofIdealTop ((A.sectionIdeal x P).map (A.stableOpen x).1.topIso.inv.hom)
  have hstalk : ∀ y (hy : y ∈ (A.stableOpen x : A.X.Opens)), stalkIdeal (T.map W.U.ι) y =
      (A.sectionIdeal x P).map (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom :=
    fun y hy => stalkIdeal_map_ofIdealTop (A.stableOpen x) _ y hy
  have hJU : (T.map W.U.ι).ideal (A.stableOpen x) = A.sectionIdeal x P := by
    have h : ∀ y (hy : y ∈ (A.stableOpen x : A.X.Opens)),
        ((T.map W.U.ι).ideal (A.stableOpen x)).map
          (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom =
        (A.sectionIdeal x P).map (A.X.presheaf.germ (A.stableOpen x : A.X.Opens) y hy).hom :=
      fun y hy => by rw [← stalkIdeal_eq_map_germ _ (A.stableOpen x) hy, hstalk]
    exact le_antisymm (ideal_le_of_map_germ_le (A.stableOpen x).2 fun y hy => (h y hy).le)
      (ideal_le_of_map_germ_le (A.stableOpen x).2 fun y hy => (h y hy).ge)
  have hQgr : IsGradedBy A.weight
      ((A.sectionIdeal x P).toAddSubgroup.map (A.stableSectionsMap x).toAddMonoidHom) :=
    isGradedBy_map_stableSectionsMap fun f hf ℓ => hPt f hf ℓ
  have hcomap : (T.map W.U.ι).comap W.U.ι = T := comap_map_of_isOpenImmersion _ T
  have hinvB : (A.restrictOpen W).IsInvariant T := fun (u : W.U.toScheme) => by
    have h := W.map_ideal_comap (T.map W.U.ι) (A.stableOpen x) le_rfl (W.chartRestrict u) rfl u
      (W.ι_mem u) (W.mem_chartRestrict u)
    rw [hcomap, hJU, sectionsToFunctionField_eq_of_mem (A.stableOpen x : A.X.Opens) (W.ι_mem u)
      (A.mem_stableOpen x)] at h
    show IsGradedBy (fun ℓ => (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom)
      ((T.ideal (W.chartRestrict u)).toAddSubgroup.map
        (sectionsToFunctionField (W.chartRestrict u : W.U.toScheme.Opens) u
          (W.mem_chartRestrict u)).toAddMonoidHom)
    rw [h]
    exact hQgr.map _
  have hinv : A.IsInvariant (T.map W.U.ι) := by
    obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
    exact hτ.isInvariant_map (W.fieldEquiv : A.X.functionField →+* W.U.toScheme.functionField)
      (fun z f => W.fieldEquiv_algebraMap z f)
      (fun i => liftSeries W.fieldEquiv ((torusAxis i).comp τ)) (fun i q => liftSeries_apply _ _ q)
      _ fun i z F hF => hinvB.coeffsIn_stalkIdeal_of_axis i _ (W.liftSeries_axis_weight hτ i)
        (constantCoeff_liftSeries _ (hτ.constantCoeff_axis i)) z hF
  have hsupp : ((T.map W.U.ι).support : Set A.X) ⊆ A.boundary.support := by
    refine support_map_subset _ _ A.boundary.support.isClosed fun u hu => ?_
    by_contra hπu
    have h1 : (1 : A.X.presheaf.stalk (W.U.ι u)) ∈ stalkIdeal (T.map W.U.ι) (W.U.ι u) := by
      have h0 : (1 : A.X.presheaf.stalk (W.U.ι u)) ∈ stalkIdeal A.boundary (W.U.ι u) ^ M := by
        rw [stalkIdeal_eq_top_of_notMem hπu, Ideal.top_pow]
        exact Submodule.mem_top
      rw [stalkIdeal_eq_map_germ _ (A.stableOpen x) (W.ι_mem u), ← Ideal.map_pow] at h0
      rw [hstalk _ (W.ι_mem u)]
      exact Ideal.map_mono (hM.trans fun t ht => hI₀ t ht) h0
    have h2 : (1 : W.U.toScheme.presheaf.stalk u) ∈ stalkIdeal T u := by
      rw [stalkIdeal_map_of_isOpenImmersion W.U.ι T u, ← map_one (W.U.ι.stalkMap u).hom]
      exact Ideal.mem_map_of_mem _ h1
    exact (IsLocalRing.mem_maximalIdeal _).1 (stalkIdeal_le_maximalIdeal hu h2) isUnit_one
  have hpb : ∀ z, pullbackIdealAt (𝟙 A.X) (T.map W.U.ι) z = stalkIdeal (T.map W.U.ι) z :=
    fun z => by
      rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
      erw [CommRingCat.hom_id, Ideal.map_id]
      rfl
  have hst : A.IsStable (T.map W.U.ι) := by
    refine isStable_of_coeffsIn_lift A.isStable_top A.isNormalizedBlowup_id_top (RingHom.id _)
      (fun z => RingHom.ext fun f => by
        rw [RingHom.comp_apply, RingHom.comp_apply]
        erw [stalkMap_id_apply]
        rfl)
      A.flow (fun i q => by rw [PowerSeries.map_id]; rfl) hinv hsupp fun i => ?_
    obtain ⟨N, hN⟩ := hint i
    refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
    rw [hpb] at hF ⊢
    erw [stalkMap_id_apply]
    have h := hN.coeffsIn_map_lift_of_forall (.of_field A.toBase) A.isStable_top
      A.isNormalizedBlowup_id_top (RingHom.id _) (fun z f => by erw [stalkMap_id_apply]; rfl)
      (A.flow i) (fun q => by rw [PowerSeries.map_id]; rfl) (A.constantCoeff_flow i) W.U.ι
      T (fun u hu gu hgu F' hF' => by
        erw [stalkMap_id_apply]
        by_cases hx : InDom A.flowDomain i x
        · exact coeffsIn_stalkIdeal_of_eq_map hPf hN (hon i hx) (W.ι_mem u) hgu
            (hstalk _ (W.ι_mem u)) hF'
        rw [hstalk _ (W.ι_mem u)] at hF' ⊢
        exact hPo i N hN hx _ (W.ι_mem u) (mem_dom_iff.1 hu) gu hgu F' hF')
      z hz hg hF
    erw [stalkMap_id_apply] at h
    exact h
  refine ⟨T.map W.U.ι, hst, ?_, ?_⟩
  · rw [hJU]
    exact fun t ht => hI₀ t ht
  · rw [hJU]
    exact fun t ht => ht

/-- **The chart ring is realized by a stable ideal** (PC.8 fix (b), section 1.6; generalized Lemma 8.4.7, first part). Let every flow of `A` be integral, `w` a valuative point of the link, and `g ≠ 0`, `f_l` sections over the chart `U` at the centre `x` of `w` with `|f_l|_w ≤ |g|_w`. Let `R` be the chart ring, integrally closed, with `h^N / g ∈ R` for a generator `h` of `π` at `x`. Suppose the image of `g` in `R` is `u ∏ z_i^(e_i)` for pairwise non associated primes `z_i` and a unit `u`, that each `(z_i^(e_i)) ∩ 𝒪` is flow closed and torus closed, that `g R ∩ 𝒪` is closed under the flows off at `x`, and that every flow on at `x` is on at every point of `U`. Then the normalized blowups along some stable ideal realize `R`.

The ideal `P = g R ∩ 𝒪` is the intersection of the `(z_i^(e_i)) ∩ 𝒪` by Lemma Q, so it is flow and torus closed. The ideal `I₀ = (g, f_l) + π(U)^N` has germs in `P` (`map_span_sup_eq`). The saturation gives a stable `I` with `I₀ ≤ I(U)` and germs of `I(U)` in `g R`, and Lemma S (`realizesChart_of_le`) concludes. -/
theorem exists_isStable_realizesChart (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (w : A.Link)
    (hw : w.IsValuative) {q : ℕ} (g : Γ(A.X, A.stableOpen w.centre)) (hg : g ≠ 0)
    (f : Fin q → Γ(A.X, A.stableOpen w.centre))
    (hfg : ∀ l, w.seminorm (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre
        (A.mem_stableOpen w.centre) (f l)) ≤
      w.seminorm (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre
        (A.mem_stableOpen w.centre) g))
    {h : A.X.presheaf.stalk w.centre} (hπ : stalkIdeal A.boundary w.centre = Ideal.span {h})
    (N : ℕ) (hR : IsIntegrallyClosed (w.chartRing hw (A.mem_stableOpen w.centre) g f hfg))
    (hN : algebraMap _ A.X.functionField h ^ N /
      algebraMap _ A.X.functionField (A.X.presheaf.germ (A.stableOpen w.centre).1
        w.centre (A.mem_stableOpen w.centre) g) ∈
        w.chartRing hw (A.mem_stableOpen w.centre) g f hfg)
    {r : ℕ} (z : Fin r → w.chartRing hw (A.mem_stableOpen w.centre) g f hfg)
    (hz : ∀ i, Prime (z i)) (hzz : Pairwise fun i j => ¬Associated (z i) (z j))
    (u : (w.chartRing hw (A.mem_stableOpen w.centre) g f hfg)ˣ) (e : Fin r → ℕ)
    (hge : w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg
      (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre
        (A.mem_stableOpen w.centre) g) = u * ∏ i, z i ^ e i)
    (hray : ∀ i, A.IsFlowClosed w.centre ((Ideal.span {z i ^ e i}).comap
        (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg)) ∧
      A.IsTorusClosed w.centre ((Ideal.span {z i ^ e i}).comap
        (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg)))
    (hon : ∀ i, InDom A.flowDomain i w.centre →
      ∀ z ∈ (A.stableOpen w.centre : A.X.Opens), InDom A.flowDomain i z)
    (hoff : A.IsFlowClosedOff w.centre ((Ideal.span
      {w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg
        (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre (A.mem_stableOpen w.centre) g)}).comap
      (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg))) :
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧
      A.RealizesChart I w hw (A.mem_stableOpen w.centre) g f hfg := by
  have hG : algebraMap _ A.X.functionField (A.X.presheaf.germ (A.stableOpen w.centre).1
      w.centre (A.mem_stableOpen w.centre) g) ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h0
    exact hg ((injective_iff_map_eq_zero _).1
      (germ_injective_of_isIntegral A.X w.centre (A.mem_stableOpen w.centre)) g h0)
  obtain ⟨G, hGdef⟩ : ∃ G, G = w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg
      (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre (A.mem_stableOpen w.centre) g) :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal (A.X.presheaf.stalk w.centre),
      P = (Ideal.span {G}).comap (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg) :=
    ⟨_, rfl⟩
  have hP : P = ⨅ i, (Ideal.span {z i ^ e i}).comap
      (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg) := by
    rw [hPdef, hGdef, hge, span_mul_prod_pow_eq_iInf z hz hzz u e, Ideal.comap_iInf]
  have hPf : A.IsFlowClosed w.centre P := by
    rw [hP]
    exact IsFlowClosed.iInf fun i => (hray i).1
  have hPt : A.IsTorusClosed w.centre P := by
    rw [hP]
    exact IsTorusClosed.iInf fun i => (hray i).2
  have hmap : ((Ideal.span (insert g (Set.range f)) ⊔
      A.boundary.ideal (A.stableOpen w.centre) ^ N).map
        (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre
          (A.mem_stableOpen w.centre)).hom).map
        (w.toChartRing hw (A.mem_stableOpen w.centre) g f hfg) = Ideal.span {G} := by
    rw [hGdef, Ideal.map_sup, Ideal.map_pow,
      ← stalkIdeal_eq_map_germ _ (A.stableOpen w.centre) (A.mem_stableOpen w.centre), hπ,
      Ideal.map_span, Set.image_insert_eq, ← Set.range_comp]
    exact map_span_sup_eq hG hN
  have hI₀ : ∀ t ∈ Ideal.span (insert g (Set.range f)) ⊔
      A.boundary.ideal (A.stableOpen w.centre) ^ N,
      (A.X.presheaf.germ (A.stableOpen w.centre).1 w.centre
        (A.mem_stableOpen w.centre)).hom t ∈ P := fun t ht => by
    rw [hPdef, Ideal.mem_comap, ← hmap]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
  obtain ⟨I, hI, hle, hIP⟩ := exists_isStable_of_isFlowClosed hint w.centre hPf hPt hon
    (by rw [hPdef, hGdef]; exact hoff) hI₀ le_sup_right
  refine ⟨I, hI, A.realizesChart_of_le w hw (A.stableOpen w.centre) (A.mem_stableOpen w.centre)
    g hg f hfg hR I hI.2.1 (hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
    (fun l => hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨l, rfl⟩))))
    fun t ht => ?_⟩
  have h := hIP t ht
  rw [hPdef, hGdef] at h
  exact h

end LinkFrame

end Singularity
