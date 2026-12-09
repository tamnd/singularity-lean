/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonClosed
import Singularity.Link.SkeletonRetraction

/-!
# The retraction increases seminorms

This file proves Theorem 7.5.3(3) of Volume 10 for an snc pair over a field: if `u = r(w)` is the retraction of a point `w` of the link with centre `x`, then the centre of `u` is a generization of `x`, and `|f|_w ≤ |f|_u` for `f ∈ 𝒪_{X,x}`. Hence `|J|_w ≤ |J|_u` for every ideal sheaf `J`.

The proof follows the book. Let `z_i`, `i ∈ T_x`, be local equations at `x`, and extend them, up to units, to a regular system of parameters `s` of `𝒪_{X,x}`. Give the members `z_i` of `s` the weights `α_i(w) = -log |z_i|_w > 0`, and the other members of `s` the weight `0`. Then `|·|_w ≤ |·|_β` on `𝒪_{X,x}` by the maximality of monomial points (Proposition 7.2.5). The monomial point `u_0` with these weights has centre the point of the prime `𝔭 = (z_i)` of `𝒪_{X,x}`, which is the generic point `η` of the stratum through `x`, and at `η` it is the monomial point with the weights `α_i(w)` in local equations at `η` (`Singularity.BethPoint.IsMonomialAt.isMonomialAt_centre`). So `u_0 = u`.

## Main results

* `Singularity.LinkPoint.componentWeight_pos`: the coordinates `α_Z(w)` along the components through the centre are positive.
* `Singularity.BethPoint.IsMonomialAt.isMonomialAt_of_specializes`: a monomial point at `x`, with weights supported on the local equations at `x`, is the monomial point at the generic point of the stratum through `x`.
* `Singularity.LinkPoint.seminorm_eq_of_le`: a seminorm `v ≥ |·|_w` with `|π|_v = e^{-1}` agrees with `w` on local equations at the centre.
* `Singularity.LinkPoint.IsRetraction.exists_specializes_le_of_le`: such a seminorm `v` has `v ≤ |·|_{r(w)}`.
* `Singularity.LinkPoint.IsRetraction.exists_specializes_le`: Theorem 7.5.3(3), `|f|_w ≤ |f|_{r(w)}`.
* `Singularity.LinkPoint.IsRetraction.idealNorm_le`: Theorem 7.5.3(3), `|J|_w ≤ |J|_{r(w)}`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- The coordinate `α_Z(w)` of a point `w` of the link along a component `Z` through its centre is positive: `|z|_w` lies in `(0, 1)` for a local equation `z` of `Z`, which lies in the maximal ideal. -/
theorem componentWeight_pos (hπ : IsSncPair π) (w : LinkPoint X π) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk w.centre} (hz : IsLocalEquations π w.centre T z) (i : T) :
    0 < w.componentWeight i.1 := by
  obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have hm : z i ∈ maximalIdeal (X.presheaf.stalk w.centre) := by
    have hσ : σ i ∈ maximalIdeal (X.presheaf.stalk w.centre) := by
      rw [← hs.1]
      exact Ideal.subset_span (hσs i)
    rw [mem_maximalIdeal, mem_nonunits_iff] at hσ ⊢
    exact fun h => hσ ((hassoc i).isUnit_iff.mp h)
  rw [componentWeight, idealNorm_componentIdeal w.toBethPoint hz i, neg_pos]
  exact Real.log_neg (seminorm_pos hπ w hz i) (w.lt_one _ hm)

/-- A monomial point at a point `x` is the monomial point at the generic point `η` of a stratum through `x`: let `y` be a regular system of parameters of `𝒪_{X,x}`, `β ≥ 0` weights, and `u_0` the monomial point with the weights `β` in the `y_b`. Let `z_i` be local equations at `η`, with `z_i` associated to the image of `y_{j(i)}`, where `j` enumerates the `y_b` with positive weight. Then `u_0` is the monomial point at `η` with the weights `β_{j(i)}` in the `z_i`. The centre of `u_0` is the point of the prime `𝔭_β = (y_{j(i)})` (`Singularity.BethPoint.IsMonomialAt.isMonomialAt_centre`), and so is `η`, since the images of the `y_{j(i)}` generate the maximal ideal of the localization `𝒪_{X,η}`. -/
theorem _root_.Singularity.BethPoint.IsMonomialAt.isMonomialAt_of_specializes {k : Type u}
    [Field k] (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {x : X}
    [IsRegularLocalRing (X.presheaf.stalk x)] {ι : Type*} [Fintype ι] {y : ι → X.presheaf.stalk x}
    (hy : Ideal.span (Set.range y) = maximalIdeal (X.presheaf.stalk x))
    (hd : ringKrullDim (X.presheaf.stalk x) = Fintype.card ι) {β : ι → ℝ} (hβ : 0 ≤ β)
    (hexp : HasPowerSeriesExpansion y) {u0 : BethPoint X} (hu0 : u0.IsMonomialAt x y β) {η : X}
    (hη : IsStratumPoint π η) (hηx : η ⤳ x) {T : Finset (Set X)} {z : T → X.presheaf.stalk η}
    (hz : IsLocalEquations π η T z) {j : T → ι} (hj : ∀ b, 0 < β b ↔ b ∈ Set.range j)
    (hjinj : Function.Injective j)
    (hassoc : ∀ i, Associated (z i) ((X.presheaf.stalkSpecializes hηx).hom (y (j i)))) :
    u0.IsMonomialAt η z (β ∘ j) := by
  classical
  have := hπ.isRegularScheme u0.centre
  let : Algebra k (X.presheaf.stalk u0.centre) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ u0.centre trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  obtain ⟨h0, hc0, -, hexp0, hmon0⟩ := hu0.isMonomialAt_centre (k := k) hβ hy hd hexp hj hjinj
  have hwp : weightPrime y β = Ideal.span (Set.range (y ∘ j)) := by
    rw [weightPrime]
    congr 1
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, hj, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨b, ⟨i, hi⟩, hb⟩ => ⟨i, hi ▸ hb⟩, fun ⟨i, hi⟩ => ⟨j i, ⟨i, rfl⟩, hi⟩⟩
  have hP : (Ideal.span (Set.range (y ∘ j))).IsPrime := by
    rw [← hwp, ← hc0]
    exact Ideal.comap_isPrime _ _
  have := hπ.isRegularScheme η
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk η)
  set φ := (X.presheaf.stalkSpecializes hηx).hom with hφ
  obtain ⟨hzm, hd'⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have hmax : Ideal.map φ (Ideal.span (Set.range (y ∘ j))) = maximalIdeal (X.presheaf.stalk η) := by
    rw [← hzm, Ideal.map_span, ← Set.range_comp]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
        (Ideal.mem_span_singleton.mpr (hassoc i).dvd)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
        (Ideal.mem_span_singleton.mpr (hassoc i).symm.dvd)
  have hQ : (maximalIdeal (X.presheaf.stalk η)).comap φ = Ideal.span (Set.range (y ∘ j)) := by
    let := φ.toAlgebra
    have hloc := isLocalization_atPrime_stalkSpecializes hηx _ rfl
    have hPQ : Ideal.span (Set.range (y ∘ j)) ≤ (maximalIdeal (X.presheaf.stalk η)).comap φ := by
      rw [← hmax]
      exact Ideal.le_comap_map
    rw [← hmax]
    exact IsLocalization.under_map_of_isPrime_disjoint
      ((maximalIdeal (X.presheaf.stalk η)).comap φ).primeCompl (X.presheaf.stalk η) hP
      (Set.disjoint_left.mpr fun a ha haP => ha (hPQ haP))
  have hcη : u0.centre = η := eq_of_comap_maximalIdeal_eq h0 hηx (hc0.trans (hwp.trans hQ.symm))
  subst hcη
  have hexpz := exists_hasPowerSeriesExpansion (k := k) hzm hd'
  obtain ⟨h1, h1'⟩ := hmon0
  exact ⟨h1, fun a => (h1' a).trans (monomialNorm_eq_of_associated (fun i => hβ (j i)) hexp0
    hexpz (fun i => (hassoc i).symm) a)⟩

/-- At the centre `x` of a point `w` of the link of an snc pair, let `v ≤ 1` be a multiplicative seminorm on `𝒪_{X,x}` with `|·|_w ≤ v` and `|π_x|_v = e^{-1}`. Then `v` and `w` agree on local equations `z_i` at `x`: `∏ |z_i|_v^{m_i} = e^{-1} = ∏ |z_i|_w^{m_i}`, with `0 < |z_i|_w ≤ |z_i|_v` and every `m_i ≥ 1`. -/
theorem seminorm_eq_of_le (hπ : IsSncPair π) (w : LinkPoint X π) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk w.centre} (hz : IsLocalEquations π w.centre T z)
    (v : MulRingSeminorm (X.presheaf.stalk w.centre)) (hv1 : ∀ a, v a ≤ 1)
    (hwv : ∀ a, w.seminorm a ≤ v a)
    (hvπ : seminormIdeal v (stalkIdeal π w.centre) = Real.exp (-1)) (i : T) :
    v (z i) = w.seminorm (z i) := by
  classical
  refine le_antisymm (not_lt.mp fun hlt => ?_) (hwv _)
  have hv : Real.exp (-1) = ∏ j, v (z j) ^ boundaryMultiplicity π w.centre j.1 := by
    rw [← hvπ, hz.stalkIdeal_eq_span_prod_pow hπ, seminormIdeal_span_singleton hv1, map_prod]
    exact Finset.prod_congr rfl fun j _ => map_pow v (z j) _
  have hlt' : ∏ j, w.seminorm (z j) ^ boundaryMultiplicity π w.centre j.1 <
      ∏ j, v (z j) ^ boundaryMultiplicity π w.centre j.1 :=
    Finset.prod_lt_prod₀ (fun j _ => pow_pos (seminorm_pos hπ w hz j) _)
      (fun j _ => pow_le_pow_left₀ (apply_nonneg _ _) (hwv _) _)
      ⟨i, Finset.mem_univ i, pow_lt_pow_left₀ hlt (apply_nonneg _ _)
        (Nat.one_le_iff_ne_zero.mp (hz.one_le_boundaryMultiplicity hπ i))⟩
  exact hlt'.ne (by rw [← hv, exp_neg_one_eq_prod hπ w hz])

/-- Theorem 7.5.3(3), in the form used for blowups: let `u = r(w)` be the retraction of a point `w` of the link of an snc pair over a field `k`, with centre `x`, and let `v ≤ 1` be a multiplicative seminorm on `𝒪_{X,x}` with `|·|_w ≤ v` and `|π_x|_v = e^{-1}`. Then the centre of `u` is a generization of `x`, and `v(f) ≤ |f|_u` for every `f ∈ 𝒪_{X,x}`. By `Singularity.LinkPoint.seminorm_eq_of_le`, `v` has the values `e^{-α_i(w)}` on local equations at `x`, and the proof for `w` itself applies to `v`. -/
theorem IsRetraction.exists_specializes_le_of_le {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {w u : LinkPoint X π} (hwu : w.IsRetraction u)
    (v : MulRingSeminorm (X.presheaf.stalk w.centre)) (hv1 : ∀ a, v a ≤ 1)
    (hwv : ∀ a, w.seminorm a ≤ v a)
    (hvπ : seminormIdeal v (stalkIdeal π w.centre) = Real.exp (-1)) :
    ∃ h : u.centre ⤳ w.centre, ∀ a,
      v a ≤ u.seminorm ((X.presheaf.stalkSpecializes h).hom a) := by
  classical
  obtain ⟨η, hη, hηx, hcomp, T, z, hz, hu⟩ := hwu
  obtain ⟨T', zx, hzx⟩ := hπ.exists_isLocalEquations w.centre
  obtain rfl : T = T' := Finset.coe_injective (hz.1.trans (hcomp.trans hzx.1.symm))
  obtain ⟨s, hs, σ, hinj, hσs, hassoc, -⟩ := hzx.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := hπ.isRegularScheme η
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk η)
  have hαpos : ∀ i : T, 0 < w.componentWeight i.1 := componentWeight_pos hπ w hzx
  -- the weights `β` on the regular system of parameters `s`
  let σ' : T → s := fun i => ⟨σ i, hσs i⟩
  have hσ'inj : Function.Injective σ' := fun i j hij => hinj (congrArg Subtype.val hij)
  let β : s → ℝ := Function.extend σ' (fun i : T => w.componentWeight i.1) fun _ => 0
  have hβσ : ∀ i, β (σ' i) = w.componentWeight i.1 := fun i => hσ'inj.extend_apply _ _ i
  have hβ0 : ∀ b, (¬ ∃ i, σ' i = b) → β b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
  have hβ : 0 ≤ β := fun b => by
    by_cases hb : ∃ i, σ' i = b
    · obtain ⟨i, rfl⟩ := hb
      rw [hβσ]
      exact (hαpos i).le
    · rw [hβ0 b hb]
      exact le_rfl
  have hj : ∀ b, 0 < β b ↔ b ∈ Set.range σ' := fun b => by
    by_cases hb : ∃ i, σ' i = b
    · obtain ⟨i, rfl⟩ := hb
      rw [hβσ]
      exact ⟨fun _ => Set.mem_range_self i, fun _ => hαpos i⟩
    · rw [hβ0 b hb]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hb⟩
  have hrange : Ideal.span (Set.range fun b : s => (b : X.presheaf.stalk w.centre)) =
      maximalIdeal (X.presheaf.stalk w.centre) := by
    rw [← hs.1]
    congr 1
    ext b
    simp
  have hcard : ringKrullDim (X.presheaf.stalk w.centre) = Fintype.card s := by
    rw [Fintype.card_coe]
    exact hs.2.symm
  let : Algebra k (X.presheaf.stalk w.centre) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ w.centre trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hexps := exists_hasPowerSeriesExpansion (k := k) hrange hcard
  -- Proposition 7.2.5: `|·|_w ≤ |·|_β` on `𝒪_{X,x}`
  have hle : ∀ a, v a ≤ monomialNorm (fun b : s => (b : X.presheaf.stalk w.centre)) β a := by
    refine apply_le_monomialNorm v (fun a b => seminorm_add_le_max _ hv1 a b) hv1 (fun b => ?_)
    by_cases hb : ∃ i, σ' i = b
    · obtain ⟨i, rfl⟩ := hb
      obtain ⟨c, hc⟩ := hassoc i
      rw [hβσ]
      change v (σ i) ≤ _
      rw [← hc, map_mul, MulRingSeminorm.apply_eq_one_of_isUnit _ hv1 c.isUnit, mul_one,
        seminorm_eq_of_le hπ w hzx v hv1 hwv hvπ i, componentWeight, idealNorm_componentIdeal w.toBethPoint hzx i, neg_neg,
        Real.exp_log (seminorm_pos hπ w hzx i)]
    · rw [hβ0 b hb, neg_zero, Real.exp_zero]
      exact hv1 _
  -- the monomial point `u_0` with the weights `β` is `u`
  obtain ⟨u0, hu0⟩ : ∃ u0 : BethPoint X,
      u0.IsMonomialAt w.centre (fun b : s => (b : X.presheaf.stalk w.centre)) β :=
    ⟨_, BethPoint.isMonomialAt_monomialPoint w.centre hβ hexps⟩
  have hassη : ∀ i, Associated (z i) ((X.presheaf.stalkSpecializes hηx).hom (σ i)) := fun i => by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hz.2 i,
      stalkIdeal_eq_map_stalkSpecializes _ hηx, hzx.2 i, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ((hassoc i).map (X.presheaf.stalkSpecializes hηx).hom)
  have hmon := hu0.isMonomialAt_of_specializes f hπ hrange hcard hβ hexps hη hηx hz hj
    hσ'inj hassη
  have hβα : β ∘ σ' = fun i : T => w.componentWeight i.1 := funext hβσ
  rw [hβα] at hmon
  have hueq : u0 = u.toBethPoint := BethPoint.IsMonomialAt.eq hmon hu
  obtain ⟨h2, h2'⟩ := hu0
  rw [← hueq]
  exact ⟨h2, fun a => (hle a).trans (h2' a).ge⟩

/-- Theorem 7.5.3(3): if `u = r(w)` is the retraction of a point `w` of the link of an snc pair over a field `k`, then the centre of `u` is a generization of the centre `x` of `w`, and `|f|_w ≤ |f|_u` for every `f ∈ 𝒪_{X,x}`. -/
theorem IsRetraction.exists_specializes_le {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {w u : LinkPoint X π} (hwu : w.IsRetraction u) :
    ∃ h : u.centre ⤳ w.centre, ∀ a,
      w.seminorm a ≤ u.seminorm ((X.presheaf.stalkSpecializes h).hom a) :=
  hwu.exists_specializes_le_of_le f hπ w.seminorm w.le_one (fun _ => le_rfl)
    (by rw [← w.idealNorm_boundary, BethPoint.idealNorm, BethPoint.norm])

/-- Theorem 7.5.3(3): if `u = r(w)` for an snc pair over a field, then `|J|_w ≤ |J|_u` for every ideal sheaf `J`. -/
theorem IsRetraction.idealNorm_le {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {w u : LinkPoint X π} (hwu : w.IsRetraction u) (J : X.IdealSheafData) :
    w.idealNorm J ≤ u.idealNorm J := by
  obtain ⟨h, hle⟩ := hwu.exists_specializes_le f hπ
  rw [BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm u.toBethPoint h J, BethPoint.idealNorm,
    BethPoint.norm]
  refine seminormIdeal_le fun a ha => (hle a).trans ?_
  exact le_seminormIdeal (v := comapSeminorm u.seminorm (X.presheaf.stalkSpecializes h).hom)
    (fun b => u.le_one _) ha

end LinkPoint

end Singularity
