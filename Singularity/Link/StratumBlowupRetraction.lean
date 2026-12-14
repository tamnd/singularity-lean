/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Blowup
import Singularity.Link.RetractionBound
import Singularity.Link.RetractionSkeleton
import Singularity.Link.SeminormKernel
import Singularity.Link.StratumBlowupSnc
import Singularity.Link.StratumIdealStalk

/-!
# Blowing up a stratum keeps the retraction and the skeleton

Let `(X, π)` be an snc pair over a field `k`, with `X` Noetherian, `η` the generic point of a stratum `S`, and `ρ : W ⟶ X` the blowup of `X` along `S`. This file proves Proposition 7.6.5(2) of Volume 10 (node SG0V100712): under the identification of the links `L(W, ρ^* π) ≅ L(X, π)` by restriction, the retractions onto the skeletons agree, and the skeleton of `W` is the skeleton of `X`.

The proof uses the characterization of `r(w)` by Theorem 7.5.3(3): for `v ≤ 1` on `𝒪_{X,x}` with `|·|_w ≤ v` and `|π_x|_v = e^{-1}`, `v ≤ |·|_{r(w)}` (`Singularity.LinkPoint.IsRetraction.exists_specializes_le_of_le`). Let `w` be a point of the link of `W` with centre `y`, `x = ρ(y)`, `u' = r_W(w)` and `u = r_X(ρ(w))`. Write `v_0` and `V` for the seminorms of `ρ(u')` and of `u` on `𝒪_{X,x}`.

* `v_0 ≤ V`: the seminorm `v_0` is at most `1`, above `ρ(w)` by Theorem 7.5.3(3) on `W`, and has `|π_x|_{v_0} = e^{-1}`.
* `V ≤ v_0`: let `z` generate the stalk of the ideal of `S` at `x`. The stalk map `𝒪_{X,x} → 𝒪_{W,y}` is a chart `𝒪_{X,x}[(z)/z_j]` followed by a localization. The seminorms `V` and `|·|_{ρ(w)}` agree on the `z_i` (`Singularity.LinkPoint.seminorm_eq_of_le`), and `|z_i|_w ≤ |z_j|_w` on the chart. So `V` extends to a seminorm `ũ ≤ 1` on `𝒪_{W,y}` above `|·|_w`, through the fraction field of `𝒪_{X,x}` (`Singularity.exists_mulRingSeminorm_of_isLocalization_idealChart`). Theorem 7.5.3(3) on `W` gives `ũ ≤ |·|_{u'}`, so `V ≤ v_0`.

So `ρ(u')` and `u` have the same values on all ideal sheaves, and `ρ(u') = u` (Theorem 7.3.7).

## Main results

* `Singularity.exists_mulRingSeminorm_of_isLocalization_idealChart`: a seminorm `v ≤ 1` without kernel on a domain `R` extends to a local ring of a chart `R[(z)/z_j]`, above a given seminorm `c` with `c ≤ v` on `R` and `c(z_j) ≥ v(z_j) ≥ v(z_i)`.
* `Singularity.LinkPoint.IsRetraction.eq_zero_of_seminorm_eq_zero`: the seminorm of `r(w)` on the local ring at the centre of `w` has no kernel.
* `Singularity.LinkPoint.IsRetraction.mem_skeleton`: `r(w)` lies in the skeleton.
* `Singularity.LinkPoint.mem_skeleton_iff_isRetraction`: `u` lies in the skeleton if and only if `r(u) = u`.
* `Singularity.IsBlowup.isRetraction_comap`: the restriction of `r_W(w)` is `r_X(ρ(w))`.
* `Singularity.IsBlowup.isRetraction_iff_comap`: **Proposition 7.6.5(2)**, the retractions agree.
* `Singularity.IsBlowup.image_comap_skeleton`: **Proposition 7.6.5(2)**, the skeletons agree.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

section Algebra

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] {ι : Type*} {z : ι → R} {j : ι}

/-- Let `R` be a domain, `z_i` elements of `R`, and `S` the localization of the chart `B = R[(z)/z_j]` at a prime `Q`, through `φ : B → S`. Let `v ≤ 1` be a multiplicative seminorm on `R` without kernel, and `c ≤ 1` one on `S`, with `c ≤ v` on `R`, `v(z_j) ≤ c(z_j)` and `v(z_i) ≤ v(z_j)` for all `i`. Then `v` extends to a multiplicative seminorm `v' ≤ 1` on `S` with `c ≤ v'`. Extend `v` to an absolute value `E` on the fraction field `K` of `R`; the chart is a subring of `R_{z_j} ⊆ K`. On the generators `a/z_j`, `a ∈ (z)`, of the chart `E ≤ 1`, since `v(a) ≤ v(z_j)`. For `b ∈ B` with `b z_j^n = a`, `c(b) v(z_j)^n ≤ c(b) c(z_j)^n = c(a) ≤ v(a)`, so `c(b) ≤ E(b)`. For `s ∉ Q` this gives `E(s) = 1`, as `c(s) = 1`, and `E` extends to `S`. -/
theorem exists_mulRingSeminorm_of_isLocalization_idealChart
    (Q : Ideal (idealChart (Ideal.span (Set.range z)) (z j))) [Q.IsPrime]
    (φ : idealChart (Ideal.span (Set.range z)) (z j) →+* S)
    (hloc : letI := φ.toAlgebra; IsLocalization.AtPrime S Q) {v : MulRingSeminorm R}
    (hv1 : ∀ a, v a ≤ 1) (hv0 : ∀ a, v a = 0 → a = 0) {c : MulRingSeminorm S}
    (hc1 : ∀ b, c b ≤ 1) (hcv : ∀ a, c (φ (algebraMap R _ a)) ≤ v a)
    (hj : v (z j) ≤ c (φ (algebraMap R _ (z j)))) (hzj : ∀ i, v (z i) ≤ v (z j)) :
    ∃ v' : MulRingSeminorm S, (∀ b, v' b ≤ 1) ∧ (∀ b, c b ≤ v' b) ∧
      ∀ a, v' (φ (algebraMap R _ a)) = v a := by
  classical
  let := φ.toAlgebra
  have : IsLocalization.AtPrime S Q := hloc
  have hnon : ∀ a b, v (a + b) ≤ max (v a) (v b) := seminorm_add_le_max v hv1
  have hspan : ∀ a ∈ Ideal.span (Set.range z), v a ≤ v (z j) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hzj i
    | zero => exact (map_zero v).trans_le (apply_nonneg v _)
    | add x y _ _ hx hy => exact (hnon x y).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v _) (hv1 r)).trans hx
  -- `z_j ≠ 0`, since the chart has a prime ideal
  have hzj0 : z j ≠ 0 := by
    intro h0
    have : Subsingleton (Localization.Away (z j)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (z j))
        (Submonoid.mem_powers_iff _ _ |>.mpr ⟨1, by rw [pow_one, h0]⟩)
    have : Subsingleton (idealChart (Ideal.span (Set.range z)) (z j)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    refine Ideal.IsPrime.ne_top ‹Q.IsPrime› ((Ideal.eq_top_iff_one Q).mpr ?_)
    rw [← Subsingleton.elim (0 : idealChart (Ideal.span (Set.range z)) (z j)) 1]
    exact Q.zero_mem
  have hvz : 0 < v (z j) := (apply_nonneg v _).lt_of_ne fun h => hzj0 (hv0 _ h.symm)
  -- the extension `E` of `v` to the fraction field `K` of `R`
  let K := FractionRing R
  have hker : ∀ a, algebraMap R K a = 0 ↔ v a = 0 := fun a => by
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact ⟨fun h => h ▸ map_zero v, hv0 a⟩
  have hK : ∀ x : K, ∃ a b, algebraMap R K b ≠ 0 ∧ x * algebraMap R K b = algebraMap R K a :=
    fun x => by
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
      exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2, h⟩
  let E := extendAbsoluteValue hker hK
  have hE : ∀ a, E (algebraMap R K a) = v a := extendAbsoluteValue_map hker hK
  have hEnon : IsNonarchimedean E := isNonarchimedean_extendAbsoluteValue hker hK hnon
  -- the map `θ : R_{z_j} → K` and its restriction `ψ0` to the chart
  have hu : IsUnit (algebraMap R K (z j)) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hzj0)
  let θ : Localization.Away (z j) →+* K := IsLocalization.Away.lift (z j) hu
  have hθ : ∀ a, θ (algebraMap R _ a) = algebraMap R K a := IsLocalization.Away.lift_eq (z j) hu
  have hθinv : θ (IsLocalization.Away.invSelf (z j)) * algebraMap R K (z j) = 1 := by
    rw [← hθ, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hθ0 : ∀ b, θ b = 0 → b = 0 := fun b hb => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (z j)) b
    have h' := congrArg θ h
    rw [map_mul, hb, zero_mul, hθ, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective R K)] at h'
    rw [h', map_zero] at h
    exact (IsLocalization.map_units (Localization.Away (z j)) s).mul_left_eq_zero.mp h
  let ψ0 : idealChart (Ideal.span (Set.range z)) (z j) →+* K :=
    θ.comp (idealChart (Ideal.span (Set.range z)) (z j)).val.toRingHom
  have hψ0 : ∀ a, ψ0 (algebraMap R _ a) = algebraMap R K a := fun a => hθ a
  have hψu : ∀ s : Q.primeCompl, IsUnit (ψ0 s) := fun s =>
    IsUnit.mk0 _ fun h => s.2 (by
      rw [show (s : idealChart (Ideal.span (Set.range z)) (z j)) = 0 from
        Subtype.ext (hθ0 _ h)]
      exact Q.zero_mem)
  let ψ : S →+* K := IsLocalization.lift (M := Q.primeCompl) hψu
  have hψ : ∀ b, ψ (φ b) = ψ0 b := IsLocalization.lift_eq hψu
  -- `E ≤ 1` on the chart
  have hle1 : ∀ b, E (ψ0 b) ≤ 1 := by
    rintro ⟨b, hb⟩
    change E (θ b) ≤ 1
    have hb' : b ∈ Algebra.adjoin R ((fun a => algebraMap R (Localization.Away (z j)) a *
        IsLocalization.Away.invSelf (z j)) '' (Ideal.span (Set.range z) : Set R)) := hb
    clear hb
    induction hb' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [map_mul, map_mul, hθ, hE]
      calc v a * E (θ (IsLocalization.Away.invSelf (z j)))
          ≤ v (z j) * E (θ (IsLocalization.Away.invSelf (z j))) :=
            mul_le_mul_of_nonneg_right (hspan a ha) (E.nonneg _)
        _ = 1 := by rw [mul_comm, ← hE, ← map_mul, hθinv, map_one]
    | algebraMap r =>
      rw [hθ, hE]
      exact hv1 r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (hEnon _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul]
      exact (mul_le_mul_of_nonneg_right hx (E.nonneg _)).trans (by rw [one_mul]; exact hy)
  -- `c ≤ E` on the chart
  have hcle : ∀ b, c (φ b) ≤ E (ψ0 b) := fun b => by
    obtain ⟨⟨a, s⟩, h⟩ :=
      IsLocalization.surj (Submonoid.powers (z j)) (b : Localization.Away (z j))
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    have hB : b * algebraMap R _ (s : R) = algebraMap R _ a := Subtype.ext h
    have hvs : 0 < v s := by
      rw [← hn, map_pow]
      exact pow_pos hvz n
    have hEb : E (ψ0 b) * v s = v a := by
      rw [← hE s, ← hE a, ← map_mul, ← hψ0 s, ← map_mul, hB, hψ0]
    have hcs : v s ≤ c (φ (algebraMap R _ (s : R))) := by
      rw [← hn]
      simp only [map_pow]
      exact pow_le_pow_left₀ (apply_nonneg _ _) hj n
    have hca : c (φ b) * v s ≤ v a :=
      calc c (φ b) * v s ≤ c (φ b) * c (φ (algebraMap R _ (s : R))) :=
            mul_le_mul_of_nonneg_left hcs (apply_nonneg _ _)
        _ = c (φ (algebraMap R _ a)) := by rw [← map_mul, ← map_mul, hB]
        _ ≤ v a := hcv a
    rw [← hEb] at hca
    exact le_of_mul_le_mul_right hca hvs
  have hunit : ∀ t : Q.primeCompl, c (φ t) = 1 ∧ E (ψ0 t) = 1 := fun t => by
    have h1 : c (φ t) = 1 := MulRingSeminorm.apply_eq_one_of_isUnit _ hc1
      (IsLocalization.map_units S t)
    exact ⟨h1, le_antisymm (hle1 t) (h1 ▸ hcle t)⟩
  -- the seminorm `E ∘ ψ` on `S`
  let v' : MulRingSeminorm S := comapSeminorm (MulRingNorm.ofAbsoluteValue E).toMulRingSeminorm ψ
  have hv' : ∀ x, v' x = E (ψ x) := fun _ => rfl
  have hx : ∀ x : S, ∃ b, E (ψ x) = E (ψ0 b) ∧ c x = c (φ b) := fun x => by
    obtain ⟨⟨b, t⟩, h⟩ := IsLocalization.surj Q.primeCompl x
    have h' : x * φ t = φ b := h
    refine ⟨b, ?_, ?_⟩
    · rw [← mul_one (E (ψ x)), ← (hunit t).2, ← map_mul, ← hψ t, ← hψ b, ← map_mul, h']
    · rw [← mul_one (c x), ← (hunit t).1, ← map_mul, h']
  refine ⟨v', fun x => ?_, fun x => ?_, fun a => by rw [hv', hψ, hψ0, hE]⟩
  · obtain ⟨b, hb, -⟩ := hx x
    rw [hv', hb]
    exact hle1 b
  · obtain ⟨b, hb, hcb⟩ := hx x
    rw [hv', hb, hcb]
    exact hcle b

end Algebra

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- If `u = r(w)` for an snc pair over a field, then the seminorm of `u` on the local ring `𝒪_{X,x}` at the centre `x` of `w` has no kernel: it is the monomial seminorm at the generic point `η` of the stratum through `x`, a norm, composed with the injective map `𝒪_{X,x} → 𝒪_{X,η}`. -/
theorem IsRetraction.eq_zero_of_seminorm_eq_zero {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {w u : LinkPoint X π} (hwu : w.IsRetraction u) (h : u.centre ⤳ w.centre)
    {a : X.presheaf.stalk w.centre}
    (ha : u.seminorm ((X.presheaf.stalkSpecializes h).hom a) = 0) : a = 0 := by
  obtain ⟨η, hη, hηx, -, T, z, hz, hcu, hmon⟩ := hwu
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  have hsp : (X.presheaf.stalkSpecializes h).hom a =
      (X.presheaf.stalkSpecializes hcu).hom ((X.presheaf.stalkSpecializes hηx).hom a) :=
    (congrArg (fun g => g.hom a) (TopCat.Presheaf.stalkSpecializes_comp X.presheaf hcu hηx)).symm
  have h0 : monomialNorm z (fun i : T => w.componentWeight i.1)
      ((X.presheaf.stalkSpecializes hηx).hom a) = 0 := by
    rw [← hmon, ← hsp]
    exact ha
  have ha' := (monomialNorm_eq_zero_iff_of_hasPowerSeriesExpansion
    (α := fun i : T => w.componentWeight i.1) (fun i => w.componentWeight_nonneg i.1) hexp _).mp h0
  have := hπ.isRegularScheme w.centre
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk w.centre)
  let := (X.presheaf.stalkSpecializes hηx).hom.toAlgebra
  let p := (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes hηx).hom
  have := isLocalization_atPrime_stalkSpecializes hηx p rfl
  exact IsLocalization.injective (X.presheaf.stalk η) (Ideal.primeCompl_le_nonZeroDivisors p)
    (ha'.trans (map_zero _).symm)

/-- The image `r(w)` of a point of the link of an snc pair under the retraction lies in the skeleton: it is the monomial point at the generic point `η` of a stratum with the weights `α_i(w)`, which lie in the simplex `Δ_S`, since the multiplicities of the boundary at `η` and at the centre of `w` agree. -/
theorem IsRetraction.mem_skeleton [NoetherianSpace X] (hπ : IsSncPair π) {w u : LinkPoint X π}
    (hwu : w.IsRetraction u) : u ∈ skeleton π := by
  obtain ⟨η, hη, hηx, hcomp, T, z, hz, hu⟩ := hwu
  obtain ⟨T', zx, hzx⟩ := hπ.exists_isLocalEquations w.centre
  obtain rfl : T = T' := Finset.coe_injective (hz.1.trans (hcomp.trans hzx.1.symm))
  obtain ⟨hT, h0, hsum⟩ := componentWeight_mem_stratumSimplex hπ w hzx
  obtain ⟨η', h', hη', hcomp', -, hm⟩ := hzx.exists_isStratumPoint hπ hT
  obtain rfl := hη.eq_of_specializes_of_specializes hη' hηx h' (hcomp.trans hcomp'.symm)
  refine ⟨η, hη, T, z, hz, _, ⟨h0, ?_⟩, hu⟩
  simp only [hm]
  exact hsum

/-- Theorem 7.5.3(2): a point `u` of the link of an snc pair over a field lies in the skeleton if and only if `r(u) = u`. -/
theorem mem_skeleton_iff_isRetraction [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u : LinkPoint X π} :
    u ∈ skeleton π ↔ u.IsRetraction u := by
  refine ⟨fun hu => ?_, IsRetraction.mem_skeleton hπ⟩
  obtain ⟨v, hv⟩ := exists_isRetraction f hπ u
  rwa [IsRetraction.eq_of_mem_skeleton f hπ hu hv] at hv

end LinkPoint

/-- At a point `x`, let `w` be a point of the link of an snc pair with centre `x`, and `v ≤ 1` a multiplicative seminorm on `𝒪_{X,x}` with `|·|_w ≤ v` and `|π_x|_v = e^{-1}`. The stalk at `x` of the ideal of the closure of the generic point `η` of a stratum has generators on which `v` and `w` agree. If `x` lies on the stratum, these are the local equations at `x` of the components through `η`, up to units (`Singularity.LinkPoint.seminorm_eq_of_le`). Otherwise the stalk is the unit ideal. -/
theorem exists_span_eq_seminorm_eq [IsLocallyNoetherian X] (hπ : IsSncPair π) {η : X}
    (hη : IsStratumPoint π η) (w : LinkPoint X π) (v : MulRingSeminorm (X.presheaf.stalk w.centre))
    (hv1 : ∀ a, v a ≤ 1) (hwv : ∀ a, w.seminorm a ≤ v a)
    (hvπ : seminormIdeal v (stalkIdeal π w.centre) = Real.exp (-1)) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → X.presheaf.stalk w.centre),
      stalkIdeal (componentIdeal {η}) w.centre = Ideal.span (Set.range z) ∧
        ∀ i, v (z i) = w.seminorm (z i) := by
  classical
  by_cases hξ : w.centre ∈ closure {η}
  · obtain ⟨T, zx, hzx⟩ := hπ.exists_isLocalEquations w.centre
    obtain ⟨-, -, σ, -, -, hassoc, -, hS⟩ :=
      hzx.stalkIdeal_componentIdeal_of_isStratumPoint hπ hη hξ
    refine ⟨{i : T | η ∈ i.1}, inferInstance, fun i => σ i.1, by rw [hS, Set.image_eq_range],
      fun i => ?_⟩
    obtain ⟨c, hc⟩ := hassoc i.1
    show v (σ i.1) = w.seminorm (σ i.1)
    rw [← hc, map_mul, map_mul, MulRingSeminorm.apply_eq_one_of_isUnit _ hv1 c.isUnit,
      MulRingSeminorm.apply_eq_one_of_isUnit _ w.le_one c.isUnit,
      LinkPoint.seminorm_eq_of_le hπ w hzx v hv1 hwv hvπ i.1]
  · have htop : stalkIdeal (componentIdeal {η}) w.centre = ⊤ := by
      by_contra h
      refine hξ ?_
      have h' := (fromSpecStalk_mem_support_iff (componentIdeal {η})
        (closedPoint (X.presheaf.stalk w.centre))).mpr (le_maximalIdeal h)
      rwa [Scheme.fromSpecStalk_closedPoint, ← SetLike.mem_coe, componentIdeal,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at h'
    exact ⟨PUnit.{u + 1}, inferInstance, fun _ => 1,
      by rw [htop, Set.range_const, Ideal.span_singleton_one], fun _ => by rw [map_one, map_one]⟩

/-- The closure of the generic point of a stratum lies in the boundary. -/
theorem IsStratumPoint.support_componentIdeal_le {η : X} (hη : IsStratumPoint π η) :
    (componentIdeal {η}).support ≤ π.support := by
  intro x hx
  rw [← SetLike.mem_coe, componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx
  obtain ⟨D, hD, hηD⟩ := hη.1
  exact hD.1.2 (closure_minimal (Set.singleton_subset_iff.mpr hηD)
    (isClosed_of_mem_boundaryComponents hD) hx)

variable {W : Scheme.{u}} {ρ : W ⟶ X}

/-- **Proposition 7.6.5(2) of Volume 10**, the main step. Let `(X, π)` be an snc pair over a field `k`, with `X` Noetherian, `η` the generic point of a stratum, and `ρ : W ⟶ X` the blowup of `X` along its closure. If `u' = r_W(w)` for a point `w` of the link of `W`, then the restriction of `u'` is `r_X(ρ(w))`. -/
theorem IsBlowup.isRetraction_comap {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsNoetherian X]
    (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η) (hρ : IsBlowup ρ (componentIdeal {η}))
    {w u' : LinkPoint W (π.comap ρ)} (hwu : w.IsRetraction u') :
    (LinkPoint.comap ρ w).IsRetraction (LinkPoint.comap ρ u') := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme (ρ w.centre)
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk (ρ w.centre))
  obtain ⟨u, hu⟩ := LinkPoint.exists_isRetraction f hπ (LinkPoint.comap ρ w)
  suffices h : LinkPoint.comap ρ u' = u by
    rw [h]
    exact hu
  -- Theorem 7.5.3(3) on `W`
  obtain ⟨h', hle'⟩ := hwu.exists_specializes_le (ρ ≫ f) hπW
  have hc : ρ u'.centre ⤳ ρ w.centre := ρ.base.hom.map_specializes h'
  -- the seminorm `v₀` of `ρ(u')` on `𝒪_{X,x}` is at most the seminorm of `u`
  let v₀ := comapSeminorm (LinkPoint.comap ρ u').seminorm (X.presheaf.stalkSpecializes hc).hom
  have hv₀ : ∀ a, v₀ a = u'.seminorm ((W.presheaf.stalkSpecializes h').hom
      ((ρ.stalkMap w.centre).hom a)) := fun a =>
    congrArg u'.seminorm (Scheme.Hom.stalkSpecializes_stalkMap_apply ρ u'.centre w.centre h' a)
  obtain ⟨h, hle⟩ := hu.exists_specializes_le_of_le f hπ v₀
    (fun _ => (LinkPoint.comap ρ u').le_one _) (fun a => (hle' _).trans_eq (hv₀ a).symm)
    ((BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm _ hc π).symm.trans
      (LinkPoint.comap ρ u').idealNorm_boundary)
  -- the seminorm `V` of `u` on `𝒪_{X,x}` is at most `v₀`
  let V := comapSeminorm u.seminorm (X.presheaf.stalkSpecializes h).hom
  obtain ⟨h₂, hle₂⟩ := hu.exists_specializes_le f hπ
  have hV1 : ∀ a, V a ≤ 1 := fun _ => u.le_one _
  have hV0 : ∀ a, V a = 0 → a = 0 := fun a ha => hu.eq_zero_of_seminorm_eq_zero f hπ h ha
  have hVπ : seminormIdeal V (stalkIdeal π (ρ w.centre)) = Real.exp (-1) :=
    (BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm u.toBethPoint h π).symm.trans
      u.idealNorm_boundary
  obtain ⟨ι, _, z, hJz, hz⟩ : ∃ (ι : Type u) (_ : Fintype ι) (z : ι → X.presheaf.stalk (ρ w.centre)),
      stalkIdeal (componentIdeal {η}) (ρ w.centre) = Ideal.span (Set.range z) ∧
        ∀ i, V (z i) = (LinkPoint.comap ρ w).seminorm (z i) :=
    exists_span_eq_seminorm_eq hπ hη (LinkPoint.comap ρ w) V hV1 hle₂ hVπ
  obtain ⟨j, Q, _, φ, hloc, -, hφ⟩ := hρ.exists_isLocalization_stalkMap w.centre z hJz
  have hφa : ∀ a, φ (algebraMap _ _ a) = (ρ.stalkMap w.centre).hom a := fun a =>
    RingHom.congr_fun hφ a
  -- `|z_i|_w ≤ |z_j|_w`, since `z_i = z_j (z_i / z_j)` on the chart
  have hzw : ∀ i, w.seminorm ((ρ.stalkMap w.centre).hom (z i)) ≤
      w.seminorm ((ρ.stalkMap w.centre).hom (z j)) := fun i => by
    have hmem : algebraMap _ (Localization.Away (z j)) (z i) * IsLocalization.Away.invSelf (z j) ∈
        idealChart (Ideal.span (Set.range z)) (z j) :=
      div_mem_idealChart (Ideal.subset_span ⟨i, rfl⟩)
    have hdiv : algebraMap _ (idealChart (Ideal.span (Set.range z)) (z j)) (z i) =
        algebraMap _ _ (z j) * ⟨_, hmem⟩ := Subtype.ext (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one])
    calc w.seminorm ((ρ.stalkMap w.centre).hom (z i))
        = w.seminorm (φ (algebraMap (X.presheaf.stalk (ρ w.centre)) _ (z i))) :=
          congrArg w.seminorm (hφa (z i)).symm
      _ = w.seminorm (φ (algebraMap (X.presheaf.stalk (ρ w.centre)) _ (z j))) *
          w.seminorm (φ ⟨_, hmem⟩) := by
          rw [hdiv, map_mul, map_mul]
      _ ≤ w.seminorm (φ (algebraMap (X.presheaf.stalk (ρ w.centre)) _ (z j))) :=
          mul_le_of_le_one_right (apply_nonneg _ _) (w.le_one _)
      _ = w.seminorm ((ρ.stalkMap w.centre).hom (z j)) := congrArg w.seminorm (hφa (z j))
  -- the extension `ũ` of `V` to `𝒪_{W,y}`
  obtain ⟨ũ, hũ1, hwũ, hũ⟩ := exists_mulRingSeminorm_of_isLocalization_idealChart Q φ hloc
    (v := V) hV1 hV0 (c := w.seminorm) w.le_one
    (fun a => (congrArg w.seminorm (hφa a)).trans_le (hle₂ a))
    ((hz j).trans_le (congrArg w.seminorm (hφa (z j))).symm.le)
    (fun i => (hz i).trans_le ((hzw i).trans_eq (hz j).symm))
  have hũV : ∀ a, ũ ((ρ.stalkMap w.centre).hom a) = V a := fun a =>
    (congrArg ũ (hφa a)).symm.trans (hũ a)
  have hũπ : seminormIdeal ũ (stalkIdeal (π.comap ρ) w.centre) = Real.exp (-1) :=
    (congrArg (seminormIdeal ũ) (stalkIdeal_comap π ρ w.centre)).trans
      ((seminormIdeal_map_eq hũ1 hũV _).trans hVπ)
  obtain ⟨h₃, hle₃⟩ := hwu.exists_specializes_le_of_le (ρ ≫ f) hπW ũ hũ1 hwũ hũπ
  have hVv : V = v₀ := DFunLike.ext _ _ fun a =>
    le_antisymm ((hũV a).symm.trans_le ((hle₃ _).trans_eq (hv₀ a).symm)) (hle a)
  -- so `ρ(u')` and `u` have the same values on all ideal sheaves
  refine LinkPoint.eq_of_idealNorm_eq fun J _ => ?_
  exact (BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm _ hc J).trans
    ((congrArg (fun v => seminormIdeal v (stalkIdeal J (ρ w.centre))) hVv.symm).trans
      (BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm u.toBethPoint h J).symm)

/-- **Proposition 7.6.5(2) of Volume 10**, the retractions agree. Let `(X, π)` be an snc pair over a field `k`, with `X` Noetherian, `η` the generic point of a stratum, and `ρ : W ⟶ X` the blowup of `X` along its closure. Under the identification of the links `L(W, ρ^* π) ≅ L(X, π)` by restriction, `u = r_W(w)` if and only if `ρ(u) = r_X(ρ(w))`. -/
theorem IsBlowup.isRetraction_iff_comap {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) (w u : LinkPoint W (π.comap ρ)) :
    w.IsRetraction u ↔ (LinkPoint.comap ρ w).IsRetraction (LinkPoint.comap ρ u) := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  refine ⟨hρ.isRetraction_comap f hπ hη, fun h => ?_⟩
  obtain ⟨u', hu'⟩ :=
    LinkPoint.exists_isRetraction (ρ ≫ f) (hρ.isSncPair_comap_of_isStratumPoint hπ hη) w
  obtain rfl := (hρ.isHomeomorph_comap hη.support_componentIdeal_le).injective
    (LinkPoint.IsRetraction.unique f hπ h (hρ.isRetraction_comap f hπ hη hu'))
  exact hu'

/-- **Proposition 7.6.5(2) of Volume 10**, the skeletons agree. Let `(X, π)` be an snc pair over a field `k`, with `X` Noetherian, `η` the generic point of a stratum, and `ρ : W ⟶ X` the blowup of `X` along its closure. Under the identification of the links by restriction, the skeleton of `(W, ρ^* π)` is the skeleton of `(X, π)`. -/
theorem IsBlowup.image_comap_skeleton {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) :
    LinkPoint.comap ρ '' skeleton (π.comap ρ) = skeleton π := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  ext u
  constructor
  · rintro ⟨u', hu', rfl⟩
    exact LinkPoint.IsRetraction.mem_skeleton hπ (hρ.isRetraction_comap f hπ hη
      ((LinkPoint.mem_skeleton_iff_isRetraction (ρ ≫ f) hπW).mp hu'))
  · intro hu
    obtain ⟨w, rfl⟩ := (hρ.isHomeomorph_comap hη.support_componentIdeal_le).surjective u
    obtain ⟨u', hu'⟩ := LinkPoint.exists_isRetraction (ρ ≫ f) hπW w
    exact ⟨u', LinkPoint.IsRetraction.mem_skeleton hπW hu',
      LinkPoint.IsRetraction.unique f hπ (hρ.isRetraction_comap f hπ hη hu')
        ((LinkPoint.mem_skeleton_iff_isRetraction f hπ).mp hu)⟩

end Singularity
