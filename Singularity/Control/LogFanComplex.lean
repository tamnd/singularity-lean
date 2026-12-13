/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.StalkGeneralization
import Singularity.Control.LogChartLocalRank
import Singularity.Control.LogFanFace
import Singularity.Control.FaceMapComplex
import Singularity.Control.LogChartNear

/-!
# The log fan of a log regular scheme

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the cone complex and charts of a log regular scheme whose local rings contain a field, given chart neighbourhoods of its log charts, and in full for schemes of finite type over an F-finite field of characteristic `p`, where Appendix A.3.2 gives the chart neighbourhoods. Kato's general A.3.4 stays cited outside that setting.

Let `W` be a log regular scheme for an ideal sheaf `π`, of finite type over an F-finite field of characteristic `p`, with normal local rings. Pick a log chart `C x` and a chart neighbourhood `N x` at every point. The generic points of the log strata (`Singularity.IsLogStratumPoint`) are finite in number, and ordered by specialization they are the cells of a cone complex: the monoid of a cell `η` is the monoid of `C η`, and the map of `s ⤳ t` is the face map `Singularity.faceMap` (`Singularity.logFanComplex`). Every point `z` specializes from a unique generic point `η_z` of a log stratum whose prime in `𝒪_{W,z}` is the stratum ideal of the maximal ideal, the face map of `η_z ⤳ z` is bijective, and pulling the chart neighbourhood of `z` back along it gives the chart at `z` of the log fan data (`Singularity.nonempty_logFanData`).

## The proof

* For `η ⤳ t` with prime `𝔮` in `𝒪_{W,t}`, the point `η` is the generic point of a log stratum exactly when `𝔮 = I_{Q \ F_𝔮}` for the chart at `t` (`Singularity.isLogStratumPoint_iff_generizationPrime`).
* The kernel face of the face map of `s ⤳ t` is the face of the chart at `t` cut out by `s` (`Singularity.kerFace_faceMap`), and its rank is the drop in rank (`Singularity.rank_add_rank_face_generizationPrime`, from `Singularity.LogChart.rank_add_rank_face_of_isLocalization`).
* Every face of `C t` is the face of a stratum ideal, which is prime, so it is realized by a generic point of a log stratum, and the order of the cells is read off the stratum ideals.
* The neighbourhood of `x` avoids the closures of the finitely many generic points of log strata that do not specialize to `η_x`, so every `z` in it has `η_z ⤳ η_x`.

## Main results

* `Singularity.logFanComplex`: the cone complex of the generic points of the log strata.
* `Singularity.exists_logFanData_isRegular_cone`: the log fan data from charts and chart neighbourhoods with finitely many log strata, with regular cones on the cells below a point where the charts at the generic points of the log strata above it have regular dual cones.
* `Singularity.nonempty_logFanData_of_finite`: the log fan data from charts and chart neighbourhoods with finitely many log strata.
* `Singularity.nonempty_logFanData_of_forall`: the log fan data of a quasi-compact log regular scheme whose local rings are algebras over a base field, given a chart neighbourhood of every log chart.
* `Singularity.nonempty_logFanData`: the log fan data of a log regular scheme, with Appendix A.3.2 supplied by `Singularity.katoChartNear`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing Topology

universe u

namespace Singularity

namespace LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- The face of a chart at a prime only depends on the prime. -/
theorem face_eq_face_of_eq {𝔭 𝔮 : Ideal R} [𝔭.IsPrime] [𝔮.IsPrime] (h : 𝔭 = 𝔮) :
    C.face 𝔭 = C.face 𝔮 := by
  subst h
  rfl

end LogChart

section Assembly

variable {W : Scheme.{u}} [IsLocallyNoetherian W] (𝕜 : Type*) [Field 𝕜]
  [∀ x : W, Algebra 𝕜 (W.presheaf.stalk x)] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
  {π : W.IdealSheafData} {C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x)}
  (N : ∀ x : W, ChartNbhd π x (C x))

/-- An element of the monoid at `t` lies in the face cut out by a generization `s` exactly when its face map to `s` vanishes. -/
theorem coe_mem_face_generizationPrime_iff {s t : W} (h : s ⤳ t) (a : (C t).monoid) :
    (a : Fin (C t).rank → ℤ) ∈ (C t).face (generizationPrime h) ↔ faceMap 𝕜 N h a = 0 := by
  rw [LogChart.coe_mem_face_iff, faceMap_eq_zero_iff, isUnit_stalkSpecializes_iff]

/-- The kernel face of the face map of `s ⤳ t` is the face of the chart at `t` cut out by `s`. -/
theorem kerFace_faceMap {s t : W} (h : s ⤳ t) :
    kerFace (faceMap 𝕜 N h) = (C t).face (generizationPrime h) := by
  ext c
  rw [mem_kerFace, LogChart.mem_face]
  exact exists_congr fun hc => by
    rw [← LogChart.coe_mem_face_iff, coe_mem_face_generizationPrime_iff 𝕜 N h ⟨c, hc⟩]

include 𝕜 N in
/-- The rank of the chart at a generization `s` of `t` plus the rank of the face cut out by `s` is the rank of the chart at `t`. -/
theorem rank_add_rank_face_generizationPrime {s t : W} (h : s ⤳ t) :
    (C s).rank + Face.rank ((C t).face (generizationPrime h)) = (C t).rank := by
  let _ := (W.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  refine (C t).rank_add_rank_face_of_isLocalization (generizationPrime h) (C s) 𝕜
    (fun a => ?_) (fun b => ?_)
  · obtain ⟨u, hu⟩ := exists_unit_mul_faceMap 𝕜 N h a
    exact ⟨u, _, hu⟩
  · obtain ⟨a, rfl⟩ := faceMap_surjective 𝕜 N h b
    obtain ⟨u, hu⟩ := exists_unit_mul_faceMap 𝕜 N h a
    refine ⟨u⁻¹, a, ?_⟩
    change _ = _ * (W.presheaf.stalkSpecializes h).hom _
    rw [hu, ← mul_assoc, Units.inv_mul, one_mul]

include 𝕜 N in
/-- **Log stratum points through the chart at a specialization.** For `η ⤳ t`, the point `η` is the generic point of a log stratum exactly when its prime `𝔮` in `𝒪_{W,t}` is the stratum ideal `I_{Q \ F_𝔮}` of the chart at `t`. -/
theorem isLogStratumPoint_iff_generizationPrime {η t : W} (h : η ⤳ t) :
    IsLogStratumPoint π η ↔ generizationPrime h = (C t).stratumIdeal (generizationPrime h) := by
  have hη : η ∈ (N t).V := h.mem_open (N t).V.isOpen (N t).mem
  constructor
  · intro hst
    have := (C t).isPrime_stratumIdeal 𝕜 (generizationPrime h)
    obtain ⟨y, hy, hgy⟩ := exists_generizationPrime_eq t ((C t).stratumIdeal (generizationPrime h))
    have hyη : y ⤳ η := (generizationPrime_le_iff hy h).1 (hgy.le.trans ((C t).stratumIdeal_le _))
    have hyη' : y = η := by
      refine (N t).eq_of_specializes hη hst hyη fun a hu => ?_
      rw [← stalkSpecializes_germ_apply (N t).mem hy, (N t).germ_e, isUnit_stalkSpecializes_iff,
        hgy, LogChart.mono_mem_stratumIdeal_iff, not_not, LogChart.coe_mem_face_iff] at hu
      rw [← stalkSpecializes_germ_apply (N t).mem h, (N t).germ_e, isUnit_stalkSpecializes_iff]
      exact hu
    subst hyη'
    exact hgy
  · intro hgp y hy hu
    have hyt : y ⤳ t := hy.trans h
    have hle : generizationPrime h ≤ generizationPrime hyt := by
      refine hgp.le.trans (Ideal.span_le.2 ?_)
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      have hm : (C t).mono a ∈ generizationPrime h := by
        by_contra hm
        exact ha ((LogChart.coe_mem_face_iff a).2 hm)
      have hnu : ¬ IsUnit ((W.presheaf.stalkSpecializes h).hom ((C t).mono a)) := fun hu' =>
        (isUnit_stalkSpecializes_iff h _).1 hu' hm
      have hn := hu _ ((N t).le_radical_stalkSpecializes h a) hnu
      have e : (W.presheaf.stalkSpecializes hyt).hom ((C t).mono a) =
          (W.presheaf.stalkSpecializes hy).hom
            ((W.presheaf.stalkSpecializes h).hom ((C t).mono a)) := by
        rw [← W.presheaf.stalkSpecializes_comp hy h, CommRingCat.hom_comp, RingHom.comp_apply]
      by_contra hm'
      exact hn (e ▸ (isUnit_stalkSpecializes_iff hyt _).2 hm')
    exact (hy.antisymm ((generizationPrime_le_iff h hyt).1 hle)).eq

include 𝕜 N in
/-- A generic point of a log stratum specializing to `z` specializes to the generic point of the stratum of `z`. -/
theorem specializes_of_generizationPrime_eq {η' η z : W} (hη' : IsLogStratumPoint π η')
    (h' : η' ⤳ z) (h : η ⤳ z)
    (hgp : generizationPrime h = (C z).stratumIdeal (maximalIdeal _)) : η' ⤳ η := by
  refine (generizationPrime_le_iff h' h).1 ?_
  refine ((isLogStratumPoint_iff_generizationPrime 𝕜 N h').1 hη').le.trans (le_trans ?_ hgp.ge)
  exact (C z).stratumIdeal_anti (by rw [(C z).face_maximalIdeal]; exact bot_le)

/-- The face map of `η ⤳ z` is bijective when `η` cuts out the trivial face. -/
theorem bijective_faceMap_of_face_eq_bot {η z : W} (h : η ⤳ z)
    (hF : (C z).face (generizationPrime h) = ⊥) : Function.Bijective (faceMap 𝕜 N h) := by
  have hr := rank_add_rank_face_generizationPrime 𝕜 N h
  rw [hF, Face.rank_bot, add_zero] at hr
  exact ⟨injective_of_surjective_of_rank_eq (C z).isToric.closure_eq_top
    (C η).isToric.closure_eq_top (faceMap_surjective 𝕜 N h) hr.symm, faceMap_surjective 𝕜 N h⟩

/-- The germ at `z` of a monomial of the chart neighbourhood of `x`, pulled back along the bijective face map of `ηx ⤳ x`, is a unit times the monomial at `z` pulled back along the bijective face map of `ηz ⤳ z`. -/
theorem exists_unit_mul_germ_ofBijective_symm {x z ηx ηz : W} (hx : ηx ⤳ x) (hz : ηz ⤳ z)
    (h : ηz ⤳ ηx) (hbx : Function.Bijective (faceMap 𝕜 N hx))
    (hbz : Function.Bijective (faceMap 𝕜 N hz)) (hzV : z ∈ (N x).V) (a : (C ηx).monoid) :
    ∃ u : (W.presheaf.stalk z)ˣ, (W.presheaf.germ (N x).V z hzV).hom
        ((N x).e (Multiplicative.ofAdd ((AddEquiv.ofBijective _ hbx).symm a))) =
      u * (C z).mono ((AddEquiv.ofBijective _ hbz).symm (faceMap 𝕜 N h a)) := by
  have hηxV : ηx ∈ (N x).V := hx.mem_open (N x).V.isOpen (N x).mem
  obtain ⟨u₁, hu₁⟩ := exists_unit_mul_faceMap 𝕜 N hx ((AddEquiv.ofBijective _ hbx).symm a)
  have hfb : faceMap 𝕜 N hx ((AddEquiv.ofBijective _ hbx).symm a) = a :=
    (AddEquiv.ofBijective _ hbx).apply_symm_apply a
  rw [hfb] at hu₁
  obtain ⟨u₂, hu₂⟩ := exists_unit_mul_faceMap 𝕜 N h a
  obtain ⟨w, hw⟩ : ∃ w : (W.presheaf.stalk ηz)ˣ, (W.presheaf.stalkSpecializes hz).hom
      ((W.presheaf.germ (N x).V z hzV).hom
        ((N x).e (Multiplicative.ofAdd ((AddEquiv.ofBijective _ hbx).symm a)))) =
      w * (C ηz).mono (faceMap 𝕜 N h a) := by
    refine ⟨Units.map (W.presheaf.stalkSpecializes h).hom.toMonoidHom u₁ * u₂, ?_⟩
    rw [stalkSpecializes_germ_apply hzV hz, ← stalkSpecializes_germ_apply hηxV h,
      ← stalkSpecializes_germ_apply (N x).mem hx, (N x).germ_e, hu₁, map_mul, hu₂,
      Units.val_mul, Units.coe_map, mul_assoc]
    rfl
  have hg0 : (W.presheaf.germ (N x).V z hzV).hom
      ((N x).e (Multiplicative.ofAdd ((AddEquiv.ofBijective _ hbx).symm a))) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw
    exact nonZeroDivisors.ne_zero ((C ηz).mono_mem _) ((Units.mul_right_eq_zero _).1 hw.symm)
  obtain ⟨v, c, hvc⟩ := (N z).exists_eq_unit_mul z (N z).mem _ hg0 ((N x).le_radical z hzV _)
  rw [(N z).germ_e] at hvc
  have hc : faceMap 𝕜 N hz c = faceMap 𝕜 N h a := by
    refine faceMap_eq_of 𝕜 N hz
      (u := Units.map (W.presheaf.stalkSpecializes hz).hom.toMonoidHom v⁻¹ * w) ?_
    have e : (C z).mono c = (v⁻¹ : (W.presheaf.stalk z)ˣ) * (W.presheaf.germ (N x).V z hzV).hom
        ((N x).e (Multiplicative.ofAdd ((AddEquiv.ofBijective _ hbx).symm a))) := by
      rw [hvc, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, map_mul, hw, Units.val_mul, Units.coe_map, mul_assoc]
    rfl
  have hc' : (AddEquiv.ofBijective _ hbz).symm (faceMap 𝕜 N h a) = c := by
    rw [← hc]
    exact (AddEquiv.ofBijective _ hbz).symm_apply_apply c
  exact ⟨v, by rw [hc']; exact hvc⟩

/-- The specialization order on the generic points of the log strata. -/
abbrev stratumPointOrder : PartialOrder {η : W // IsLogStratumPoint π η} where
  le s t := s.1 ⤳ t.1
  lt s t := s.1 ⤳ t.1 ∧ ¬ t.1 ⤳ s.1
  le_refl s := specializes_refl s.1
  le_trans _ _ _ h h' := h.trans h'
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h h' := Subtype.ext (h.antisymm h').eq

/-- **The cone complex of a log regular scheme**: the cells are the generic points of the log strata, ordered by specialization, with the monoids of the charts at them and the face maps between them. -/
noncomputable def logFanComplex (hfin : {η : W | IsLogStratumPoint π η}.Finite) :
    FaceMapComplex.{u} where
  Cell := {η : W // IsLogStratumPoint π η}
  finite := hfin.to_subtype
  partialOrder := stratumPointOrder
  rank t := (C t.1).rank
  monoid t := (C t.1).monoid
  isToricMonoid t := (C t.1).isToric
  sharp t _ ha hna := (C t.1).eq_zero_of_mem_of_neg_mem ha hna
  map {s t} h := faceMap 𝕜 N (s := s.1) (t := t.1) h
  map_refl t a := DFunLike.congr_fun (faceMap_refl 𝕜 N (specializes_refl t.1)) a
  map_trans hst htw a := DFunLike.congr_fun (faceMap_trans 𝕜 N hst htw) a
  map_surjective h := faceMap_surjective 𝕜 N h
  rank_add_rank {s t} h := by
    rw [kerFace_faceMap 𝕜 N (s := s.1) (t := t.1) h]
    exact rank_add_rank_face_generizationPrime 𝕜 N h
  exists_map_of_isFace t F hF := by
    obtain ⟨𝔭, h𝔭, hF𝔭⟩ := (C t.1).exists_isPrime_face_eq 𝕜 hF
    have := (C t.1).isPrime_stratumIdeal 𝕜 𝔭
    obtain ⟨s, h, hs⟩ := exists_generizationPrime_eq t.1 ((C t.1).stratumIdeal 𝔭)
    have hst : IsLogStratumPoint π s := (isLogStratumPoint_iff_generizationPrime 𝕜 N h).2
      (hs.trans ((C t.1).stratumIdeal_congr (((C t.1).face_stratumIdeal 𝔭).symm.trans
        ((C t.1).face_eq_face_of_eq hs.symm))))
    refine ⟨⟨s, hst⟩, h, fun a => Iff.trans ?_ (coe_mem_face_generizationPrime_iff 𝕜 N h a)⟩
    rw [(C t.1).face_eq_face_of_eq hs, (C t.1).face_stratumIdeal, hF𝔭]
  le_of_map := fun {s s' t} h h' H => by
    have hs := (isLogStratumPoint_iff_generizationPrime 𝕜 N h).1 s.2
    have hs' := (isLogStratumPoint_iff_generizationPrime 𝕜 N h').1 s'.2
    refine (generizationPrime_le_iff h h').1 (hs.le.trans (le_trans ?_ hs'.ge))
    refine (C t.1).stratumIdeal_anti fun c hc => ?_
    obtain ⟨hcQ, -⟩ := LogChart.mem_face.1 hc
    exact (coe_mem_face_generizationPrime_iff 𝕜 N h ⟨c, hcQ⟩).2
      (H ⟨c, hcQ⟩ ((coe_mem_face_generizationPrime_iff 𝕜 N h' ⟨c, hcQ⟩).1 hc))

include 𝕜 N in
/-- **The log fan data from charts and chart neighbourhoods, with regular cones where the charts have them.** Given a log chart and a chart neighbourhood at every point, with local rings that are algebras over a base field `𝕜`, and finitely many generic points of log strata, the log fan data exist. The cells are the generic points of the log strata with the monoids of their charts, and the cell of `z` is a generization of `z`; so if the charts at the generic points of the log strata that generize `z` have regular dual cones, the cell of `z` and all cells below it have regular cones. -/
theorem exists_logFanData_isRegular_cone (hfin : {η : W | IsLogStratumPoint π η}.Finite)
    {P : W → Prop} (hP : ∀ η, P η → Toric.IsRegular (Toric.monoidDual (C η).monoid)) :
    ∃ D : LogFanData W π, ∀ z, (∀ η, IsLogStratumPoint π η → η ⤳ z → P η) →
      ∀ s ≤ D.cell z, Toric.IsRegular (D.K.cone s) := by
  classical
  have hprime : ∀ z : W, ((C z).stratumIdeal (maximalIdeal (W.presheaf.stalk z))).IsPrime :=
    fun z => (C z).isPrime_stratumIdeal 𝕜 _
  choose η hη hgp using fun z : W =>
    have := hprime z
    exists_generizationPrime_eq z ((C z).stratumIdeal (maximalIdeal (W.presheaf.stalk z)))
  have hst : ∀ z, IsLogStratumPoint π (η z) := fun z => by
    have := hprime z
    exact (isLogStratumPoint_iff_generizationPrime 𝕜 N (hη z)).2
      ((hgp z).trans ((C z).stratumIdeal_congr (((C z).face_stratumIdeal _).symm.trans
        ((C z).face_eq_face_of_eq (hgp z).symm))))
  have hbot : ∀ z, (C z).face (generizationPrime (hη z)) = ⊥ := fun z => by
    have := hprime z
    rw [(C z).face_eq_face_of_eq (hgp z), (C z).face_stratumIdeal, (C z).face_maximalIdeal]
  have hb : ∀ z, Function.Bijective (faceMap 𝕜 N (hη z)) := fun z =>
    bijective_faceMap_of_face_eq_bot 𝕜 N (hη z) (hbot z)
  have hnbhd : ∀ x, ∃ V : W.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, y ∈ (N x).V ∧ η y ⤳ η x := by
    intro x
    refine exists_isAffineOpen_of_eventually ?_
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ (N x).V := (N x).V.isOpen.mem_nhds (N x).mem
    have h2 : ∀ᶠ y in 𝓝 x, ∀ ξ ∈ {ξ : W | IsLogStratumPoint π ξ ∧ ¬ ξ ⤳ η x}, ¬ ξ ⤳ y := by
      refine (Filter.eventually_all_finite (hfin.subset fun ξ hξ => hξ.1)).2 fun ξ hξ => ?_
      have hx : ¬ ξ ⤳ x := fun hξx =>
        hξ.2 (specializes_of_generizationPrime_eq 𝕜 N hξ.1 hξx (hη x) (hgp x))
      exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
        fun hc => hx (specializes_iff_mem_closure.2 hc))
        fun y hy h => hy (specializes_iff_mem_closure.1 h)
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, by_contra fun h => hy2 (η y) ⟨hst y, h⟩ (hη y)⟩
  choose V hV hxV hVp using hnbhd
  have hVN : ∀ x, V x ≤ (N x).V := fun x y hy => (hVp x y hy).1
  let ψ : ∀ z, (C (η z)).monoid ≃+ (C z).monoid := fun z => (AddEquiv.ofBijective _ (hb z)).symm
  let chart : ∀ x, Multiplicative (C (η x)).monoid →* Γ(W, V x) := fun x =>
    (W.presheaf.map (homOfLE (hVN x)).op).hom.toMonoidHom.comp
      ((N x).e.comp (AddMonoidHom.toMultiplicative (ψ x).toAddMonoidHom))
  have hgerm : ∀ x z (hz : z ∈ V x) (a : (C (η x)).monoid),
      (W.presheaf.germ (V x) z hz).hom (chart x (Multiplicative.ofAdd a)) =
        (W.presheaf.germ (N x).V z (hVN x hz)).hom ((N x).e (Multiplicative.ofAdd (ψ x a))) :=
    fun x z hz a => germ_map_homOfLE (hVN x) hz _
  refine ⟨{
    K := (logFanComplex 𝕜 N hfin).toConeComplex
    cell := fun z => ⟨η z, hst z⟩
    nbhd := V
    mem_nbhd := hxV
    isAffineOpen_nbhd := hV
    chart := chart
    cell_le := fun x z hz => (hVp x z hz).2
    germ_chart := fun x z hz a => ?_
    isFaceChart := fun z => ?_ }, fun z hz s hs => ?_⟩
  · have e := FaceMapComplex.projMonoid_toConeComplex (K := logFanComplex 𝕜 N hfin)
      (s := (⟨η z, hst z⟩ : {η : W // IsLogStratumPoint π η}))
      (t := (⟨η x, hst x⟩ : {η : W // IsLogStratumPoint π η})) (hVp x z hz).2 a
    obtain ⟨u, hu⟩ := exists_unit_mul_germ_ofBijective_symm 𝕜 N (hη x) (hη z) (hVp x z hz).2
      (hb x) (hb z) (hVN x hz) a
    refine ⟨u, (hgerm x z hz a).trans (hu.trans ?_)⟩
    rw [e]
    exact (congrArg (fun y => (u : W.presheaf.stalk z) * y) ((hgerm z z (hxV z)
      (faceMap 𝕜 N (hVp x z hz).2 a)).trans ((N z).germ_e _))).symm
  · have e : (fun a : (C (η z)).monoid =>
        (W.presheaf.germ (V z) z (hxV z)).hom (chart z (Multiplicative.ofAdd a))) =
        fun a => (C z).mono (ψ z a) :=
      funext fun a => (hgerm z z (hxV z) a).trans ((N z).germ_e _)
    exact (congrArg (fun e => IsFaceChart e ⊥ (stalkIdeal π z)) e).mpr
      ((C z).isFaceChart_bot_of_addEquiv (C (η z)).isToric (ψ z))
  · exact hP s.1 (hz s.1 s.2 ((show s.1 ⤳ η z from hs).trans (hη z)))

include 𝕜 N in
/-- **The log fan data from charts and chart neighbourhoods.** Given a log chart and a chart neighbourhood at every point, with local rings that are algebras over a base field `𝕜`, and finitely many generic points of log strata, the log fan data exist (`exists_logFanData_isRegular_cone`). -/
theorem nonempty_logFanData_of_finite (hfin : {η : W | IsLogStratumPoint π η}.Finite) :
    Nonempty (LogFanData W π) :=
  let ⟨D, _⟩ := exists_logFanData_isRegular_cone 𝕜 N hfin (P := fun _ => False) fun _ h => h.elim
  ⟨D⟩

include 𝕜 in
/-- **The log fan data of a quasi-compact log regular scheme** whose local rings are algebras over a base field `𝕜`, given a chart neighbourhood of every log chart. Pick a log chart at every point; its chart neighbourhoods give finitely many generic points of log strata (`finite_setOf_isLogStratumPoint_of_forall`), and then the log fan data (`nonempty_logFanData_of_finite`). -/
theorem nonempty_logFanData_of_forall [CompactSpace W]
    (hN : ∀ (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)),
      Nonempty (ChartNbhd π x C))
    (hreg : ∀ x : W, IsLogRegularAt π x) : Nonempty (LogFanData W π) :=
  nonempty_logFanData_of_finite 𝕜 (C := fun x => Classical.choice (hreg x))
    (fun x => (hN x _).some) (finite_setOf_isLogStratumPoint_of_forall hN hreg)

end Assembly

/-- **The log fan data of a log regular scheme** (Volume 10, proof of Theorem 12.1.3, Kato [Kat94, (11.6)]) of finite type over an F-finite field of characteristic `p` with normal local rings, with Appendix A.3.2 supplied by `katoChartNear`. The local rings are algebras over `ZMod p`, and this is `nonempty_logFanData_of_forall`. -/
theorem nonempty_logFanData {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData} (hπ : π ≠ ⊥)
    (hreg : ∀ x : W, IsLogRegularAt π x) : Nonempty (LogFanData W π) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  let _ : ∀ x : W, Algebra (ZMod p) (W.presheaf.stalk x) := fun x =>
    have : CharP (W.presheaf.stalk x) p :=
      (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
    ZMod.algebra _ p
  exact nonempty_logFanData_of_forall (ZMod p) (exists_chartNbhd k hk f hd hn hπ) hreg

end Singularity
