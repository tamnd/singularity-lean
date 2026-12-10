/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogChartSpread
import Singularity.Control.LogChartNear

/-!
# Chart neighbourhoods of a log regular scheme

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the local charts and the finite cover of the proof in characteristic `p`.

Let `W` be a scheme of finite type over an F-finite field of characteristic `p` whose local rings are integrally closed domains, and `π ≠ 0` an ideal sheaf on `W`. The toric step builds a cone complex out of charts at the points of `W`. This file makes the charts local. A log chart `C = (Q, e)` at `x` spreads, by Appendix A.3.2 (`katoChartNear`), to an affine neighbourhood `V` of `x`: a multiplicative map `a ↦ e^a` from `Q` to the sections on `V` with germs the monomials of `C` at `x`, such that at every `z ∈ V` the ring `𝒪_{W,z}` is log regular for `π`, the stalk `π_z` lies in the radical of every `e^a 𝒪_{W,z}`, and every nonzero `g ∈ 𝒪_{W,z}` with `π_z ⊆ √(g)` is a unit times a germ of some `e^a`. This is `Singularity.ChartNbhd`. When `W` is quasi-compact, finitely many of these neighbourhoods cover `W`.

The cells of the fan are indexed by the log strata of `W`. A point `η` is a log stratum point (`Singularity.IsLogStratumPoint`) if no proper generization `y ⤳ η` keeps every boundary germ at `η` a nonunit. On a chart neighbourhood, a boundary germ at `η` is a unit times a germ of some `e^a`, and the units among the `e^a` are controlled by finitely many generators of `Q`. So the log stratum points in `V` are the maximal points of finitely many closed sets `Y_S`, cut out by the vanishing of the generators outside `S`. A Noetherian sober space has finitely many such maximal points, hence a quasi-compact log regular `W` has finitely many log stratum points.

The radical condition does not come from A.3.2 itself. It comes from the radical condition at `x`, `π_x ⊆ √(e^{a₀})` for an interior element `a₀` of `Q`, which holds near `x` because `π` is locally finitely generated (`Singularity.exists_isAffineOpen_stalkIdeal_le_radical`). For an interior `a₀` a power of `e^{a₀}` is a multiple of every `e^a`, so the condition holds for every `a ∈ Q`.

## Main definitions

* `Singularity.ChartNbhd π x C`: an affine neighbourhood of `x` with a spread of the chart `C` as above.
* `Singularity.IsLogStratumPoint π η`: no proper generization of `η` keeps every boundary germ at `η` a nonunit.

## Main results

* `Singularity.exists_isAffineOpen_stalkIdeal_le_radical`: on a locally Noetherian scheme, `π_x ⊆ √(g)` spreads to `π_z ⊆ √(g)` for `z` in an affine neighbourhood of `x`.
* `Singularity.nonempty_chartNbhd_of_spread`: a log chart spread to a neighbourhood as in the conclusion of Appendix A.3.2 has a chart neighbourhood, in any characteristic.
* `Singularity.exists_chartNbhd`: every log chart at a point has a chart neighbourhood, by Appendix A.3.2 (`katoChartNear`).
* `Singularity.exists_finite_chartNbhd`: on a log regular `W`, finitely many chart neighbourhoods cover `W`.
* `Singularity.finite_setOf_maximal_specializes`: in a Noetherian sober space, a closed set has finitely many points maximal for generization.
* `Singularity.ChartNbhd.eq_of_specializes`: a generization `y ⤳ η` of a log stratum point `η` in `V` on which every unit `e^a` at `y` stays a unit at `η` is `η` itself.
* `Singularity.ChartNbhd.finite_setOf_isLogStratumPoint`: a chart neighbourhood holds finitely many log stratum points.
* `Singularity.exists_finite_chartNbhd_of_forall`, `Singularity.finite_setOf_isLogStratumPoint_of_forall`: the finite cover and the finiteness of log strata from chart neighbourhoods of all log charts, in any characteristic.
* `Singularity.finite_setOf_isLogStratumPoint`: a quasi-compact log regular `W` has finitely many log stratum points.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {W : Scheme.{u}}

/-- **The radical condition spreads.** On a locally Noetherian scheme `W`, let `π` be an ideal sheaf, `g` a section on an open `U` containing `x`, and suppose `π_x ⊆ √(g 𝒪_{W,x})`. Then there is an affine open `V ⊆ U` containing `x` with `π_z ⊆ √(g 𝒪_{W,z})` for every `z ∈ V`. On an affine neighbourhood `V₁ ⊆ U` of `x` the ideal `π(V₁)` has finitely many generators `s`, and the relations `c s^M ∈ g Γ(W, V₁)` with `c` a unit at `x` hold on the basic open sets of the `c`. -/
theorem exists_isAffineOpen_stalkIdeal_le_radical [IsLocallyNoetherian W] (π : W.IdealSheafData)
    {U : W.Opens} {x : W} (hx : x ∈ U) (g : Γ(W, U))
    (h : stalkIdeal π x ≤ (Ideal.span {(W.presheaf.germ U x hx).hom g}).radical) :
    ∃ V : W.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ hVU : V ≤ U, ∀ (z : W) (hz : z ∈ V),
      stalkIdeal π z ≤ (Ideal.span {(W.presheaf.germ U z (hVU hz)).hom g}).radical := by
  classical
  obtain ⟨V₁, hV₁, hx₁, hV₁U'⟩ := exists_isAffineOpen_of_eventually (U.isOpen.eventually_mem hx)
  have hV₁U : V₁ ≤ U := fun y hy => hV₁U' y hy
  have : IsNoetherianRing Γ(W, V₁) := IsLocallyNoetherian.component_noetherian ⟨V₁, hV₁⟩
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (π.ideal ⟨V₁, hV₁⟩) : (π.ideal ⟨V₁, hV₁⟩).FG)
  have hG' : Ideal.span (G : Set Γ(W, V₁)) = π.ideal ⟨V₁, hV₁⟩ := hG
  have hstalk : ∀ z (hz : z ∈ V₁),
      stalkIdeal π z = (π.ideal ⟨V₁, hV₁⟩).map (W.presheaf.germ V₁ z hz).hom :=
    fun z hz => stalkIdeal_eq_map_germ π ⟨V₁, hV₁⟩ hz
  let g₁ : Γ(W, V₁) := (W.presheaf.map (homOfLE hV₁U).op).hom g
  have hg₁ : ∀ z (hz : z ∈ V₁),
      (W.presheaf.germ V₁ z hz).hom g₁ = (W.presheaf.germ U z (hV₁U hz)).hom g :=
    fun z hz => germ_map_homOfLE hV₁U hz g
  have hgen : ∀ s ∈ G, ∃ c : Γ(W, V₁), x ∈ W.basicOpen c ∧
      ∃ M : ℕ, c * s ^ M ∈ Ideal.span {g₁} := by
    intro s hs
    have hsx : (W.presheaf.germ V₁ x hx₁).hom s ∈
        (Ideal.span {(W.presheaf.germ U x hx).hom g}).radical := by
      apply h
      rw [hstalk x hx₁, ← hG']
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hs)
    obtain ⟨M, hM⟩ := Ideal.mem_radical_iff.1 hsx
    obtain ⟨c, hcx, hc⟩ := exists_basicOpen_mul_mem hV₁ hx₁ (Ideal.span {g₁}) (a := s ^ M)
      (by rw [Ideal.map_span, Set.image_singleton, map_pow, hg₁]; exact hM)
    exact ⟨c, hcx, M, hc⟩
  choose! c hcx M hc using hgen
  obtain ⟨V, hV, hxV, hVp⟩ := exists_isAffineOpen_of_eventually (x := x)
    (p := fun y => y ∈ V₁ ∧ ∀ s ∈ G, y ∈ W.basicOpen (c s))
    ((V₁.isOpen.eventually_mem hx₁).and ((Filter.eventually_all_finset G).2 fun s hs =>
      (W.basicOpen (c s)).isOpen.eventually_mem (hcx s hs)))
  have hVV₁ : V ≤ V₁ := fun y hy => (hVp y hy).1
  refine ⟨V, hV, hxV, hVV₁.trans hV₁U, fun z hz => ?_⟩
  have hz₁ : z ∈ V₁ := hVV₁ hz
  rw [← hg₁ z hz₁, hstalk z hz₁, ← hG', Ideal.map_span, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  have hcu : IsUnit ((W.presheaf.germ V₁ z hz₁).hom (c s)) :=
    (Scheme.mem_basicOpen _ _ _ hz₁).1 ((hVp z hz).2 s hs)
  have hm := Ideal.mem_map_of_mem (W.presheaf.germ V₁ z hz₁).hom (hc s hs)
  rw [map_mul, map_pow, Ideal.map_span, Set.image_singleton] at hm
  exact Ideal.mem_radical_iff.2 ⟨M s, (Ideal.unit_mul_mem_iff_mem _ hcu).1 hm⟩

/-- A chart neighbourhood of a log chart `C` at `x`: an affine open `V` containing `x` and a multiplicative map `a ↦ e^a` from the monoid `Q` of `C` to the sections on `V`, whose germs at `x` are the monomials of `C`, such that at every `z ∈ V` the local ring is log regular for `π`, `π_z ⊆ √(e^a 𝒪_{W,z})` for every `a ∈ Q`, and every nonzero `g ∈ 𝒪_{W,z}` with `π_z ⊆ √(g)` is a unit times the germ of some `e^a`. -/
structure ChartNbhd (π : W.IdealSheafData) (x : W)
    (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) where
  /-- The affine neighbourhood `V` of `x`. -/
  V : W.Opens
  mem : x ∈ V
  isAffineOpen : IsAffineOpen V
  /-- The chart `a ↦ e^a` on `V`. -/
  e : Multiplicative C.monoid →* Γ(W, V)
  germ_e : ∀ a : C.monoid, (W.presheaf.germ V x mem).hom (e (Multiplicative.ofAdd a)) = C.mono a
  isLogRegularAt : ∀ z ∈ V, IsLogRegularAt π z
  le_radical : ∀ (z : W) (hz : z ∈ V) (a : C.monoid), stalkIdeal π z ≤
    (Ideal.span {(W.presheaf.germ V z hz).hom (e (Multiplicative.ofAdd a))}).radical
  exists_eq_unit_mul : ∀ (z : W) (hz : z ∈ V) (g : W.presheaf.stalk z), g ≠ 0 →
    stalkIdeal π z ≤ (Ideal.span {g}).radical →
      ∃ (u : (W.presheaf.stalk z)ˣ) (a : C.monoid),
        g = u * (W.presheaf.germ V z hz).hom (e (Multiplicative.ofAdd a))

/-- **A spread chart has a chart neighbourhood.** Let `C` be a log chart at `x`, spread to sections `e^a` on an open `V₀` with germs `C.mono a` at `x`, and let `V ⊆ V₀` be an open containing `x` on which the points are log regular and the boundary sections are units times germs of the `e^a`. This is the conclusion of Appendix A.3.2 (`KatoChartNear`) at `x`, and it does not involve the characteristic. The radical condition `π_x ⊆ √(e^{a₀})` for an interior element `a₀` spreads to an affine open (`exists_isAffineOpen_stalkIdeal_le_radical`), and an affine open inside both carries the restricted chart. -/
theorem nonempty_chartNbhd_of_spread [IsLocallyNoetherian W] {π : W.IdealSheafData} {x : W}
    {C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)} {V₀ : W.Opens} (hx₀ : x ∈ V₀)
    {e₀ : C.monoid → Γ(W, V₀)} (he : ∀ a, (W.presheaf.germ V₀ x hx₀).hom (e₀ a) = C.mono a)
    (he₀ : e₀ 0 = 1) (hadd : ∀ a b, e₀ (a + b) = e₀ a * e₀ b) {V : W.Opens} (hxV : x ∈ V)
    (hVV₀ : V ≤ V₀) (hV : ∀ (z : W) (hz : z ∈ V), IsLogRegularAt π z ∧
      ∀ g : W.presheaf.stalk z, g ≠ 0 → stalkIdeal π z ≤ (Ideal.span {g}).radical →
        ∃ (u : (W.presheaf.stalk z)ˣ) (a : C.monoid),
          g = u * (W.presheaf.germ V₀ z (hVV₀ hz)).hom (e₀ a)) :
    Nonempty (ChartNbhd π x C) := by
  obtain ⟨a₀, h₀, -⟩ := C.radical_eq
  have hx' : stalkIdeal π x ≤
      (Ideal.span {(W.presheaf.germ V₀ x hx₀).hom (e₀ ⟨a₀, h₀.1⟩)}).radical := by
    rw [he]
    exact C.le_radical_span_mono _
  obtain ⟨A, -, hxA, hAV₀, hA⟩ := exists_isAffineOpen_stalkIdeal_le_radical π hx₀ _ hx'
  obtain ⟨B, hB, hxB, hBp⟩ := exists_isAffineOpen_of_eventually (x := x)
    (p := fun y => y ∈ A ∧ y ∈ V) ((A.isOpen.eventually_mem hxA).and (V.isOpen.eventually_mem hxV))
  have hBV₀ : B ≤ V₀ := fun y hy => hAV₀ (hBp y hy).1
  let eB : Multiplicative C.monoid →* Γ(W, B) :=
    { toFun := fun a => (W.presheaf.map (homOfLE hBV₀).op).hom (e₀ a.toAdd)
      map_one' := by simp only [toAdd_one, he₀, map_one]
      map_mul' := fun a b => by simp only [toAdd_mul, hadd, map_mul] }
  have hgerm : ∀ (z : W) (hz : z ∈ B) (a : C.monoid),
      (W.presheaf.germ B z hz).hom (eB (Multiplicative.ofAdd a)) =
        (W.presheaf.germ V₀ z (hBV₀ hz)).hom (e₀ a) :=
    fun z hz a => germ_map_homOfLE hBV₀ hz (e₀ a)
  refine ⟨{
    V := B
    mem := hxB
    isAffineOpen := hB
    e := eB
    germ_e := fun a => (hgerm x hxB a).trans (he a)
    isLogRegularAt := fun z hz => (hV z (hBp z hz).2).1
    le_radical := fun z hz b => ?_
    exists_eq_unit_mul := fun z hz g hg hle => ?_ }⟩
  · rw [hgerm z hz b]
    let ε : C.monoid → W.presheaf.stalk z := fun a => (W.presheaf.germ V₀ z (hBV₀ hz)).hom (e₀ a)
    have hε : ∀ a b, ε (a + b) = ε a * ε b := fun a b => by simp only [ε, hadd, map_mul]
    refine (hA z (hBp z hz).1).trans ?_
    -- A power of `e^{a₀}` is a multiple of `e^b`, since `n a₀ - b ∈ Q` for some `n`.
    rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    obtain ⟨n, hn⟩ := h₀.2 b b.2
    refine Ideal.mem_radical_iff.2 ⟨n, Ideal.mem_span_singleton.2 ⟨ε ⟨_, hn⟩, ?_⟩⟩
    rw [← map_nsmul_of_map_add ε (by simp only [ε, he₀, map_one]) hε, ← hε]
    exact congrArg ε (Subtype.ext (by simp))
  · obtain ⟨u, a, rfl⟩ := (hV z (hBp z hz).2).2 g hg hle
    exact ⟨u, a, by rw [hgerm z hz a]⟩

/-- **Every log chart has a chart neighbourhood, over a field, from the face charts of the localizations**, by Appendix A.3.2 (`exists_chartNear_of_isFaceChart`). Here `k` is a field over a base field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`), and `hface` says that for every prime `𝔭` of the local ring `R` at `x` the images of the `e^a` in `R_𝔭` form a face chart along `C.face 𝔭` (Kato (7.1) at the ring level). The chart `C` spreads to sections `e^a` on an open `V₀`, with an open `V ⊆ V₀` on which the points are log regular and the boundary sections are units times monomials, and `nonempty_chartNbhd_of_spread` turns this into a chart neighbourhood. -/
theorem exists_chartNbhd_of_isFaceChart (𝕜 : Type*) [Field 𝕜]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] (k : Type u) [Field k] [Algebra 𝕜 k]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    {π : W.IdealSheafData} (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x))
    (hface : ∀ (𝔭 : Ideal (W.presheaf.stalk x)) [𝔭.IsPrime],
      IsFaceChart (fun a => algebraMap (W.presheaf.stalk x) (Localization.AtPrime 𝔭) (C.mono a))
        (C.face 𝔭)
        ((stalkIdeal π x).map (algebraMap (W.presheaf.stalk x) (Localization.AtPrime 𝔭)))) :
    Nonempty (ChartNbhd π x C) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V₀, hx₀, e₀, he, he₀, hadd, V, hxV, hVV₀, hV⟩ :=
    exists_chartNear_of_isFaceChart 𝕜 k f hd C hface
  exact nonempty_chartNbhd_of_spread hx₀ he he₀ hadd hxV hVV₀ hV

/-- **Every log chart has a chart neighbourhood**, by Appendix A.3.2 (`katoChartNear`). `katoChartNear` spreads the chart `C` at `x` to sections `e^a` on an open `V₀` and gives an open `V ⊆ V₀` on which the points are log regular and the boundary sections are units times monomials, and `nonempty_chartNbhd_of_spread` turns this into a chart neighbourhood. Over a general base field this is `exists_chartNbhd_of_isFaceChart`. -/
theorem exists_chartNbhd {p : ℕ} [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) :
    Nonempty (ChartNbhd π x C) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V₀, hx₀, e₀, he, he₀, hadd, V, hxV, hVV₀, hV⟩ := (katoChartNear p) k hk W f hd hn π hπ x C
  exact nonempty_chartNbhd_of_spread hx₀ he he₀ hadd hxV hVV₀ hV

/-- **Finitely many chart neighbourhoods cover a quasi-compact log regular scheme** on which every log chart has a chart neighbourhood. Every point `x` has a log chart `C x` and a chart neighbourhood `N x` of it, and finitely many of the neighbourhoods cover the quasi-compact `W`. -/
theorem exists_finite_chartNbhd_of_forall [CompactSpace W] {π : W.IdealSheafData}
    (hN : ∀ (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)),
      Nonempty (ChartNbhd π x C))
    (hreg : ∀ x : W, IsLogRegularAt π x) :
    ∃ (C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x))
      (N : ∀ x : W, ChartNbhd π x (C x)) (s : Finset W), ∀ z : W, ∃ x ∈ s, z ∈ (N x).V := by
  let C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x) :=
    fun x => Classical.choice (hreg x)
  let N : ∀ x : W, ChartNbhd π x (C x) := fun x => (hN x (C x)).some
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((N x).V : Set W))
    (fun x => (N x).V.isOpen) (fun z _ => Set.mem_iUnion.2 ⟨z, (N z).mem⟩)
  refine ⟨C, N, s, fun z => ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ z))
  exact ⟨x, hx, hz⟩

/-- **Finitely many chart neighbourhoods cover a log regular scheme**, by Appendix A.3.2 (`katoChartNear`). Every log chart has a chart neighbourhood (`exists_chartNbhd`), and the scheme `W` is quasi-compact, being quasi-compact over a field. -/
theorem exists_finite_chartNbhd {p : ℕ} [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) (hreg : ∀ x : W, IsLogRegularAt π x) :
    ∃ (C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x))
      (N : ∀ x : W, ChartNbhd π x (C x)) (s : Finset W), ∀ z : W, ∃ x ∈ s, z ∈ (N x).V := by
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  exact exists_finite_chartNbhd_of_forall (exists_chartNbhd k hk f hd hn hπ) hreg

/-! ### Log stratum points -/

section Strata

/-- In a Noetherian quasi-sober space, a closed set `Y` has finitely many maximal points for generization: points `η ∈ Y` such that every `y ∈ Y` with `y ⤳ η` is `η`. Each such point is the generic point of one of the finitely many irreducible closed sets whose union is `Y`. -/
theorem finite_setOf_maximal_specializes {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {Y : Set X} (hY : IsClosed Y) :
    {η | η ∈ Y ∧ ∀ y ∈ Y, y ⤳ η → y = η}.Finite := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Set.finite_empty.subset fun η _ => isEmptyElim η
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hY
  have hgen : ∀ t ∈ S, ∃ ξ, IsGenericPoint ξ t := fun t ht => QuasiSober.sober (hSi t ht) (hSc t ht)
  choose! ξ hξ using hgen
  refine (hSf.image ξ).subset ?_
  rintro η ⟨hηY, hmax⟩
  obtain ⟨t, ht, hηt⟩ := Set.mem_sUnion.1 hηY
  exact ⟨t, ht, hmax (ξ t) (Set.mem_sUnion.2 ⟨t, ht, (hξ t ht).mem⟩) ((hξ t ht).specializes hηt)⟩

/-- Let `Q` be the submonoid generated by `G`, and `φ₁`, `φ₂` monoid maps on `Q`. If `φ₂ g` is a unit whenever `φ₁ g` is, for the generators `g ∈ G`, then `φ₂ a` is a unit whenever `φ₁ a` is, for every `a ∈ Q`: a product is a unit exactly when its factors are. -/
theorem isUnit_imp_of_closure_eq {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {G : Set (Fin r → ℤ)}
    (hG : AddSubmonoid.closure G = Q) {M₁ M₂ : Type*} [CommMonoid M₁] [CommMonoid M₂]
    (φ₁ : Multiplicative Q →* M₁) (φ₂ : Multiplicative Q →* M₂)
    (h : ∀ (g : Fin r → ℤ) (hg : g ∈ G),
      IsUnit (φ₁ (Multiplicative.ofAdd ⟨g, hG.le (AddSubmonoid.subset_closure hg)⟩)) →
        IsUnit (φ₂ (Multiplicative.ofAdd ⟨g, hG.le (AddSubmonoid.subset_closure hg)⟩)))
    (a : Q) : IsUnit (φ₁ (Multiplicative.ofAdd a)) → IsUnit (φ₂ (Multiplicative.ofAdd a)) := by
  obtain ⟨a, ha⟩ := a
  refine AddSubmonoid.closure_induction (motive := fun a _ => ∀ haQ : a ∈ Q,
      IsUnit (φ₁ (Multiplicative.ofAdd ⟨a, haQ⟩)) → IsUnit (φ₂ (Multiplicative.ofAdd ⟨a, haQ⟩)))
    (fun g hg _ => h g hg) (fun _ _ => ?_) (fun b c hb hc ihb ihc haQ hu => ?_) (hG.ge ha) ha
  · rw [show Multiplicative.ofAdd (⟨0, _⟩ : Q) = 1 from rfl, map_one]
    exact isUnit_one
  · have e : Multiplicative.ofAdd (⟨b + c, haQ⟩ : Q) =
        Multiplicative.ofAdd ⟨b, hG.le hb⟩ * Multiplicative.ofAdd ⟨c, hG.le hc⟩ := rfl
    rw [e, map_mul] at hu ⊢
    obtain ⟨h₁, h₂⟩ := IsUnit.mul_iff.1 hu
    exact (ihb (hG.le hb) h₁).mul (ihc (hG.le hc) h₂)

/-- The point `η` is the generic point of a log stratum for `π`: every generization `y` of `η` at which no boundary non-unit of `𝒪_{W,η}` becomes a unit is `η` itself. A boundary element is an element `g` with `π_η ⊆ √(g)`. -/
def IsLogStratumPoint (π : W.IdealSheafData) (η : W) : Prop :=
  ∀ (y : W) (h : y ⤳ η), (∀ g : W.presheaf.stalk η, stalkIdeal π η ≤ (Ideal.span {g}).radical →
    ¬ IsUnit g → ¬ IsUnit ((W.presheaf.stalkSpecializes h).hom g)) → y = η

/-- The map of stalks along a generization `y ⤳ z` sends the germ at `z` of a section to its germ at `y`. -/
theorem stalkSpecializes_germ_apply {U : W.Opens} {y z : W} (hz : z ∈ U) (h : y ⤳ z)
    (s : Γ(W, U)) : (W.presheaf.stalkSpecializes h).hom ((W.presheaf.germ U z hz).hom s) =
      (W.presheaf.germ U y (h.mem_open U.isOpen hz)).hom s :=
  congrArg (fun φ => CommRingCat.Hom.hom φ s) (W.presheaf.germ_stalkSpecializes hz h)

namespace ChartNbhd

variable {π : W.IdealSheafData} {x : W} {C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)}
  (N : ChartNbhd π x C)

/-- A unit germ `e^a` at `z` stays a unit at every generization `y` of `z`. -/
theorem isUnit_germ_of_specializes {y z : W} (hz : z ∈ N.V) (h : y ⤳ z) (a : C.monoid)
    (hu : IsUnit ((W.presheaf.germ N.V z hz).hom (N.e (Multiplicative.ofAdd a)))) :
    IsUnit ((W.presheaf.germ N.V y (h.mem_open N.V.isOpen hz)).hom
      (N.e (Multiplicative.ofAdd a))) := by
  rw [← stalkSpecializes_germ_apply hz h]
  exact hu.map (W.presheaf.stalkSpecializes h).hom

/-- Let `η ∈ V` be the generic point of a log stratum and `y` a generization of `η`. If every `e^a` whose germ at `y` is a unit has a unit germ at `η`, then `y = η`. Every nonzero boundary element of `𝒪_{W,η}` is a unit times a germ of some `e^a`, so its image in `𝒪_{W,y}` is a unit only if the germ of `e^a` at `y` is. -/
theorem eq_of_specializes {η y : W} (hη : η ∈ N.V) (hst : IsLogStratumPoint π η) (h : y ⤳ η)
    (hu : ∀ a : C.monoid,
      IsUnit ((W.presheaf.germ N.V y (h.mem_open N.V.isOpen hη)).hom
        (N.e (Multiplicative.ofAdd a))) →
      IsUnit ((W.presheaf.germ N.V η hη).hom (N.e (Multiplicative.ofAdd a)))) : y = η := by
  refine hst y h fun g hg hnu hU => ?_
  by_cases g0 : g = 0
  · subst g0
    rw [map_zero] at hU
    exact not_isUnit_zero hU
  obtain ⟨u, a, rfl⟩ := N.exists_eq_unit_mul η hη g g0 hg
  rw [map_mul, stalkSpecializes_germ_apply hη h] at hU
  exact hnu (u.isUnit.mul (hu a (isUnit_of_mul_isUnit_right hU)))

/-- On a Noetherian scheme, a chart neighbourhood contains finitely many generic points of log strata. Let `G` generate the monoid `Q`. For a subset `S ⊆ G`, the points at which no `e^g`, `g ∈ G \ S`, is a unit form a closed set `Y_S`. A generic point `η ∈ V` of a log stratum, with `S` the set of `g ∈ G` with `e^g` a unit at `η`, is a maximal point of `Y_S` for generization (`eq_of_specializes`), and `Y_S` has finitely many of them. -/
theorem finite_setOf_isLogStratumPoint [TopologicalSpace.NoetherianSpace W] :
    {η | η ∈ N.V ∧ IsLogStratumPoint π η}.Finite := by
  classical
  obtain ⟨G₀, hG₀, hG₀f⟩ := (AddSubmonoid.fg_iff _).1 C.isToric.fg
  set G := hG₀f.toFinset
  have hG : AddSubmonoid.closure (G : Set (Fin C.rank → ℤ)) = C.monoid := by
    rw [hG₀f.coe_toFinset, hG₀]
  have hmem : ∀ g : Fin C.rank → ℤ, g ∈ G → g ∈ C.monoid := fun g hg =>
    hG.le (AddSubmonoid.subset_closure hg)
  let Y : Finset (Fin C.rank → ℤ) → Set W := fun S =>
    ⋂ (g : G) (_ : (g : Fin C.rank → ℤ) ∉ S),
      ((W.basicOpen (N.e (Multiplicative.ofAdd ⟨g, hmem g g.2⟩)) : Set W))ᶜ
  have hY : ∀ S, IsClosed (Y S) := fun S =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => (W.basicOpen _).isOpen.isClosed_compl
  refine ((G.powerset.finite_toSet).biUnion fun S _ =>
    finite_setOf_maximal_specializes (hY S)).subset ?_
  rintro η ⟨hη, hst⟩
  let S := G.filter fun g => ∃ hg : g ∈ C.monoid,
    IsUnit ((W.presheaf.germ N.V η hη).hom (N.e (Multiplicative.ofAdd ⟨g, hg⟩)))
  have hηY : η ∈ Y S := by
    refine Set.mem_iInter.2 fun g => Set.mem_iInter.2 fun hgS hb => hgS ?_
    exact Finset.mem_filter.2 ⟨g.2, hmem g g.2, (Scheme.mem_basicOpen _ _ η hη).1 hb⟩
  refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)),
    hηY, fun y hy hyη => ?_⟩
  have hyV : y ∈ N.V := hyη.mem_open N.V.isOpen hη
  refine N.eq_of_specializes hη hst hyη (isUnit_imp_of_closure_eq hG
    ((W.presheaf.germ N.V y hyV).hom.toMonoidHom.comp N.e)
    ((W.presheaf.germ N.V η hη).hom.toMonoidHom.comp N.e) fun g hg hu => ?_)
  by_contra hnu
  have hgS : g ∉ S := fun hgS => hnu (Finset.mem_filter.1 hgS).2.2
  exact Set.mem_iInter.1 (Set.mem_iInter.1 hy ⟨g, hg⟩) hgS ((Scheme.mem_basicOpen _ _ y hyV).2 hu)

end ChartNbhd

/-- **Finitely many log strata on a quasi-compact log regular scheme** on which every log chart has a chart neighbourhood. Finitely many chart neighbourhoods cover `W` (`exists_finite_chartNbhd_of_forall`), `W` is Noetherian, and each chart neighbourhood contains finitely many generic points of log strata (`ChartNbhd.finite_setOf_isLogStratumPoint`). -/
theorem finite_setOf_isLogStratumPoint_of_forall [IsLocallyNoetherian W] [CompactSpace W]
    {π : W.IdealSheafData}
    (hN : ∀ (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)),
      Nonempty (ChartNbhd π x C))
    (hreg : ∀ x : W, IsLogRegularAt π x) :
    {η : W | IsLogStratumPoint π η}.Finite := by
  have : IsNoetherian W := {}
  obtain ⟨C, N, s, hs⟩ := exists_finite_chartNbhd_of_forall hN hreg
  refine (s.finite_toSet.biUnion fun x _ => (N x).finite_setOf_isLogStratumPoint).subset
    fun η hη => ?_
  obtain ⟨x, hx, hηx⟩ := hs η
  exact Set.mem_iUnion₂.2 ⟨x, hx, hηx, hη⟩

/-- **Finitely many log strata**, by Appendix A.3.2 (`katoChartNear`). On a log regular scheme `W` of finite type over an F-finite field with normal local rings, the generic points of the log strata for `π` form a finite set: every log chart has a chart neighbourhood (`exists_chartNbhd`), and `W` is locally Noetherian and quasi-compact (`finite_setOf_isLogStratumPoint_of_forall`). -/
theorem finite_setOf_isLogStratumPoint {p : ℕ} [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) (hreg : ∀ x : W, IsLogRegularAt π x) :
    {η : W | IsLogStratumPoint π η}.Finite := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  exact finite_setOf_isLogStratumPoint_of_forall (exists_chartNbhd k hk f hd hn hπ) hreg

end Strata

end Singularity
