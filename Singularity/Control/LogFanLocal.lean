/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogChartSpread

/-!
# Chart neighbourhoods of a log regular scheme

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the local charts and the finite cover of the proof in characteristic `p`.

Let `W` be a scheme of finite type over an F-finite field of characteristic `p` whose local rings are integrally closed domains, and `π ≠ 0` an ideal sheaf on `W`. The toric step builds a cone complex out of charts at the points of `W`. This file makes the charts local. A log chart `C = (Q, e)` at `x` spreads, by Appendix A.3.2 (`KatoChartNear`), to an affine neighbourhood `V` of `x`: a multiplicative map `a ↦ e^a` from `Q` to the sections on `V` with germs the monomials of `C` at `x`, such that at every `z ∈ V` the ring `𝒪_{W,z}` is log regular for `π`, the stalk `π_z` lies in the radical of every `e^a 𝒪_{W,z}`, and every nonzero `g ∈ 𝒪_{W,z}` with `π_z ⊆ √(g)` is a unit times a germ of some `e^a`. This is `Singularity.ChartNbhd`. When `W` is quasi-compact, finitely many of these neighbourhoods cover `W`.

The radical condition does not come from A.3.2 itself. It comes from the radical condition at `x`, `π_x ⊆ √(e^{a₀})` for an interior element `a₀` of `Q`, which holds near `x` because `π` is locally finitely generated (`Singularity.exists_isAffineOpen_stalkIdeal_le_radical`). For an interior `a₀` a power of `e^{a₀}` is a multiple of every `e^a`, so the condition holds for every `a ∈ Q`.

## Main definitions

* `Singularity.ChartNbhd π x C`: an affine neighbourhood of `x` with a spread of the chart `C` as above.

## Main results

* `Singularity.exists_isAffineOpen_stalkIdeal_le_radical`: on a locally Noetherian scheme, `π_x ⊆ √(g)` spreads to `π_z ⊆ √(g)` for `z` in an affine neighbourhood of `x`.
* `Singularity.exists_chartNbhd`: every log chart at a point has a chart neighbourhood, given `KatoChartNear`.
* `Singularity.exists_finite_chartNbhd`: on a log regular `W`, finitely many chart neighbourhoods cover `W`.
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

/-- **Every log chart has a chart neighbourhood**, given Appendix A.3.2 (`KatoChartNear`). `KatoChartNear` spreads the chart `C` at `x` to sections `e^a` on an open `V₀` and gives an open `V ⊆ V₀` on which the points are log regular and the boundary sections are units times monomials. The radical condition `π_x ⊆ √(e^{a₀})` for an interior element `a₀` spreads to an affine open (`exists_isAffineOpen_stalkIdeal_le_radical`), and an affine open inside both carries the restricted chart. -/
theorem exists_chartNbhd {p : ℕ} [Fact p.Prime] (hK : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) :
    Nonempty (ChartNbhd π x C) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V₀, hx₀, e₀, he, he₀, hadd, V, hxV, hVV₀, hV⟩ := hK k hk W f hd hn π hπ x C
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

/-- **Finitely many chart neighbourhoods cover a log regular scheme**, given Appendix A.3.2 (`KatoChartNear`). Every point `x` has a log chart `C x` and a chart neighbourhood `N x` of it (`exists_chartNbhd`). The scheme `W` is quasi-compact, being quasi-compact over a field, so finitely many of the neighbourhoods cover it. -/
theorem exists_finite_chartNbhd {p : ℕ} [Fact p.Prime] (hK : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) (hreg : ∀ x : W, IsLogRegularAt π x) :
    ∃ (C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x))
      (N : ∀ x : W, ChartNbhd π x (C x)) (s : Finset W), ∀ z : W, ∃ x ∈ s, z ∈ (N x).V := by
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  let C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x) :=
    fun x => Classical.choice (hreg x)
  let N : ∀ x : W, ChartNbhd π x (C x) :=
    fun x => (exists_chartNbhd hK k hk f hd hn hπ x (C x)).some
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((N x).V : Set W))
    (fun x => (N x).V.isOpen) (fun z _ => Set.mem_iUnion.2 ⟨z, (N z).mem⟩)
  refine ⟨C, N, s, fun z => ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ z))
  exact ⟨x, hx, hz⟩

end Singularity
