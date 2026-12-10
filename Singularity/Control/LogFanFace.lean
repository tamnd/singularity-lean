/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogFanLocal
import Singularity.Control.LogChartCanonical

/-!
# Face maps between log charts at a specialization

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the face maps of the log fan, for schemes whose local rings contain a field.

Let `W` be a locally Noetherian scheme whose local rings are algebras over a base field `𝕜` (in practice the prime field, `ZMod p` or `ℚ`), `π` an ideal sheaf on `W`, and pick a log chart `C x` at every point `x`, with a chart neighbourhood `N x` (`Singularity.ChartNbhd`). For a specialization `s ⤳ t` the specialization map `σ : 𝒪_{W,t} → 𝒪_{W,s}` sends the monomials of `C t` to elements `σ(e^a)` of `𝒪_{W,s}`. The point `s` lies in the chart neighbourhood of `t`, so `π_s ⊆ √(σ(e^a))` for every `a`, and by Lemma 9.1.8 (`Singularity.LogChart.forall_exists_unit_mul_of_le_radical`) each `σ(e^a)` is a unit times a monomial `e^b` of `C s`, with `b` unique. The canonical map `a ↦ b` is an additive map `(C t).monoid → (C s).monoid` (`Singularity.LogChart.expHom`); this is the face map `Singularity.faceMap`.

The face map of `s ⤳ s` is the identity and the face maps compose along `s ⤳ t ⤳ v`, both by the uniqueness of `b`. It is surjective: a monomial `e^b` of `C s` is a boundary element at `s`, so it is a unit times the germ at `s` of a monomial of the chart neighbourhood of `t`, which is `σ(e^a)`. Its kernel is the set of `a` with `σ(e^a)` a unit, the face of `C t` cut out by `s`.

## Main definitions

* `Singularity.faceMap 𝕜 N h`: the face map `(C t).monoid →+ (C s).monoid` of a specialization `h : s ⤳ t`.

## Main results

* `Singularity.ChartNbhd.exists_unit_mul_stalkSpecializes`: the image of a monomial of `C t` in `𝒪_{W,s}` is a unit times a monomial of any chart at `s`.
* `Singularity.exists_unit_mul_faceMap` and `Singularity.faceMap_eq_of`: `σ(e^a)` is a unit times `e^{faceMap a}`, and this pins `faceMap a` down.
* `Singularity.faceMap_refl` and `Singularity.faceMap_trans`: face maps form a functor on specializations.
* `Singularity.faceMap_surjective`: every face map is surjective.
* `Singularity.faceMap_eq_zero_iff`: `faceMap a = 0` exactly when `σ(e^a)` is a unit.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {W : Scheme.{u}}

namespace ChartNbhd

variable {π : W.IdealSheafData} {s t : W} {Ct : LogChart (W.presheaf.stalk t) (stalkIdeal π t)}

/-- **The radical condition at a generization.** If `s ⤳ t` and `N` is a chart neighbourhood of `t`, then `π_s ⊆ √(σ(e^a))` for every monomial `e^a` of the chart at `t`, where `σ : 𝒪_{W,t} → 𝒪_{W,s}` is the specialization map. -/
theorem le_radical_stalkSpecializes (N : ChartNbhd π t Ct) (h : s ⤳ t) (a : Ct.monoid) :
    stalkIdeal π s ≤
      (Ideal.span {(W.presheaf.stalkSpecializes h).hom (Ct.mono a)}).radical := by
  rw [← N.germ_e, stalkSpecializes_germ_apply N.mem h]
  exact N.le_radical s _ a

/-- **Monomials at a generization.** If `s ⤳ t`, `N` is a chart neighbourhood of `t` and `Cs` is a log chart at `s`, with `𝒪_{W,s}` an algebra over a base field `𝕜`, then the image in `𝒪_{W,s}` of every monomial of the chart at `t` is a unit times a monomial of `Cs`. This is Lemma 9.1.8 applied to the interior element of the chart at `t`. -/
theorem exists_unit_mul_stalkSpecializes [IsLocallyNoetherian W] (𝕜 : Type*) [Field 𝕜]
    [Algebra 𝕜 (W.presheaf.stalk s)] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    (N : ChartNbhd π t Ct) (Cs : LogChart (W.presheaf.stalk s) (stalkIdeal π s))
    (h : s ⤳ t) (a : Ct.monoid) :
    ∃ (u : (W.presheaf.stalk s)ˣ) (b : Cs.monoid),
      (W.presheaf.stalkSpecializes h).hom (Ct.mono a) = u * Cs.mono b := by
  obtain ⟨a₀, h₀, -⟩ := Ct.radical_eq
  exact Cs.forall_exists_unit_mul_of_le_radical 𝕜
    (e := fun a => (W.presheaf.stalkSpecializes h).hom (Ct.mono a))
    (by simp only [Ct.mono_zero, map_one]) (fun a b => by simp only [Ct.mono_add, map_mul]) h₀
    (N.le_radical_stalkSpecializes h _) a

end ChartNbhd

section FaceMap

variable [IsLocallyNoetherian W] (𝕜 : Type*) [Field 𝕜] [∀ x : W, Algebra 𝕜 (W.presheaf.stalk x)]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] {π : W.IdealSheafData}
  {C : ∀ x : W, LogChart (W.presheaf.stalk x) (stalkIdeal π x)}
  (N : ∀ x : W, ChartNbhd π x (C x))

/-- **The face map of a specialization.** For `h : s ⤳ t`, the additive map `(C t).monoid → (C s).monoid` sending `a` to the exponent `b` with `σ(e^a) = u e^b` for a unit `u`, where `σ : 𝒪_{W,t} → 𝒪_{W,s}` is the specialization map. It is `Singularity.LogChart.expHom` of the chart at `s`. The chart neighbourhoods `N` only enter through a proof, so the map does not depend on them. -/
noncomputable def faceMap {s t : W} (h : s ⤳ t) : (C t).monoid →+ (C s).monoid :=
  (C s).expHom 𝕜
    (e := fun a => (W.presheaf.stalkSpecializes h).hom ((C t).mono a))
    (by simp only [(C t).mono_zero, map_one]) (fun a b => by simp only [(C t).mono_add, map_mul])
    ((N t).exists_unit_mul_stalkSpecializes 𝕜 (C s) h)

/-- **The defining property of the face map.** For `h : s ⤳ t`, the image `σ(e^a)` of a monomial of the chart at `t` is a unit times the monomial `e^{faceMap h a}` of the chart at `s`. -/
theorem exists_unit_mul_faceMap {s t : W} (h : s ⤳ t) (a : (C t).monoid) :
    ∃ u : (W.presheaf.stalk s)ˣ, (W.presheaf.stalkSpecializes h).hom ((C t).mono a) =
      u * (C s).mono (faceMap 𝕜 N h a) :=
  (C s).exists_unit_mul_expHom 𝕜
    (e := fun a => (W.presheaf.stalkSpecializes h).hom ((C t).mono a))
    (by simp only [(C t).mono_zero, map_one]) (fun a b => by simp only [(C t).mono_add, map_mul])
    ((N t).exists_unit_mul_stalkSpecializes 𝕜 (C s) h) a

/-- **The face map is pinned down by its property.** If `σ(e^a) = u e^b` for a unit `u`, then `faceMap h a = b`. -/
theorem faceMap_eq_of {s t : W} (h : s ⤳ t) {a : (C t).monoid} {u : (W.presheaf.stalk s)ˣ}
    {b : (C s).monoid}
    (hab : (W.presheaf.stalkSpecializes h).hom ((C t).mono a) = u * (C s).mono b) :
    faceMap 𝕜 N h a = b :=
  (C s).expHom_eq_of 𝕜
    (e := fun a => (W.presheaf.stalkSpecializes h).hom ((C t).mono a))
    (by simp only [(C t).mono_zero, map_one]) (fun a b => by simp only [(C t).mono_add, map_mul])
    ((N t).exists_unit_mul_stalkSpecializes 𝕜 (C s) h) hab

/-- **The kernel of the face map.** `faceMap h a = 0` exactly when `σ(e^a)` is a unit in `𝒪_{W,s}`. -/
theorem faceMap_eq_zero_iff {s t : W} (h : s ⤳ t) (a : (C t).monoid) :
    faceMap 𝕜 N h a = 0 ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom ((C t).mono a)) :=
  (C s).expHom_eq_zero_iff 𝕜
    (e := fun a => (W.presheaf.stalkSpecializes h).hom ((C t).mono a))
    (by simp only [(C t).mono_zero, map_one]) (fun a b => by simp only [(C t).mono_add, map_mul])
    ((N t).exists_unit_mul_stalkSpecializes 𝕜 (C s) h) a

/-- **The face map of `s ⤳ s` is the identity**, since the specialization map is the identity. -/
theorem faceMap_refl {s : W} (h : s ⤳ s) : faceMap 𝕜 N h = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun a => faceMap_eq_of 𝕜 N h (u := 1) ?_
  rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply, Units.val_one,
    one_mul, AddMonoidHom.id_apply]

/-- **Face maps compose.** For `s ⤳ t ⤳ v`, the face map of `s ⤳ v` is the face map of `t ⤳ v` followed by that of `s ⤳ t`, since the specialization maps compose. -/
theorem faceMap_trans {s t v : W} (h : s ⤳ t) (h' : t ⤳ v) :
    faceMap 𝕜 N (h.trans h') = (faceMap 𝕜 N h).comp (faceMap 𝕜 N h') := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨u₁, hu₁⟩ := exists_unit_mul_faceMap 𝕜 N h' a
  obtain ⟨u₂, hu₂⟩ := exists_unit_mul_faceMap 𝕜 N h (faceMap 𝕜 N h' a)
  refine faceMap_eq_of 𝕜 N (h.trans h')
    (u := Units.map (W.presheaf.stalkSpecializes h).hom.toMonoidHom u₁ * u₂) ?_
  rw [← W.presheaf.stalkSpecializes_comp h h', CommRingCat.hom_comp, RingHom.comp_apply, hu₁,
    map_mul, hu₂, AddMonoidHom.comp_apply, Units.val_mul, Units.coe_map, mul_assoc]
  rfl

/-- **Face maps are surjective.** For `h : s ⤳ t`, every monomial `e^b` of the chart at `s` is a boundary element at `s`, so in the chart neighbourhood of `t` it is a unit times the germ of a monomial `e^a`. That germ is `σ(e^a)`, which is a unit times `e^{faceMap h a}`, and so `faceMap h a = b`. -/
theorem faceMap_surjective {s t : W} (h : s ⤳ t) : Function.Surjective (faceMap 𝕜 N h) := by
  intro b
  have hs : s ∈ (N t).V := h.mem_open (N t).V.isOpen (N t).mem
  obtain ⟨u, a, hua⟩ := (N t).exists_eq_unit_mul s hs ((C s).mono b)
    (nonZeroDivisors.ne_zero ((C s).mono_mem b)) ((C s).le_radical_span_mono b)
  obtain ⟨u', hu'⟩ := exists_unit_mul_faceMap 𝕜 N h a
  rw [← stalkSpecializes_germ_apply (N t).mem h, (N t).germ_e, hu', ← mul_assoc,
    ← Units.val_mul] at hua
  exact ⟨a, ((C s).eq_of_unit_mul_mono_eq_of_field 𝕜 (u := 1) (u' := u * u')
    (by rw [Units.val_one, one_mul, hua])).symm⟩

end FaceMap

end Singularity
