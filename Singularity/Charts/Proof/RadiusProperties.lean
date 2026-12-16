/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FormalFlow
import Singularity.Charts.Rescaled

/-!
# Properties of the radius of a formal flow

This file proves the properties of the radius of a formal flow (`Singularity/Charts/Proof/FormalFlow.lean`) that the proof of Statement C uses and that need no chart (item SC5 of the plan on issue #1435). Part 2 of Section 21.3 of Volume 10 lists the facts about radii: the radius is attained, it is invariant under transport by isometries, and it should be positive for full fields, upper semicontinuous under transport, and tight or cut by the cap in corank `0`. Here we prove the first two, the semicontinuity in the form the induction uses, and the behaviour of the radius under a Gauss extension.

* **The radius as a maximum.** The radius `r` is the largest `ρ ≤ cap` at which the flow is norm-nonincreasing (`Charts.FormalFlow.isGreatest_radius`). Above `r` and below the cap there is a witness `f` and `e ≥ 1` with `|coeff_e α(f)| s^e > |f|` (`Charts.FormalFlow.exists_lt_of_radius_lt`). The flow is tight at `r` when some witness attains `r` (`Charts.FormalFlow.isTightAt_radius_iff`); otherwise every inequality `|coeff_e α(f)| r^e ≤ |f|` with `f ≠ 0` and `e ≥ 1` is strict (`Charts.FormalFlow.not_isTightAt_radius_iff`).
* **Transport.** A flow `F'` of `L'` is a pushforward of the flow `F` of `L` along a `k`-algebra map `Q : L → L'` when the caps agree and `α'(Q f) = Q(α(f))` coefficientwise (`Charts.FormalFlow.IsPushforward`). Extensions are pushforwards along the inclusion (`Charts.FormalFlow.ExtendsTo.isPushforward`). Along an isometric `Q` the radius does not go up (`Charts.FormalFlow.IsPushforward.radius_le`), and along an isometric isomorphism the radius and tightness are the same (`Charts.FormalFlow.IsPushforward.radius_eq`, `Charts.FormalFlow.IsPushforward.isTightAt_iff`), as Part 2 of Section 21.3 says.
* **Semicontinuity.** The induction transports flows along embeddings that are near one another but not isometric. For a flow of positive radius `r` and `g > 1` there is a finite set `S ⊆ L` such that every pushforward along a map that keeps the absolute values on `S` has radius less than `g r` (`Charts.FormalFlow.exists_finset_radius_lt_mul`). If the flow is tight at `r`, the bound is `r` itself (`Charts.FormalFlow.exists_finset_radius_le_of_isTightAt`).
* **Gauss extensions.** If `u` is a Gauss tuple over `L` and `F'` is a flow of `L(u)` that extends `F` and fixes `u`, then `F'` is norm-nonincreasing exactly where `F` is, so `F'` has the radius of `F`, and it is tight wherever `F` is (`Charts.FormalFlow.radius_eq_of_extendsTo_adjoinTuple`, `Charts.FormalFlow.isTightAt_of_extendsTo_adjoinTuple`). This is Lemma 21.1.8(a) read for formal flows.

## What is not here

Positivity of the radius for a full field with local monomialization at all embeddings is Question 21.3.1, and tightness in corank `0` is the tightness lemma of Section 21.2. Both need charts and the log Jacobian, and are not proved here. The semicontinuity above is the form that the proof uses: the finite set `S` depends on the flow and on `g`, and the transport keeps the absolute values only on `S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal ENNReal

universe u

namespace Singularity

namespace Charts

namespace FormalFlow

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L)

/-- The coefficient of `X^e` in `α(f)` for `f ∈ L`, read in `Ω`. -/
theorem seriesCoeff_coe (e : ℕ) (f : L) :
    seriesCoeff L F.toAlgHom e (f : HahnSeries ℝ κ) =
      ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) := by
  rw [seriesCoeff, ofAmbient_coe]

/-- The coefficient of `X^0` in `α(f)` is `f`. -/
theorem seriesCoeff_zero (f : L) :
    seriesCoeff L F.toAlgHom 0 (f : HahnSeries ℝ κ) = f := by
  rw [seriesCoeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_eq]

/-! ### The radius as a maximum -/

/-- The radius is the largest `ρ ≤ cap` at which the flow is norm-nonincreasing. -/
theorem isGreatest_radius :
    IsGreatest {ρ | ρ ≤ F.cap ∧ IsNormNonincreasingAt L F.toAlgHom ρ} F.radius :=
  ⟨⟨F.radius_le_cap, F.isNormNonincreasingAt_radius⟩, fun _ hρ => (F.isNormNonincreasingAt_iff hρ.1).1 hρ.2⟩

/-- The radius is positive exactly when the flow is norm-nonincreasing at some `ρ > 0`. -/
theorem radius_pos_iff : 0 < F.radius ↔ ∃ ρ : ℝ≥0, 0 < ρ ∧ IsNormNonincreasingAt L F.toAlgHom ρ :=
  ⟨fun h => ⟨F.radius, h, F.isNormNonincreasingAt_radius⟩, fun ⟨_, hρ, h⟩ =>
    (lt_min F.cap_pos hρ).trans_le (F.min_cap_le_radius h)⟩

/-- A witness above the radius: for `r < s ≤ cap` there are `f ∈ L` and `e ≥ 1` with `|f| < |coeff_e α(f)| s^e`. -/
theorem exists_lt_of_radius_lt {s : ℝ≥0} (hs : F.radius < s) (hsc : s ≤ F.cap) :
    ∃ f : L, ∃ e : ℕ, 1 ≤ e ∧
      absVal (f : HahnSeries ℝ κ) < absVal (seriesCoeff L F.toAlgHom e f) * s ^ e := by
  have hn : ¬ IsNormNonincreasingAt L F.toAlgHom s := fun h =>
    hs.not_ge ((F.isNormNonincreasingAt_iff hsc).1 h)
  simp only [IsNormNonincreasingAt, not_forall, not_le] at hn
  obtain ⟨f, e, he⟩ := hn
  refine ⟨f, e, Nat.one_le_iff_ne_zero.2 fun he0 => ?_, he⟩
  subst he0
  rw [seriesCoeff_zero, pow_zero, mul_one] at he
  exact he.false

/-- The flow is tight at its radius exactly when some `f ≠ 0` and `e ≥ 1` give `|coeff_e α(f)| r^e = |f|`. -/
theorem isTightAt_radius_iff :
    IsTightAt L F.toAlgHom F.radius ↔ ∃ f : L, f ≠ 0 ∧ ∃ e : ℕ, 1 ≤ e ∧
      absVal (seriesCoeff L F.toAlgHom e f) * F.radius ^ e = absVal (f : HahnSeries ℝ κ) :=
  ⟨fun h => h.2, fun h => ⟨F.isNormNonincreasingAt_radius, h⟩⟩

/-- The flow is not tight at its radius exactly when `|coeff_e α(f)| r^e < |f|` for every `f ≠ 0` and every `e ≥ 1`. -/
theorem not_isTightAt_radius_iff :
    ¬ IsTightAt L F.toAlgHom F.radius ↔ ∀ f : L, f ≠ 0 → ∀ e : ℕ, 1 ≤ e →
      absVal (seriesCoeff L F.toAlgHom e f) * F.radius ^ e < absVal (f : HahnSeries ℝ κ) := by
  rw [isTightAt_radius_iff]
  refine ⟨fun h f hf e he => lt_of_le_of_ne (F.isNormNonincreasingAt_radius f e)
    fun heq => h ⟨f, hf, e, he, heq⟩, fun h ⟨f, hf, e, he, heq⟩ => (h f hf e he).ne heq⟩

/-! ### Transport -/

section Transport

variable {L' : IntermediateField k (HahnSeries ℝ κ)}

/-- The flow `F'` of `L'` is a pushforward of the flow `F` of `L` along the `k`-algebra map `Q : L → L'`: the caps agree and `coeff_e α'(Q f) = Q(coeff_e α(f))` for all `f ∈ L` and `e`. -/
structure IsPushforward (F : FormalFlow L) (Q : L →ₐ[k] L') (F' : FormalFlow L') : Prop where
  cap_eq : F'.cap = F.cap
  coeff_map : ∀ (f : L) (e : ℕ),
    PowerSeries.coeff e (F'.toAlgHom (Q f)) = Q (PowerSeries.coeff e (F.toAlgHom f))

variable {F} {Q : L →ₐ[k] L'} {F' : FormalFlow L'}

/-- The coefficients of a pushforward, read in `Ω`. -/
theorem IsPushforward.seriesCoeff_eq (h : F.IsPushforward Q F') (f : L) (e : ℕ) :
    seriesCoeff L' F'.toAlgHom e (Q f : HahnSeries ℝ κ) =
      ((Q (PowerSeries.coeff e (F.toAlgHom f)) : L') : HahnSeries ℝ κ) := by
  rw [seriesCoeff_coe, h.coeff_map]

/-- If `Q` keeps the absolute values of `f` and of `coeff_e α(f)`, then the inequality of norm-nonincreasing at `ρ` for `f` and `e` is the same for `F` and for its pushforward. -/
theorem IsPushforward.le_iff (h : F.IsPushforward Q F') {f : L} {e : ℕ} {ρ : ℝ≥0}
    (hf : absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ))
    (hc : absVal ((Q (PowerSeries.coeff e (F.toAlgHom f)) : L') : HahnSeries ℝ κ) =
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ)) :
    absVal (seriesCoeff L' F'.toAlgHom e (Q f : HahnSeries ℝ κ)) * ρ ^ e ≤
        absVal ((Q f : L') : HahnSeries ℝ κ) ↔
      absVal (seriesCoeff L F.toAlgHom e f) * ρ ^ e ≤ absVal (f : HahnSeries ℝ κ) := by
  rw [h.seriesCoeff_eq, hc, hf, seriesCoeff_coe]

/-- Along an isometric map, a pushforward that is norm-nonincreasing at `ρ` comes from a flow that is norm-nonincreasing at `ρ`. -/
theorem IsPushforward.isNormNonincreasingAt (h : F.IsPushforward Q F')
    (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ)) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L' F'.toAlgHom ρ) : IsNormNonincreasingAt L F.toAlgHom ρ :=
  fun f e => (h.le_iff (hQ f) (hQ _)).1 (hρ (Q f) e)

/-- Along an isometric map the radius does not go up. -/
theorem IsPushforward.radius_le (h : F.IsPushforward Q F')
    (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ)) :
    F'.radius ≤ F.radius :=
  (F.isNormNonincreasingAt_iff (F'.radius_le_cap.trans h.cap_eq.le)).1
    (h.isNormNonincreasingAt hQ F'.isNormNonincreasingAt_radius)

/-- Along an isometric surjective map, the flow and its pushforward are norm-nonincreasing at the same `ρ`. -/
theorem IsPushforward.isNormNonincreasingAt_iff (h : F.IsPushforward Q F')
    (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ))
    (hs : Function.Surjective Q) {ρ : ℝ≥0} :
    IsNormNonincreasingAt L' F'.toAlgHom ρ ↔ IsNormNonincreasingAt L F.toAlgHom ρ := by
  refine ⟨h.isNormNonincreasingAt hQ, fun hρ f' e => ?_⟩
  obtain ⟨f, rfl⟩ := hs f'
  exact (h.le_iff (hQ f) (hQ _)).2 (hρ f e)

/-- Along an isometric isomorphism the radius is the same. -/
theorem IsPushforward.radius_eq (h : F.IsPushforward Q F')
    (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ))
    (hs : Function.Surjective Q) : F'.radius = F.radius :=
  le_antisymm (h.radius_le hQ) ((F'.isNormNonincreasingAt_iff (F.radius_le_cap.trans h.cap_eq.ge)).1
    ((h.isNormNonincreasingAt_iff hQ hs).2 F.isNormNonincreasingAt_radius))

/-- Along an isometric isomorphism tightness is the same. -/
theorem IsPushforward.isTightAt_iff (h : F.IsPushforward Q F')
    (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ))
    (hs : Function.Surjective Q) {ρ : ℝ≥0} :
    IsTightAt L' F'.toAlgHom ρ ↔ IsTightAt L F.toAlgHom ρ := by
  have hQ0 : ∀ f : L, Q f = 0 ↔ f = 0 := fun f => ⟨fun h0 => by simpa using (Q : L →+* L').injective (h0.trans (map_zero Q).symm), fun h0 => by rw [h0, map_zero]⟩
  refine and_congr (h.isNormNonincreasingAt_iff hQ hs) ⟨fun ⟨f', hf', e, he, heq⟩ => ?_,
    fun ⟨f, hf, e, he, heq⟩ => ⟨Q f, (hQ0 f).not.2 hf, e, he, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := hs f'
    refine ⟨f, (hQ0 f).not.1 hf', e, he, ?_⟩
    rwa [h.seriesCoeff_eq, hQ, hQ, ← seriesCoeff_coe] at heq
  · rw [h.seriesCoeff_eq, hQ, hQ, ← seriesCoeff_coe, heq]

/-- An extension of a flow is its pushforward along the inclusion. -/
theorem ExtendsTo.isPushforward (h : F.ExtendsTo F') :
    F.IsPushforward (IntermediateField.inclusion h.le) F' where
  cap_eq := h.cap_eq
  coeff_map f e := by
    apply Subtype.ext
    have := h.seriesCoeff_eq f f.2 e
    rw [seriesCoeff, ofAmbient_of_mem (h.le f.2), F.seriesCoeff_coe] at this
    exact this

/-- The inclusion of a subfield is isometric. -/
theorem absVal_inclusion (hLL' : L ≤ L') (f : L) :
    absVal ((IntermediateField.inclusion hLL' f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ) :=
  rfl

end Transport

/-! ### Semicontinuity under transport -/

section Semicontinuity

open scoped Classical in
/-- **Semicontinuity of the radius under transport.** For a flow of positive radius `r` and `g > 1` there is a finite set `S ⊆ L` such that every pushforward of the flow, along a map that keeps the absolute values of the elements of `S`, has radius less than `g r`. -/
theorem exists_finset_radius_lt_mul (hr : 0 < F.radius) {g : ℝ≥0} (hg : 1 < g) :
    ∃ S : Finset L, ∀ (L' : IntermediateField k (HahnSeries ℝ κ)) (Q : L →ₐ[k] L')
      (F' : FormalFlow L'), F.IsPushforward Q F' →
      (∀ f ∈ S, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ)) →
      F'.radius < F.radius * g := by
  have hrg : F.radius < F.radius * g := lt_mul_of_one_lt_right hr hg
  rcases F.radius_le_cap.eq_or_lt with hc | hc
  · refine ⟨∅, fun L' Q F' h _ => ?_⟩
    calc F'.radius ≤ F'.cap := F'.radius_le_cap
      _ = F.radius := h.cap_eq.trans hc.symm
      _ < F.radius * g := hrg
  set s := min (F.radius * g) F.cap
  obtain ⟨f, e, he, hlt⟩ := F.exists_lt_of_radius_lt (s := s) (lt_min hrg hc) (min_le_right _ _)
  refine ⟨{f, PowerSeries.coeff e (F.toAlgHom f)}, fun L' Q F' h hS => ?_⟩
  have hn : ¬ IsNormNonincreasingAt L' F'.toAlgHom s := fun hs' => by
    have := (h.le_iff (hS f (by simp)) (hS _ (by simp))).1 (hs' (Q f) e)
    exact this.not_gt hlt
  exact (F'.radius_lt_of_not_isNormNonincreasingAt hn).trans_le (min_le_left _ _)

open scoped Classical in
/-- If the flow is tight at its radius `r`, there is a finite set `S ⊆ L` such that every pushforward of the flow, along a map that keeps the absolute values of the elements of `S`, has radius at most `r`. -/
theorem exists_finset_radius_le_of_isTightAt (ht : IsTightAt L F.toAlgHom F.radius) :
    ∃ S : Finset L, ∀ (L' : IntermediateField k (HahnSeries ℝ κ)) (Q : L →ₐ[k] L')
      (F' : FormalFlow L'), F.IsPushforward Q F' →
      (∀ f ∈ S, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ)) →
      F'.radius ≤ F.radius := by
  obtain ⟨-, f, hf, e, he, heq⟩ := ht
  refine ⟨{f, PowerSeries.coeff e (F.toAlgHom f)}, fun L' Q F' h hS => ?_⟩
  have hf0 : 0 < absVal (f : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by exact_mod_cast hf))
  have hc0 : 0 < absVal (seriesCoeff L F.toAlgHom e f) := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul] at heq
    exact hf0.ne heq
  have := (h.le_iff (ρ := F'.radius) (hS f (by simp)) (hS _ (by simp))).1
    (F'.isNormNonincreasingAt_radius (Q f) e)
  rw [← heq] at this
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.one_le_iff_ne_zero.1 he)).1
    (le_of_mul_le_mul_left this hc0)

end Semicontinuity

/-! ### Gauss extensions -/

section Gauss

variable {ι : Type*} {u : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} {F}
  {F' : FormalFlow (adjoinTuple L u)}

/-- Let `u` be a Gauss tuple over `L` and `F'` a flow of `L(u)` that extends `F` and fixes `u`. Then `F'` is norm-nonincreasing at `ρ` exactly when `F` is (Lemma 21.1.8(a)). -/
theorem isNormNonincreasingAt_iff_of_extendsTo_adjoinTuple (hu : IsGaussTuple L u c)
    (h : F.ExtendsTo F')
    (hfix : ∀ i, F'.toAlgHom (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {ρ : ℝ≥0} :
    IsNormNonincreasingAt (adjoinTuple L u) F'.toAlgHom ρ ↔ IsNormNonincreasingAt L F.toAlgHom ρ :=
  ⟨h.isNormNonincreasingAt, fun hρ =>
    IsNormNonincreasingAt.adjoinTuple (α' := F'.toAlgHom.toRingHom) hu F.constantCoeff_eq
      h.seriesCoeff_eq hfix hρ⟩

/-- A flow of `L(u)` that extends `F` and fixes a Gauss tuple `u` has the radius of `F`. -/
theorem radius_eq_of_extendsTo_adjoinTuple (hu : IsGaussTuple L u c) (h : F.ExtendsTo F')
    (hfix : ∀ i, F'.toAlgHom (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) :
    F'.radius = F.radius :=
  le_antisymm h.radius_le ((F'.isNormNonincreasingAt_iff (F.radius_le_cap.trans h.cap_eq.ge)).1
    ((isNormNonincreasingAt_iff_of_extendsTo_adjoinTuple hu h hfix).2 F.isNormNonincreasingAt_radius))

/-- A flow of `L(u)` that extends `F` and fixes a Gauss tuple `u` is tight wherever `F` is. -/
theorem isTightAt_of_extendsTo_adjoinTuple (hu : IsGaussTuple L u c) (h : F.ExtendsTo F')
    (hfix : ∀ i, F'.toAlgHom (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {ρ : ℝ≥0}
    (ht : IsTightAt L F.toAlgHom ρ) : IsTightAt (adjoinTuple L u) F'.toAlgHom ρ := by
  obtain ⟨hρ, f, hf, e, he, heq⟩ := ht
  refine ⟨(isNormNonincreasingAt_iff_of_extendsTo_adjoinTuple hu h hfix).2 hρ,
    ⟨f, h.le f.2⟩, fun h0 => hf (by simpa using congrArg Subtype.val h0), e, he, ?_⟩
  change absVal (seriesCoeff (adjoinTuple L u) F'.toAlgHom e (f : HahnSeries ℝ κ)) * ρ ^ e =
    absVal (f : HahnSeries ℝ κ)
  rw [h.seriesCoeff_eq f f.2]
  exact heq

end Gauss

end FormalFlow

end Charts

end Singularity
