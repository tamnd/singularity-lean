/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Charts.Proof.PushChart

/-!
# A point of the pushed chart

Let `C` be a regular local chart of `K ⊆ Ω = HahnSeries ℝ κ`, let `u` be transcendental over `K`
with `|u| < 1`, and let `Q : K(u) → Ω` fix `u` and keep the closed and the open unit ball on the
ring of `C`. Let `Q' : K(u) → Ω` be a second `k`-embedding with `|Q' f| = |Q f|`, and let
`π : R_C → Ω` be a point of the ring of `C` that is near `Q'`: `|π f - Q' f| < 1`.

This file extends `π` to a point `π₀` of the ring of the pushed chart `Cu = Charts.pushChart`,
with `π₀ (Q f) = π f` on the ring of `C`, `π₀ u = Q' u`, and `|π₀ (Q g) - Q' g| < 1` on the ring of
`Cu` (`Charts.exists_pushChart_point`).

It also derives the unit ball conditions on the ring of `C` from those of the uniform nearness
step on a finer chart `C₃` (`Charts.absVal_push_of_mem_ring`).

## Proof outline

Since `u` is transcendental over the ring `R` of `C`, the map `T : R[X] → Ω`, `p ↦ Q(p(u))`, is
injective, and its range contains the model `Q(A)[Q z, u]` of `Cu`. Put `π₀ (T p) = p^π(Q' u)`,
the polynomial `p` with its coefficients moved by `π`, evaluated at `Q' u`. Coefficient by
coefficient, `|p^π(Q' u) - Q'(p(u))| < 1`, since `|π c - Q' c| < 1` and `|Q' u| = |u| < 1`. So `π₀`
keeps the absolute value `1` of the denominators, and it extends to the local ring
(`Charts.localRingExt`). The bound passes to quotients `a / s` with `|s| = 1`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}
  {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ} {C : Chart k κ} (hC : IsRegularLocalChart K C)

/-- The inclusion of the ring of `C` into `K(u)`. -/
noncomputable def pushInclusion : C.ring →ₐ[k] adjoinTuple K ![u] :=
  Subalgebra.inclusion (T := (adjoinTuple K ![u]).toSubalgebra)
    fun _ hf => le_adjoinTuple K ![u] (hC.model.localRing_subset hf)

/-- The evaluation `p ↦ p(u)` of polynomials over the ring of `C`, into `K(u)`. -/
noncomputable def pushEvalParam : C.ring[X] →ₐ[k] adjoinTuple K ![u] :=
  aevalTower (pushInclusion hC) (adjoinParam K u)

/-- `pushEvalParam` on a constant. -/
theorem pushEvalParam_C (a : C.ring) : pushEvalParam (u := u) hC (Polynomial.C a) =
    ⟨a, le_adjoinTuple K ![u] (hC.model.localRing_subset a.2)⟩ :=
  eval₂_C _ _

/-- `pushEvalParam` sends `X` to `u`. -/
theorem pushEvalParam_X : pushEvalParam (u := u) hC (X : C.ring[X]) = adjoinParam K u :=
  eval₂_X _ _

/-- `pushEvalParam p`, read in `Ω`, is `p(u)`. -/
theorem coe_pushEvalParam (p : C.ring[X]) :
    ((pushEvalParam (u := u) hC p : adjoinTuple K ![u]) : HahnSeries ℝ κ) = aeval u p := by
  rw [aeval_def]
  exact hom_eval₂ p _ (adjoinTuple K ![u]).val.toRingHom (adjoinParam K u)

/-- Two evaluations at a point of the closed unit ball are near when the coefficient maps are near:
`|p^f(x) - p^g(x)| < 1` when `|x| ≤ 1` and `|f c - g c| < 1` for every coefficient `c`. -/
theorem absVal_eval₂_sub_eval₂_lt_one {R : Type*} [CommSemiring R] (f g : R →+* HahnSeries ℝ κ)
    {x : HahnSeries ℝ κ} (hx : absVal x ≤ 1) (h : ∀ c, absVal (f c - g c) < 1) (p : R[X]) :
    absVal (eval₂ f x p - eval₂ g x p) < 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact absVal.map_add_lt hp hq
  | monomial n a =>
    rw [eval₂_monomial, eval₂_monomial, ← sub_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one' hx n)).trans_lt (h a)

include hC in
/-- The unit ball conditions on the ring of `C`, from the hypotheses of the uniform nearness step:
if `|Q n| = |n|` for the monomials `n` of `C₃`, the monomials of `C` are monomials of `C₃`, and `Q`
maps the ring of `C₃` into the closed unit ball and its maximal ideal into the open one, then on
the ring of `C`, `|Q f| ≤ 1` and `|Q f| < 1` exactly when `|f| < 1`. A unit `f` of the ring of `C`
is a monomial, so `|Q f| = |f| = 1`. -/
theorem absVal_push_of_mem_ring {C₃ : Chart k κ} (h13 : (C.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hmon : ∀ f, IsMonomial C f → IsMonomial C₃ f)
    (hR2 : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    (hcen : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      absVal (Q f) ≤ 1 ∧ (absVal (f : HahnSeries ℝ κ) < 1 → absVal (Q f) < 1))
    (f : adjoinTuple K ![u]) (hf : (f : HahnSeries ℝ κ) ∈ C.ring) :
    absVal (Q f) ≤ 1 ∧ (absVal (Q f) < 1 ↔ absVal (f : HahnSeries ℝ κ) < 1) := by
  obtain ⟨h1, h2⟩ := hcen f (h13 hf)
  refine ⟨h1, fun hQ => lt_of_not_ge fun hge => hQ.ne ?_, h2⟩
  have heq : absVal (f : HahnSeries ℝ κ) = 1 := le_antisymm (hC.model.absVal_le_one hf) hge
  have hf0 : (f : HahnSeries ℝ κ) ≠ 0 := fun h => by simp [h] at heq
  have hm : IsMonomial C f := ⟨f, ⟨hf, hf0, inv_mem_localRing hf heq⟩, 0, by simp⟩
  rw [hR2 f (h13 hf) (hmon _ hm), heq]

/-- **A point of the pushed chart.** Let `Q` fix `u` and keep the closed and the open unit ball
on the ring of `C`, with `u` transcendental over `K` and `|u| < 1`. Let `Q'` have the absolute
values of `Q`, and let `π` be a point of the ring of `C` with `|π f - Q' f| < 1`. Then `π` extends
to a point `π₀` of the ring of the pushed chart with `π₀ (Q f) = π f`, `π₀ u = Q' u`, and
`|π₀ (Q g) - Q' g| < 1`. -/
theorem exists_pushChart_point
    (hv : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C.ring →
      absVal (Q f) ≤ 1 ∧ (absVal (Q f) < 1 ↔ absVal (f : HahnSeries ℝ κ) < 1))
    (hQu : Q (adjoinParam K u) = u) (hu : Transcendental K u) (hu1 : absVal u < 1)
    (Q' : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) (hQ' : ∀ f, absVal (Q' f) = absVal (Q f))
    (π : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hπ : ∀ (f : C.ring) (g : adjoinTuple K ![u]), (g : HahnSeries ℝ κ) = f →
      absVal (π f - Q' g) < 1) :
    ∃ π₀ : (pushChart Q hC).ring →ₐ[k] HahnSeries ℝ κ,
      (∀ (f : adjoinTuple K ![u]) (hf : (f : HahnSeries ℝ κ) ∈ C.ring)
        (h : Q f ∈ (pushChart Q hC).ring), π₀ ⟨Q f, h⟩ = π ⟨f, hf⟩) ∧
      (∀ h : u ∈ (pushChart Q hC).ring, π₀ ⟨u, h⟩ = Q' (adjoinParam K u)) ∧
      ∀ (g : adjoinTuple K ![u]) (h : Q g ∈ (pushChart Q hC).ring),
        absVal (π₀ ⟨Q g, h⟩ - Q' g) < 1 := by
  have hreg := isRegularLocalChart_pushChart hC hv hQu hu hu1
  let T₁ := pushEvalParam (u := u) hC
  let T : C.ring[X] →ₐ[k] HahnSeries ℝ κ := Q.comp T₁
  let Ψ : C.ring[X] →ₐ[k] HahnSeries ℝ κ :=
    aevalTower π (Q' (adjoinParam K u))
  have hRt : Transcendental C.ring u := Transcendental.of_tower_top_of_subalgebra_le
    (A := C.ring) (B := K.toSubalgebra) (fun _ h => hC.model.localRing_subset h) hu
  have hT₁ : Function.Injective T₁ := fun p q h => transcendental_iff_injective.1 hRt (by
    rw [← coe_pushEvalParam (u := u) hC, ← coe_pushEvalParam (u := u) hC]
    exact congrArg Subtype.val h)
  have hTinj : Function.Injective T := Q.toRingHom.injective.comp hT₁
  have hTC : ∀ a : C.ring, T (Polynomial.C a) =
      Q ⟨a, le_adjoinTuple K ![u] (hC.model.localRing_subset a.2)⟩ := fun a =>
    congrArg Q (pushEvalParam_C hC a)
  have hle : (pushChart Q hC).model ≤ T.range := by
    refine Algebra.adjoin_le (Set.union_subset ?_ (Set.range_subset_iff.2 fun j => ?_))
    · intro x hx
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
      exact (AlgHom.mem_range _).2 ⟨Polynomial.C ⟨a, mem_localRing_of_mem a.2⟩, hTC _⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [snocChart_z_last]
        exact (AlgHom.mem_range _).2 ⟨X, (congrArg Q (pushEvalParam_X hC)).trans hQu⟩
      · rw [snocChart_z_castSucc]
        exact (AlgHom.mem_range _).2 ⟨Polynomial.C ⟨C.z i, hC.z_mem i⟩, hTC _⟩
  let e := AlgEquiv.ofInjective T hTinj
  let Q₀ : (pushChart Q hC).model →ₐ[k] HahnSeries ℝ κ :=
    Ψ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hQ₀ : ∀ p (h : T p ∈ (pushChart Q hC).model), Q₀ ⟨T p, h⟩ = Ψ p := fun p h =>
    congrArg Ψ ((AlgEquiv.symm_apply_eq e).2 rfl)
  have hQ'u : absVal (Q' (adjoinParam K u)) < 1 := by rw [hQ', hQu]; exact hu1
  have hdiff : ∀ p, absVal (Ψ p - Q' (T₁ p)) < 1 := by
    intro p
    have e1 : Q' (T₁ p) = eval₂ (Q'.toRingHom.comp (pushInclusion hC).toRingHom)
        (Q' (adjoinParam K u)) p :=
      hom_eval₂ p _ Q'.toRingHom (adjoinParam K u)
    rw [e1]
    exact absVal_eval₂_sub_eval₂_lt_one π.toRingHom _ hQ'u.le
      (fun c => hπ c (pushInclusion hC c) rfl) p
  have hval1 : ∀ q, absVal (T q) = 1 → absVal (Ψ q) = 1 := fun q hq => by
    have h1 : absVal (Q' (T₁ q)) = 1 := (hQ' _).trans hq
    rw [Valuation.map_eq_of_sub_lt _ ((hdiff q).trans_eq h1.symm), h1]
  have hQs : ∀ s : (pushChart Q hC).model, absVal (s : HahnSeries ℝ κ) = 1 → Q₀ s ≠ 0 := by
    rintro ⟨s, hs⟩ hs1 h0
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 (hle hs)
    have h := hval1 q hs1
    rw [← hQ₀ q hs, h0, map_zero] at h
    exact zero_ne_one h
  have hmT : ∀ a (ha : a ∈ C.model), T (Polynomial.C ⟨a, mem_localRing_of_mem ha⟩) ∈
      (pushChart Q hC).model := fun a ha =>
    model_le_gaussChart (S := pushImageChart Q hC) (a := u)
      ((AlgHom.mem_range _).2 ⟨⟨a, ha⟩, (hTC ⟨a, mem_localRing_of_mem ha⟩).symm⟩)
  let π₀ : (pushChart Q hC).ring →ₐ[k] HahnSeries ℝ κ := localRingExt Q₀ hQs
  have hπ₀ : ∀ (x : (pushChart Q hC).ring) (p : (pushChart Q hC).model × (pushChart Q hC).model),
      absVal (p.2 : HahnSeries ℝ κ) = 1 → (x : HahnSeries ℝ κ) = p.1 / p.2 →
      π₀ x = Q₀ p.1 / Q₀ p.2 := fun x p hp hx => localRingExt_apply Q₀ hQs x hp hx
  refine ⟨π₀, fun f hf h => ?_, fun h => ?_, fun g h => ?_⟩
  · obtain ⟨a, ha, s, hs, hs1, hfe⟩ := id hf
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs1
    have hTs : absVal (T (Polynomial.C ⟨s, mem_localRing_of_mem hs⟩)) = 1 := by
      rw [hTC]
      exact absVal_push_eq_one hv (s := ⟨s, _⟩) (mem_localRing_of_mem hs) hs1
    rw [hπ₀ ⟨Q f, h⟩ (⟨_, hmT a ha⟩, ⟨_, hmT s hs⟩) hTs (by
      show Q f = T _ / T _
      rw [hTC, hTC, ← map_div₀]
      refine congrArg Q (Subtype.ext ?_)
      rw [IntermediateField.coe_div]
      exact hfe), hQ₀, hQ₀]
    have hπs : π ⟨s, mem_localRing_of_mem hs⟩ ≠ 0 := fun h0 => by
      have h1 := hval1 _ hTs
      rw [show Ψ (Polynomial.C ⟨s, mem_localRing_of_mem hs⟩) = π ⟨s, _⟩ from eval₂_C _ _, h0,
        map_zero] at h1
      exact zero_ne_one h1
    rw [show Ψ (Polynomial.C ⟨a, mem_localRing_of_mem ha⟩) = π ⟨a, _⟩ from eval₂_C _ _,
      show Ψ (Polynomial.C ⟨s, mem_localRing_of_mem hs⟩) = π ⟨s, _⟩ from eval₂_C _ _]
    refine (eq_div_of_mul_eq hπs ?_).symm
    rw [← map_mul]
    exact congrArg π (Subtype.ext (show (f : HahnSeries ℝ κ) * s = a by
      rw [hfe, div_mul_cancel₀ a hs0]))
  · have hX : T X = u := (congrArg Q (pushEvalParam_X hC)).trans hQu
    have hu' : T X ∈ (pushChart Q hC).model := by
      have hz := z_mem_refine_model (C := snocChart (pushImageChart Q hC) u)
        (z' := (snocChart (pushImageChart Q hC) u).z) (w' := (pushImageChart Q hC).w) (Fin.last _)
      rw [snocChart_z_last] at hz
      rw [hX]
      exact hz
    rw [hπ₀ ⟨u, h⟩ (⟨T X, hu'⟩, 1) (by simp) (by simp [hX]), map_one,
      div_one, hQ₀]
    exact eval₂_X _ _
  · obtain ⟨a, ha, s, hs, hs1, he⟩ := id h
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 (hle ha)
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 (hle hs)
    rw [hπ₀ ⟨Q g, h⟩ (⟨T p, ha⟩, ⟨T q, hs⟩) hs1 he, hQ₀, hQ₀]
    have hq0 : T₁ q ≠ 0 := fun h0 => by
      rw [show T q = Q (T₁ q) from rfl, h0, map_zero, map_zero] at hs1
      exact zero_ne_one hs1
    have hg : g = T₁ p / T₁ q := Q.toRingHom.injective (by
      show Q g = Q (T₁ p / T₁ q)
      rw [map_div₀]
      exact he)
    have hY : absVal (Q' (T₁ q)) = 1 := (hQ' _).trans hs1
    have hy : absVal (Ψ q) = 1 := hval1 q hs1
    have hX : absVal (Q' (T₁ p)) ≤ 1 := (hQ' _).trans_le (hreg.model.2.2.2 _ ha)
    have hY0 : Q' (T₁ q) ≠ 0 := fun h0 => by simp [h0] at hY
    have hy0 : Ψ q ≠ 0 := fun h0 => by simp [h0] at hy
    rw [hg, map_div₀, div_sub_div _ _ hy0 hY0, map_div₀, map_mul, hy, hY, mul_one, div_one,
      show Ψ p * Q' (T₁ q) - Ψ q * Q' (T₁ p) =
        (Ψ p - Q' (T₁ p)) * Q' (T₁ q) + Q' (T₁ p) * (Q' (T₁ q) - Ψ q) by ring]
    refine absVal.map_add_lt ?_ ?_
    · rw [map_mul, hY, mul_one]
      exact hdiff p
    · rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left zero_le hX).trans_lt (hdiff q)

end Singularity.Charts
