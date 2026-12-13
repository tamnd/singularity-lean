/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.HenselRootLift
import Singularity.Charts.Proof.StableTorus

/-!
# Ball points of a Hensel closure are determined by the base ring

This file is item L5-1b-i of the ball-map descent (Statement C, route Θ). Let `D` be a subring of
`Ω` with `|D| ≤ 1`, and let `π`, `π'` be ball points of the Hensel closure `Hens(D)`. If `π` and
`π'` move apart the elements of `D` by at most `θ < 1`, they move apart all of `Hens(D)` by at most
`θ`. In particular two ball points of `Hens(D)` that agree on `D` are equal.

## Main results

* `Charts.IsBallPoint.absVal_map_sub_map_le`: `|π f - π' f| ≤ θ` on `Hens(D)` once it holds on `D`.
* `Charts.IsBallPoint.eq_of_hensClosure`: two ball points of `Hens(D)` that agree on `D` are equal.
* `Charts.IsBallPoint.eq_of_chartHensel`: two ball points of `H(C, a)`, for a regular local chart
  `C` and `|a| ≤ 1`, that agree on the chart ring `R` and on each `a_i` are equal.
* `Charts.mem_chartHenselSubring_of_mem_ring`, `Charts.mem_chartHenselSubring_apply`: `R` and the
  `a_i` lie in `H(C, a)`.

## The proofs

The elements `x` of `Hens(D)` with `|π x - π' x| ≤ θ` form a subring `T` of `Ω`, by the ultrametric
inequality and `π x π y - π' x π' y = π x (π y - π' y) + (π x - π' x) π' y`, since `|π x| ≤ 1` on
`Hens(D) ⊆ 𝒪`. It contains `D`, so `Hens(D) ⊆ T` once `T` is Hensel closed.

* Inverses: for `s ∈ T` with `|s| = 1`, `a = π s` and `a' = π' s` have absolute value `1`, and
  `a⁻¹ - a'⁻¹ = a⁻¹ (a' - a) a'⁻¹`.
* Hensel roots: let `ϑ` be a root of a monic `P` over `T` with `|P'(ϑ)| = 1`. Then `ϑ ∈ Hens(D)`.
  Write `P = q` over `Hens(D)`, and let `Q`, `Q'` be the images of `q` under `π`, `π'`. Then
  `π ϑ` is a root of `Q` and `π' ϑ` a root of `Q'`, the coefficients of `Q - Q'` have absolute
  value at most `θ`, and `|Q'(π' ϑ)| = |π'(P'(ϑ))| = 1`, so `|Q'(π' ϑ)| = 1` for the derivative of
  `Q` too. Since `|π ϑ - π' ϑ| < 1`, the root `π ϑ` of `Q` lies at distance
  `|Q(π' ϑ)| = |(Q - Q')(π' ϑ)| ≤ θ` from `π' ϑ` (`Charts.absVal_sub_eq_absVal_eval`).

## The choices

* Only the condition `near` of a ball point is used, so the bounds `η`, `η'` on `k` may differ.
* The agreement on `D` is stated through `Subring.inclusion (le_hensClosure D)`, so that it reads
  as an equation of ring homs on `D`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace IsBallPoint

variable {D : Subring (HahnSeries ℝ κ)} {r : ℕ} {z : Fin r → (HahnSeries ℝ κ)} {η η' : ℝ≥0}
  {π π' : hensClosure D →+* (HahnSeries ℝ κ)}

/-- The elements `x` of `Hens(D)` with `|π x - π' x| ≤ θ`, a subring of `Ω` when `π` and `π'` map
`Hens(D)` into the unit ball. -/
private def nearSubring (π π' : hensClosure D →+* Ω) (θ : ℝ≥0) (h1 : ∀ f, absVal (π f) ≤ 1)
    (h1' : ∀ f, absVal (π' f) ≤ 1) : Subring Ω where
  carrier := {x | ∃ f : hensClosure D, (f : Ω) = x ∧ absVal (π f - π' f) ≤ θ}
  zero_mem' := ⟨0, rfl, by rw [map_zero, map_zero, sub_zero, map_zero]; exact zero_le⟩
  one_mem' := ⟨1, rfl, by rw [map_one, map_one, sub_self, map_zero]; exact zero_le⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, rfl, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact absVal.map_add_le hf hg
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    refine ⟨-f, rfl, ?_⟩
    rw [map_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hf
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f * g, rfl, ?_⟩
    rw [map_mul, map_mul, show π f * π g - π' f * π' g =
      π f * (π g - π' g) + (π f - π' f) * π' g by ring]
    refine absVal.map_add_le ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (h1 f)).trans hg
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (h1' g)).trans hf

/-- Two ball points of `Hens(D)`, for `|D| ≤ 1`, that move apart the elements of `D` by at most
`θ < 1` move apart all of `Hens(D)` by at most `θ`. -/
theorem absVal_map_sub_map_le (hD : D ≤ (absVal (κ := κ)).integer)
    (hπ : IsBallPoint k (hensClosure D) z η π) (hπ' : IsBallPoint k (hensClosure D) z η' π')
    {θ : ℝ≥0} (hθ : θ < 1)
    (h : ∀ f : D, absVal (π (Subring.inclusion (le_hensClosure D) f) -
      π' (Subring.inclusion (le_hensClosure D) f)) ≤ θ)
    (f : hensClosure D) : absVal (π f - π' f) ≤ θ := by
  have hH := hensClosure_le_integer hD
  have h1 : ∀ g : hensClosure D, absVal (π g) ≤ 1 := fun g => hπ.absVal_map_le_one (hH g.2)
  have h1' : ∀ g : hensClosure D, absVal (π' g) ≤ 1 := fun g => hπ'.absVal_map_le_one (hH g.2)
  let T := nearSubring π π' θ h1 h1'
  have hmem : ∀ g : hensClosure D, absVal (π g - π' g) ≤ θ → (g : Ω) ∈ T :=
    fun g hg => ⟨g, rfl, hg⟩
  have hmem' : ∀ {x : Ω} (hx : x ∈ hensClosure D), x ∈ T →
      absVal (π ⟨x, hx⟩ - π' ⟨x, hx⟩) ≤ θ := by
    rintro _ hx ⟨g, rfl, hg⟩
    exact hg
  have hTH : T ≤ hensClosure D := by
    rintro _ ⟨g, rfl, -⟩
    exact g.2
  have hDT : D ≤ T := fun x hx => hmem ⟨x, le_hensClosure D hx⟩ (h ⟨x, hx⟩)
  have hev : ∀ (p : (hensClosure D)[X]) (x : hensClosure D),
      (p.map (hensClosure D).subtype).eval (x : Ω) = ((p.eval x : hensClosure D) : Ω) :=
    fun p x => by
      change (p.map (hensClosure D).subtype).eval ((hensClosure D).subtype x) =
        (hensClosure D).subtype (p.eval x)
      rw [eval_map, eval₂_at_apply]
  have hT : IsHenselClosed T := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, rfl, hg⟩ hg1
      have hinv : (g : Ω)⁻¹ ∈ hensClosure D := (isHenselClosed_hensClosure D).1 _ g.2 hg1
      have hg0 : (g : Ω) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hg1]; exact one_ne_zero)
      have hgg : (⟨(g : Ω)⁻¹, hinv⟩ : hensClosure D) * g = 1 :=
        Subtype.ext (inv_mul_cancel₀ hg0)
      refine hmem ⟨_, hinv⟩ ?_
      have ha := hπ.absVal_map_of_absVal_eq_one hg1
      have ha' := hπ'.absVal_map_of_absVal_eq_one hg1
      have ha0 : π g ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [ha]; exact one_ne_zero)
      have ha0' : π' g ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [ha']; exact one_ne_zero)
      have hi : π ⟨(g : Ω)⁻¹, hinv⟩ * π g = 1 := by rw [← map_mul, hgg, map_one]
      have hi' : π' ⟨(g : Ω)⁻¹, hinv⟩ * π' g = 1 := by rw [← map_mul, hgg, map_one]
      rw [eq_inv_of_mul_eq_one_left hi, eq_inv_of_mul_eq_one_left hi',
        show (π g)⁻¹ - (π' g)⁻¹ = (π g)⁻¹ * (π' g - π g) * (π' g)⁻¹ by
          rw [mul_sub, sub_mul, inv_mul_cancel₀ ha0, one_mul, mul_assoc, mul_inv_cancel₀ ha0',
            mul_one],
        map_mul, map_mul, map_inv₀, map_inv₀, ha, ha', inv_one, one_mul, mul_one,
        Valuation.map_sub_swap]
      exact hg
    · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
      have hϑ : ϑ ∈ hensClosure D := (isHenselClosed_hensClosure D).2 P hP (fun i => hTH (hc i))
        ϑ h0 hd ⟨ϑ₀, hTH hϑ₀, hlt⟩
      obtain ⟨q, rfl⟩ : ∃ q : (hensClosure D)[X], q.map (hensClosure D).subtype = P :=
        (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, hTH (hc n)⟩, rfl⟩)
      set t : hensClosure D := ⟨ϑ, hϑ⟩
      have hq0 : q.eval t = 0 := Subtype.ext (by rw [← hev]; exact h0)
      have hqd : absVal ((q.derivative.eval t : hensClosure D) : Ω) = 1 := by
        rw [← hev, ← derivative_map]
        exact hd
      have hqc : ∀ i, absVal (π (q.coeff i) - π' (q.coeff i)) ≤ θ := fun i => by
        have hci := hc i
        rw [coeff_map] at hci
        exact hmem' (q.coeff i).2 hci
      have hevπ : ∀ (ρ : hensClosure D →+* Ω) (p : (hensClosure D)[X]),
          (p.map ρ).eval (ρ t) = ρ (p.eval t) := fun ρ p => by rw [eval_map, eval₂_at_apply]
      have hcoeff : ∀ i, absVal ((q.map π - q.map π').coeff i) ≤ θ := fun i => by
        rw [coeff_sub, coeff_map, coeff_map]
        exact hqc i
      have hdiff : ∀ i, absVal ((q.map π).coeff i - (q.map π').coeff i) < 1 := fun i => by
        rw [← coeff_sub]
        exact (hcoeff i).trans_lt hθ
      have hder : absVal ((q.map π).derivative.eval (π' t)) = 1 := by
        refine absVal_eq_one_of_absVal_sub_lt_one
          (absVal_derivative_eval_sub_eval_lt_one hdiff (h1' t)) ?_
        rw [derivative_map, hevπ]
        exact hπ'.absVal_map_of_absVal_eq_one hqd
      have hnear : absVal (π t - π' t) < 1 := by
        rw [show π t - π' t = (π t - (t : Ω)) - (π' t - (t : Ω)) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hπ.near t) (hπ'.near t))
      refine hmem t ?_
      rw [absVal_sub_eq_absVal_eval (fun i => by rw [coeff_map]; exact h1 _) (h1' t) hder
        (by rw [hevπ, hq0, map_zero]) hnear,
        ← sub_zero ((q.map π).eval (π' t)),
        ← show (q.map π').eval (π' t) = 0 by rw [hevπ, hq0, map_zero], ← eval_sub]
      exact absVal_eval_le_of_coeff_le hcoeff (h1' t)
  exact hmem' f.2 (hensClosure_le hDT hT f.2)

/-- Two ball points of `Hens(D)`, for `|D| ≤ 1`, that agree on `D` are equal. -/
theorem eq_of_hensClosure (hD : D ≤ (absVal (κ := κ)).integer)
    (hπ : IsBallPoint k (hensClosure D) z η π) (hπ' : IsBallPoint k (hensClosure D) z η' π')
    (h : π.comp (Subring.inclusion (le_hensClosure D)) =
      π'.comp (Subring.inclusion (le_hensClosure D))) : π = π' :=
  RingHom.ext fun f => sub_eq_zero.1 <| (Valuation.zero_iff _).1 <| le_antisymm
    (hπ.absVal_map_sub_map_le hD hπ' zero_lt_one (fun g => by
      rw [show π (Subring.inclusion (le_hensClosure D) g) =
        π' (Subring.inclusion (le_hensClosure D) g) from RingHom.congr_fun h g, sub_self,
        map_zero]) f) zero_le

/-- Two ball points of `Hens(D)`, for `|D| ≤ 1`, that agree on `D`, stated through the subring of
`Ω` on which they agree. -/
private theorem eq_of_le_map_eqLocus (hD : D ≤ (absVal (κ := κ)).integer)
    (hπ : IsBallPoint k (hensClosure D) z η π) (hπ' : IsBallPoint k (hensClosure D) z η' π')
    (hE : D ≤ (π.eqLocus π').map (hensClosure D).subtype) : π = π' := by
  refine hπ.eq_of_hensClosure hD hπ' (RingHom.ext fun g => ?_)
  obtain ⟨x, hx, hxg⟩ := Subring.mem_map.1 (hE g.2)
  have hgx : Subring.inclusion (le_hensClosure D) g = x := Subtype.ext hxg.symm
  rw [RingHom.comp_apply, RingHom.comp_apply, hgx]
  exact hx

end IsBallPoint

section Chart

variable {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- The chart ring `R` lies in `H(C, a)`. -/
theorem mem_chartHenselSubring_of_mem_ring {f : Ω} (hf : f ∈ C.ring) :
    f ∈ chartHenselSubring C a :=
  le_hensClosure _ (Subring.subset_closure (Or.inl hf))

/-- Each `a_i` lies in `H(C, a)`. -/
theorem mem_chartHenselSubring_apply (i : Fin N) : a i ∈ chartHenselSubring C a :=
  le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

/-- Two ball points of `H(C, a)`, for a regular local chart `C` and `|a| ≤ 1`, that agree on the
chart ring `R` and on each `a_i` are equal. -/
theorem IsBallPoint.eq_of_chartHensel {L : IntermediateField k Ω} (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) {r : ℕ} {z : Fin r → Ω} {η η' : ℝ≥0}
    {π π' : chartHenselSubring C a →+* Ω} (hπ : IsBallPoint k (chartHenselSubring C a) z η π)
    (hπ' : IsBallPoint k (chartHenselSubring C a) z η' π')
    (hR : ∀ (f : Ω) (hf : f ∈ C.ring), π ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩ =
      π' ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩)
    (hA : ∀ i, π ⟨a i, mem_chartHenselSubring_apply i⟩ = π' ⟨a i, mem_chartHenselSubring_apply i⟩) :
    π = π' := by
  have hD : Subring.closure ((C.ring : Set Ω) ∪ Set.range a) ≤ (absVal (κ := κ)).integer :=
    Subring.closure_le.2 (Set.union_subset
      (fun f hf => absVal_le_one_of_mem_localRing hC.model.2.2.2 hf)
      (by rintro _ ⟨i, rfl⟩; exact ha i))
  have hE : Subring.closure ((C.ring : Set Ω) ∪ Set.range a) ≤
      (π.eqLocus π').map (chartHenselSubring C a).subtype :=
    Subring.closure_le.2 (Set.union_subset
      (fun f hf => Subring.mem_map.2 ⟨⟨f, mem_chartHenselSubring_of_mem_ring hf⟩, hR f hf, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩
        exact Subring.mem_map.2 ⟨⟨a i, mem_chartHenselSubring_apply i⟩, hA i, rfl⟩))
  exact hπ.eq_of_le_map_eqLocus hD hπ' hE

end Chart

end Singularity.Charts
