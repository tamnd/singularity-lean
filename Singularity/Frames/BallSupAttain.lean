/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Tuple.Finset
import Singularity.Frames.StableIdeals
import Singularity.Statements.LinkCodim

/-!
# The supremum over a ball is attained

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `θ_0, ..., θ_{r-1}` be flows on the function field of `X` whose iterated coefficients of germs have norm at most `1` at a point `w` of `X^beth`, and let `J` be a finitely generated ideal at the centre with `|J|_w ≤ c`. Suppose that for every radius `r` in `(Λ, 1]` some iterated coefficient of some `f ∈ J` exceeds `c / r^|e|`. Then the bound fails at the radius `Λ` itself for one iterated coefficient of positive order: `|θ_e f|_w Λ^|e| ≥ c` (`Singularity.BethPoint.exists_iterCoeff_attain`).

## Main results

* `Singularity.LinkFrame.iterCoeff_add`, `Singularity.LinkFrame.iterCoeff_mul`: the iterated coefficients are additive and satisfy the Leibniz rule `θ_e(f g) = ∑_{β + γ = e} θ_β(f) θ_γ(g)`.
* `Singularity.BethPoint.normLE_iterCoeff_of_mem_span`: a bound `|θ_γ h|_w ≤ c / r^|γ|` on the generators `h` of `J` gives the same bound on every element of `J`.
* `Singularity.BethPoint.exists_iterCoeff_attain`: the attainment at the radius `Λ`.

## The proof

Write `f = ∑ a_h h` over the generators. By the Leibniz rule `θ_e(a_h h)` is a sum of `θ_β(a_h) θ_γ(h)` with `|γ| ≤ |e|`, and `|θ_β(a_h)|_w ≤ 1`, so the bound passes from the generators to `J`. Fix `r_0 = (Λ + 1) / 2` and `N` with `r_0^N < c`. For `|γ| ≥ N` and `r ≤ r_0` the bound `|θ_γ h|_w ≤ 1 ≤ c / r^|γ|` is automatic, and for `γ = 0` it is `|h|_w ≤ c`. If every one of the finitely many remaining pairs `(h, γ)` had `|θ_γ h|_w ≤ c' / Λ^|γ|` with `c' < c`, then the same bound with `c / r^|γ|` would hold for all `r` near `Λ`, and the hypothesis would fail at such an `r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {K : Type*} [CommRing K]

/-- The iterated coefficient is additive. -/
theorem iterCoeff_add : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (α : Fin r → ℕ) (f g : K),
    iterCoeff θ α (f + g) = iterCoeff θ α f + iterCoeff θ α g
  | 0, _, _, _, _ => rfl
  | r + 1, θ, α, f, g => by
    show PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) (f + g))) =
      PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) f)) +
        PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) g))
    rw [iterCoeff_add (Fin.tail θ) (Fin.tail α) f g, map_add, map_add]

/-- The iterated coefficient of a finite sum is the sum of the iterated coefficients. -/
private theorem iterCoeff_sum {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (α : Fin r → ℕ)
    {ι : Type*} (s : Finset ι) (F : ι → K) :
    iterCoeff θ α (∑ i ∈ s, F i) = ∑ i ∈ s, iterCoeff θ α (F i) :=
  map_sum (AddMonoidHom.mk' (iterCoeff θ α) (iterCoeff_add θ α)) F s

/-- One step of the iterated coefficient, for an index written as `Fin.cons a β`. -/
private theorem iterCoeff_cons {r : ℕ} (θ : Fin (r + 1) → (K →+* PowerSeries K)) (a : ℕ)
    (β : Fin r → ℕ) (f : K) :
    iterCoeff θ (Fin.cons a β) f = PowerSeries.coeff a (θ 0 (iterCoeff (Fin.tail θ) β f)) := by
  show PowerSeries.coeff ((Fin.cons a β : Fin (r + 1) → ℕ) 0)
      (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail (Fin.cons a β : Fin (r + 1) → ℕ)) f)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

/-- **The Leibniz rule.** The iterated coefficient of a product at `α` is the sum over the splittings `α = β + γ`, entry by entry, of the products of the iterated coefficients at `β` and `γ`. -/
theorem iterCoeff_mul : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)) (α : Fin r → ℕ) (f g : K),
    iterCoeff θ α (f * g) = ∑ p ∈ Fintype.piFinset fun i => Finset.antidiagonal (α i),
      iterCoeff θ (fun i => (p i).1) f * iterCoeff θ (fun i => (p i).2) g
  | 0, _, _, _, _ => by
    rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
    rfl
  | r + 1, θ, α, f, g => by
    have hS : (Fintype.piFinset fun i => Finset.antidiagonal (α i)) =
        (Finset.antidiagonal (α 0) ×ˢ Fintype.piFinset fun i => Finset.antidiagonal (Fin.tail α i)).map
          (Fin.consEquiv fun _ => ℕ × ℕ).toEmbedding := by
      have h := Finset.filter_piFinset_eq_map_consEquiv (fun i => Finset.antidiagonal (α i))
        (fun _ => True)
      simp only [Finset.filter_true] at h
      exact h
    rw [hS, Finset.sum_map, Finset.sum_product]
    show PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) (f * g))) = _
    rw [iterCoeff_mul (Fin.tail θ) (Fin.tail α) f g, map_sum, map_sum]
    simp only [map_mul, PowerSeries.coeff_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_)
    have key : ∀ x : Fin (r + 1) → ℕ × ℕ, x = Fin.cons q p →
        iterCoeff θ (fun i => (x i).1) f * iterCoeff θ (fun i => (x i).2) g =
          PowerSeries.coeff q.1 (θ 0 (iterCoeff (Fin.tail θ) (fun i => (p i).1) f)) *
            PowerSeries.coeff q.2 (θ 0 (iterCoeff (Fin.tail θ) (fun i => (p i).2) g)) := by
      intro x hx
      have h1 : (fun i => (x i).1) = Fin.cons q.1 fun i => (p i).1 := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hx]
      have h2 : (fun i => (x i).2) = Fin.cons q.2 fun i => (p i).2 := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hx]
      rw [h1, h2, iterCoeff_cons, iterCoeff_cons]
    exact (key _ rfl).symm

/-- The iterated coefficient of index `0` is `f` when every flow has constant term the identity. A local copy, until the general lemma of the ball tube chain lands. -/
private theorem iterCoeff_zero_index : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)),
    (∀ i g, PowerSeries.constantCoeff (θ i g) = g) → ∀ f, iterCoeff θ 0 f = f
  | 0, _, _, _ => rfl
  | r + 1, θ, hθ, f => by
    show PowerSeries.coeff 0 (θ 0 (iterCoeff (Fin.tail θ) 0 f)) = f
    rw [iterCoeff_zero_index (Fin.tail θ) (fun i => hθ i.succ), PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]

end LinkFrame

namespace BethPoint

open LinkFrame

variable {X : Scheme.{u}} [IsIntegral X] {w : BethPoint X} {r : ℕ}
  {θ : Fin r → (X.functionField →+* PowerSeries X.functionField)}

/-- **From the generators to the ideal.** Let the iterated coefficients of germs have norm at most `1`. If `|θ_γ h|_w ≤ c / ρ^|γ|` for every generator `h ∈ s` and every `γ`, with `0 < ρ ≤ 1`, then `|θ_e f|_w ≤ c / ρ^|e|` for every `f` in the span of `s` and every `e`. -/
theorem normLE_iterCoeff_of_mem_span
    (hint : ∀ (a : X.presheaf.stalk w.centre) β, w.NormLE (iterCoeff θ β (algebraMap _ _ a)) 1)
    {s : Finset (X.presheaf.stalk w.centre)} {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : ∀ h ∈ s, ∀ γ, w.NormLE (iterCoeff θ γ (algebraMap _ _ h)) (c / ρ ^ ∑ i, γ i))
    {f : X.presheaf.stalk w.centre} (hf : f ∈ Ideal.span (s : Set (X.presheaf.stalk w.centre)))
    (e : Fin r → ℕ) : w.NormLE (iterCoeff θ e (algebraMap _ _ f)) (c / ρ ^ ∑ i, e i) := by
  classical
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.1 hf
  have hce : 0 ≤ c / ρ ^ ∑ i, e i := div_nonneg hc (pow_nonneg hρ.le _)
  simp only [smul_eq_mul, map_sum, map_mul]
  rw [iterCoeff_sum]
  refine NormLE.sum hce fun h hh => ?_
  rw [iterCoeff_mul]
  refine NormLE.sum hce fun p hp => ?_
  have hle : ∑ i, (p i).2 ≤ ∑ i, e i := Finset.sum_le_sum fun i _ => by
    have := Finset.mem_antidiagonal.1 (Fintype.mem_piFinset.1 hp i)
    omega
  refine ((hint (a h) _).mul (hs h hh _)).mono ?_
  rw [one_mul]
  exact div_le_div_of_nonneg_left hc (pow_pos hρ _) (pow_le_pow_of_le_one hρ.le hρ1 hle)

/-- **The supremum over the ball is attained at its radius.** Let `θ` be flows with constant term the identity whose iterated coefficients of germs have norm at most `1` at `w`, let `J` be a finitely generated ideal at the centre with `|f|_w ≤ c` on `J`, and let `0 < Λ < 1`. If for every `ρ ∈ (Λ, 1]` some iterated coefficient `θ_e f` with `f ∈ J` has `|θ_e f|_w > c / ρ^|e|`, then some `θ_e f` with `f ∈ J` and `e ≠ 0` has `|θ_e f|_w ≥ c / Λ^|e|`: it is not at most `c' / Λ^|e|` for any `c' < c`. -/
theorem exists_iterCoeff_attain (hθ : ∀ i g, PowerSeries.constantCoeff (θ i g) = g)
    (hint : ∀ (a : X.presheaf.stalk w.centre) β, w.NormLE (iterCoeff θ β (algebraMap _ _ a)) 1)
    {J : Ideal (X.presheaf.stalk w.centre)} (hJ : J.FG) {Λ c : ℝ} (hΛ : 0 < Λ) (hΛ1 : Λ < 1)
    (hc : 0 < c) (hle : ∀ f ∈ J, w.seminorm f ≤ c)
    (hgt : ∀ ρ, Λ < ρ → ρ ≤ 1 → ∃ f ∈ J, ∃ e : Fin r → ℕ,
      ¬ w.NormLE (iterCoeff θ e (algebraMap _ _ f)) (c / ρ ^ ∑ i, e i)) :
    ∃ f ∈ J, ∃ e : Fin r → ℕ, e ≠ 0 ∧
      ∀ c' < c, ¬ w.NormLE (iterCoeff θ e (algebraMap _ _ f)) (c' / Λ ^ ∑ i, e i) := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  by_contra H
  push Not at H
  have hρ₀ : (Λ + 1) / 2 < 1 := by linarith
  have hΛρ₀ : Λ < (Λ + 1) / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hρ₀
  let E : Finset (Fin r → ℕ) := (Fintype.piFinset fun _ => Finset.range N).filter (· ≠ 0)
  have key : ∀ h ∈ s, ∀ γ ∈ E, ∀ᶠ ρ in nhds Λ,
      w.NormLE (iterCoeff θ γ (algebraMap _ _ h)) (c / ρ ^ ∑ i, γ i) := by
    intro h hh γ hγ
    obtain ⟨c', hc', hn⟩ := H h (Ideal.subset_span hh) γ (Finset.mem_filter.1 hγ).2
    have hcont : ContinuousAt (fun ρ : ℝ => c / ρ ^ ∑ i, γ i) Λ :=
      continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hΛ.ne')
    have hlt : c' / Λ ^ ∑ i, γ i < c / Λ ^ ∑ i, γ i := div_lt_div_of_pos_right hc' (pow_pos hΛ _)
    filter_upwards [hcont.eventually (lt_mem_nhds hlt)] with ρ hρ using hn.mono hρ.le
  have hall : ∀ᶠ ρ in nhds Λ, ∀ h ∈ s, ∀ γ ∈ E,
      w.NormLE (iterCoeff θ γ (algebraMap _ _ h)) (c / ρ ^ ∑ i, γ i) :=
    (Filter.eventually_all_finset s).2 fun h hh => (Filter.eventually_all_finset E).2 (key h hh)
  obtain ⟨ρ, hρs, hρΛ, hρρ₀⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hΛρ₀)).exists
  have hρ : 0 < ρ := hΛ.trans hρΛ
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨f, hf, e, he⟩ := hgt ρ hρΛ hρ1
  refine he (normLE_iterCoeff_of_mem_span hint hc.le hρ hρ1 (fun h hh γ => ?_) hf e)
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [iterCoeff_zero_index θ hθ]
    simpa using (normLE_algebraMap w h).mono (hle h (Ideal.subset_span hh))
  by_cases hγE : γ ∈ Fintype.piFinset fun _ => Finset.range N
  · exact hρs h hh γ (Finset.mem_filter.2 ⟨hγE, hγ0⟩)
  obtain ⟨i, hi⟩ : ∃ i, N ≤ γ i := by simpa [Fintype.mem_piFinset] using hγE
  have hN' : N ≤ ∑ i, γ i :=
    hi.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i))
  refine (hint h γ).mono ?_
  rw [le_div_iff₀ (pow_pos hρ _), one_mul]
  calc ρ ^ ∑ i, γ i ≤ ρ ^ N := pow_le_pow_of_le_one hρ.le hρ1 hN'
    _ ≤ ((Λ + 1) / 2) ^ N := pow_le_pow_left₀ hρ.le hρρ₀.le N
    _ ≤ c := hN.le

end BethPoint

end Singularity
