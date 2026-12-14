/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectState
import Singularity.Monomialization.OneVariable.QAdicCount

/-!
# The better approximants and the count of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, steps 5 and 6. Let `u = t` in `Ω = κ((t^ℝ))`, `l = E_0 = k(u, w)` as in Example 16.1.2, `s ∈ H` as in Example 16.1.5, `χ ∈ H` of order at least `1`, `U = u(s + χ)`, `σ = us` and `ψ = Y^p - u^p Y - u^{p-1}`, as in `OneVariable/InsideDefectState.lean`.

* Step 5. Every `c ∈ l` is `u^{p-1} + u^p c'` with `c' ∈ l`, and `U^p - c = u^p ((σ - c') + χ^p)`. Here `|σ - c'| = |u| |s - c'/u| > |u| ≥ |χ^p|`, so `|U^p - c| = |u|^p |σ - c'| > |u|^{p+1}`; and `c' = uc` with `|s - c|` close to `1` makes `|U^p - c|` as close to `|u|^{p+1}` as we like. So `dist(U^p, l) = |u|^{p+1} = |u^{1 + 1/p}|^p`, not attained: in additive terms `sup ν(U^p - l) = p + 1` and `λ_1 = 1 + 1/p`.
* Step 6. Every zero `z` of `ψ` has `z^p = u^p z + u^{p-1}`, so `(U - z)^p = (U^p - u^{p-1}) - u^p z`, and `|z| = |U|` gives `|u^p z| = |u|^p |σ| = |U^p - u^{p-1}|`. So `|U - z|^p ≤ |U^p - u^{p-1}|`, and for every `r` with `|U^p - u^{p-1}| ≤ r^p` all `p` zeros lie in `D(U, r)`. For `r < δ = |u|` this is the range of Corollary 16.3.3(a) for the minimal power approximation `(u^{p-1}, 1)`, which counts `p m(ψ, u^{p-1}, r)` zeros there; so the MacLane degree is `1`, and `pot(l, U, ψ) = p = q · 1`, the closed disc count, although `δ` is not attained.

## Main results

* `absVal_lt_absVal_pow_sub_defectExample` and `distance_pow_defectExample`: step 5, `|U^p - c| > |u|^{p+1}` for every `c ∈ l`, and `dist(U^p, l) = |u|^{p+1}`.
* `absVal_pow_succ_defectExample`: `|u|^{p+1} = |u^{1 + 1/p}|^p`, that is `λ_1 = 1 + 1/p`.
* `absVal_sub_root_pow_le_defectExample` and `card_roots_filter_le_defectExample`: step 6, `|U - z|^p ≤ |U^p - u^{p-1}|` for the zeros `z` of `ψ`, so all `p` zeros lie in `D(U, r)` when `|U^p - u^{p-1}| ≤ r^p`.
* `macLaneDegree_defectExample` and `pot_eq_mul_macLaneDegree_defectExample`: step 6, `m(ψ, u^{p-1}, r) = 1` in the range of Corollary 16.3.3(a), and `pot(l, U, ψ) = p m(ψ, u^{p-1}, r)`.

## Choices

As in `OneVariable/InsideDefectState.lean`, the facts about `s` from Example 16.1.5 are hypotheses: `s^p = u^{-1} + us`, `ν(s) = -1/p`, `|s - c| > 1` for every `c ∈ E_0^h` and `dist(s, E_0^h) = 1`. The series `χ` is any element of `H` of order at least `1`, where the book has order at least `2`. The supremum of step 5 is stated as the distance `dist(U^p, l)`, and that it is not attained as the strict bound for every `c ∈ l`. The book reads the MacLane degree `1` off the `p`-adic expansion `ψ = (Y^p - a) - u^p Y`, as in the worked example of Section 16.3; here it comes out of Corollary 16.3.3(a) and the direct count. The range `1 < ν(r) ≤ 1 + 1/p - 1/p^2` of the book is written `|U^p - u^{p-1}| ≤ r^p` and `r < |u|`.

## What is not proved

The identities of steps 5 and 6 are in `OneVariable/InsideDefect.lean`. The `p`-adic expansion of `ψ` at `a`, the worked example of Section 16.3 and Figure 16.3.1, is in `OneVariable/QAdicExample.lean`. Steps 10 and 11 are in `OneVariable/InsideDefectRoots.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p] {u s χ U : HahnSeries ℝ κ}

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- `|χ^p| ≤ |u|` when `ν(χ) ≥ 1` and `u = t`. -/
theorem absVal_pow_le_of_one_le_order (hu : u = single 1 1) (hχ : 1 ≤ χ.order) :
    absVal (χ ^ p) ≤ absVal u := by
  rw [map_pow]
  refine (pow_le_of_le_one zero_le (absVal_lt_one_of_order_pos (by linarith)).le
    hp.out.ne_zero).trans ?_
  rw [hu]
  exact absVal_le_absVal_single_one_of_le_order hχ

/-- Example 16.6.5 of Volume 10, step 5: `|U^p - c| > |u|^{p+1}` for every `c ∈ l`. Writing `c = u^{p-1} + u^p c'`, `U^p - c = u^p (u (s - c'/u) + χ^p)` with `|s - c'/u| > 1` and `|χ^p| ≤ |u|`. -/
theorem absVal_lt_absVal_pow_sub_defectExample (hu : u = single 1 1)
    (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hU : U = u * (s + χ)) (hχ : 1 ≤ χ.order) :
    ∀ c ∈ kuhlmannBase k κ p, absVal u ^ (p + 1) < absVal (U ^ p - c) := by
  intro c hc
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hul : u ∈ kuhlmannBase k κ p := hu ▸ single_one_mem_kuhlmannBase
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hpinv : u ^ p * (u ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero p hu0)
  obtain ⟨c', hc', rfl⟩ : ∃ c' ∈ kuhlmannBase k κ p, c = u ^ (p - 1) + u ^ p * c' :=
    ⟨(c - u ^ (p - 1)) * (u ^ p)⁻¹, mul_mem (sub_mem hc (pow_mem hul _))
      (inv_mem (pow_mem hul _)), by linear_combination (u ^ (p - 1) - c) * hpinv⟩
  have h1 := hsc _ (le_henselizationIn _ (mul_mem hc' (inv_mem hul)))
  have hlt : absVal (χ ^ p) < absVal (u * (s - c' * u⁻¹)) := by
    rw [map_mul]
    exact (absVal_pow_le_of_one_le_order hu hχ).trans_lt
      (lt_mul_of_one_lt_right ((Valuation.pos_iff _).2 hu0) h1)
  have he : U ^ p - (u ^ (p - 1) + u ^ p * c') = u ^ p * (u * (s - c' * u⁻¹) + χ ^ p) := by
    rw [pow_sub_defectExample hu0 hs hU rfl c']
    linear_combination u ^ p * c' * hinv
  rw [he, map_mul, absVal.map_add_eq_of_lt_left hlt, map_mul, map_pow, pow_succ]
  exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right ((Valuation.pos_iff _).2 hu0) h1)
    (pow_pos ((Valuation.pos_iff _).2 hu0) p)

/-- **Example 16.6.5 of Volume 10, step 5.** `dist(U^p, l) = |u|^{p+1}`: by `absVal_lt_absVal_pow_sub_defectExample` it is not attained, and `U^p - (u^{p-1} + u^{p+1} c) = u^{p+1} (s - c) + u^p χ^p` comes as close to `|u|^{p+1}` as we like. In additive terms `sup ν(U^p - l) = p + 1`, not attained. -/
theorem distance_pow_defectExample [IsAlgClosed (HahnSeries ℝ κ)] (hu : u = single 1 1)
    (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 1 ≤ χ.order) : distance (kuhlmannBase k κ p) (U ^ p) = absVal u ^ (p + 1) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hlt := absVal_lt_absVal_pow_sub_defectExample hu hs hsc hU hχ
  have hul : u ∈ kuhlmannBase k κ p := hu ▸ single_one_mem_kuhlmannBase
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hup : 0 < absVal u ^ (p + 1) := pow_pos ((Valuation.pos_iff _).2 hu0) _
  have hsd' : distance (kuhlmannBase k κ p) s = 1 :=
    (distance_henselizationIn (l := kuhlmannBase k κ p) (U := s)).symm.trans hsd
  refine le_antisymm (not_lt.1 fun h => ?_) (le_distance_iff.2 fun c hc => (hlt c hc).le)
  obtain ⟨c, hc, hcs⟩ := exists_lt_of_distance_lt (F := kuhlmannBase k κ p) (U := s)
    (r := distance (kuhlmannBase k κ p) (U ^ p) / absVal u ^ (p + 1))
    (by rw [hsd', lt_div_iff₀ hup, one_mul]; exact h)
  have h1 := hsc c (le_henselizationIn _ hc)
  have h2 := distance_le (F := kuhlmannBase k κ p) (U := U ^ p)
    (add_mem (pow_mem hul (p - 1)) (mul_mem (pow_mem hul p) (mul_mem hul hc)))
  have he : U ^ p - (u ^ (p - 1) + u ^ p * (u * c)) = u ^ p * (u * (s - c) + χ ^ p) := by
    rw [pow_sub_defectExample hu0 hs hU rfl]
    ring
  have hχs : absVal (χ ^ p) < absVal (u * (s - c)) := by
    rw [map_mul]
    exact (absVal_pow_le_of_one_le_order hu hχ).trans_lt
      (lt_mul_of_one_lt_right ((Valuation.pos_iff _).2 hu0) h1)
  rw [he, map_mul, absVal.map_add_eq_of_lt_left hχs, map_mul, map_pow] at h2
  rw [lt_div_iff₀ hup] at hcs
  refine h2.not_gt ?_
  rw [show absVal u ^ p * (absVal u * absVal (s - c)) = absVal (s - c) * absVal u ^ (p + 1) by
    ring]
  exact hcs

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 5: `|u|^{p+1} = |u^{1 + 1/p}|^p`, so `λ_1 = 1 + 1/p` in the notation of Remark 16.2.2. -/
theorem absVal_pow_succ_defectExample (hu : u = single 1 1) :
    absVal u ^ (p + 1) = absVal (single (1 + (p : ℝ)⁻¹) (1 : κ)) ^ p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [hu, ← map_pow absVal, ← map_pow absVal, single_pow, single_pow, one_pow, one_pow,
    show (p + 1) • (1 : ℝ) = p • (1 + (p : ℝ)⁻¹) by
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_inv_cancel₀ hp0]; push_cast; ring]

omit [CharP k p] [PerfectRing k p] in
/-- Example 16.6.5 of Volume 10, step 6: a zero `z` of `ψ = Y^p - u^p Y - u^{p-1}` with `|U - z| < |u|` has `|U - z|^p ≤ |U^p - u^{p-1}|`, since `(U - z)^p = (U^p - u^{p-1}) - u^p z` and `|u^p z| = |u|^p |U| = |U^p - u^{p-1}|`. -/
theorem absVal_sub_root_pow_le_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hso : s.order = -(p : ℝ)⁻¹) (hU : U = u * (s + χ)) (hχ : 1 ≤ χ.order)
    {z : HahnSeries ℝ κ} (hz : z ^ p = u ^ p * z + u ^ (p - 1)) (hzU : absVal (U - z) < absVal u) :
    absVal (U - z) ^ p ≤ absVal (U ^ p - u ^ (p - 1)) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hUσ := absVal_defectExample hso hU (by linarith)
  have huσ : absVal u < absVal (u * s) := by
    rw [absVal_sigma_defectExample hu hso, hu]
    exact absVal_single_one_lt_of_lt (sub_lt_self 1 (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)))
  have hzabs : absVal z = absVal U := by
    have h := absVal.map_add_eq_of_lt_left (x := U) (y := -(U - z))
      (by rw [Valuation.map_neg, hUσ]; exact hzU.trans huσ)
    rwa [← sub_eq_add_neg, sub_sub_cancel] at h
  have hP := absVal_pow_sub_defectExample hu hs hso hU rfl hχ
  rw [← map_pow, sub_pow_char, hz, show U ^ p - (u ^ p * z + u ^ (p - 1)) =
    (U ^ p - u ^ (p - 1)) - u ^ p * z by ring]
  refine (absVal.map_sub _ _).trans (max_le le_rfl ?_)
  rw [map_mul, map_pow, hzabs, hUσ, hP]

omit [CharP κ p] in
/-- The polynomial `ψ` of Example 16.6.5 over `Ω`. -/
theorem map_defectExamplePoly :
    (defectExamplePoly k κ p).map (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
        Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1))) := by
  rw [defectExamplePoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C]
  rfl

omit [CharP κ p] in
/-- The polynomial `ψ` of Example 16.6.5 is not zero. -/
theorem defectExamplePoly_ne_zero : defectExamplePoly k κ p ≠ 0 := fun h => by
  have hm : (X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
      Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1)))).Monic :=
    monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))
  have h' := congrArg (Polynomial.map (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))) h
  rw [map_defectExamplePoly, Polynomial.map_zero] at h'
  exact hm.ne_zero h'

/-- **Example 16.6.5 of Volume 10, step 6, the count.** For every `r` with `|U^p - u^{p-1}| ≤ r^p`, all `p` zeros of `ψ` lie in the closed disc `D(U, r)`. -/
theorem card_roots_filter_le_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hso : s.order = -(p : ℝ)⁻¹) (hU : U = u * (s + χ)) (hχ : 1 ≤ χ.order) {r : ℝ≥0}
    (hr : absVal (U ^ p - u ^ (p - 1)) ≤ r ^ p) :
    Multiset.card (((defectExamplePoly k κ p).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (U - z) ≤ r) = p := by
  subst hu
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hall : ∀ z ∈ (Multiset.range p).map fun n : ℕ =>
      single 1 1 * s + (n : HahnSeries ℝ κ) * single ((p : ℝ) / (p - 1)) (1 : κ),
      absVal (U - z) ≤ r := by
    intro z hz
    have hzr : z ∈ (X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
        Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1)))).roots := by
      rwa [roots_defectExample rfl hs rfl]
    have hm : (X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
        Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1)))).Monic :=
      monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))
    rw [mem_roots hm.ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_mul,
      eval_C, eval_X, eval_C, sub_eq_zero] at hzr
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
    have h := absVal_sub_root_pow_le_defectExample rfl hs hso hU hχ hzr
      (absVal_sub_root_lt_defectExample rfl hU rfl (by linarith) n)
    exact (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 (h.trans hr)
  rw [map_defectExamplePoly, roots_defectExample rfl hs rfl, Multiset.filter_eq_self.2 hall,
    Multiset.card_map, Multiset.card_range]

/-- **Example 16.6.5 of Volume 10, step 6, the MacLane degree.** For `b_0^p = u^{p-1}` and every `r > 0` with `|U^p - u^{p-1}| ≤ r^p` and `r < δ = |u|`, the range of Corollary 16.3.3(a) for the minimal power approximation `(u^{p-1}, 1)`, the MacLane degree `m(ψ, u^{p-1}, r)` is `1`: Corollary 16.3.3(a) counts `p m(ψ, u^{p-1}, r)` zeros in `D(U, r)`, and all `p` zeros lie there. -/
theorem macLaneDegree_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 1 ≤ χ.order) {b₀ : HahnSeries ℝ κ} (hb : b₀ ^ p = u ^ (p - 1)) {r : ℝ≥0}
    (hr : 0 < r) (hUr : absVal (U ^ p - u ^ (p - 1)) ≤ r ^ p) (hru : r < absVal u) :
    macLaneDegree (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p) = 1 := by
  have ha : u ^ (p - 1) ∈ kuhlmannBase k κ p := pow_mem (hu ▸ single_one_mem_kuhlmannBase) _
  have hM := isMinimalPowerApproximation_defectExample hu hs hso hsc hsd hU hχ
  rw [le_antisymm (adjoinOne_le le_rfl ha) (le_adjoinOne _ _)] at hM
  have hδ := distance_defectExample hu hsc hsd hU (by linarith)
  subst hu
  have h := (hM.card_roots_filter_le_eq (a := ⟨_, ha⟩) (j := 1)
    (by rwa [pow_one]) defectExamplePoly_ne_zero hr
    (by simp only [pow_one]; exact hUr) (hδ ▸ hru)).2
  try simp only [pow_one] at h
  rw [card_roots_filter_le_defectExample rfl hs hso hU hχ hUr] at h
  exact (Nat.eq_of_mul_eq_mul_left hp.out.pos (h.symm.trans (mul_one p).symm))

/-- **Example 16.6.5 of Volume 10, step 6, the closed disc count.** In the range of Corollary 16.3.3(a), `pot(l, U, ψ) = p m(ψ, u^{p-1}, r)`, although `δ` is not attained and Corollary 16.3.3(b) does not apply. -/
theorem pot_eq_mul_macLaneDegree_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 1 ≤ χ.order) {b₀ : HahnSeries ℝ κ} (hb : b₀ ^ p = u ^ (p - 1)) {r : ℝ≥0}
    (hr : 0 < r) (hUr : absVal (U ^ p - u ^ (p - 1)) ≤ r ^ p) (hru : r < absVal u) :
    pot (kuhlmannBase k κ p) U (defectExamplePoly k κ p) =
      p * macLaneDegree (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
        kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p) := by
  rw [macLaneDegree_defectExample hu hs hso hsc hsd hU hχ hb hr hUr hru, mul_one,
    pot_defectExample hu hs hsc hU (by linarith)]

end Singularity.Monomialization
