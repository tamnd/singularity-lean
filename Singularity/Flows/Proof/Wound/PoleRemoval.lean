/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ClassEstimate

/-!
# The removal of the poles in the closed unit disc

This file is PR 6 of row 3 of the plan for (O') in the proof of Statement F (issue #1434), used for the removal of the poles in the descent on levels (Handbook Section 19.3, subsection "The descent on levels"). Let `P` be an algebraically closed and spherically complete field with a surjective valuation `w`, written multiplicatively as an absolute value, and let `σ : P → Q` be an isometric embedding into a spherically complete valued field `Q`.

* `Singularity.Overconvergence.exists_approx_poles_outside`: let `T ∈ Q` be a unit Gauss point over `P` and `a` a solution of `β(a) = β(0) + λ T^q e_i` approximated within `ε` by `G(T) / H(T)`, where `β` has a line flow and is injective on the open unit polydisc of `P`. Then `a` is approximated within `max(ε, 2 L B ε)` by `G'(T) / H'(T)` with all the roots of `H'` outside the closed unit disc.

The roots of `H` in the closed unit disc fall into finitely many residue classes `D(c_j, 1⁻)`, and the partial fractions along these classes write `G_m / H = ∑_j A_mj / Qc_j + Go_m / Ho` with `Ho` free of roots in the closed unit disc. In each class the principal part `A_mj` has Gauss norm at most `2 L B ε` around `c_j`, so `|A_mj(T)| ≤ 2 L B ε` by the Gauss point fact (G1) at the centre `c_j`, while `|Qc_j(T)| = 1` since every root of `Qc_j` lies in the closed unit disc. Dropping the principal parts gives `G' = Go` and `H' = Ho`.
-/

open Polynomial MvPowerSeries NNReal
open Singularity.Polydisc
open Singularity.Monomialization (gaussNorm)

namespace Singularity.Overconvergence

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0}

/-- A monic polynomial with all its roots in the closed unit disc has absolute value `1` at a unit
Gauss point. -/
private theorem IsUnitGaussPoint.valuation_eval₂_monic [IsAlgClosed P] {σ : P →+* Q} {T : Q}
    (hT : IsUnitGaussPoint w v σ T) {F : P[X]} (hF : F.Monic) (hr : ∀ z ∈ F.roots, w z ≤ 1) :
    v (F.eval₂ σ T) = 1 := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF IsAlgClosed.card_roots_eq_natDegree,
    eval₂_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C]
  exact hT z (hr z hz)

/-- A root of a nonzero finite product of polynomials is a root of one of the factors. -/
private theorem exists_mem_roots_of_mem_roots_prod {ι : Type*} {s : Finset ι} {f : ι → P[X]}
    (hf : ∏ j ∈ s, f j ≠ 0) {z : P} (hz : z ∈ (∏ j ∈ s, f j).roots) :
    ∃ j ∈ s, z ∈ (f j).roots := by
  rw [mem_roots hf, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, hj, hz⟩ := hz
  exact ⟨j, hj, (mem_roots fun h0 => hf (Finset.prod_eq_zero hj h0)).2 hz⟩

/-- **The removal of the poles in the closed unit disc.** Let `T` be a unit Gauss point over `P`
and `a` a solution of `β(a) = β(0) + λ T^q e_i` with `|a_m| < ρ < 1`, approximated within
`ε < ρ` by `G(T) / H(T)`, where `β` has a line flow `φ` in the direction `i` with speed `λ` and
is injective on the open unit polydisc of `P`. Then there are polynomials `G'_m` and `H' ≠ 0`,
with all the roots of `H'` outside the closed unit disc, such that `G'(T) / H'(T)` approximates
`a` within `max(ε, 2 L B ε)`. -/
theorem exists_approx_poles_outside [IsAlgClosed P] (hsc : IsSphericallyComplete w)
    (hw : Function.Surjective w) {p e : ℕ} [ExpChar P p] {n : ℕ}
    {β : Fin n → MvPowerSeries (Fin n) P} {B : ℝ≥0} (hB1 : 1 ≤ B)
    (hB : ∀ m u, w (coeff u (β m)) ≤ B) (hJ : HasConstantNorm w (jacobian β)) {L : ℝ≥0}
    (hL : B ^ n ≤ L * w (constantCoeff (jacobian β))) {i : Fin n} {lam : P}
    (hvsc : IsSphericallyComplete v) {σ : P →+* Q} (hσ : ∀ x, v (σ x) = w x) {T : Q}
    (hT : IsUnitGaussPoint w v σ T) {a : Fin n → Q}
    (hsol : ∀ m, valueAt v a (map σ (β m)) =
      σ (constantCoeff (β m)) + if m = i then σ lam * T ^ p ^ e else 0)
    {G : Fin n → P[X]} {H : P[X]} (hH : H ≠ 0) {ε ρ : ℝ≥0} (hρ : ρ < 1)
    (haρ : ∀ m, v (a m) < ρ) (hερ : ε < ρ)
    (happ : ∀ m, v (a m - (G m).eval₂ σ T / H.eval₂ σ T) ≤ ε)
    {φ : Fin n → MvPowerSeries (Option (Fin n)) P} (hφ : LineFlows.IsLineFlow w β i lam φ)
    (hinj : ∀ b b' : Fin n → P, InOpenUnitPolydisc w b → InOpenUnitPolydisc w b' →
      (∀ m, valueAt w b (β m) = valueAt w b' (β m)) → b = b')
    (hLε : L * (2 * B * ε) < ρ) (hε : 2 * B * L ^ 2 * (2 * B * ε) < 1) :
    ∃ (G' : Fin n → P[X]) (H' : P[X]), H' ≠ 0 ∧ (∀ z ∈ H'.roots, 1 < w z) ∧
      ∀ m, v (a m - (G' m).eval₂ σ T / H'.eval₂ σ T) ≤ max ε (2 * L * B * ε) := by
  classical
  obtain ⟨k, c, Qc, A, Ho, Go, hcls, hdist, hHo, hHor, hHeq, hG⟩ :=
    exists_classDecomposition (w := w) G hH
  refine ⟨Go, Ho, hHo, hHor, fun m => ?_⟩
  -- the roots of the classes lie in the closed unit disc
  have hQ1 : ∀ j, ∀ z ∈ (Qc j).roots, w z ≤ 1 := fun j z hz => by
    have e : z = (z - c j) + c j := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hcls j).2.2 z hz).le (hcls j).1)
  have hQT : ∀ j, v ((Qc j).eval₂ σ T) = 1 := fun j =>
    hT.valuation_eval₂_monic (hcls j).2.1 (hQ1 j)
  have hQT0 : ∀ j, (Qc j).eval₂ σ T ≠ 0 := fun j h0 => by
    simpa [h0] using hQT j
  have hHoT0 : Ho.eval₂ σ T ≠ 0 := fun h0 => by
    have h := hT.valuation_eval₂ hσ Ho
    rw [h0, map_zero] at h
    exact (Singularity.Monomialization.gaussNorm_pos one_pos hHo).ne' h.symm
  -- the bound on each principal part at `T`
  have hAT : ∀ j, v ((A m j).eval₂ σ T / (Qc j).eval₂ σ T) ≤ 2 * L * B * ε := fun j => by
    obtain ⟨H₂, hH₂⟩ : ∃ H₂ : P[X], H₂ = (∏ j' ∈ Finset.univ.erase j, Qc j') * Ho := ⟨_, rfl⟩
    have hHQ : H = Qc j * H₂ := by
      rw [hHeq, hH₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc]
    have hEc : ∀ m', ∃ E : P[X], G m' = A m' j * H₂ + E * Qc j := fun m' => by
      have e : G m' - A m' j * H₂ = (∑ j' ∈ Finset.univ.erase j,
          A m' j' * ((∏ j'' ∈ Finset.univ.erase j', Qc j'') * Ho)) + Go m' * ∏ j', Qc j' := by
        rw [(hG m').2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hH₂]
        ring
      obtain ⟨E, hE⟩ : Qc j ∣ G m' - A m' j * H₂ := by
        rw [e]
        refine dvd_add (Finset.dvd_sum fun j' hj' => ?_)
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
          (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj').symm, Finset.mem_univ j⟩)) _) _
      exact ⟨E, by linear_combination hE⟩
    choose E hE using hEc
    have hH₂r : ∀ z ∈ H₂.roots, 1 ≤ w (z - c j) := fun z hz => by
      have hH₂0 : H₂ ≠ 0 := right_ne_zero_of_mul (by rw [← hHQ]; exact hH)
      rw [hH₂] at hz hH₂0
      rw [roots_mul hH₂0] at hz
      rcases Multiset.mem_add.1 hz with hz | hz
      · obtain ⟨j', hj', hz⟩ := exists_mem_roots_of_mem_roots_prod
          (left_ne_zero_of_mul hH₂0) hz
        have hne := Finset.ne_of_mem_erase hj'
        have e : z - c j = (z - c j') + (c j' - c j) := by ring
        refine le_of_eq ?_
        rw [e, w.map_add_eq_of_lt_right (by rw [hdist j' j hne]; exact (hcls j').2.2 z hz),
          hdist j' j hne]
      · have h1 := hHor z hz
        rw [w.map_sub_eq_of_lt_left ((hcls j).1.trans_lt h1)]
        exact h1.le
    have h := gaussNorm_taylor_principalPart_le hsc hw hB1 hB hJ hL hvsc hσ hT hsol hH hρ haρ
      hερ happ hφ hinj hLε hε (hcls j).1 hHQ (hcls j).2.1 (hcls j).2.2 hH₂r
      (A := fun m' => A m' j) hE (fun m' => (hG m').1 j) m
    rw [map_div₀, hQT j, div_one, hT.valuation_eval₂_eq_taylor hσ (hcls j).1]
    exact h
  -- the partial fractions at `T`
  have hsplit : (G m).eval₂ σ T / H.eval₂ σ T =
      (∑ j, (A m j).eval₂ σ T / (Qc j).eval₂ σ T) + (Go m).eval₂ σ T / Ho.eval₂ σ T := by
    have h1 : ∀ j, ∏ j' ∈ Finset.univ.erase j, (Qc j').eval₂ σ T ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.2 fun j' _ => hQT0 j'
    rw [(hG m).2, hHeq]
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_finsetProd]
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc]
      exact mul_div_mul_right _ _ (mul_ne_zero (h1 j) hHoT0)
    · rw [mul_comm _ (Ho.eval₂ σ T)]
      exact mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun j' _ => hQT0 j')
  have e : a m - (Go m).eval₂ σ T / Ho.eval₂ σ T =
      (a m - (G m).eval₂ σ T / H.eval₂ σ T) + ∑ j, (A m j).eval₂ σ T / (Qc j).eval₂ σ T := by
    rw [hsplit]
    ring
  rw [e]
  exact (v.map_add _ _).trans (max_le_max (happ m) (v.map_sum_le fun j _ => hAT j))

end Singularity.Overconvergence
