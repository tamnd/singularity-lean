/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FlowPoint
import Singularity.Flows.Proof.Wound.UnitGaussPoint

/-!
# Solutions on an annulus

This file is PR 4 of row 3 of the plan for (O') in the proof of Statement F (issue #1434), used for the removal of the poles in the descent on levels (Handbook Section 19.3, subsection "The descent on levels"). Let `P` be an algebraically closed and spherically complete field with a valuation `w`, written multiplicatively as an absolute value, and let `σ : P → Q` be an isometric embedding into a spherically complete valued field `Q`.

* `Singularity.Overconvergence.exists_solution_on_annulus`: let `T ∈ Q` be a unit Gauss point over `P` and `a` a solution of `β(a) = β(0) + λ T^q e_i` in the polydisc of radius `ρ < 1`, approximated within `ε < ρ` by `G(T) / H(T)` with polynomials `G_m` and `H ≠ 0` over `P`. For every `ε' > ε` and every centre `c` with `|c| ≤ 1` there is `r_1 < 1` such that for every `π` with `r_1 < |π| < 1` and every finite family `D` of polynomials, some `t` with `|t - c| = |π|` is generic for `H` and the `D_l` on the circle and carries a solution `z` of `β(z) = β(0) + λ t^q e_i` with `|z_m - G_m(t) / H(t)| ≤ L (2 B ε')`.

The truncation of `β_m` at `N`, with `ρ^(N + 1) < ε'` and the denominators cleared by `H`, gives polynomials `Φ_m` with `|Φ_m(T)| < |H(T)|^(n N) B ε'`. At a unit Gauss point these values are the Gauss norms at radius `1` of the Taylor expansions at `c`, so by continuity in the radius the same strict bounds hold on the circles of radius `r ∈ (r_1, 1]`, together with `|G_m| < ρ |H|`. At a generic point `t` of such a circle the point `x = G(t) / H(t)` has residual less than `B ε'`, and Newton's method in the closed subring `P` gives `z`.
-/

open Polynomial MvPowerSeries NNReal Filter Topology
open Singularity.Polydisc
open Singularity.Monomialization (gaussNorm gaussNorm_pos)

namespace Singularity.Overconvergence

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0}

/-- The cleared residual of the equation `β_m(x) = β_m(0) + [m = i] λ t^q` at the truncation
`N`, with `x = G / H`. -/
private noncomputable def clearedResidual {n : ℕ} (f : MvPowerSeries (Fin n) P) (N : ℕ)
    (G : Fin n → P[X]) (H : P[X]) (b : Prop) [Decidable b] (lam : P) (q : ℕ) : P[X] :=
  clearedTrunc f N G H - Polynomial.C (constantCoeff f) * H ^ (n * N) -
    if b then Polynomial.C lam * Polynomial.X ^ q * H ^ (n * N) else 0

private theorem eval₂_clearedResidual {K : Type*} [Field K] {n : ℕ} (f : MvPowerSeries (Fin n) P)
    (N : ℕ) (G : Fin n → P[X]) (H : P[X]) (b : Prop) [Decidable b] (lam : P) (q : ℕ)
    (σ' : P →+* K) (x : K) (hx : H.eval₂ σ' x ≠ 0) :
    (clearedResidual f N G H b lam q).eval₂ σ' x = H.eval₂ σ' x ^ (n * N) *
      (∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
          σ' (coeff u f) * pointMonomial (fun l => (G l).eval₂ σ' x / H.eval₂ σ' x) u -
        (σ' (constantCoeff f) + if b then σ' lam * x ^ q else 0)) := by
  rw [clearedResidual, eval₂_sub, eval₂_sub, eval₂_clearedTrunc f N G H σ' x hx, Fintype.card_fin]
  split_ifs <;> simp only [eval₂_mul, Polynomial.eval₂_C, eval₂_pow, Polynomial.eval₂_X, eval₂_zero] <;> ring

/-- Truncation does not change a strict bound on the residual once the tail is below it. -/
private theorem valuation_valueAt_sub_lt_iff {K : Type*} [Field K] {u : Valuation K ℝ≥0}
    (hsc : IsSphericallyComplete u) {n : ℕ} {f : MvPowerSeries (Fin n) K} {B : ℝ≥0}
    (hf : ∀ s, u (coeff s f) ≤ B) {ρ : ℝ≥0} (hρ : ρ < 1) {z : Fin n → K}
    (hz : ∀ l, u (z l) ≤ ρ) {N : ℕ} {η : ℝ≥0} (hN : B * ρ ^ (N + 1) < η) (y : K) :
    u (valueAt u z f - y) < η ↔
      u (∑ s ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
        coeff s f * pointMonomial z s - y) < η := by
  have h := (valuation_valueAt_sub_sum_Iic_le hsc hf hρ hz N).trans_lt hN
  constructor <;> intro hy
  · have e : ∑ s ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
        coeff s f * pointMonomial z s - y = -(valueAt u z f -
          ∑ s ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
            coeff s f * pointMonomial z s) + (valueAt u z f - y) := by ring
    rw [e]
    exact u.map_add_lt (by rwa [Valuation.map_neg]) hy
  · have e : valueAt u z f - y = (valueAt u z f -
          ∑ s ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
            coeff s f * pointMonomial z s) + (∑ s ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm
              fun _ => N), coeff s f * pointMonomial z s - y) := by ring
    rw [e]
    exact u.map_add_lt h hy

/-- **Solutions on an annulus.** Let `T` be a unit Gauss point over `P` and `a` a solution of
`β(a) = β(0) + λ T^q e_i` with `|a_m| < ρ < 1`, approximated within `ε < ρ` by `G(T) / H(T)`.
For `ε' > ε` and a centre `c` with `|c| ≤ 1` there is `r_1 < 1` such that for every `π` with
`r_1 < |π| < 1` and every finite family `D` of polynomials there is a point `t` with
`|t - c| = |π|`, generic on that circle for `H` and the `D_l`, and a solution `z` of
`β(z) = β(0) + λ t^q e_i` with `|z_m| ≤ ρ` and `|z_m - G_m(t) / H(t)| ≤ L (2 B ε')`. -/
theorem exists_solution_on_annulus [IsAlgClosed P] (hsc : IsSphericallyComplete w) {p e : ℕ}
    {n : ℕ} {β : Fin n → MvPowerSeries (Fin n) P} {B : ℝ≥0} (hB1 : 1 ≤ B)
    (hB : ∀ m u, w (coeff u (β m)) ≤ B) (hJ : HasConstantNorm w (jacobian β)) {L : ℝ≥0}
    (hL : B ^ n ≤ L * w (constantCoeff (jacobian β))) {i : Fin n} {lam : P}
    (hvsc : IsSphericallyComplete v) {σ : P →+* Q} (hσ : ∀ x, v (σ x) = w x) {T : Q}
    (hT : IsUnitGaussPoint w v σ T) {a : Fin n → Q}
    (hsol : ∀ m, valueAt v a (map σ (β m)) =
      σ (constantCoeff (β m)) + if m = i then σ lam * T ^ p ^ e else 0)
    {G : Fin n → P[X]} {H : P[X]} (hH : H ≠ 0) {ε ρ : ℝ≥0} (hρ : ρ < 1)
    (haρ : ∀ m, v (a m) < ρ) (hερ : ε < ρ)
    (happ : ∀ m, v (a m - (G m).eval₂ σ T / H.eval₂ σ T) ≤ ε) {ε' : ℝ≥0} (hεε' : ε < ε')
    (hLε : L * (2 * B * ε') ≤ ρ) (hε : 2 * B * L ^ 2 * (2 * B * ε') ≤ 1) {c : P}
    (hc : w c ≤ 1) :
    ∃ r₁ : ℝ≥0, r₁ < 1 ∧ ∀ π : P, r₁ < w π → w π < 1 → ∀ (k : ℕ) (D : Fin k → P[X]),
      ∃ t : P, ∃ z : Fin n → P, w (t - c) = w π ∧ H.eval t ≠ 0 ∧
        w (H.eval t) = gaussNorm w (w π) (taylor c H) ∧
        (∀ l, w ((D l).eval t) = gaussNorm w (w π) (taylor c (D l))) ∧
        (∀ m, w (z m) ≤ ρ) ∧
        (∀ m, valueAt w z (β m) = constantCoeff (β m) + if m = i then lam * t ^ p ^ e else 0) ∧
        ∀ m, w (z m - (G m).eval t / H.eval t) ≤ L * (2 * B * ε') := by
  classical
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ρ ^ (N + 1) < ε' := by
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt zero_le hεε') hρ
    exact ⟨N, (pow_le_pow_of_le_one zero_le hρ.le N.le_succ).trans_lt hN⟩
  have htail : B * ρ ^ (N + 1) < B * ε' := mul_lt_mul_of_pos_left hN hB0
  set Φ : Fin n → P[X] := fun m => clearedResidual (β m) N G H (m = i) lam (p ^ e)
  have hH1 : taylor c H ≠ 0 := fun h => hH (taylor_injective c (h.trans (map_zero _).symm))
  -- the strict bounds at radius `1`, read off at `T`
  have hHT : v (H.eval₂ σ T) = gaussNorm w 1 (taylor c H) :=
    hT.valuation_eval₂_eq_taylor hσ hc H
  have hHT0 : H.eval₂ σ T ≠ 0 := fun h0 => (gaussNorm_pos one_pos hH1).ne' (by
    rw [← hHT, h0, map_zero])
  have hvH : 0 < v (H.eval₂ σ T) := v.pos_iff.2 hHT0
  set R : Fin n → Q := fun m => (G m).eval₂ σ T / H.eval₂ σ T
  have hR : ∀ m, v (R m) < ρ := fun m => by
    have e : R m = a m - (a m - R m) := by ring
    rw [e]
    exact (v.map_sub _ _).trans_lt (max_lt (haρ m) ((happ m).trans_lt hερ))
  have hresT : ∀ m, v (∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
      σ (coeff u (β m)) * pointMonomial R u -
        (σ (constantCoeff (β m)) + if m = i then σ lam * T ^ p ^ e else 0)) < B * ε' := by
    intro m
    have hf : ∀ u, v (coeff u (map σ (β m))) ≤ B := fun u => by
      rw [MvPowerSeries.coeff_map, hσ]
      exact hB m u
    have h := (valuation_valueAt_sub_lt_iff hvsc hf hρ (fun l => (hR l).le) htail
      (σ (constantCoeff (β m)) + if m = i then σ lam * T ^ p ^ e else 0)).1
    simp only [MvPowerSeries.coeff_map] at h
    refine h ?_
    have h2 := valuation_valueAt_add_sub_le hvsc hf (x := a) (h := R - a)
      (fun l => (haρ l).trans hρ) (by rw [add_sub_cancel]; exact fun l => (hR l).trans hρ)
      (fun l => by rw [Pi.sub_apply, Valuation.map_sub_swap]; exact happ l)
      (hερ.le.trans hρ.le)
    rw [add_sub_cancel, hsol m] at h2
    exact h2.trans_lt (mul_lt_mul_of_pos_left hεε' hB0)
  have hΦ1 : ∀ m, gaussNorm w 1 (taylor c (Φ m)) <
      gaussNorm w 1 (taylor c H) ^ (n * N) * (B * ε') := fun m => by
    rw [← hT.valuation_eval₂_eq_taylor hσ hc, ← hHT,
      (eval₂_clearedResidual (β m) N G H (m = i) lam (p ^ e) σ T hHT0 :
        (Φ m).eval₂ σ T = _), map_mul, map_pow]
    exact mul_lt_mul_of_pos_left (hresT m) (pow_pos hvH _)
  have hG1 : ∀ m, gaussNorm w 1 (taylor c (G m)) < ρ * gaussNorm w 1 (taylor c H) := fun m => by
    rw [← hT.valuation_eval₂_eq_taylor hσ hc, ← hHT]
    have e : (G m).eval₂ σ T = R m * H.eval₂ σ T := (div_mul_cancel₀ _ hHT0).symm
    rw [e, map_mul]
    exact mul_lt_mul_of_pos_right (hR m) hvH
  -- continuity in the radius
  have hev : ∀ᶠ r in 𝓝 (1 : ℝ≥0), ∀ m,
      gaussNorm w r (taylor c (Φ m)) < gaussNorm w r (taylor c H) ^ (n * N) * (B * ε') ∧
        gaussNorm w r (taylor c (G m)) < ρ * gaussNorm w r (taylor c H) := by
    refine eventually_all.2 fun m => ?_
    have hcH := continuous_gaussNorm (w := w) (taylor c H)
    exact ((continuous_gaussNorm (taylor c (Φ m))).continuousAt.eventually_lt
      ((hcH.pow _).mul continuous_const).continuousAt (hΦ1 m)).and
      ((continuous_gaussNorm (taylor c (G m))).continuousAt.eventually_lt
        (continuous_const.mul hcH).continuousAt (hG1 m))
  obtain ⟨r₁, hr₁, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, one_pos⟩
  refine ⟨r₁, hr₁, fun π hπ1 hπ2 k D => ?_⟩
  have hπ := hsub ⟨hπ1, hπ2.le⟩
  have hπ0 : 0 < w π := lt_of_le_of_lt zero_le hπ1
  -- a generic point on the circle
  obtain ⟨t, ht, hF⟩ := exists_valuation_eval_eq_gaussNorm c π
    (Fin.cons H (Fin.append (Fin.append G Φ) D) : Fin (n + n + k + 1) → P[X])
  have hHt : w (H.eval t) = gaussNorm w (w π) (taylor c H) := hF 0
  have hGt : ∀ m, w ((G m).eval t) = gaussNorm w (w π) (taylor c (G m)) := fun m => by
    have h := hF (Fin.castAdd k (Fin.castAdd n m)).succ
    rwa [Fin.cons_succ, Fin.append_left, Fin.append_left] at h
  have hΦt : ∀ m, w ((Φ m).eval t) = gaussNorm w (w π) (taylor c (Φ m)) := fun m => by
    have h := hF (Fin.castAdd k (Fin.natAdd n m)).succ
    rwa [Fin.cons_succ, Fin.append_left, Fin.append_right] at h
  have hDt : ∀ l, w ((D l).eval t) = gaussNorm w (w π) (taylor c (D l)) := fun l => by
    have h := hF (Fin.natAdd (n + n) l).succ
    rwa [Fin.cons_succ, Fin.append_right] at h
  have hvHt : 0 < w (H.eval t) := hHt ▸ gaussNorm_pos hπ0 hH1
  have hHt0 : H.eval t ≠ 0 := w.pos_iff.1 hvHt
  set x : Fin n → P := fun m => (G m).eval t / H.eval t
  have hx : ∀ m, w (x m) < ρ := fun m => by
    show w ((G m).eval t / H.eval t) < ρ
    rw [map_div₀, div_lt_iff₀ hvHt, hGt, hHt]
    exact (hπ m).2
  set y : Fin n → P := fun m => constantCoeff (β m) + if m = i then lam * t ^ p ^ e else 0
  have hres : ∀ m, w (valueAt w x (β m) - y m) < B * ε' := fun m => by
    refine (valuation_valueAt_sub_lt_iff hsc (hB m) hρ (fun l => (hx l).le) htail _).2 ?_
    have h : (Φ m).eval t = H.eval t ^ (n * N) *
        (∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
          coeff u (β m) * pointMonomial x u - y m) :=
      eval₂_clearedResidual (β m) N G H (m = i) lam (p ^ e) (RingHom.id P) t hHt0
    refine lt_of_mul_lt_mul_left (a := w (H.eval t) ^ (n * N)) ?_ zero_le
    rw [← map_pow, ← map_mul, ← h, hΦt, map_pow, hHt]
    exact (hπ m).1
  obtain ⟨z, -, hzρ, hzβ, hzx⟩ := exists_root_of_subring_newton hsc (S := ⊤)
    (fun x _ => Subring.mem_top x) (fun _ _ => Subring.mem_top _) hB1 hB hJ (Subring.mem_top _)
    hL hρ hLε hε (x := x) (y := y) (fun _ => Subring.mem_top _) (fun m => (hx m).le)
    (fun _ => Subring.mem_top _) (fun m => (hres m).le.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left zero_le one_le_two) zero_le))
  exact ⟨t, z, ht, hHt0, hHt, hDt, hzρ, hzβ, hzx⟩

end Singularity.Overconvergence
