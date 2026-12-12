/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryFrame
import Singularity.Charts.Proof.BoundaryCocycle
import Mathlib.Data.Nat.Cast.WithTop

/-!
# The reduction to an orthogonal frame

This file proves the frame lemma of the cycle exclusion in Lemma AB (item P9 of Statement C, Section 21.3 of Volume 10). Over a division ring `K` with its twist, let a monoid `G` act on `K{τ}` by ring maps that keep the degree, let `M : G → Mat_e(K{τ})` be a cocycle with `M 1 = 1`, and let `H` be a submonoid on which every entry of every `M g` has degree at most `D` (the bound (BD)). Then one frame `B`, invertible over `K{τ}`, and weights `d ≤ D` make every reduction `B⁻¹ M_g g(B)` with `g ∈ H` weighted. No perfectness, no unipotency and no finite generation is used.

The proof starts at the standard frame with all weights `D`. While the frame is not orthogonal, a relation `δ(B s) < max_i (deg s_i + d i)` is cut down to its leading terms, the column of largest weight among them is replaced by the leading combination, and the change of frame is the column change with a unit pivot from `BoundaryFrame`. The sum of the weights drops by one at each step.

* `exists_step`: one step of the reduction.
* `exists_isOrthoFrame`: under (BD) there is an orthogonal frame with weights at most `D`.
* `exists_isWeighted_frame`: the frame lemma, every reduction of `H` is weighted in that frame.
* `IsCocycle.exists_gauge_isWeighted`: the same in the units language of `BoundaryCocycle`, with the coordinate change `gauge`.
-/

namespace Singularity.Charts.BoundaryFrame

open Matrix Singularity.SkewDegree Singularity.Charts.WeightedMatrix SkewPolynomial

theorem withBot_add_lt {x : WithBot ℕ} {a b : ℕ} (h : x < a) : x + b < ((a + b : ℕ) : WithBot ℕ) := by
  induction x using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe x =>
    simp only [Nat.cast_withBot] at h ⊢
    rw [← WithBot.coe_add]
    exact WithBot.coe_lt_coe.2 (by have := WithBot.coe_lt_coe.1 h; omega)

theorem withBot_lt_of_add_lt {x : WithBot ℕ} {a j : ℕ} (h : x + j < ((a + j : ℕ) : WithBot ℕ)) :
    x < a := by
  induction x using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe x =>
    simp only [Nat.cast_withBot] at h ⊢
    rw [← WithBot.coe_add] at h
    exact WithBot.coe_lt_coe.2 (by have := WithBot.coe_lt_coe.1 h; omega)

theorem withBot_le_pred {x : WithBot ℕ} {a : ℕ} (h : x < a) (ha : 0 < a) :
    x ≤ ((a - 1 : ℕ) : WithBot ℕ) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    simp only [Nat.cast_withBot] at h ⊢
    exact WithBot.coe_le_coe.2 (by have := WithBot.coe_lt_coe.1 h; omega)

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℕ) K]
  {G : Type*} [Monoid G] [MulSemiringAction G (SkewPolynomial K)] {e : ℕ}
  {M : G → Matrix (Fin e) (Fin e) (SkewPolynomial K)} {H : Submonoid G}

omit [MulSemiringAction (Multiplicative ℕ) K] in
/-- The leading terms of a relation at the level `m`: `s i = c_i τ^(m - d i) + r i` with
`deg r_i + d i < m`, and `c_i ≠ 0` exactly at the indices that reach `m`. -/
theorem exists_lead (s : Fin e → SkewPolynomial K) (d : Fin e → ℕ) (m : ℕ)
    (hs : ∀ i, deg (s i) + d i ≤ m) :
    ∃ (c : Fin e → K) (r : Fin e → SkewPolynomial K), ∀ i, s i = monomial (m - d i) (c i) + r i ∧
      deg (r i) + d i < m ∧ (c i ≠ 0 → d i ≤ m) ∧ (deg (s i) + d i = m → c i ≠ 0) := by
  have key : ∀ i, ∃ (c : K) (r : SkewPolynomial K), s i = monomial (m - d i) c + r ∧
      deg r + d i < m ∧ (c ≠ 0 → d i ≤ m) ∧ (deg (s i) + d i = m → c ≠ 0) := by
    intro i
    rcases (hs i).lt_or_eq with h | h
    · exact ⟨0, s i, by simp [monomial_zero_right], h, fun h0 => absurd rfl h0,
        fun h' => absurd h' h.ne⟩
    · have hne : deg (s i) ≠ ⊥ := by
        intro hb
        rw [hb, WithBot.bot_add] at h
        exact WithBot.bot_ne_coe h
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
      have ham : a + d i = m := by
        rw [← ha] at h
        simp only [Nat.cast_withBot] at h
        rw [← WithBot.coe_add] at h
        exact WithBot.coe_inj.1 h
      obtain ⟨c, hc, r, hr, hrd⟩ := exists_eq_monomial_add ha.symm
      have hsub : m - d i = a := by omega
      refine ⟨c, r, by rw [hsub, hr], ?_, fun _ => by omega, fun _ => hc⟩
      have := withBot_add_lt (b := d i) hrd
      rwa [ham] at this
  choose c r hcr using key
  exact ⟨c, r, hcr⟩

theorem mulVec_eq_sum_col (B : Matrix (Fin e) (Fin e) (SkewPolynomial K))
    (s : Fin e → SkewPolynomial K) : B *ᵥ s = ∑ i, fun k => B k i * s i := by
  funext k
  simp [mulVec, dotProduct, Finset.sum_apply]

theorem orbitDegLE_mulVec (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ}
    (hcol : ∀ k, OrbitDegLE M H (fun i => B i k) (d k)) (s : Fin e → SkewPolynomial K)
    {n : WithBot ℕ} (hs : ∀ i, (d i : WithBot ℕ) + deg (s i) ≤ n) : OrbitDegLE M H (B *ᵥ s) n := by
  rw [mulVec_eq_sum_col]
  exact OrbitDegLE.sum _ fun i _ => ((hcol i).mul_right hdeg (s i)).mono (hs i)

theorem OrbitDegLE.neg {v : Fin e → SkewPolynomial K} {n : WithBot ℕ} (hv : OrbitDegLE M H v n) :
    OrbitDegLE M H (-v) n := by
  intro g hg i
  rw [smul_neg, mulVec_neg, Pi.neg_apply, deg_neg]
  exact hv g hg i

theorem update_pred_le (d : Fin e → ℕ) (i₀ : Fin e) (i : Fin e) :
    Function.update d i₀ (d i₀ - 1) i ≤ d i := by
  rw [Function.update_apply]
  split_ifs with hi
  · rw [hi]; omega
  · exact le_rfl

theorem sum_update_pred_lt (d : Fin e → ℕ) {i₀ : Fin e} (hpos : 0 < d i₀) :
    ∑ i, Function.update d i₀ (d i₀ - 1) i < ∑ i, d i := by
  refine Finset.sum_lt_sum (fun i _ => update_pred_le d i₀ i) ⟨i₀, Finset.mem_univ _, ?_⟩
  rw [Function.update_self]
  omega

/-- A relation at the level `t` for the frame `B` with weights `d`: the coefficients `c i` sit at
indices with `d i ≤ t`, and the column `B u` with `u i = c i τ^(t - d i)` has orbit degree below `t`. -/
def IsRel (M : G → Matrix (Fin e) (Fin e) (SkewPolynomial K)) (H : Submonoid G)
    (B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ) (t : ℕ) (c : Fin e → K) :
    Prop :=
  (∀ i, c i ≠ 0 → d i ≤ t) ∧
    ∀ g ∈ H, ∀ k, deg ((M g *ᵥ g • (B *ᵥ fun i => monomial (t - d i) (c i))) k) < t

/-- A frame that is not orthogonal has a relation at the level of one of its weights, with a
nonzero coefficient there. -/
theorem exists_isRel (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ}
    (hcol : ∀ k, OrbitDegLE M H (fun i => B i k) (d k)) (hno : ¬IsOrthoFrame M H B d) :
    ∃ (c : Fin e → K) (i₀ : Fin e), c i₀ ≠ 0 ∧ IsRel M H B d (d i₀) c := by
  classical
  obtain ⟨s, n, hsn, i₁, hi₁⟩ :
      ∃ s n, OrbitDegLE M H (B *ᵥ s) n ∧ ∃ i, n < deg (s i) + d i := by
    by_contra h
    push Not at h
    exact hno ⟨hcol, fun s n hs i => h s n hs i⟩
  set f : Fin e → WithBot ℕ := fun i => deg (s i) + d i
  have hle : f i₁ ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i₁)
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_gt (hi₁.trans_le hle))
  have hm' : (m : WithBot ℕ) = Finset.univ.sup f := hm
  have hsm : ∀ i, deg (s i) + d i ≤ m := fun i => by
    rw [hm']
    exact Finset.le_sup (f := f) (Finset.mem_univ i)
  have : Nonempty (Fin e) := ⟨i₁⟩
  obtain ⟨itop, -, hitop⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨c, r, hcr⟩ := exists_lead s d m hsm
  have hI : (Finset.univ.filter fun i => c i ≠ 0).Nonempty :=
    ⟨itop, by simpa using (hcr itop).2.2.2 (by show f itop = (m : WithBot ℕ); rw [← hitop, hm'])⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ d hI
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax
  have hdi₀ : d i₀ ≤ m := (hcr i₀).2.2.1 hi₀
  obtain ⟨j, hj⟩ : ∃ j, j = m - d i₀ := ⟨_, rfl⟩
  set u : Fin e → SkewPolynomial K := fun i => monomial (d i₀ - d i) (c i)
  have htop : (B *ᵥ fun i => monomial (m - d i) (c i)) = fun k => (B *ᵥ u) k * X ^ j := by
    rw [← mulVec_mul_right]
    congr 1
    funext i
    simp only [u, monomial_mul_X_pow]
    by_cases hc : c i = 0
    · simp [hc, monomial_zero_right]
    · have := hmax i hc
      have := (hcr i).2.2.1 hc
      rw [show m - d i = d i₀ - d i + j by omega]
  set n' := n ⊔ Finset.univ.sup fun i => deg (r i) + (d i : WithBot ℕ)
  have hn' : n' < m := max_lt (by rw [hm']; exact hi₁.trans_le hle)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun i _ => (hcr i).2.1)
  have hrest : OrbitDegLE M H (B *ᵥ r) n' := orbitDegLE_mulVec hdeg hcol r fun i => by
    rw [add_comm]
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => deg (r i) + (d i : WithBot ℕ)) (Finset.mem_univ i))
  have hs' : s = (fun i => monomial (m - d i) (c i)) + r := funext fun i => (hcr i).1
  have htop' : OrbitDegLE M H (fun k => (B *ᵥ u) k * X ^ j) n' := by
    rw [← htop]
    have : (B *ᵥ fun i => monomial (m - d i) (c i)) = B *ᵥ s + -(B *ᵥ r) := by
      rw [hs', mulVec_add, add_neg_cancel_right]
    rw [this]
    exact (hsn.mono le_sup_left).add hrest.neg
  have hlt : ∀ g ∈ H, ∀ i, deg ((M g *ᵥ g • (B *ᵥ u)) i) < d i₀ := by
    intro g hg i
    have h := htop' g hg i
    rw [smul_mul_right, mulVec_mul_right, deg_mul, hdeg, deg_X_pow] at h
    have hmj : m = d i₀ + j := by omega
    have h2 := h.trans_lt hn'
    rw [hmj] at h2
    exact withBot_lt_of_add_lt h2
  exact ⟨c, i₀, hi₀, hmax, hlt⟩

/-- The step from a relation: the column of the top index is replaced by the leading combination,
by a column change `U` with a unit pivot and its inverse `W`. The new column has orbit degree below
the old weight, and a ring map that fixes the monomials of the coefficients fixes `U` and `W`. -/
theorem exists_step_of_isRel (hM1 : M 1 = 1) {B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)} (hB : B * B' = 1)
    (hB' : B' * B = 1) {d : Fin e → ℕ} (hcol : ∀ k, OrbitDegLE M H (fun i => B i k) (d k))
    {c : Fin e → K} {i₀ : Fin e} (hi₀ : c i₀ ≠ 0) (hc : IsRel M H B d (d i₀) c) :
    ∃ U W : Matrix (Fin e) (Fin e) (SkewPolynomial K), B * U * (W * B') = 1 ∧
      W * B' * (B * U) = 1 ∧
      (∀ k, OrbitDegLE M H (fun i => (B * U) i k) (Function.update d i₀ (d i₀ - 1) k)) ∧
      0 < d i₀ ∧ ∀ σ : SkewPolynomial K →+* SkewPolynomial K,
        (∀ i n, σ (monomial n (c i)) = monomial n (c i)) → ∀ i k, σ (U i k) = U i k ∧ σ (W i k) = W i k := by
  classical
  obtain ⟨-, hlt⟩ := hc
  set u : Fin e → SkewPolynomial K := fun i => monomial (d i₀ - d i) (c i)
  have hpos : 0 < d i₀ := by
    by_contra h0
    have hz : B *ᵥ u = 0 := by
      funext i
      have h1 := hlt 1 H.one_mem i
      rw [hM1, one_smul, one_mulVec, show d i₀ = 0 by omega] at h1
      induction hx : deg ((B *ᵥ u) i) using WithBot.recBotCoe with
      | bot => exact deg_eq_bot_iff.1 hx
      | coe x => rw [hx] at h1; exact absurd (WithBot.coe_lt_coe.1 h1) (Nat.not_lt_zero x)
    have hu : u = 0 := by rw [← one_mulVec u, ← hB', ← mulVec_mulVec, hz, mulVec_zero]
    have := congrFun hu i₀
    simp only [u, Nat.sub_self, Pi.zero_apply, monomial_eq_zero_iff] at this
    exact hi₀ this
  have hnew : OrbitDegLE M H (B *ᵥ u) ((d i₀ - 1 : ℕ) : WithBot ℕ) :=
    fun g hg i => withBot_le_pred (hlt g hg i) hpos
  set w : Fin e → SkewPolynomial K := fun i => if i = i₀ then C (c i₀)⁻¹ else -(u i * C (c i₀)⁻¹)
  have hu₀ : u i₀ = C (c i₀) := by simp only [u, Nat.sub_self]; rfl
  have hCC : C (c i₀) * C (c i₀)⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hi₀, C_1]
  have hCC' : C (c i₀)⁻¹ * C (c i₀) = 1 := by rw [← C_mul, inv_mul_cancel₀ hi₀, C_1]
  have hUW := updateCol_one_mul_updateCol_one i₀ u w (by simp [w, hu₀, hCC])
    fun i hi => by simp [w, hi]
  have hWU := updateCol_one_mul_updateCol_one i₀ w u (by simp [w, hu₀, hCC'])
    fun i hi => by simp [w, hi, hu₀, mul_assoc, hCC']
  refine ⟨(1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)).updateCol i₀ u,
    (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)).updateCol i₀ w, ?_, ?_, ?_, hpos, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ B', hUW, Matrix.one_mul, hB]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B', hB', Matrix.one_mul, hWU]
  · intro k
    rw [mul_updateCol_one]
    by_cases hk : k = i₀
    · have : (fun i => (B.updateCol i₀ (B *ᵥ u)) i k) = B *ᵥ u :=
        funext fun i => by simp [hk]
      rw [this, hk, Function.update_self]
      exact hnew
    · have : (fun i => (B.updateCol i₀ (B *ᵥ u)) i k) = fun i => B i k :=
        funext fun i => by simp [hk]
      rw [this, Function.update_of_ne hk]
      exact hcol k
  · intro σ hσ
    have hσu : ∀ i, σ (u i) = u i := fun i => hσ i _
    have hσC : σ (C (c i₀)) = C (c i₀) := by simpa using hσ i₀ 0
    have hσCi : σ (C (c i₀)⁻¹) = C (c i₀)⁻¹ :=
      calc σ (C (c i₀)⁻¹) = C (c i₀)⁻¹ * C (c i₀) * σ (C (c i₀)⁻¹) := by rw [hCC', one_mul]
        _ = C (c i₀)⁻¹ * σ (C (c i₀) * C (c i₀)⁻¹) := by rw [map_mul, hσC, mul_assoc]
        _ = C (c i₀)⁻¹ := by rw [hCC, map_one, mul_one]
    have hσ1 : ∀ i k, σ ((1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) i k) =
        (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) i k := fun i k => by
      rw [one_apply]
      split_ifs <;> simp
    intro i k
    rw [updateCol_apply, updateCol_apply]
    split_ifs
    · refine ⟨hσu i, ?_⟩
      simp only [w]
      split_ifs
      · exact hσCi
      · rw [map_neg, map_mul, hσu, hσCi]
    · exact ⟨hσ1 i k, hσ1 i k⟩

/-- One step of the reduction: a frame that is not orthogonal is replaced by one with the same
bounds on the columns, weights at most the old ones, and a smaller sum of weights. -/
theorem exists_step (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f) (hM1 : M 1 = 1)
    {B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)} (hB : B * B' = 1) (hB' : B' * B = 1)
    {d : Fin e → ℕ} (hcol : ∀ k, OrbitDegLE M H (fun i => B i k) (d k))
    (hno : ¬IsOrthoFrame M H B d) :
    ∃ (B₂ B₂' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d₂ : Fin e → ℕ), B₂ * B₂' = 1 ∧
      B₂' * B₂ = 1 ∧ (∀ k, OrbitDegLE M H (fun i => B₂ i k) (d₂ k)) ∧ (∀ i, d₂ i ≤ d i) ∧
      ∑ i, d₂ i < ∑ i, d i := by
  obtain ⟨c, i₀, hi₀, hc⟩ := exists_isRel hdeg hcol hno
  obtain ⟨U, W, h1, h2, h3, hpos, -⟩ := exists_step_of_isRel hM1 hB hB' hcol hi₀ hc
  exact ⟨B * U, W * B', _, h1, h2, h3, update_pred_le d i₀, sum_update_pred_lt d hpos⟩

/-- The reduction, by strong induction on the sum of the weights. -/
theorem exists_isOrthoFrame_of (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    (hM1 : M 1 = 1) (N : ℕ) : ∀ (B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ),
      ∑ i, d i = N → B * B' = 1 → B' * B = 1 → (∀ k, OrbitDegLE M H (fun i => B i k) (d k)) →
      ∃ (B₀ B₀' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d₀ : Fin e → ℕ), B₀ * B₀' = 1 ∧
        B₀' * B₀ = 1 ∧ (∀ i, d₀ i ≤ d i) ∧ IsOrthoFrame M H B₀ d₀ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro B B' d hN hB hB' hcol
    by_cases hF : IsOrthoFrame M H B d
    · exact ⟨B, B', d, hB, hB', fun _ => le_rfl, hF⟩
    · obtain ⟨B₂, B₂', d₂, h1, h2, h3, h4, h5⟩ := exists_step hdeg hM1 hB hB' hcol hF
      obtain ⟨B₀, B₀', d₀, k1, k2, k3, k4⟩ := ih _ (hN ▸ h5) B₂ B₂' d₂ rfl h1 h2 h3
      exact ⟨B₀, B₀', d₀, k1, k2, fun i => (k3 i).trans (h4 i), k4⟩

/-- Under (BD) there is an orthogonal frame with weights at most `D`. -/
theorem exists_isOrthoFrame (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    (hM1 : M 1 = 1) {D : ℕ} (hBD : ∀ g ∈ H, ∀ i k, deg (M g i k) ≤ D) :
    ∃ (B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ),
      B * B' = 1 ∧ B' * B = 1 ∧ (∀ i, d i ≤ D) ∧ IsOrthoFrame M H B d := by
  refine exists_isOrthoFrame_of hdeg hM1 _ 1 1 (fun _ => D) rfl (Matrix.one_mul 1)
    (Matrix.one_mul 1) fun k => ?_
  have : (fun i => (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) i k) = Pi.single k 1 := by
    funext i
    simp [one_apply, Pi.single_apply]
  rw [this]
  exact orbitDegLE_single hBD k

/-- **The frame lemma.** Under (BD) one frame and weights `d ≤ D` make every reduction of `H`
weighted. -/
theorem exists_isWeighted_frame (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    (hM : ∀ g h, M (g * h) = M g * g • M h) (hM1 : M 1 = 1) {D : ℕ}
    (hBD : ∀ g ∈ H, ∀ i k, deg (M g i k) ≤ D) :
    ∃ (B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ), B * B' = 1 ∧
      B' * B = 1 ∧ (∀ i, d i ≤ D) ∧ ∀ g ∈ H, IsWeighted deg d (B' * M g * g • B) := by
  obtain ⟨B, B', d, h1, h2, h3, h4⟩ := exists_isOrthoFrame hdeg hM1 hBD
  exact ⟨B, B', d, h1, h2, h3, fun g hg => h4.isWeighted hM h1 hg⟩

open Singularity.Charts.BoundaryCocycle in
/-- The frame lemma in the units language of `BoundaryCocycle`: a cocycle with values in the units
of `Mat_e(K{τ})` that satisfies (BD) on a subgroup `H` has a coordinate change `A` after which every
reduction of `H` is weighted by `d ≤ D`. -/
theorem _root_.Singularity.Charts.BoundaryCocycle.IsCocycle.exists_gauge_isWeighted {G : Type*}
    [Group G] [MulSemiringAction G (SkewPolynomial K)]
    (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f) :
    letI := matrixMulDistribMulAction (G := G) (Fin e) (SkewPolynomial K)
    ∀ {M : G → (Matrix (Fin e) (Fin e) (SkewPolynomial K))ˣ}, IsCocycle M →
      ∀ {H : Subgroup G} {D : ℕ}, (∀ g ∈ H, ∀ i k, deg ((M g : Matrix (Fin e) (Fin e) (SkewPolynomial K)) i k) ≤ D) →
        ∃ (A : (Matrix (Fin e) (Fin e) (SkewPolynomial K))ˣ) (d : Fin e → ℕ), (∀ i, d i ≤ D) ∧
          ∀ g ∈ H, IsWeighted deg d
            ((gauge A M g : (Matrix (Fin e) (Fin e) (SkewPolynomial K))ˣ) :
              Matrix (Fin e) (Fin e) (SkewPolynomial K)) := by
  let := matrixMulDistribMulAction (G := G) (Fin e) (SkewPolynomial K)
  intro M hM H D hBD
  have hM1 : ((M 1 : Matrix (Fin e) (Fin e) (SkewPolynomial K))) = 1 := by
    rw [hM.apply_one, Units.val_one]
  obtain ⟨B, B', d, hBB', hB'B, hd, hW⟩ :=
    exists_isWeighted_frame (M := fun g => ((M g : (Matrix (Fin e) (Fin e) (SkewPolynomial K))ˣ) : Matrix (Fin e) (Fin e) (SkewPolynomial K))) (H := H.toSubmonoid) hdeg
      (fun g h => hM g h) hM1 fun g hg => hBD g hg
  refine ⟨⟨B', B, hB'B, hBB'⟩, d, hd, fun g hg => ?_⟩
  have : ((gauge ⟨B', B, hB'B, hBB'⟩ M g : (Matrix (Fin e) (Fin e) (SkewPolynomial K))ˣ) : Matrix (Fin e) (Fin e) (SkewPolynomial K)) = B' * M g * g • B := by
    simp only [gauge, Units.val_mul, ← smul_val_inv, Units.inv_mk]
  rw [this]
  exact hW g hg

end Singularity.Charts.BoundaryFrame
