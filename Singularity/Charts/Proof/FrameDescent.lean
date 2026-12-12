/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FrameReduction

/-!
# Descent of the frame to the fixed field

The frame lemma of the cycle exclusion in Lemma AB (item P9 of Statement C, Section 21.3 of Volume 10) gives a frame over `K{τ}`. On the route the reductions have coefficients in a field `K` generated over an a-free part `K₀`, and the frame must have coefficients in `K₀`. This file proves the descent under the hypothesis (Σ): a set `Θ` of ring automorphisms of `K` that commute with the twist, whose common fixed elements lie in `K₀`, and whose coefficientwise maps normalize the family of maps `Φ_g v = M g *ᵥ g • v` with `g ∈ H`.

The reduction of `FrameReduction` is run with frames whose entries are fixed by every `θ ∈ Θ`. At each step a relation of minimal support is lowered to the weight of its top index and scaled to have coefficient `1` there. For `θ ∈ Θ` the relation `θ⁻¹ c - c` has smaller support, so it is zero, and the coefficients of `c` are fixed by `Θ`. The step then keeps the frame fixed.

* `mapCoeff`: the coefficientwise map of a ring automorphism that commutes with the twist.
* `exists_isRel_fixed`: a frame fixed by `Θ` that is not orthogonal has a relation fixed by `Θ`.
* `exists_isWeighted_frame_of_fixed`: under (BD) and (Σ), one frame with coefficients in `K₀` and weights `d ≤ D` makes every reduction of `H` weighted.
-/

namespace Singularity.Charts.BoundaryFrame

open Matrix Singularity.SkewDegree Singularity.Charts.WeightedMatrix SkewPolynomial

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℕ) K]

omit [MulSemiringAction (Multiplicative ℕ) K] in
theorem coeff_ofCoeff_mapRange (θ : K ≃+* K) (p : SkewPolynomial K) (n : ℕ) :
    SkewPolynomial.coeff (SkewMonoidAlgebra.ofCoeff
      (Finsupp.mapRange θ (map_zero θ) (SkewMonoidAlgebra.coeff p)) : SkewPolynomial K) n =
      θ (p.coeff n) := by
  simp [SkewPolynomial.coeff]

/-- The coefficientwise map of a ring automorphism of `K` that commutes with the twist. -/
noncomputable def mapCoeff (θ : K ≃+* K) (hθ : ∀ (n : Multiplicative ℕ) (a : K), θ (n • a) = n • θ a) :
    SkewPolynomial K →+* SkewPolynomial K where
  toFun p := (SkewMonoidAlgebra.ofCoeff
    (Finsupp.mapRange θ (map_zero θ) (SkewMonoidAlgebra.coeff p)) : SkewPolynomial K)
  map_one' := by
    refine SkewPolynomial.ext fun n => ?_
    rw [coeff_ofCoeff_mapRange, coeff_one]
    split_ifs <;> simp
  map_mul' f g := by
    refine SkewPolynomial.ext fun k => ?_
    rw [coeff_ofCoeff_mapRange, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, coeff_ofCoeff_mapRange, coeff_ofCoeff_mapRange, φ_iterate_apply, φ_iterate_apply,
      hθ]
  map_zero' := by
    refine SkewPolynomial.ext fun n => ?_
    rw [coeff_ofCoeff_mapRange]
    simp
  map_add' f g := by
    refine SkewPolynomial.ext fun n => ?_
    rw [coeff_ofCoeff_mapRange, coeff_add, coeff_add, coeff_ofCoeff_mapRange,
      coeff_ofCoeff_mapRange, map_add]

variable {θ : K ≃+* K} (hθ : ∀ (n : Multiplicative ℕ) (a : K), θ (n • a) = n • θ a)

theorem coeff_mapCoeff (p : SkewPolynomial K) (n : ℕ) : (mapCoeff θ hθ p).coeff n = θ (p.coeff n) :=
  coeff_ofCoeff_mapRange θ p n

theorem mapCoeff_monomial (n : ℕ) (a : K) : mapCoeff θ hθ (monomial n a) = monomial n (θ a) := by
  ext m
  rw [coeff_mapCoeff, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem deg_mapCoeff (p : SkewPolynomial K) : deg (mapCoeff θ hθ p) = deg p := by
  have h : (mapCoeff θ hθ p).support = p.support := by
    ext n
    simp [mem_support_iff, coeff_mapCoeff]
  rw [deg, deg, h]

variable {G : Type*} [Monoid G] [MulSemiringAction G (SkewPolynomial K)] {e : ℕ}
  {M : G → Matrix (Fin e) (Fin e) (SkewPolynomial K)} {H : Submonoid G}

theorem IsRel.sub {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ} {t : ℕ}
    {c c' : Fin e → K} (h : IsRel M H B d t c) (h' : IsRel M H B d t c') :
    IsRel M H B d t (c - c') := by
  refine ⟨fun i hi => ?_, fun g hg k => ?_⟩
  · by_cases hc : c i = 0
    · exact h'.1 i fun h0 => hi (by simp [hc, h0])
    · exact h.1 i hc
  · have : (fun i => monomial (t - d i) ((c - c') i)) =
        (fun i => monomial (t - d i) (c i)) - fun i => monomial (t - d i) (c' i) := by
      funext i
      simp [map_sub]
    rw [this, mulVec_sub, smul_sub, mulVec_sub, Pi.sub_apply]
    exact (deg_sub_le _ _).trans_lt (max_lt (h.2 g hg k) (h'.2 g hg k))

/-- A relation stays a relation at a lower level that still bounds the weights of its support. -/
theorem IsRel.lower (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ} {t t' : ℕ} {c : Fin e → K}
    (h : IsRel M H B d t c) (ht : t' ≤ t) (hc : ∀ i, c i ≠ 0 → d i ≤ t') : IsRel M H B d t' c := by
  obtain ⟨j, rfl⟩ : ∃ j, t = t' + j := ⟨t - t', by omega⟩
  refine ⟨hc, fun g hg k => ?_⟩
  have hcol : (B *ᵥ fun i => monomial (t' + j - d i) (c i)) =
      fun k => (B *ᵥ fun i => monomial (t' - d i) (c i)) k * X ^ j := by
    rw [← mulVec_mul_right]
    congr 1
    funext i
    rw [monomial_mul_X_pow]
    by_cases h0 : c i = 0
    · simp [h0, monomial_zero_right]
    · rw [show t' + j - d i = t' - d i + j by have := hc i h0; omega]
  have h2 := h.2 g hg k
  rw [hcol, smul_mul_right, mulVec_mul_right, deg_mul, hdeg, deg_X_pow] at h2
  exact withBot_lt_of_add_lt h2

/-- A relation scaled on the right by a nonzero constant is a relation with the same support. -/
theorem IsRel.scale (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ} {t : ℕ} {c : Fin e → K}
    (h : IsRel M H B d t c) {a : K} (ha : a ≠ 0) :
    IsRel M H B d t fun i => c i * (Multiplicative.ofAdd (t - d i) • a) := by
  refine ⟨fun i hi => h.1 i (left_ne_zero_of_mul hi), fun g hg k => ?_⟩
  have hcol : (B *ᵥ fun i => monomial (t - d i) (c i * (Multiplicative.ofAdd (t - d i) • a))) =
      fun k => (B *ᵥ fun i => monomial (t - d i) (c i)) k * C a := by
    rw [← mulVec_mul_right]
    congr 1
    funext i
    rw [monomial_mul_C, φ_iterate_apply]
  rw [hcol, smul_mul_right, mulVec_mul_right, deg_mul, hdeg,
    show deg (C a) = 0 by simpa using deg_monomial 0 ha, add_zero]
  exact h.2 g hg k

variable {Θ : Set (K ≃+* K)} (hΘ : ∀ θ ∈ Θ, ∀ (n : Multiplicative ℕ) (a : K), θ (n • a) = n • θ a)

/-- The entries of `B` are fixed by the coefficientwise map of every `θ ∈ Θ`. -/
def IsFixed (B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) : Prop :=
  ∀ θ (hθ : θ ∈ Θ), B.map (mapCoeff θ (hΘ θ hθ)) = B

/-- The normalization in (Σ): for `θ ∈ Θ` and `g ∈ H` there is `g' ∈ H` with
`θ Φ_g = Φ_{g'} θ` on columns. -/
def IsNormalized (M : G → Matrix (Fin e) (Fin e) (SkewPolynomial K)) (H : Submonoid G) : Prop :=
  ∀ θ (hθ : θ ∈ Θ), ∀ g ∈ H, ∃ g' ∈ H, ∀ v : Fin e → SkewPolynomial K,
    (fun i => mapCoeff θ (hΘ θ hθ) ((M g *ᵥ g • v) i)) = M g' *ᵥ g' • fun i => mapCoeff θ (hΘ θ hθ) (v i)

/-- For `θ ∈ Θ` and a frame fixed by `θ`, the image of a relation under `θ⁻¹` is a relation. -/
theorem IsRel.map_symm (hnorm : IsNormalized hΘ M H) {θ : K ≃+* K} (hθ : θ ∈ Θ)
    {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ} {t : ℕ} {c : Fin e → K}
    (hB : B.map (mapCoeff θ (hΘ θ hθ)) = B) (h : IsRel M H B d t c) :
    IsRel M H B d t fun i => θ.symm (c i) := by
  refine ⟨fun i hi => h.1 i fun h0 => hi (by simp [h0]), fun g hg k => ?_⟩
  have hBe : ∀ k j, mapCoeff θ (hΘ θ hθ) (B k j) = B k j := fun k j => congrFun (congrFun hB k) j
  have hv : (fun i => mapCoeff θ (hΘ θ hθ) ((B *ᵥ fun i => monomial (t - d i) (θ.symm (c i))) i)) =
      B *ᵥ fun i => monomial (t - d i) (c i) := by
    funext k
    simp only [mulVec, dotProduct, map_sum, map_mul, mapCoeff_monomial, RingEquiv.apply_symm_apply,
      hBe]
  obtain ⟨g', hg', hgg'⟩ := hnorm θ hθ g hg
  have h2 := congrFun (hgg' (B *ᵥ fun i => monomial (t - d i) (θ.symm (c i)))) k
  beta_reduce at h2
  rw [hv] at h2
  rw [← deg_mapCoeff (hΘ θ hθ), h2]
  exact h.2 g' hg' k

/-- **Descent of one relation.** A frame fixed by `Θ` that is not orthogonal has a relation with a
coefficient `1` at its top index whose coefficients are fixed by every `θ ∈ Θ`. -/
theorem exists_isRel_fixed (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    (hnorm : IsNormalized hΘ M H) {B : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {d : Fin e → ℕ}
    (hBf : IsFixed hΘ B) (hcol : ∀ k, OrbitDegLE M H (fun i => B i k) (d k))
    (hno : ¬IsOrthoFrame M H B d) :
    ∃ (c : Fin e → K) (i₀ : Fin e), c i₀ ≠ 0 ∧ IsRel M H B d (d i₀) c ∧
      ∀ θ ∈ Θ, ∀ i, θ (c i) = c i := by
  classical
  have hex : ∃ n, ∃ (t : ℕ) (c : Fin e → K), c ≠ 0 ∧ IsRel M H B d t c ∧
      (Finset.univ.filter fun i => c i ≠ 0).card = n := by
    obtain ⟨c, i₀, hi₀, hc⟩ := exists_isRel hdeg hcol hno
    exact ⟨_, d i₀, c, fun h0 => hi₀ (congrFun h0 i₀), hc, rfl⟩
  obtain ⟨t, c, hc0, hc, hcard⟩ := Nat.find_spec hex
  have hI : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra hI
    refine hc0 (funext fun i => ?_)
    by_contra hi
    exact hI ⟨i, by simpa using hi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ d hI
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax
  have hsm : ∀ n : ℕ, Multiplicative.ofAdd n • (c i₀)⁻¹ ≠ 0 := fun n h0 =>
    inv_ne_zero hi₀ (by rwa [← MulSemiringAction.toRingHom_apply, map_eq_zero] at h0)
  set c' : Fin e → K := fun i => c i * (Multiplicative.ofAdd (d i₀ - d i) • (c i₀)⁻¹)
  have hc' : IsRel M H B d (d i₀) c' :=
    (hc.lower hdeg (hc.1 i₀ hi₀) hmax).scale hdeg (inv_ne_zero hi₀)
  have hsupp : ∀ i, c' i = 0 ↔ c i = 0 := fun i => by simp only [c', mul_eq_zero, hsm, or_false]
  have hc'1 : c' i₀ = 1 := by
    simp only [c', Nat.sub_self, ofAdd_zero, one_smul, mul_inv_cancel₀ hi₀]
  refine ⟨c', i₀, by rw [hc'1]; exact one_ne_zero, hc', fun θ hθ i => ?_⟩
  have hδ := (hc'.map_symm hΘ hnorm hθ (hBf θ hθ)).sub hc'
  by_contra hne
  have hne' : θ.symm (c' i) ≠ c' i := fun h0 => hne (by rw [← h0, RingEquiv.apply_symm_apply]; exact h0.symm)
  have hmin := Nat.find_min' hex ⟨_, _, fun h0 => hne' (by simpa [sub_eq_zero] using congrFun h0 i), hδ, rfl⟩
  have hsub : (Finset.univ.filter fun j => ((fun i => θ.symm (c' i)) - c') j ≠ 0) ⊂
      Finset.univ.filter fun j => c j ≠ 0 := by
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hj ⊢
      intro h0
      apply hj
      rw [(hsupp j).2 h0, map_zero, sub_zero]
    · simp [hi₀]
    · simp [hc'1]
  have := Finset.card_lt_card hsub
  omega

/-- **The frame lemma over the fixed field.** Under (BD) on `H` and (Σ), one frame `B` with
inverse `B'`, both with coefficients in `K₀`, and weights `d ≤ D` make every reduction of `H`
weighted. -/
theorem exists_isWeighted_frame_of_fixed (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    (hM : ∀ g h, M (g * h) = M g * g • M h) (hM1 : M 1 = 1) {D : ℕ}
    (hBD : ∀ g ∈ H, ∀ i k, deg (M g i k) ≤ D) (K₀ : Set K)
    (hfix : ∀ a : K, (∀ θ ∈ Θ, θ a = a) → a ∈ K₀) (hnorm : IsNormalized hΘ M H) :
    ∃ (B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ),
      (∀ i j x, (B i j).coeff x ∈ K₀ ∧ (B' i j).coeff x ∈ K₀) ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ i, d i ≤ D) ∧ ∀ g ∈ H, IsWeighted deg d (B' * M g * g • B) := by
  have key : ∀ (N : ℕ) (B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ),
      ∑ i, d i = N → B * B' = 1 → B' * B = 1 → IsFixed hΘ B → IsFixed hΘ B' →
      (∀ k, OrbitDegLE M H (fun i => B i k) (d k)) →
      ∃ (B₀ B₀' : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d₀ : Fin e → ℕ), B₀ * B₀' = 1 ∧
        B₀' * B₀ = 1 ∧ IsFixed hΘ B₀ ∧ IsFixed hΘ B₀' ∧ (∀ i, d₀ i ≤ d i) ∧
        IsOrthoFrame M H B₀ d₀ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro B B' d hN hB hB' hBf hB'f hcol
      by_cases hF : IsOrthoFrame M H B d
      · exact ⟨B, B', d, hB, hB', hBf, hB'f, fun _ => le_rfl, hF⟩
      obtain ⟨c, i₀, hi₀, hc, hcθ⟩ := exists_isRel_fixed hΘ hdeg hnorm hBf hcol hF
      obtain ⟨U, W, h1, h2, h3, hpos, hσ⟩ := exists_step_of_isRel hM1 hB hB' hcol hi₀ hc
      have hUW : ∀ θ (hθ : θ ∈ Θ), U.map (mapCoeff θ (hΘ θ hθ)) = U ∧
          W.map (mapCoeff θ (hΘ θ hθ)) = W := fun θ hθ => by
        have := hσ (mapCoeff θ (hΘ θ hθ)) fun i n => by rw [mapCoeff_monomial, hcθ θ hθ i]
        exact ⟨Matrix.ext fun i k => (this i k).1, Matrix.ext fun i k => (this i k).2⟩
      obtain ⟨B₀, B₀', d₀, k1, k2, k3, k4, k5, k6⟩ := ih _ (hN ▸ sum_update_pred_lt d hpos)
        (B * U) (W * B') _ rfl h1 h2
        (fun θ hθ => by rw [Matrix.map_mul, hBf θ hθ, (hUW θ hθ).1])
        (fun θ hθ => by rw [Matrix.map_mul, hB'f θ hθ, (hUW θ hθ).2]) h3
      exact ⟨B₀, B₀', d₀, k1, k2, k3, k4, fun i => (k5 i).trans (update_pred_le d i₀ i), k6⟩
  have h1f : IsFixed hΘ (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) := fun θ hθ =>
    Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨B, B', d, h1, h2, hBf, hB'f, hd, hF⟩ := key _ 1 1 (fun _ => D) rfl (Matrix.one_mul 1)
    (Matrix.one_mul 1) h1f h1f fun k => by
      have : (fun i => (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) i k) = Pi.single k 1 := by
        funext i
        simp [one_apply, Pi.single_apply]
      rw [this]
      exact orbitDegLE_single hBD k
  have hcoef : ∀ A : Matrix (Fin e) (Fin e) (SkewPolynomial K), IsFixed hΘ A →
      ∀ i j x, (A i j).coeff x ∈ K₀ := fun A hA i j x => hfix _ fun θ hθ => by
    have := congrArg (fun A : Matrix (Fin e) (Fin e) (SkewPolynomial K) => (A i j).coeff x) (hA θ hθ)
    simpa [coeff_mapCoeff] using this
  exact ⟨B, B', d, fun i j x => ⟨hcoef B hBf i j x, hcoef B' hB'f i j x⟩, h1, h2, hd,
    fun g hg => hF.isWeighted hM h1 hg⟩

end Singularity.Charts.BoundaryFrame
