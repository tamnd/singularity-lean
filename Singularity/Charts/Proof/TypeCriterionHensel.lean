/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselWindow

/-!
# Criterion R inside the henselization: the formal core

Item SC-R-h of the plan for Statement C (Volume 10, Section 21.3) extends Criterion R (`Singularity/Charts/Proof/TypeCriterion.lean`) from `L = F(x)` to a finite extension `L₁ = L(α)` of `L` inside `L^h`, with the extension `Q₁` of the push from Lemma HW' (`Singularity/Charts/Proof/HenselWindow.lean`). For `g` with `|Q(g f)| = |Q(f)|` on `L` one wants `|Q₁(g f)| = |Q₁(f)|` on `L₁`.

This file proves the formal core of that step. The two valuations `|Q₁(·)|` and `|Q₁(g ·)|` on `L₁` agree on `L`. They agree on `L₁` as soon as one sequence in `L` tends to `α` for both of them, since every element of `L₁` is a polynomial in `α` over `L` and evaluation is continuous. The core says nothing about `g` or `Q₁`, so it is stated for two ring maps `φ, ψ : R → Ω`.

The remaining step, that the Newton construction of `Q₁` gives such a sequence, needs `g` to be an isometry of `Ω` and is not proved here.

SC-ext bypasses that step. By Criterion R, `σ = Q ∘ g ∘ Q⁻¹` is isometric on `Q(L)`, and an isometric isomorphism of subfields of `Ω` extends uniquely to an isometric isomorphism of their henselizations. The extension is the continuous one: it sends `f` to the limit of `σ(c)` for `c` tending to `f`, which exists since `Ω` is complete, and a root of a separable polynomial `p` goes to a root of `p^σ`.

## Main results

* `Singularity.Charts.exists_absVal_eval_sub_lt`: evaluation of a polynomial over `Ω` is continuous.
* `Singularity.Charts.map_aeval_eq_eval_map`: a ring map `χ : R → Ω` sends `p(α)` to `p^χ(χ(α))`.
* `Singularity.Charts.absVal_eq_of_approx`: the formal core. Let `R` be generated over `A` by `α`, and let `φ, ψ : R → Ω` be ring maps with `|φ(a)| = |ψ(a)|` for `a ∈ A`. If for every `ε > 0` some `a ∈ A` satisfies both `|φ(a) - φ(α)| < ε` and `|ψ(a) - ψ(α)| < ε`, then `|φ(y)| = |ψ(y)|` for every `y ∈ R`. `Singularity.Charts.absVal_eq_of_approx_of_pos` is the half where `|φ(y)| > 0`.
* `Singularity.Charts.IsLimitImage`: `y` is a limit of `φ : M → Ω` at `f`. For isometric `φ` it exists on the closure of `M` (`Singularity.Charts.exists_isLimitImage`), is unique (`Singularity.Charts.IsLimitImage.eq`), keeps absolute values, sums, products and polynomials, and keeps separability (`Singularity.Charts.IsLimitImage.isSeparable_right`).
* `Singularity.Charts.existsUnique_isometric_henselization`: SC-ext. An isometric `σ : M ≃ M'` extends uniquely to an isometric `τ : M^h ≃ M'^h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open NNReal Polynomial

namespace Singularity.Charts

section Formal

variable {κ : Type*} [Field κ]

/-- Evaluation of a polynomial over `Ω` is continuous: for `A > 0` there is `ε > 0` with `|P(u') - P(u)| < A` whenever `|u' - u| < ε`. -/
theorem exists_absVal_eval_sub_lt (P : (HahnSeries ℝ κ)[X]) (u : HahnSeries ℝ κ) {A : ℝ≥0}
    (hA : 0 < A) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ u', absVal (u' - u) < ε →
      absVal (P.eval u' - P.eval u) < A := by
  obtain ⟨K, hK⟩ := exists_absVal_coeff_le (taylor u P)
  refine ⟨min 1 (A / (K + 1)), lt_min one_pos (div_pos hA (add_pos_of_nonneg_of_pos zero_le one_pos)),
    fun u' hu' => ?_⟩
  have h1 : absVal (u' - u) ≤ 1 := (hu'.trans_le (min_le_left _ _)).le
  have h := absVal_eval_sub_coeff_zero_le hK h1
  rw [taylor_eval, sub_add_cancel, taylor_coeff_zero] at h
  refine h.trans_lt ?_
  calc K * absVal (u' - u) ≤ K * (A / (K + 1)) :=
        mul_le_mul_right (hu'.le.trans (min_le_right _ _)) K
    _ < A := by
        rw [mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos zero_le one_pos), mul_comm K A]
        exact mul_lt_mul_of_pos_left (lt_add_one K) hA

/-- A ring map `χ : R → Ω` sends `p(α)` to `p^χ(χ(α))`. -/
theorem map_aeval_eq_eval_map {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (χ : R →+* HahnSeries ℝ κ) (r : R) (p : A[X]) :
    χ (aeval r p) = (p.map (χ.comp (algebraMap A R))).eval (χ r) := by
  rw [aeval_def, hom_eval₂, eval_map]

/-- One half of `absVal_eq_of_approx`: if `|φ(y)| > 0` then `|ψ(y)| = |φ(y)|`. -/
theorem absVal_eq_of_approx_of_pos {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {α : R}
    (φ ψ : R →+* HahnSeries ℝ κ)
    (hA : ∀ a : A, absVal (φ (algebraMap A R a)) = absVal (ψ (algebraMap A R a)))
    (happrox : ∀ ε : ℝ≥0, 0 < ε → ∃ a : A, absVal (φ (algebraMap A R a) - φ α) < ε ∧
      absVal (ψ (algebraMap A R a) - ψ α) < ε) (p : A[X]) (hp : 0 < absVal (φ (aeval α p))) :
    absVal (ψ (aeval α p)) = absVal (φ (aeval α p)) := by
  rw [map_aeval_eq_eval_map] at hp ⊢
  rw [map_aeval_eq_eval_map]
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_absVal_eval_sub_lt _ (φ α) hp
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_absVal_eval_sub_lt (p.map (ψ.comp (algebraMap A R))) (ψ α) hp
  obtain ⟨a, ha₁, ha₂⟩ := happrox (min ε₁ ε₂) (lt_min hε₁ hε₂)
  have e₁ := Valuation.map_eq_of_sub_lt absVal (h₁ _ (ha₁.trans_le (min_le_left _ _)))
  have hval := hA (aeval a p)
  rw [← aeval_algebraMap_apply, map_aeval_eq_eval_map, map_aeval_eq_eval_map] at hval
  have h₃ := h₂ _ (ha₂.trans_le (min_le_right _ _))
  rw [← e₁, hval, Valuation.map_sub_swap] at h₃
  rw [Valuation.map_eq_of_sub_lt absVal h₃, ← hval, e₁]

/-- **The formal core of SC-R-h.** Let `R` be generated over `A` by `α`, and `φ, ψ : R → Ω` ring maps with `|φ(a)| = |ψ(a)|` on `A`. If for every `ε > 0` some `a ∈ A` satisfies `|φ(a) - φ(α)| < ε` and `|ψ(a) - ψ(α)| < ε`, then `|φ(y)| = |ψ(y)|` for every `y ∈ R`. -/
theorem absVal_eq_of_approx {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {α : R}
    (hα : ∀ y : R, ∃ p : A[X], y = aeval α p) (φ ψ : R →+* HahnSeries ℝ κ)
    (hA : ∀ a : A, absVal (φ (algebraMap A R a)) = absVal (ψ (algebraMap A R a)))
    (happrox : ∀ ε : ℝ≥0, 0 < ε → ∃ a : A, absVal (φ (algebraMap A R a) - φ α) < ε ∧
      absVal (ψ (algebraMap A R a) - ψ α) < ε) (y : R) :
    absVal (φ y) = absVal (ψ y) := by
  obtain ⟨p, rfl⟩ := hα y
  rcases (zero_le : 0 ≤ absVal (φ (aeval α p))).eq_or_lt with h | h
  · rcases (zero_le : 0 ≤ absVal (ψ (aeval α p))).eq_or_lt with h' | h'
    · rw [← h, ← h']
    · exact absVal_eq_of_approx_of_pos ψ φ (fun a => (hA a).symm)
        (fun ε hε => (happrox ε hε).imp fun _ h => h.symm) p h'
  · exact (absVal_eq_of_approx_of_pos φ ψ hA happrox p h).symm

end Formal

section Extension

universe u

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {M : IntermediateField k (HahnSeries ℝ κ)}

/-- `y ∈ Ω` is a limit of the ring map `φ : M → Ω` at `f ∈ Ω`: for every `ε > 0` some `c ∈ M` has `|f - c| < ε` and `|y - φ(c)| < ε`. For an isometric `φ` and `f` in the closure of `M` such a `y` exists and is unique (`Charts.exists_isLimitImage`, `Charts.IsLimitImage.eq`), and it is the value at `f` of the continuous extension of `φ`. -/
abbrev IsLimitImage (φ : M →+* HahnSeries ℝ κ) (f y : HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ c : M, absVal (f - (c : HahnSeries ℝ κ)) < ε ∧ absVal (y - φ c) < ε

/-- An element `c ∈ M` has the limit `φ(c)`. -/
theorem isLimitImage_coe (φ : M →+* HahnSeries ℝ κ) (c : M) : IsLimitImage φ c (φ c) :=
  fun ε hε => ⟨c, by rwa [sub_self, map_zero], by rwa [sub_self, map_zero]⟩

/-- The limit at `0` is `0`. -/
theorem isLimitImage_zero (φ : M →+* HahnSeries ℝ κ) : IsLimitImage φ 0 0 :=
  fun ε hε => ⟨0, by simpa using hε, by simpa using hε⟩

/-- The limit of an isometric `φ` is unique. -/
theorem IsLimitImage.eq {φ : M →+* HahnSeries ℝ κ}
    (hφ : ∀ c : M, absVal (φ c) = absVal (c : HahnSeries ℝ κ)) {f y y' : HahnSeries ℝ κ}
    (h : IsLimitImage φ f y) (h' : IsLimitImage φ f y') : y = y' := by
  by_contra hne
  have hpos : 0 < absVal (y - y') :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 (sub_ne_zero.2 hne))
  obtain ⟨c, hc, hy⟩ := h _ hpos
  obtain ⟨c', hc', hy'⟩ := h' _ hpos
  have hcc : absVal (φ c - φ c') < absVal (y - y') := by
    rw [← map_sub, hφ, AddSubgroupClass.coe_sub,
      ← sub_sub_sub_cancel_left (c' : HahnSeries ℝ κ) c f]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hc' hc)
  have hy'' : absVal (φ c' - y') < absVal (y - y') := by rwa [Valuation.map_sub_swap]
  have key : y - y' = (y - φ c) + ((φ c - φ c') + (φ c' - y')) := by ring
  refine lt_irrefl (absVal (y - y')) ?_
  conv_lhs => rw [key]
  exact (absVal.map_add _ _).trans_lt
    (max_lt hy ((absVal.map_add _ _).trans_lt (max_lt hcc hy'')))

/-- An isometric `φ` keeps the absolute value in the limit: `|y| = |f|`. -/
theorem IsLimitImage.absVal_eq {φ : M →+* HahnSeries ℝ κ}
    (hφ : ∀ c : M, absVal (φ c) = absVal (c : HahnSeries ℝ κ)) {f y : HahnSeries ℝ κ}
    (h : IsLimitImage φ f y) : absVal y = absVal f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [h.eq hφ (isLimitImage_zero φ)]
  have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hf0)
  obtain ⟨c, hc, hy⟩ := h _ hpos
  have hcf : absVal (c : HahnSeries ℝ κ) = absVal f :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hyc : absVal y = absVal (φ c) :=
    Valuation.map_eq_of_sub_lt _ (by rw [hφ, hcf]; exact hy)
  rw [hyc, hφ, hcf]

/-- **The continuous extension.** An isometric `φ : M → Ω` has a limit at every point of the closure of `M`, by the completeness of `Ω` (`Charts.exists_limit_absVal`). -/
theorem exists_isLimitImage {φ : M →+* HahnSeries ℝ κ}
    (hφ : ∀ c : M, absVal (φ c) = absVal (c : HahnSeries ℝ κ)) {f : HahnSeries ℝ κ}
    (hf : f ∈ limitClosure M) : ∃ y, IsLimitImage φ f y := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < 1 / (n + 1) := fun n => one_div_pos.2 n.cast_add_one_pos
  choose c hcM hc using fun n : ℕ => mem_limitClosure.1 hf _ (hpos n)
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → absVal (f - c i) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun i hi => (hc i).trans_le ?_⟩
    have hNi : (N : ℝ≥0) + 1 ≤ (i : ℝ≥0) + 1 := by gcongr
    exact (one_div_le_one_div_of_le N.cast_add_one_pos hNi).trans hN.le
  have hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      absVal (φ ⟨c i, hcM i⟩ - φ ⟨c j, hcM j⟩) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨N, fun i j hi hj => ?_⟩
    have hsub : ((⟨c i, hcM i⟩ - ⟨c j, hcM j⟩ : M) : HahnSeries ℝ κ) = (f - c j) - (f - c i) := by
      rw [AddSubgroupClass.coe_sub]
      exact (sub_sub_sub_cancel_left _ _ _).symm
    rw [← map_sub, hφ, hsub]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hN j hj) (hN i hi))
  obtain ⟨y, hy⟩ := exists_limit_absVal _ hcauchy
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N₁, h₁⟩ := hy ε hε
  obtain ⟨N₂, h₂⟩ := hsmall ε hε
  refine ⟨⟨c (max N₁ N₂), hcM _⟩, h₂ _ (le_max_right _ _), ?_⟩
  rw [Valuation.map_sub_swap]
  exact h₁ _ (le_max_left _ _)

/-- The limit of a sum is the sum of the limits. -/
theorem IsLimitImage.add {φ : M →+* HahnSeries ℝ κ} {f g y z : HahnSeries ℝ κ}
    (h : IsLimitImage φ f y) (h' : IsLimitImage φ g z) : IsLimitImage φ (f + g) (y + z) :=
  fun ε hε => by
    obtain ⟨c, hc, hy⟩ := h ε hε
    obtain ⟨d, hd, hz⟩ := h' ε hε
    refine ⟨c + d, ?_, ?_⟩
    · rw [AddMemClass.coe_add, add_sub_add_comm]
      exact (absVal.map_add _ _).trans_lt (max_lt hc hd)
    · rw [map_add, add_sub_add_comm]
      exact (absVal.map_add _ _).trans_lt (max_lt hy hz)

/-- The estimate behind the continuity of the product: `|ab - uv| < ε` when `|a|, |v| ≤ A` and `|b - v|, |a - u| < ε / A`. -/
theorem absVal_mul_sub_mul_lt {a b u v : HahnSeries ℝ κ} {A ε : ℝ≥0} (hA : 0 < A)
    (ha : absVal a ≤ A) (hv : absVal v ≤ A) (hbv : absVal (b - v) < ε / A)
    (hau : absVal (a - u) < ε / A) : absVal (a * b - u * v) < ε := by
  have hεA : ε / A * A = ε := div_mul_cancel₀ ε hA.ne'
  rw [show a * b - u * v = a * (b - v) + (a - u) * v by ring]
  refine (absVal.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · calc absVal a * absVal (b - v) ≤ A * absVal (b - v) := mul_le_mul_of_nonneg_right ha zero_le
      _ < A * (ε / A) := mul_lt_mul_of_pos_left hbv hA
      _ = ε := by rw [mul_comm, hεA]
  · calc absVal (a - u) * absVal v ≤ absVal (a - u) * A := mul_le_mul_of_nonneg_left hv zero_le
      _ < ε / A * A := mul_lt_mul_of_pos_right hau hA
      _ = ε := hεA

/-- For an isometric `φ` the limit of a product is the product of the limits. -/
theorem IsLimitImage.mul {φ : M →+* HahnSeries ℝ κ}
    (hφ : ∀ c : M, absVal (φ c) = absVal (c : HahnSeries ℝ κ)) {f g y z : HahnSeries ℝ κ}
    (h : IsLimitImage φ f y) (h' : IsLimitImage φ g z) : IsLimitImage φ (f * g) (y * z) :=
  fun ε hε => by
    set A : ℝ≥0 := max (max (absVal f) (absVal g)) 1
    have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hδ : 0 < min 1 (ε / A) := lt_min one_pos (div_pos hε hA)
    obtain ⟨c, hc, hy⟩ := h _ hδ
    obtain ⟨d, hd, hz⟩ := h' _ hδ
    have hfA : absVal f ≤ A := (le_max_left _ _).trans (le_max_left _ _)
    have hyA : absVal y ≤ A := (h.absVal_eq hφ).trans_le hfA
    have hdA : absVal (d : HahnSeries ℝ κ) ≤ A := by
      have : absVal (d : HahnSeries ℝ κ) ≤ max (absVal g) (absVal (g - (d : HahnSeries ℝ κ))) := by
        simpa using absVal.map_sub g (g - (d : HahnSeries ℝ κ))
      exact this.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((lt_min_iff.1 hd).1.le.trans (le_max_right _ _)))
    refine ⟨c * d, ?_, ?_⟩
    · rw [MulMemClass.coe_mul]
      exact absVal_mul_sub_mul_lt hA hfA hdA (lt_min_iff.1 hd).2 (lt_min_iff.1 hc).2
    · rw [map_mul]
      exact absVal_mul_sub_mul_lt hA hyA ((hφ d).trans_le hdA) (lt_min_iff.1 hz).2
        (lt_min_iff.1 hy).2

/-- For an isometric `φ`, the limit at `p(f)` is `p^φ(y)` for a polynomial `p` over `M`. -/
theorem IsLimitImage.aeval {φ : M →+* HahnSeries ℝ κ}
    (hφ : ∀ c : M, absVal (φ c) = absVal (c : HahnSeries ℝ κ)) {f y : HahnSeries ℝ κ}
    (h : IsLimitImage φ f y) (p : M[X]) : IsLimitImage φ (aeval f p) ((p.map φ).eval y) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · simpa using isLimitImage_coe φ a
  · simpa using hp.add hq
  · simpa [pow_succ, ← mul_assoc] using ih.mul hφ h

variable {M' : IntermediateField k (HahnSeries ℝ κ)}

/-- The limit of `M → M' ⊆ Ω` lies in the closure of `M'`. -/
theorem IsLimitImage.mem_limitClosure_right {σ : M →+* M'} {f y : HahnSeries ℝ κ}
    (h : IsLimitImage ((algebraMap M' (HahnSeries ℝ κ)).comp σ) f y) : y ∈ limitClosure M' :=
  fun ε hε => by
    obtain ⟨c, -, hy⟩ := h ε hε
    exact ⟨σ c, (σ c).2, hy⟩

/-- **Separability is kept.** Let `σ : M → M'` be a ring map with `σ : M → Ω` isometric. If `f` is separable over `M` with limit `y`, then `y` is separable over `M'`: it is a root of `p^σ`, where `p` is the minimal polynomial of `f`. -/
theorem IsLimitImage.isSeparable_right {σ : M →+* M'}
    (hσ : ∀ c : M, absVal ((σ c : M') : HahnSeries ℝ κ) = absVal (c : HahnSeries ℝ κ))
    {f y : HahnSeries ℝ κ} (h : IsLimitImage ((algebraMap M' (HahnSeries ℝ κ)).comp σ) f y)
    (hf : IsSeparable M f) : IsSeparable M' y := by
  have h0 := h.aeval hσ (minpoly M f)
  rw [minpoly.aeval] at h0
  have hroot := h0.eq hσ (isLimitImage_zero _)
  rw [← Polynomial.map_map, eval_map_algebraMap] at hroot
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := σ) hf)
    (minpoly.dvd M' y hroot)

/-- The limits of `σ : M ≃ M'` and of `σ⁻¹` are inverse to each other. -/
theorem IsLimitImage.symm (σ : M ≃ₐ[k] M') {f y : HahnSeries ℝ κ}
    (h : IsLimitImage ((algebraMap M' (HahnSeries ℝ κ)).comp (σ : M →+* M')) f y) :
    IsLimitImage ((algebraMap M (HahnSeries ℝ κ)).comp (σ.symm : M' →+* M)) y f := fun ε hε => by
  obtain ⟨c, hc, hy⟩ := h ε hε
  refine ⟨σ c, hy, ?_⟩
  change absVal (f - ((σ.symm (σ c) : M) : HahnSeries ℝ κ)) < ε
  rwa [σ.symm_apply_apply]

/-- **SC-ext.** An isometric isomorphism `σ : M ≃ M'` of subfields of `Ω` extends uniquely to an isometric isomorphism `τ : M^h ≃ M'^h` of their henselizations. The extension sends `f` to the limit of `σ(c)` for `c ∈ M` tending to `f` (`Charts.exists_isLimitImage`), which is separable over `M'` (`Charts.IsLimitImage.isSeparable_right`). An isometric `τ` is continuous and `M` is dense in `M^h`, which gives the uniqueness. -/
theorem existsUnique_isometric_henselization (σ : M ≃ₐ[k] M')
    (hσ : ∀ f : M, absVal (σ f : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ)) :
    ∃! τ : henselizationField M ≃ₐ[k] henselizationField M',
      (∀ f : M, (τ ⟨f, le_henselizationField M f.2⟩ : HahnSeries ℝ κ) = σ f) ∧
        ∀ f : henselizationField M, absVal (τ f : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ) := by
  have hφ : ∀ c : M, absVal (((algebraMap M' (HahnSeries ℝ κ)).comp (σ : M →+* M')) c) =
      absVal (c : HahnSeries ℝ κ) := hσ
  have hψ : ∀ c : M', absVal (((algebraMap M (HahnSeries ℝ κ)).comp (σ.symm : M' →+* M)) c) =
      absVal (c : HahnSeries ℝ κ) := fun c => by
    have := hσ (σ.symm c)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  choose F hF using fun f : henselizationField M =>
    exists_isLimitImage hφ (mem_henselizationField.1 f.2).2
  choose G hG using fun f : henselizationField M' =>
    exists_isLimitImage hψ (mem_henselizationField.1 f.2).2
  have hFmem : ∀ f, F f ∈ henselizationField M' := fun f => mem_henselizationField.2
    ⟨(hF f).isSeparable_right hφ (mem_henselizationField.1 f.2).1, (hF f).mem_limitClosure_right⟩
  have hGmem : ∀ f, G f ∈ henselizationField M := fun f => mem_henselizationField.2
    ⟨(hG f).isSeparable_right hψ (mem_henselizationField.1 f.2).1, (hG f).mem_limitClosure_right⟩
  have halg : ∀ r : k, F (algebraMap k (henselizationField M) r) = algebraMap k _ r := fun r => by
    have h1 := isLimitImage_coe ((algebraMap M' (HahnSeries ℝ κ)).comp (σ : M →+* M'))
      (algebraMap k M r)
    have h2 : ((algebraMap M' (HahnSeries ℝ κ)).comp (σ : M →+* M')) (algebraMap k M r) =
        algebraMap k (HahnSeries ℝ κ) r := by
      change ((σ (algebraMap k M r) : M') : HahnSeries ℝ κ) = _
      rw [σ.commutes]
      rfl
    rw [h2] at h1
    exact (hF (algebraMap k _ r)).eq hφ h1
  let τ : henselizationField M ≃ₐ[k] henselizationField M' :=
    { toFun := fun f => ⟨F f, hFmem f⟩
      invFun := fun f => ⟨G f, hGmem f⟩
      left_inv := fun f => Subtype.ext ((hG ⟨F f, hFmem f⟩).eq hψ ((hF f).symm σ))
      right_inv := fun f => Subtype.ext <| by
        have h1 := (hG f).symm σ.symm
        rw [AlgEquiv.symm_symm] at h1
        exact (hF ⟨G f, hGmem f⟩).eq hφ h1
      map_mul' := fun f g => Subtype.ext ((hF (f * g)).eq hφ ((hF f).mul hφ (hF g)))
      map_add' := fun f g => Subtype.ext ((hF (f + g)).eq hφ ((hF f).add (hF g)))
      commutes' := fun r => Subtype.ext (halg r) }
  refine ⟨τ, ⟨fun f => (hF ⟨f, le_henselizationField M f.2⟩).eq hφ (isLimitImage_coe _ f),
    fun f => (hF f).absVal_eq hφ⟩, fun τ' ⟨hext, hiso⟩ => AlgEquiv.ext fun f => Subtype.ext ?_⟩
  have hlim : IsLimitImage ((algebraMap M' (HahnSeries ℝ κ)).comp (σ : M →+* M')) f (τ' f) := by
    intro ε hε
    obtain ⟨c, hcM, hc⟩ := mem_limitClosure.1 (mem_henselizationField.1 f.2).2 ε hε
    refine ⟨⟨c, hcM⟩, hc, ?_⟩
    change absVal ((τ' f : HahnSeries ℝ κ) - ((σ ⟨c, hcM⟩ : M') : HahnSeries ℝ κ)) < ε
    rw [← hext ⟨c, hcM⟩, ← AddSubgroupClass.coe_sub, ← map_sub, hiso, AddSubgroupClass.coe_sub]
    exact hc
  exact ((hF f).eq hφ hlim).symm

end Extension

end Singularity.Charts
