/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Singularity.Flows.Proof.Large.Gauss

/-!
# Close embeddings of simple extensions

For the homogeneity of a large valued field `P` (item F26-3 of the plan for the proof of Statement F), this file extends an embedding `τ : F → P` of a field over which `P` is an algebra, close to the inclusion in the sense that `v (τ a - a) < v a` for every `a ≠ 0`, to a simple extension `F(x)`. The image `x'` of `x` must be close to `x`, and the polynomials over `F` must satisfy a Gauss formula at `x`, possibly after a reduction modulo a polynomial that vanishes at `x` and whose image under `τ` vanishes at `x'`.

## Main results

* `Singularity.LargeField.valuation_div_sub_div_lt`: quotients of close elements are close.
* `Singularity.LargeField.valuation_pow_sub_pow_lt`: powers of close elements are close.
* `Singularity.LargeField.exists_extend_simple`: the extension of `τ` to `F(x)` with `x ↦ x'` when `G^τ(x')` is close to `G(x)` for every polynomial `G` over `F` with `G(x) ≠ 0`, and vanishes when `G(x)` does.
* `Singularity.LargeField.eval₂_close_of_gauss`: `G^τ(x')` is close to `G(x)` when `G(x)` has the absolute value given by the Gauss formula.
* `Singularity.LargeField.exists_extend_of_gauss`: the two together.
* `Singularity.LargeField.valuation_aeval_eq_sup_of_res`: the Gauss formula at an element of absolute value `1` whose residue is a root of no nonzero polynomial of degree less than `N` over the residues of `F`, for polynomials of degree less than `N`.
* `Singularity.LargeField.valuation_aeval_eq_sup_of_pow`: the Gauss formula at an element `x` such that no `v(x)^i` with `0 < i < N` is a value of `F`, for polynomials of degree less than `N`.
* `Singularity.LargeField.exists_root_sub_lt_one`: in an algebraically closed valued field, a monic polynomial with coefficients of absolute value at most `1` that is small at `y` has a root close to `y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

/-- **Quotients of close elements are close.** If `v (a' - a) < v a` and `v (b' - b) < v b`, then `v (a' / b' - a / b) < v (a / b)`. -/
theorem valuation_div_sub_div_lt {a a' b b' : P} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : v (a' - a) < v a) (hb' : v (b' - b) < v b) : v (a' / b' - a / b) < v (a / b) := by
  have hvb : v b' = v b := v.map_eq_of_sub_lt hb'
  have hpa : 0 < v a := (Valuation.pos_iff v).2 ha
  have hpb : 0 < v b := (Valuation.pos_iff v).2 hb
  have hb0 : b' ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hvb]; exact hpb.ne')
  have hnum : v ((a' - a) * b - a * (b' - b)) < v a * v b := by
    refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right ha' hpb
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left hb' hpa
  rw [div_sub_div _ _ hb0 hb, show a' * b - b' * a = (a' - a) * b - a * (b' - b) by ring,
    map_div₀, map_div₀, map_mul, hvb, div_lt_div_iff₀ (mul_pos hpb hpb) hpb, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hnum hpb

/-- **Powers of close elements are close.** If `v (x' - x) < v x`, then `v (x'^i - x^i) < v(x)^i`. -/
theorem valuation_pow_sub_pow_lt {x x' : P} (h : v (x' - x) < v x) (i : ℕ) :
    v (x' ^ i - x ^ i) < v x ^ i := by
  have hpx : 0 < v x := lt_of_le_of_lt zero_le h
  have hx' : v x' = v x := v.map_eq_of_sub_lt h
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show x' ^ (i + 1) - x ^ (i + 1) = x' * (x' ^ i - x ^ i) + (x' - x) * x ^ i by ring,
      pow_succ']
    refine v.map_add_lt ?_ ?_
    · rw [map_mul, hx']
      exact mul_lt_mul_of_pos_left ih hpx
    · rw [map_mul, map_pow]
      exact mul_lt_mul_of_pos_right h (pow_pos hpx i)

/-- **Close extensions to a simple extension.** Let `τ : F → P` be a map of fields, where `P` is an `F`-algebra, and `x, x' ∈ P`. Suppose that `G^τ(x') = 0` whenever `G(x) = 0`, and `v (G^τ(x') - G(x)) < v (G(x))` whenever `G(x) ≠ 0`, for the polynomials `G` over `F`. Then `τ` extends to a map `F(x) → P` that sends `x` to `x'` and moves every nonzero element by less than its absolute value: the map `G(x) / H(x) ↦ G^τ(x') / H^τ(x')`. -/
theorem exists_extend_simple {F : Type*} [Field F] [Algebra F P] (τ : F →+* P) {x x' : P}
    (h0 : ∀ g : F[X], aeval x g = 0 → g.eval₂ τ x' = 0)
    (h1 : ∀ g : F[X], aeval x g ≠ 0 → v (g.eval₂ τ x' - aeval x g) < v (aeval x g)) :
    ∃ τ' : IntermediateField.adjoin F {x} →+* P,
      (∀ z : IntermediateField.adjoin F {x}, (z : P) ≠ 0 → v (τ' z - z) < v (z : P)) ∧
      (∀ f : F, τ' (algebraMap F _ f) = τ f) ∧
      τ' ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ = x' := by
  set ψ : F[X] →+* P := eval₂RingHom τ x'
  have hψ : ∀ g, ψ g = g.eval₂ τ x' := fun g => rfl
  have hψ0 : ∀ g, aeval x g = 0 ↔ ψ g = 0 := fun g => ⟨h0 g, fun h => by_contra fun hg => by
    have h2 := h1 g hg
    rw [← hψ, h, zero_sub, Valuation.map_neg] at h2
    exact lt_irrefl _ h2⟩
  have hz : ∀ {a b : F[X]}, aeval x a / aeval x b = 0 → ψ a / ψ b = 0 := fun h => by
    rcases div_eq_zero_iff.1 h with h | h <;> simp [(hψ0 _).1 h]
  have hdiv : ∀ {a b c d : F[X]}, aeval x a / aeval x b = aeval x c / aeval x d →
      ψ a / ψ b = ψ c / ψ d := by
    intro a b c d h
    by_cases h' : aeval x a / aeval x b = 0
    · rw [hz h', hz (h.symm.trans h')]
    have h'' : aeval x c / aeval x d ≠ 0 := by rwa [← h]
    obtain ⟨-, hb⟩ := div_ne_zero_iff.1 h'
    obtain ⟨-, hd⟩ := div_ne_zero_iff.1 h''
    rw [div_eq_div_iff hb hd] at h
    have h2 := (hψ0 (a * d - c * b)).1 (by rw [map_sub, map_mul, map_mul, h, sub_self])
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h2
    rw [div_eq_div_iff (mt (hψ0 b).2 hb) (mt (hψ0 d).2 hd), h2]
  set A := IntermediateField.adjoin F {x}
  have hrep : ∀ z : A, ∃ r s : F[X], (z : P) = aeval x r / aeval x s := fun z =>
    (IntermediateField.mem_adjoin_simple_iff F (z : P)).1 z.2
  choose r s hrs using hrep
  have spec : ∀ (z : A) {a b : F[X]}, (z : P) = aeval x a / aeval x b →
      ψ (r z) / ψ (s z) = ψ a / ψ b := fun z _ _ h => hdiv ((hrs z).symm.trans h)
  have hne : ∀ {g : F[X]}, aeval x g ≠ 0 → ψ g ≠ 0 := fun hg => mt (hψ0 _).2 hg
  let τ' : A →+* P :=
    { toFun := fun z => ψ (r z) / ψ (s z)
      map_one' := (spec 1 (a := 1) (b := 1) (by simp)).trans (by simp)
      map_mul' := fun z w => by
        show ψ (r (z * w)) / ψ (s (z * w)) = ψ (r z) / ψ (s z) * (ψ (r w) / ψ (s w))
        rw [spec (z * w) (a := r z * r w) (b := s z * s w)
          (by rw [IntermediateField.coe_mul, hrs z, hrs w, map_mul, map_mul, div_mul_div_comm]),
          map_mul, map_mul, div_mul_div_comm]
      map_zero' := (spec 0 (a := 0) (b := 1) (by simp)).trans (by simp)
      map_add' := fun z w => by
        show ψ (r (z + w)) / ψ (s (z + w)) = ψ (r z) / ψ (s z) + ψ (r w) / ψ (s w)
        by_cases hz0 : aeval x (s z) = 0
        · have hz' : (z : P) = 0 := by rw [hrs z, hz0, div_zero]
          rw [spec (z + w) (a := r w) (b := s w)
            (by rw [IntermediateField.coe_add, hz', zero_add, hrs w]), (hψ0 _).1 hz0, div_zero,
            zero_add]
        by_cases hw0 : aeval x (s w) = 0
        · have hw' : (w : P) = 0 := by rw [hrs w, hw0, div_zero]
          rw [spec (z + w) (a := r z) (b := s z)
            (by rw [IntermediateField.coe_add, hw', add_zero, hrs z]), (hψ0 _).1 hw0, div_zero,
            add_zero]
        rw [spec (z + w) (a := r z * s w + s z * r w) (b := s z * s w)
          (by rw [IntermediateField.coe_add, hrs z, hrs w, div_add_div _ _ hz0 hw0]
              simp only [map_add, map_mul]),
          div_add_div _ _ (hne hz0) (hne hw0)]
        simp only [map_add, map_mul] }
  refine ⟨τ', fun z hz => ?_, fun f => ?_, ?_⟩
  · have hz' : aeval x (r z) / aeval x (s z) ≠ 0 := by rwa [← hrs z]
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 hz'
    have h2 := valuation_div_sub_div_lt ha hb (h1 _ ha) (h1 _ hb)
    rw [← hrs z] at h2
    exact h2
  · exact (spec _ (a := C f) (b := 1) (by rw [aeval_C, map_one, div_one]; rfl)).trans
      (by rw [map_one, div_one, hψ, eval₂_C])
  · exact (spec _ (a := X) (b := 1) (by rw [aeval_X, map_one, div_one])).trans
      (by rw [map_one, div_one, hψ, eval₂_X])

/-- **Close values from the Gauss formula.** Let `τ : F → P` move every nonzero element of `F` by less than its absolute value, and let `v (x' - x) < v x`. If a polynomial `G` over `F` satisfies the Gauss formula `v (G(x)) = max_i v (G_i) v(x)^i`, then `G^τ(x') = 0` when `G(x) = 0`, and `v (G^τ(x') - G(x)) < v (G(x))` otherwise: each term `τ(G_i) x'^i - G_i x^i` is smaller than `v (G_i) v(x)^i`. -/
theorem eval₂_close_of_gauss {F : Type*} [Field F] [Algebra F P] (τ : F →+* P)
    (hτ : ∀ a : F, a ≠ 0 → v (τ a - algebraMap F P a) < v (algebraMap F P a)) {x x' : P}
    (hx : v (x' - x) < v x) {r : F[X]}
    (hr : v (aeval x r) = r.support.sup fun i => v (algebraMap F P (r.coeff i)) * v x ^ i) :
    (aeval x r = 0 → r.eval₂ τ x' = 0) ∧
      (aeval x r ≠ 0 → v (r.eval₂ τ x' - aeval x r) < v (aeval x r)) := by
  have hpx : 0 < v x := lt_of_le_of_lt zero_le hx
  have hx' : v x' = v x := v.map_eq_of_sub_lt hx
  have hφ : ∀ i ∈ r.support, 0 < v (algebraMap F P (r.coeff i)) := fun i hi =>
    (Valuation.pos_iff v).2 ((_root_.map_ne_zero _).2 (mem_support_iff.1 hi))
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · suffices r = 0 by rw [this, eval₂_zero]
    by_contra hr0
    obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hr0)
    have h2 := Finset.le_sup (f := fun i => v (algebraMap F P (r.coeff i)) * v x ^ i) hi
    rw [← hr, h0, map_zero] at h2
    exact not_le.2 (mul_pos (hφ i hi) (pow_pos hpx i)) h2
  · have hdiff : r.eval₂ τ x' - aeval x r = ∑ i ∈ r.support,
        ((τ (r.coeff i) - algebraMap F P (r.coeff i)) * x' ^ i +
          algebraMap F P (r.coeff i) * (x' ^ i - x ^ i)) := by
      rw [aeval_def, eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    refine v.map_sum_lt ((Valuation.ne_zero_iff v).2 h0) fun i hi => ?_
    refine lt_of_lt_of_le ?_ ((Finset.le_sup
      (f := fun i => v (algebraMap F P (r.coeff i)) * v x ^ i) hi).trans_eq hr.symm)
    refine v.map_add_lt ?_ ?_
    · rw [map_mul, map_pow, hx']
      exact mul_lt_mul_of_pos_right (hτ _ (mem_support_iff.1 hi)) (pow_pos hpx i)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left (valuation_pow_sub_pow_lt hx i) (hφ i hi)

/-- **Close extensions from the Gauss formula.** Let `τ : F → P` move every nonzero element of `F` by less than its absolute value, and let `v (x' - x) < v x`. Suppose every polynomial `G` over `F` has the values of `G` at `x` and of `G^τ` at `x'` of a polynomial `R` that satisfies the Gauss formula at `x`. Then `τ` extends to `F(x)` with `x ↦ x'`, moving every nonzero element by less than its absolute value. -/
theorem exists_extend_of_gauss {F : Type*} [Field F] [Algebra F P] (τ : F →+* P)
    (hτ : ∀ a : F, a ≠ 0 → v (τ a - algebraMap F P a) < v (algebraMap F P a)) {x x' : P}
    (hx : v (x' - x) < v x)
    (hred : ∀ g : F[X], ∃ r : F[X], aeval x r = aeval x g ∧ r.eval₂ τ x' = g.eval₂ τ x' ∧
      v (aeval x r) = r.support.sup fun i => v (algebraMap F P (r.coeff i)) * v x ^ i) :
    ∃ τ' : IntermediateField.adjoin F {x} →+* P,
      (∀ z : IntermediateField.adjoin F {x}, (z : P) ≠ 0 → v (τ' z - z) < v (z : P)) ∧
      (∀ f : F, τ' (algebraMap F _ f) = τ f) ∧
      τ' ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ = x' := by
  refine exists_extend_simple τ (fun g hg => ?_) (fun g hg => ?_)
  · obtain ⟨r, hrx, hrx', hr⟩ := hred g
    rw [← hrx']
    exact (eval₂_close_of_gauss τ hτ hx hr).1 (hrx.trans hg)
  · obtain ⟨r, hrx, hrx', hr⟩ := hred g
    rw [← hrx', ← hrx]
    exact (eval₂_close_of_gauss τ hτ hx hr).2 (hrx.trans_ne hg)

/-- **The Gauss formula at a residually algebraic element.** Let `x` have absolute value `1`, and suppose that its residue is a root of no nonzero polynomial of degree less than `N` over the residues of `F`. Then every polynomial `G` over `F` of degree less than `N` has `v (G(x)) = max_i v (G_i)`: after dividing by a coefficient of largest absolute value, the residue of `G(x)` is a nonzero polynomial of degree less than `N` evaluated at the residue of `x`. -/
theorem valuation_aeval_eq_sup_of_res {F : Type*} [Field F] [Algebra F P] {x : P} (hx : v x = 1)
    {N : ℕ} (hN : ∀ q : (resSubfield v (algebraMap F P).fieldRange)[X], q ≠ 0 → q.natDegree < N →
      q.eval₂ (resSubfield v (algebraMap F P).fieldRange).subtype (res v x) ≠ 0)
    {r : F[X]} (hr : r.natDegree < N) :
    v (aeval x r) = r.support.sup fun i => v (algebraMap F P (r.coeff i)) * v x ^ i := by
  classical
  simp only [hx, one_pow, mul_one]
  rcases r.support.eq_empty_or_nonempty with h | hne
  · rw [support_eq_empty.1 h]
    simp
  set φ := algebraMap F P
  obtain ⟨i₀, hi₀, hmax⟩ := r.support.exists_max_image (fun i => v (φ (r.coeff i))) hne
  set m := φ (r.coeff i₀)
  have hm0 : m ≠ 0 := (_root_.map_ne_zero φ).2 (mem_support_iff.1 hi₀)
  have hvm : 0 < v m := (Valuation.pos_iff _).2 hm0
  set c : ℕ → P := fun i => φ (r.coeff i) / m
  have hc1 : ∀ i, v (c i) ≤ 1 := fun i => by
    by_cases hi : i ∈ r.support
    · rw [map_div₀, div_le_one₀ hvm]
      exact hmax i hi
    · simp [c, notMem_support_iff.1 hi]
  have hcm : ∀ i, c i ∈ φ.fieldRange := fun i =>
    ⟨r.coeff i / r.coeff i₀, by simp [c, m, map_div₀]⟩
  have hpow : ∀ i : ℕ, v (x ^ i) ≤ 1 := fun i => by rw [map_pow, hx, one_pow]
  have hterm : ∀ i ∈ r.support, v (c i * x ^ i) ≤ 1 := fun i _ => by
    rw [map_mul]
    exact mul_le_one' (hc1 i) (hpow i)
  set H := ∑ i ∈ r.support, c i * x ^ i
  have hG : aeval x r = m * H := by
    rw [aeval_def, eval₂_eq_sum, sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c]
    field_simp
    exact mul_comm _ _
  let K₀ := resSubfield v φ.fieldRange
  let q : K₀[X] := ∑ i ∈ r.support, monomial i (⟨res v (c i), c i, hcm i, hc1 i, rfl⟩ : K₀)
  have hq : q.eval₂ K₀.subtype (res v x) = res v H := by
    rw [res_sum _ hterm, eval₂_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_monomial, res_mul (hc1 i) (hpow i), res_pow hx.le]
    rfl
  have hq0 : q ≠ 0 := by
    intro h0
    have h := congrArg (fun p : K₀[X] => p.coeff i₀) h0
    rw [finsetSum_coeff, Finset.sum_eq_single i₀ (fun i _ hi => by simp [coeff_monomial, hi])
      (fun h => absurd hi₀ h)] at h
    have h1 := congrArg Subtype.val h
    have hcd : φ (r.coeff i₀) / m = 1 := div_self hm0
    simp [c, hcd, res_one] at h1
  have hqN : q.natDegree < N := (natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)).trans_lt hr
  have hH1 : v H ≤ 1 := Valuation.map_sum_le _ hterm
  have hres : res v H ≠ 0 := hq ▸ hN q hq0 hqN
  rw [hG, map_mul, (res_ne_zero_iff hH1).1 hres, mul_one]
  exact le_antisymm (Finset.le_sup (f := fun i => v (φ (r.coeff i))) hi₀) (Finset.sup_le hmax)

/-- **The Gauss formula at an element of new value.** Let `x ≠ 0` be such that no `v(x)^i` with `0 < i < N` is the absolute value of an element of `F`. Then every polynomial `G` over `F` of degree less than `N` has `v (G(x)) = max_i v (G_i) v(x)^i`: the nonzero terms have pairwise distinct absolute values. -/
theorem valuation_aeval_eq_sup_of_pow {F : Type*} [Field F] [Algebra F P] {x : P} (hx : x ≠ 0)
    {N : ℕ} (hN : ∀ i, 0 < i → i < N → ∀ a : F, v (algebraMap F P a) ≠ v x ^ i)
    {r : F[X]} (hr : r.natDegree < N) :
    v (aeval x r) = r.support.sup fun i => v (algebraMap F P (r.coeff i)) * v x ^ i := by
  have hpx : 0 < v x := (Valuation.pos_iff v).2 hx
  have key : ∀ i ∈ r.support, ∀ j ∈ r.support, i < j →
      v (algebraMap F P (r.coeff i)) * v x ^ i ≠ v (algebraMap F P (r.coeff j)) * v x ^ j := by
    intro i hi j hj hij h
    have hvj : v (algebraMap F P (r.coeff j)) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 (mem_support_iff.1 hj))
    have hpow : v x ^ j = v x ^ i * v x ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
    rw [hpow] at h
    refine hN (j - i) (Nat.sub_pos_of_lt hij)
      ((Nat.sub_le j i).trans_lt ((le_natDegree_of_mem_supp j hj).trans_lt hr))
      (r.coeff i / r.coeff j) ?_
    rw [map_div₀, map_div₀, div_eq_iff hvj]
    exact mul_right_cancel₀ (pow_ne_zero i hpx.ne') (h.trans (by ring))
  rw [aeval_def, eval₂_eq_sum, sum_def, valuation_sum_eq_sup]
  · refine Finset.sup_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow]
  · intro i hi j hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i hi j hj hlt (by simpa only [map_mul, map_pow] using h)
    · exact key j hj i hi hlt (by simpa only [map_mul, map_pow] using h.symm)

/-- **Roots near a small value.** In an algebraically closed valued field, let `b_i` and `y` have absolute value at most `1` with `v (y^n + ∑ b_i y^i) < 1`. Then `X^n + ∑ b_i X^i` has a root `z` with `v (z - y) < 1`: the value at `y` is the product of the `y - z` over the roots `z`, which have absolute value at most `1`. -/
theorem exists_root_sub_lt_one [IsAlgClosed P] {n : ℕ} {b : Fin n → P} (hb : ∀ i, v (b i) ≤ 1)
    {y : P} (hy : v y ≤ 1) (hlt : v (y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ)) < 1) :
    ∃ z : P, z ^ n + ∑ i : Fin n, b i * z ^ (i : ℕ) = 0 ∧ v (z - y) < 1 := by
  let Q : P[X] := X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ)
  have hQm : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hQ : ∀ z, Q.eval z = z ^ n + ∑ i : Fin n, b i * z ^ (i : ℕ) := fun z => by
    simp [Q, eval_finsetSum]
  have hprod : Q.eval y = (Q.roots.map fun r => y - r).prod := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQm]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have hone : ∀ r ∈ Q.roots, v (y - r) = 1 := fun r hr => by
    have hr0 : r ^ n + ∑ i : Fin n, b i * r ^ (i : ℕ) = 0 := by
      rw [← hQ]
      exact (mem_roots hQm.ne_zero).1 hr
    refine le_antisymm ((v.map_sub _ _).trans (max_le hy (valuation_le_one_of_root hb hr0))) ?_
    rw [Valuation.map_sub_swap]
    exact hne r hr0
  rw [← hQ, hprod, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_one] at hlt
  · exact lt_irrefl _ hlt
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ht
    exact hone r hr

end Singularity.LargeField
