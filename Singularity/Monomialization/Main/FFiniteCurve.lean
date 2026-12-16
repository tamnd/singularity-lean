/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.Thick.Discrete
import Singularity.Valuation.Extension.RamificationResidueBound

/-!
# Valuations of curves are absolutely thick

Proposition 17.6.2(b) of Volume 10 of the handbook. Let `k` be an F-finite field of characteristic `p`, let `K / k` be a function field of transcendence degree `1`, and let `v : K → ℝ≥0` be a nontrivial valuation that is trivial on `k`. Then `v` is absolutely thick (`isAbsolutelyThick_of_trdeg_eq_one`).

The book picks `t ∈ K` with `|t| < 1`. Then `t` is transcendental over `k`, the values of `k(t)` are the powers of `|t|`, and the residue field of `k(t)` is `k`. Since `K / k(t)` is finite, the fundamental inequality shows that `v` is discrete and that the residue field `κ` is finite over `k`. So `pdeg κ = pdeg k`, and the book concludes with form (ii) of Proposition 17.6.2(a): `[K̂ : K̂^p] = p^{1 + pdeg κ} = [K : K^p]`.

The proof here takes the same steps up to the discreteness and the residue field, and then shows form (i) with the constant `1`, without the completion. Let `π` be a uniformizer, `T` a finite `p`-basis of `κ`, and `ℓ` a lift of the residues to the valuation ring. As in Step 2 of Proposition 16.4.3, every sum `∑_j c_j^p π^i ∏_{y ∈ T} ℓ(y)^{β(y)}` has absolute value at least that of each of its terms (`le_valuation_sum_liftMonomial`). So `B = {π} ∪ ℓ(T)` is `p`-independent in `K`. It has `1 + pdeg κ = 1 + pdeg k = pdeg K` elements by Theorem 3.2.4(c), so it is a `p`-basis of `K`, and the inequality is form (i) of Proposition 17.6.2(a) for `B` (`isAbsolutelyThick_of_isPBasis_residueField`).

## Main results

* `valuation_aeval_eq`: for `0 < |t| < 1` and `f ≠ 0`, `|f(t)| = |t|^m` with `m` the order of `f` at `0`.
* `exists_valuation_sub_lt_one`: the residue of an element of `k(t)` of absolute value at most `1` lies in `k`.
* `exists_uniformizer`: the absolute value of `K` is discrete when `K` is finite over `k(t)`.
* `le_valuation_sum_liftMonomial`: the inequality of form (i) for the products `π^i ∏ ℓ(y)^{β(y)}`.
* `isAbsolutelyThick_of_isPBasis_residueField`: a discrete valuation whose residue field has a finite `p`-basis `T` with `pdeg K = |T| + 1` is absolutely thick.
* `isAbsolutelyThick_of_trdeg_eq_one`: Proposition 17.6.2(b).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal Polynomial IsLocalRing Module Singularity.Algebra

namespace Singularity.Monomialization.Curve

section Rational

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) [v.IsTrivialOn k]
  {t : K}

/-- For `0 < |t| < 1` and a nonzero polynomial `f` over `k`, `|f(t)| = |t|^m`, where `m` is the order of `f` at `0`: the lowest term of `f(t)` has the largest absolute value. -/
theorem valuation_aeval_eq (ht0 : t ≠ 0) (ht1 : v t < 1) {f : k[X]} (hf : f ≠ 0) :
    v (aeval t f) = v t ^ f.natTrailingDegree := by
  classical
  have hvt0 : 0 < v t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ht0)
  have hcoeff : ∀ n ∈ f.support, v (algebraMap k K (f.coeff n)) = 1 := fun n hn =>
    Valuation.IsTrivialOn.eq_one (v := v) _ (mem_support_iff.1 hn)
  have hmem := natTrailingDegree_mem_support_of_nonzero hf
  have hsum : aeval t f = ∑ n ∈ f.support, algebraMap k K (f.coeff n) * t ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum, Valuation.map_sum_eq_of_lt v hmem, map_mul, map_pow, hcoeff _ hmem, one_mul]
  intro n hn
  obtain ⟨hn, hne⟩ := Finset.mem_sdiff.1 hn
  have hlt : f.natTrailingDegree < n := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp n hn)
    fun h => hne (Finset.mem_singleton.2 h.symm)
  rw [map_mul, map_pow, map_mul, map_pow, hcoeff _ hn, hcoeff _ hmem, one_mul, one_mul]
  exact pow_lt_pow_right_of_lt_one₀ hvt0 ht1 hlt

/-- For `0 < |t| < 1`, the absolute value of a nonzero element of `k(t)` is a power of `|t|`. -/
theorem exists_valuation_eq_zpow (ht0 : t ≠ 0) (ht1 : v t < 1) {x : K}
    (hx : x ∈ IntermediateField.adjoin k {t}) (hx0 : x ≠ 0) : ∃ m : ℤ, v x = v t ^ m := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k x).1 hx
  have hr : r ≠ 0 := fun h => hx0 (by rw [h, map_zero, zero_div])
  have hs : s ≠ 0 := fun h => hx0 (by rw [h, map_zero, div_zero])
  have hvt : v t ≠ 0 := (Valuation.ne_zero_iff v).2 ht0
  refine ⟨r.natTrailingDegree - s.natTrailingDegree, ?_⟩
  rw [map_div₀, valuation_aeval_eq v ht0 ht1 hr, valuation_aeval_eq v ht0 ht1 hs, zpow_sub₀ hvt,
    zpow_natCast, zpow_natCast]

/-- For `0 < |t| < 1`, an element `x` of `k(t)` with `|x| ≤ 1` has a constant `c ∈ k` with `|x - c| < 1`. So the residue field of `k(t)` is `k`. Write `x = r(t) / s(t)` with `s` of order `b` at `0`; then `r` has order at least `b`, and `c = r_b / s_b` works. -/
theorem exists_valuation_sub_lt_one (ht0 : t ≠ 0) (ht1 : v t < 1) {x : K}
    (hx : x ∈ IntermediateField.adjoin k {t}) (hx1 : v x ≤ 1) :
    ∃ c : k, v (x - algebraMap k K c) < 1 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 hx
  by_cases hs0 : aeval t s = 0
  · exact ⟨0, by simp [hs0]⟩
  have hs : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  have hvt0 : 0 < v t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ht0)
  set b := s.natTrailingDegree with hb
  have hsb : s.coeff b ≠ 0 := mem_support_iff.1 (natTrailingDegree_mem_support_of_nonzero hs)
  have hvs : 0 < v (aeval t s) := by
    rw [valuation_aeval_eq v ht0 ht1 hs]
    exact pow_pos hvt0 _
  have hr : ∀ i < b, r.coeff i = 0 := by
    intro i hi
    by_contra hri
    have hr0 : r ≠ 0 := fun h => hri (by rw [h, coeff_zero])
    have hle : r.natTrailingDegree ≤ i := natTrailingDegree_le_of_mem_supp i (mem_support_iff.2 hri)
    rw [map_div₀, div_le_one₀ hvs, valuation_aeval_eq v ht0 ht1 hr0,
      valuation_aeval_eq v ht0 ht1 hs] at hx1
    exact absurd hx1 (not_le.2 (pow_lt_pow_right_of_lt_one₀ hvt0 ht1 (hle.trans_lt hi)))
  refine ⟨r.coeff b / s.coeff b, ?_⟩
  set h := r - C (r.coeff b / s.coeff b) * s with hh_def
  have hh : ∀ i < b + 1, h.coeff i = 0 := by
    intro i hi
    rw [hh_def, coeff_sub, coeff_C_mul]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · rw [hr i hi, coeff_eq_zero_of_lt_natTrailingDegree hi, mul_zero, sub_zero]
    · rw [div_mul_cancel₀ _ hsb, sub_self]
  have hxeq : aeval t r / aeval t s - algebraMap k K (r.coeff b / s.coeff b) =
      aeval t h / aeval t s := by
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0, hh_def, map_sub, map_mul, aeval_C]
  rw [hxeq, map_div₀]
  by_cases hh0 : h = 0
  · rw [hh0, map_zero, map_zero, zero_div]
    exact zero_lt_one
  rw [div_lt_one₀ hvs, valuation_aeval_eq v ht0 ht1 hh0, valuation_aeval_eq v ht0 ht1 hs]
  exact pow_lt_pow_right_of_lt_one₀ hvt0 ht1 (Nat.lt_of_succ_le (le_natTrailingDegree hh0 hh))

/-- If `K` is a function field of transcendence degree `1` over `k` and `t` is transcendental over `k`, then `K` is finite over `k(t)`. -/
theorem finiteDimensional_adjoin (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 1)
    (ht : Transcendental k t) : FiniteDimensional (IntermediateField.adjoin k {t}) K := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have hb : IsTranscendenceBasis k fun _ : PUnit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [htr]; simp)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) K := by
    have h := hb.isAlgebraic_field
    rwa [Set.range_const] at h
  have : Algebra.EssFiniteType (IntermediateField.adjoin k {t}) K :=
    Algebra.EssFiniteType.of_comp k _ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end Rational

section Discrete

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- **The fundamental inequality, for the values.** Let `E ⊆ K` be a subfield with `[K : E] = n` finite, and let the values of `E` be powers of `|t|`, with `|t| > 0`. Then for each `x ≠ 0` some power `|x|^N` with `1 ≤ N ≤ n` is a power of `|t|`. Otherwise `1, x, ..., x^n` would have values in distinct classes, so they would be linearly independent over `E`. -/
theorem exists_pow_eq_zpow {k : Type*} [Field k] [Algebra k K] {E : IntermediateField k K}
    [FiniteDimensional E K] {t : K} (hvt0 : 0 < v t)
    (hE : ∀ c : E, c ≠ 0 → ∃ m : ℤ, v (c : K) = v t ^ m) {x : K} (hx : x ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ finrank E K ∧ ∃ m : ℤ, v x ^ N = v t ^ m := by
  classical
  by_contra! hno
  have hy : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
  have hq : v t ≠ 0 := hvt0.ne'
  have key : ∀ {i j : ℕ} {m n : ℤ}, i < j → j ≤ finrank E K →
      v t ^ m * v x ^ i ≠ v t ^ n * v x ^ j := by
    intro i j m n hij hj h
    refine hno (j - i) (by omega) (by omega) (m - n) ?_
    rw [zpow_sub₀ hq, eq_div_iff (zpow_ne_zero _ hq)]
    apply mul_left_cancel₀ (pow_ne_zero i hy)
    have hj' : v x ^ j = v x ^ i * v x ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
    calc v x ^ i * (v x ^ (j - i) * v t ^ n) = v t ^ n * v x ^ j := by rw [hj']; ring
      _ = v t ^ m * v x ^ i := h.symm
      _ = v x ^ i * v t ^ m := mul_comm _ _
  have hli : LinearIndependent E fun i : Fin (finrank E K + 1) => x ^ (i : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    set f : Fin (finrank E K + 1) → K := fun j => g j • x ^ (j : ℕ) with hf_def
    have hf : ∀ j, v (f j) = v (g j : K) * v x ^ (j : ℕ) := fun j => by
      simp only [hf_def, Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, map_pow]
    have hfi : v (f i) ≠ 0 := by
      rw [hf]
      exact mul_ne_zero ((Valuation.ne_zero_iff v).2 (by simpa using hgi)) (pow_ne_zero _ hy)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => v (f j))
      Finset.univ_nonempty
    have h0 : v (f j₀) ≠ 0 := fun h => hfi (le_antisymm (h ▸ hj₀ i (Finset.mem_univ i)) zero_le)
    have hsum := Valuation.map_sum_eq_of_lt v (Finset.mem_univ j₀) fun j hj => by
      refine lt_of_le_of_ne (hj₀ j (Finset.mem_univ j)) fun heq => ?_
      have hjj : (j : ℕ) ≠ j₀ := fun h =>
        (Finset.mem_sdiff.1 hj).2 (Finset.mem_singleton.2 (Fin.ext h))
      have hgj : g j ≠ 0 := fun h => h0 (by rw [← heq, hf, h]; simp)
      have hgj₀ : g j₀ ≠ 0 := fun h => h0 (by rw [hf, h]; simp)
      obtain ⟨m, hm⟩ := hE (g j) hgj
      obtain ⟨n, hn⟩ := hE (g j₀) hgj₀
      rw [hf, hf, hm, hn] at heq
      have := j.isLt
      have := j₀.isLt
      rcases lt_or_gt_of_ne hjj with hlt | hlt
      · exact key hlt (by omega) heq
      · exact key hlt (by omega) heq.symm
    have hf0 : ∑ j, f j = 0 := hg
    rw [hf0, map_zero] at hsum
    exact h0 hsum.symm
  have := hli.fintype_card_le_finrank
  simp at this

/-- If `|x|^M` is a power of `|t|` for every `x ≠ 0`, with `M > 0` and `0 < |t| < 1`, then the values of `K` are the powers of one value `|π| < 1`: the exponents form a subgroup of `ℤ`, which is cyclic. -/
theorem exists_uniformizer_of_pow {t : K} (hvt0 : 0 < v t) (hvt1 : v t < 1) {M : ℕ} (hM : 0 < M)
    (hgen : ∀ x : K, x ≠ 0 → ∃ m : ℤ, v x ^ M = v t ^ m) :
    ∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n := by
  have hq : v t ≠ 0 := hvt0.ne'
  let S : AddSubgroup ℤ :=
    { carrier := {m | ∃ x : K, x ≠ 0 ∧ v x ^ M = v t ^ m}
      add_mem' := by
        rintro m₁ m₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        exact ⟨x₁ * x₂, mul_ne_zero hx₁ hx₂, by rw [map_mul, mul_pow, h₁, h₂, zpow_add₀ hq]⟩
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro m ⟨x, hx, h⟩
        exact ⟨x⁻¹, inv_ne_zero hx, by rw [map_inv₀, inv_pow, h, zpow_neg]⟩ }
  have : IsAddCyclic S := AddSubgroup.isAddCyclic S
  obtain ⟨⟨d, x₀, hx₀, hd⟩, hg⟩ := exists_zsmul_surjective S
  have hgen' : ∀ x : K, x ≠ 0 → ∃ j : ℤ, v x = v x₀ ^ j := by
    intro x hx
    obtain ⟨m, hm⟩ := hgen x hx
    obtain ⟨j, hj⟩ := hg ⟨m, x, hx, hm⟩
    have hjm : j * d = m := by simpa using congrArg Subtype.val hj
    refine ⟨j, (pow_left_inj₀ zero_le zero_le hM.ne').1 ?_⟩
    calc v x ^ M = v t ^ m := hm
      _ = (v t ^ d) ^ j := by rw [← zpow_mul, mul_comm, hjm]
      _ = (v x₀ ^ M) ^ j := by rw [hd]
      _ = (v x₀ ^ j) ^ M := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hx₀0 : v x₀ ≠ 0 := (Valuation.ne_zero_iff v).2 hx₀
  have hx₀1 : v x₀ ≠ 1 := by
    intro h1
    obtain ⟨j, hj⟩ := hgen' t ((Valuation.ne_zero_iff v).1 hq)
    rw [h1, one_zpow] at hj
    exact hvt1.ne hj
  rcases lt_or_gt_of_ne hx₀1 with h | h
  · exact ⟨x₀, pos_iff_ne_zero.2 hx₀0, h, hgen'⟩
  · refine ⟨x₀⁻¹, by rw [map_inv₀]; exact inv_pos.2 (pos_iff_ne_zero.2 hx₀0),
      by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := hgen' x hx
    exact ⟨-j, by rw [hj, map_inv₀, inv_zpow', neg_neg]⟩

/-- **`v` is discrete.** Let `E ⊆ K` be a subfield with `K / E` finite, and let the values of `E` be powers of `|t|`, with `0 < |t| < 1`. Then the values of `K` are the powers of one value `|π| < 1`. -/
theorem exists_uniformizer {k : Type*} [Field k] [Algebra k K] {E : IntermediateField k K}
    [FiniteDimensional E K] {t : K} (hvt0 : 0 < v t) (hvt1 : v t < 1)
    (hE : ∀ c : E, c ≠ 0 → ∃ m : ℤ, v (c : K) = v t ^ m) :
    ∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n := by
  refine exists_uniformizer_of_pow v hvt0 hvt1 (Nat.factorial_pos (finrank E K)) fun x hx => ?_
  obtain ⟨N, hN0, hNle, m, hm⟩ := exists_pow_eq_zpow v hvt0 hE hx
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN0 hNle
  exact ⟨m * q, by rw [hq, pow_mul, hm, ← zpow_natCast, ← zpow_mul]⟩

end Discrete

section Residue

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {p : ℕ}

/-- The residue field of `v` is an algebra over a field `k` on which `v` is trivial. -/
@[instance_reducible]
noncomputable def residueAlgebra (k : Type*) [Field k] [Algebra k K] [v.IsTrivialOn k] :
    Algebra k (ResidueField v.valuationSubring) :=
  ((residue v.valuationSubring).comp ((algebraMap k K).codRestrict v.valuationSubring
    fun c => (v.mem_valuationSubring_iff _).2
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one v c))).toAlgebra

/-- The product `π^i ∏_{y ∈ T} ℓ(y)^{β(y)}` for `0 ≤ i < p` and `β : T → {0, ..., p - 1}`. For `π` a uniformizer, `ℓ` a lift of the residues and `T` a `p`-basis of the residue field, these are the `p`-monomials of the `p`-basis `{π} ∪ ℓ(T)` of `K`. -/
noncomputable def liftMonomial (π : K) {T : Finset (ResidueField v.valuationSubring)}
    (ℓ : ResidueField v.valuationSubring → v.valuationSubring) (j : Fin p × (T → Fin p)) : K :=
  π ^ (j.1 : ℕ) * ∏ y : T, (ℓ y : K) ^ (j.2 y : ℕ)

open scoped Classical in
/-- The residue step: if `T` is `p`-independent in the residue field and `ℓ` lifts residues, then for `a_β ∈ K` the sum `G = ∑_β a_β^p ∏_y ℓ(y)^{β(y)}` has `|G| = |d|^p`, where `d` is a coefficient `a_β` of largest absolute value. -/
theorem exists_valuation_sum_pow_mul_prod_eq [hp : Fact p.Prime]
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) (a : (T → Fin p) → K) :
    ∃ d : K, (∀ β, v (a β) ≤ v d) ∧
      v (∑ β, a β ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ)) = v d ^ p := by
  classical
  obtain ⟨β₀, -, hβ₀⟩ := Finset.exists_max_image Finset.univ (fun β => v (a β))
    Finset.univ_nonempty
  refine ⟨a β₀, fun β => hβ₀ β (Finset.mem_univ β), ?_⟩
  set d := a β₀ with hd_def
  by_cases hd : d = 0
  · have ha : ∀ β, a β = 0 := fun β => by
      have h := hβ₀ β (Finset.mem_univ β)
      rw [hd, map_zero] at h
      exact (Valuation.zero_iff v).1 (le_antisymm h zero_le)
    simp [ha, hd, zero_pow hp.out.ne_zero]
  have hdv : v d ≠ 0 := (Valuation.ne_zero_iff v).2 hd
  set e : (T → Fin p) → K := fun β => a β / d
  have hae : ∀ β, a β = d * e β := fun β => by simp only [e]; field_simp
  have he1 : ∀ β, v (e β) ≤ 1 := fun β => by
    have h := hβ₀ β (Finset.mem_univ β)
    rw [hae β, map_mul] at h
    exact (mul_le_iff_le_one_right (pos_iff_ne_zero.2 hdv)).1 h
  set eO : (T → Fin p) → v.valuationSubring := fun β =>
    ⟨e β, (v.mem_valuationSubring_iff _).2 (he1 β)⟩
  set H : v.valuationSubring := ∑ β, eO β ^ p * ∏ y : T, ℓ y ^ (β y : ℕ) with hH_def
  have hH : (H : K) = ∑ β, e β ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ) := by
    rw [hH_def]
    push_cast
    rfl
  have hsum : ∑ β, a β ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ) = d ^ p * (H : K) := by
    rw [hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hae β]
    ring
  rw [hsum, map_mul, map_pow]
  have hH1 : v (H : K) ≤ 1 := (v.mem_valuationSubring_iff _).1 H.2
  refine (mul_eq_left₀ (pow_ne_zero _ hdv)).2 (le_antisymm hH1 (not_lt.1 fun hlt => ?_))
  have hH0 : residue v.valuationSubring H = 0 :=
    (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 hlt)
  rw [hH_def] at hH0
  simp only [map_sum, map_mul, map_pow, map_prod, hℓ] at hH0
  set r : (T → Fin p) → ResidueField v.valuationSubring := fun β =>
    residue v.valuationSubring (eO β)
  have hg : ∑ β, (⟨r β ^ p, pow_mem_pSubring _⟩ :
      pSubring (⊥ : Subfield (ResidueField v.valuationSubring)) p) • pMonomial T β = 0 := by
    simpa [r, Subring.smul_def, pMonomial] using hH0
  have he0 : eO β₀ = 1 := Subtype.ext (div_self hd)
  have h0 := congrArg Subtype.val (Fintype.linearIndependent_iff.1 hT _ hg β₀)
  simp [r, he0] at h0

open scoped Classical in
/-- **The inequality of form (i).** For a discrete valuation generated by `|π|`, a `p`-independent set `T` of the residue field and a lift `ℓ` of the residues, every sum `∑_j c_j^p x_j` of the products `x_j = liftMonomial v π ℓ j` has absolute value at least that of each of its terms. -/
theorem le_valuation_sum_liftMonomial [hp : Fact p.Prime] {π : K} (hπ0 : 0 < v π)
    (hπ1 : v π < 1) (hcyc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n)
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) (c : Fin p × (T → Fin p) → K)
    (j : Fin p × (T → Fin p)) :
    v (c j ^ p * liftMonomial v π ℓ j) ≤ v (∑ j, c j ^ p * liftMonomial v π ℓ j) := by
  classical
  set G : Fin p → K := fun i => ∑ β, c (i, β) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ)
  have hF : ∑ j, c j ^ p * liftMonomial v π ℓ j = ∑ i : Fin p, π ^ (i : ℕ) * G i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [liftMonomial]
    ring
  choose d hd hG using fun i => exists_valuation_sum_pow_mul_prod_eq v hT hℓ fun β => c (i, β)
  set t : Fin p → K := fun i => π ^ (i : ℕ) * G i
  have hval : ∀ i, v (t i) = v π ^ (i : ℕ) * v (d i) ^ p := fun i => by
    simp only [t, map_mul, map_pow, G]
    rw [hG i]
  have hform : ∀ i, v (t i) ≠ 0 → ∃ n : ℤ, v (t i) = v π ^ (i : ℕ) * (v π ^ n) ^ p :=
    fun i hi => by
      have hd0 : d i ≠ 0 := by
        rintro h
        apply hi
        rw [hval, h, map_zero, zero_pow hp.out.ne_zero, mul_zero]
      obtain ⟨n, hn⟩ := hcyc _ hd0
      exact ⟨n, by rw [hval, hn]⟩
  have hmax : ∀ i, v (t i) ≤ v (∑ i, t i) := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => v (t i))
      Finset.univ_nonempty
    intro i
    refine (hi₀ i (Finset.mem_univ i)).trans (le_of_eq ?_)
    by_cases h0 : v (t i₀) = 0
    · have ht : ∀ i, v (t i) = 0 := fun i => le_antisymm (h0 ▸ hi₀ i (Finset.mem_univ i)) zero_le
      rw [h0, eq_comm, Valuation.zero_iff]
      exact Finset.sum_eq_zero fun i _ => (Valuation.zero_iff v).1 (ht i)
    refine (Valuation.map_sum_eq_of_lt v (Finset.mem_univ i₀) fun i hi => ?_).symm
    refine lt_of_le_of_ne (hi₀ i (Finset.mem_univ i)) fun heq => ?_
    obtain ⟨n, hn⟩ := hform i (heq ▸ h0)
    obtain ⟨m, hm⟩ := hform i₀ h0
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2
      (eq_of_pow_mul_zpow_pow_eq hπ0 hπ1 (hn.symm.trans (heq.trans hm))))
  rw [hF]
  obtain ⟨i, β⟩ := j
  refine le_trans ?_ (hmax i)
  have hP : v (∏ y : T, (ℓ y : K) ^ (β y : ℕ)) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun y _ => by
      rw [map_pow]; exact pow_le_one' ((v.mem_valuationSubring_iff _).1 (ℓ y).2) _
  calc v (c (i, β) ^ p * liftMonomial v π ℓ (i, β))
      = v (c (i, β)) ^ p * (v π ^ (i : ℕ) * v (∏ y : T, (ℓ y : K) ^ (β y : ℕ))) := by
        simp only [liftMonomial, map_mul, map_pow]
    _ ≤ v (d i) ^ p * (v π ^ (i : ℕ) * 1) := by gcongr; exact hd i β
    _ = v (t i) := by rw [hval]; ring

open scoped Classical in
/-- **A discrete valuation with a finite `p`-basis of the residue field is absolutely thick, when the degrees match.** Let `v` be a discrete valuation of `K` with uniformizer `π`, let `T` be a finite `p`-basis of the residue field, and let `pdeg K = |T| + 1`. Then `B = {π} ∪ ℓ(T)`, for a lift `ℓ` of the residues, is a `p`-basis of `K`, and form (i) of Proposition 17.6.2(a) holds for `B` with the constant `1`. So `v` is absolutely thick. -/
theorem isAbsolutelyThick_of_isPBasis_residueField [hp : Fact p.Prime] [CharP K p] {π : K}
    (hπ0 : 0 < v π) (hπ1 : v π < 1) (hcyc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n)
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    (hK : pDegree K p = (T.card + 1 : ℕ)) : IsAbsolutelyThick v := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  choose ℓ hℓ using fun y : ResidueField v.valuationSubring =>
    residue_surjective (R := v.valuationSubring) y
  have hT0 : ∀ y : T, (y : ResidueField v.valuationSubring) ≠ 0 := by
    intro y hy
    refine hT.1.ne_zero (fun _ => ⟨1, hp.out.one_lt⟩) (Finset.prod_eq_zero (Finset.mem_univ y) ?_)
    simp [hy]
  have hℓ1 : ∀ y : T, v (ℓ y : K) = 1 := fun y => by
    refine le_antisymm ((v.mem_valuationSubring_iff _).1 (ℓ y).2) (not_lt.1 fun h => hT0 y ?_)
    rw [← hℓ y]
    exact (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 h)
  -- The set `B = {π} ∪ ℓ(T)`.
  let τ : Option T → K := fun o => o.elim π fun y => (ℓ y : K)
  have hτ : Function.Injective τ := by
    rintro (_ | y) (_ | y') h
    · rfl
    · have h' : v π = v (ℓ y' : K) := congrArg v h
      rw [hℓ1] at h'
      exact absurd h' hπ1.ne
    · have h' : v (ℓ y : K) = v π := congrArg v h
      rw [hℓ1] at h'
      exact absurd h'.symm hπ1.ne
    · have h' : ℓ y = ℓ y' := Subtype.ext h
      have h'' := congrArg (residue v.valuationSubring) h'
      rw [hℓ, hℓ] at h''
      rw [Subtype.ext h'']
  let B : Finset K := Finset.univ.map ⟨τ, hτ⟩
  have hBcard : B.card = T.card + 1 := by simp [B]
  let σ : Option T → B := fun o => ⟨τ o, Finset.mem_map_of_mem _ (Finset.mem_univ o)⟩
  have hσ : Function.Bijective σ := ⟨fun a b h => hτ (congrArg Subtype.val h), fun b => by
    obtain ⟨o, -, ho⟩ := Finset.mem_map.1 b.2
    exact ⟨o, Subtype.ext ho⟩⟩
  let e : Option T ≃ B := Equiv.ofBijective σ hσ
  let J : (B → Fin p) ≃ Fin p × (T → Fin p) :=
    (e.arrowCongr (Equiv.refl (Fin p))).symm.trans Equiv.piOptionEquivProd
  have hmono : ∀ α, pMonomial B α = liftMonomial v π ℓ (J α) := fun α => by
    rw [pMonomial, ← e.prod_comp, Fintype.prod_option]
    rfl
  have hmono0 : ∀ α, pMonomial B α ≠ 0 := fun α => by
    rw [hmono]
    refine mul_ne_zero (pow_ne_zero _ fun h => by simp [h] at hπ0)
      (Finset.prod_ne_zero_iff.2 fun y _ => pow_ne_zero _ fun h => ?_)
    have := hℓ1 y
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hineq : ∀ (c : (B → Fin p) → K) (α : B → Fin p),
      v (c α ^ p * pMonomial B α) ≤ v (∑ α, c α ^ p * pMonomial B α) := by
    intro c α
    have hs : ∑ α, c α ^ p * pMonomial B α =
        ∑ j, c (J.symm j) ^ p * liftMonomial v π ℓ j := by
      calc ∑ α, c α ^ p * pMonomial B α = ∑ α, c α ^ p * liftMonomial v π ℓ (J α) := by
            simp only [hmono]
        _ = ∑ j, c (J.symm j) ^ p * liftMonomial v π ℓ (J (J.symm j)) :=
            (J.symm.sum_comp fun α => c α ^ p * liftMonomial v π ℓ (J α)).symm
        _ = _ := by simp only [Equiv.apply_symm_apply]
    have h := le_valuation_sum_liftMonomial v hπ0 hπ1 hcyc hT.1 hℓ (fun j => c (J.symm j)) (J α)
    simp only [Equiv.symm_apply_apply] at h
    rw [hs, hmono]
    exact h
  -- `B` is `p`-independent.
  have hind : IsPIndependent (⊥ : Subfield K) p B := by
    rw [IsPIndependent, Fintype.linearIndependent_iff]
    intro g hg α
    have hpow : ∀ β, ∃ d : K, d ^ p = (g β : K) := fun β => by
      obtain ⟨d, hd⟩ := RingHom.mem_range.1 ((pSubring_bot p).le (g β).2)
      exact ⟨d, by rwa [frobenius_def] at hd⟩
    choose d hd using hpow
    have hsum : ∑ β, d β ^ p * pMonomial B β = 0 := by
      simpa [Subring.smul_def, ← hd] using hg
    have h := hineq d α
    rw [hsum, map_zero, le_zero_iff, Valuation.zero_iff, mul_eq_zero] at h
    rcases h with h | h
    · exact Subtype.ext ((hd α).symm.trans h)
    · exact absurd h (hmono0 α)
  -- `B` is a `p`-basis: it has `pdeg K` elements.
  have hKf : IsFFiniteField K p := pDegree_lt_top_iff.1 (by rw [hK]; exact ENat.natCast_lt_top _)
  obtain ⟨C, hC⟩ := isFFiniteField_iff_hasPBasis.1 hKf
  have hCcard : C.card = T.card + 1 := by exact_mod_cast (IsPBasis.pDegree_eq hC).symm.trans hK
  have : FiniteDimensional (pSubring (⊥ : Subfield K) p) K :=
    Module.Finite.of_basis (Module.Basis.mk hC.1 hC.2)
  have hspan := LinearIndependent.span_eq_top_of_card_eq_finrank' hind (by
    rw [finrank_pSubring_eq hC, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hBcard,
      hCcard])
  have hB : IsPBasis (⊥ : Subfield K) p B := ⟨hind, hspan.ge⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hB' : IsPBasis (ZMod p) p B :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm)
      B).2 hB
  exact ((isAbsolutelyThick_tfae hB' v).out 1 3).2 ((exists_repr_le_iff hB' v).2
    ⟨1, one_pos, fun c => by rw [one_mul]; exact Finset.sup_le fun α _ => hineq c α⟩)

end Residue

/-- **Proposition 17.6.2(b).** Let `k` be an F-finite field of characteristic `p`, let `K / k` be a function field of transcendence degree `1`, and let `v : K → ℝ≥0` be a nontrivial valuation that is trivial on `k`. Then `v` is absolutely thick. -/
theorem isAbsolutelyThick_of_trdeg_eq_one {k K : Type u} [Field k] [Field K] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] (hk : IsFFiniteField k p)
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 1) (v : Valuation K ℝ≥0)
    [v.IsNontrivial] [v.IsTrivialOn k] : IsAbsolutelyThick v := by
  classical
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  have hvt0 : 0 < v t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ht0)
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K :=
    finiteDimensional_adjoin hK htr (Valuation.transcendental_of_ne_one k t ht0 ht1.ne)
  obtain ⟨π, hπ0, hπ1, hcyc⟩ := exists_uniformizer v (E := IntermediateField.adjoin k {t}) hvt0 ht1
    fun c hc => exists_valuation_eq_zpow v ht0 ht1 c.2 (by simpa using hc)
  -- The residue field is finite over `k`.
  set V := v.valuationSubring
  let := residueAlgebra v k
  have hfd : FiniteDimensional k (ResidueField V) :=
    finiteDimensional_residueField_of_finiteDimensional (K := IntermediateField.adjoin k {t}) V
      fun c hc => by
        obtain ⟨f, hf⟩ := exists_valuation_sub_lt_one v ht0 ht1 c.2
          ((v.mem_valuationSubring_iff _).1 hc)
        refine ⟨f, ?_⟩
        show residue V ⟨algebraMap k K f, _⟩ = residue V ⟨_, hc⟩
        rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.mem_maximalIdeal_iff]
        exact lt_of_eq_of_lt (Valuation.map_sub_swap v (algebraMap k K f) (c : K)) hf
  have : CharP (ResidueField V) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hdeg : pDegree (ResidueField V) p = pDegree k p := pDegree_eq_of_finite (M := k)
  obtain ⟨T, hT⟩ := isFFiniteField_iff_hasPBasis.1 ((pDegree_lt_top_iff (K := ResidueField V)).1
    (by rw [hdeg]; exact pDegree_lt_top_iff.2 hk))
  refine isAbsolutelyThick_of_isPBasis_residueField v hπ0 hπ1 hcyc hT ?_
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  rw [pDegree_eq_trdeg_add hk, htr, ← hdeg, IsPBasis.pDegree_eq hT]
  simp [add_comm]

end Singularity.Monomialization.Curve
