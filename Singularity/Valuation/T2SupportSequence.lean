/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2UnionBase

/-!
# The support sequence over the union base of Target T2

This file is part of the Lean work on Target T2 (milestone HR2.1, issue #580). It proves two of the named hypotheses of `Singularity/Valuation/T2Assembly.lean`:

* B8, `Singularity.T2Assembly.SupportSequence` (Volume 9, Lemma 5.5.1, part 2 of the handbook, with Lemma 5.4.2 and Lemma 4.5.2): each coordinate `θ` of `K^h` over the union base `B = h(k(φ(G)))` has a support.
* B4, `Singularity.T2Assembly.CompleteSupport` (Volume 9, Lemma 3.55.15, part 4, with part 1 of the proof of Corollary 5.9.4): an element `t' ∈ K` such that `x, t'` are algebraically independent over `k` has a support.

The two proofs need no named hypothesis. They do not use a Hahn field, the theorem of Kaplansky or the algebraic maximality of the union base.

## The proof

Let `G` be the value group of `V`, let `x^u = φ(u)` for `u ∈ G`, and let `w ∈ K^h` with `w ∉ B`. The proof makes the support of `w` directly (`exists_isSupport_of_not_mem`).

1. **The values and the residues of `K^h`.** The field `K` is dense in `K^h` (Lemma 4.5.1, `Singularity.T2Assembly.exists_valuation_sub_lt`). So each `z ≠ 0` in `K^h` has the value of a monomial `x^u` (`exists_valuation_eq_monomial`), and each `z` of value `1` has the residue of an element of `k` (`exists_valuation_sub_algebraMap_lt_one`).
2. **The greedy sequence.** Put `s_0 = 0`. Since `w ∉ B` and `s_n ∈ B`, the element `w - s_n` of `K^h` is not `0`. Step 1 gives `a_n ∈ G` and `c_n ∈ k^×` with `v(w - s_n) = a_n` and `v(w - s_n - c_n x^{a_n}) > a_n`, in additive notation. Put `s_{n+1} = s_n + c_n x^{a_n}`. Then the values `a_n` increase strictly.
3. **The finite sums of monomials.** Distinct monomials have distinct values (`injective_valuation_monomial`). So the value of a nonzero finite sum `∑ d_u x^u` with `d_u ∈ k` is the smallest `u` with `d_u ≠ 0`, in additive notation, and no term cancels (`MonomialSum.exists_dominant`).
4. **The approximation of `B`** (the part of Lemma 5.4.2, part 1, that the proof needs). Each element of `B` is a limit of finite sums `∑ d_u x^u` (`exists_valuation_sub_lt_of_mem_unionBase`). The field `k(x^G)` is dense in `B` by Lemma 4.5.1. An element `P / Q` of `k(x^G)` is a limit of finite sums, because `Q = m (1 + ε)` for the dominant term `m` of `Q` and a finite sum `ε` with `v(ε) > 0`, so the geometric series of `-ε` converges to `(1 + ε)⁻¹` in the archimedean value group.
5. **The values go beyond the distance** (the field `IsSupport.lt_dist`, Lemma 4.5.2). Let `b ∈ B` and assume `a_n ≤ v(w - b)` for each `n`. Take a finite sum `z` with `v(b - z) > v(w - b)`. Then `v(s_n - z) = a_n` for each `n`. By step 3, the `n` values `a_0, ..., a_{n-1}` are exponents of `z`, for each `n`. This is false for `n` larger than the number of terms of `z`.

For B8, the coordinate `θ` lies in `K^h` and is transcendental over `B`, so `θ ∉ B`. For B4, the field `B` is algebraic over `k(x)` (`isAlgebraic_of_mem_unionBase`): the values of `x` are linearly independent over `ℤ` (Lemma 3.55.6, part 1) and the rational rank of `G` is `r`, so for each `u ∈ G` some multiple `n u` with `n ≠ 0` is in the lattice of the values of `x`, and `(x^u)^n ∈ k(x)`. So `t' ∉ B`, because `t'` is transcendental over `k(x)`.

## Main results

* `MonomialSum.exists_dominant`: the dominant term of a finite sum of monomials with distinct values.
* `exists_valuation_sub_lt_of_mem_unionBase`: each element of the union base is a limit of finite sums of monomials with coefficients in `k`.
* `exists_isSupport_of_not_mem`: each element of `K^h` that is not in `B` has a support.
* `isAlgebraic_of_mem_unionBase`: each element of `B` is algebraic over `k(x)`.
* `supportSequence_holds`: the hypothesis `SupportSequence p r` (B8) holds.
* `completeSupport_holds`: the hypothesis `CompleteSupport p r` (B4) holds.

## Remarks on the handbook

* The handbook proves Lemma 5.5.1, part 2, through the embedding `ι` of `F^h` into the Hahn field `H_G` (Lemma 5.4.2, part 2), and Lemma 5.4.2 uses the theorem of Kaplansky and the algebraic maximality of the union base (Lemma 5.4.1, part 3). The direct proof here shows that the existence of the support needs only the density of Lemma 4.5.1 and the residue field `k`. The proof does not show that the support is unique. It does not show `S(W) = supp ι(W) ∩ (-∞, δ)`.
* The hypothesis of `CompleteSupport` that `t'` is a limit of elements of `B` is not used. The support exists for each `t' ∈ K` that is transcendental over `k(x)`. If `t'` is a limit of elements of `B`, the field `IsSupport.lt_dist` makes the values `a_n` go to infinity, as in Lemma 3.55.15, part 4.

## What is not proved

* The other twelve hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Lemma 5.5.1, Lemma 5.4.2, Lemma 4.5.1, Lemma 4.5.2, Lemma 3.55.6, Lemma 3.55.15 and Corollary 5.9.4.
-/

open IntermediateField

namespace Singularity

namespace T2SupportSequence

universe u

open T1DescentAssembly T2Assembly

/-! ### Finite sums of monomials -/

namespace MonomialSum

variable {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω}
  {G : Type*} [Group G] (φ : G →* Ωˣ)

/-- The finite sum `∑ d_u x^u` with `x^u = φ(u)` and `d_u ∈ k`, for a finitely supported `d : G →₀ k`. -/
noncomputable def eval (d : G →₀ k) : Ω :=
  Finsupp.linearCombination k (fun u => (φ u : Ω)) d

theorem eval_eq (d : G →₀ k) :
    eval φ d = ∑ u ∈ d.support, algebraMap k Ω (d u) * (φ u : Ω) := by
  simp [eval, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def]

/-- **The dominant term** (the step "no term cancels" of the proof of Lemma 5.5.1, part 2). Let the nonzero elements of `k` have the value `1`, and let distinct monomials have distinct values. Let `d ≠ 0`. Then there is `u₀` in the support of `d` such that `x^{u₀}` has the largest value of the monomials of `d`, the sum has the value of `x^{u₀}`, and the sum minus its term at `u₀` has a smaller value. -/
theorem exists_dominant (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {d : G →₀ k} (hd : d ≠ 0) :
    ∃ u₀ ∈ d.support, (∀ u ∈ d.support, W.valuation (φ u : Ω) ≤ W.valuation (φ u₀ : Ω)) ∧
      W.valuation (eval φ d) = W.valuation (φ u₀ : Ω) ∧
      W.valuation (eval φ d - algebraMap k Ω (d u₀) * (φ u₀ : Ω)) < W.valuation (φ u₀ : Ω) := by
  classical
  have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hd
  obtain ⟨u₀, hu₀, hmax⟩ := d.support.exists_max_image (fun u => W.valuation (φ u : Ω)) hne
  have hterm : ∀ u ∈ d.support,
      W.valuation (algebraMap k Ω (d u) * (φ u : Ω)) = W.valuation (φ u : Ω) := fun u hu => by
    rw [map_mul, hk _ (Finsupp.mem_support_iff.1 hu), one_mul]
  have hlt : ∀ u ∈ d.support \ {u₀}, W.valuation (algebraMap k Ω (d u) * (φ u : Ω)) <
      W.valuation (algebraMap k Ω (d u₀) * (φ u₀ : Ω)) := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
    rw [hterm u hu.1, hterm u₀ hu₀]
    exact lt_of_le_of_ne (hmax u hu.1) (fun h => hu.2 (hinj h))
  have h0 : W.valuation (algebraMap k Ω (d u₀) * (φ u₀ : Ω)) ≠ 0 := by
    rw [hterm u₀ hu₀]
    exact (W.valuation.ne_zero_iff).2 (Units.ne_zero _)
  refine ⟨u₀, hu₀, hmax, ?_, ?_⟩
  · rw [eval_eq, Valuation.map_sum_eq_of_lt _ hu₀ hlt, hterm u₀ hu₀]
  · rw [eval_eq, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hu₀, add_sub_cancel_left,
      ← hterm u₀ hu₀]
    exact Valuation.map_sum_lt _ h0 hlt

/-- Each monomial of `d` has a value at most the value of the sum. -/
theorem valuation_le_of_mem_support (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {d : G →₀ k} {u : G}
    (hu : u ∈ d.support) : W.valuation (φ u : Ω) ≤ W.valuation (eval φ d) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨u₀, -, hmax, heq, -⟩ := exists_dominant φ hk hinj hd
  rw [heq]
  exact hmax u hu

/-- The elements of the algebra `k[x^G]` are the finite sums of monomials. -/
theorem exists_eq_eval {z : Ω} (hz : z ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω))) :
    ∃ d : G →₀ k, eval φ d = z := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin k (Set.range fun u => (φ u : Ω))) := hz
  rw [Algebra.adjoin_eq_span] at h1
  have h2 : Submonoid.closure (Set.range fun u => (φ u : Ω)) =
      MonoidHom.mrange ((Units.coeHom Ω).comp φ) := by
    rw [← Submonoid.closure_eq (MonoidHom.mrange ((Units.coeHom Ω).comp φ)),
      MonoidHom.coe_mrange]
    rfl
  rw [h2, MonoidHom.coe_mrange] at h1
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨d, by rw [← hd]; rfl⟩

end MonomialSum

open MonomialSum

/-! ### The approximation of the union base -/

section Approx

variable {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω}
  {G : Type*} [Group G] {φ : G →* Ωˣ}

/-- Strict monotonicity of the multiplication by a nonzero value. -/
theorem valuation_mul_lt {a b c : Ω} (ha : a ≠ 0) (h : W.valuation b < W.valuation c) :
    W.valuation (a * b) < W.valuation (a * c) := by
  rw [map_mul, map_mul]
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha))

/-- **The inverse of a finite sum** (Volume 9, Lemma 5.4.2, part 1 of the handbook, the step that this file needs). Let the value group be archimedean. Let `Q ≠ 0` be a finite sum of monomials. Then `Q⁻¹` is a limit of finite sums of monomials. Write `Q = m (1 + ε)` with the dominant term `m` of `Q`, so `v(ε) < 1`. The partial sums of the geometric series of `-ε` converge to `(1 + ε)⁻¹`. -/
theorem exists_valuation_inv_sub_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {Q y : Ω}
    (hQ : Q ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω))) (hQ0 : Q ≠ 0) (hy : y ≠ 0) :
    ∃ z ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω)), W.valuation (Q⁻¹ - z) < W.valuation y := by
  set R := Algebra.adjoin k (Set.range fun u => (φ u : Ω)) with hR
  have hmono : ∀ u, (φ u : Ω) ∈ R := fun u => Algebra.subset_adjoin ⟨u, rfl⟩
  obtain ⟨d, rfl⟩ := exists_eq_eval φ hQ
  have hd : d ≠ 0 := by
    rintro rfl
    exact hQ0 (by simp [eval])
  obtain ⟨u₀, hu₀, -, hval, hlt⟩ := exists_dominant φ hk hinj hd
  have hc₀ : d u₀ ≠ 0 := Finsupp.mem_support_iff.1 hu₀
  set m : Ω := algebraMap k Ω (d u₀) * (φ u₀ : Ω) with hm
  have hm0 : m ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc₀) (Units.ne_zero _)
  have hvm : W.valuation m = W.valuation (φ u₀ : Ω) := by
    rw [hm, map_mul, hk _ hc₀, one_mul]
  have hminv : m⁻¹ ∈ R := by
    have : m⁻¹ = algebraMap k Ω (d u₀)⁻¹ * (φ u₀⁻¹ : Ω) := by
      rw [hm, mul_inv, map_inv₀, map_inv, Units.val_inv_eq_inv_val]
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hmono _)
  set ε : Ω := (eval φ d - m) * m⁻¹ with hε
  have hεR : ε ∈ R := mul_mem (sub_mem hQ (mul_mem (Subalgebra.algebraMap_mem _ _) (hmono _))) hminv
  have hε1 : W.valuation ε < 1 := by
    by_contra hge
    have h1 : W.valuation m ≤ W.valuation ε * W.valuation m :=
      le_mul_of_one_le_left' (not_lt.1 hge)
    have h2 : W.valuation ε * W.valuation m = W.valuation (eval φ d - m) := by
      rw [← map_mul, hε, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    rw [h2, hvm] at h1
    exact (lt_irrefl _ (hlt.trans_le h1))
  have hQm : eval φ d * m⁻¹ = 1 + ε := by
    rw [hε, sub_mul, mul_inv_cancel₀ hm0]
    ring
  obtain ⟨N, hN⟩ := harch ε (eval φ d * y) hε1 (mul_ne_zero hQ0 hy)
  refine ⟨m⁻¹ * ∑ i ∈ Finset.range N, (-ε) ^ i,
    mul_mem hminv (sum_mem fun i _ => pow_mem (neg_mem hεR) i), ?_⟩
  have hgeom := mul_neg_geom_sum (-ε) N
  have heq : (eval φ d)⁻¹ - m⁻¹ * ∑ i ∈ Finset.range N, (-ε) ^ i =
      (eval φ d)⁻¹ * (-ε) ^ N := by
    have h1 : (eval φ d)⁻¹ - m⁻¹ * ∑ i ∈ Finset.range N, (-ε) ^ i =
        (eval φ d)⁻¹ * (1 - (eval φ d * m⁻¹) * ∑ i ∈ Finset.range N, (-ε) ^ i) := by
      field_simp
    rw [h1, hQm, show (1 : Ω) + ε = 1 - -ε by ring, hgeom, sub_sub_cancel]
  rw [heq]
  have h3 : W.valuation ((-ε) ^ N) < W.valuation (eval φ d * y) := by
    rwa [map_pow, Valuation.map_neg]
  have h4 := valuation_mul_lt (W := W) (inv_ne_zero hQ0) h3
  rwa [← mul_assoc, inv_mul_cancel₀ hQ0, one_mul] at h4

/-- **The fractions of finite sums** (Volume 9, Lemma 5.4.2, part 1 of the handbook, the step that this file needs). Let the value group be archimedean. Then each element of `k(x^G)` is a limit of finite sums of monomials. -/
theorem exists_valuation_sub_lt_of_mem_adjoin
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {c y : Ω}
    (hc : c ∈ adjoin k (Set.range fun u => (φ u : Ω))) (hy : y ≠ 0) :
    ∃ z ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω)), W.valuation (c - z) < W.valuation y := by
  have hy0 : 0 < W.valuation y := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)
  obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_adjoin_iff_div.1 hc
  by_cases hQ0 : Q = 0
  · exact ⟨0, zero_mem _, by rwa [hQ0, div_zero, sub_zero, map_zero]⟩
  by_cases hP0 : P = 0
  · exact ⟨0, zero_mem _, by rwa [hP0, zero_div, sub_zero, map_zero]⟩
  obtain ⟨z, hz, hlt⟩ := exists_valuation_inv_sub_lt harch hk hinj hQ hQ0
    (mul_ne_zero hy (inv_ne_zero hP0))
  refine ⟨P * z, mul_mem hP hz, ?_⟩
  have h1 := valuation_mul_lt (W := W) hP0 hlt
  rwa [mul_sub, ← div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hP0, mul_one] at h1

variable [IsAlgClosed Ω]

/-- **The approximation of the union base** (Volume 9, Lemma 5.4.2, part 1 of the handbook, the step that this file needs, and Lemma 4.5.1). Let the value group be archimedean. Then each element of `B = h(k(x^G))` is a limit of finite sums of monomials with coefficients in `k`. -/
theorem exists_valuation_sub_lt_of_mem_unionBase
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {b y : Ω}
    (hb : b ∈ unionBase k W φ) (hy : y ≠ 0) :
    ∃ z ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω)), W.valuation (b - z) < W.valuation y := by
  obtain ⟨c, hc, hbc⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hb hy
  obtain ⟨z, hz, hcz⟩ := exists_valuation_sub_lt_of_mem_adjoin harch hk hinj hc hy
  refine ⟨z, hz, ?_⟩
  have h : b - z = (b - c) + (c - z) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hbc hcz

end Approx

/-! ### The values and the residues of `K^h` -/

section Values

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The nonzero elements of `k` have the value 1. -/
theorem valuation_algebraMap_eq_one (hS : IsT2Setting r k K Ω V W) {e : k} (he : e ≠ 0) :
    W.valuation (algebraMap k Ω e) = 1 := by
  have h1 : V.valuation (algebraMap k K e) = 1 := by
    rw [IsScalarTower.algebraMap_apply k V K]
    exact (V.valuation_eq_one_iff _).1 ((IsUnit.mk0 e he).map (algebraMap k V))
  rw [IsScalarTower.algebraMap_apply k K Ω]
  exact (valuation_eq_one_iff_of_comap_eq hS.comap_eq _).1 h1

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [IsScalarTower k V K] in
/-- Distinct monomials have distinct values. -/
theorem injective_valuation_monomial (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) : Function.Injective fun u => W.valuation (φ u : Ω) := by
  intro u u' h
  obtain ⟨a, ha⟩ := V.valuation_surjective (u : V.ValueGroup)
  obtain ⟨a', ha'⟩ := V.valuation_surjective (u' : V.ValueGroup)
  have h1 : W.valuation (algebraMap K Ω a) = W.valuation (algebraMap K Ω a') := by
    rw [← hφ.valuation_eq u a ha, ← hφ.valuation_eq u' a' ha']
    exact h
  have h2 := (valuation_eq_iff_of_comap_eq hS.comap_eq a a').2 h1
  rw [ha, ha'] at h2
  exact Units.ext h2

omit [IsScalarTower k V K] in
/-- **The values of `K^h`** (Volume 9, Lemma 4.5.1 of the handbook). Each nonzero `z ∈ K^h` has the value of a monomial `x^u`. -/
theorem exists_valuation_eq_monomial (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (hz0 : z ≠ 0) :
    ∃ u : V.ValueGroupˣ, W.valuation z = W.valuation (φ u : Ω) := by
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt hS _ hz hz0
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hlt' : W.valuation (algebraMap K Ω a - z) < W.valuation z := by
    rw [Valuation.map_sub_swap]
    exact hlt
  have heq : W.valuation (algebraMap K Ω a) = W.valuation z := Valuation.map_eq_of_sub_lt _ hlt'
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at heq
    exact hz0 ((W.valuation.zero_iff).1 heq.symm)
  refine ⟨Units.mk0 (V.valuation a) ((V.valuation.ne_zero_iff).2 ha), ?_⟩
  rw [hφ.valuation_eq _ a rfl, heq]

/-- **The residues of `K^h`** (Volume 9, Lemma 4.5.1 of the handbook). Each `z ∈ K^h` of value `1` has the residue of an element of `k`. -/
theorem exists_valuation_sub_algebraMap_lt_one (hS : IsT2Setting r k K Ω V W) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (h1 : W.valuation z = 1) : ∃ e : k, W.valuation (z - algebraMap k Ω e) < 1 := by
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt hS _ hz one_ne_zero
  rw [map_one] at hlt
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hlt' : W.valuation (algebraMap K Ω a - z) < W.valuation z := by
    rw [Valuation.map_sub_swap, h1]
    exact hlt
  have heq : W.valuation (algebraMap K Ω a) = 1 := (Valuation.map_eq_of_sub_lt _ hlt').trans h1
  have ha : V.valuation a = 1 := (valuation_eq_one_iff_of_comap_eq hS.comap_eq a).2 heq
  obtain ⟨e, he⟩ := T1LocalUniformization.exists_valuation_sub_lt_one hS.data.residue_surjective ha
  refine ⟨e, ?_⟩
  have h2 : W.valuation (algebraMap K Ω (a - algebraMap k K e)) < 1 := by
    have h3 := (valuation_lt_iff_of_comap_eq hS.comap_eq (a - algebraMap k K e) 1).1
      (by rwa [map_one])
    rwa [map_one, map_one] at h3
  have h3 : z - algebraMap k Ω e =
      (z - algebraMap K Ω a) + algebraMap K Ω (a - algebraMap k K e) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply k K Ω]
    ring
  rw [h3]
  exact Valuation.map_add_lt _ hlt h2

end Values

/-! ### The support of an element of `K^h` -/

section Support

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **The support of an element of `K^h`** (Volume 9, Lemma 5.5.1, part 2 of the handbook, with Lemma 3.55.15, part 4). In the setting of Section 5.4, let `w ∈ K^h` with `w ∉ B`. Then `w` has a support over the union base `B`. The proof is the greedy construction of the module documentation, with the approximation of `B` by finite sums of monomials. -/
theorem exists_isSupport_of_not_mem (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {w : Ω}
    (hw : w ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hwB : w ∉ unionBase k W φ) :
    ∃ (a : ℕ → V.ValueGroupˣ) (c : ℕ → k), IsSupport k W φ w a c := by
  classical
  have hk : ∀ e : k, e ≠ 0 → W.valuation (algebraMap k Ω e) = 1 := fun _ he =>
    valuation_algebraMap_eq_one hS he
  have hinj := injective_valuation_monomial hS hφ
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ,
      W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  -- One step of the greedy construction.
  have step : ∀ z : Ω, ∃ (u : V.ValueGroupˣ) (e : k),
      z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange → z ≠ 0 →
      e ≠ 0 ∧ W.valuation z = W.valuation (φ u : Ω) ∧
        W.valuation (z - algebraMap k Ω e * (φ u : Ω)) < W.valuation z := by
    intro z
    by_cases hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ∧ z ≠ 0
    · obtain ⟨u, hu⟩ := exists_valuation_eq_monomial hS hφ hz.1 hz.2
      have hφ0 : (φ u : Ω) ≠ 0 := Units.ne_zero _
      have hvφ : W.valuation (φ u : Ω) ≠ 0 := (W.valuation.ne_zero_iff).2 hφ0
      have hq1 : W.valuation (z / (φ u : Ω)) = 1 := by
        rw [map_div₀, hu, div_self hvφ]
      obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hS (div_mem hz.1 (hφ.mem u)) hq1
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [map_zero, sub_zero, hq1] at he
        exact lt_irrefl _ he
      refine ⟨u, e, fun _ _ => ⟨he0, hu, ?_⟩⟩
      have h1 : z - algebraMap k Ω e * (φ u : Ω) =
          (φ u : Ω) * (z / (φ u : Ω) - algebraMap k Ω e) := by
        field_simp
      rw [h1, map_mul, hu]
      calc W.valuation (φ u : Ω) * W.valuation (z / (φ u : Ω) - algebraMap k Ω e)
          < W.valuation (φ u : Ω) * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.2 hvφ)
        _ = W.valuation (φ u : Ω) := mul_one _
    · exact ⟨1, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose U E hUE using step
  obtain ⟨s, hs0, hsucc⟩ : ∃ s : ℕ → Ω, s 0 = 0 ∧ ∀ n,
      s (n + 1) = s n + algebraMap k Ω (E (w - s n)) * (φ (U (w - s n)) : Ω) :=
    ⟨fun n => Nat.rec 0 (fun _ sn => sn + algebraMap k Ω (E (w - sn)) * (φ (U (w - sn)) : Ω)) n,
      rfl, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → V.ValueGroupˣ, ∀ n, a n = U (w - s n) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → k, ∀ n, c n = E (w - s n) := ⟨_, fun _ => rfl⟩
  have hsucc' : ∀ n, s (n + 1) = s n + algebraMap k Ω (c n) * (φ (a n) : Ω) := fun n => by
    rw [hsucc, ha, hc]
  have hsum : ∀ n, s n = ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * (φ (a i) : Ω) := by
    intro n
    induction n with
    | zero => rw [hs0, Finset.sum_range_zero]
    | succ n ih => rw [hsucc', Finset.sum_range_succ, ← ih]
  have hsB : ∀ n, s n ∈ unionBase k W φ := fun n => by
    rw [hsum]
    exact sum_mem_unionBase φ a c n
  have hsKh : ∀ n, s n ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange :=
    fun n => by
      rw [hsum]
      exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _) (hφ.mem _)
  have hne : ∀ n, w - s n ≠ 0 := fun n h => hwB (by rw [sub_eq_zero.1 h]; exact hsB n)
  have key : ∀ n, c n ≠ 0 ∧ W.valuation (w - s n) = W.valuation (φ (a n) : Ω) ∧
      W.valuation (w - s (n + 1)) < W.valuation (w - s n) := fun n => by
    have h := hUE (w - s n) (sub_mem hw (hsKh n)) (hne n)
    rw [← ha, ← hc] at h
    rw [hsucc', ← sub_sub]
    exact h
  have hval : ∀ n, W.valuation (w - s n) = W.valuation (φ (a n) : Ω) := fun n => (key n).2.1
  have hanti : StrictAnti fun n => W.valuation (φ (a n) : Ω) :=
    strictAnti_nat_of_succ_lt fun n => by
      rw [← hval, ← hval]
      exact (key n).2.2
  have hainj : Function.Injective a := fun i j h =>
    hanti.injective (congrArg (fun u => W.valuation (φ u : Ω)) h)
  refine ⟨a, c, ⟨fun n => (key n).1, hanti, fun n => by rw [← hsum, hval], ?_⟩⟩
  -- The values go beyond the distance.
  intro b hb
  by_contra hcon
  have hcon' : ∀ n, W.valuation (w - b) ≤ W.valuation (φ (a n) : Ω) := fun n =>
    not_lt.1 fun h => hcon ⟨n, h⟩
  have hlt : ∀ n, W.valuation (w - b) < W.valuation (φ (a n) : Ω) := fun n =>
    (hcon' (n + 1)).trans_lt (hanti (Nat.lt_succ_self n))
  have hwb : w - b ≠ 0 := fun h => hwB (by rw [sub_eq_zero.1 h]; exact hb)
  obtain ⟨z, hz, hbz⟩ := exists_valuation_sub_lt_of_mem_unionBase harch hk hinj hb hwb
  have hwz : W.valuation (w - z) = W.valuation (w - b) := by
    apply Valuation.map_eq_of_sub_lt
    rwa [show w - z - (w - b) = b - z by ring]
  have hsz : ∀ n, W.valuation (s n - z) = W.valuation (φ (a n) : Ω) := fun n => by
    rw [show s n - z = -((w - s n) - (w - z)) by ring, Valuation.map_neg,
      Valuation.map_sub_eq_of_lt_left, hval]
    rw [hwz, hval]
    exact hlt n
  obtain ⟨F, rfl⟩ := exists_eq_eval φ hz
  -- Each value `a_i` is an exponent of `z`.
  have hsub : ∀ n, ∀ i < n, a i ∈ F.support := by
    intro n i hi
    by_contra hai
    let D : V.ValueGroupˣ →₀ k := (∑ j ∈ Finset.range n, Finsupp.single (a j) (c j)) - F
    have hD : eval φ D = s n - eval φ F := by
      simp only [D, eval, map_sub, map_sum, Finsupp.linearCombination_single, Algebra.smul_def]
      rw [hsum]
    have hDi : D (a i) = c i := by
      simp only [D, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.single_apply]
      rw [Finsupp.notMem_support_iff.1 hai, sub_zero, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [show a j ≠ a i from fun h => hji (hainj h)]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    have hmemD : a i ∈ D.support := Finsupp.mem_support_iff.2 (by rw [hDi]; exact (key i).1)
    have hle := valuation_le_of_mem_support φ hk hinj hmemD
    rw [hD, hsz] at hle
    exact absurd (hanti hi) (not_lt.2 hle)
  have hcard := Finset.card_le_card_of_injOn a
    (fun i hi => hsub (F.support.card + 1) i (Finset.mem_range.1 hi)) (fun i _ j _ h => hainj h)
  rw [Finset.card_range] at hcard
  omega

/-! ### The union base is algebraic over `k(x)` -/

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [IsScalarTower k V K] in
/-- **The union base is algebraic over `k(x)`** (Volume 9, Lemma 3.55.6, part 1, and Lemma 5.2.2 of the handbook). Let the values `g` of `x` be linearly independent over `ℤ`. Then each element of `B = h(k(x^G))` is algebraic over `k(x)`. For each `u ∈ G` there is `n ≠ 0` with `n u` in the lattice of the `g_i`, because the rational rank of `G` is `r`. So `(x^u)^n` is a product of powers of the `x_i`. The field `B` is algebraic over `k(x^G)`. -/
theorem isAlgebraic_of_mem_unionBase (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) (hli : LinearIndependent ℤ g) {b : Ω}
    (hb : b ∈ unionBase k W φ) :
    IsAlgebraic (adjoin k (Set.range fun i => algebraMap K Ω (x i))) b := by
  have hrank : Module.rank ℤ (Additive V.ValueGroupˣ) ≤ Fintype.card (Fin r) := by
    rw [← rationalRank_eq_rank_int, hS.data.rationalRank_eq, Fintype.card_fin]
  -- Each monomial is integral over `k(x)`.
  have hmono : ∀ u : V.ValueGroupˣ,
      IsAlgebraic (adjoin k (Set.range fun i => algebraMap K Ω (x i))) (φ u : Ω) := by
    intro u
    obtain ⟨n, hn, hmem⟩ := UnionBase.exists_nsmul_mem_lattice hli hrank (Additive.ofMul u)
    obtain ⟨d, hd⟩ := UnionBase.mem_lattice_iff.1 hmem
    have h1 : (φ u : Ω) ^ n = ∏ i, algebraMap K Ω (x i) ^ d i := by
      have h2 := congrArg (fun a : Additive V.ValueGroupˣ => ((φ (Additive.toMul a) : Ωˣ) : Ω)) hd
      simp only [toMul_sum, toMul_zsmul, toMul_nsmul, toMul_ofMul, map_prod, map_zpow, map_pow,
        Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hφ.apply_eq] at h2
      exact h2.symm
    have h3 : (φ u : Ω) ^ n ∈ adjoin k (Set.range fun i => algebraMap K Ω (x i)) := by
      rw [h1]
      exact prod_mem fun i _ => zpow_mem (subset_adjoin k _ (Set.mem_range_self i)) _
    have h4 : IsIntegral (adjoin k (Set.range fun i => algebraMap K Ω (x i))) ((φ u : Ω) ^ n) :=
      isIntegral_algebraMap (A := Ω)
        (x := (⟨_, h3⟩ : adjoin k (Set.range fun i => algebraMap K Ω (x i))))
    exact (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) h4).isAlgebraic
  -- The element `b` is algebraic over `k(x^G)`.
  have hb' : IsAlgebraic (adjoin k (Set.range fun u => (φ u : Ω))) b :=
    (mem_separableClosure_iff.1 (henselizationOver_le_separableClosure
      (F := adjoin k (Set.range fun u => (φ u : Ω))) W.valuation.valuationSubring hb)).isIntegral.isAlgebraic
  rw [IntermediateField.isAlgebraic_adjoin_iff] at hb' ⊢
  refine hb'.adjoin_of_forall_isAlgebraic fun y hy => ?_
  obtain ⟨u, rfl⟩ := hy.1
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (hmono u)

end Support

/-! ### The two hypotheses -/

/-- **The support sequence** (Volume 9, Lemma 5.5.1, part 2 of the handbook, with Lemma 5.4.2 and Lemma 4.5.2). The named hypothesis B8 of Target T2 holds. The coordinate `θ` lies in `K^h` and is transcendental over `B`, so `θ ∉ B`, and `exists_isSupport_of_not_mem` applies. -/
theorem supportSequence_holds (p r : ℕ) : SupportSequence.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ θ _ hφ hθ
  refine exists_isSupport_of_not_mem hS hφ hθ.mem fun hB => ?_
  exact hθ.transcendental (isAlgebraic_algebraMap (⟨θ, hB⟩ : unionBase k W φ))

/-- **The complete support** (Volume 9, Lemma 3.55.15, part 4 of the handbook, with part 1 of the proof of Corollary 5.9.4). The named hypothesis B4 of Target T2 holds. The element `t'` lies in `K`. It is not in `B`, because `B` is algebraic over `k(x)` (`isAlgebraic_of_mem_unionBase`) and `t'` is transcendental over `k(x)`. The hypothesis that `t'` is a limit of elements of `B` is not used. -/
theorem completeSupport_holds (p r : ℕ) : CompleteSupport.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ t' hM hφ hind _
  refine exists_isSupport_of_not_mem hS hφ
    ((isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨t', rfl⟩))
    fun hB => ?_
  have hli : LinearIndependent ℤ g := by
    rcases CharP.char_is_prime_or_zero k p with hp | rfl
    · exact UnionBase.linearIndependent_of_isIndependentModP hp.two_le hM.independent
    · rw [Fintype.linearIndependent_iff]
      intro d hd i
      have h := hM.independent d 0 (by rw [hd, zero_smul])
      simpa using h i
  have htr : Transcendental (adjoin k (Set.range fun i => algebraMap K Ω (x i)))
      (algebraMap K Ω t') := by
    have h := hind.map' (f := IsScalarTower.toAlgHom k K Ω) (algebraMap K Ω).injective
    have he : ((IsScalarTower.toAlgHom k K Ω) ∘ fun o : Option (Fin r) => o.elim t' x) =
        fun o => o.elim (algebraMap K Ω t') (fun i => algebraMap K Ω (x i)) := by
      funext o
      cases o <;> rfl
    rw [he] at h
    exact transcendental_adjoin_of_algebraicIndependent h
  exact htr (isAlgebraic_of_mem_unionBase hS hφ hli hB)

end T2SupportSequence

end Singularity
