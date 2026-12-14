/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricMonomialIdealPow
import Singularity.Scheme.ToricNormalFan

/-!
# The charts of the normalized blowup of a monomial ideal

Step 2 of the proof of Proposition 6.4.6(2) of Volume 10 of the handbook, at the level of exponents. Let `A` be a domain, `σ = ⟨s⟩` a rational polyhedral cone and `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ A[S_σ]` a monomial ideal (`Singularity.Toric.monomialIdeal`), with the cones `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` of Step 1 (`Singularity.Toric.normalCone`). The normalization of the chart `A[S_σ][I/χ^{a_j}]` of the blowup is `C_j' = {g/χ^{n a_j} : n ≥ 0, g ∈ closure(I^n)}`, and the book shows `C_j' = A[S_{τ_j}]`. The monomials of `C_j'` are the `χ^m` with `χ^{m + n a_j} ∈ closure(I^n)` for some `n`, and the claim on exponents is that these `m` are exactly the lattice points of `τ_j^∨`:

* `m ∈ S_{τ_j}` if and only if `m + n a_j` lies in `n P` for some `n ≥ 0`, where `P` is the Newton polyhedron of `I` (`Singularity.Toric.mem_monoid_normalCone_iff_exists_isNewtonPoint`);
* `m ∈ S_{τ_j}` if and only if `χ^{m + n a_j}` is integral over `I^n` for some `n ≥ 0` (`Singularity.Toric.mem_monoid_normalCone_iff`).

## The proof

If `m + n a_j ∈ n P`, then for `u ∈ τ_j` some `i` has `n a_i(u) ≤ m(u) + n a_j(u)`, and `a_j(u) ≤ a_i(u)`, so `m(u) ≥ 0` (`Singularity.Toric.mem_monoid_normalCone_of_isNewtonPoint`).

For the converse the book uses `τ_j^∨ = C_j = σ^∨ + ℝ_{≥0}(a_i - a_j)`, by (C1). Here Farkas' lemma over `ℚ` (`Singularity.Toric.farkas_finset`) is applied to a finite generating set `G` of `S_σ` (Gordan's lemma, `Singularity.Toric.fg_monoid`) together with the `a_i - a_j`, and to `m` (`Singularity.Toric.exists_isNewtonPoint_of_mem_monoid_normalCone`). If `m` is not a nonnegative rational combination of them, then after clearing denominators there is an integer `Z` that is `≥ 0` on `S_σ`, so `Z ∈ σ` (`Singularity.Toric.toReal_mem_cone_of_forall_monoid`), with `a_j(Z) ≤ a_i(Z)` for all `i`, so `Z ∈ τ_j`, and `m(Z) < 0`, against `m ∈ S_{τ_j}`. Otherwise `m = ∑_v c_v v` with `c_v ≥ 0`. For `u ∈ σ` let `a_i(u)` be the smallest of the `a_k(u)` and `g = a_i(u) - a_j(u) ≤ 0`; every `v` in the family has `v(u) ≥ g`, so `m(u) ≥ (∑_v c_v) g ≥ n g` for every integer `n ≥ ∑_v c_v`, that is `n a_i(u) ≤ m(u) + n a_j(u)`.

By part 1 for `I^n` (`Singularity.Toric.isNewtonPoint_nsmul_of_mem_integralClosurePow`) the exponents of the elements of `closure(I^n)` lie in `n P`, and conversely for a lattice point `x ∈ n P` the monomial `χ^x` is integral over `I^n` (`Singularity.Toric.single_mem_integralClosurePow_of_isNewtonPoint`): with `d x = ∑_k c_k n a_k + w`, `χ^x` is a root of `X^d - χ^{d x}` and `χ^{d x} ∈ I^{n d}`.

## What is not proved

The ring isomorphism `C_j' ≅ A[S_{τ_j}]`, with `C_j'` the normalization of the chart by Proposition 6.2.9(1), is `Singularity.Toric.integralClosureEquivMonoidAlgebra` in `Singularity.Scheme.ToricNormalizedChart`. Step 3, the gluing of the charts into `X_{Σ_I}`, is not formalized, so the isomorphism `Bl^ν_I U_σ ≅ X_{Σ_I}` of part 2 is not in Lean.
-/

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r q : ℕ} {s : Finset (Fin r → ℤ)}

section Exponents

/-- The real vector of `n • v` is `n` times the real vector of `v`. -/
theorem toReal_nsmul (n : ℕ) (v : Fin r → ℤ) : toReal (n • v) = (n : ℝ) • toReal v := by
  funext i
  simp [toReal]

/-- The value of `m + n a_j` at `u` is `m(u) + n a_j(u)`. -/
theorem toReal_add_nsmul_dotProduct (m b : Fin r → ℤ) (n : ℕ) (u : Fin r → ℝ) :
    toReal (m + n • b) ⬝ᵥ u = toReal m ⬝ᵥ u + n * (toReal b ⬝ᵥ u) := by
  rw [toReal_add, toReal_nsmul, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- A lattice point of the Newton polyhedron of exponents in `S_σ` lies in `S_σ`. -/
theorem mem_monoid_of_isNewtonPoint {a : Fin q → Fin r → ℤ} (ha : ∀ i, a i ∈ monoid (cone s))
    {x : Fin r → ℤ} (hx : IsNewtonPoint (cone s) a x) : x ∈ monoid (cone s) :=
  mem_dual.mpr fun u hu => by
    obtain ⟨i, hi⟩ := hx u hu
    exact (mem_dual.mp (ha i) u hu).trans hi

/-- **Proposition 6.4.6(2), Step 2**, the easy inclusion: if `m + n a_j` lies in `n P` for some `n`, then `m ∈ S_{τ_j}`. -/
theorem mem_monoid_normalCone_of_isNewtonPoint {a : Fin q → Fin r → ℤ} {j : Fin q}
    {m : Fin r → ℤ} {n : ℕ} (h : IsNewtonPoint (cone s) (fun i => n • a i) (m + n • a j)) :
    m ∈ monoid (normalCone (cone s) a j) :=
  mem_dual.mpr fun u hu => by
    obtain ⟨hu, hmin⟩ := mem_normalCone.mp hu
    obtain ⟨i, hi⟩ := h u hu
    rw [toReal_add_nsmul_dotProduct, toReal_nsmul, smul_dotProduct, smul_eq_mul] at hi
    have := mul_le_mul_of_nonneg_left (hmin i) (Nat.cast_nonneg (α := ℝ) n)
    linarith

/-- **Proposition 6.4.6(2), Step 2**, the main inclusion: for `m ∈ S_{τ_j}` there is `n` with `m + n a_j ∈ n P`. This is `τ_j^∨ = σ^∨ + ℝ_{≥0}(a_i - a_j)` at lattice points, through Farkas' lemma. -/
theorem exists_isNewtonPoint_of_mem_monoid_normalCone {a : Fin q → Fin r → ℤ} {j : Fin q}
    {m : Fin r → ℤ} (hm : m ∈ monoid (normalCone (cone s) a j)) :
    ∃ n : ℕ, IsNewtonPoint (cone s) (fun i => n • a i) (m + n • a j) := by
  classical
  obtain ⟨G₀, hG, hG₀⟩ := AddMonoid.fg_iff.1 (fg_monoid s)
  set T : Finset (Fin r → ℤ) :=
    hG₀.toFinset.image Subtype.val ∪ Finset.univ.image fun i => a i - a j with hT
  have hTG : ∀ w ∈ G₀, (w : Fin r → ℤ) ∈ T := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hG₀.mem_toFinset.2 hw, rfl⟩)
  have hTa : ∀ i, a i - a j ∈ T := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
  by_cases h : ∃ c : (Fin r → ℤ) → ℚ, (∀ v ∈ T, 0 ≤ c v) ∧ toRat m = ∑ v ∈ T, c v • toRat v
  · obtain ⟨c, hc, hcm⟩ := h
    have hreal : toReal m = ∑ v ∈ T, (c v : ℝ) • toReal v := by
      funext i
      have h' := congrArg (fun w : Fin r → ℚ => ((w i : ℚ) : ℝ)) hcm
      simp only [toRat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_intCast] at h'
      simpa [toReal, Finset.sum_apply] using h'
    refine ⟨⌈∑ v ∈ T, c v⌉₊, fun u hu => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => toReal (a i) ⬝ᵥ u)
      ⟨j, Finset.mem_univ j⟩
    set g := toReal (a i) ⬝ᵥ u - toReal (a j) ⬝ᵥ u with hg
    have hg0 : g ≤ 0 := by linarith [hi j (Finset.mem_univ j)]
    have hv : ∀ v ∈ T, g ≤ toReal v ⬝ᵥ u := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
        exact hg0.trans (mem_dual.mp w.2 u hu)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
        rw [toReal_sub', sub_dotProduct]
        linarith [hi k (Finset.mem_univ k)]
    have hsum : (∑ v ∈ T, (c v : ℝ)) * g ≤ toReal m ⬝ᵥ u := by
      rw [hreal, sum_dotProduct, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv' => ?_
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hv v hv') (by exact_mod_cast hc v hv')
    have hn : (∑ v ∈ T, (c v : ℝ)) ≤ ((⌈∑ v ∈ T, c v⌉₊ : ℕ) : ℝ) := by
      have h1 : ((∑ v ∈ T, c v : ℚ) : ℝ) ≤ ((⌈∑ v ∈ T, c v⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_ceil (∑ v ∈ T, c v)
      rwa [Rat.cast_sum] at h1
    have h2 := mul_le_mul_of_nonpos_right hn hg0
    refine ⟨i, ?_⟩
    rw [toReal_add_nsmul_dotProduct, toReal_nsmul, smul_dotProduct, smul_eq_mul]
    rw [hg] at h2
    linarith
  · obtain ⟨Y, hY, hYm⟩ := farkas_finset T toRat (toRat m) fun c hc heq => h ⟨c, hc, heq⟩
    obtain ⟨d, hd, Z, hZ⟩ := exists_intCast_eq_nat_mul Finset.univ Y
    have hcast : ∀ v : Fin r → ℤ, ((Z ⬝ᵥ v : ℤ) : ℚ) = d * (Y ⬝ᵥ toRat v) := fun v => by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hZ _ (Finset.mem_univ _), toRat,
        Finset.mul_sum, mul_assoc]
    have hTZ : ∀ v ∈ T, 0 ≤ Z ⬝ᵥ v := fun v hv => by
      have : (0 : ℚ) ≤ ((Z ⬝ᵥ v : ℤ) : ℚ) := by
        rw [hcast]
        exact mul_nonneg (Nat.cast_nonneg _) (hY v hv)
      exact_mod_cast this
    have hZs : ∀ w ∈ monoid (cone s), 0 ≤ w ⬝ᵥ Z := by
      have key : ∀ y ∈ AddSubmonoid.closure G₀, 0 ≤ (y : Fin r → ℤ) ⬝ᵥ Z := fun y hy => by
        induction hy using AddSubmonoid.closure_induction with
        | mem x hx => rw [dotProduct_comm]; exact hTZ _ (hTG x hx)
        | zero => simp
        | add x y _ _ hx hy =>
          rw [AddSubmonoid.coe_add, add_dotProduct]
          exact add_nonneg hx hy
      exact fun w hw => key ⟨w, hw⟩ (by rw [hG]; exact AddSubmonoid.mem_top _)
    have hZτ : toReal Z ∈ normalCone (cone s) a j := by
      refine mem_normalCone.mpr ⟨toReal_mem_cone_of_forall_monoid hZs, fun i => ?_⟩
      have h1 := hTZ _ (hTa i)
      rw [dotProduct_sub, sub_nonneg] at h1
      rw [toReal_dotProduct, toReal_dotProduct, dotProduct_comm (a j), dotProduct_comm (a i)]
      exact_mod_cast h1
    have h1 : 0 ≤ toReal m ⬝ᵥ toReal Z := mem_dual.mp hm _ hZτ
    rw [toReal_dotProduct, dotProduct_comm] at h1
    have h2 : ((Z ⬝ᵥ m : ℤ) : ℚ) < 0 := by
      rw [hcast]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hd) hYm
    have h3 : (0 : ℚ) ≤ ((Z ⬝ᵥ m : ℤ) : ℚ) := by exact_mod_cast h1
    linarith

/-- **Proposition 6.4.6(2), Step 2**, on exponents: `S_{τ_j} = ⋃_n (n (P - a_j) ∩ M)`. A lattice point `m` lies in `τ_j^∨` if and only if `m + n a_j` lies in `n P` for some `n ≥ 0`. -/
theorem mem_monoid_normalCone_iff_exists_isNewtonPoint {a : Fin q → Fin r → ℤ} {j : Fin q}
    {m : Fin r → ℤ} : m ∈ monoid (normalCone (cone s) a j) ↔
      ∃ n : ℕ, IsNewtonPoint (cone s) (fun i => n • a i) (m + n • a j) :=
  ⟨exists_isNewtonPoint_of_mem_monoid_normalCone, fun ⟨_, h⟩ =>
    mem_monoid_normalCone_of_isNewtonPoint h⟩

end Exponents

section MonomialIdeal

variable {A : Type u} [CommRing A]

/-- **Proposition 6.4.6(1)** for `I^n`: for a lattice point `x ∈ S_σ` of `n P`, `χ^x` is integral over `I^n`. With `d x = ∑_k c_k n a_k + w`, `χ^x` is a root of `X^d - χ^{d x}` and `χ^{d x} = χ^w ∏_k (χ^{a_k})^{c_k n} ∈ I^{n d}`. -/
theorem single_mem_integralClosurePow_of_isNewtonPoint (a : Fin q → monoid (cone s)) (n : ℕ)
    {x : monoid (cone s)} (hx : IsNewtonPoint (cone s) (fun k => n • (a k : Fin r → ℤ)) x) :
    AddMonoidAlgebra.single x (1 : A) ∈ Algebra.integralClosurePow (monomialIdeal A a) n := by
  classical
  obtain ⟨d, hd, c, hc, hw⟩ := exists_nsmul_sub_sum_mem_monoid hx
  set w : monoid (cone s) := ⟨_, hw⟩
  have hdx : d • x = w + ∑ k, (c k * n) • a k := Subtype.ext (by
    simp only [w, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_finsetSum,
      mul_smul, sub_add_cancel])
  have hprod : ∀ t : Finset (Fin q), AddMonoidAlgebra.single (∑ k ∈ t, (c k * n) • a k) (1 : A) =
      ∏ k ∈ t, AddMonoidAlgebra.single (a k) (1 : A) ^ (c k * n) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddMonoidAlgebra.one_def]
    | insert k t hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk, ← ih, AddMonoidAlgebra.single_pow, one_pow,
        AddMonoidAlgebra.single_mul_single, one_mul]
  have hsum : ∑ k, c k * n = n * d := by rw [← Finset.sum_mul, hc, mul_comm]
  have hpow : AddMonoidAlgebra.single x (1 : A) ^ d ∈ monomialIdeal A a ^ (n * d) := by
    rw [AddMonoidAlgebra.single_pow, one_pow, hdx, ← mul_one (1 : A),
      ← AddMonoidAlgebra.single_mul_single, hprod, ← hsum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.mul_mem_left _ _
      (Ideal.prod_mem_prod fun k _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self k)) _)
  refine Algebra.mem_integralClosurePow_of_eq_zero d
    (fun k => if k = 0 then -AddMonoidAlgebra.single x (1 : A) ^ d else 0) (fun k _ => ?_) ?_
  · split_ifs with h
    · rw [h, Nat.sub_zero]
      exact neg_mem (Algebra.pow_le_integralClosurePow _ _ hpow)
    · exact zero_mem _
  · rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [ite_eq_right hk, zero_mul])
      (fun h => absurd (Finset.mem_range.2 hd) h), ite_eq_left rfl, pow_zero, mul_one, add_neg_cancel]

/-- **Proposition 6.4.6(2), Step 2**: `C_j' = A[S_{τ_j}]` on monomials. A lattice point `m` lies in `S_{τ_j}` if and only if, for some `n ≥ 0`, `m + n a_j` lies in `S_σ` and `χ^{m + n a_j}` is integral over `I^n`, that is `χ^m = χ^{m + n a_j}/χ^{n a_j}` is a monomial of `C_j' = {g/χ^{n a_j} : g ∈ closure(I^n)}`. -/
theorem mem_monoid_normalCone_iff [IsDomain A] (a : Fin q → monoid (cone s)) (j : Fin q)
    {m : Fin r → ℤ} :
    m ∈ monoid (normalCone (cone s) (fun i => (a i : Fin r → ℤ)) j) ↔
      ∃ (n : ℕ) (y : monoid (cone s)), (y : Fin r → ℤ) = m + n • (a j : Fin r → ℤ) ∧
        AddMonoidAlgebra.single y (1 : A) ∈ Algebra.integralClosurePow (monomialIdeal A a) n := by
  constructor
  · intro hm
    obtain ⟨n, hn⟩ := exists_isNewtonPoint_of_mem_monoid_normalCone hm
    have hy := mem_monoid_of_isNewtonPoint (fun i => nsmul_mem (a i).2 n) hn
    exact ⟨n, ⟨_, hy⟩, rfl, single_mem_integralClosurePow_of_isNewtonPoint a n hn⟩
  · rintro ⟨n, y, hy, hmem⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_smul, add_zero] at hy
      exact monoid_anti (normalCone_le j) (hy ▸ y.2)
    · have hx : y ∈ (AddMonoidAlgebra.single y (1 : A)).coeff.support := by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
        exact Finset.mem_singleton_self y
      have h := isNewtonPoint_nsmul_of_mem_integralClosurePow a hn hmem hx
      rw [hy] at h
      exact mem_monoid_normalCone_of_isNewtonPoint h

end MonomialIdeal

end Toric

end Singularity
