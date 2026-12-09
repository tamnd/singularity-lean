/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricMonomialIdeal

/-!
# Proposition 6.4.6(3): powers of integrally closed monomial ideals in two variables

Proposition 6.4.6(3) of Volume 10 of the handbook, first claim. Let `A` be a domain, `σ = ℝ²_{≥0}` (the cone of `Singularity.Toric.planeBasis`), so that `A[S_σ] = A[x, y]`, and let `I = (χ^{a_1}, ..., χ^{a_q})` be a monomial ideal (`Singularity.Toric.monomialIdeal`). If `I` is integrally closed, then every power `I^n` is integrally closed: `Singularity.Toric.integralClosurePow_monomialIdeal_eq_pow`. The book takes `A = k` a field; the proof here works over any domain.

## The proof

The book deduces the claim from Zariski's theorem that products of integrally closed ideals of a two dimensional regular local ring are integrally closed [ZS2, Appendix 5], [HS, Theorem 14.4.4]. For monomial ideals the proof here is direct and combinatorial, and uses neither Zariski's theorem nor part 2.

* By part 1 applied to the generators `n a_j` of `I^n`, every exponent `x` of an element of the integral closure of `I^n` satisfies `x(u) ≥ n h(u)` on `σ` (`Singularity.Toric.isNewtonPoint_nsmul_of_mem_integralClosurePow`), so `d x = ∑_j c_j n a_j + w` with `∑_j c_j = d ≥ 1` and `w ≥ 0`.
* In the plane, a point of `conv(n a_1, ..., n a_q) + ℝ²_{≥0}` lies in the region `n W(a_i, a_k)` of one pair of generators, where `W(A, B)` is the set of `x` with `x_0 ≥ A_0`, `x_1 ≥ B_1` and `x` above the line through `A` and `B` (`Singularity.Toric.InWedge`, `Singularity.Toric.exists_inWedge`). This comes from a choice of the steepest generator below the barycentre (`Singularity.Toric.exists_pair`).
* For `n ≥ 2`, if `x ∈ n W(A, B)` then `x - A` or `x - B` lies in `(n - 1) W(A, B)` (`Singularity.Toric.inWedge_step`).
* The lattice points of `W(a_i, a_k)` lie in the Newton polyhedron of `I` (`Singularity.Toric.isNewtonPoint_of_inWedge`), so their monomials lie in `Ī = I`. By induction on `n`, the monomials of the lattice points of `n W(a_i, a_k)` lie in `I^n` (`Singularity.Toric.single_mem_pow_of_inWedge`).

## What is not proved

The second claim of part 3, `Bl_I A² = X_{Σ_I}`, is not in this file: it is `Singularity.Toric.planeBlowupIso` in `Singularity.Scheme.ToricPlaneBlowup`.
-/

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {q : ℕ}

section Plane

/-- The generators `e_1, e_2` of the cone `σ = ℝ²_{≥0}`, whose monoid algebra is the polynomial ring in two variables. -/
def planeBasis : Finset (Fin 2 → ℤ) := {![1, 0], ![0, 1]}

theorem nonneg_of_mem_cone_planeBasis {u : Fin 2 → ℝ} (hu : u ∈ cone planeBasis) :
    0 ≤ u 0 ∧ 0 ≤ u 1 := by
  refine Submodule.span_induction (p := fun v _ => 0 ≤ v 0 ∧ 0 ≤ v 1) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, planeBasis, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [toReal]
  · simp
  · rintro x y - - ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    exact ⟨add_nonneg hx0 hy0, add_nonneg hx1 hy1⟩
  · rintro c x - ⟨hx0, hx1⟩
    simp only [Pi.smul_apply]
    exact ⟨mul_nonneg c.2 hx0, mul_nonneg c.2 hx1⟩

/-- The monoid `S_σ` of `σ = ℝ²_{≥0}` is `ℕ²`. -/
theorem mem_monoid_planeBasis {x : Fin 2 → ℤ} :
    x ∈ monoid (cone planeBasis) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro hx
    have h0 := hx (toReal ![1, 0]) (Submodule.subset_span ⟨_, by simp [planeBasis], rfl⟩)
    have h1 := hx (toReal ![0, 1]) (Submodule.subset_span ⟨_, by simp [planeBasis], rfl⟩)
    simp only [toReal, dotProduct, Fin.sum_univ_two] at h0 h1
    norm_num at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ u hu
    obtain ⟨hu0, hu1⟩ := nonneg_of_mem_cone_planeBasis hu
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h0) hu0) (mul_nonneg (by exact_mod_cast h1) hu1)

/-- The region `W(A, B)` of the points `x` with `x_0 ≥ A_0`, `x_1 ≥ B_1` and `x` on the upper right of the line through `A` and `B`. -/
def InWedge (A B x : Fin 2 → ℤ) : Prop :=
  A 0 ≤ x 0 ∧ B 1 ≤ x 1 ∧ 0 ≤ (A 1 - B 1) * (x 0 - A 0) + (B 0 - A 0) * (x 1 - A 1)

theorem mem_monoid_of_inWedge {A B y : Fin 2 → ℤ} (n : ℕ) (hA : A ∈ monoid (cone planeBasis))
    (hB : B ∈ monoid (cone planeBasis)) (hy : InWedge (n • A) (n • B) y) :
    y ∈ monoid (cone planeBasis) := by
  rw [mem_monoid_planeBasis] at hA hB ⊢
  obtain ⟨hy0, hy1, -⟩ := hy
  simp only [Pi.smul_apply, nsmul_eq_mul] at hy0 hy1
  exact ⟨(mul_nonneg (Nat.cast_nonneg n) hA.1).trans hy0, (mul_nonneg (Nat.cast_nonneg n) hB.2).trans hy1⟩

/-- A lattice point of `W(a_i, a_k)` lies in the Newton polyhedron of `a`: for `u ≥ 0`, either `a_i(u) ≤ x(u)` or `a_k(u) ≤ x(u)`. -/
theorem isNewtonPoint_of_inWedge {a : Fin q → Fin 2 → ℤ} {x : Fin 2 → ℤ} {i k : Fin q}
    (hx : InWedge (a i) (a k) x) :
    IsNewtonPoint (cone planeBasis) a x := by
  intro u hu
  obtain ⟨hu0, hu1⟩ := nonneg_of_mem_cone_planeBasis hu
  obtain ⟨hx0, hx1, hW⟩ := hx
  by_contra hne
  push Not at hne
  have hi := hne i
  have hk := hne k
  simp only [toReal, dotProduct, Fin.sum_univ_two] at hi hk
  have hW' : (0 : ℝ) ≤ ((a i 1 : ℝ) - a k 1) * ((x 0 : ℝ) - a i 0) +
      ((a k 0 : ℝ) - a i 0) * ((x 1 : ℝ) - a i 1) := by exact_mod_cast hW
  have e0 : (0 : ℝ) ≤ (x 0 : ℝ) - a i 0 := by rw [sub_nonneg]; exact_mod_cast hx0
  have e1 : (0 : ℝ) ≤ (x 1 : ℝ) - a k 1 := by rw [sub_nonneg]; exact_mod_cast hx1
  have h1 : 0 ≤ ((x 0 : ℝ) - a i 0) * u 0 := mul_nonneg e0 hu0
  have h2 : 0 ≤ ((x 1 : ℝ) - a k 1) * u 1 := mul_nonneg e1 hu1
  have h3 : ((x 0 : ℝ) - a i 0) * u 0 < ((a i 1 : ℝ) - x 1) * u 1 := by linarith
  have h4 : ((x 1 : ℝ) - a k 1) * u 1 < ((a k 0 : ℝ) - x 0) * u 0 := by linarith
  have h5 := mul_lt_mul'' h3 h4 h1 h2
  have h6 := mul_nonneg (mul_nonneg hu0 hu1) hW'
  linarith

/-- If `x ∈ (n + 1) W(A, B)` with `n ≥ 1`, then `x - A ∈ n W(A, B)` or `x - B ∈ n W(A, B)`. -/
theorem inWedge_step {A B x : Fin 2 → ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hx : InWedge ((n + 1) • A) ((n + 1) • B) x) :
    InWedge (n • A) (n • B) (x - A) ∨ InWedge (n • A) (n • B) (x - B) := by
  simp only [InWedge, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hx ⊢
  obtain ⟨hx0, hx1, hW⟩ := hx
  have hN : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℤ) ≤ n := by linarith
  have hE : 0 ≤ (A 1 - B 1) * (x 0 - (n + 1) * A 0) + (B 0 - A 0) * (x 1 - (n + 1) * B 1) -
      (n + 1) * (B 0 - A 0) * (A 1 - B 1) := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg (by linarith : (0 : ℤ) < n + 1) hneg
    linarith
  have hNE := mul_nonneg hN0 hE
  rcases le_or_gt (A 1 - B 1) (x 1 - (n + 1) * B 1) with hY | hY
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  rcases le_or_gt (B 0 - A 0) (x 0 - (n + 1) * A 0) with hX | hX
  · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  exfalso
  have hh : 0 < A 1 - B 1 := by linarith
  have hp : 0 < B 0 - A 0 := by linarith
  have h1 := mul_lt_mul_of_pos_left hX hh
  have h2 := mul_lt_mul_of_pos_left hY hp
  have h3 := mul_nonneg (by linarith : (0 : ℤ) ≤ n - 1) (mul_nonneg hp.le hh.le)
  linarith

/-- A combinatorial step in the plane: if `∑_j c_j P_j = ∑_j c_j Q_j = 0` with `c_j ≥ 0` not all zero, there are indices `i`, `k` with `P_i ≤ 0`, `Q_k ≤ 0`, `P_i ≤ P_k`, `Q_k ≤ Q_i` and `P_i Q_k - Q_i P_k ≥ 0`: the origin lies in the region `W` of the pair of points `(P_i, Q_i)` and `(P_k, Q_k)`. Take for `k` the steepest point below the origin, of largest `-Q_k / P_k`. -/
theorem exists_pair (c : Fin q → ℕ) (P Q : Fin q → ℤ) (hc : ∃ j, 0 < c j)
    (hP : ∑ j, (c j : ℤ) * P j = 0) (hQ : ∑ j, (c j : ℤ) * Q j = 0) :
    ∃ i k, P i ≤ 0 ∧ Q k ≤ 0 ∧ P i ≤ P k ∧ Q k ≤ Q i ∧ 0 ≤ P i * Q k - Q i * P k := by
  classical
  have key : ∀ R : Fin q → ℤ, ∑ j, (c j : ℤ) * R j = 0 → ∃ j, 0 < c j ∧ R j ≤ 0 := by
    intro R hR
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hc
    refine (Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩).ne' hR
    · rcases Nat.eq_zero_or_pos (c i) with h | h
      · simp [h]
      · exact (mul_pos (by exact_mod_cast h) (hne i h)).le
    · exact mul_pos (by exact_mod_cast hj) (hne j hj)
  by_cases hA : ∃ j, 0 < c j ∧ P j ≤ 0 ∧ Q j ≤ 0
  · obtain ⟨j, -, hPj, hQj⟩ := hA
    exact ⟨j, j, hPj, hQj, le_rfl, le_rfl, le_of_eq (by ring)⟩
  push Not at hA
  obtain ⟨j₀, hj₀, hPj₀⟩ := key P hP
  obtain ⟨k₀, hk₀, hQk₀⟩ := key Q hQ
  set L := Finset.univ.filter fun k => 0 < c k ∧ Q k ≤ 0
  have hPL : ∀ k ∈ L, 0 < P k := fun k hk => by
    obtain ⟨hck, hQk⟩ := (Finset.mem_filter.1 hk).2
    by_contra h
    push Not at h
    linarith [hA k hck h]
  obtain ⟨k, hkL, hmax⟩ := Finset.exists_max_image L (fun k => -(Q k : ℚ) / (P k : ℚ))
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀, hQk₀⟩⟩
  have hPk := hPL k hkL
  have hQk := (Finset.mem_filter.1 hkL).2.2
  obtain ⟨i, hci, hPi, hW⟩ : ∃ i, 0 < c i ∧ P i ≤ 0 ∧ 0 ≤ P i * Q k - Q i * P k := by
    by_contra hne
    push Not at hne
    have hterm : ∀ j, 0 ≤ (c j : ℤ) * (Q j * P k - P j * Q k) := by
      intro j
      rcases Nat.eq_zero_or_pos (c j) with h | h
      · simp [h]
      refine mul_nonneg (by positivity) ?_
      rcases le_or_gt (P j) 0 with hPj | hPj
      · linarith [hne j h hPj]
      rcases le_or_gt (Q j) 0 with hQj | hQj
      · have hle := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hQj⟩)
        rw [div_le_div_iff₀ (by exact_mod_cast hPj) (by exact_mod_cast hPk)] at hle
        have hle' : -Q j * P k ≤ -Q k * P j := by exact_mod_cast hle
        linarith
      · nlinarith [mul_pos hQj hPk, mul_nonneg hPj.le (neg_nonneg.2 hQk)]
    have hsum : ∑ j, (c j : ℤ) * (Q j * P k - P j * Q k) = 0 := by
      calc ∑ j, (c j : ℤ) * (Q j * P k - P j * Q k) =
            (∑ j, (c j : ℤ) * Q j) * P k - (∑ j, (c j : ℤ) * P j) * Q k := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hP, hQ]; ring
    refine (Finset.sum_pos' (fun j _ => hterm j) ⟨j₀, Finset.mem_univ _, ?_⟩).ne' hsum
    exact mul_pos (by exact_mod_cast hj₀) (by linarith [hne j₀ hj₀ hPj₀])
  have hQi := hA i hci hPi
  exact ⟨i, k, hPi, hQk, by linarith, by linarith, hW⟩

/-- In the plane, a lattice point `x` with `d x ≥ ∑_j c_j b_j`, where `c_j ≥ 0` and `∑_j c_j = d ≥ 1`, lies in the region `W(b_i, b_k)` of a pair of points `b_i`, `b_k`. -/
theorem exists_inWedge (b : Fin q → Fin 2 → ℤ) (c : Fin q → ℕ) {d : ℕ} (hd : 0 < d)
    (hc : ∑ j, c j = d) {x : Fin 2 → ℤ} (hx0 : ∑ j, (c j : ℤ) * b j 0 ≤ d * x 0)
    (hx1 : ∑ j, (c j : ℤ) * b j 1 ≤ d * x 1) :
    ∃ i k, InWedge (b i) (b k) x := by
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hcz : ∑ j, (c j : ℤ) = d := by exact_mod_cast hc
  have hsum : ∀ t, ∑ j, (c j : ℤ) * (d * b j t - ∑ l, (c l : ℤ) * b l t) = 0 := fun t => by
    calc ∑ j, (c j : ℤ) * (d * b j t - ∑ l, (c l : ℤ) * b l t) =
          d * ∑ j, (c j : ℤ) * b j t - (∑ j, (c j : ℤ)) * ∑ l, (c l : ℤ) * b l t := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hcz]; ring
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt
    (by rw [Finset.sum_const_zero, hc]; exact hd : ∑ _j : Fin q, (0 : ℕ) < ∑ j, c j)
  obtain ⟨i, k, hPi, hQk, hPik, hQki, hW⟩ := exists_pair c
    (fun j => d * b j 0 - ∑ l, (c l : ℤ) * b l 0) (fun j => d * b j 1 - ∑ l, (c l : ℤ) * b l 1)
    ⟨j, hj⟩ (hsum 0) (hsum 1)
  refine ⟨i, k, ?_⟩
  unfold InWedge
  refine ⟨le_of_mul_le_mul_left (by linarith) hdz, le_of_mul_le_mul_left (by linarith) hdz, ?_⟩
  have h1 := mul_nonneg (sub_nonneg.2 hQki) (sub_nonneg.2 hx0)
  have h2 := mul_nonneg (sub_nonneg.2 hPik) (sub_nonneg.2 hx1)
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg (mul_pos hdz hdz) hneg
  linarith

end Plane

section MonomialIdeal

variable {A : Type u} [CommRing A]

/-- **Proposition 6.4.6(1)** for `I^n`: every exponent `x` of an element of the integral closure of `I^n` satisfies `x(u) ≥ n h(u)` on `σ`, so it lies in the Newton polyhedron of the generators `n a_j` of `I^n`. -/
theorem isNewtonPoint_nsmul_of_mem_integralClosurePow [IsDomain A] {r : ℕ} {s : Finset (Fin r → ℤ)}
    (a : Fin q → monoid (cone s)) {n : ℕ} (hn : 0 < n) {f : AddMonoidAlgebra A (monoid (cone s))}
    (hf : f ∈ Algebra.integralClosurePow (monomialIdeal A a) n)
    {x : monoid (cone s)} (hx : x ∈ f.coeff.support) :
    IsNewtonPoint (cone s) (fun j => n • (a j : Fin r → ℤ)) x := by
  classical
  by_contra hnot
  obtain ⟨U, τ, hU, ha, hxU⟩ := id (exists_rep_or_exists_weight s
    (fun j => n • (a j : Fin r → ℤ)) x) |>.resolve_left fun ⟨d, hd, m, hm, hw⟩ =>
      hnot (toReal_mem_newtonPolyhedron_iff.1 (mem_newtonPolyhedron_of_nsmul_sub_sum_mem_monoid
        hd m hm hw))
  simp only [smul_dotProduct] at ha
  simp only [nsmul_eq_mul] at ha
  have hτ : τ < 0 := by linarith [hU x x.2]
  set c : ℤ := (insert (-τ) (Finset.univ.image fun j => (a j : Fin r → ℤ) ⬝ᵥ U)).min'
    (Finset.insert_nonempty _ _) with hcdef
  have hc_le : ∀ j, c ≤ (a j : Fin r → ℤ) ⬝ᵥ U := fun j =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hnc : -τ ≤ n * c := by
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    rcases Finset.mem_insert.1 (Finset.min'_mem
        (insert (-τ) (Finset.univ.image fun j => (a j : Fin r → ℤ) ⬝ᵥ U))
        (Finset.insert_nonempty _ _)) with h | h
    · rw [← hcdef] at h
      rw [h]
      nlinarith
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hcdef] at hj
      have := ha j
      rw [hj] at this
      linarith
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image f.coeff.support
    (fun y : monoid (cone s) => (y : Fin r → ℤ) ⬝ᵥ U) ⟨x, hx⟩
  set c₀ := (x₀ : Fin r → ℤ) ⬝ᵥ U with hc₀
  have hfc : f ∈ weightIdeal A hU c₀ := fun y hy => hmin y hy
  have hcτ : c₀ + 1 ≤ n * c := by linarith [hmin x hx]
  obtain ⟨N, b, hb, heq⟩ := Algebra.exists_eq_zero_of_mem_integralClosurePow hf
  refine pow_not_mem_weightIdeal hfc hx₀ rfl N ?_
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun j hj => ?_)
  have hjN := Finset.mem_range.1 hj
  have h1 := monomialIdeal_pow_le hU a (τ := -c) (fun j => by linarith [hc_le j]) (n * (N - j)) (hb j)
  refine weightIdeal_anti ?_ (mul_mem_weightIdeal h1 (pow_mem_weightIdeal hfc j))
  rw [Nat.cast_mul, Nat.cast_sub hjN.le, neg_neg]
  have hj : (j : ℤ) + 1 ≤ N := by exact_mod_cast hjN
  have h3 : ((N : ℤ) - j) * (c₀ + 1) ≤ ((N : ℤ) - j) * (n * c) :=
    mul_le_mul_of_nonneg_left hcτ (by linarith)
  linarith

/-- If `I` is integrally closed, then `χ^x ∈ I^n` for every lattice point `x` of `n W(a_i, a_k)`, by induction on `n` with `Singularity.Toric.inWedge_step`. -/
theorem single_mem_pow_of_inWedge (a : Fin q → monoid (cone planeBasis))
    (hI : Algebra.integralClosurePow (monomialIdeal A a) 1 = monomialIdeal A a) {i k : Fin q} :
    ∀ n, 1 ≤ n → ∀ x : monoid (cone planeBasis),
      InWedge (n • (a i : Fin 2 → ℤ)) (n • (a k : Fin 2 → ℤ)) x →
        AddMonoidAlgebra.single x (1 : A) ∈ monomialIdeal A a ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    simp only [one_smul] at hx
    rw [pow_one, ← hI]
    exact single_mem_integralClosure_of_isNewtonPoint a
      (isNewtonPoint_of_inWedge (a := fun j => (a j : Fin 2 → ℤ)) hx)
  | succ n hn ih =>
    intro x hx
    have step : ∀ l : Fin q, InWedge (n • (a i : Fin 2 → ℤ)) (n • (a k : Fin 2 → ℤ))
        ((x : Fin 2 → ℤ) - a l) →
        AddMonoidAlgebra.single x (1 : A) ∈ monomialIdeal A a ^ (n + 1) := by
      intro l hl
      obtain ⟨y, hy⟩ : ∃ y : monoid (cone planeBasis), (y : Fin 2 → ℤ) = x - a l :=
        ⟨⟨_, mem_monoid_of_inWedge n (a i).2 (a k).2 hl⟩, rfl⟩
      have hxy : x = y + a l := Subtype.ext (by rw [AddSubmonoid.coe_add, hy, sub_add_cancel])
      rw [hxy, ← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, pow_succ]
      exact Ideal.mul_mem_mul (ih y (by rw [hy]; exact hl)) (Ideal.subset_span ⟨l, rfl⟩)
    rcases inWedge_step hn hx with h | h
    exacts [step i h, step k h]

/-- **Proposition 6.4.6(3)**, first claim: if a monomial ideal `I` of `A[x, y]` is integrally closed, then so is every power `I^n`. Here `A` is any domain, and `σ = ℝ²_{≥0}` is the cone of `Singularity.Toric.planeBasis`. -/
theorem integralClosurePow_monomialIdeal_eq_pow [IsDomain A] (a : Fin q → monoid (cone planeBasis))
    (hI : Algebra.integralClosurePow (monomialIdeal A a) 1 = monomialIdeal A a) (n : ℕ) :
    Algebra.integralClosurePow (monomialIdeal A a) n = monomialIdeal A a ^ n := by
  classical
  refine le_antisymm (fun f hf => ?_) (Algebra.pow_le_integralClosurePow _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    trivial
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [show AddMonoidAlgebra.single x (f.coeff x) =
      AddMonoidAlgebra.single 0 (f.coeff x) * AddMonoidAlgebra.single x 1 by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨d, hd, m, hm, hw⟩ :=
    exists_nsmul_sub_sum_mem_monoid (isNewtonPoint_nsmul_of_mem_integralClosurePow a hn hf hx)
  have key : ∀ t, (d • (x : Fin 2 → ℤ) - ∑ j, m j • n • (a j : Fin 2 → ℤ)) t =
      d * (x : Fin 2 → ℤ) t - ∑ j, (m j : ℤ) * (n • (a j : Fin 2 → ℤ)) t := fun t => by
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    simp only [nsmul_eq_mul]
  simp only [mem_monoid_planeBasis, key] at hw
  obtain ⟨i, k, hW⟩ := exists_inWedge (fun j => n • (a j : Fin 2 → ℤ)) m hd hm
    (x := x) (by linarith [hw.1]) (by linarith [hw.2])
  exact single_mem_pow_of_inWedge a hI n hn x hW

end MonomialIdeal

end Toric

end Singularity
