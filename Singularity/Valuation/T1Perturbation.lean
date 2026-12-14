/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1SwapHensel
import Singularity.Valuation.T1HenselInvariance

/-!
# Perturbation and Taylor points for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). The file `Singularity/Valuation/T1DescentAssembly.lean` states eight named hypotheses of the descent. This file proves two of them, `Perturbation` (Volume 9, Lemma 4.5.18 of the handbook) and `TaylorPoints` (Lemma 4.6.12), from smaller named hypotheses.

## The setting

Let `Ω` be an algebraically closed field with a valuation subring `W`, and let `v` be the valuation of `W`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `B = k(z)^h` be a henselian monomial base in `Ω`, and let `θ` be a coordinate of `L` over `B` (`Singularity.T1DescentAssembly.IsCoordinate`). So `L = B(θ)^h`, `L/B` is immediate, and there is `y₀ ≠ 0` with `v(y₀) ≤ v(θ - b)` for each `b ∈ B`.

## Main results

* `Singularity.T1Perturbation.taylorPoints_holds`: `HenselizationDense p r` and `MonomialBaseMaximal p r` give `TaylorPoints p r`.
* `Singularity.T1Perturbation.perturbation_holds`: `HenselizationDense p r`, `MonomialBaseMaximal p r` and `PerturbationSeparable p r` give `Perturbation p r`.
* `Singularity.T1Perturbation.valuation_hasseDeriv_mul_pow_le`: the bound for the Taylor coefficients. Let `ρ ≤ v(θ - r)` for each root `r` of `Q`. Then `v(Q_i(θ)) ρ^i ≤ v(Q(θ))` for each `i`.
* `Singularity.T1Perturbation.IsCoordinate.exists_le`: a coordinate is farther from each algebraic element than from some element of `B`.
* `Singularity.T1Perturbation.mem_henselization_of_perturbation`: the coordinate `θ` lies in `k(z, θ')^h`.

## The hypotheses

* `HenselizationDense` (from `Singularity.T1DescentAssembly`): Lemma 4.5.1. Each field is dense in its henselization.
* `MonomialBaseMaximal`: the henselian monomial base `B = k(z)^h` is algebraically maximal. This is Volume 5, Corollary 4.5.6 of the handbook, with [Kap42, Theorem 3] and [Kuh10, Theorem 1.1]. It is the input of Lemmas 4.5.3 and 4.5.6 (the transcendental type).
* `PerturbationSeparable`: in the setting of Lemma 4.5.18, the coordinate `θ` is separable over `k(z, θ')^h`. This is part (iii) of the proof of Lemma 4.5.18, with the derivation of part (ii).

## The proof

The bound. Let `Q ∈ Ω[X]` be not zero. Then `Q = c ∏ (X - r)` over its roots, and the Taylor polynomial of `Q` at `θ` is `c ∏ (X + (θ - r))`. Its coefficient of index `i` is `Q_i(θ)`, the value of the `i`-th Hasse derivative. If `ρ ≤ v(θ - r)` for each root, then the coefficient of index `0` of each factor is the largest for the weights `ρ^i`. This property is stable under products (`Singularity.T1Perturbation.IsDominated.mul`). So `v(Q_i(θ)) ρ^i ≤ v(Q(θ))`.

The roots. Let `α ∈ Ω` be algebraic over `B`. The field `B` is algebraically maximal, so `α` has a best approximation `b ∈ B` (Kaplansky). The extension `L/B` is immediate, so `v(θ - B)` has no smallest element (Lemma 4.5.2). If `v(θ - α) < v(θ - b)`, then an element `a' ∈ B` with `v(θ - a') < v(θ - b)` is nearer to `α` than `b`. So `v(θ - b) ≤ v(θ - α)`. In particular each root of a polynomial over `B` is at least as far from `θ` as `y₀`.

Taylor points (Lemma 4.6.12). Let `P_1, ..., P_n` be nonzero polynomials over `k(x)`. The value `P(θ)` is in `L` and not zero, so there is `b_P ∈ B` with `v(P(θ) - b_P) < v(P(θ))`. Let `Q_P = P - b_P`. Take `a ∈ B` at least as near to `θ` as each root of each `Q_P`, and `c ∈ k(x)` near `a` (density). With `ρ = v(θ - c)` the bound gives `v(P_i(θ)) ρ^i ≤ v(Q_P(θ)) < v(P(θ))` for `i ≥ 1`. The Taylor expansion of `P_j` at `θ` then gives `v(P_j(c)) ρ^j < v(P(θ))` for `j ≥ 1`.

Perturbation (Lemma 4.5.18). The values, the residues and the distance of `θ'` are those of `θ`. If `θ'` is algebraic over `B`, then some `a ∈ B` has `v(θ - a) ≤ v(θ - θ') < v(y₀)`, which is false. So `z, θ'` are algebraically independent. It remains to show `θ ∈ D₀ = k(z, θ')^h`. The element `θ` is separable over `D₀` (`PerturbationSeparable`). Assume `θ ∉ D₀`, and let `θ* ≠ θ` be a conjugate of `θ` over `D₀`, with `Λ = v(θ* - θ)`. Conjugates over the henselian field `D₀` have the same values. So `Λ ≤ v(θ - a)` for each `a ∈ B`, and the bound holds with `ρ = max(Λ, v(y₀))` for each polynomial over `B`. Density gives `c = P(θ)/R(θ) ∈ k(z, θ)` with `v(c - θ') < min(Λ, v(y₀))`. Put `g = P - θ' R` and `G = P - X R`. Then

`g(θ*) - g(θ) = (G(θ*) - G(θ)) + (θ* - θ) R(θ*) + (θ - θ') (R(θ*) - R(θ))`.

The middle term has the value `Λ v(R(θ))`, and the other two terms have smaller values by the bound. But `v(g(θ*)) = v(g(θ)) = v(R(θ)) v(c - θ') < Λ v(R(θ))`. This is a contradiction. This is parts (iv) and (v) of the proof of Lemma 4.5.18, with conjugates in place of the root `W_1`.

## What is not proved

* `HenselizationDense`, `MonomialBaseMaximal` and `PerturbationSeparable` are not proved here.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.5 (Lemmas 4.5.1, 4.5.2, 4.5.6, 4.5.7, 4.5.8 and 4.5.18) and Section 4.6 (Lemma 4.6.12). Volume 5, Corollary 4.5.6.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 3.
* F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1Perturbation

universe u

open T1DescentAssembly T1RationalChart

/-! ### Sums and Taylor expansions -/

section Sums

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- Let each term of a finite sum satisfy `v(f_j) a ≤ b`. Then `v(∑ f_j) a ≤ b`. -/
theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {a b : W.ValueGroup}
    (h : ∀ j ∈ s, W.valuation (f j) * a ≤ b) : W.valuation (∑ j ∈ s, f j) * a ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero, zero_mul]
    exact zero_le
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have h1 := h j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rcases le_total (W.valuation (f j)) (W.valuation (∑ i ∈ s, f i)) with hle | hle
    · exact (mul_le_mul' ((Valuation.map_add _ _ _).trans (max_le hle le_rfl)) le_rfl).trans h2
    · exact (mul_le_mul' ((Valuation.map_add _ _ _).trans (max_le le_rfl hle)) le_rfl).trans h1

/-- The Taylor expansion of the difference: `A(θ + ε) - A(θ) = ∑_{i ≥ 1} A_i(θ) ε^i`. -/
theorem eval_add_sub_eval (A : Polynomial Ω) (θ ε : Ω) :
    A.eval (ε + θ) - A.eval θ =
      ∑ i ∈ Finset.range A.natDegree, (hasseDeriv (i + 1) A).eval θ * ε ^ (i + 1) := by
  rw [← taylor_eval, eval_eq_sum_range, natDegree_taylor, Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one, add_sub_cancel_right]
  simp only [taylor_coeff]

/-- The Taylor expansion at `θ`: `A(c) = ∑_i A_i(θ) (c - θ)^i`. -/
theorem eval_eq_sum_hasseDeriv (A : Polynomial Ω) (θ c : Ω) :
    A.eval c = ∑ i ∈ Finset.range (A.natDegree + 1), (hasseDeriv i A).eval θ * (c - θ) ^ i := by
  have h := taylor_eval θ A (c - θ)
  rw [sub_add_cancel] at h
  rw [← h, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

/-- The value of the image of a natural number is at most 1. -/
theorem valuation_natCast_le_one (n : ℕ) : W.valuation (n : Ω) ≤ 1 :=
  (W.valuation_le_one_iff _).2 (natCast_mem W n)

end Sums

/-! ### The bound for the Taylor coefficients -/

section Bound

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- The coefficient of index `0` of `T` is the largest for the weights `ρ^i`: `v(T_i) ρ^i ≤ v(T_0)` for each `i`. -/
def IsDominated (ρ : W.ValueGroup) (T : Polynomial Ω) : Prop :=
  ∀ i, W.valuation (T.coeff i) * ρ ^ i ≤ W.valuation (T.coeff 0)

variable {W}

/-- The product of two dominated polynomials is dominated. -/
theorem IsDominated.mul {ρ : W.ValueGroup} {T T' : Polynomial Ω} (h : IsDominated W ρ T)
    (h' : IsDominated W ρ T') : IsDominated W ρ (T * T') := by
  intro i
  rw [coeff_mul, mul_coeff_zero, map_mul]
  refine valuation_sum_mul_le W _ _ fun x hx => ?_
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [map_mul, ← hx', pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (h x.1) (h' x.2)

variable (W) in
/-- A constant is dominated. -/
theorem isDominated_C (ρ : W.ValueGroup) (c : Ω) : IsDominated W ρ (C c) := by
  intro i
  rcases i with _ | i
  · rw [pow_zero, mul_one]
  · rw [coeff_C_succ, map_zero, zero_mul]
    exact zero_le

/-- The polynomial `X + a` is dominated for `ρ ≤ v(a)`. -/
theorem isDominated_X_add_C {ρ : W.ValueGroup} {a : Ω} (h : ρ ≤ W.valuation a) :
    IsDominated W ρ (X + C a) := by
  intro i
  rcases i with _ | _ | i
  · rw [pow_zero, mul_one]
  · simp only [coeff_add, coeff_X_one, coeff_C_succ, coeff_X_zero, coeff_C_zero, add_zero,
      zero_add, map_one, pow_one, one_mul]
    exact h
  · have h1 : (X + C a).coeff (i + 2) = 0 := by
      rw [coeff_add, coeff_X, coeff_C]
      simp
    rw [h1, map_zero, zero_mul]
    exact zero_le

/-- **The bound for the Taylor coefficients.** Let `Ω` be algebraically closed, let `Q ∈ Ω[X]`, and let `ρ ≤ v(θ - r)` for each root `r` of `Q`. Then `v(Q_i(θ)) ρ^i ≤ v(Q(θ))` for each `i`. -/
theorem valuation_hasseDeriv_mul_pow_le [IsAlgClosed Ω] (Q : Polynomial Ω) (θ : Ω)
    {ρ : W.ValueGroup} (hρ : ∀ r ∈ Q.roots, ρ ≤ W.valuation (θ - r)) (i : ℕ) :
    W.valuation ((hasseDeriv i Q).eval θ) * ρ ^ i ≤ W.valuation (Q.eval θ) := by
  have hprod : ∀ s : Multiset Ω, (∀ r ∈ s, ρ ≤ W.valuation (θ - r)) →
      IsDominated W ρ (taylor θ (s.map fun r => X - C r).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.map_zero, Multiset.prod_zero, taylor_one]
      exact isDominated_C W ρ 1
    | @cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul]
      refine IsDominated.mul ?_ (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← C_sub]
      exact isDominated_X_add_C (hs a (Multiset.mem_cons_self a s))
  have key : IsDominated W ρ (taylor θ Q) := by
    rw [(IsAlgClosed.splits Q).eq_prod_roots, taylor_mul, taylor_C]
    exact (isDominated_C W ρ _).mul (hprod _ hρ)
  have := key i
  rwa [taylor_coeff, taylor_coeff_zero] at this

/-- A root of a nonzero polynomial over `B` is algebraic over `B`. -/
theorem isAlgebraic_of_mem_roots {B : Type*} [Field B] [Algebra B Ω] {R : B[X]} {α : Ω}
    (h : α ∈ (R.map (algebraMap B Ω)).roots) : IsAlgebraic B α := by
  obtain ⟨h0, hroot⟩ := mem_roots'.1 h
  refine ⟨R, fun hR => h0 (by rw [hR, Polynomial.map_zero]), ?_⟩
  rw [IsRoot, eval_map_algebraMap] at hroot
  exact hroot

/-- **The bound over `B`.** Let `ρ ≤ v(θ - α)` for each `α` algebraic over `B`. Then `v(R_i(θ)) ρ^i ≤ v(R(θ))` for each `R ∈ B[X]` and each `i`. -/
theorem valuation_hasseDeriv_mul_pow_le_of_isAlgebraic [IsAlgClosed Ω] {B : Type*} [Field B]
    [Algebra B Ω] (θ : Ω) {ρ : W.ValueGroup}
    (hρ : ∀ α : Ω, IsAlgebraic B α → ρ ≤ W.valuation (θ - α)) (R : B[X]) (i : ℕ) :
    W.valuation ((hasseDeriv i (R.map (algebraMap B Ω))).eval θ) * ρ ^ i ≤
      W.valuation ((R.map (algebraMap B Ω)).eval θ) :=
  valuation_hasseDeriv_mul_pow_le _ θ (fun _ hr => hρ _ (isAlgebraic_of_mem_roots hr)) i

/-- **The Taylor point.** Let `v(T_i(θ)) v(θ - c)^i < v(T(θ))` for each `i ≥ 1`. Then `v(T_j(c) (θ - c)^j) < v(T(θ))` for each `j ≥ 1`. -/
theorem valuation_hasseDeriv_eval_mul_pow_lt (T : Polynomial Ω) {θ c : Ω}
    (hT : ∀ i, 1 ≤ i →
      W.valuation ((hasseDeriv i T).eval θ) * W.valuation (θ - c) ^ i < W.valuation (T.eval θ))
    {j : ℕ} (hj : 1 ≤ j) :
    W.valuation ((hasseDeriv j T).eval c * (θ - c) ^ j) < W.valuation (T.eval θ) := by
  have hpos : 0 < W.valuation (T.eval θ) := zero_le.trans_lt (hT 1 le_rfl)
  rw [eval_eq_sum_hasseDeriv (hasseDeriv j T) θ c, Finset.sum_mul]
  refine Valuation.map_sum_lt _ hpos.ne' fun i _ => ?_
  have hcomp : hasseDeriv i (hasseDeriv j T) = (i + j).choose i • hasseDeriv (i + j) T := by
    have := LinearMap.congr_fun (hasseDeriv_comp (R := Ω) i j) T
    simpa using this
  rw [hcomp, eval_smul, nsmul_eq_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    Valuation.map_sub_swap _ c θ]
  calc W.valuation (((i + j).choose i : ℕ) : Ω) * W.valuation ((hasseDeriv (i + j) T).eval θ) *
        W.valuation (θ - c) ^ i * W.valuation (θ - c) ^ j
      = W.valuation (((i + j).choose i : ℕ) : Ω) * (W.valuation ((hasseDeriv (i + j) T).eval θ) *
        W.valuation (θ - c) ^ (i + j)) := by
        rw [pow_add]
        simp only [mul_assoc]
    _ ≤ W.valuation ((hasseDeriv (i + j) T).eval θ) * W.valuation (θ - c) ^ (i + j) :=
        mul_le_of_le_one_left' (valuation_natCast_le_one W _)
    _ < W.valuation (T.eval θ) := hT (i + j) (by omega)

end Bound

/-! ### Coordinates and algebraic elements -/

section Coordinate

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}

omit [IsAlgClosed Ω] in
/-- The composition of the inclusion `E₁ → E₂` with the map to `Ω` is the map to `Ω`. -/
theorem aeval_map_inclusion {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) (P : E₁[X]) (x : Ω) :
    aeval x (P.map (inclusion h).toRingHom) = aeval x P := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

omit [IsAlgClosed Ω] in
/-- An element algebraic over a smaller intermediate field is algebraic over a larger one. -/
theorem isAlgebraic_of_le {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) {x : Ω}
    (hx : IsAlgebraic E₁ x) : IsAlgebraic E₂ x := by
  obtain ⟨P, hP, hPx⟩ := hx
  exact ⟨P.map (inclusion h).toRingHom, Polynomial.map_ne_zero hP, by
    rw [aeval_map_inclusion]; exact hPx⟩

omit [IsAlgClosed Ω] in
/-- **Immediacy.** Let `L/B` be immediate. Then each nonzero `u ∈ L` has `b ∈ B` with `v(u - b) < v(u)`. -/
theorem exists_sub_lt_of_immediate {B : IntermediateField k Ω} (hBL : B ≤ L)
    (hval : ∀ u ∈ L, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b)
    (hres : ∀ u ∈ L, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1) {u : Ω}
    (hu : u ∈ L) (hu0 : u ≠ 0) : ∃ b ∈ B, W.valuation (u - b) < W.valuation u := by
  obtain ⟨b₁, hb₁, hv⟩ := hval u hu hu0
  have hb0 : b₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact hu0 ((Valuation.zero_iff _).1 hv)
  have hb0' : W.valuation b₁ ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  have hq : W.valuation (u / b₁) = 1 := by rw [map_div₀, hv, div_self hb0']
  obtain ⟨e, he, hlt⟩ := hres (u / b₁) (L.div_mem hu (hBL hb₁)) hq
  refine ⟨e * b₁, B.mul_mem he hb₁, ?_⟩
  have h1 : u - e * b₁ = (u / b₁ - e) * b₁ := by field_simp
  rw [h1, map_mul, hv]
  calc W.valuation (u / b₁ - e) * W.valuation b₁ < 1 * W.valuation b₁ :=
        mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hb0')
    _ = W.valuation b₁ := one_mul _

/-- The base `B = k(z)^h` lies in `L = k(z, θ)^h`. -/
theorem IsCoordinate.base_le (h : IsCoordinate k W z L θ) :
    henselization W.valuation (adjoin k (Set.range z)) ≤ L := by
  rw [← h.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).mono
    (adjoin.mono k _ _ (Set.subset_insert _ _)) (isHenselizationIn_henselization W.valuation _)

omit [IsAlgClosed Ω] in
/-- A coordinate is not in the base: `θ - a ≠ 0` for `a ∈ B`. -/
theorem IsCoordinate.sub_ne_zero (h : IsCoordinate k W z L θ) {a : Ω}
    (ha : a ∈ henselization W.valuation (adjoin k (Set.range z))) : θ - a ≠ 0 := by
  obtain ⟨y, hy, hdist⟩ := h.distance
  intro h0
  have := hdist a ha
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact hy this

/-- **No best approximation** (Volume 9, Lemma 4.5.2 of the handbook). For each `a ∈ B` there is `a' ∈ B` with `v(θ - a') < v(θ - a)`. -/
theorem IsCoordinate.exists_lt (h : IsCoordinate k W z L θ) {a : Ω}
    (ha : a ∈ henselization W.valuation (adjoin k (Set.range z))) :
    ∃ a' ∈ henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (θ - a') < W.valuation (θ - a) := by
  obtain ⟨b, hb, hlt⟩ := exists_sub_lt_of_immediate (IsCoordinate.base_le h) h.value h.residue
    (L.sub_mem h.mem (IsCoordinate.base_le h ha)) (IsCoordinate.sub_ne_zero h ha)
  refine ⟨a + b, add_mem ha hb, ?_⟩
  rw [← sub_sub]
  exact hlt

/-- **The roots are far** (Volume 9, Lemma 4.5.6 of the handbook, the bound `e_j < δ`, in the weak form). Let `B` be algebraically maximal, and let `α` be algebraic over `B`. Then some `a ∈ B` has `v(θ - a) ≤ v(θ - α)`. -/
theorem IsCoordinate.exists_le
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {α : Ω}
    (hα : IsAlgebraic (henselization W.valuation (adjoin k (Set.range z))) α) :
    ∃ a ∈ henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (θ - a) ≤ W.valuation (θ - α) := by
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hB hα
  refine ⟨b, b.2, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨a', ha', hlt'⟩ := IsCoordinate.exists_lt h b.2
  have h1 : W.valuation (α - b) = W.valuation (θ - b) := by
    have e : α - b = (θ - b) - (θ - α) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have h2 : W.valuation (α - a') < W.valuation (θ - b) := by
    have e : α - a' = (θ - a') - (θ - α) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt' hlt)
  have h3 := hb ⟨a', ha'⟩
  simp only [IntermediateField.algebraMap_apply] at h3
  rw [h1] at h3
  exact absurd (h3.trans_lt h2) (lt_irrefl _)

omit [IsAlgClosed Ω] in
/-- The finite form of `IsCoordinate.exists_le`: one `a ∈ B` for finitely many algebraic elements. -/
theorem exists_le_of_finset {B : IntermediateField k Ω}
    (h : ∀ α : Ω, IsAlgebraic B α → ∃ a ∈ B, W.valuation (θ - a) ≤ W.valuation (θ - α))
    (s : Finset Ω) (hs : ∀ α ∈ s, IsAlgebraic B α) :
    ∃ a ∈ B, ∀ α ∈ s, W.valuation (θ - a) ≤ W.valuation (θ - α) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, B.zero_mem, fun α hα => absurd hα (Finset.notMem_empty α)⟩
  | @insert β s hβ ih =>
    obtain ⟨a, ha, has⟩ := ih fun α hα => hs α (Finset.mem_insert_of_mem hα)
    obtain ⟨a₁, ha₁, ha₁β⟩ := h β (hs β (Finset.mem_insert_self β s))
    rcases le_total (W.valuation (θ - a₁)) (W.valuation (θ - a)) with hle | hle
    · refine ⟨a₁, ha₁, fun α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact ha₁β
      · exact hle.trans (has α hα)
    · refine ⟨a, ha, fun α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact hle.trans ha₁β
      · exact has α hα

end Coordinate

/-! ### Taylor points -/

section Taylor

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}

/-- **Taylor points in `Ω`** (Volume 9, Lemma 4.6.12 of the handbook). Let `B ≤ L` be an immediate extension in `Ω`, and let `θ ∈ L` with `θ ∉ B`. Assume that each element algebraic over `B` is at least as far from `θ` as some element of `B`, and that `E` is dense in `B`. Let `S` be a finite set of polynomials `R` over `B` with `R(θ) ∈ L` and `R(θ) ≠ 0`. Then there is `c ∈ E` with `v(R_j(c) (θ - c)^j) < v(R(θ))` for each `R ∈ S` and each `j ≥ 1`. -/
theorem exists_taylorPoint {B E : IntermediateField k Ω} (hBL : B ≤ L)
    (hval : ∀ u ∈ L, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b)
    (hres : ∀ u ∈ L, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1)
    (hθB : ∀ a ∈ B, θ - a ≠ 0)
    (hroot : ∀ α : Ω, IsAlgebraic B α → ∃ a ∈ B, W.valuation (θ - a) ≤ W.valuation (θ - α))
    (hdense : ∀ a ∈ B, ∀ y : Ω, y ≠ 0 → ∃ c ∈ E, W.valuation (a - c) < W.valuation y)
    (S : Finset B[X]) (hS : ∀ R ∈ S, aeval θ R ∈ L ∧ aeval θ R ≠ 0) :
    ∃ c ∈ E, ∀ R ∈ S, ∀ j, 1 ≤ j →
      W.valuation ((hasseDeriv j (R.map (algebraMap B Ω))).eval c * (θ - c) ^ j) <
        W.valuation (aeval θ R) := by
  classical
  -- A nearby element `b_R ∈ B` for each `R`.
  have hb : ∀ R ∈ S, ∃ b : B, W.valuation (aeval θ R - b) < W.valuation (aeval θ R) := by
    intro R hR
    obtain ⟨b, hb, hlt⟩ := exists_sub_lt_of_immediate hBL hval hres (hS R hR).1 (hS R hR).2
    exact ⟨⟨b, hb⟩, hlt⟩
  choose! b hb using hb
  -- The polynomial `Q_R = R - b_R`.
  have hQθ : ∀ R : B[X], ((R - C (b R)).map (algebraMap B Ω)).eval θ = aeval θ R - b R := by
    intro R
    rw [eval_map_algebraMap, map_sub, aeval_C]
    rfl
  have hQd : ∀ (R : B[X]) (i : ℕ), 1 ≤ i → hasseDeriv i ((R - C (b R)).map (algebraMap B Ω)) =
      hasseDeriv i (R.map (algebraMap B Ω)) := by
    intro R i hi
    rw [Polynomial.map_sub, map_sub, map_C, hasseDeriv_C, sub_zero]
    omega
  -- One element `a ∈ B` at least as near to `θ` as each root.
  obtain ⟨a, ha, har⟩ := exists_le_of_finset hroot
    (S.biUnion fun R => ((R - C (b R)).map (algebraMap B Ω)).roots.toFinset)
    (by
      intro α hα
      obtain ⟨R, -, hαR⟩ := Finset.mem_biUnion.1 hα
      exact isAlgebraic_of_mem_roots (Multiset.mem_toFinset.1 hαR))
  -- An element `c ∈ E` near `a`.
  obtain ⟨c, hc, hac⟩ := hdense a ha (θ - a) (hθB a ha)
  have hθc : W.valuation (θ - c) ≤ W.valuation (θ - a) := by
    have e : θ - c = (θ - a) + (a - c) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl hac.le)
  refine ⟨c, hc, fun R hR j hj => ?_⟩
  have hbd : ∀ i, 1 ≤ i → W.valuation ((hasseDeriv i (R.map (algebraMap B Ω))).eval θ) *
      W.valuation (θ - c) ^ i < W.valuation ((R.map (algebraMap B Ω)).eval θ) := by
    intro i hi
    have h1 := valuation_hasseDeriv_mul_pow_le ((R - C (b R)).map (algebraMap B Ω)) θ
      (ρ := W.valuation (θ - c)) (fun r hr =>
        hθc.trans (har r (Finset.mem_biUnion.2 ⟨R, hR, Multiset.mem_toFinset.2 hr⟩))) i
    rw [hQd R i hi, hQθ] at h1
    rw [eval_map_algebraMap]
    exact h1.trans_lt (hb R hR)
  have := valuation_hasseDeriv_eval_mul_pow_lt (R.map (algebraMap B Ω)) hbd hj
  rwa [eval_map_algebraMap] at this

end Taylor

/-! ### The core of the perturbation lemma -/

section Core

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **The conjugate is not near.** Let `θ* ≠ θ` with `Λ = v(θ* - θ) ≤ ρ`, and let `P, R ∈ Ω[X]` with `R(θ) ≠ 0`. Let `g = P - θ' R` and `G = P - X R`. Assume that `g` and `R` have the same values at `θ` and `θ*`, that `G` and `R` satisfy the bound for `ρ`, that `v(θ - θ') < ρ` and that `c = P(θ)/R(θ)` has `v(c - θ') < Λ`. Then this is a contradiction. -/
theorem false_of_isConj (P R : Polynomial Ω) {θ θs θ' : Ω} {ρ : W.ValueGroup}
    (hΛρ : W.valuation (θs - θ) ≤ ρ) (hne : θs ≠ θ) (hR0 : R.eval θ ≠ 0)
    (hg : W.valuation (P.eval θs - θ' * R.eval θs) = W.valuation (P.eval θ - θ' * R.eval θ))
    (hRs : W.valuation (R.eval θs) = W.valuation (R.eval θ))
    (hGb : ∀ i, W.valuation ((hasseDeriv i (P - X * R)).eval θ) * ρ ^ i ≤
      W.valuation ((P - X * R).eval θ))
    (hRb : ∀ i, W.valuation ((hasseDeriv i R).eval θ) * ρ ^ i ≤ W.valuation (R.eval θ))
    (hθ' : W.valuation (θ - θ') < ρ)
    (hc : W.valuation (P.eval θ / R.eval θ - θ') < W.valuation (θs - θ)) : False := by
  set ε := θs - θ with hε
  set Λ := W.valuation ε with hΛ
  set G := P - X * R with hG
  set c := P.eval θ / R.eval θ with hcdef
  have hΛ0 : 0 < Λ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hne))
  have hρ0 : 0 < ρ := hΛ0.trans_le hΛρ
  have hRv0 : 0 < W.valuation (R.eval θ) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hR0)
  have hθs : θs = ε + θ := by rw [hε]; ring
  -- The values at `θ`.
  have hGθ : G.eval θ = R.eval θ * (c - θ) := by
    rw [hG, eval_sub, eval_mul, eval_X, hcdef]
    field_simp
  have hgθ : P.eval θ - θ' * R.eval θ = R.eval θ * (c - θ') := by
    rw [hcdef]
    field_simp
  have hcθ : W.valuation (c - θ) < ρ := by
    have e : c - θ = (c - θ') + (θ' - θ) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt (hc.trans_le hΛρ) (by rw [Valuation.map_sub_swap]; exact hθ'))
  have hGv : W.valuation (G.eval θ) < W.valuation (R.eval θ) * ρ := by
    rw [hGθ, map_mul]
    exact mul_lt_mul_of_pos_left hcθ hRv0
  -- The three terms.
  have hid : (P.eval θs - θ' * R.eval θs) - (P.eval θ - θ' * R.eval θ) =
      ε * R.eval θs + ((G.eval θs - G.eval θ) + (θ - θ') * (R.eval θs - R.eval θ)) := by
    rw [hG, eval_sub, eval_sub, eval_mul, eval_mul, eval_X, eval_X, hε]
    ring
  have hA : W.valuation (G.eval θs - G.eval θ) < Λ * W.valuation (R.eval θ) := by
    rw [hθs, eval_add_sub_eval]
    refine Valuation.map_sum_lt _ (mul_pos hΛ0 hRv0).ne' fun i _ => ?_
    have h1 : W.valuation ((hasseDeriv (i + 1) G).eval θ) * ρ ^ i * ρ <
        W.valuation (R.eval θ) * ρ := by
      rw [mul_assoc, ← pow_succ]
      exact (hGb (i + 1)).trans_lt hGv
    have h2 := lt_of_mul_lt_mul_right h1 hρ0.le
    rw [map_mul, map_pow, pow_succ, ← mul_assoc, mul_comm Λ]
    calc W.valuation ((hasseDeriv (i + 1) G).eval θ) * Λ ^ i * Λ
        ≤ W.valuation ((hasseDeriv (i + 1) G).eval θ) * ρ ^ i * Λ :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hΛρ i)) le_rfl
      _ < W.valuation (R.eval θ) * Λ := mul_lt_mul_of_pos_right h2 hΛ0
  have hRdiff : W.valuation (R.eval θs - R.eval θ) * ρ ≤ W.valuation (R.eval θ) * Λ := by
    rw [hθs, eval_add_sub_eval]
    refine valuation_sum_mul_le W _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    calc W.valuation ((hasseDeriv (i + 1) R).eval θ) * Λ ^ (i + 1) * ρ
        = W.valuation ((hasseDeriv (i + 1) R).eval θ) * Λ ^ i * (Λ * ρ) := by
          rw [pow_succ]
          simp only [mul_assoc]
      _ ≤ W.valuation ((hasseDeriv (i + 1) R).eval θ) * ρ ^ i * (ρ * Λ) := by
          rw [mul_comm Λ ρ]
          exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hΛρ i)) le_rfl
      _ = W.valuation ((hasseDeriv (i + 1) R).eval θ) * ρ ^ (i + 1) * Λ := by
          rw [pow_succ]
          simp only [mul_assoc]
      _ ≤ W.valuation (R.eval θ) * Λ := mul_le_mul' (hRb (i + 1)) le_rfl
  have hC : W.valuation ((θ - θ') * (R.eval θs - R.eval θ)) < Λ * W.valuation (R.eval θ) := by
    rw [map_mul]
    rcases eq_or_ne (W.valuation (R.eval θs - R.eval θ)) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact mul_pos hΛ0 hRv0
    · calc W.valuation (θ - θ') * W.valuation (R.eval θs - R.eval θ)
          < ρ * W.valuation (R.eval θs - R.eval θ) :=
            mul_lt_mul_of_pos_right hθ' (zero_lt_iff.2 h0)
        _ = W.valuation (R.eval θs - R.eval θ) * ρ := mul_comm _ _
        _ ≤ W.valuation (R.eval θ) * Λ := hRdiff
        _ = Λ * W.valuation (R.eval θ) := mul_comm _ _
  have hB : W.valuation (ε * R.eval θs) = Λ * W.valuation (R.eval θ) := by
    rw [map_mul, hRs]
  have hsum : W.valuation ((G.eval θs - G.eval θ) + (θ - θ') * (R.eval θs - R.eval θ)) <
      W.valuation (ε * R.eval θs) := by
    rw [hB]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hA hC)
  have hdiff := congrArg W.valuation hid
  rw [Valuation.map_add_eq_of_lt_left _ hsum, hB] at hdiff
  -- The other bound for the difference.
  have hle : W.valuation ((P.eval θs - θ' * R.eval θs) - (P.eval θ - θ' * R.eval θ)) <
      Λ * W.valuation (R.eval θ) := by
    refine (Valuation.map_sub _ _ _).trans_lt ?_
    rw [hg, max_self, hgθ, map_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hc hRv0
  rw [hdiff] at hle
  exact lt_irrefl _ hle

end Core

/-! ### The perturbation lemma in `Ω` -/

section Perturb

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}

/-- **The coordinate lies in `k(z, θ')^h`** (Volume 9, Lemma 4.5.18, parts (iv) and (v) of the handbook). Let `B = k(z)^h` be algebraically maximal, let `θ` be a coordinate of `L` over `B`, and let `θ' ∈ L` with `v(θ' - θ) < v(y₀) ≤ v(θ - b)` for each `b ∈ B`. Let `k(z, θ)` be dense near `θ'`, and let `θ` be separable over `D₀ = k(z, θ')^h`. Then `θ ∈ D₀`. -/
theorem mem_henselization_of_perturbation
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {θ' y₀ : Ω} (hy₀ : y₀ ≠ 0)
    (hdist : ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
      W.valuation y₀ ≤ W.valuation (θ - b))
    (hclose : W.valuation (θ' - θ) < W.valuation y₀)
    (hdense : ∀ y : Ω, y ≠ 0 →
      ∃ c ∈ adjoin k (insert θ (Set.range z)), W.valuation (θ' - c) < W.valuation y)
    (hsep : IsSeparable (henselization W.valuation (adjoin k (insert θ' (Set.range z)))) θ) :
    θ ∈ henselization W.valuation (adjoin k (insert θ' (Set.range z))) := by
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  set D := henselization W.valuation (adjoin k (insert θ' (Set.range z))) with hDdef
  have hDh := isHenselizationIn_henselization W.valuation (adjoin k (insert θ' (Set.range z)))
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap D Ω)) :=
    hDh.isHenselianIn
  have hBD : B ≤ D := (isHenselizationIn_henselization W.valuation _).mono
    (adjoin.mono k _ _ (Set.subset_insert _ _)) hDh
  have hθ'D : θ' ∈ D := hDh.le (subset_adjoin k _ (Set.mem_insert θ' _))
  by_contra hθD
  have hbot : θ ∉ (⊥ : Subalgebra D Ω) := fun hmem => by
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 hmem
    apply hθD
    rw [← hd]
    exact d.2
  obtain ⟨θs, hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
  have hinv : ∀ g : D[X], W.valuation (aeval θs g) = W.valuation (aeval θ g) :=
    valuation_aeval_eq_of_isConjRoot W.valuation hsep (IsAlgClosed.splits _) hconj
  set Λ := W.valuation (θs - θ) with hΛ
  -- `Λ ≤ v(θ - a)` for each `a ∈ B`.
  have hΛa : ∀ a ∈ B, Λ ≤ W.valuation (θ - a) := by
    intro a ha
    have h1 := hinv (X - C ⟨a, hBD ha⟩)
    simp only [map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : θs - θ = (θs - a) - (θ - a) := by ring
    rw [hΛ, e]
    exact (Valuation.map_sub _ _ _).trans (max_le h1.le le_rfl)
  -- The weight `ρ = max(Λ, v(y₀))`.
  set ρ := max Λ (W.valuation y₀) with hρ
  have hρα : ∀ α : Ω, IsAlgebraic B α → ρ ≤ W.valuation (θ - α) := by
    intro α hα
    obtain ⟨a, ha, hle⟩ := IsCoordinate.exists_le hB h hα
    exact (max_le (hΛa a ha) (hdist a ha)).trans hle
  -- The element `c ∈ k(z, θ)` near `θ'`.
  have hy : ∃ y : Ω, y ≠ 0 ∧ W.valuation y ≤ Λ ∧ W.valuation y ≤ W.valuation y₀ := by
    rcases le_total Λ (W.valuation y₀) with hle | hle
    · exact ⟨θs - θ, sub_ne_zero.2 hne.symm, le_rfl, hle⟩
    · exact ⟨y₀, hy₀, hle, le_rfl⟩
  obtain ⟨y, hy0, hyΛ, hyy₀⟩ := hy
  obtain ⟨c, hc, hθ'c⟩ := hdense y hy0
  -- The element `c` is `P(θ) / R(θ)` with `P, R ∈ B[X]`.
  have hFle : adjoin k (insert θ (Set.range z)) ≤ (adjoin B {θ}).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact mem_adjoin_simple_self B x
    · exact (adjoin B {θ}).algebraMap_mem ⟨z i, (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ ⟨i, rfl⟩)⟩
  obtain ⟨P₀, R₀, hPR₀⟩ := (mem_adjoin_simple_iff B c).1 (hFle hc)
  obtain ⟨P, R, hPR, hR0⟩ : ∃ P R : B[X], c = aeval θ P / aeval θ R ∧ aeval θ R ≠ 0 := by
    by_cases h0 : aeval θ R₀ = 0
    · refine ⟨0, 1, ?_, by rw [map_one]; exact one_ne_zero⟩
      rw [hPR₀, h0, div_zero, map_zero, zero_div]
    · exact ⟨P₀, R₀, hPR₀, h0⟩
  -- The polynomials over `D`.
  set ι : B →+* D := (inclusion hBD).toRingHom with hι
  have hmapD : ∀ (Q : B[X]) (x : Ω), aeval x (Q.map ι) = aeval x Q :=
    fun Q x => aeval_map_inclusion hBD Q x
  set θ'D : D := ⟨θ', hθ'D⟩
  have hg := hinv (P.map ι - C θ'D * R.map ι)
  have hRs := hinv (R.map ι)
  simp only [map_sub, map_mul, aeval_C, hmapD, IntermediateField.algebraMap_apply] at hg hRs
  refine false_of_isConj (W := W) (P.map (algebraMap B Ω)) (R.map (algebraMap B Ω))
    (θs := θs) (θ' := θ') (ρ := ρ) (le_max_left _ _) hne.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [eval_map_algebraMap]
  · rw [eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap]
    exact hg
  · rw [eval_map_algebraMap, eval_map_algebraMap]
    exact hRs
  · intro i
    have e : P.map (algebraMap B Ω) - X * R.map (algebraMap B Ω) =
        (P - X * R).map (algebraMap B Ω) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X]
    rw [e]
    exact valuation_hasseDeriv_mul_pow_le_of_isAlgebraic θ hρα _ i
  · exact valuation_hasseDeriv_mul_pow_le_of_isAlgebraic θ hρα R
  · rw [Valuation.map_sub_swap]
    exact hclose.trans_le (le_max_right _ _)
  · rw [eval_map_algebraMap, eval_map_algebraMap, ← hPR, Valuation.map_sub_swap]
    exact hθ'c.trans_le hyΛ

end Perturb

/-! ### The named hypotheses -/

section Hypotheses

/-- **The henselian monomial base is algebraically maximal** (Volume 5, Corollary 4.5.6 of the handbook, with [Kap42, Theorem 3] and [Kuh10, Theorem 1.1]; it is the input of Volume 9, Lemmas 4.5.3 and 4.5.6). In the setting of Target T1, let `z_1, ..., z_r ∈ Ω` be algebraically independent over `k` with values that are linearly independent over `ℤ`. Then `B = k(z)^h` is algebraically maximal in `Ω`: each immediate algebraic extension of `B` in `Ω` is `B`.

The paper argument: the valuation of `k(z)` is trivial on `k`, its residue field is `k` and its rational rank is `r`, the transcendence degree. So it has no transcendence defect, and the generalized stability theorem [Kuh10, Theorem 1.1] says that `k(z)^h` is a defectless field. A henselian defectless field is algebraically maximal. The handbook uses this through Kaplansky's theorem: a pseudo Cauchy sequence in `B` without a limit in `B` is of transcendental type. -/
def MonomialBaseMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ z : Fin r → Ω, AlgebraicIndependent k z → HasFreeValues W z →
      IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z))) W.valuation

/-- **Separability in the perturbation lemma** (Volume 9, Lemma 4.5.18, parts (ii) and (iii) of the handbook). In the setting of `Singularity.T1DescentAssembly.Perturbation`, the coordinate `θ` is separable over `D₀ = k(z, θ')^h`.

The paper argument. Let `E = B(θ)` and let `∂` be the derivation of `E` over `B` with `∂θ = 1`. The bound of Lemma 4.5.7 gives `v(∂u) ≤ v(u) / v(y₀)` for `u ∈ E`. So `∂` extends by continuity to the completion of `E`, and it gives a derivation `D` of `L = E^h` with `D(θ) = 1`, `D = 0` on `B`, and `v(D(θ') - 1) < 1`, so `D(θ') ≠ 0`. Let `C = B(θ, θ')` and let `C_0` be the field generated by `B` and `C^p`. Then `C = C_0(θ)` has degree `p` over `C_0`, and `θ' ∉ C_0`, so `C = C_0(θ')`. So `C` is generated by `B(θ')` and `C^p`, and `C/B(θ')` is separable. So `θ` is separable over `B(θ')`, and so over `D₀`. -/
def PerturbationSeparable (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ θ' y₀ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ → θ' ∈ L → y₀ ≠ 0 →
      (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation y₀ ≤ W.valuation (θ - b)) →
      W.valuation (θ' - θ) < W.valuation y₀ →
        IsSeparable (henselization W.valuation (adjoin k (insert θ' (Set.range z)))) θ

end Hypotheses

/-! ### The two hypotheses of the descent -/

section Main

variable {p r : ℕ}

/-- **Taylor points** (Volume 9, Lemma 4.6.12 of the handbook). The density of Lemma 4.5.1 and the algebraic maximality of the henselian monomial base give `TaylorPoints p r`. -/
theorem taylorPoints_holds (hD : HenselizationDense.{u} p r) (hM : MonomialBaseMaximal.{u} p r) :
    TaylorPoints.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x s hx hcoord
  classical
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set z : Fin r → Ω := fun i => algebraMap K Ω (x i) with hz
  set F := adjoin k (Set.range x) with hF
  set E₀ := adjoin k (Set.range z) with hE₀
  set B := henselization W.valuation E₀ with hB
  have hmapF : F.map ι = E₀ := by
    rw [hF, adjoin_map, ← Set.range_comp]
    rfl
  have hE₀B : E₀ ≤ B := (isHenselizationIn_henselization W.valuation E₀).le
  have hmem : ∀ a : F, ι (a : K) ∈ B := fun a =>
    hE₀B (hmapF ▸ (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩)
  set φ : F →+* B := (ι.toRingHom.comp (algebraMap F K)).codRestrict B hmem with hφ
  set f : F →+* Ω := (algebraMap K Ω).comp (algebraMap F K) with hf
  have hcomp : (algebraMap B Ω).comp φ = f := RingHom.ext fun _ => rfl
  have hmapP : ∀ P : F[X], (P.map φ).map (algebraMap B Ω) = P.map f := fun P => by
    rw [Polynomial.map_map, hcomp]
  have haeval : ∀ P : F[X], aeval (algebraMap K Ω s) (P.map φ) = algebraMap K Ω (aeval s P) := by
    intro P
    rw [aeval_def, eval₂_map, hcomp, aeval_def, hom_eval₂]
  -- The algebraic independence of `x, s` in `K`.
  have hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim s x) := by
    refine AlgebraicIndependent.of_comp ι ?_
    have e : (ι ∘ fun o : Option (Fin r) => o.elim s x) =
        fun o => o.elim (algebraMap K Ω s) z := by
      funext o
      cases o <;> rfl
    rw [e]
    exact hcoord.algebraicIndependent
  have htr := transcendental_adjoin_of_algebraicIndependent hind
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 hcoord.algebraicIndependent).1
  have hfree := hasFreeValues_of_isValueBasis hS.comap_eq hx
  have hBmax := hM k K Ω V W hS z hzind hfree
  intro S hS0
  obtain ⟨c', hc', hc'S⟩ := exists_taylorPoint (IsCoordinate.base_le hcoord) hcoord.value
    hcoord.residue (fun a ha => IsCoordinate.sub_ne_zero hcoord ha)
    (fun α hα => IsCoordinate.exists_le hBmax hcoord hα)
    (fun a ha y hy => hD k K Ω V W hS E₀ a y ha hy) (S.image (Polynomial.map φ))
    (by
      intro R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hR
      rw [haeval]
      refine ⟨(isHenselizationIn_henselization W.valuation _).le
        (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩), ?_⟩
      rw [map_ne_zero_iff _ (algebraMap K Ω).injective]
      exact fun h0 => htr ⟨P, hS0 P hP, h0⟩)
  rw [← hmapF] at hc'
  obtain ⟨c, hc, rfl⟩ := (IntermediateField.mem_map _).1 hc'
  refine ⟨⟨c, hc⟩, fun P hP j hj => ?_⟩
  have h1 := hc'S (P.map φ) (Finset.mem_image_of_mem _ hP) j hj
  rw [hmapP, haeval] at h1
  rw [valuation_lt_iff_of_comap_eq hS.comap_eq, map_mul, map_pow, map_sub]
  have e : algebraMap K Ω (algebraMap F K ((taylor ⟨c, hc⟩ P).coeff j)) =
      (hasseDeriv j (P.map f)).eval (ι c) := by
    rw [taylor_coeff, hasseDeriv_map, eval_map]
    exact (eval₂_at_apply f _).symm
  rw [e]
  exact h1

/-- **Perturbation** (Volume 9, Lemma 4.5.18 of the handbook). The density of Lemma 4.5.1, the algebraic maximality of the henselian monomial base and the separability of parts (ii) and (iii) of the proof give `Perturbation p r`. -/
theorem perturbation_holds (hD : HenselizationDense.{u} p r) (hM : MonomialBaseMaximal.{u} p r)
    (hsep : PerturbationSeparable.{u} p r) : Perturbation.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ θ' y₀ hfree h hθ'L hy₀ hdist hclose
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hB
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 h.algebraicIndependent).1
  have hBmax := hM k K Ω V W hS z hzind hfree
  -- The transcendence of `θ'`.
  have htr : Transcendental (adjoin k (Set.range z)) θ' := by
    intro halg
    obtain ⟨a, ha, hle⟩ := IsCoordinate.exists_le hBmax h
      (isAlgebraic_of_le (isHenselizationIn_henselization W.valuation _).le halg)
    have h1 := hdist a ha
    have hc' : W.valuation (θ - θ') < W.valuation y₀ := by
      rw [Valuation.map_sub_swap]
      exact hclose
    exact lt_irrefl _ (h1.trans_lt (hle.trans_lt hc'))
  -- `θ ∈ k(z, θ')^h`.
  have hθD := mem_henselization_of_perturbation hBmax h hy₀ hdist hclose
    (fun y hy => by
      have hθ'L' : θ' ∈ henselization W.valuation (adjoin k (insert θ (Set.range z))) := by
        rw [h.henselization_eq]
        exact hθ'L
      exact hD k K Ω V W hS _ θ' y hθ'L' hy)
    (hsep k K Ω V W hS z L θ θ' y₀ hfree h hθ'L hy₀ hdist hclose)
  have hzL : ∀ i, z i ∈ L := fun i => (IsCoordinate.base_le h)
    ((isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩))
  refine ⟨AlgebraicIndependent.option_iff.2 ⟨hzind, transcendental_adjoin_iff.1 htr⟩, ?_,
    h.value, h.residue, ⟨y₀, hy₀, fun b hb => ?_⟩⟩
  · -- The henselization.
    have hDh := isHenselizationIn_henselization W.valuation (adjoin k (insert θ' (Set.range z)))
    have hLh : IsHenselianIn W.valuation L := by
      rw [← h.henselization_eq]
      exact (isHenselizationIn_henselization W.valuation _).isHenselianIn
    refine le_antisymm (hDh.le_of_isHenselianIn L hLh ?_) ?_
    · rw [adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hθ'L
      · exact hzL i
    · rw [← h.henselization_eq]
      refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
        hDh.isHenselianIn ?_
      rw [adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hθD
      · exact hDh.le (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  · -- The distance.
    have h1 := hdist b hb
    have e : θ' - b = (θ - b) + (θ' - θ) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hclose.trans_le h1)]
    exact h1

end Main

end T1Perturbation

end Singularity
