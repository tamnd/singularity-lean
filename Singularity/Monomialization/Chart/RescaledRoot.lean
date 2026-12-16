/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent

/-!
# Descent along a rescaled root

Proposition 13.3.4(c) of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `K ⊆ Ω` be a function field, `f` a monic polynomial over a finitely generated `k`-subalgebra `D ⊆ K`, `a` a root of `f` of degree `deg f` over `K` and `τ ∈ D`. A monomial chart of `K(a)` in which the Hasse ratios of `f` at `a` and `τ` are multiples of the full monomial comes down to a monomial chart of `K`, through the rescaled root `Z = f'(τ)(τ - a)/f(τ)`.

The proof is Step 8 of the book. Put `δ = τ - a` and `μ' = x'_1 ⋯ x'_r`. The Hasse identity (`eval_hasseDeriv_add_eq_sum`) gives `f^[i](τ) δ^i = f'(a) δ E_i` with `E_i = ∑_j binom(j, i) η_j`, so `f(τ) = f'(a) δ ε` and `f'(τ) = f'(a) ε'` with `ε = E_0` and `ε' = E_1` units of `R_{C'}` congruent to `1` modulo `μ'`. Then `λ = f(τ)/f'(τ) ∈ K`, `Z = ε'/ε` and `a = τ - λ Z`. The polynomial `H(X) = f(τ - λX)/f(τ) = ∑_i ξ_i X^i` has `H(Z) = 0`, and `H_1(X) = H(1 + X)` is a unit Hensel datum over `A_1 = D[λ, ξ_0, …, ξ_d]` with root `Z - 1`, since `ξ_i ∈ μ' R_{C'}` for `i ≥ 2`. Proposition 13.3.4(b) (`exists_isMonomialChart_descent`) gives the chart `C`, and `f'(τ)` is a monomial multiplier over `D` for the generators of `A_1`.

## Main definitions

* `rescaledRoot f a τ`: the rescaled root `Z` of Proposition 13.3.4(c).

## Main results

* `eval_hasseDeriv_add_eq_sum`: the Hasse identity `f^[i](a + δ) = ∑_n binom(n + i, n) f^[n + i](a) δ^n`.
* `exists_isMonomialChart_rescaledRoot`: Proposition 13.3.4(c), descent along a rescaled root.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

/-- Step 8 of the proof of Proposition 13.3.4 of Volume 10, the Hasse identity: if `deg f < N`, then `f^[i](a + δ) = ∑_{n < N} binom(n + i, n) f^[n + i](a) δ^n`. -/
theorem eval_hasseDeriv_add_eq_sum {R : Type*} [CommRing R] (f : R[X]) (i : ℕ) (a δ : R)
    {N : ℕ} (hN : f.natDegree < N) :
    (hasseDeriv i f).eval (δ + a) =
      ∑ n ∈ Finset.range N, ((n + i).choose n : R) * (hasseDeriv (n + i) f).eval a * δ ^ n := by
  rw [← taylor_eval, eval_eq_sum_range' (p := taylor a (hasseDeriv i f)) (n := N) (by
    rw [natDegree_taylor]
    exact (natDegree_hasseDeriv_le f i).trans_lt ((Nat.sub_le _ _).trans_lt hN))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := R) n i) f
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [taylor_coeff, h, eval_smul, nsmul_eq_mul]

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open scoped Classical in
/-- The rescaled root of Proposition 13.3.4(c): `Z = 1` if `a = τ`, and `Z = f'(τ)(τ - a)/f(τ)` otherwise. -/
noncomputable def rescaledRoot (f : (HahnSeries ℝ κ)[X]) (a τ : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  if a = τ then 1 else f.derivative.eval τ * (τ - a) / f.eval τ

/-- The value of a polynomial with coefficients in `S` at an element of `S` lies in `S`. -/
theorem eval_mem_of_coeff_mem {S : Subalgebra k (HahnSeries ℝ κ)} {p : (HahnSeries ℝ κ)[X]}
    (hp : ∀ n, p.coeff n ∈ S) {x : HahnSeries ℝ κ} (hx : x ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hp n) (pow_mem hx n)

/-- The Hasse derivatives of a polynomial with coefficients in `S` have coefficients in `S`. -/
theorem coeff_hasseDeriv_mem {S : Subalgebra k (HahnSeries ℝ κ)} {p : (HahnSeries ℝ κ)[X]}
    (hp : ∀ n, p.coeff n ∈ S) (i : ℕ) : ∀ n, (hasseDeriv i p).coeff n ∈ S := fun n => by
  rw [hasseDeriv_coeff]
  exact mul_mem (natCast_mem S _) (hp _)

/-- If `x ∈ R`, then `k[R, x] = R`. -/
theorem adjoin_insert_eq_of_mem {R : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hx : x ∈ R) : Algebra.adjoin k (insert x (R : Set (HahnSeries ℝ κ))) = R :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset hx subset_rfl))
    fun _ hy => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)

/-- The rings `k[R, Z - 1]` and `k[R, Z]` agree. -/
theorem adjoin_insert_sub_one (R : Subalgebra k (HahnSeries ℝ κ)) (Z : HahnSeries ℝ κ) :
    Algebra.adjoin k (insert (Z - 1) (R : Set (HahnSeries ℝ κ))) =
      Algebra.adjoin k (insert Z (R : Set (HahnSeries ℝ κ))) := by
  refine le_antisymm (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨sub_mem
    (Algebra.subset_adjoin (Set.mem_insert _ _)) (one_mem _),
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)⟩))
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨?_,
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)⟩))
  have h := add_mem (Algebra.subset_adjoin (R := k)
    (Set.mem_insert (Z - 1) (R : Set (HahnSeries ℝ κ))))
    (one_mem (Algebra.adjoin k (insert (Z - 1) (R : Set (HahnSeries ℝ κ)))))
  rwa [sub_add_cancel] at h

/-- **Proposition 13.3.4(c)** of Volume 10, descent along a rescaled root, in the big field `Ω = κ((t^ℝ))`. Let `K ⊆ Ω` be a function field, `D ⊆ K` a finitely generated `k`-subalgebra, `f ∈ D[X]` monic, `a ∈ Ω` a root of `f` with `deg f = [K(a) : K]`, and `τ ∈ D`. Let `C'` be a monomial chart of `K(a)` with monomial denominators over `D[a]` in which `f'(a)` is a monomial and the Hasse ratios `η_i = (τ - a)^(i-1) f^[i](a) / f'(a)`, `2 ≤ i ≤ deg f`, are multiples of the full monomial. Put `Z = 1` if `a = τ`, and `Z = f'(τ)(τ - a)/f(τ)` otherwise. Then `f(τ) f'(τ) ≠ 0` if `a ≠ τ`, `K(Z) = K(a)`, and there is a monomial chart `C` of `K` with monomial denominators over `D` such that `R_{C'}` is the local ring at the centre of `R_C[Z]`, `R_C[Z]` contains `R_C[a]`, and an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` if and only if it is one of `C'`.

The proof is Step 8 of the book, which reduces (c) to (b) (`exists_isMonomialChart_descent`). -/
theorem exists_isMonomialChart_rescaledRoot {K : IntermediateField k (HahnSeries ℝ κ)}
    (hK : IsFunctionFieldIn K) {D : Subalgebra k (HahnSeries ℝ κ)} (hDfg : D.FG)
    (hDK : (D : Set (HahnSeries ℝ κ)) ⊆ K) {f : (HahnSeries ℝ κ)[X]} (hfm : f.Monic)
    (hfD : ∀ i, f.coeff i ∈ D) {a : HahnSeries ℝ κ} (hfa : f.IsRoot a)
    (hdeg : f.natDegree = K.relfinrank (adjoinOne K a)) {τ : HahnSeries ℝ κ} (hτ : τ ∈ D)
    {C' : Chart k κ} (hC' : IsMonomialChart (adjoinOne K a) C')
    (hD' : HasMonomialDenominators C' (Algebra.adjoin k (insert a (D : Set (HahnSeries ℝ κ)))))
    (hf' : IsMonomial C' (f.derivative.eval a))
    (hη : ∀ i, 2 ≤ i → i ≤ f.natDegree →
      (τ - a) ^ (i - 1) * (hasseDeriv i f).eval a / f.derivative.eval a / ∏ j, C'.z j ∈
        C'.ring) :
    (a ≠ τ → f.eval τ * f.derivative.eval τ ≠ 0) ∧
      adjoinOne K (rescaledRoot f a τ) = adjoinOne K a ∧
      ∃ C : Chart k κ, IsMonomialChart K C ∧ HasMonomialDenominators C D ∧
        C'.ring = localRing
          (Algebra.adjoin k (insert (rescaledRoot f a τ) (C.ring : Set (HahnSeries ℝ κ)))) ∧
        Algebra.adjoin k (insert a (C.ring : Set (HahnSeries ℝ κ))) ≤
          Algebra.adjoin k (insert (rescaledRoot f a τ) (C.ring : Set (HahnSeries ℝ κ))) ∧
        ∀ g ∈ K, (IsMonomial C g ↔ IsMonomial C' g) ∧ (IsAdapted C g ↔ IsAdapted C' g) ∧
          (g / ∏ j, C.z j ∈ C.ring ↔ g / ∏ j, C'.z j ∈ C'.ring) := by
  classical
  have hτK : τ ∈ K := hDK hτ
  have hB'1 : ∀ x ∈ C'.model, absVal x ≤ 1 := hC'.model.2.2.2
  have hDR' : ∀ x ∈ D, x ∈ C'.ring := fun _ hx =>
    hD'.1 (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  have haR' : a ∈ C'.ring := hD'.1 (Algebra.subset_adjoin (Set.mem_insert _ _))
  by_cases haτ : a = τ
  · -- `δ = 0`: then `a = τ ∈ K`, `Z = 1`, and `C = C'`.
    have hZ : rescaledRoot f a τ = 1 := ite_eq_left haτ
    have haK : a ∈ K := haτ ▸ hτK
    have haD : a ∈ D := haτ ▸ hτ
    have hKa : adjoinOne K a = K := le_antisymm (adjoinOne_le le_rfl haK) (le_adjoinOne K a)
    have hK1 : adjoinOne K 1 = K :=
      le_antisymm (adjoinOne_le le_rfl (one_mem K)) (le_adjoinOne K 1)
    refine ⟨fun h => absurd haτ h, by rw [hZ, hK1, hKa], C', by rw [← hKa]; exact hC',
      by rwa [adjoin_insert_eq_of_mem haD] at hD', ?_, ?_,
      fun g _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
    · have h := localRing_adjoin_insert_localRing (k := k) (Z := (1 : HahnSeries ℝ κ))
        (T := C'.model)
      rw [adjoin_insert_eq_of_mem (one_mem _), adjoin_insert_eq_of_mem (one_mem _)] at h
      rw [hZ, adjoin_insert_eq_of_mem (one_mem _)]
      exact h.symm
    · rw [hZ, adjoin_insert_eq_of_mem (one_mem _), adjoin_insert_eq_of_mem haR']
  -- Step 8: `δ = τ - a ≠ 0`, `φ = f'(a)`, `c_j = f^[j](a)` and `μ' = x'_1 ⋯ x'_r`.
  obtain ⟨Z, hZdef⟩ : ∃ Z, rescaledRoot f a τ = Z := ⟨_, rfl⟩
  rw [hZdef]
  obtain ⟨δ, hδdef⟩ : ∃ δ, τ - a = δ := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ, f.derivative.eval a = φ := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, ∏ j, C'.z j = μ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → HahnSeries ℝ κ, ∀ j, (hasseDeriv j f).eval a = c j :=
    ⟨fun j => (hasseDeriv j f).eval a, fun _ => rfl⟩
  rw [hδdef, hφdef, hμdef] at hη
  rw [hφdef] at hf'
  have hδ0 : δ ≠ 0 := by rw [← hδdef]; exact sub_ne_zero.2 (Ne.symm haτ)
  have hτδ : τ = δ + a := by rw [← hδdef, sub_add_cancel]
  have hδR' : δ ∈ C'.ring := hδdef ▸ sub_mem (hDR' τ hτ) haR'
  have hz' := hC'.z_ne_zero
  have hφ0 : φ ≠ 0 := by
    obtain ⟨e, he, m, hm⟩ := hf'
    rw [hm]
    exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz' j))
  obtain ⟨d', hd'⟩ : ∃ d', f.natDegree = d' + 1 := Nat.exists_eq_add_one_of_ne_zero fun h0 =>
    hφ0 (by rw [← hφdef, derivative_of_natDegree_zero h0, eval_zero])
  have hc0 : c 0 = 0 := by rw [← hc, hasseDeriv_zero']; exact hfa
  have hc1 : c 1 = φ := by rw [← hc, hasseDeriv_one', hφdef]
  have hcd : ∀ j, f.natDegree < j → c j = 0 := fun j hj => by
    rw [← hc, hasseDeriv_eq_zero_of_lt_natDegree f j hj, eval_zero]
  -- `|μ'| < 1`, because `r ≥ 1` (Proposition 13.2.3, Step 1).
  have hμ0 : μ ≠ 0 := by rw [← hμdef]; exact Finset.prod_ne_zero_iff.2 fun j _ => hz' j
  have hμR : μ ∈ C'.ring := by rw [← hμdef]; exact prod_mem fun j _ => hC'.z_mem j
  have hr : 1 ≤ C'.r := by
    obtain ⟨-, u, huK, hu0, hu1⟩ := hK
    have hu0' : u ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    obtain ⟨U, hUK, hU0, hU1⟩ : ∃ U ∈ K, U ≠ 0 ∧ absVal U < 1 := by
      rcases lt_or_gt_of_ne hu1 with h | h
      · exact ⟨u, huK, hu0', h⟩
      · exact ⟨u⁻¹, inv_mem huK, inv_ne_zero hu0', by
          rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
    have hUa : U ∈ adjoinOne K a := le_adjoinOne K a hUK
    exact one_le_r_of_ratRank_eq hC' hU0 hU1
      (by rw [le_antisymm (adjoinOne_le le_rfl hUa) (le_adjoinOne _ U)])
  have hμ1 : absVal μ < 1 := by
    have i : Fin C'.r := ⟨0, hr⟩
    rw [← hμdef, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one fun j _ =>
      (hC'.absVal_z_lt_one j).le)).trans_lt (hC'.absVal_z_lt_one i)
  have hsmall : ∀ x, x / μ ∈ C'.ring → absVal x < 1 := fun x hx => by
    rw [← mul_div_cancel₀ x hμ0, map_mul]
    exact (mul_le_of_le_one_right zero_le (absVal_le_one_of_mem_localRing hB'1 hx)).trans_lt hμ1
  have hunit : ∀ x, (x - 1) / μ ∈ C'.ring → IsUnitIn C'.ring x := fun x hx => by
    have h := isUnitIn_sub_mul hB'1 isUnitIn_one hμR hμ1 (neg_mem hx)
    rwa [show (1 : HahnSeries ℝ κ) - μ * -((x - 1) / μ) = x by
      rw [mul_neg, mul_div_cancel₀ _ hμ0]; ring] at h
  -- The Hasse ratios `η_j = δ^(j-1) c_j / φ`, with `c_j δ^j = φ δ η_j`.
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → HahnSeries ℝ κ, ∀ j, η j = δ ^ (j - 1) * c j / φ :=
    ⟨_, fun _ => rfl⟩
  have hη0 : η 0 = 0 := by rw [hηdef, hc0, mul_zero, zero_div]
  have hη1 : η 1 = 1 := by rw [hηdef, hc1, Nat.sub_self, pow_zero, one_mul, div_self hφ0]
  have hηc : ∀ j, c j * δ ^ j = φ * δ * η j := fun j => by
    rcases j with _ | j
    · rw [hη0, hc0]; ring
    · rw [hηdef, Nat.add_sub_cancel, mul_div_assoc', eq_div_iff hφ0]; ring
  have hημ : ∀ j, 2 ≤ j → η j / μ ∈ C'.ring := fun j hj => by
    rw [hηdef]
    by_cases hjd : j ≤ f.natDegree
    · have h := hη j hj hjd
      rwa [hc] at h
    · rw [hcd j (not_le.1 hjd), mul_zero, zero_div, zero_div]
      exact zero_mem _
  have hηR : ∀ j, η j ∈ C'.ring := fun j => by
    rcases j with _ | _ | j
    · rw [hη0]; exact zero_mem _
    · show η 1 ∈ C'.ring
      rw [hη1]; exact one_mem _
    · rw [← mul_div_cancel₀ (η _) hμ0]
      exact mul_mem hμR (hημ _ (by omega))
  -- `E_i = ∑_n binom(n + i, n) η_{n + i}`, with `f^[i](τ) δ^i = φ δ E_i`.
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → HahnSeries ℝ κ, ∀ i, E i = ∑ n ∈ Finset.range (f.natDegree + 1),
      ((n + i).choose n : HahnSeries ℝ κ) * η (n + i) := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → HahnSeries ℝ κ, ∀ i, (hasseDeriv i f).eval τ = F i :=
    ⟨fun i => (hasseDeriv i f).eval τ, fun _ => rfl⟩
  have hFE : ∀ i, F i * δ ^ i = φ * δ * E i := fun i => by
    rw [← hF, hτδ, eval_hasseDeriv_add_eq_sum f i a δ (Nat.lt_succ_self _), hEdef,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hc]
    linear_combination ((n + i).choose n : HahnSeries ℝ κ) * hηc (n + i)
  have hER : ∀ i, E i ∈ C'.ring := fun i => by
    rw [hEdef]
    exact sum_mem fun n _ => mul_mem (natCast_mem _ _) (hηR _)
  have hE2 : ∀ i, 2 ≤ i → E i / μ ∈ C'.ring := fun i hi => by
    rw [hEdef, Finset.sum_div]
    exact sum_mem fun n _ => by
      rw [mul_div_assoc]; exact mul_mem (natCast_mem _ _) (hημ _ (by omega))
  have hεμ : (E 0 - 1) / μ ∈ C'.ring := by
    rw [hEdef]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hd', Finset.sum_range_succ', Finset.sum_range_succ', zero_add, hη1, hη0, add_zero,
      add_sub_cancel_right, Finset.sum_div]
    exact sum_mem fun n _ => hημ _ (by omega)
  have hε'μ : (E 1 - 1) / μ ∈ C'.ring := by
    rw [hEdef, Finset.sum_range_succ', zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul,
      hη1, add_sub_cancel_right, Finset.sum_div]
    exact sum_mem fun n _ => by
      rw [mul_div_assoc]; exact mul_mem (natCast_mem _ _) (hημ _ (by omega))
  have hε := hunit _ hεμ
  have hε' := hunit _ hε'μ
  have hE00 : E 0 ≠ 0 := hε.2.1
  have hE10 : E 1 ≠ 0 := hε'.2.1
  -- `f(τ) = φ δ ε` and `f'(τ) = φ ε'`.
  have hfτ : f.eval τ = F 0 := by rw [← hF, hasseDeriv_zero']
  have hf'τ : f.derivative.eval τ = F 1 := by rw [← hF, hasseDeriv_one']
  have hF0 : F 0 = φ * δ * E 0 := by have h := hFE 0; rwa [pow_zero, mul_one] at h
  have hF1 : F 1 = φ * E 1 := by
    have h := hFE 1
    rw [pow_one, mul_right_comm φ δ] at h
    exact mul_right_cancel₀ hδ0 h
  have hF00 : F 0 ≠ 0 := by rw [hF0]; exact mul_ne_zero (mul_ne_zero hφ0 hδ0) hE00
  have hF10 : F 1 ≠ 0 := by rw [hF1]; exact mul_ne_zero hφ0 hE10
  have hFD : ∀ i, F i ∈ D := fun i => by
    rw [← hF]; exact eval_mem_of_coeff_mem (coeff_hasseDeriv_mem hfD i) hτ
  -- `λ = f(τ) / f'(τ) = δ ε / ε'`, `Z = ε' / ε` and `a = τ - λ Z`.
  obtain ⟨lam, hl⟩ : ∃ lam, F 0 / F 1 = lam := ⟨_, rfl⟩
  have hlam : lam = δ * (E 0 / E 1) := by
    rw [← hl, hF0, hF1, mul_comm φ δ, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hφ0]
  have hlam0 : lam ≠ 0 := by rw [hlam]; exact mul_ne_zero hδ0 (div_ne_zero hE00 hE10)
  have hlamK : lam ∈ K := by rw [← hl]; exact div_mem (hDK (hFD 0)) (hDK (hFD 1))
  have hlamR : lam ∈ C'.ring := by
    rw [hlam, div_eq_mul_inv]; exact mul_mem hδR' (mul_mem hε.1 hε'.2.2)
  have hZ : Z = E 1 / E 0 := by
    rw [← hZdef, rescaledRoot, ite_eq_right haτ, hf'τ, hfτ, hδdef, hF0, hF1,
      mul_right_comm φ (E 1) δ, mul_div_mul_left _ _ (mul_ne_zero hφ0 hδ0)]
  have hZu : IsUnitIn C'.ring Z := by
    rw [hZ, div_eq_mul_inv]; exact isUnitIn_mul hε' (isUnitIn_inv hε)
  have hlamZ : lam * Z = δ := by
    rw [hlam, hZ, mul_assoc, div_mul_div_comm, mul_comm (E 0) (E 1),
      div_self (mul_ne_zero hE10 hE00), mul_one]
  have haZ : a = τ - lam * Z := by rw [hlamZ, ← hδdef]; ring
  have hZ1μ : (Z - 1) / μ ∈ C'.ring := by
    rw [show (Z - 1) / μ = ((E 1 - 1) / μ - (E 0 - 1) / μ) * (E 0)⁻¹ by
      rw [hZ, div_sub_one hE00, div_sub_div_same, sub_sub_sub_cancel_right]; ring]
    exact mul_mem (sub_mem hε'μ hεμ) hε.2.2
  -- The coefficients `ξ_i = (-λ)^i f^[i](τ) / f(τ)` of `H(X) = f(τ - λX) / f(τ)`.
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℕ → HahnSeries ℝ κ, ∀ i, ξ i = (-lam) ^ i * F i / F 0 :=
    ⟨_, fun _ => rfl⟩
  have hξ0 : ξ 0 = 1 := by rw [hξdef, pow_zero, one_mul, div_self hF00]
  have hξ1 : ξ 1 = -1 := by
    rw [hξdef, pow_one, ← hl, neg_mul, div_mul_cancel₀ _ hF10, neg_div, div_self hF00]
  have hξd : ∀ i, f.natDegree < i → ξ i = 0 := fun i hi => by
    rw [hξdef, ← hF i, hasseDeriv_eq_zero_of_lt_natDegree f i hi, eval_zero, mul_zero, zero_div]
  have hξE : ∀ i, ξ i = (-(E 0 / E 1)) ^ i * E i / E 0 := fun i => by
    rw [hξdef, hlam, ← mul_neg, mul_pow, hF0,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hφ0 hδ0) hE00) hE00]
    linear_combination (-(E 0 / E 1)) ^ i * E 0 * hFE i
  have hξR : ∀ i, ξ i ∈ C'.ring := fun i => by
    rw [show ξ i = (-(E 0 * (E 1)⁻¹)) ^ i * E i * (E 0)⁻¹ by rw [hξE]; ring]
    exact mul_mem (mul_mem (pow_mem (neg_mem (mul_mem hε.1 hε'.2.2)) _) (hER i)) hε.2.2
  have hξμ : ∀ i, 2 ≤ i → ξ i / μ ∈ C'.ring := fun i hi => by
    rw [show ξ i / μ = (-(E 0 * (E 1)⁻¹)) ^ i * (E i / μ) * (E 0)⁻¹ by rw [hξE]; ring]
    exact mul_mem (mul_mem (pow_mem (neg_mem (mul_mem hε.1 hε'.2.2)) _) (hE2 i hi)) hε.2.2
  have hξK : ∀ i, ξ i ∈ K := fun i => by
    rw [hξdef]
    exact div_mem (mul_mem (pow_mem (neg_mem hlamK) _) (hDK (hFD i))) (hDK (hFD 0))
  obtain ⟨H, hHdef⟩ : ∃ H : (HahnSeries ℝ κ)[X],
      H = ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (ξ i) := ⟨_, rfl⟩
  have hHc : ∀ m, H.coeff m = ξ m := fun m => by
    rw [hHdef, finsetSum_coeff, Finset.sum_eq_single m
      (fun b _ hb => by rw [coeff_monomial, ite_eq_right hb])
      (fun hm => by
        rw [coeff_monomial, ite_eq_left rfl]
        exact hξd m (by rw [Finset.mem_range] at hm; omega)), coeff_monomial, ite_eq_left rfl]
  have hHeval : ∀ y, H.eval y = f.eval (τ - lam * y) / F 0 := fun y => by
    rw [hHdef, eval_finsetSum, show τ - lam * y = -lam * y + τ by ring, ← taylor_eval,
      eval_eq_sum_range' (p := taylor τ f) (n := f.natDegree + 1)
        (by rw [natDegree_taylor]; omega), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, hξdef, taylor_coeff, hF, mul_pow]
    ring
  have hHZ : H.eval Z = 0 := by rw [hHeval, ← haZ, hfa.eq_zero, zero_div]
  have hHdeg : H.natDegree = f.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hHc]; exact hξd m hm) ?_
    rw [hHc, hξdef, ← hF f.natDegree, hasseDeriv_natDegree_eq_C, eval_C, hfm.leadingCoeff, mul_one]
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hlam0)) hF00
  -- `H_1(X) = H(1 + X)` is a unit Hensel datum over `A_1 = D[λ, ξ]` with root `Z - 1`.
  have hH10 : (taylor 1 H).eval 0 = ∑ i ∈ Finset.range (f.natDegree + 1), ξ i := by
    rw [taylor_eval, zero_add, hHdef, eval_finsetSum]
    simp only [eval_monomial, one_pow, mul_one]
  have hH1d : (taylor 1 H).derivative.eval 0 =
      ∑ i ∈ Finset.range (f.natDegree + 1), ξ i * i := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp only [zero_add, Nat.cast_zero, mul_one]
    rw [taylor_coeff_one, hHdef, map_sum, eval_finsetSum]
    simp only [derivative_monomial, eval_monomial, one_pow, mul_one]
  have hH0μ : (taylor 1 H).eval 0 / μ ∈ C'.ring := by
    rw [hH10, hd', Finset.sum_range_succ', Finset.sum_range_succ', zero_add, hξ1, hξ0,
      neg_add_cancel_right, Finset.sum_div]
    exact sum_mem fun n _ => hξμ _ (by omega)
  have hH1d1 : absVal ((taylor 1 H).derivative.eval 0) = 1 := by
    rw [hH1d, hd', Finset.sum_range_succ', Finset.sum_range_succ', zero_add, hξ1, hξ0,
      Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
    have key : ∀ S : HahnSeries ℝ κ, S / μ ∈ C'.ring → absVal (S + -1) = 1 := fun S hS => by
      rw [← sub_eq_add_neg, ← neg_sub, Valuation.map_neg]
      exact ((isUnitIn_localRing_iff hB'1).1
        (hunit _ (by rw [show (1 - S - 1) / μ = -(S / μ) by ring]; exact neg_mem hS))).2
    refine key _ ?_
    rw [Finset.sum_div]
    exact sum_mem fun n _ => by
      rw [mul_div_right_comm]; exact mul_mem (hξμ _ (by omega)) (natCast_mem _ _)
  obtain ⟨SD, hSD⟩ := hDfg
  obtain ⟨S1, hS1⟩ : ∃ S1 : Set (HahnSeries ℝ κ),
      S1 = ↑SD ∪ insert lam (ξ '' ↑(Finset.range (f.natDegree + 1))) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Subalgebra k (HahnSeries ℝ κ), A1 = Algebra.adjoin k S1 :=
    ⟨_, rfl⟩
  have hSDD : ∀ s ∈ (SD : Set (HahnSeries ℝ κ)), s ∈ D := fun s hs => by
    rw [← hSD]; exact Algebra.subset_adjoin hs
  have hDA1 : D ≤ A1 := by
    rw [← hSD, hA1, hS1]; exact Algebra.adjoin_mono Set.subset_union_left
  have hlamA1 : lam ∈ A1 := by
    rw [hA1, hS1]; exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert _ _))
  have hξA1 : ∀ i, ξ i ∈ A1 := fun i => by
    by_cases hi : i < f.natDegree + 1
    · rw [hA1, hS1]
      exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert_of_mem _
        ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), rfl⟩))
    · rw [hξd i (by omega)]; exact zero_mem _
  have hA1fg : A1.FG := by
    rw [hA1]
    exact Subalgebra.fg_def.2 ⟨S1, by
      rw [hS1]
      exact SD.finite_toSet.union (((Finset.range _).finite_toSet.image ξ).insert lam), rfl⟩
  have hA1K : (A1 : Set (HahnSeries ℝ κ)) ⊆ K := by
    have h : A1 ≤ K.toSubalgebra := by
      rw [hA1, hS1]
      refine Algebra.adjoin_le (Set.union_subset (fun s hs => hDK (hSDD s hs))
        (Set.insert_subset hlamK ?_))
      rintro _ ⟨i, -, rfl⟩
      exact hξK i
    exact fun _ hy => h hy
  have hA1R : A1 ≤ C'.ring := by
    rw [hA1, hS1]
    refine Algebra.adjoin_le (Set.union_subset (fun s hs => hDR' s (hSDD s hs))
      (Set.insert_subset hlamR ?_))
    rintro _ ⟨i, -, rfl⟩
    exact hξR i
  have hA1abs : ∀ x ∈ A1, absVal x ≤ 1 := fun _ hx =>
    absVal_le_one_of_mem_localRing hB'1 (hA1R hx)
  have hH1 : IsUnitHenselDatumRoot A1 (taylor 1 H) (Z - 1) :=
    ⟨⟨fun n => by
        rw [taylor_coeff]
        exact eval_mem_of_coeff_mem
          (coeff_hasseDeriv_mem (fun m => by rw [hHc]; exact hξA1 m) n) (one_mem _),
      hsmall _ hH0μ, hH1d1⟩, by rw [taylor_eval, sub_add_cancel, hHZ], hsmall _ hZ1μ⟩
  -- `K(Z - 1) = K(Z) = K(a)`.
  have hδKa : δ ∈ adjoinOne K a := by
    rw [← hδdef]; exact sub_mem (le_adjoinOne K a hτK) mem_adjoinOne_self
  have hZe : Z = δ / lam := by rw [← hlamZ, mul_div_cancel_left₀ _ hlam0]
  have hZKa : Z ∈ adjoinOne K a := by
    rw [hZe]
    exact div_mem hδKa (le_adjoinOne K a hlamK)
  have haK : ∀ W : HahnSeries ℝ κ, Z ∈ adjoinOne K W → a ∈ adjoinOne K W := fun W hW => by
    rw [haZ]
    exact sub_mem (le_adjoinOne K W hτK) (mul_mem (le_adjoinOne K W hlamK) hW)
  have hKZ : adjoinOne K Z = adjoinOne K a :=
    le_antisymm (adjoinOne_le (le_adjoinOne K a) hZKa)
      (adjoinOne_le (le_adjoinOne K Z) (haK Z mem_adjoinOne_self))
  have hKZ1 : adjoinOne K (Z - 1) = adjoinOne K a :=
    le_antisymm (adjoinOne_le (le_adjoinOne K a) (sub_mem hZKa (one_mem _)))
      (adjoinOne_le (le_adjoinOne K (Z - 1)) (haK _ (by
        have h := add_mem (show Z - 1 ∈ adjoinOne K (Z - 1) from mem_adjoinOne_self)
          (one_mem (adjoinOne K (Z - 1)))
        rwa [sub_add_cancel] at h)))
  -- Proposition 13.3.4(b) over `A_1`.
  have haA1 : a ∈ Algebra.adjoin k (insert (Z - 1) (A1 : Set (HahnSeries ℝ κ))) := by
    rw [haZ, show τ - lam * Z = τ - lam - lam * (Z - 1) by ring]
    exact sub_mem (sub_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hDA1 hτ)))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hlamA1)))
      (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hlamA1))
        (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hD'1 : HasMonomialDenominators C'
      (Algebra.adjoin k (insert (Z - 1) (A1 : Set (HahnSeries ℝ κ)))) := by
    have hle : Algebra.adjoin k (insert a (D : Set (HahnSeries ℝ κ))) ≤
        Algebra.adjoin k (insert (Z - 1) (A1 : Set (HahnSeries ℝ κ))) :=
      Algebra.adjoin_le (Set.insert_subset haA1
        fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hDA1 hx)))
    have hR : Algebra.adjoin k (insert (Z - 1) (A1 : Set (HahnSeries ℝ κ))) ≤ C'.ring :=
      Algebra.adjoin_le (Set.insert_subset (sub_mem hZu.1 (one_mem _)) fun _ hy => hA1R hy)
    refine ⟨fun _ hy => hR hy, fun x hx => ?_⟩
    obtain ⟨b, hb, hbm, hxb⟩ := hD'.2 x hx
    exact ⟨b, hle hb, hbm, hle hxb⟩
  obtain ⟨C, hC, hCA1, hR'C, -, -, hiff⟩ := exists_isMonomialChart_descent hA1fg hA1K hA1abs hH1
    (by rw [natDegree_taylor, hHdeg, hdeg, hKZ1]) (by rw [hKZ1]; exact hC') hD'1
    (by rw [hμdef]; exact hH0μ)
  -- Monomial denominators over `D`: `f'(τ)` is a monomial multiplier for `λ` and the `ξ_i`.
  have hz := hC.z_ne_zero
  have hgm : IsMonomial C (F 1) := ((hiff (F 1) (hDK (hFD 1))).1).2 (by
    rw [hF1]; exact isMonomial_mul hz' hf' (isMonomial_of_isUnitIn hε'))
  have hgen : ∀ s ∈ S1, HasMonomialMultiple C D s := by
    rw [hS1]
    rintro s (hs | rfl | ⟨i, -, rfl⟩)
    · exact .of_mem (hSDD s hs)
    · exact ⟨F 1, hFD 1, hgm, by rw [← hl, div_mul_cancel₀ _ hF10]; exact hFD 0⟩
    · refine ⟨F 1 ^ i, pow_mem (hFD 1) i, isMonomial_pow hz hgm i, ?_⟩
      rcases i with _ | i
      · rw [hξ0, pow_zero, mul_one]; exact one_mem D
      · have h : ξ (i + 1) * F 1 ^ (i + 1) = (-1) ^ (i + 1) * F 0 ^ i * F (i + 1) := by
          calc ξ (i + 1) * F 1 ^ (i + 1)
              = (-1) ^ (i + 1) * (lam * F 1) ^ (i + 1) * F (i + 1) / F 0 := by
                rw [hξdef, neg_pow, mul_pow]; ring
            _ = (-1) ^ (i + 1) * F 0 ^ i * F (i + 1) := by
                rw [← hl, div_mul_cancel₀ _ hF10, eq_comm, eq_div_iff hF00]
                ring
        rw [h]
        exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem D)) _) (pow_mem (hFD 0) _)) (hFD _)
  refine ⟨fun _ => by rw [hfτ, hf'τ]; exact mul_ne_zero hF00 hF10, hKZ, C, hC,
    hasMonomialDenominators_trans (A := D.toSubring) hz (fun _ hx => hCA1.1 (hDA1 hx)) hCA1
      fun _ hd => HasMonomialMultiple.of_mem_adjoin hz hgen (hA1 ▸ hd),
    by rw [hR'C, adjoin_insert_sub_one], ?_, hiff⟩
  refine Algebra.adjoin_le (Set.insert_subset ?_
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  rw [haZ]
  exact sub_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hCA1.1 (hDA1 hτ))))
    (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hCA1.1 hlamA1)))
      (Algebra.subset_adjoin (Set.mem_insert _ _)))

end Singularity.Monomialization
