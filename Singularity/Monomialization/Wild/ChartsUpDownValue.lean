/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.GaussChart
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Charts up and down when the value is transcendental

The value transcendental branch of the charts up and down of the outside case (the fourth claim
after Statement 16.5.6 of Volume 10 of the handbook). Let `S` be a monomial chart of `l`,
`c₀ ∈ R_S`, `U` transcendental over `l` with `|U| ≤ 1`, and suppose that no positive power of
`|U - c₀|` lies in the value group `|l^×|`. Then `u = U - c₀` is a Gauss element over `l` in
Case 1 of Proposition 13.2.4 (`isGaussTuple_of_pow_notMem_valueSet`), so `u` becomes a new
monomial coordinate: the chart `(R'; x, u; y; W)` (`gaussChart S u`) is a monomial chart of
`l(U) = l(u)`, and no exchange is needed. A toric refinement of it is a resolving chart.

The given chart `S` is kept, so the coefficients have to be monomials of `S`: the polynomial
`φ(Y) = ψ(Y + c₀)` and the polynomial `P_γ` with `γ = P_γ(u)` have monomials of `S` as non-zero
coefficients. For `γ = U^q - a = u^q - a₀` this asks that `a₀ = a - c₀^q` be a monomial of `S`
or zero. Without such a hypothesis the statement fails for a fixed `S`: for `ψ = Y + c` with `c`
not a monomial of `S` and `|c| > |u|`, `ψ(U) = c (1 + u / c)` is not a monomial.

## Main results

* `isGaussTuple_of_pow_notMem_valueSet`: if no positive power of `|u|` lies in `|l^×|`, then `u`
  is a Gauss element over `l` of radius `|u|`.
* `hasMonomialDenominators_adjoin_insert_add`: monomial denominators over `A[u]` give monomial
  denominators over `A[u + c]` when a monomial `d ∈ A` has `c d ∈ A`.
* `exists_toricChart_gaussChart`: a toric refinement of `gaussChart S u` makes given polynomials
  in `u` with monomial coefficients monomials and given monomials of `S` adapted.
* `exists_isResolvingChart_of_valueTranscendental`: the value transcendental branch, with the
  conclusion of the exchange branch of the charts up and down.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- If no positive power of `|u|` lies in the value group `|l^×|` and `u ≠ 0`, then two non-zero
terms `G_i u^i` and `G_j u^j` with `G_i, G_j ∈ l` and the same absolute value have `i = j`. -/
theorem eq_of_absVal_mul_pow_eq {l : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}
    (hv : ∀ e : ℕ, 0 < e → absVal u ^ e ∉ valueSet l) {g h : HahnSeries ℝ κ} (hg : g ∈ l)
    (hh : h ∈ l) (hg0 : g ≠ 0) (hh0 : h ≠ 0) {i j : ℕ}
    (hij : absVal (g * u ^ i) = absVal (h * u ^ j)) : i = j := by
  have key : ∀ {g h : HahnSeries ℝ κ}, g ∈ l → h ∈ l → g ≠ 0 → h ≠ 0 → ∀ {i j : ℕ},
      absVal (g * u ^ i) = absVal (h * u ^ j) → ¬ j < i := by
    intro g h hg hh hg0 hh0 i j hij hji
    refine hv (i - j) (Nat.sub_pos_of_lt hji) ⟨h / g, div_mem hh hg, div_ne_zero hh0 hg0, ?_⟩
    have hg' : absVal g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
    rw [map_mul, map_mul, map_pow, map_pow, ← Nat.sub_add_cancel hji.le, pow_add] at hij
    have hu : absVal u ^ j ≠ 0 := by
      intro h0
      rw [h0, mul_zero, mul_zero, zero_eq_mul] at hij
      exact (Valuation.ne_zero_iff _).2 hh0 (hij.resolve_right (by
        intro h1; rw [h1] at h0; exact absurd h0 (by simp)))
    rw [map_div₀, eq_div_iff hg']
    have := mul_right_cancel₀ hu (by rw [mul_assoc]; exact hij)
    rw [← this, mul_comm]
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h' (key hh hg hh0 hg0 hij.symm)
  · exact h'
  · exact absurd h' (key hg hh hg0 hh0 hij)

/-- If `u ≠ 0` and no positive power of `|u|` lies in the value group `|l^×|`, then the non-zero
terms of a polynomial in `u` over `l` have pairwise distinct absolute values, so `u` is a Gauss
element over `l` of radius `|u|`. -/
theorem isGaussTuple_of_pow_notMem_valueSet {l : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (hv : ∀ e : ℕ, 0 < e → absVal u ^ e ∉ valueSet l) :
    IsGaussTuple l (fun _ : Unit => u) fun _ => absVal u := by
  have hsum (p : l[X]) : aeval u p = ∑ i ∈ p.support, (p.coeff i : HahnSeries ℝ κ) * u ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    rfl
  have habs (p : l[X]) : absVal (aeval u p) =
      p.support.sup fun i => absVal ((p.coeff i : HahnSeries ℝ κ) * u ^ i) := by
    rw [hsum]
    refine absVal_sum_eq_sup _ _ fun i hi j hj hij => ?_
    have hi0 : (p.coeff i : HahnSeries ℝ κ) ≠ 0 := by simpa using mem_support_iff.1 hi
    have hj0 : (p.coeff j : HahnSeries ℝ κ) ≠ 0 := by simpa using mem_support_iff.1 hj
    exact eq_of_absVal_mul_pow_eq hv (p.coeff i).2 (p.coeff j).2 hi0 hj0 hij
  refine isGaussTuple_of_forall (fun p i => ?_) fun p hp => ?_
  · by_cases hi : i ∈ p.support
    · rw [habs, ← map_pow, ← map_mul]
      exact Finset.le_sup (f := fun i => absVal ((p.coeff i : HahnSeries ℝ κ) * u ^ i)) hi
    · simp [notMem_support_iff.1 hi]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hp)
      fun i => absVal ((p.coeff i : HahnSeries ℝ κ) * u ^ i)
    exact ⟨i, by rw [habs, hi, map_mul, map_pow]⟩

/-- Case 1 of Proposition 13.2.4: if no positive power of `|u|` lies in `|l^×|`, then no `g u^n`
with `g ∈ l` and `n ≠ 0` has absolute value `1`. -/
theorem eq_zero_of_absVal_mul_zpow_eq_one {l : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (hv : ∀ e : ℕ, 0 < e → absVal u ^ e ∉ valueSet l) (hu : u ≠ 0) :
    ∀ g ∈ l, ∀ n : ℤ, absVal (g * u ^ n) = 1 → n = 0 := by
  intro g hg n h
  have hg0 : g ≠ 0 := by rintro rfl; simp at h
  rcases n with n | n
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    refine absurd ⟨g⁻¹, inv_mem hg, inv_ne_zero hg0, ?_⟩ (hv n hn)
    rw [Int.ofNat_eq_coe, zpow_natCast, map_mul, map_pow] at h
    rw [map_inv₀, eq_comm, inv_eq_iff_eq_inv, eq_comm]
    exact (eq_inv_of_mul_eq_one_right h)
  · refine absurd ⟨g, hg, hg0, ?_⟩ (hv (n + 1) n.succ_pos)
    rw [zpow_negSucc, map_mul, map_inv₀, map_pow] at h
    exact (eq_of_mul_inv_eq_one h).symm

/-- Monomial denominators over `A[u]` give monomial denominators over `A[u + c]`, when `u + c`
lies in the ring of the chart and some monomial `d ∈ A` of the chart has `c d ∈ A`: every element
of `A[u]` times a power of `d` lies in `A[u + c]`. -/
theorem hasMonomialDenominators_adjoin_insert_add {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0)
    {A : Subalgebra k (HahnSeries ℝ κ)} {u c d : HahnSeries ℝ κ}
    (hC : HasMonomialDenominators C (Algebra.adjoin k (insert u (A : Set (HahnSeries ℝ κ)))))
    (huc : u + c ∈ C.ring) (hdA : d ∈ A) (hdm : IsMonomial C d) (hcd : c * d ∈ A) :
    HasMonomialDenominators C
      (Algebra.adjoin k (insert (u + c) (A : Set (HahnSeries ℝ κ)))) := by
  set B := Algebra.adjoin k (insert (u + c) (A : Set (HahnSeries ℝ κ)))
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hdB : d ∈ B := hAB d hdA
  have key : ∀ x ∈ Algebra.adjoin k (insert u (A : Set (HahnSeries ℝ κ))),
      ∃ N : ℕ, x * d ^ N ∈ B := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · refine ⟨1, ?_⟩
        rw [pow_one, show x * d = (x + c) * d - c * d by ring]
        exact sub_mem (mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) hdB) (hAB _ hcd)
      · exact ⟨0, by rw [pow_zero, mul_one]; exact hAB x hx⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      refine ⟨N + M, ?_⟩
      rw [add_mul, pow_add, ← mul_assoc, mul_comm (d ^ N), ← mul_assoc, mul_assoc y]
      exact add_mem (mul_mem hN (pow_mem hdB M))
        (by rw [mul_comm (d ^ M), mul_comm y, mul_assoc, mul_comm (d ^ N), ← mul_assoc,
          mul_comm (d ^ M)]; exact mul_mem hM (pow_mem hdB N))
    | mul x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨N + M, by rw [pow_add, show x * y * (d ^ N * d ^ M) = x * d ^ N * (y * d ^ M) by ring]
        exact mul_mem hN hM⟩
  have hAR : ∀ x ∈ A, x ∈ C.ring :=
    fun x hx => hC.1 (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  refine ⟨fun x hx => (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨huc, hAR⟩)) hx,
    fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := hC.2 f hf
  obtain ⟨N, hN⟩ := key b hb
  obtain ⟨M, hM⟩ := key (f * b) hfb
  refine ⟨b * d ^ (N + M), ?_, isMonomial_mul hz hbm (isMonomial_pow hz hdm _), ?_⟩
  · rw [pow_add, ← mul_assoc]
    exact mul_mem hN (pow_mem hdB M)
  · rw [pow_add, show f * (b * (d ^ N * d ^ M)) = f * b * d ^ M * d ^ N by ring]
    exact mul_mem hM (pow_mem hdB N)

/-- The terms `G_i u^i` with `G_i ≠ 0` of the polynomials in `Ps`, as a finite set. -/
noncomputable def termSet {l : IntermediateField k (HahnSeries ℝ κ)} (u : HahnSeries ℝ κ)
    (Ps : Finset l[X]) : Finset (HahnSeries ℝ κ) := by
  classical
  exact Ps.biUnion fun P => P.support.image fun i => (P.coeff i : HahnSeries ℝ κ) * u ^ i

theorem mem_termSet {l : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}
    {Ps : Finset l[X]} {P : l[X]} (hP : P ∈ Ps) {i : ℕ} (hi : P.coeff i ≠ 0) :
    (P.coeff i : HahnSeries ℝ κ) * u ^ i ∈ termSet u Ps := by
  classical
  unfold termSet
  exact Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩⟩

/-- Proposition 13.2.4, Steps 7 and 8 in Case 1 over a given chart: let `S` be a monomial chart
of `l` and `u` a Gauss element over `l` in Case 1 with `0 < |u| < 1`. For finitely many
polynomials `P ∈ Ps` whose non-zero coefficients are monomials of `S`, and a finite set `Ψ` of
monomials of `S`, a toric refinement `C'` of `gaussChart S u` is a monomial chart of `l(u)` with
monomial denominators over every subring over which `gaussChart S u` has them, in which every
`P(u)` with `P ≠ 0` and `u` are monomials and every element of `Ψ` is adapted. -/
theorem exists_toricChart_gaussChart {l : IntermediateField k (HahnSeries ℝ κ)} {S : Chart k κ}
    (hS : IsMonomialChart l S) {u : HahnSeries ℝ κ}
    (hG : IsGaussTuple l (fun _ : Unit => u) fun _ => absVal u) (hu : u ≠ 0)
    (hu1 : absVal u < 1) (h1 : ∀ g ∈ l, ∀ n : ℤ, absVal (g * u ^ n) = 1 → n = 0)
    (Ps : Finset l[X]) (hPs : ∀ P ∈ Ps, ∀ i, P.coeff i ≠ 0 → IsMonomial S (P.coeff i : HahnSeries ℝ κ))
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, IsMonomial S f) :
    ∃ C' : Chart k κ, IsMonomialChart (adjoinOne l u) C' ∧
      (∀ B : Subring (HahnSeries ℝ κ), HasMonomialDenominators (gaussChart S u) B →
        HasMonomialDenominators C' B) ∧
      (∀ P ∈ Ps, P ≠ 0 → IsMonomial C' (aeval u P)) ∧ IsMonomial C' u ∧
      ∀ f ∈ Ψ, IsAdapted C' f := by
  classical
  have hz := gaussChart_z_ne_zero hS.z_ne_zero hu
  have hmon : ∀ d, IsMonomial S d → IsMonomial (gaussChart S u) d :=
    fun d hd => isMonomial_gaussChart hS hu hu1.le hd
  let Ψ' : Finset (HahnSeries ℝ κ) := Ψ ∪ termSet u Ps ∪ {u}
  have hΨ' : ∀ f ∈ Ψ', IsMonomial (gaussChart S u) f := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact hmon f (hΨ f hf)
      · unfold termSet at hf
        obtain ⟨P, hP, hf⟩ := Finset.mem_biUnion.1 hf
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
        exact isMonomial_mul hz (hmon _ (hPs P hP i (mem_support_iff.1 hi)))
          (isMonomial_pow hz isMonomial_self_gaussChart i)
    · rw [Finset.mem_singleton.1 hf]
      exact isMonomial_self_gaussChart
  obtain ⟨b, hT, -, -, -, -, hmd, had, hdiv⟩ :=
    exists_toricRefinement (isMonomialChart_gaussChart hS hG hu hu1 h1) Ψ' hΨ'
  have hmem : ∀ P ∈ Ps, ∀ i, P.coeff i ≠ 0 → (P.coeff i : HahnSeries ℝ κ) * u ^ i ∈ Ψ' :=
    fun P hP i hi => Finset.mem_union_left _ (Finset.mem_union_right _ (mem_termSet hP hi))
  refine ⟨toricChart (gaussChart S u) b, hT, hmd, fun P hP hP0 => ?_,
    (had u (Finset.mem_union_right _ (Finset.mem_singleton_self u))).1,
    fun f hf => had f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))⟩
  exact isMonomial_aeval_of_isGaussTuple hG hu hT.model.2.2.2 hT.z_ne_zero hP0
    (fun i hi => (had _ (hmem P hP i hi)).1)
    (fun i j hi hj h => (hdiv _ (hmem P hP i hi) _ (hmem P hP j hj) h).2.1 h)

/-- The value transcendental branch of the charts up and down of the outside case (the fourth
claim after Statement 16.5.6 of Volume 10). Let `S` be a monomial chart of `l` with monomial
denominators over an affine model `A` of `l`, `c₀ ∈ R_S` a monomial of `S` or zero, `U`
transcendental over `l` with `|U| ≤ 1`, and suppose that no positive power of `|U - c₀|` lies in
`|l^×|`. Let `ψ ≠ 0` with `ψ(U) = φ(U - c₀)` (so `φ(Y) = ψ(Y + c₀)`), let `γ = P_γ(U - c₀)` with
`|γ| < ε`, and suppose that the non-zero coefficients of `φ` and of `P_γ` and the elements of `Ψ`
are monomials of `S`. Then there are a resolving chart `C'` for `(l, U, ψ; A, Ψ)` and a monomial
`β` of `C'` with `|β| < ε` and `γ / β ∈ R_{C'}`: `u = U - c₀` is a new monomial coordinate
(`gaussChart S u`), and a toric refinement of that chart makes `φ(u)`, `U = c₀ + u` and
`P_γ(u)` monomials and the elements of `Ψ` adapted. No exchange is needed. -/
theorem exists_isResolvingChart_of_valueTranscendental {l : IntermediateField k (HahnSeries ℝ κ)}
    {S : Chart k κ} (hS : IsMonomialChart l S) {U c₀ : HahnSeries ℝ κ} (hU1 : absVal U ≤ 1)
    (hUl : Transcendental l U) (hc₀ : c₀ ∈ S.ring) (hc₀m : c₀ ≠ 0 → IsMonomial S c₀)
    (hv : ∀ e : ℕ, 0 < e → absVal (U - c₀) ^ e ∉ valueSet l)
    {ψ : l[X]} (hψ : ψ ≠ 0) {φ : l[X]} (hφ : aeval (U - c₀) φ = aeval U ψ)
    (hφm : ∀ i, φ.coeff i ≠ 0 → IsMonomial S (φ.coeff i : HahnSeries ℝ κ))
    {A : Subalgebra k (HahnSeries ℝ κ)} (hSA : HasMonomialDenominators S A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hSΨ : ∀ f ∈ Ψ, IsMonomial S f)
    {γ : HahnSeries ℝ κ} {Pγ : l[X]} (hγ : γ = aeval (U - c₀) Pγ)
    (hγm : ∀ i, Pγ.coeff i ≠ 0 → IsMonomial S (Pγ.coeff i : HahnSeries ℝ κ))
    {ε : ℝ≥0} (hγε : absVal γ < ε) :
    ∃ (C' : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C' ∧
      IsMonomial C' β ∧ absVal β < ε ∧ γ / β ∈ C'.ring := by
  classical
  set u := U - c₀ with hudef
  have hc₀l : c₀ ∈ l := hS.model.localRing_subset hc₀
  have hc₀1 : absVal c₀ ≤ 1 := absVal_le_one_of_mem_localRing hS.model.2.2.2 hc₀
  have hu0 : u ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hUl (h ▸ isAlgebraic_algebraMap (⟨c₀, hc₀l⟩ : l))
  have hu1 : absVal u < 1 := by
    refine lt_of_le_of_ne ((Valuation.map_sub _ _ _).trans (max_le hU1 hc₀1)) fun h => ?_
    exact hv 1 one_pos ⟨1, one_mem _, one_ne_zero, by rw [pow_one, h, map_one]⟩
  have hG := isGaussTuple_of_pow_notMem_valueSet hv
  have h1 := eq_zero_of_absVal_mul_zpow_eq_one hv hu0
  have hUeq : adjoinOne l u = adjoinOne l U := adjoinOne_sub_eq hc₀l
  have hU : U = u + c₀ := by rw [hudef, sub_add_cancel]
  -- the polynomial `Y + c₀` with `U = (Y + c₀)(u)`
  let c₀' : l := ⟨c₀, hc₀l⟩
  have hUP : aeval u (X + C c₀') = U := by simp [c₀', hU]
  have hUm : ∀ i, (X + C c₀').coeff i ≠ 0 →
      IsMonomial S ((X + C c₀').coeff i : HahnSeries ℝ κ) := by
    intro i hi
    rcases i with _ | _ | i
    · have h : (X + C c₀').coeff 0 = c₀' := by simp
      rw [h] at hi ⊢
      exact hc₀m fun h0 => hi (Subtype.ext h0)
    · have h : (X + C c₀').coeff 1 = 1 := by simp
      rw [h, IntermediateField.coe_one]
      exact isMonomial_one
    · exact absurd (by simp [coeff_X, coeff_C]) hi
  obtain ⟨C', hC', hmd, hPs, hum, had⟩ := exists_toricChart_gaussChart hS hG hu0 hu1 h1
    {φ, X + C c₀', Pγ} (by
      intro P hP i hi
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hφm i hi
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hUm i hi
      rw [Finset.mem_singleton.1 hP]
      exact hγm i hi) Ψ hSΨ
  have hB1 : ∀ b ∈ C'.model, absVal b ≤ 1 := hC'.model.2.2.2
  have hz : ∀ i, C'.z i ≠ 0 := hC'.z_ne_zero
  have hψU0 : aeval U ψ ≠ 0 := fun h => hUl ⟨ψ, hψ, h⟩
  have hφ0 : φ ≠ 0 := by rintro rfl; rw [map_zero] at hφ; exact hψU0 hφ.symm
  have hU0 : U ≠ 0 := by
    intro h
    exact hUl (h ▸ isAlgebraic_zero)
  have hUmon : IsMonomial C' U := by
    have h := hPs _ (by simp) (fun h0 => by rw [h0, map_zero] at hUP; exact hU0 hUP.symm)
    rwa [hUP] at h
  -- monomial denominators over `A[U]`
  obtain ⟨d, hdA, hdm, hcd⟩ := hSA.2 c₀ hc₀
  have hzg := gaussChart_z_ne_zero hS.z_ne_zero hu0
  have hMD : HasMonomialDenominators (gaussChart S u)
      (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))) := by
    have hUR : u + c₀ ∈ (gaussChart S u).ring := by
      refine add_mem ?_ (ring_le_gaussChart hc₀)
      have h := z_mem_refine_model (C := snocChart S u) (z' := (snocChart S u).z) (w' := S.w)
        (Fin.last S.r)
      rw [snocChart_z_last] at h
      exact mem_localRing_of_mem h
    have h := hasMonomialDenominators_adjoin_insert_add hzg
      (hasMonomialDenominators_gaussChart hS hSA hu0 hu1.le) hUR hdA
      (isMonomial_gaussChart hS hu0 hu1.le hdm) (by rw [mul_comm]; exact hcd)
    rwa [← hU] at h
  have hres : IsResolvingChart l U ψ A Ψ C' :=
    { isMonomialChart := hUeq ▸ hC'
      hasMonomialDenominators :=
        hmd (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))).toSubring hMD
      isAdapted := had
      isMonomial_aeval := by
        rw [← hφ]
        exact hPs φ (by simp) hφ0
      exists_monomial := fun _ => ⟨U, hUmon, rfl, by rw [div_self hU0]; exact one_mem _⟩ }
  by_cases hγ0 : γ = 0
  · have hε : 0 < ε := lt_of_le_of_lt zero_le hγε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hu1
    refine ⟨C', u ^ N, hres, isMonomial_pow hz hum N, by rwa [map_pow], ?_⟩
    rw [hγ0, zero_div]
    exact zero_mem _
  · have hPγ0 : Pγ ≠ 0 := by rintro rfl; rw [map_zero] at hγ; exact hγ0 hγ
    have hγmon : IsMonomial C' γ := by
      rw [hγ]
      exact hPs Pγ (by simp) hPγ0
    exact ⟨C', γ, hres, hγmon, hγε, by rw [div_self hγ0]; exact one_mem _⟩

end Singularity.Monomialization
