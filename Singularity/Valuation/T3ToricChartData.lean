/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3AdmissibleSequence
import Singularity.Valuation.T3ToricChartRegular
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.NNReal.Basic

/-!
# The toric chart of an admissible sequence

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D6 of the plan for (UP_m) when the value group is not finitely generated. It builds the data of Proposition 7.5.27 of Volume 9 of the handbook (Proposition 3.47.5) from an admissible sequence: the elements `x_j`, `z_l`, `t` and the constants `c_l` meet the hypotheses of `IsToricChartData`. With `IsToricChartData.isRegularLocalRing` this gives the regular toric chart of the data (D1).

## The setting

Let `K` be a field (the field `K_0` of Setting RF), let `ν` be a valuation of `K[X]` (the variable `X` is the element `y` of the handbook), and let `u : ℤ^m → Kˣ` be the Laurent monomials, as in `Singularity.T3AdmissibleSequence`. Let `E` be a field with an injective map `K[X] → E` (in the handbook, `E = K_0(y)`), and let `v` be a valuation of `E` with `v = ν` on `K[X]`. The valuation has rank one: there is a strictly monotone map `θ : Γ₀ → ℝ≥0` of monoids with zero. The real value of `g` is `-log θ(v(g))`, the additive value of the handbook.

The monomial map `ev : k[X^{±1}] → E` of the data (D1) is `evOf g`, for a family `g` of units of `E` indexed by `ι ⊕ Fin (n + 1)`, with `g (Sum.inl i) = u_i` and `g (Sum.inr j) = Q_j`. The weight `w` of (D1) is `dataWeight θ v g`, the map `a ↦ ∑ a_c ν(g_c)` with the real values.

## Main results

* `Singularity.T3ToricChartData.evOf`: the homomorphism `a ↦ ∏ g_c^{a_c}` from `ℤ^σ` to a commutative group.
* `Singularity.T3ToricChartData.logv_valU_evOf`: `ν(ev(X^a)) = w(a)` in the data (D1).
* `Singularity.T3ToricChartData.ev_boxExp`: the box monomial `u^a Q^α` is `ev(X^{exp(N)})` for its exponent `exp(N) = (a, α, 0)`.
* `Singularity.T3ToricChartData.exists_isToricChartData`: Lemma 7.5.24 and the proof of Proposition 7.5.27 for the data (D1). Let `Q 0, ..., Q n` be admissible with coefficients in `L_0`, and let `ψ ∈ L_0[y]` be monic of degree `d_{n+2}` with `ν(ψ) > e_{n+1} γ_{n+1}`. Let `W_0` be a finite set with `w ≥ 0` on `W_0`. Then there are the exponents `exp(M_l)` of Lemma 7.5.18, constants `c_l ∈ k^×`, a finite set `W ⊇ W_0 ∪ S_rel` and a cone basis `B = (β, r)` (Lemma 7.5.26) with `r_l = e_l ε_{m+l} - exp(M_l)`, such that `x_j = ev(X^{β_j})`, `z_l = ev(X^{r_l})`, `c_l` and `t = ψ / M_n` satisfy `IsToricChartData`. The image of `w` has the rank `m`.

## The proof

The proof follows Lemma 7.5.24 and the proof of Proposition 7.5.27. Lemma 7.5.18 (`T3AdmissibleSequence.exists_relation`) gives, for each `l`, the box monomial `M_l = u^a Q^α` with the value `e_l γ_l`, the residue `c_l` of `Q_l^{e_l} / M_l`, and the expansion `ψ_l = Q_l^{e_l} - c_l M_l + ∑ c' u^b Q^β` with `ψ_l = Q_{l+1}` for `l < n` and `ψ_n = ψ`. All terms of the sum have values larger than `e_l γ_l`. In `E`, dividing by `M_l` gives `z_l - c_l = ψ_l / M_l - ∑ c' ev(X^{exp(N) - exp(M_l)})`. For `l < n` the first term is `ev(X^{ε_{m+l+1} - exp(M_l)})`, and for `l = n` it is `t`. The set `S_rel` collects these exponents, and each has `w > 0`.

The hypotheses of `T3ToricChart.exists_basis_ker_weight` are facts on the values: the values of the `u_i` are linearly independent (`IsMonomialBasis.injective`), `w(exp(M_l)) = e_l γ_l`, the coordinates `m + j` of `exp(M_l)` vanish for `j ≥ l` (`M_l` has no factor `Q_l`), and `c γ_l ∈ Γ_l` implies `e_l ∣ c` (`T3AdmissibleSequence.zpow_mem_grp_iff`). The last one moves the real group `Γ_l` back to the group `grp ν Q l` of values, with the injectivity of `-log ∘ θ`. Then `T3ToricChart.exists_isConeBasis` gives the cone basis, and `T3ToricChart.isToricChartData_of_isConeBasis` gives the chart data.

## The scope

* The coefficients of the `Q_j` and of `ψ` lie in a `k`-subalgebra `L` of `K` that lies in the `k`-span of the monomials `u^a` (in the handbook, `L = L_0`). Lemma 7.5.20 shows that the `Q_j` can be chosen in this way. It is not proved here, and it enters as the hypothesis on the coefficients.
* The rank one of `ν` enters as the map `θ`. The setting facts of Lemma 7.5.10 enter as `IsRF` and `IsMonomialBasis`, as in `Singularity.T3AdmissibleSequence`.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5, the subsection "The chart in case (a)": the data (D1), Lemma 7.5.24, Lemma 7.5.26, the relation set, and the proof of Proposition 7.5.27 (Lemma 3.47.3, Lemma 3.47.4 and Proposition 3.47.5 of Section 3.47).
* The handbook, Volume 9, Lemma 7.5.18 (Lemma 3.46.10).
* The research notes on Target T3, A11 (link L4) and the blueprint L2 (box C6).
-/

open Polynomial Module

namespace Singularity

namespace T3ToricChartData

open T3AdmissibleSequence T3ToricChart

section LogValue

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (θ : Γ₀ →*₀ NNReal)

/-- The real additive value `-log θ(g)` of a unit `g` of `Γ₀`. -/
noncomputable def logv (g : Γ₀ˣ) : ℝ :=
  -Real.log (θ (g : Γ₀) : ℝ)

theorem theta_pos (g : Γ₀ˣ) : 0 < (θ (g : Γ₀) : ℝ) := by
  have h : θ (g : Γ₀) * θ ((g⁻¹ : Γ₀ˣ) : Γ₀) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h0 => ?_)
  rw [h0, zero_mul] at h
  exact zero_ne_one h

theorem logv_one : logv θ 1 = 0 := by
  simp [logv]

theorem logv_mul (g h : Γ₀ˣ) : logv θ (g * h) = logv θ g + logv θ h := by
  simp only [logv, Units.val_mul, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (theta_pos θ g).ne' (theta_pos θ h).ne']
  ring

theorem logv_zpow (g : Γ₀ˣ) (m : ℤ) : logv θ (g ^ m) = m * logv θ g := by
  simp only [logv, Units.val_zpow_eq_zpow_val, map_zpow₀, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem logv_div (g h : Γ₀ˣ) : logv θ (g / h) = logv θ g - logv θ h := by
  rw [div_eq_mul_inv, logv_mul, ← zpow_neg_one, logv_zpow]
  ring

theorem logv_prod {α : Type*} (s : Finset α) (f : α → Γ₀ˣ) :
    logv θ (∏ i ∈ s, f i) = ∑ i ∈ s, logv θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logv_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logv_mul, ih]

variable {θ}

theorem logv_injective (hθ : StrictMono θ) : Function.Injective (logv θ) := by
  intro g h hgh
  simp only [logv, neg_inj] at hgh
  have := Real.log_injOn_pos (Set.mem_Ioi.2 (theta_pos θ g)) (Set.mem_Ioi.2 (theta_pos θ h)) hgh
  exact Units.ext (hθ.injective (NNReal.coe_injective this))

theorem logv_lt_logv_iff (hθ : StrictMono θ) {g h : Γ₀ˣ} :
    logv θ g < logv θ h ↔ (h : Γ₀) < g := by
  simp only [logv, neg_lt_neg_iff]
  rw [Real.log_lt_log_iff (theta_pos θ h) (theta_pos θ g), NNReal.coe_lt_coe, hθ.lt_iff_lt]

theorem logv_eq_zero_iff (hθ : StrictMono θ) {g : Γ₀ˣ} : logv θ g = 0 ↔ g = 1 := by
  rw [← logv_one θ]
  exact (logv_injective hθ).eq_iff

theorem logv_pos_iff (hθ : StrictMono θ) {g : Γ₀ˣ} : 0 < logv θ g ↔ (g : Γ₀) < 1 := by
  rw [← logv_one θ, logv_lt_logv_iff hθ, Units.val_one]

end LogValue

section Monomials

variable {σ : Type*} [Fintype σ] {G : Type*} [CommGroup G]

/-- **The monomial map.** For a family `g` of elements of a commutative group, the homomorphism `ev(X^a) = ∏ g_c^{a_c}` from `ℤ^σ`, written multiplicatively. With `g = (u_1, ..., u_m, Q_1, ..., Q_n)` it is the map `ev` of the data (D1) of Volume 9, Section 7.5, on the Laurent monomials. -/
def evOf (g : σ → G) : Multiplicative (σ → ℤ) →* G where
  toFun a := ∏ c, g c ^ (Multiplicative.toAdd a c)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem evOf_apply (g : σ → G) (a : σ → ℤ) :
    evOf g (Multiplicative.ofAdd a) = ∏ c, g c ^ a c :=
  rfl

theorem evOf_single [DecidableEq σ] (g : σ → G) (c : σ) :
    evOf g (Multiplicative.ofAdd (Pi.single c 1)) = g c := by
  rw [evOf_apply]
  rw [Finset.prod_eq_single c (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ c) h)]
  rw [Pi.single_eq_same, zpow_one]

/-- Each monomial `evOf g a` lies in the subgroup generated by the `g c`. -/
theorem evOf_mem_closure (g : σ → G) (a : Multiplicative (σ → ℤ)) :
    evOf g a ∈ Subgroup.closure (Set.range g) := by
  rw [show evOf g a = ∏ c, g c ^ (Multiplicative.toAdd a c) from rfl]
  exact Subgroup.prod_mem _ fun c _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self c)) _

theorem evOf_sub (g : σ → G) (a b : σ → ℤ) :
    evOf g (Multiplicative.ofAdd (a - b)) =
      evOf g (Multiplicative.ofAdd a) / evOf g (Multiplicative.ofAdd b) := by
  rw [ofAdd_sub, _root_.map_div]

theorem evOf_zsmul (g : σ → G) (m : ℤ) (a : σ → ℤ) :
    evOf g (Multiplicative.ofAdd (m • a)) = evOf g (Multiplicative.ofAdd a) ^ m := by
  rw [ofAdd_zsmul, map_zpow]

end Monomials

section Weight

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {θ : Γ₀ →*₀ NNReal}
  {E : Type*} [Field E] {v : Valuation E Γ₀}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The value `v(g)` of a unit `g` of `E`, as a unit of `Γ₀`. -/
def valU (v : Valuation E Γ₀) : Eˣ →* Γ₀ˣ :=
  Units.map v.toMonoidWithZeroHom.toMonoidHom

@[simp] theorem coe_valU (g : Eˣ) : (valU v g : Γ₀) = v (g : E) :=
  rfl

variable (θ v) in
/-- **The weight of the data (D1).** `w(a) = ∑ a_i ν(u_i) + ∑ a_{m+j} γ_j`, with the real values `ν(g_c) = -log θ(v(g_c))` of the units `g_c`. -/
noncomputable def dataWeight (g : ι ⊕ Fin n → Eˣ) : (ι ⊕ Fin n → ℤ) →ₗ[ℤ] ℝ :=
  weight (fun i => logv θ (valU v (g (Sum.inl i)))) (fun j => logv θ (valU v (g (Sum.inr j))))

theorem dataWeight_single (g : ι ⊕ Fin n → Eˣ) (c : ι ⊕ Fin n) :
    dataWeight θ v g (Pi.single c 1) = logv θ (valU v (g c)) := by
  rw [dataWeight, weight_apply]
  cases c with
  | inl i =>
    simp [Pi.single_apply]
  | inr j =>
    simp [Pi.single_apply]

omit [DecidableEq ι] in
/-- **`ν(ev(X^a)) = w(a)`** in the data (D1) of Volume 9, Section 7.5. -/
theorem logv_valU_evOf (g : ι ⊕ Fin n → Eˣ) (a : ι ⊕ Fin n → ℤ) :
    logv θ (valU v (evOf g (Multiplicative.ofAdd a))) = dataWeight θ v g a := by
  rw [evOf_apply, map_prod, logv_prod, dataWeight, weight]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zpow, logv_zpow]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases c <;> rfl

omit [DecidableEq ι] in
theorem dataWeight_eq_zero_iff (hθ : StrictMono θ) (g : ι ⊕ Fin n → Eˣ) (a : ι ⊕ Fin n → ℤ) :
    dataWeight θ v g a = 0 ↔ v (evOf g (Multiplicative.ofAdd a) : E) = 1 := by
  rw [← logv_valU_evOf, logv_eq_zero_iff hθ, Units.ext_iff, coe_valU, Units.val_one]

omit [DecidableEq ι] in
theorem dataWeight_pos_iff (hθ : StrictMono θ) (g : ι ⊕ Fin n → Eˣ) (a : ι ⊕ Fin n → ℤ) :
    0 < dataWeight θ v g a ↔ v (evOf g (Multiplicative.ofAdd a) : E) < 1 := by
  rw [← logv_valU_evOf, logv_pos_iff hθ, coe_valU]

omit [DecidableEq ι] in
theorem dataWeight_sub_pos_iff (hθ : StrictMono θ) (g : ι ⊕ Fin n → Eˣ) (a b : ι ⊕ Fin n → ℤ) :
    0 < dataWeight θ v g (a - b) ↔
      v (evOf g (Multiplicative.ofAdd a) : E) < v (evOf g (Multiplicative.ofAdd b) : E) := by
  rw [map_sub, sub_pos, ← logv_valU_evOf, ← logv_valU_evOf, logv_lt_logv_iff hθ, coe_valU,
    coe_valU]

omit [DecidableEq ι] in
theorem dataWeight_sub_eq_zero_iff (hθ : StrictMono θ) (g : ι ⊕ Fin n → Eˣ)
    (a b : ι ⊕ Fin n → ℤ) :
    dataWeight θ v g (a - b) = 0 ↔
      v (evOf g (Multiplicative.ofAdd a) : E) = v (evOf g (Multiplicative.ofAdd b) : E) := by
  rw [map_sub, sub_eq_zero, ← logv_valU_evOf, ← logv_valU_evOf, (logv_injective hθ).eq_iff,
    Units.ext_iff, coe_valU, coe_valU]

end Weight

section BoxExponent

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {E : Type*} [Field E] [Algebra K[X] E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The exponent of a box monomial.** For a box monomial `N = u^a Q^α` of level `p ≤ n`, the vector `exp(N) = (a, α, 0) ∈ ℤ^{m+n}` of the data (D1). -/
def boxExp (a : Multiplicative (ι → ℤ)) {p : ℕ} (α : Fin p → ℕ) : ι ⊕ Fin n → ℤ :=
  Sum.elim (Multiplicative.toAdd a) fun j => if h : (j : ℕ) < p then (α ⟨j, h⟩ : ℤ) else 0

theorem eq_prod_zpow (a : Multiplicative (ι → ℤ)) :
    a = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ (Multiplicative.toAdd a i) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext x
  simp [Finset.sum_apply, Pi.single_apply]

/-- **`ev(X^{exp(N)}) = N`** for a box monomial `N = u^a Q^α` of level `p ≤ n` (the data (D1) of Volume 9, Section 7.5). -/
theorem ev_boxExp {u : Multiplicative (ι → ℤ) →* Kˣ} {Q : ℕ → K[X]} {g : ι ⊕ Fin n → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin n, (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    (a : Multiplicative (ι → ℤ)) {p : ℕ} (α : Fin p → ℕ) (hp : p ≤ n) :
    (evOf g (Multiplicative.ofAdd (boxExp a α)) : E) =
      algebraMap K[X] E (C (u a : K) * boxMon Q α) := by
  rw [evOf_apply, Fintype.prod_sum_type, Units.val_mul, Units.coe_prod, Units.coe_prod, map_mul]
  congr 1
  · set f : K →+* E := (algebraMap K[X] E).comp C with hf
    have h1 : algebraMap K[X] E (C (u a : K)) = f (u a : K) := rfl
    rw [h1]
    conv_rhs => rw [eq_prod_zpow a]
    rw [map_prod, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, hgu]
    rfl
  · set F : ℕ → E := fun j => if h : j < p then algebraMap K[X] E (Q j) ^ α ⟨j, h⟩ else 1
      with hF
    have h1 : ∀ j : Fin n, ((g (Sum.inr j) ^ boxExp (n := n) a α (Sum.inr j) : Eˣ) : E) =
        F j := by
      intro j
      rw [Units.val_zpow_eq_zpow_val, hgQ]
      by_cases h : (j : ℕ) < p
      · simp [boxExp, hF, h]
      · simp [boxExp, hF, h]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Fin.prod_univ_eq_prod_range F n]
    rw [← Finset.prod_subset (Finset.range_subset_range.2 hp) fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      simp [hF, not_lt.2 hj]]
    rw [← Fin.prod_univ_eq_prod_range F p, boxMon, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [hF, j.isLt]

omit [Fintype ι] [DecidableEq ι] in
theorem boxExp_inr_of_le (a : Multiplicative (ι → ℤ)) {l : ℕ} (α : Fin (l + 1) → ℕ)
    (hα : α (Fin.last l) = 0) (j : Fin n) (hj : l ≤ (j : ℕ)) :
    boxExp (n := n) a α (Sum.inr j) = 0 := by
  simp only [boxExp, Sum.elim_inr]
  split_ifs with h
  · have : (⟨j, h⟩ : Fin (l + 1)) = Fin.last l := Fin.ext (by simp; omega)
    rw [this, hα, Nat.cast_zero]
  · rfl

omit [Fintype ι] [DecidableEq ι] in
theorem boxExp_zero (a : ι → ℤ) (α : Fin 0 → ℕ) :
    boxExp (n := n) (Multiplicative.ofAdd a) α = Sum.elim a 0 := by
  funext c
  cases c with
  | inl i => rfl
  | inr j => simp [boxExp]

end BoxExponent

section Chart

variable {K k : Type*} [Field K] [Field k] [Algebra k K]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {ν : Valuation K[X] Γ₀}
  {E : Type*} [Field E] [Algebra K[X] E] [Algebra k E] [IsScalarTower k K[X] E]
  {v : Valuation E Γ₀}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {u : Multiplicative (ι → ℤ) →* Kˣ}

theorem algebraMap_k_eq (c : k) :
    algebraMap k E c = algebraMap K[X] E (C (algebraMap k K c)) := by
  rw [IsScalarTower.algebraMap_apply k K[X] E, Polynomial.algebraMap_apply]

/-- **The chart data of an admissible sequence.** Lemma 7.5.24, Lemma 7.5.26 and the proof of Proposition 7.5.27 of Volume 9 (Lemma 3.47.3, Lemma 3.47.4 and Proposition 3.47.5) for the data (D1). Let `Q 0, ..., Q n` be admissible (in the handbook `Q_1, ..., Q_{n+1}`) and let `ψ` be monic of degree `d_{n+2}` with `ν(ψ) > e_{n+1} γ_{n+1}`, all with coefficients in a `k`-subalgebra `L` of `K` that lies in the `k`-span of the monomials `u^a` (the ring `L_0`). Let `ev = evOf g` with `g = (u_1, ..., u_m, Q_0, ..., Q_n)` in `E`, let `w` be the weight of (D1), and let `W_0` be a finite set with `w ≥ 0` on `W_0`.

Then there are exponents `exp(M_l)` with `ev(X^{exp(M_l)}) = M_l` of the value `e_l γ_l`, constants `c_l ∈ k^×`, a finite set `W ⊇ W_0` and a basis `B = (β, r)` of `ℤ^{m+n+1}` with these properties: `B` is a cone basis for `w`, the relation vectors `r_l = e_l ε_{m+l} - exp(M_l)` and `W`; the elements `x_j = ev(X^{β_j})`, `z_l = ev(X^{r_l})`, the constants `c_l` and `t = ψ / M_n` satisfy `IsToricChartData`; `t + c_n` is a `k`-combination of monomials `ev(X^a)` in `A'` (the form of `t` that Lemma A11.4 uses); and the image of `w` has the rank `m`. -/
theorem exists_isToricChartData {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ) (hrf : IsRF ν k)
    (hu : IsMonomialBasis ν u) (hv : ∀ f, v (algebraMap K[X] E f) = ν f) {n : ℕ}
    {Q : ℕ → K[X]} (hQ : IsAdmissible ν Q (n + 1)) {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    {ψ : K[X]} (hψ : ψ.Monic) (hψd : ψ.natDegree = deg ν Q (n + 1))
    (hψv : ν ψ < ν (Q n ^ idx ν Q n)) (L : Subalgebra k K)
    (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (huL : ∀ b, (u b : K) ∈ L) (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype)
    (hψL : ψ ∈ liftsRing L.toSubring.subtype)
    (W₀ : Finset (ι ⊕ Fin (n + 1) → ℤ)) (hW₀ : ∀ a ∈ W₀, 0 ≤ dataWeight θ v g a) :
    ∃ (mexp : Fin (n + 1) → ι ⊕ Fin (n + 1) → ℤ) (c : Fin (n + 1) → k)
      (W : Finset (ι ⊕ Fin (n + 1) → ℤ))
      (B : Basis (Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) ⊕ Fin (n + 1)) ℤ
        (ι ⊕ Fin (n + 1) → ℤ)),
      W₀ ⊆ W ∧
      (∀ l, v (evOf g (Multiplicative.ofAdd (mexp l)) : E) = ν (Q l ^ idx ν Q l)) ∧
      IsConeBasis (dataWeight θ v g) (relVec (fun l => idx ν Q l) mexp) (W : Set _) B ∧
      IsToricChartData v (chartX B (evOf g)) (chartZ B (evOf g)) c
        (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) ∧
      algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E) -
          algebraMap k E (-c (Fin.last n)) ∈ Submodule.span k
        {μ : E | μ ∈ toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)) ∧
          ∃ a, ((evOf g a : Eˣ) : E) = μ} ∧
      finrank ℤ (LinearMap.range (dataWeight θ v g)) = Fintype.card ι := by
  classical
  set φ := algebraMap K[X] E with hφ
  set ev := evOf g with hev
  set w := dataWeight θ v g with hw
  set e : Fin (n + 1) → ℕ := fun l => idx ν Q l with he
  -- the polynomial `ψ_l` of the relation at the level `l`
  set ψ' : Fin (n + 1) → K[X] := fun l => if (l : ℕ) < n then Q (l + 1) else ψ with hψ'
  have hQmon : ∀ j < n + 1, (Q j).Monic := hQ.monic
  have hψ'prop : ∀ l : Fin (n + 1), (ψ' l).Monic ∧ (ψ' l).natDegree = deg ν Q (l + 1) ∧
      ν (ψ' l) < ν (Q l ^ idx ν Q l) ∧ ψ' l ∈ liftsRing L.toSubring.subtype := by
    intro l
    by_cases hl : (l : ℕ) < n
    · simp only [hψ', hl, ↓reduceIte]
      have hQl := hQ.mono (show (l : ℕ) + 1 ≤ n + 1 by omega)
      obtain ⟨-, -, -, g', hg'm, hg'd, hg'v⟩ := exists_lt_pow_idx hrf hQl
      refine ⟨hQ.monic _ (by omega), hQ.natDegree_eq _ (by omega),
        (hQ.isLeast _ (by omega) g' hg'm hg'd).trans_lt hg'v, hQL _ (by omega)⟩
    · have hln : (l : ℕ) = n := by omega
      simp only [hψ', hl, ↓reduceIte]
      refine ⟨hψ, by rw [hψd, hln], ?_, hψL⟩
      have : Q l = Q n := by rw [hln]
      rw [this, show idx ν Q l = idx ν Q n by rw [hln]]
      exact hψv
  -- Lemma 7.5.18 at each level
  have key : ∀ l : Fin (n + 1), ∃ a : Multiplicative (ι → ℤ), ∃ α : Fin ((l : ℕ) + 1) → ℕ,
      α ∈ box ν Q ((l : ℕ) + 1) ∧ α (Fin.last l) = 0 ∧
      ν (C (u a : K) * boxMon Q α) = ν (Q l ^ idx ν Q l) ∧
      ∃ c : k, c ≠ 0 ∧ ∃ (s : Finset ((Fin ((l : ℕ) + 1) → ℕ) × Multiplicative (ι → ℤ)))
        (c' : (Fin ((l : ℕ) + 1) → ℕ) × Multiplicative (ι → ℤ) → k),
        (∀ p ∈ s, c' p ≠ 0 ∧ p.1 ∈ box ν Q ((l : ℕ) + 1)) ∧
        ψ' l - Q l ^ idx ν Q l + C (algebraMap k K c) * (C (u a : K) * boxMon Q α) =
          ∑ p ∈ s, C (algebraMap k K (c' p) * (u p.2 : K)) * boxMon Q p.1 ∧
        ∀ p ∈ s, ν (C (algebraMap k K (c' p) * (u p.2 : K)) * boxMon Q p.1) <
          ν (Q l ^ idx ν Q l) := by
    intro l
    have hQl := hQ.mono (show (l : ℕ) + 1 ≤ n + 1 by omega)
    obtain ⟨a, α, hα, hlast, hvM, c, hc0, -, hrest⟩ := exists_relation hrf hu hQl
    obtain ⟨hm, hd, hval, hL⟩ := hψ'prop l
    obtain ⟨-, -, hexp⟩ := hrest (ψ' l) hm hd hval
    obtain ⟨s, c', hs, hsum, hlt⟩ := hexp L hLspan huL
      (fun j hj => hQL j (by omega)) hL
    exact ⟨a, α, hα, hlast, hvM, c, hc0, s, c', hs, hsum, hlt⟩
  choose a α hα hlast hvM c hc0 s c' hs hsum hlt using key
  -- the exponents of the `M_l`
  set mexp : Fin (n + 1) → ι ⊕ Fin (n + 1) → ℤ := fun l => boxExp (a l) (α l) with hmexp
  have hevb : ∀ (b : Multiplicative (ι → ℤ)) {p : ℕ} (β : Fin p → ℕ), p ≤ n + 1 →
      (ev (Multiplicative.ofAdd (boxExp b β)) : E) = φ (C (u b : K) * boxMon Q β) :=
    fun b p β hp => ev_boxExp hgu hgQ b β hp
  have hMev : ∀ l, (ev (Multiplicative.ofAdd (mexp l)) : E) = φ (C (u (a l) : K) *
      boxMon Q (α l)) := fun l => hevb _ _ (by omega)
  have hvMl : ∀ l, v (ev (Multiplicative.ofAdd (mexp l)) : E) = ν (Q l ^ idx ν Q l) := by
    intro l
    rw [hMev, hv, hvM]
  have hQ0 : ∀ j < n + 1, ν (Q j) ≠ 0 := fun j hj h => (hQmon j hj).ne_zero (hrf.map_eq_zero _ h)
  have hevQ : ∀ j : Fin (n + 1), (ev (Multiplicative.ofAdd (Pi.single (Sum.inr j) 1)) : E) =
      φ (Q j) := by
    intro j
    rw [hev, evOf_single, hgQ]
  -- the value conditions of Lemma 7.5.24
  have hM : ∀ l, weight (fun i => logv θ (valU v (g (Sum.inl i))))
      (fun j => logv θ (valU v (g (Sum.inr j)))) (mexp l) =
      e l * logv θ (valU v (g (Sum.inr l))) := by
    intro l
    have h1 : w (mexp l - (e l : ℤ) • Pi.single (Sum.inr l) 1) = 0 := by
      rw [hw, dataWeight_sub_eq_zero_iff hθ, evOf_zsmul, Units.val_zpow_eq_zpow_val,
        ← hev, hevQ, hvMl, zpow_natCast, map_pow, map_pow, hv]
    rw [map_sub, sub_eq_zero, map_zsmul, hw, dataWeight_single, zsmul_eq_mul] at h1
    change dataWeight θ v g (mexp l) = _
    rw [h1]
    push_cast
    rfl
  have hMz : ∀ l j : Fin (n + 1), l ≤ j → mexp l (Sum.inr j) = 0 :=
    fun l j hlj => boxExp_inr_of_le (a l) (α l) (hlast l) j hlj
  have he0 : ∀ l, e l ≠ 0 := fun l => hQ.idx_ne_zero l (by omega)
  have hlin : ∀ b : ι → ℤ, ∑ i, (b i : ℝ) * logv θ (valU v (g (Sum.inl i))) = 0 → b = 0 := by
    intro b hb
    have h1 : w (Sum.elim b 0) = 0 := by
      rw [hw, dataWeight, weight_apply]
      simpa using hb
    rw [hw, dataWeight_eq_zero_iff hθ, ← boxExp_zero b (Fin.elim0 : Fin 0 → ℕ), ← hev,
      hevb _ _ (Nat.zero_le _), hv] at h1
    simp only [boxMon, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have h2 := hu.injective (Multiplicative.ofAdd b) 1 (by rw [h1, map_one, Units.val_one,
      C_1, map_one])
    exact Multiplicative.ofAdd.injective h2
  have hdvd : ∀ (l : Fin (n + 1)) (z : ℤ), (z : ℝ) * logv θ (valU v (g (Sum.inr l))) ∈
      lowerGroup (fun i => logv θ (valU v (g (Sum.inl i))))
        (fun j => logv θ (valU v (g (Sum.inr j)))) l → (e l : ℤ) ∣ z := by
    intro l z hz
    -- the vectors with no coordinates `m + j` for `j ≥ l`
    let S : AddSubgroup (ι ⊕ Fin (n + 1) → ℤ) :=
      { carrier := {b | ∀ j : Fin (n + 1), (l : ℕ) ≤ j → b (Sum.inr j) = 0}
        zero_mem' := fun j _ => rfl
        add_mem' := fun {x y} hx hy j hj => by simp [hx j hj, hy j hj]
        neg_mem' := fun {x} hx j hj => by simp [hx j hj] }
    have hle : lowerGroup (fun i => logv θ (valU v (g (Sum.inl i))))
        (fun j => logv θ (valU v (g (Sum.inr j)))) l ≤ S.map w.toAddMonoidHom := by
      rw [lowerGroup, AddSubgroup.closure_le]
      rintro x (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨Pi.single (Sum.inl i) 1, fun j _ => by simp, ?_⟩
        simp [hw, dataWeight_single]
      · refine ⟨Pi.single (Sum.inr j) 1, fun j' hj' => ?_, ?_⟩
        · have : j' ≠ j := fun h => by subst h; omega
          simp [this]
        · simp [hw, dataWeight_single]
    obtain ⟨b, hbS, hbw⟩ := hle hz
    have h1 : w (b - z • Pi.single (Sum.inr l) 1) = 0 := by
      simp only [LinearMap.toAddMonoidHom_coe] at hbw
      rw [map_sub, map_zsmul, hw, dataWeight_single, ← hw, hbw, zsmul_eq_mul, sub_self]
    have h2 : valU v (ev (Multiplicative.ofAdd b)) = valUnit ν (Q l) ^ z := by
      rw [hw, dataWeight_sub_eq_zero_iff hθ, evOf_zsmul, ← hev] at h1
      apply Units.ext
      rw [coe_valU, h1, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, hev,
        evOf_single, hgQ, map_zpow₀, hv, coe_valUnit (hQ0 l (by omega))]
    have hmem : valU v (ev (Multiplicative.ofAdd b)) ∈ grp ν Q l := by
      rw [hev, evOf_apply, map_prod]
      refine Subgroup.prod_mem _ fun c _ => ?_
      rw [map_zpow]
      cases c with
      | inl i =>
        refine Subgroup.zpow_mem _ (constGroup_le_grp Q l ?_) _
        refine mem_constGroup.2 ⟨_, (u (Multiplicative.ofAdd (Pi.single i 1))).ne_zero, ?_⟩
        rw [coe_valU, hgu, hv]
      | inr j =>
        by_cases hj : (l : ℕ) ≤ j
        · rw [hbS j hj, zpow_zero]
          exact Subgroup.one_mem _
        · refine Subgroup.zpow_mem _ (grp_mono Q (show (j : ℕ) + 1 ≤ l by omega)
            (?_ : _ ∈ grp ν Q ((j : ℕ) + 1))) _
          have : valU v (g (Sum.inr j)) = valUnit ν (Q j) := by
            apply Units.ext
            rw [coe_valU, hgQ, hv, coe_valUnit (hQ0 j (by omega))]
          rw [this]
          exact valUnit_mem_grp_succ Q j
    rw [h2] at hmem
    exact (zpow_mem_grp_iff Q l z).1 hmem
  -- the basis of the kernel (Lemma 7.5.24)
  obtain ⟨rb, hrb⟩ := exists_basis_ker_weight hlin he0 hdvd hM hMz
  have hfin := finrank_range_weight hlin he0 hdvd hM hMz
  -- the relation set
  set Wrel : Finset (ι ⊕ Fin (n + 1) → ℤ) :=
    ((Finset.univ.filter fun l : Fin (n + 1) => (l : ℕ) < n).image fun l : Fin (n + 1) =>
      if hl : (l : ℕ) < n then
        Pi.single (Sum.inr (⟨(l : ℕ) + 1, by omega⟩ : Fin (n + 1))) 1 - mexp l else 0) ∪
      Finset.univ.biUnion fun l => (s l).image fun p => boxExp p.2 p.1 - mexp l with hWrel
  set W := W₀ ∪ Wrel with hW
  -- the terms of the relations have positive weight
  have hHpos : ∀ l, ∀ p ∈ s l, 0 < w (boxExp p.2 p.1 - mexp l) := by
    intro l p hp
    rw [hw, dataWeight_sub_pos_iff hθ, ← hev, hevb _ _ (by omega), hv, hvMl]
    have h := hlt l p hp
    rwa [C_mul, mul_assoc, map_mul, hrf.map_algebraMap _ (hs l p hp).1, one_mul] at h
  have hQpos : ∀ l : Fin (n + 1), ∀ hl : (l : ℕ) < n,
      0 < w (Pi.single (Sum.inr (⟨(l : ℕ) + 1, by omega⟩ : Fin (n + 1))) 1 - mexp l) := by
    intro l hl
    rw [hw, dataWeight_sub_pos_iff hθ, ← hev, hevQ, hv, hvMl]
    have h := (hψ'prop l).2.2.1
    simp only [hψ', hl, ↓reduceIte] at h
    exact h
  have hWrel : ∀ x ∈ Wrel, 0 < w x := by
    intro x hx
    rw [hWrel, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      have hl' := (Finset.mem_filter.1 hl).2
      simp only [hl', ↓reduceDIte]
      exact hQpos l hl'
    · obtain ⟨l, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact hHpos l p hp
  have hWnn : ∀ x ∈ W, 0 ≤ w x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hW₀ x hx
    · exact (hWrel x hx).le
  -- the cone basis (Lemma 7.5.26)
  obtain ⟨B, hB0⟩ := exists_isConeBasis w rb W hWnn
  have hB : IsConeBasis w (relVec e mexp) (W : Set _) B :=
    { hB0 with inr_eq := fun l => (hB0.inr_eq l).trans (hrb l) }
  have hr : ∀ l, w (relVec e mexp l) = 0 := weight_relVec hM
  -- the relations in `E`, divided by `M_l`
  have hMne : ∀ l, (ev (Multiplicative.ofAdd (mexp l)) : E) ≠ 0 := fun l =>
    (ev (Multiplicative.ofAdd (mexp l))).ne_zero
  have hrelE : ∀ l, (ev (Multiplicative.ofAdd (relVec e mexp l)) : E) - algebraMap k E (c l) =
      φ (ψ' l) / (ev (Multiplicative.ofAdd (mexp l)) : E) -
        ∑ p ∈ s l, algebraMap k E (c' l p) *
          (ev (Multiplicative.ofAdd (boxExp p.2 p.1 - mexp l)) : E) := by
    intro l
    set D := (ev (Multiplicative.ofAdd (mexp l)) : E) with hD
    have hrv : (ev (Multiplicative.ofAdd (relVec e mexp l)) : E) = φ (Q l) ^ e l / D := by
      rw [relVec, evOf_sub, evOf_zsmul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        hevQ, zpow_natCast]
    have hterm : ∀ p ∈ s l, (ev (Multiplicative.ofAdd (boxExp p.2 p.1 - mexp l)) : E) =
        φ (C (u p.2 : K) * boxMon Q p.1) / D := by
      intro p _
      rw [evOf_sub, Units.val_div_eq_div_val, hevb _ _ (by omega)]
    have hφrel := congrArg φ (hsum l)
    simp only [map_add, map_sub, map_mul, map_sum, map_pow] at hφrel
    have hsumE : ∑ p ∈ s l, algebraMap k E (c' l p) *
        (ev (Multiplicative.ofAdd (boxExp p.2 p.1 - mexp l)) : E) =
        (φ (ψ' l) - φ (Q l) ^ e l + algebraMap k E (c l) * D) / D := by
      rw [Finset.sum_congr rfl fun p hp => by rw [hterm p hp], hD, hMev, map_mul,
        algebraMap_k_eq (K := K), hφrel, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, algebraMap_k_eq (K := K)]
      ring
    have hD0 : D ≠ 0 := hMne l
    rw [hsumE, hrv]
    field_simp
    ring
  -- the element `t`
  set t := φ ψ / (ev (Multiplicative.ofAdd (mexp (Fin.last n))) : E) with ht
  have hψlast : ψ' (Fin.last n) = ψ := by simp [hψ']
  have hmemW : ∀ l, ∀ p ∈ s l, boxExp p.2 p.1 - mexp l ∈ W := by
    intro l p hp
    refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩
  have hzB : ∀ l, chartZ B ev l = (ev (Multiplicative.ofAdd (relVec e mexp l)) : E) := by
    intro l
    rw [chartZ, hB.inr_eq]
  have ht' : t = chartZ B ev (Fin.last n) - algebraMap k E (c (Fin.last n)) +
      ∑ p ∈ s (Fin.last n), algebraMap k E (c' (Fin.last n) p) *
        (ev (Multiplicative.ofAdd (boxExp p.2 p.1 - mexp (Fin.last n))) : E) := by
    have h := hrelE (Fin.last n)
    rw [hψlast, ← ht, ← hzB] at h
    rw [h]
    ring
  have htform : t - algebraMap k E (-c (Fin.last n)) ∈ Submodule.span k
      {μ : E | μ ∈ toricAlgebra k (chartX B ev) (chartZ B ev) ∧ ∃ a, ((ev a : Eˣ) : E) = μ} := by
    have e : t - algebraMap k E (-c (Fin.last n)) = chartZ B ev (Fin.last n) +
        ∑ p ∈ s (Fin.last n), algebraMap k E (c' (Fin.last n) p) *
          (ev (Multiplicative.ofAdd (boxExp p.2 p.1 - mexp (Fin.last n))) : E) := by
      rw [ht', map_neg]
      ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.subset_span
      ⟨IsToricChartData.z_mem (x := chartX B ev) (z := chartZ B ev) _,
        Multiplicative.ofAdd (B (Sum.inr (Fin.last n))), rfl⟩)
      (Submodule.sum_mem _ fun p hp => ?_)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨ev_mem_toricAlgebra B ev (hB.nonneg _ (hmemW _ p hp)), _, rfl⟩)
  refine ⟨mexp, c, W, B, Finset.subset_union_left, hvMl, hB, ?_, htform, hfin⟩
  refine isToricChartData_of_isConeBasis hB hr ev ?_ ?_ ?_ (fun l => hc0 l) ?_ ?_ ?_
  · intro x
    rw [algebraMap_k_eq (K := K), hv]
    by_cases hx : x = 0
    · rw [hx, map_zero, C_0, map_zero]
      exact zero_le_one' Γ₀
    · exact (hrf.map_algebraMap x hx).le
  · intro x hx
    exact (dataWeight_eq_zero_iff hθ g x).1 hx
  · intro x hx
    exact (dataWeight_pos_iff hθ g x).1 hx
  · -- `t ∈ A'`
    change t ∈ _
    rw [ht']
    refine Subalgebra.add_mem _ (Subalgebra.sub_mem _ (IsToricChartData.z_mem _)
      (Subalgebra.algebraMap_mem _ _)) (Subalgebra.sum_mem _ fun p hp => ?_)
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact ev_mem_toricAlgebra B ev (hB.nonneg _ (hmemW _ p hp))
  · -- `v(t) < 1`
    rw [map_div₀, hv, hvMl]
    have hpos : 0 < ν (Q n ^ idx ν Q n) := by
      rw [map_pow]
      exact pow_pos (zero_lt_iff.2 (hQ0 n (by omega))) _
    rw [show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl]
    exact (div_lt_one₀ hpos).2 hψv
  · -- the relations
    intro l
    rw [hzB, hrelE l]
    set T := insert t ((fun a => ((ev (Multiplicative.ofAdd a) : Eˣ) : E)) ''
      {a | a ∈ (W : Set _) ∧ 0 < w a}) with hT
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · refine Submodule.subset_span ?_
      by_cases hl : (l : ℕ) < n
      · refine Set.mem_insert_of_mem _ ⟨Pi.single (Sum.inr (⟨(l : ℕ) + 1, by omega⟩ :
          Fin (n + 1))) 1 - mexp l, ⟨?_, hQpos l hl⟩, ?_⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, by simp only [hl, ↓reduceDIte]⟩
        · simp only
          rw [evOf_sub, Units.val_div_eq_div_val, hevQ]
          simp [hψ', hl]
          rfl
      · have hln : l = Fin.last n := Fin.ext (by simp; omega)
        subst hln
        rw [hψlast, ← ht]
        exact Set.mem_insert _ _
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        ⟨_, ⟨hmemW l p hp, hHpos l p hp⟩, rfl⟩))

end Chart

end T3ToricChartData

end Singularity
