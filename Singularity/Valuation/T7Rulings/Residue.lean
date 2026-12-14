/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Rulings.LeastTerms
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Module

/-!
# The exceptional tie and residue lines (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the algebra, the lattices and the arithmetic of Section 11.62 of Volume 9 of the handbook, "The exceptional tie and residue lines".

## Main results

* `prod_zpow_eq_zpow_sum`, `monomial_change`, `residue_mulVec`, `step_matrix_det` (Lemma 11.62.1, part 2): if `u_k = ∏_j u'_j^{M_kj}`, then `u^α = u'^{Mᵀα}`. Residues commute with an integer matrix. The two transition matrices of one step of Definition 11.11.2 have the determinants `1` and `-1`.
* `residue_ne_zero_of_span_eq_top` (Lemma 11.62.1, part 3): if the components of a vector generate the unit ideal of a local ring, then its residue is not `0`. So `ω_g ≠ 0`.
* `derivation_unit_mul`, `isUnit_intCast_mul_add`, `zsmul_mem_iff_dvd`, `derivation_add_pow` (Lemma 11.62.1, part 4): `δ_j(ε u^α) = u^α(α_j ε + δ_j ε)`, the element `α_j ε + δ_j ε` is a unit if `p ∤ α_j`, the value of `u^α` lies in `p Γ_F` if and only if `α ∈ p ℤ^2`, and `δ_j(g + c^p) = δ_j g`.
* `reduce`, `mem_ker_reduce`, `index_ker_reduce`, `index_squeeze`, `card_map_reduce`, `eq_zmultiples_of_card`, `mem_lattice_iff` (Theorem 11.62.2, parts 1 and 2): the lattices `L` with `p ℤ^2 ⊆ L ⊆ ℤ^2` and the subgroups `ℓ = L / p ℤ^2` of `𝔽_p^2`. Two indices at most `p` with the product `p^2` are both `p`. A lattice of index `p` gives a line, and each nonzero vector of the line spans it. If `α ∈ L \ p ℤ^2`, then `L = p ℤ^2 + ℤ α`, which is `Γ_g = p Γ_F + ℤ ν(g)`.
* `derivation_sum_pow_mul` (Theorem 11.62.2, part 2): `D(∑ c_j^p g^j) = φ D g` with `φ = ∑ j c_j^p g^(j - 1)`.
* `det2`, `det2_eq_zero_iff`, `zmultiples_eq_iff_det2`, `residue_lines_iff` (Theorem 11.62.2, part 3): for nonzero `v, v' ∈ 𝔽_p^2` and `c, c' ∈ k^×`, the vectors `c v` and `c' v'` of `k^2` are dependent if and only if `v` and `v'` span the same line.
* `leastSet_const_add`, `leastSet_prepValue_base`, `zpow_sign`, `mulVec_eq_zero_iff`, `sum_smul_mulVec_eq_zero_iff` (Proposition 11.62.3): the set `T - pM` does not depend on the preparation, the residue `c_ζ^(n_e - n_e')` does not change under `r₀ ↦ -r₀`, and an invertible matrix does not change whether `Λ(f)` is `0`.
* `x1_eq`, `wp_eq`, `x1_pow_add`, `up_eq_div`, `not_mem_zspan`, `coords_of_mem_span`, `tie_false`, `caseC_value` (Theorem 11.62.4): the identities of the field `F'_1`, `(γ₁ - τ)/p ∉ ℤ γ₁ + ℤ τ`, the coordinates of `τ ∈ ℚ γ₁`, the contradiction `p^2 γ₃ ∉ ℚ γ₁` of part 3, and the value `ν(U₁) = γ₁ + p^2 γ₃` of part 4.
* `none_mem_leastSet`, `smul_add_smul_ne_zero` (Corollary 11.62.5, part 3): `δ ≤ p μ` gives `pM ∈ T`, and `a ω_U + β ω_V ≠ 0` if `a ≠ 0` and `det(ω_U, ω_V) ≠ 0`.
* `b5_split`, `zero_modEq_iff` (Proposition 11.62.6): `b_5 = g₀ + g₁ x₂^(p(p - 1))` and `0 ≡ p(p - 1) mod d` if and only if `d ∣ p(p - 1)`.
* `monoDeriv`, `example7_g1`, `example7_g2`, `example7_g3`, `example7_value` (Example 11.62.7), `det2_neg_add`, `not_dvd_of_det2`, `caseB_identities` (Example 11.62.8).
* `exercise_11_62_1`, `exercise_11_62_2`, `exercise_11_62_3`, `exercise_11_62_4`, `not_mem_zpowInv`, `exercise_11_62_5` (the exercises of Section 11.62).

## What is not proved

The geometric inputs are not in Lean. The module does not prove Lemma 11.53.4, the existence of the sequence of Definition 11.11.2, the regular local rings `R_i`, adapted indices, the modules `J_{D_i}(g)`, the isomorphism `Γ_F ≅ ℤ^2` (Volume 3, Corollary 2.2.4), the fundamental inequality (Volume 3, Theorem 3.1.2), `[F : F^p] = p^2` or the criterion `g ∈ F^p ⇔ dg = 0` ([Mat, Section 26]). These facts enter as hypotheses: the index bounds of `index_squeeze`, the lattice `L` with its index, and the vectors and scalars of `residue_lines_iff`. The value group of `k(x₁, t)` is not computed. Theorem 11.53.5, Theorem 11.54.3 and Lemma 11.53.1 are not in Lean, so the module does not prove that a step is unobstructed or that a good ring exists. Example 11.62.7 is checked only in the polynomial ring `k[u₁, u₂]`, with the derivations `u_j ∂/∂u_j`. Remark 11.62.9 and Problem 11.62.10 are not formalized. Problem 11.62.10 is open.
-/

namespace Singularity

namespace T7Rulings

open Matrix

/-! ### Lemma 11.62.1: charts along the sequence -/

section Charts

/-- A product of powers of one element is the power with the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (a : G)
    (f : ι → ℤ) : ∏ k ∈ s, a ^ f k = a ^ ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- **Lemma 11.62.1, part 2, the monomials.** If `u_k = ∏_j u'_j^{M_kj}` for the rows `M_k` of `M`, then `u^α = u'^{Mᵀα}` for each `α`. -/
theorem monomial_change {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] (u' : ι → G)
    (M : Matrix ι ι ℤ) (α : ι → ℤ) :
    ∏ k, (∏ j, u' j ^ M k j) ^ α k = ∏ j, u' j ^ (Mᵀ *ᵥ α) j := by
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_zpow_eq_zpow_sum]
  rfl

/-- **Lemma 11.62.1, part 3, the residues.** Taking residues commutes with an integer matrix: if `δ' g = Mᵀ δ g`, then `ω' = M̄ᵀ ω`. -/
theorem residue_mulVec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
    [Fintype ι] (M : Matrix ι ι ℤ) (w : ι → R) :
    f ∘ (M.map (Int.cast : ℤ → R) *ᵥ w) = M.map (Int.cast : ℤ → S) *ᵥ (f ∘ w) := by
  funext i
  simp [mulVec, dotProduct, map_sum]

/-- **Lemma 11.62.1, part 2, one step.** The step `(x_j, y_j) = (x_{j+1}, x_{j+1} y_{j+1})` has the matrix with rows `(1, 0)` and `(1, 1)`, of determinant `1`. The step with the exchange `(x_j, y_j) = (y_{j+1}, x_{j+1} y_{j+1})` has the rows `(0, 1)` and `(1, 1)`, of determinant `-1`. -/
theorem step_matrix_det : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  constructor <;> simp [det_fin_two_of]

/-- **Lemma 11.62.1, part 3, `ω_g ≠ 0`.** If the components of `w` generate the unit ideal of a local ring, then one of them is a unit, and the residue vector of `w` is not `0`. -/
theorem residue_ne_zero_of_span_eq_top {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*}
    {w : ι → R} (h : Ideal.span (Set.range w) = ⊤) :
    (IsLocalRing.residue R) ∘ w ≠ 0 := by
  intro h0
  have hle : Ideal.span (Set.range w) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← IsLocalRing.residue_eq_zero_iff]
    exact congrFun h0 i
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ hle))

/-- **Lemma 11.62.1, part 4, the derivative of `ε u^α`.** If `D m = a m`, then `D(ε m) = m (a ε + D ε)`. With `D = δ_j` and `m = u^α`, this is `δ_j(ε u^α) = u^α(α_j ε + δ_j ε)`. -/
theorem derivation_unit_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {m : A} {a : ℤ} (hm : D m = a * m) (ε : A) :
    D (ε * m) = m * (a * ε + D ε) := by
  rw [D.leibniz, hm, smul_eq_mul, smul_eq_mul]
  ring

/-- **Lemma 11.62.1, part 4, a unit.** In a local ring whose residue field has the characteristic `p`, the element `a ε + x` is a unit if `p ∤ a`, `ε` is a unit and `x` lies in the maximal ideal. -/
theorem isUnit_intCast_mul_add {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}
    [CharP (IsLocalRing.ResidueField R) p] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) {ε x : R} (hε : IsUnit ε)
    (hx : x ∈ IsLocalRing.maximalIdeal R) : IsUnit ((a : R) * ε + x) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_mul, map_intCast,
    (IsLocalRing.residue_eq_zero_iff x).mpr hx, add_zero]
  refine mul_ne_zero ?_ ((IsLocalRing.residue_ne_zero_iff_isUnit ε).mpr hε)
  rwa [Ne, CharP.intCast_eq_zero_iff _ p]

/-- **Lemma 11.62.1, part 4, the nondegenerate elements.** Let `e : ℤ^2 ≅ Γ_F` be the isomorphism `α ↦ ν(u^α)`. Then `ν(u^α) ∈ p Γ_F` if and only if `α ∈ p ℤ^2`. -/
theorem zsmul_mem_iff_dvd {Γ : Type*} [AddCommGroup Γ] (e : ℤ × ℤ ≃+ Γ) (p : ℤ) (α : ℤ × ℤ) :
    (∃ γ : Γ, e α = p • γ) ↔ p ∣ α.1 ∧ p ∣ α.2 := by
  constructor
  · rintro ⟨γ, hγ⟩
    have : α = p • e.symm γ := by rw [← map_zsmul, ← hγ, AddEquiv.symm_apply_apply]
    rw [this]
    exact ⟨⟨(e.symm γ).1, by simp⟩, ⟨(e.symm γ).2, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨e (a, b), ?_⟩
    rw [← map_zsmul]
    congr 1
    ext <;> simp [ha, hb]

/-- **Lemma 11.62.1, part 4, the last claim.** In characteristic `p`, `D(g + c^p) = D g`. So `J_{D_i}(g + c^p) = J_{D_i}(g)`, `ν_J(g + c^p) = ν_J(g)` and `ω_{g + c^p} = ω_g`. -/
theorem derivation_add_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ}
    [CharP A p] (D : Derivation R A A) (g c : A) : D (g + c ^ p) = D g := by
  rw [map_add, derivation_pow_char (p := p), add_zero]

end Charts

/-! ### Theorem 11.62.2: residue lines -/

section Lattices

variable (p : ℕ)

/-- The **reduction** `ℤ^2 → 𝔽_p^2`. Its kernel is `p ℤ^2`, and the image of a lattice `L ⊇ p ℤ^2` is `ℓ = L / p ℤ^2`. -/
def reduce : ℤ × ℤ →+ ZMod p × ZMod p :=
  (Int.castAddHom (ZMod p)).prodMap (Int.castAddHom (ZMod p))

/-- The formula `reduce p n = (n₁ mod p, n₂ mod p)`. -/
theorem reduce_apply (n : ℤ × ℤ) : reduce p n = ((n.1 : ZMod p), (n.2 : ZMod p)) := rfl

/-- The reduction `ℤ^2 → 𝔽_p^2` is surjective. -/
theorem reduce_surjective : Function.Surjective (reduce p) := by
  rintro ⟨a, b⟩
  exact ⟨(a.cast, b.cast), by simp [reduce_apply]⟩

variable {p}

/-- The kernel of the reduction is `p ℤ^2`. -/
theorem mem_ker_reduce {n : ℤ × ℤ} : n ∈ (reduce p).ker ↔ (p : ℤ) ∣ n.1 ∧ (p : ℤ) ∣ n.2 := by
  rw [AddMonoidHom.mem_ker, reduce_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The index of `p ℤ^2` in `ℤ^2` is `p^2`. -/
theorem index_ker_reduce [NeZero p] : (reduce p).ker.index = p ^ 2 := by
  rw [← AddMonoidHom.comap_bot, AddSubgroup.index_comap_of_surjective _ (reduce_surjective p),
    AddSubgroup.index_bot, Nat.card_prod, Nat.card_zmod, sq]

/-- **The index squeeze.** If `a b = p^2`, `a ≤ p` and `b ≤ p`, then `a = p` and `b = p`. -/
theorem index_squeeze_nat {a b : ℕ} (hp : 0 < p) (h : a * b = p ^ 2) (ha : a ≤ p) (hb : b ≤ p) :
    a = p ∧ b = p := by
  have h1 : p * p ≤ a * p := by
    rw [← sq, ← h]
    exact Nat.mul_le_mul_left a hb
  have h2 : p * p ≤ p * b := by
    rw [← sq, ← h]
    exact Nat.mul_le_mul_right b ha
  exact ⟨le_antisymm ha (Nat.le_of_mul_le_mul_right h1 hp),
    le_antisymm hb (Nat.le_of_mul_le_mul_left h2 hp)⟩

/-- **Theorem 11.62.2, part 1, the indices.** Let `p Γ_F ⊆ Γ_g ⊆ Γ_F` with `(Γ_F : p Γ_F) = p^2`. If the fundamental inequality bounds both indices by `p`, then both indices are `p`. -/
theorem index_squeeze {G : Type*} [AddGroup G] {H K : AddSubgroup G} (hp : 0 < p) (hHK : H ≤ K)
    (hH : H.index = p ^ 2) (h1 : H.relIndex K ≤ p) (h2 : K.index ≤ p) :
    H.relIndex K = p ∧ K.index = p :=
  index_squeeze_nat hp (by rw [AddSubgroup.relIndex_mul_index hHK, hH]) h1 h2

/-- **Theorem 11.62.2, part 1, the line.** If `p ℤ^2 ⊆ L` and `L` has the index `p`, then `ℓ = L / p ℤ^2` has `p` elements. -/
theorem card_map_reduce [hp : Fact p.Prime] {L : AddSubgroup (ℤ × ℤ)} (hker : (reduce p).ker ≤ L)
    (hL : L.index = p) : Nat.card (L.map (reduce p)) = p := by
  have h1 : (L.map (reduce p)).comap (reduce p) = L := AddSubgroup.comap_map_eq_self hker
  have h2 : (L.map (reduce p)).index = p := by
    rw [← AddSubgroup.index_comap_of_surjective _ (reduce_surjective p), h1, hL]
  have h3 := AddSubgroup.card_mul_index (L.map (reduce p))
  rw [h2, Nat.card_prod, Nat.card_zmod] at h3
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos h3

/-- **A line of `𝔽_p^2` is spanned by each nonzero vector.** If `ℓ` has `p` elements and `v ∈ ℓ` is not `0`, then `ℓ = ℤ v`. -/
theorem eq_zmultiples_of_card [hp : Fact p.Prime] {ℓ : AddSubgroup (ZMod p × ZMod p)}
    (hcard : Nat.card ℓ = p) {v : ZMod p × ZMod p} (hv : v ∈ ℓ) (hv0 : v ≠ 0) :
    ℓ = AddSubgroup.zmultiples v := by
  have hpv : p • v = 0 := by
    ext <;> simp [nsmul_eq_mul]
  symm
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hv) ?_
  rw [hcard, Nat.card_zmultiples, addOrderOf_eq_prime hpv hv0]

/-- **Theorem 11.62.2, part 2, a nondegenerate element.** Let `p ℤ^2 ⊆ L` with index `p`, and let `α ∈ L` with `α ∉ p ℤ^2`. Then `ℓ = L / p ℤ^2` is spanned by `ᾱ`, and `L = p ℤ^2 + ℤ α`. This is `Γ_g = p Γ_F + ℤ ν(g)` for `g = ε u^α`. -/
theorem mem_lattice_iff [Fact p.Prime] {L : AddSubgroup (ℤ × ℤ)} (hker : (reduce p).ker ≤ L)
    (hL : L.index = p) {α : ℤ × ℤ} (hα : α ∈ L) (hα' : α ∉ (reduce p).ker) (n : ℤ × ℤ) :
    L.map (reduce p) = AddSubgroup.zmultiples (reduce p α) ∧
      (n ∈ L ↔ ∃ m : ℤ, n - m • α ∈ (reduce p).ker) := by
  have hℓ : L.map (reduce p) = AddSubgroup.zmultiples (reduce p α) :=
    eq_zmultiples_of_card (card_map_reduce hker hL) (AddSubgroup.mem_map_of_mem _ hα)
      fun h => hα' (AddMonoidHom.mem_ker.mpr h)
  refine ⟨hℓ, ?_⟩
  rw [← AddSubgroup.comap_map_eq_self hker, AddSubgroup.mem_comap, hℓ,
    AddSubgroup.mem_zmultiples_iff]
  simp only [AddMonoidHom.mem_ker, map_sub, map_zsmul, sub_eq_zero]
  exact exists_congr fun m => eq_comm

end Lattices

/-- **Theorem 11.62.2, part 2, the form `dh = φ dg`.** In characteristic `p`, `D(∑_j c_j^p g^j) = (∑_j j c_j^p g^(j - 1)) D g`. -/
theorem derivation_sum_pow_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ}
    [CharP A p] (D : Derivation R A A) (c : ℕ → A) (g : A) (n : ℕ) :
    D (∑ j ∈ Finset.range n, c j ^ p * g ^ j) =
      (∑ j ∈ Finset.range n, (j : A) * c j ^ p * g ^ (j - 1)) * D g := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.leibniz, derivation_pow_char (p := p), smul_zero, add_zero, D.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, smul_eq_mul]
  ring

section Lines

/-- The **determinant** `det(v, w) = v₁ w₂ - v₂ w₁` of two vectors of `R^2`. -/
def det2 {R : Type*} [CommRing R] (v w : R × R) : R := v.1 * w.2 - v.2 * w.1

/-- **Dependence and the determinant.** Over a field, for `v ≠ 0`, `det(v, w) = 0` if and only if `w` is a multiple of `v`. -/
theorem det2_eq_zero_iff {K : Type*} [Field K] {v w : K × K} (hv : v ≠ 0) :
    det2 v w = 0 ↔ ∃ t : K, w = t • v := by
  constructor
  · intro h
    unfold det2 at h
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      refine ⟨w.2 / v.2, Prod.ext ?_ ?_⟩
      · show w.1 = w.2 / v.2 * v.1
        rw [h1, mul_zero]
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · show w.2 = w.2 / v.2 * v.2
        exact (div_mul_cancel₀ _ h2).symm
    · refine ⟨w.1 / v.1, Prod.ext ?_ ?_⟩
      · show w.1 = w.1 / v.1 * v.1
        exact (div_mul_cancel₀ _ h1).symm
      · show w.2 = w.1 / v.1 * v.2
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        linear_combination h
  · rintro ⟨t, rfl⟩
    show v.1 * (t * v.2) - v.2 * (t * v.1) = 0
    ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Theorem 11.62.2, part 3, over `𝔽_p`.** For nonzero `v, v' ∈ 𝔽_p^2`, the lines `ℤ v` and `ℤ v'` are equal if and only if `det(v, v') = 0`. -/
theorem zmultiples_eq_iff_det2 {v v' : ZMod p × ZMod p} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    AddSubgroup.zmultiples v = AddSubgroup.zmultiples v' ↔ det2 v v' = 0 := by
  have key : ∀ a b : ZMod p × ZMod p, a ≠ 0 → det2 a b = 0 → b ∈ AddSubgroup.zmultiples a := by
    intro a b ha hab
    obtain ⟨t, rfl⟩ := (det2_eq_zero_iff ha).mp hab
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(t.val : ℤ), ?_⟩
    ext <;> simp [zsmul_eq_mul]
  constructor
  · intro h
    have : v' ∈ AddSubgroup.zmultiples v := h ▸ AddSubgroup.mem_zmultiples v'
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp this
    show v.1 * (m • v).2 - v.2 * (m • v).1 = 0
    rw [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul]
    ring
  · intro h
    refine le_antisymm (AddSubgroup.zmultiples_le.mpr (key v' v hv' ?_))
      (AddSubgroup.zmultiples_le.mpr (key v v' hv h))
    unfold det2 at h ⊢
    linear_combination -h

/-- The image `v ↦ v̄` of `𝔽_p^2` in `k^2`. -/
def liftVec (k : Type*) [Field k] [CharP k p] (v : ZMod p × ZMod p) : k × k :=
  (ZMod.castHom (dvd_refl p) k v.1, ZMod.castHom (dvd_refl p) k v.2)

/-- **Theorem 11.62.2, part 3.** Let `ω = c v̄` and `ω' = c' v̄'` with `c, c' ∈ k^×` and nonzero `v, v' ∈ 𝔽_p^2`, as part 2 gives. Then `ω` and `ω'` are dependent over `k`, that is `det(ω, ω') = 0`, if and only if `v` and `v'` span the same line of `𝔽_p^2`. With the bijection between the lattices `L ⊇ p ℤ^2` and the subgroups of `𝔽_p^2`, this is `Γ_g = Γ_{g'}`. -/
theorem residue_lines_iff {k : Type*} [Field k] [CharP k p] {v v' : ZMod p × ZMod p} (hv : v ≠ 0)
    (hv' : v' ≠ 0) {c c' : k} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    det2 (c • liftVec k v) (c' • liftVec k v') = 0 ↔
      AddSubgroup.zmultiples v = AddSubgroup.zmultiples v' := by
  have e : det2 (c • liftVec k v) (c' • liftVec k v') =
      c * c' * ZMod.castHom (dvd_refl p) k (det2 v v') := by
    simp only [det2, liftVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_sub, map_mul]
    ring
  rw [e, zmultiples_eq_iff_det2 hv hv', mul_eq_zero, or_iff_right (mul_ne_zero hc hc'),
    map_eq_zero_iff _ (ZMod.castHom (dvd_refl p) k).injective]

end Lines

/-! ### Proposition 11.62.3: the exceptional case does not depend on the preparation -/

section Preparation

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Adding a constant to the values does not change the set of the elements of least value. -/
theorem leastSet_const_add {α : Type*} (c : Γ) (V : α → Γ) (X : Set α) :
    leastSet (fun e => c + V e) X = leastSet V X := by
  ext e
  show (e ∈ X ∧ ∀ e' ∈ X, c + V e ≤ c + V e') ↔ (e ∈ X ∧ ∀ e' ∈ X, V e ≤ V e')
  simp only [add_le_add_iff_left]

/-- **Proposition 11.62.3, part 2.** The set `T - pM` does not depend on the standard preparation: the values `V(e) - p ν(h) - w(pM)` depend only on `e - pM`, so the set of least value does not depend on `base = p ν(h) + w(pM)`. -/
theorem leastSet_prepValue_base {ι : Type*} (p : ℕ) (base base' κG κV : Γ) (c : ι → Γ)
    (X : Set (Option ι)) :
    leastSet (prepValue p base κG κV c) X = leastSet (prepValue p base' κG κV c) X := by
  have h : ∀ b, prepValue p b κG κV c = fun e => b + prepValue p 0 κG κV c e := by
    intro b
    funext e
    rcases e with _ | s <;> simp [prepValue, add_assoc]
  rw [h base, h base', leastSet_const_add, leastSet_const_add]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- **Proposition 11.62.3, part 3, the sign of `r₀`.** If `r₀` is replaced by `-r₀`, then `c_ζ` and `n_e` become `c_ζ^(-1)` and `-n_e`, and `c_ζ^(n_e - n_e')` does not change. -/
theorem zpow_sign {K : Type*} [DivisionRing K] (c : K) (n n' : ℤ) :
    c⁻¹ ^ (-n - -n') = c ^ (n - n') := by
  rw [inv_zpow', neg_sub_neg, neg_sub]

end Preparation

/-- **Proposition 11.62.3, part 4, an invertible matrix.** If `det N` is a unit, then `N w = 0` if and only if `w = 0`. -/
theorem mulVec_eq_zero_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι R} (hN : IsUnit N.det) (w : ι → R) : N *ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    rw [← one_mulVec w, ← nonsing_inv_mul N hN, ← mulVec_mulVec, h, mulVec_zero]
  · rintro rfl
    exact mulVec_zero N

/-- **Proposition 11.62.3, part 4.** The leading vector of a second preparation is `∑ a_i N ω_i`, with the same coefficients `a_i` and the matrix `N = M̄ᵀ`. It is `0` if and only if `∑ a_i ω_i = 0`. -/
theorem sum_smul_mulVec_eq_zero_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : Matrix ι ι R} (hN : IsUnit N.det) {κ : Type*} (s : Finset κ)
    (a : κ → R) (w : κ → ι → R) :
    ∑ i ∈ s, a i • (N *ᵥ w i) = 0 ↔ ∑ i ∈ s, a i • w i = 0 := by
  have : ∑ i ∈ s, a i • (N *ᵥ w i) = N *ᵥ ∑ i ∈ s, a i • w i := by
    rw [mulVec_sum]
    simp_rw [mulVec_smul]
  rw [this, mulVec_eq_zero_iff hN]

/-! ### Theorem 11.62.4: the exceptional tie needs `τ ∈ ℚ γ₁` -/

section Tie

/-- **The identity `x₁ = W^p - U^p V`.** If `W^p + W = U^p V + U V^p`, then `U V^p - W = W^p - U^p V`. -/
theorem x1_eq {A : Type*} [CommRing A] {p : ℕ} {U V W : A}
    (h : W ^ p + W = U ^ p * V + U * V ^ p) : U * V ^ p - W = W ^ p - U ^ p * V := by
  linear_combination -h

/-- **The identity `W^p = x₁ + U^p V`.** -/
theorem wp_eq {A : Type*} [CommRing A] {p : ℕ} {U V W : A}
    (h : W ^ p + W = U ^ p * V + U * V ^ p) : W ^ p = (U * V ^ p - W) + U ^ p * V := by
  linear_combination h

/-- **The identity `x₁^p + x₁ = U^p (V^(p^2) - V)`.** In characteristic `p`, with `x₁ = U V^p - W`. -/
theorem x1_pow_add {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] {U V W : A}
    (h : W ^ p + W = U ^ p * V + U * V ^ p) :
    (U * V ^ p - W) ^ p + (U * V ^ p - W) = U ^ p * (V ^ (p ^ 2) - V) := by
  rw [sub_pow_char, mul_pow, ← pow_mul, ← sq]
  linear_combination -h

/-- **The field `k(x₁, t)`.** If `V^(p^2) ≠ V`, then `U^p = (x₁^p + x₁)/(V^(p^2) - V)`. So `k(x₁, V)` contains `U^p` and `W^p = x₁ + U^p V`, and `F'^p_1(V) = k(x₁, t)`. -/
theorem up_eq_div {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {U V W : K}
    (h : W ^ p + W = U ^ p * V + U * V ^ p) (hV : V ^ (p ^ 2) ≠ V) :
    U ^ p = ((U * V ^ p - W) ^ p + (U * V ^ p - W)) / (V ^ (p ^ 2) - V) := by
  rw [x1_pow_add h, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hV)]

variable {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]

/-- **Theorem 11.62.4, part 2, the value of `U`.** Let `γ₁, τ` be linearly independent over `ℚ`, and let `p ≥ 2`. If `p ν(U) = γ₁ - τ`, then `ν(U) ∉ ℤ γ₁ + ℤ τ`. So `Γ_U ≠ Γ_{k(x₁, t)} = ℤ γ₁ + ℤ τ`. -/
theorem not_mem_zspan {γ₁ τ x : Γ} (h : LinearIndependent ℚ ![γ₁, τ]) {p : ℕ} (hp : 2 ≤ p)
    (hx : (p : ℚ) • x = γ₁ - τ) : ¬ ∃ a b : ℤ, x = a • γ₁ + b • τ := by
  rintro ⟨a, b, rfl⟩
  have e : ((p : ℚ) * a - 1) • γ₁ + ((p : ℚ) * b + 1) • τ = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hx
    rw [← sub_eq_zero] at hx
    rw [← hx]
    module
  have h1 := (LinearIndependent.pair_iff.mp h _ _ e).1
  have h2 : (p : ℤ) * a = 1 := by exact_mod_cast sub_eq_zero.mp h1
  have h3 : (p : ℤ) ∣ 1 := ⟨a, h2.symm⟩
  have h4 : p ∣ 1 := by exact_mod_cast h3
  have := Nat.le_of_dvd one_pos h4
  omega

/-- **Theorem 11.62.4, part 2, the coordinates.** Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`. If `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃` lies in `ℚ γ₁`, then `c₂ = c₃ = 0`. -/
theorem coords_of_mem_span {γ₁ γ₂ γ₃ τ : Γ} (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    {c₁ c₂ c₃ : ℚ} (hτ : τ = c₁ • γ₁ + c₂ • γ₂ + c₃ • γ₃) (hmem : τ ∈ Submodule.span ℚ {γ₁}) :
    c₂ = 0 ∧ c₃ = 0 := by
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
  have e : ∑ i, ![c₁ - q, c₂, c₃] i • ![γ₁, γ₂, γ₃] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (norm := module) -hq - hτ
  have := Fintype.linearIndependent_iff.mp h _ e
  exact ⟨by simpa using this 1, by simpa using this 2⟩

/-- **Theorem 11.62.4, part 3, the contradiction.** Let `γ₁, γ₃` be linearly independent over `ℚ`, let `p ν(U) = γ₁ - τ` and `τ ∈ ℚ γ₁`. Then `δ = ν(U) - τ ∈ ℚ γ₁`, and `p^2 γ₃ = δ` is impossible. -/
theorem tie_false {γ₁ γ₃ τ νU : Γ} (h : LinearIndependent ℚ ![γ₁, γ₃]) {p : ℕ} (hp : p ≠ 0)
    (hU : (p : ℚ) • νU = γ₁ - τ) (hτ : τ ∈ Submodule.span ℚ {γ₁})
    (hδ : ((p : ℚ) ^ 2) • γ₃ = νU - τ) : False := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hγ₁ : γ₁ ∈ Submodule.span ℚ {γ₁} := Submodule.mem_span_singleton_self γ₁
  have hU' : νU ∈ Submodule.span ℚ {γ₁} :=
    (Submodule.smul_mem_iff _ hp').mp (hU ▸ Submodule.sub_mem _ hγ₁ hτ)
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (Submodule.sub_mem _ hU' hτ)
  have e : q • γ₁ + (-(p : ℚ) ^ 2) • γ₃ = 0 := by
    rw [hq, ← hδ]
    module
  have := (LinearIndependent.pair_iff.mp h _ _ e).2
  exact hp' (by simpa using this)

omit [Module ℚ Γ] in
/-- **Theorem 11.62.4, part 4, case C.** If `δ = ν(U₁) - γ₁` and `p^2 γ₃ = δ`, then `ν(U₁) = γ₁ + p^2 γ₃`. -/
theorem caseC_value {γ₁ γ₃ νU₁ δ : Γ} {p : ℕ} (hδ : δ = νU₁ - γ₁) (h : (p ^ 2) • γ₃ = δ) :
    νU₁ = γ₁ + (p ^ 2) • γ₃ := by
  rw [h, hδ]
  abel

end Tie

/-! ### Corollary 11.62.5 and Proposition 11.62.6 -/

section Steps

/-- **Corollary 11.62.5, part 3, `pM ∈ T`.** If `δ = κ_G - κ_V ≤ p μ` and `μ` is the least value of the `c_s`, then `pM` has the least value: `pM ∈ T` and `χ = 1`. -/
theorem none_mem_leastSet {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {ι : Type*} {p : ℕ} {base κG κV μ : Γ} {c : ι → Γ} {S' : Set ι} (hμ : ∀ s ∈ S', μ ≤ c s)
    (hδ : κG - κV ≤ p • μ) :
    none ∈ leastSet (prepValue p base κG κV c) (insert none (some '' S')) := by
  refine ⟨Set.mem_insert _ _, ?_⟩
  rintro e (rfl | ⟨s, hs, rfl⟩)
  · exact le_rfl
  · show base + κG ≤ base + κV + p • c s
    have h1 : p • μ ≤ p • c s := nsmul_le_nsmul_right (hμ s hs) p
    have h2 : κG ≤ κV + p • μ := by
      rw [sub_le_iff_le_add, add_comm] at hδ
      exact hδ
    have h3 : κV + p • μ ≤ κV + p • c s := by gcongr
    rw [add_assoc]
    gcongr
    exact h2.trans h3

/-- **Corollary 11.62.5, part 3, the leading vector.** If `a ≠ 0` and `det(ω_U, ω_V) ≠ 0`, then `a ω_U + β ω_V ≠ 0`. -/
theorem smul_add_smul_ne_zero {K : Type*} [Field K] {ωU ωV : K × K} (h : det2 ωU ωV ≠ 0) {a : K}
    (ha : a ≠ 0) (β : K) : a • ωU + β • ωV ≠ 0 := by
  intro h0
  have e : det2 (a • ωU + β • ωV) ωV = a * det2 ωU ωV := by
    simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h0] at e
  have : det2 (0 : K × K) ωV = 0 := by simp [det2]
  rw [this] at e
  exact mul_ne_zero ha h e.symm

/-- **Proposition 11.62.6, the two degrees.** In characteristic `p`, `U + Φ₂^p V = g₀ + g₁ x₂^(p(p - 1))` with `g₀ = U + x₃^(p^2) V` and `g₁ = x₃^p V`. -/
theorem b5_split {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (U V x₂ x₃ : A) :
    U + (x₃ * (x₂ ^ (p - 1) + x₃ ^ (p - 1))) ^ p * V =
      (U + x₃ ^ (p ^ 2) * V) + x₃ ^ p * V * x₂ ^ (p * (p - 1)) := by
  rw [phi2_pow]
  ring

/-- **Proposition 11.62.6, the congruence.** The degrees `0` and `p(p - 1)` are congruent modulo `d` if and only if `d ∣ p(p - 1)`. -/
theorem zero_modEq_iff (p d : ℕ) : p * (p - 1) ≡ 0 [MOD d] ↔ d ∣ p * (p - 1) :=
  Nat.modEq_zero_iff_dvd

end Steps

/-! ### Examples 11.62.7 and 11.62.8 -/

section Examples

open MvPolynomial

variable {k : Type*} [CommRing k] {p : ℕ} [CharP k p]

/-- The derivation `δ_j = u_j ∂/∂u_j` of `k[u₁, u₂]`. -/
noncomputable def monoDeriv (j : Fin 2) (f : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  X j * pderiv j f

/-- **Example 11.62.7, part 1.** For `g₁ = u₁ + u₂^p`: `(δ₁ g₁, δ₂ g₁) = (u₁, 0)`. -/
theorem example7_g1 :
    monoDeriv 0 (X 0 + X 1 ^ p : MvPolynomial (Fin 2) k) = X 0 ∧
      monoDeriv 1 (X 0 + X 1 ^ p : MvPolynomial (Fin 2) k) = 0 := by
  constructor <;> simp [monoDeriv, pderiv_X, CharP.cast_eq_zero]

/-- **Example 11.62.7, part 2.** For `g₂ = u₁^p (1 + u₂)`: `(δ₁ g₂, δ₂ g₂) = (0, u₁^p u₂)`. -/
theorem example7_g2 :
    monoDeriv 0 (X 0 ^ p * (1 + X 1) : MvPolynomial (Fin 2) k) = 0 ∧
      monoDeriv 1 (X 0 ^ p * (1 + X 1) : MvPolynomial (Fin 2) k) = X 0 ^ p * X 1 := by
  constructor <;> simp [monoDeriv, pderiv_X, CharP.cast_eq_zero, mul_comm]

/-- **Example 11.62.7, part 3.** For `g₃ = u₁ + u₁^p u₂`: `(δ₁ g₃, δ₂ g₃) = (u₁, u₁^p u₂)`. -/
theorem example7_g3 :
    monoDeriv 0 (X 0 + X 0 ^ p * X 1 : MvPolynomial (Fin 2) k) = X 0 ∧
      monoDeriv 1 (X 0 + X 0 ^ p * X 1 : MvPolynomial (Fin 2) k) = X 0 ^ p * X 1 := by
  constructor <;> simp [monoDeriv, pderiv_X, CharP.cast_eq_zero, mul_comm]

/-- **Example 11.62.7, part 2, the values.** With `κ_{g₂} = (p, 1)`, `ν_J(g₂) = p + √2 > p = ν(g₂)`. -/
theorem example7_value (p : ℕ) : (p : ℝ) < p + Real.sqrt 2 := by
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

/-- **Example 11.62.8, case B, the determinant.** `det(-a, b + p a) = -det(a, b)`. -/
theorem det2_neg_add (a b : ℤ × ℤ) (q : ℤ) : det2 (-a) (b + q • a) = -det2 a b := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- **Example 11.62.8, unimodular rows.** If `det(α, β) = ±1` and `p ≥ 2`, then `α ∉ p ℤ^2`. So `U = u^α` and `V = u^β` are nondegenerate. -/
theorem not_dvd_of_det2 {α β : ℤ × ℤ} (h : det2 α β = 1 ∨ det2 α β = -1) {p : ℕ} (hp : 2 ≤ p) :
    ¬ ((p : ℤ) ∣ α.1 ∧ (p : ℤ) ∣ α.2) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hd : (p : ℤ) ∣ det2 α β := ⟨a * β.2 - b * β.1, by simp only [det2, ha, hb]; ring⟩
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with h | h
    · rwa [h] at hd
    · rw [h] at hd
      exact (dvd_neg).mp hd
  have h2 : p ∣ 1 := by exact_mod_cast h1
  have := Nat.le_of_dvd one_pos h2
  omega

omit [CharP k p] in
/-- **Example 11.62.8, case B, the identities.** Let `y U = 1` and `z = U^p V`. Then `U V^p = z^p y^(p^2 - 1)` and `V = z y^p`. -/
theorem caseB_identities {A : Type*} [CommRing A] {p : ℕ} (hp : 1 ≤ p) {U V y : A}
    (hy : y * U = 1) :
    U * V ^ p = (U ^ p * V) ^ p * y ^ (p ^ 2 - 1) ∧ V = (U ^ p * V) * y ^ p := by
  have hU : U ^ (p ^ 2) = U * U ^ (p ^ 2 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp)]
  constructor
  · calc U * V ^ p = U * V ^ p * (y * U) ^ (p ^ 2 - 1) := by rw [hy, one_pow, mul_one]
      _ = (U ^ p * V) ^ p * y ^ (p ^ 2 - 1) := by
        rw [mul_pow (U ^ p) V, ← pow_mul, ← sq, hU, mul_pow y U]
        ring
  · rw [mul_comm (U ^ p) V, mul_assoc, ← mul_pow, mul_comm U y, hy, one_pow, mul_one]

end Examples

/-! ### Exercises of Section 11.62 -/

section Exercises

open MvPolynomial

/-- **Exercise 1.** For `g = u₁ u₂`: `(δ₁ g, δ₂ g) = (u₁ u₂, u₁ u₂)`. So `κ_g = (1, 1)`, `ω_g = (1, 1)` and `ℓ_g = 𝔽_p (1, 1)`. -/
theorem exercise_11_62_1 {k : Type*} [CommRing k] :
    monoDeriv 0 (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1 ∧
      monoDeriv 1 (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1 := by
  constructor <;> simp [monoDeriv, pderiv_X, mul_comm]

/-- **Exercise 2.** In characteristic `p`, `D(c^p g + φ^p) = c^p D g`. So `ν_J(c^p g + φ^p) = p ν(c) + ν_J(g)` and `ω_{c^p g + φ^p} = ε̄_c^p ω_g`. For `c ≠ 0`, `F^p(c^p g + φ^p) = F^p(g)`, in agreement with Theorem 11.62.2. -/
theorem exercise_11_62_2 {F : Type*} [Field F] {p : ℕ} [CharP F p] (D : Derivation F F F) (g c φ : F)
    (hc : c ≠ 0) :
    D (c ^ p * g + φ ^ p) = c ^ p * D g ∧ pthPowerAdjoin p (c ^ p * g + φ ^ p) = pthPowerAdjoin p g := by
  refine ⟨?_, pthPowerAdjoin_pow_mul_add_pow p hc g φ⟩
  rw [derivation_add_pow (p := p), D.leibniz, derivation_pow_char (p := p), smul_zero, add_zero,
    smul_eq_mul]

/-- **Exercise 3.** Let `p ∤ j`. In characteristic `p`, `D(g^j) = j g^(j - 1) D g` with `j ≠ 0` in `F`, so `ω_{g^j}` is a nonzero multiple of `ω_g`. For `g ≠ 0`, `F^p(g^j) = F^p(g)`. -/
theorem exercise_11_62_3 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (D : Derivation F F F)
    {g : F} (hg : g ≠ 0) {j : ℕ} (hj : ¬ p ∣ j) :
    D (g ^ j) = (j : F) * g ^ (j - 1) * D g ∧ (j : F) ≠ 0 ∧
      pthPowerAdjoin p (g ^ j) = pthPowerAdjoin p g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  · rwa [Ne, CharP.cast_eq_zero_iff F p]
  · obtain ⟨s, -, -, n, hs⟩ := exists_mul_eq_one_add (p := p) (j := j) (by exact_mod_cast hj)
    refine le_antisymm
      (pthPowerAdjoin_le ((pthPowerAdjoin p g).pow_mem (self_mem_pthPowerAdjoin p g) j)
        (pow_mem_pthPowerAdjoin p g))
      (pthPowerAdjoin_le ?_ (pow_mem_pthPowerAdjoin p (g ^ j)))
    have e := zpow_identity (p := p) (g := 1) hg hs
    rw [one_pow, one_mul, one_mul, zpow_natCast] at e
    have : (g ^ j) ^ s * (g ^ (-n)) ^ p ∈ pthPowerAdjoin p (g ^ j) :=
      mul_mem ((pthPowerAdjoin p (g ^ j)).pow_mem (self_mem_pthPowerAdjoin p _) s)
        (pow_mem_pthPowerAdjoin p _ _)
    rwa [← e] at this

/-- **Exercise 4, the coordinates.** Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`, `p ν(U) = γ₁ - τ` and `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃`. If `ν(U) - τ = p^2 γ₃`, then `c₁ = 1/(p + 1)`, `c₂ = 0` and `c₃ = -p^3/(p + 1)`. -/
theorem exercise_11_62_4 {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ] {γ₁ γ₂ γ₃ τ νU : Γ}
    (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (p : ℕ) (hU : (p : ℚ) • νU = γ₁ - τ)
    (htie : νU - τ = ((p : ℚ) ^ 2) • γ₃) {c₁ c₂ c₃ : ℚ}
    (hτ : τ = c₁ • γ₁ + c₂ • γ₂ + c₃ • γ₃) :
    c₁ = 1 / (p + 1) ∧ c₂ = 0 ∧ c₃ = -(p : ℚ) ^ 3 / (p + 1) := by
  have e : ∑ i, ![1 - (p + 1) * c₁, -((p + 1) * c₂), -((p + 1) * c₃) - (p : ℚ) ^ 3] i •
      ![γ₁, γ₂, γ₃] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have e2 : (p : ℚ) • (νU - τ) = (p : ℚ) • (((p : ℚ) ^ 2) • γ₃) := by rw [htie]
    rw [smul_sub, hU, hτ] at e2
    linear_combination (norm := module) e2
  have := Fintype.linearIndependent_iff.mp h _ e
  have h0 : 1 - ((p : ℚ) + 1) * c₁ = 0 := by simpa using this 0
  have h1 : -(((p : ℚ) + 1) * c₂) = 0 := by simpa using this 1
  have h2 : -(((p : ℚ) + 1) * c₃) - (p : ℚ) ^ 3 = 0 := by simpa using this 2
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hp1]
    linear_combination -h0
  · have : ((p : ℚ) + 1) * c₂ = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left hp1
  · rw [eq_div_iff hp1]
    linear_combination -h2

/-- **Exercise 4, the conclusion.** For `p ≥ 1`, `1/(p + 1) ∉ ℤ[1/p]`. So the tie of Exercise 4 does not occur. -/
theorem not_mem_zpowInv {p : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ (m : ℤ) (n : ℕ), (1 : ℚ) / (p + 1) = m / (p : ℚ) ^ n := by
  rintro ⟨m, n, h⟩
  have hp0 : (p : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp
    positivity
  rw [div_eq_div_iff (by positivity) (pow_ne_zero _ hp0), one_mul] at h
  have h' : (p : ℤ) ^ n = m * (p + 1) := by exact_mod_cast h
  have hd : (p + 1 : ℤ) ∣ (p : ℤ) ^ n := ⟨m, by rw [h', mul_comm]⟩
  have hc : IsCoprime ((p : ℤ) + 1) ((p : ℤ) ^ n) :=
    (show IsCoprime ((p : ℤ) + 1) (p : ℤ) from ⟨1, -1, by ring⟩).pow_right
  rcases Int.isUnit_iff.mp (hc.isUnit_of_dvd' (dvd_refl _) hd) with h1 | h1 <;> omega

/-- **Exercise 5.** For `p = 3` and `p = 5`, the integers `d ≥ 1` for which Proposition 11.62.6 does not apply are the divisors of `p(p - 1)`: `1, 2, 3, 6` and `1, 2, 4, 5, 10, 20`. The identity `Φ₂^p = x₃^(p^2) + x₃^p x₂^(p(p - 1))` is `phi2_pow`. -/
theorem exercise_11_62_5 : Nat.divisors (3 * (3 - 1)) = {1, 2, 3, 6} ∧
    Nat.divisors (5 * (5 - 1)) = {1, 2, 4, 5, 10, 20} := by
  constructor <;> decide

end Exercises

end T7Rulings

end Singularity
