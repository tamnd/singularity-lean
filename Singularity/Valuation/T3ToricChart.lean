/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LatticeLemmaOrdered
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic

/-!
# The lattice, the cone and the monomials of the toric chart

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D6 of the plan for (UP_m) when the value group is not finitely generated. It proves the lattice and cone part of the toric chart of Section 7.5 of Volume 9 of the handbook (Lemmas 7.5.24 and 7.5.26), and the monomial part of the chart (Proposition 7.5.27, part 3, and Lemma 7.5.28) in an abstract form.

## Main results

* `Singularity.T3ToricChart.exists_isConeBasis`: Lemma 7.5.26 (Lemma 3.47.4 and Lemma 3.50.2). Let `M` be a finitely generated free abelian group, let `w : M → ℝ` be a homomorphism, let `r` be a basis of `Λ = ker w`, and let `W` be a finite set with `w ≥ 0` on `W`. Then there are `β_1, ..., β_q` such that `(β, r)` is a basis of `M`, the values `w(β_j)` are positive and linearly independent over `ℚ`, the coordinates `b(a)` of each `a ∈ W` on the `β_j` are `≥ 0`, and `w(a) = ∑ b_j(a) w(β_j)`. Here `q` is the rank of the image of `w`.
* `Singularity.T3ToricChart.IsConeBasis`: the conclusion of Lemma 7.5.26 as a structure, so that later boxes can use it.
* `Singularity.T3ToricChart.finrank_range_add_card`: `q + s = N`, where `s` is the rank of `Λ` and `N` the rank of `M`.
* `Singularity.T3ToricChart.exists_basis_ker_weight`: Lemma 7.5.24 (Lemma 3.47.3). For the weight `w(a) = ∑ a_i ν(u_i) + ∑ a_{m+j} γ_j` of the data (D1), the vectors `r_l = e_l ε_{m+l} - exp(M_l)` form a basis of `ker w`.
* `Singularity.T3ToricChart.range_weight`, `Singularity.T3ToricChart.finrank_range_weight`: the image of `w` is the group `Γ_n` that the `ν(u_i)` and the `γ_j` generate, and it is free of rank `m`.
* `Singularity.T3ToricChart.ev_eq_prod`: Proposition 7.5.27, part 3, the first claim. For a homomorphism `ev` from the monomials to the units of a field, `ev(X^a) = x^{b(a)} z^{θ(a)}` with `x_j = ev(X^{β_j})` and `z_l = ev(X^{r_l})`.
* `Singularity.T3ToricChart.ev_mem_of_nonneg`, `Singularity.T3ToricChart.exists_ev_eq_mul_of_pos`: Proposition 7.5.27, part 3, the last two claims. If the `x_j` lie in a subring `R` and the `z_l` are units of `R`, then `ev(X^a) ∈ R` for `a ∈ W`, and `ev(X^a) ∈ x_j R` for some `j` if also `w(a) > 0`.
* `Singularity.T3ToricChart.exists_sum_eq_mul_unit`: Lemma 7.5.28 (Lemma 3.47.6). If `R` is local and the `x_j` are in its maximal ideal, a sum `g = ∑_{a ∈ Exp} c_a ev(X^a)` with `a - a_0 ∈ W` and `w(a - a_0) > 0` for `a ≠ a_0` is `g = c_{a_0} x^{b(a_0)} v` with a unit `v` of `R`.

## The proof

For Lemma 7.5.26 the handbook uses Lemma 7.5.25, a unimodular cone around the form `w̄`. Here the proof uses the lattice lemma of Volume 5 (Lemma 2.1.4, `Singularity.latticeLemma`) for the image `Γ = w(M)`, a finitely generated subgroup of `ℝ`. The group `Γ` is free, and the lattice lemma gives a basis `m_1, ..., m_q` of `Γ` with `m_j > 0`, such that each `w(a)`, `a ∈ W`, has coordinates `≥ 0`. Choose `β_j` with `w(β_j) = m_j`. The map `(y, λ) ↦ ∑ (coordinates of y) β_j + λ` is an isomorphism `Γ × Λ ≃ M`, so `(β, r)` is a basis, and `b(a)` is the coordinate vector of `w(a)`. A basis of a subgroup of `ℝ` is linearly independent over `ℤ`, and so over `ℚ`.

For Lemma 7.5.24 let `a ∈ ker w`, and let `l` be the largest index with `a_{m+l} ≠ 0`. Then `a_{m+l} γ_l ∈ Γ_{l-1}`, so `e_l` divides `a_{m+l}`, and `a - (a_{m+l}/e_l) r_l` is in `ker w` with smaller support. At the end all `a_{m+j}` are `0`, and then `a = 0`, since the `ν(u_i)` are linearly independent. The `r_l` are linearly independent, since the matrix of their last `n` coordinates is triangular with the diagonal `e_1, ..., e_n`.

For Lemma 7.5.28, `g = c_{a_0} ev(X^{a_0}) (1 + ∑_{a ≠ a_0} (c_a / c_{a_0}) ev(X^{a - a_0}))`. Each `ev(X^{a - a_0})` lies in the maximal ideal, so the bracket is a unit, and `ev(X^{a_0}) = x^{b(a_0)} z^{θ(a_0)}` with a unit `z^{θ(a_0)}`.

## The scope

* The data (D1) of Section 7.5 (an admissible sequence `Q_1, ..., Q_n` and the box monomials `M_l`) are not in Lean here. Box D4 defines admissible sequences. The statements of this file take the facts that they need from (D1) as hypotheses: the values `ν(u_i)` are linearly independent, `e_l` divides each `c` with `c γ_l ∈ Γ_{l-1}`, `w(exp(M_l)) = e_l γ_l`, and the coordinates `m + j` of `exp(M_l)` vanish for `j ≥ l`. Lemma 7.5.16, part 2, and Lemma 7.5.18 give these facts.
* Proposition 7.5.27, parts 1 and 2 (the ring `R` is regular local of dimension `m + 1`, with the regular system of parameters `(x, t)`, dominated by `ν`), is not proved here. Its proof needs [Har, Chapter I, Theorem 1.8A] and [Mat, Theorem 14.3]. Part 3 and Lemma 7.5.28 are proved for each local subring `R` that contains the `x_j` in its maximal ideal and the `z_l` as units. The ring of Proposition 7.5.27 is such a ring.
* Theorem 6.7.4, Proposition 7.5.29 and Theorem A11.1 are not proved here.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5, the subsection "The chart in case (a)": Lemma 7.5.24 (Lemma 3.47.3), Lemma 7.5.26 (Lemmas 3.47.4 and 3.50.2), Proposition 7.5.27, part 3 (Proposition 3.47.5), and Lemma 7.5.28 (Lemma 3.47.6).
* The handbook, Volume 5, Lemma 2.1.4 (the lattice lemma).
* The research notes on Target T3, A11 (link L4) and the blueprint L2 (box C6).
-/

open Module

namespace Singularity

namespace T3ToricChart

section Cone

variable {M : Type*} [AddCommGroup M] {ι κ : Type*} [Fintype ι]

/-- **A cone basis.** The conclusion of Lemma 7.5.26 of Volume 9 for the weight `w`, the basis `r` of `ker w` and the set `W`. The basis `B` of `M` is indexed by `ι ⊕ κ`. Its part at `Sum.inr l` is `r l`, and its part at `Sum.inl j` is the new vector `β_j`. The values `w(β_j)` are positive and linearly independent over `ℚ`, the coordinates `b_j(a)` of `a ∈ W` on the `β_j` are `≥ 0`, and `w(a) = ∑ b_j(a) w(β_j)` for each `a`. -/
structure IsConeBasis (w : M →ₗ[ℤ] ℝ) (r : κ → M) (W : Set M) (B : Basis (ι ⊕ κ) ℤ M) :
    Prop where
  inr_eq : ∀ l, B (Sum.inr l) = r l
  pos : ∀ j, 0 < w (B (Sum.inl j))
  linearIndependent : LinearIndependent ℚ fun j => w (B (Sum.inl j))
  nonneg : ∀ a ∈ W, ∀ j, 0 ≤ B.repr a (Sum.inl j)
  weight_eq : ∀ a, w a = ∑ j, (B.repr a (Sum.inl j) : ℝ) * w (B (Sum.inl j))

/-- **A positive value has a positive coordinate.** Lemma 7.5.26, part 3, the last claim: if `a ∈ W` and `w(a) > 0`, then `b(a) ≠ 0`, so some coordinate `b_j(a)` is positive. -/
theorem IsConeBasis.exists_pos {w : M →ₗ[ℤ] ℝ} {r : κ → M} {W : Set M}
    {B : Basis (ι ⊕ κ) ℤ M} (hB : IsConeBasis w r W B) {a : M} (ha : a ∈ W) (hw : 0 < w a) :
    ∃ j, 0 < B.repr a (Sum.inl j) := by
  by_contra h
  push Not at h
  have h0 : ∀ j, B.repr a (Sum.inl j) = 0 := fun j => le_antisymm (h j) (hB.nonneg a ha j)
  rw [hB.weight_eq a] at hw
  simp [h0] at hw

/-- **The ranks.** If `B` is a basis of `M` indexed by `ι ⊕ κ`, then `|ι| + |κ|` is the rank of `M`. With Lemma 7.5.24 this gives `q = (m + n) - n = m` in Proposition 7.5.27. -/
theorem card_add_card_eq [Fintype κ] (B : Basis (ι ⊕ κ) ℤ M) :
    Fintype.card ι + Fintype.card κ = finrank ℤ M := by
  rw [finrank_eq_card_basis B, Fintype.card_sum]

/-- **The cone lemma.** Lemma 7.5.26 of Volume 9 of the handbook (Lemma 3.47.4 and Lemma 3.50.2). Let `M` be a finitely generated abelian group, let `w : M → ℝ` be a homomorphism, let `r` be a basis of `Λ = ker w`, and let `W` be a finite set with `w ≥ 0` on `W`. Then there is a basis `B` of `M`, indexed by `Fin q ⊕ κ` with `q` the rank of the image of `w`, that is a cone basis: its part at `Sum.inr l` is `r l`, the values `w(β_j)` of the other part are positive and linearly independent over `ℚ`, the coordinates of each `a ∈ W` on the `β_j` are `≥ 0`, and `w(a) = ∑ b_j(a) w(β_j)`.

The proof applies the lattice lemma of Volume 5 (`Singularity.latticeLemma`) to the image of `w`, a free subgroup of `ℝ`. The handbook uses Lemma 7.5.25 instead. -/
theorem exists_isConeBasis [Module.Finite ℤ M] (w : M →ₗ[ℤ] ℝ) (r : Basis κ ℤ (LinearMap.ker w))
    (W : Finset M) (hW : ∀ a ∈ W, 0 ≤ w a) :
    ∃ B : Basis (Fin (finrank ℤ (LinearMap.range w)) ⊕ κ) ℤ M,
      IsConeBasis w (fun l => (r l : M)) W B := by
  classical
  set Γ := LinearMap.range w with hΓ
  set w' : M →ₗ[ℤ] Γ := w.rangeRestrict with hw'
  have hw'c : ∀ a, ((w' a : Γ) : ℝ) = w a := fun a => rfl
  -- The image of `w` is free: it is finitely generated and has no torsion.
  obtain ⟨m, hm, hmD⟩ := latticeLemma (Module.finBasis ℤ Γ) (W.image w') (by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    change ((0 : Γ) : ℝ) ≤ ((w' a : Γ) : ℝ)
    rw [hw'c]
    exact hW a ha)
  have hsurj : Function.Surjective w' := LinearMap.surjective_rangeRestrict w
  set β : Fin (finrank ℤ Γ) → M := fun j => Function.surjInv hsurj (m j) with hβ
  have hwβ : ∀ j, w' (β j) = m j := fun j => Function.surjInv_eq hsurj (m j)
  set s : Γ →ₗ[ℤ] M := m.constr ℤ β with hs
  have hws : ∀ y, w' (s y) = y := by
    have h : w' ∘ₗ s = LinearMap.id := m.ext fun j => by
      simp [hs, hwβ]
    exact fun y => LinearMap.congr_fun h y
  have hker : ∀ l : LinearMap.ker w, w' (l : M) = 0 := fun l => by
    apply Subtype.ext
    rw [hw'c]
    exact l.2
  set e : (Γ × LinearMap.ker w) →ₗ[ℤ] M := s.coprod (LinearMap.ker w).subtype with he
  have heapp : ∀ y l, e (y, l) = s y + l := fun y l => rfl
  have hwe : ∀ x, w' (e x) = x.1 := fun x => by
    rw [heapp, map_add, hws, hker, add_zero]
  have hbij : Function.Bijective e := by
    constructor
    · intro x x' hxx
      have h1 : x.1 = x'.1 := by rw [← hwe x, ← hwe x', hxx]
      refine Prod.ext h1 (Subtype.ext ?_)
      have h2 := hxx
      rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := x'), heapp, heapp, h1] at h2
      exact add_left_cancel h2
    · intro a
      have hmem : a - s (w' a) ∈ LinearMap.ker w := by
        rw [LinearMap.mem_ker, ← hw'c, map_sub, hws, sub_self]
        rfl
      exact ⟨(w' a, ⟨_, hmem⟩), by rw [heapp]; simp⟩
  set E := LinearEquiv.ofBijective e hbij with hE
  set B := (m.prod r).map E with hB
  have hBl : ∀ j, B (Sum.inl j) = β j := fun j => by
    simp [hB, hE, Basis.prod_apply, heapp, hs]
  have hBr : ∀ l, B (Sum.inr l) = r l := fun l => by
    simp [hB, hE, Basis.prod_apply, heapp]
  have hrepr : ∀ a j, B.repr a (Sum.inl j) = m.repr (w' a) j := fun a j => by
    rw [hB, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]
    congr 2
    have h := hwe (E.symm a)
    rw [show e (E.symm a) = a from E.apply_symm_apply a] at h
    exact h.symm
  have hwB : ∀ j, w (B (Sum.inl j)) = (m j : ℝ) := fun j => by
    rw [hBl, ← hw'c, hwβ]
  refine ⟨B, hBr, fun j => ?_, ?_, fun a ha j => ?_, fun a => ?_⟩
  · rw [hwB]
    exact_mod_cast hm j
  · have h : LinearIndependent ℤ fun j => ((m j : Γ) : ℝ) :=
      m.linearIndependent.map' Γ.subtype (Submodule.ker_subtype Γ)
    have h' := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h
    simpa only [hwB] using h'
  · rw [hrepr]
    exact hmD _ (Finset.mem_image_of_mem _ ha) j
  · rw [← hw'c]
    conv_lhs => rw [← m.sum_repr (w' a)]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrepr, hwB, Submodule.coe_smul, zsmul_eq_mul]

/-- **The rank of the image.** In Lemma 7.5.26, `q + s = N`: the rank of the image of `w` plus the rank of `ker w` is the rank of `M`. -/
theorem finrank_range_add_card [Module.Finite ℤ M] [Fintype κ] (w : M →ₗ[ℤ] ℝ)
    (r : Basis κ ℤ (LinearMap.ker w)) :
    finrank ℤ (LinearMap.range w) + Fintype.card κ = finrank ℤ M := by
  obtain ⟨B, -⟩ := exists_isConeBasis w r ∅ (by simp)
  rw [← card_add_card_eq B, Fintype.card_fin]

end Cone

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The weight of the data (D1).** For `a ∈ ℤ^{m+n}`, written as a function on `ι ⊕ Fin n`, the weight is `w(a) = ∑ a_i ν(u_i) + ∑ a_{m+j} γ_j`. Here `νu i = ν(u_i)` and `γ j = ν(Q_j)`. Then `ν(ev(X^a)) = w(a)`. -/
def weight (νu : ι → ℝ) (γ : Fin n → ℝ) : (ι ⊕ Fin n → ℤ) →ₗ[ℤ] ℝ where
  toFun a := ∑ c, (a c : ℝ) * Sum.elim νu γ c
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, zsmul_eq_mul]

omit [DecidableEq ι] in
theorem weight_apply (νu : ι → ℝ) (γ : Fin n → ℝ) (a : ι ⊕ Fin n → ℤ) :
    weight νu γ a = ∑ i, (a (Sum.inl i) : ℝ) * νu i + ∑ j, (a (Sum.inr j) : ℝ) * γ j := by
  simp [weight, Fintype.sum_sum_type]

/-- **The group `Γ_l`.** The subgroup of `ℝ` that the values `ν(u_i)` and the values `γ_j` with `j < l` generate. In the handbook the indices of the `Q_j` start at `1`, so this is `Γ_l` there; here the index of `Q_{j+1}` is `j`. -/
def lowerGroup (νu : ι → ℝ) (γ : Fin n → ℝ) (l : ℕ) : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range νu ∪ {x | ∃ j : Fin n, (j : ℕ) < l ∧ γ j = x})

/-- **The relation vector.** `r_l = e_l ε_{m+l} - exp(M_l)` of the data (D1). -/
def relVec (e : Fin n → ℕ) (mexp : Fin n → ι ⊕ Fin n → ℤ) (l : Fin n) : ι ⊕ Fin n → ℤ :=
  (e l : ℤ) • Pi.single (Sum.inr l) 1 - mexp l

variable {νu : ι → ℝ} {γ : Fin n → ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem νu_mem_lowerGroup {l : ℕ} (i : ι) : νu i ∈ lowerGroup νu γ l :=
  AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩ :
    νu i ∈ Set.range νu ∪ {x | ∃ j : Fin n, (j : ℕ) < l ∧ γ j = x})

omit [DecidableEq ι] [Fintype ι] in
theorem γ_mem_lowerGroup {l : ℕ} {j : Fin n} (hj : (j : ℕ) < l) : γ j ∈ lowerGroup νu γ l :=
  AddSubgroup.subset_closure (Or.inr ⟨j, hj, rfl⟩ :
    γ j ∈ Set.range νu ∪ {x | ∃ j : Fin n, (j : ℕ) < l ∧ γ j = x})

omit [DecidableEq ι] in
/-- The weight of a vector whose coordinates `m + j` vanish for `j ≥ l` lies in `Γ_l`. -/
theorem weight_mem_lowerGroup {l : ℕ} {a : ι ⊕ Fin n → ℤ}
    (ha : ∀ j : Fin n, l ≤ (j : ℕ) → a (Sum.inr j) = 0) : weight νu γ a ∈ lowerGroup νu γ l := by
  rw [weight_apply]
  refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun i _ => ?_)
    (AddSubgroup.sum_mem _ fun j _ => ?_)
  · rw [← zsmul_eq_mul]
    exact zsmul_mem (νu_mem_lowerGroup i) _
  · by_cases hj : l ≤ (j : ℕ)
    · rw [ha j hj]
      simp
    · rw [← zsmul_eq_mul]
      exact zsmul_mem (γ_mem_lowerGroup (lt_of_not_ge hj)) _

variable {e : Fin n → ℕ} {mexp : Fin n → ι ⊕ Fin n → ℤ}

omit [Fintype ι] in
theorem relVec_apply_inr (l j : Fin n) :
    relVec e mexp l (Sum.inr j) = (if j = l then (e l : ℤ) else 0) - mexp l (Sum.inr j) := by
  simp [relVec, Pi.single_apply]

theorem weight_relVec (hM : ∀ l, weight νu γ (mexp l) = e l * γ l) (l : Fin n) :
    weight νu γ (relVec e mexp l) = 0 := by
  rw [relVec, map_sub, hM, map_zsmul, weight_apply]
  simp [Pi.single_apply]

/-- The relation vectors span the kernel of the weight, by descending induction on the largest index `l` with `a_{m+l} ≠ 0`. -/
theorem mem_span_relVec (hu : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * νu i = 0 → a = 0)
    (he : ∀ (l : Fin n) (c : ℤ), (c : ℝ) * γ l ∈ lowerGroup νu γ l → (e l : ℤ) ∣ c)
    (hM : ∀ l, weight νu γ (mexp l) = e l * γ l)
    (hMz : ∀ l j : Fin n, l ≤ j → mexp l (Sum.inr j) = 0) :
    ∀ s : ℕ, ∀ a : ι ⊕ Fin n → ℤ, weight νu γ a = 0 →
      (∀ j : Fin n, s ≤ (j : ℕ) → a (Sum.inr j) = 0) →
      a ∈ Submodule.span ℤ (Set.range (relVec e mexp)) := by
  intro s
  induction s with
  | zero =>
    intro a hw ha
    have hr : ∀ j, a (Sum.inr j) = 0 := fun j => ha j (Nat.zero_le _)
    have hl : (fun i => a (Sum.inl i)) = 0 := hu _ (by
      rw [weight_apply] at hw
      simpa [hr] using hw)
    have : a = 0 := by
      ext c
      cases c with
      | inl i => exact congrFun hl i
      | inr j => exact hr j
    rw [this]
    exact Submodule.zero_mem _
  | succ s ih =>
    intro a hw ha
    by_cases hs : s < n
    · set l : Fin n := ⟨s, hs⟩ with hl
      set c := a (Sum.inr l) with hc
      -- The vector `a` with the coordinate `m + l` removed.
      set a₀ : ι ⊕ Fin n → ℤ := a - c • Pi.single (Sum.inr l) 1 with ha₀
      have ha₀z : ∀ j : Fin n, s ≤ (j : ℕ) → a₀ (Sum.inr j) = 0 := by
        intro j hj
        rcases (Nat.lt_or_eq_of_le hj) with hlt | heq
        · have hjl : j ≠ l := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          simp [ha₀, ha j hlt, hjl]
        · have hjl : j = l := Fin.ext heq.symm
          simp [ha₀, hjl, hc]
      have hwa : weight νu γ a = weight νu γ a₀ + c * γ l := by
        rw [ha₀, map_sub, map_zsmul, weight_apply (a := Pi.single _ _)]
        simp [Pi.single_apply]
      have hmem : (-c : ℤ) * γ l ∈ lowerGroup νu γ s := by
        have h1 := weight_mem_lowerGroup (νu := νu) (γ := γ) ha₀z
        have h2 : weight νu γ a₀ = ((-c : ℤ) : ℝ) * γ l := by
          rw [hw] at hwa
          push_cast
          linarith
        rw [← h2]
        exact h1
      obtain ⟨d, hd⟩ := he l (-c) hmem
      -- Subtract `-d` times the relation vector `r_l`.
      set a' : ι ⊕ Fin n → ℤ := a + d • relVec e mexp l with ha'
      have hw' : weight νu γ a' = 0 := by
        rw [ha', map_add, map_zsmul, weight_relVec hM, hw, smul_zero, add_zero]
      have ha'z : ∀ j : Fin n, s ≤ (j : ℕ) → a' (Sum.inr j) = 0 := by
        intro j hj
        rw [ha', Pi.add_apply, Pi.smul_apply, relVec_apply_inr, smul_eq_mul,
          hMz l j (by rw [Fin.le_def]; exact hj)]
        rcases (Nat.lt_or_eq_of_le hj) with hlt | heq
        · have hjl : j ≠ l := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          simp [ha j hlt, hjl]
        · have hjl : j = l := Fin.ext heq.symm
          simp only [hjl, ite_true, sub_zero]
          rw [← hc]
          linarith [hd]
      have h := ih a' hw' ha'z
      have : a = a' - d • relVec e mexp l := by rw [ha']; abel
      rw [this]
      exact Submodule.sub_mem _ h
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    · refine ih a hw fun j hj => ?_
      exact absurd (lt_of_le_of_lt hj j.2) hs

omit [Fintype ι] in
/-- The relation vectors are linearly independent: the matrix of their coordinates `m + j` is triangular with the diagonal `e_1, ..., e_n`. -/
theorem linearIndependent_relVec (he0 : ∀ l, e l ≠ 0)
    (hMz : ∀ l j : Fin n, l ≤ j → mexp l (Sum.inr j) = 0) :
    LinearIndependent ℤ (relVec e mexp) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter fun l => g l ≠ 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, by simp [hS, hl]⟩
  set l := S.max' hSne with hl
  have hgl : g l ≠ 0 := by
    have := S.max'_mem hSne
    simpa [hS] using this
  have hmax : ∀ l', g l' ≠ 0 → l' ≤ l := fun l' h' => S.le_max' l' (by simp [hS, h'])
  have h := congrFun hg (Sum.inr l)
  rw [Finset.sum_apply, Finset.sum_eq_single l] at h
  · simp only [Pi.smul_apply, relVec_apply_inr, ite_true, hMz l l le_rfl, sub_zero, smul_eq_mul,
      Pi.zero_apply] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact hgl h1
    · exact he0 l (by exact_mod_cast h1)
  · intro l' _ hl'
    by_cases hg' : g l' = 0
    · simp [hg']
    · simp [relVec_apply_inr, Ne.symm hl', hMz l' l (hmax l' hg')]
  · simp

/-- **The lattice.** Lemma 7.5.24 of Volume 9 of the handbook (Lemma 3.47.3), for the data (D1) in an abstract form. Let `w(a) = ∑ a_i ν(u_i) + ∑ a_{m+j} γ_j`. Assume:

* the values `ν(u_i)` are linearly independent over `ℤ`;
* `e_l ≠ 0`, and `e_l` divides each integer `c` with `c γ_l ∈ Γ_{l-1}` (this holds for `e_l = (Γ_l : Γ_{l-1})`);
* `w(exp(M_l)) = e_l γ_l`, and the coordinates `m + j` of `exp(M_l)` vanish for `j ≥ l` (Lemma 7.5.18).

Then the relation vectors `r_l = e_l ε_{m+l} - exp(M_l)` form a basis of `ker w`. -/
theorem exists_basis_ker_weight (hu : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * νu i = 0 → a = 0)
    (he0 : ∀ l, e l ≠ 0)
    (he : ∀ (l : Fin n) (c : ℤ), (c : ℝ) * γ l ∈ lowerGroup νu γ l → (e l : ℤ) ∣ c)
    (hM : ∀ l, weight νu γ (mexp l) = e l * γ l)
    (hMz : ∀ l j : Fin n, l ≤ j → mexp l (Sum.inr j) = 0) :
    ∃ b : Basis (Fin n) ℤ (LinearMap.ker (weight νu γ)), ∀ l, (b l : ι ⊕ Fin n → ℤ) =
      relVec e mexp l := by
  set K := LinearMap.ker (weight νu γ) with hK
  set f : Fin n → K := fun l => ⟨relVec e mexp l, weight_relVec hM l⟩ with hf
  have hli : LinearIndependent ℤ f :=
    LinearIndependent.of_comp K.subtype (linearIndependent_relVec he0 hMz)
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range f) := by
    rintro ⟨a, ha⟩ -
    have h := mem_span_relVec hu he hM hMz n a ha (fun j hj => absurd j.2 (not_lt.mpr hj))
    have hrange : Set.range (relVec e mexp) = K.subtype '' Set.range f := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, ← Submodule.map_span] at h
    obtain ⟨y, hy, hya⟩ := h
    have : y = ⟨a, ha⟩ := Subtype.ext hya
    rw [← this]
    exact hy
  exact ⟨Basis.mk hli hsp, fun l => by simp [hf]⟩

/-- **The image of the weight.** The image of `w` is the group `Γ_n` that the values `ν(u_i)` and `γ_j` generate (Lemma 7.5.24, the last claim). -/
theorem range_weight :
    (LinearMap.range (weight νu γ)).toAddSubgroup =
      AddSubgroup.closure (Set.range νu ∪ Set.range γ) := by
  classical
  have hu : ∀ i, νu i ∈ AddSubgroup.closure (Set.range νu ∪ Set.range γ) := fun i =>
    AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have hγ : ∀ j, γ j ∈ AddSubgroup.closure (Set.range νu ∪ Set.range γ) := fun j =>
    AddSubgroup.subset_closure (Or.inr ⟨j, rfl⟩)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [weight_apply]
    refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun i _ => ?_)
      (AddSubgroup.sum_mem _ fun j _ => ?_)
    · rw [← zsmul_eq_mul]
      exact zsmul_mem (hu i) _
    · rw [← zsmul_eq_mul]
      exact zsmul_mem (hγ j) _
  · rw [AddSubgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨Pi.single (Sum.inl i) 1, ?_⟩
      simp [weight_apply, Pi.single_apply]
    · refine ⟨Pi.single (Sum.inr j) 1, ?_⟩
      simp [weight_apply, Pi.single_apply]

/-- **The image of the weight is free of rank `m`.** Lemma 7.5.24, the last claim: with the hypotheses of `exists_basis_ker_weight`, the image `Γ_n` of `w` has the rank `m`, the number of the `u_i`. So `q = m` in Lemma 7.5.26 and Proposition 7.5.27. -/
theorem finrank_range_weight (hu : ∀ a : ι → ℤ, ∑ i, (a i : ℝ) * νu i = 0 → a = 0)
    (he0 : ∀ l, e l ≠ 0)
    (he : ∀ (l : Fin n) (c : ℤ), (c : ℝ) * γ l ∈ lowerGroup νu γ l → (e l : ℤ) ∣ c)
    (hM : ∀ l, weight νu γ (mexp l) = e l * γ l)
    (hMz : ∀ l j : Fin n, l ≤ j → mexp l (Sum.inr j) = 0) :
    finrank ℤ (LinearMap.range (weight νu γ)) = Fintype.card ι := by
  obtain ⟨b, -⟩ := exists_basis_ker_weight hu he0 he hM hMz
  have h := finrank_range_add_card (weight νu γ) b
  rw [finrank_pi, Fintype.card_sum, Fintype.card_fin] at h
  omega

end Lattice

section Monomials

variable {M : Type*} [AddCommGroup M] {G : Type*} [CommGroup G]

/-- **A monomial in a basis.** For a group homomorphism `ev` from `M` (written as `Multiplicative M`) to a commutative group and a basis `B` of `M`, `ev(a) = ∏ ev(B i) ^ (B.repr a i)`. -/
theorem ev_eq_prod_basis {ι : Type*} [Fintype ι] (B : Basis ι ℤ M) (ev : Multiplicative M →* G)
    (a : M) :
    ev (Multiplicative.ofAdd a) = ∏ i, ev (Multiplicative.ofAdd (B i)) ^ (B.repr a i) := by
  conv_lhs => rw [← B.sum_repr a]
  rw [ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofAdd_zsmul, map_zpow]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The monomials of the chart.** Proposition 7.5.27, part 3, of Volume 9, the first claim: `ev(X^a) = x^{b(a)} z^{θ(a)}` with `x_j = ev(X^{β_j})`, `z_l = ev(X^{r_l})`, `b(a)` the coordinates of `a` on the `β_j` and `θ(a)` the coordinates on the `r_l`. -/
theorem ev_eq_prod (B : Basis (ι ⊕ κ) ℤ M) (ev : Multiplicative M →* G) (a : M) :
    ev (Multiplicative.ofAdd a) =
      (∏ j, ev (Multiplicative.ofAdd (B (Sum.inl j))) ^ (B.repr a (Sum.inl j))) *
        ∏ l, ev (Multiplicative.ofAdd (B (Sum.inr l))) ^ (B.repr a (Sum.inr l)) := by
  rw [ev_eq_prod_basis B ev a, Fintype.prod_sum_type]

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- **The monomial `x^{b(a)}` times a unit.** Proposition 7.5.27, part 3, of Volume 9: if each `z_l` is a unit of the subring `R` and the coordinates `b_j(a)` of `a` are `≥ 0`, then `ev(X^a) = x^{b(a)} v` with `v = z^{θ(a)}`, and `v` and `v⁻¹` are in `R`. -/
theorem ev_eq_mul_of_nonneg (R : Subalgebra k E) (B : Basis (ι ⊕ κ) ℤ M)
    (ev : Multiplicative M →* Eˣ)
    (hz : ∀ l, ((ev (Multiplicative.ofAdd (B (Sum.inr l))) : Eˣ) : E) ∈ R ∧
      (((ev (Multiplicative.ofAdd (B (Sum.inr l))))⁻¹ : Eˣ) : E) ∈ R)
    {a : M} (ha : ∀ j, 0 ≤ B.repr a (Sum.inl j)) :
    ∃ v : Eˣ, (v : E) ∈ R ∧ ((v⁻¹ : Eˣ) : E) ∈ R ∧
      ((ev (Multiplicative.ofAdd a) : Eˣ) : E) =
        (∏ j, ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ^
          (B.repr a (Sum.inl j)).toNat) * v := by
  set v : Eˣ := ∏ l, ev (Multiplicative.ofAdd (B (Sum.inr l))) ^ (B.repr a (Sum.inr l)) with hv
  -- A power `u ^ c` with `u, u⁻¹ ∈ R` has `u ^ c, (u ^ c)⁻¹ ∈ R`.
  have hzpow : ∀ (u : Eˣ) (c : ℤ), (u : E) ∈ R → ((u⁻¹ : Eˣ) : E) ∈ R →
      ((u ^ c : Eˣ) : E) ∈ R ∧ (((u ^ c)⁻¹ : Eˣ) : E) ∈ R := by
    intro u c hu hu'
    rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
    · simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← inv_pow]
      exact ⟨pow_mem hu n, pow_mem hu' n⟩
    · simp only [zpow_neg, zpow_natCast, inv_inv, Units.val_pow_eq_pow_val, ← inv_pow]
      exact ⟨pow_mem hu' n, pow_mem hu n⟩
  have hvR : (v : E) ∈ R ∧ ((v⁻¹ : Eˣ) : E) ∈ R := by
    rw [hv, ← Finset.prod_inv_distrib, Units.coe_prod, Units.coe_prod]
    exact ⟨prod_mem fun l _ => (hzpow _ _ (hz l).1 (hz l).2).1,
      prod_mem fun l _ => (hzpow _ _ (hz l).1 (hz l).2).2⟩
  refine ⟨v, hvR.1, hvR.2, ?_⟩
  rw [ev_eq_prod B ev a, Units.val_mul, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_lhs => rw [← Int.toNat_of_nonneg (ha j)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- **`ev(X^a) ∈ R` for `a ∈ W`.** Proposition 7.5.27, part 3, of Volume 9, the second claim. -/
theorem ev_mem_of_nonneg (R : Subalgebra k E) (B : Basis (ι ⊕ κ) ℤ M)
    (ev : Multiplicative M →* Eˣ)
    (hx : ∀ j, ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ∈ R)
    (hz : ∀ l, ((ev (Multiplicative.ofAdd (B (Sum.inr l))) : Eˣ) : E) ∈ R ∧
      (((ev (Multiplicative.ofAdd (B (Sum.inr l))))⁻¹ : Eˣ) : E) ∈ R)
    {a : M} (ha : ∀ j, 0 ≤ B.repr a (Sum.inl j)) :
    ((ev (Multiplicative.ofAdd a) : Eˣ) : E) ∈ R := by
  obtain ⟨v, hv, -, h⟩ := ev_eq_mul_of_nonneg R B ev hz ha
  rw [h]
  exact mul_mem (prod_mem fun j _ => pow_mem (hx j) _) hv

/-- **`ev(X^a) ∈ x_j R` if `b(a) ≥ 0` and `b(a) ≠ 0`.** Proposition 7.5.27, part 3, of Volume 9, the last claim: if `a ∈ W` and `w(a) > 0`, then `ev(X^a) ∈ (x_1, ..., x_m) R`. Here the hypothesis is `b(a) ≥ 0` with some `b_j(a) > 0` (`IsConeBasis.exists_pos`), and the conclusion is `ev(X^a) = x_j y` with `y ∈ R`. -/
theorem exists_ev_eq_mul_of_pos (R : Subalgebra k E) (B : Basis (ι ⊕ κ) ℤ M)
    (ev : Multiplicative M →* Eˣ)
    (hx : ∀ j, ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ∈ R)
    (hz : ∀ l, ((ev (Multiplicative.ofAdd (B (Sum.inr l))) : Eˣ) : E) ∈ R ∧
      (((ev (Multiplicative.ofAdd (B (Sum.inr l))))⁻¹ : Eˣ) : E) ∈ R)
    {a : M} (ha : ∀ j, 0 ≤ B.repr a (Sum.inl j)) {j₀ : ι} (hj₀ : 0 < B.repr a (Sum.inl j₀)) :
    ∃ y ∈ R, ((ev (Multiplicative.ofAdd a) : Eˣ) : E) =
      ((ev (Multiplicative.ofAdd (B (Sum.inl j₀))) : Eˣ) : E) * y := by
  classical
  obtain ⟨v, hv, -, h⟩ := ev_eq_mul_of_nonneg R B ev hz ha
  set x : ι → E := fun j => ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) with hxdef
  set b : ι → ℕ := fun j => (B.repr a (Sum.inl j)).toNat with hb
  have hb0 : b j₀ = (b j₀ - 1) + 1 := by
    have : 0 < b j₀ := by simp [hb, hj₀]
    omega
  refine ⟨x j₀ ^ (b j₀ - 1) * (∏ j ∈ Finset.univ.erase j₀, x j ^ b j) * v,
    mul_mem (mul_mem (pow_mem (hx j₀) _) (prod_mem fun j _ => pow_mem (hx j) _)) hv, ?_⟩
  rw [h]
  change (∏ j, x j ^ b j) * v = x j₀ * (x j₀ ^ (b j₀ - 1) * (∏ j ∈ Finset.univ.erase j₀,
    x j ^ b j) * v)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ b j) (Finset.mem_univ j₀)]
  conv_lhs => rw [hb0, pow_succ]
  ring

/-- **The monomial lemma.** Lemma 7.5.28 of Volume 9 of the handbook (Lemma 3.47.6), in an abstract form. Let `R` be a local `k`-subalgebra of `E` that contains each `x_j` in its maximal ideal and each `z_l` as a unit. Let `g = ∑_{a ∈ Exp} c_a ev(X^a)` with `c_{a_0} ≠ 0`, and assume that for each `a ∈ Exp` with `a ≠ a_0` the coordinates `b(a - a_0)` are `≥ 0` and not all `0`. (For a cone basis this holds if `a - a_0 ∈ W` and `w(a - a_0) > 0`, by `IsConeBasis.nonneg` and `IsConeBasis.exists_pos`.) Then `g = c_{a_0} ev(X^{a_0}) u` with `u ∈ R` a unit of `R`, and so `g = c_{a_0} x^{b(a_0)} v` with `v = z^{θ(a_0)} u` a unit of `R`. -/
theorem exists_sum_eq_mul_unit (R : Subalgebra k E) [IsLocalRing R] (B : Basis (ι ⊕ κ) ℤ M)
    (ev : Multiplicative M →* Eˣ)
    (hx : ∀ j, ∃ h : ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ∈ R,
      (⟨_, h⟩ : R) ∈ IsLocalRing.maximalIdeal R)
    (hz : ∀ l, ((ev (Multiplicative.ofAdd (B (Sum.inr l))) : Eˣ) : E) ∈ R ∧
      (((ev (Multiplicative.ofAdd (B (Sum.inr l))))⁻¹ : Eˣ) : E) ∈ R)
    (Exp : Finset M) (c : M → k) {a₀ : M} (ha₀ : a₀ ∈ Exp) (hc : c a₀ ≠ 0)
    (hdif : ∀ a ∈ Exp, a ≠ a₀ → (∀ j, 0 ≤ B.repr (a - a₀) (Sum.inl j)) ∧
      ∃ j, 0 < B.repr (a - a₀) (Sum.inl j)) :
    ∃ u : R, IsUnit u ∧
      ∑ a ∈ Exp, algebraMap k E (c a) * ((ev (Multiplicative.ofAdd a) : Eˣ) : E) =
        algebraMap k E (c a₀) * ((ev (Multiplicative.ofAdd a₀) : Eˣ) : E) * (u : E) := by
  classical
  have hxR : ∀ j, ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ∈ R :=
    fun j => (hx j).1
  -- Each `ev(X^{a - a_0})` with `a ≠ a_0` is in the maximal ideal.
  have hmax : ∀ a ∈ Exp, a ≠ a₀ → ∃ h : ((ev (Multiplicative.ofAdd (a - a₀)) : Eˣ) : E) ∈ R,
      (⟨_, h⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    intro a ha hne
    obtain ⟨hnn, j₀, hj₀⟩ := hdif a ha hne
    obtain ⟨y, hy, hxy⟩ := exists_ev_eq_mul_of_pos R B ev hxR hz hnn hj₀
    obtain ⟨hxj, hxm⟩ := hx j₀
    have hR : ((ev (Multiplicative.ofAdd (a - a₀)) : Eˣ) : E) ∈ R := by
      rw [hxy]
      exact mul_mem hxj hy
    refine ⟨hR, ?_⟩
    have : (⟨_, hR⟩ : R) = ⟨_, hxj⟩ * ⟨y, hy⟩ := Subtype.ext hxy
    rw [this]
    exact Ideal.mul_mem_right _ _ hxm
  set ca : k := c a₀ with hca
  -- The element `s = ∑_{a ≠ a_0} (c_a / c_{a_0}) ev(X^{a - a_0})` of the maximal ideal.
  set s : R := ∑ a ∈ Exp.erase a₀, if h : a ≠ a₀ ∧ a ∈ Exp then
      algebraMap k R (c a / ca) * ⟨_, (hmax a h.2 h.1).1⟩ else 0 with hs
  have hsm : s ∈ IsLocalRing.maximalIdeal R := by
    refine Submodule.sum_mem _ fun a _ => ?_
    split_ifs with h
    · exact Ideal.mul_mem_left _ _ (hmax a h.2 h.1).2
    · exact Ideal.zero_mem _
  have hunit : IsUnit (1 + s) := by
    by_contra hnu
    have h1 : 1 + s ∈ IsLocalRing.maximalIdeal R := hnu
    have : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have := Ideal.sub_mem _ h1 hsm
      simp at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  refine ⟨1 + s, hunit, ?_⟩
  have hev : ∀ a, ((ev (Multiplicative.ofAdd a) : Eˣ) : E) =
      ((ev (Multiplicative.ofAdd a₀) : Eˣ) : E) *
        ((ev (Multiplicative.ofAdd (a - a₀)) : Eˣ) : E) := by
    intro a
    rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_sub_cancel]
  have hcaE : algebraMap k E ca ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap k E).injective]
    exact hc
  have hcoe : ((1 + s : R) : E) = 1 + ∑ a ∈ Exp.erase a₀,
      algebraMap k E (c a / ca) * ((ev (Multiplicative.ofAdd (a - a₀)) : Eˣ) : E) := by
    change (1 : E) + ((s : R) : E) = _
    rw [hs, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : a ≠ a₀ ∧ a ∈ Exp := ⟨Finset.ne_of_mem_erase ha, Finset.mem_of_mem_erase ha⟩
    rw [dite_eq_left h]
    rfl
  rw [← Finset.add_sum_erase Exp _ ha₀, hcoe, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hev a, map_div₀]
  field_simp

end Monomials

end T3ToricChart

end Singularity
