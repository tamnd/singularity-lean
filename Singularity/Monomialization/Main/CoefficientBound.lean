/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.Lagrange
import Singularity.Monomialization.Main.ClosureExtension

/-!
# The coefficient bound over a henselian field

Lemma 17.1.5 of Volume 10 of the handbook. Let `F ⊆ Ω` be a subfield over which conjugates have the same absolute value, for example a henselian subfield (Proposition 13.3.2 (H3), `absVal_aeval_eq_of_isConjRoot_henselizationIn`), and let `g ∈ Ω` be separable over `F` of degree `d`. There is a constant `K ≥ 1` with `|P_j| ≤ K |P(g)|` for every `P = ∑_{j < d} P_j X^j ∈ F[X]` and every `j`. Consequently a derivation `D` of `F(g)` into `Ω` with `|D c| ≤ B |c|` for `c ∈ F` satisfies `|D z| ≤ B' |z|` for `z ∈ F(g)`, where `B' = K max(B max_{0 ≤ j < d} |g|^j, max_{1 ≤ j < d} |g|^{j-1} |D g|)`.

## Main results

* `exists_coeff_bound`: Lemma 17.1.5, the coefficient bound.
* `absVal_derivation_le_of_coeff_bound`: Lemma 17.1.5, the bound on the derivation.

## The proof

Let `g_1 = g, ..., g_d` be the conjugates of `g` over `F` in `Ω`. Lagrange interpolation at the `g_i` gives `P_j = ∑_i P(g_i) e_{ij}`, where `e_{ij}` is the coefficient of `X^j` in the `i`-th Lagrange basis polynomial. Since `|P(g_i)| = |P(g)|`, the ultrametric inequality gives `|P_j| ≤ |P(g)| max_{i,j} |e_{ij}|`, so `K = max(1, max_{i,j} |e_{ij}|)` works. For the derivation, write `z = ∑_{j < d} P_j g^j`; then `D z = ∑_j D(P_j) g^j + ∑_{j ≥ 1} j P_j g^{j-1} D g`, and the ultrametric inequality bounds each term by `B' |z|`.

## Choices

The book states the lemma for a henselian subfield. The proof uses only that conjugates over `F` have the same absolute value, as the book remarks, so here this is the hypothesis. Theorem 17.1.6 applies it to `F = k(t)^h` with (H3). The maxima over `j` are `Finset.sup` over `Finset.range d` and `Finset.Ico 1 d`, which are `0` when the range is empty.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Lemma 17.1.5**, the coefficient bound. Let `Ω` be algebraically closed, let `F ⊆ Ω` be a subfield and `g ∈ Ω` separable over `F` of degree `d`, and suppose that conjugates of `g` over `F` have the same absolute value: `|P(g')| = |P(g)|` for every conjugate `g'` of `g` and every `P ∈ F[X]` (for `F` henselian this is (H3)). Then there is `K ≥ 1`, the book's `K_g = max(1, max_{i,j} |e_{ij}|)`, with `|P_j| ≤ K |P(g)|` for every `P ∈ F[X]` of degree less than `d` and every `j`. -/
theorem exists_coeff_bound [IsAlgClosed (HahnSeries ℝ κ)] {F : IntermediateField k (HahnSeries ℝ κ)}
    {g : HahnSeries ℝ κ} (hg : IsSeparable F g)
    (hconj : ∀ g' : HahnSeries ℝ κ, IsConjRoot F g g' → ∀ P : F[X],
      absVal (aeval g' P) = absVal (aeval g P)) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ P : F[X], P.natDegree < (minpoly F g).natDegree → ∀ j : ℕ,
      absVal ((P.coeff j : F) : HahnSeries ℝ κ) ≤ K * absVal (aeval g P) := by
  classical
  set q := minpoly F g
  set d := q.natDegree
  set s : Finset (HahnSeries ℝ κ) := (q.map (algebraMap F (HahnSeries ℝ κ))).roots.toFinset
  have hcard : s.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (Polynomial.Separable.map hg)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  set S : ℝ≥0 := s.sup fun i => (Finset.range d).sup fun j =>
    absVal ((Lagrange.basis s id i).coeff j)
  refine ⟨max 1 S, le_max_left _ _, fun P hP j => ?_⟩
  by_cases hj : j < d
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le (not_lt.1 hj))]
    simp
  set P' := P.map (algebraMap F (HahnSeries ℝ κ))
  have hdeg : P'.degree < s.card := by
    rw [hcard]
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_map]
    exact_mod_cast hP
  have heq := congrArg (fun f : (HahnSeries ℝ κ)[X] => f.coeff j)
    (Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id] at heq
  have hc : ((P.coeff j : F) : HahnSeries ℝ κ) = P'.coeff j := by
    rw [coeff_map, IntermediateField.algebraMap_apply]
  rw [hc, heq]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hi' : IsConjRoot F g i := by
    refine isConjRoot_of_aeval_eq_zero hg.isIntegral ?_
    have := (mem_roots'.1 (Multiset.mem_toFinset.1 hi)).2
    rwa [IsRoot.def, eval_map, ← aeval_def] at this
  rw [map_mul, eval_map, ← aeval_def, hconj i hi' P, mul_comm (max 1 S)]
  refine mul_le_mul_right (le_max_of_le_right (Finset.le_sup_of_le hi ?_)) _
  exact Finset.le_sup (f := fun j => absVal ((Lagrange.basis s id i).coeff j))
    (Finset.mem_range.2 hj)

/-- The absolute value of an integer multiple: `|n x| ≤ |x|`. -/
theorem absVal_nsmul_le (n : ℕ) (x : HahnSeries ℝ κ) : absVal (n • x) ≤ absVal x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact absVal_add_le_of_le ih le_rfl

/-- **Lemma 17.1.5**, the bound on the derivation. Let `F ⊆ E` be subfields of `Ω` and `g ∈ E` such that every `z ∈ E` is `P(g)` for some `P ∈ F[X]` of degree less than `d`, and let `K` be a constant with `|P_j| ≤ K |P(g)|` for these `P` (`exists_coeff_bound`). If `D : E → Ω` is a derivation with `|D c| ≤ B |c|` for `c ∈ F`, then `|D z| ≤ B' |z|` for `z ∈ E`, with `B' = K max(B max_{0 ≤ j < d} |g|^j, max_{1 ≤ j < d} |g|^{j-1} |D g|)`. -/
theorem absVal_derivation_le_of_coeff_bound {F E : IntermediateField k (HahnSeries ℝ κ)}
    (hFE : F ≤ E) {g : HahnSeries ℝ κ} (hgE : g ∈ E) {d : ℕ} {K : ℝ≥0}
    (hK : ∀ P : F[X], P.natDegree < d → ∀ j : ℕ,
      absVal ((P.coeff j : F) : HahnSeries ℝ κ) ≤ K * absVal (aeval g P))
    (hrep : ∀ z : E, ∃ P : F[X], P.natDegree < d ∧ (z : HahnSeries ℝ κ) = aeval g P)
    (D : Derivation k E (HahnSeries ℝ κ)) {B : ℝ≥0}
    (hB : ∀ c : F, absVal (D (IntermediateField.inclusion hFE c)) ≤ B * absVal (c : HahnSeries ℝ κ))
    (z : E) : absVal (D z) ≤ K * max (B * (Finset.range d).sup fun j => absVal g ^ j)
      ((Finset.Ico 1 d).sup fun j => absVal g ^ (j - 1) * absVal (D ⟨g, hgE⟩)) *
        absVal (z : HahnSeries ℝ κ) := by
  obtain ⟨P, hP, hz⟩ := hrep z
  set G : E := ⟨g, hgE⟩
  set S : ℝ≥0 := max (B * (Finset.range d).sup fun j => absVal g ^ j)
    ((Finset.Ico 1 d).sup fun j => absVal g ^ (j - 1) * absVal (D G))
  have hzE : z = ∑ j ∈ Finset.range d, IntermediateField.inclusion hFE (P.coeff j) * G ^ j := by
    apply Subtype.ext
    rw [hz, aeval_eq_sum_range' hP, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    rfl
  have hc : ∀ j, absVal ((P.coeff j : F) : HahnSeries ℝ κ) ≤ K * absVal (z : HahnSeries ℝ κ) :=
    fun j => hz ▸ hK P hP j
  have hsm : ∀ (c : E) (y : HahnSeries ℝ κ),
      absVal (c • y) = absVal (c : HahnSeries ℝ κ) * absVal y := fun c y => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul]
  have hDz : D z = ∑ j ∈ Finset.range d,
      D (IntermediateField.inclusion hFE (P.coeff j) * G ^ j) := by
    rw [← map_sum, ← hzE]
  rw [hDz]
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  refine absVal_add_le_of_le ?_ ?_
  · rw [hsm]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    calc absVal ((IntermediateField.inclusion hFE (P.coeff j) : E) : HahnSeries ℝ κ) *
          absVal (j • (G ^ (j - 1)) • D G)
        ≤ (K * absVal (z : HahnSeries ℝ κ)) * (absVal g ^ (j - 1) * absVal (D G)) := by
          refine mul_le_mul' (hc j) ((absVal_nsmul_le _ _).trans ?_)
          rw [hsm, SubmonoidClass.coe_pow, map_pow]
      _ ≤ (K * absVal (z : HahnSeries ℝ κ)) * S :=
          mul_le_mul_right (le_max_of_le_right (Finset.le_sup
            (f := fun j => absVal g ^ (j - 1) * absVal (D G))
            (Finset.mem_Ico.2 ⟨hj1, Finset.mem_range.1 hj⟩))) _
      _ = K * S * absVal (z : HahnSeries ℝ κ) := by ring
  · rw [hsm]
    calc absVal ((G ^ j : E) : HahnSeries ℝ κ) *
          absVal (D (IntermediateField.inclusion hFE (P.coeff j)))
        ≤ absVal g ^ j * (B * (K * absVal (z : HahnSeries ℝ κ))) := by
          refine mul_le_mul' (by rw [SubmonoidClass.coe_pow, map_pow]) ((hB _).trans ?_)
          exact mul_le_mul_right (hc j) _
      _ = (B * absVal g ^ j) * (K * absVal (z : HahnSeries ℝ κ)) := by ring
      _ ≤ S * (K * absVal (z : HahnSeries ℝ κ)) :=
          mul_le_mul_left (le_max_of_le_left (mul_le_mul_right
            (Finset.le_sup (f := fun j => absVal g ^ j) hj) B)) _
      _ = K * S * absVal (z : HahnSeries ℝ κ) := by ring

end Singularity.Monomialization
