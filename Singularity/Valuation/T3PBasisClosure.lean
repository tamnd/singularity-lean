/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasis
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T3PthPowerDistance

/-!
# A `p`-basis among the `x_i` puts `F` in `C_x`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves part 1 of Lemma 6.2.3 of Volume 9 of the handbook, Step 1 of the proof of Proposition 7.3.7 (Proposition 6.6.5), and Proposition 7.3.7.

The fields are subfields of one algebraically closed complete valued field `Ω` of characteristic `p` with values in `ℝ≥0`. The closures are closures in `Ω`. The field `K = k(x)` is `genField k x`, and the field `C_x` is the closure of the algebraic closure `K̃ = algClosure K` of `K` in `Ω`.

## Main definitions

* `Singularity.T3PBasisClosure.IsPBasisIn`: a finite subset `B` of `Ω` is a `p`-basis of a subfield `L`. The set `B` lies in `L`, and the `p`-monomials in `B` are a basis of `L` over `L^p`. This is the definition of a `p`-basis in Volume 9, Section 7.2, of the handbook.

## Main results

* `Singularity.T3PBasisClosure.isPBasisIn_of_le`: Lemma 6.2.3, part 1. Let `C ⊆ L` be fields with `[L : C]` finite, and let `B ⊆ C` be a finite `p`-basis of `L`. Then `B` is a `p`-basis of `C`.
* `Singularity.T3PBasisClosure.isClosed_closure_union`: fact (F1) of Section 7.2 in the form that the proof uses. A finite extension `D(T)` of a closed subfield `D` of `Ω` is closed.
* `Singularity.T3PBasisClosure.mem_topologicalClosure_adjoin_pow`: Step 1 of the proof of Proposition 7.3.7. If a subset `B` of `{x_1, ..., x_m}` is a `p`-basis of `F̂` and `u ∈ F` is transcendental over `K`, then `u` is in the closure of `k(x, u^p)`.
* `Singularity.T3PBasisClosure.topologicalClosure_subset_closure_algClosure`: Proposition 7.3.7. If a subset `B` of `{x_1, ..., x_m}` is a `p`-basis of `F̂`, then `F̂ ⊆ C_x`.

## The proof

For Lemma 6.2.3, part 1, the `p`-monomials in `B` are linearly independent over `L^p`, and `C^p ⊆ L^p`, so they are linearly independent over `C^p`. Lemma 6.2.1 (`Singularity.T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero`) gives `[C : C^p] = [L : L^p] = p^|B|`. So the `p^|B|` monomials are a basis of `C` over `C^p`.

For fact (F1), the field `D(T)` is a finite dimensional vector space over the complete field `D`, so it is closed (`Submodule.closed_of_finiteDimensional`). The valuation of `D` is not trivial, so `D` is a nontrivially normed field.

For Step 1, let `D` be the closure of `k(x, u)`. The field `F` is finite over `k(x, u)`, say `F ⊆ k(x, u)(T)`. The field `D(T)` is closed by (F1), so it contains `F̂`, and `F̂` is finite over `D`. Lemma 6.2.3, part 1, shows that `B` is a `p`-basis of `D`. So `u` is a sum of the terms `b^α d_α^p` with `d_α ∈ D`. The Frobenius map is continuous, and it maps `k(x, u)` into `k(x, u^p)`. So `d_α^p` is in the closure of `k(x, u^p)`, and so is `u`.

For Proposition 7.3.7, let `u ∈ F`. If `u` is algebraic over `K`, then `u ∈ K̃`. If not, Step 1 shows that `K̃(u^p)` approximates `u`, and Steps 2 to 4 (`Singularity.T3PthPowerDistance.mem_fieldClosure_of_isApprox_adjoin`) give `u ∈ C_x`. The field `C_x` is closed, so `F̂ ⊆ C_x`.

## The scope

* The Setting of Definition 7.1.1 enters in four hypotheses. The field `F` is finitely generated over `k` (`hfg`). For each `u ∈ F` that is transcendental over `K`, the field `F` is algebraic over `K(u)` (`htr`); this holds since `trdeg_k F = m + 1` and the `x_i` are algebraically independent. Each value of `Ω` is a value of `K̃`, and each element of `Ω` of value `0` (in the additive notation) has a residue in `K̃` (`hval` and `hres`); this is fact (F6) with the Setting. The valuation of `F` is not trivial (`hFv`).
* The proof does not use that `k` is perfect, or that the valuation is trivial on `k`.
* In the handbook `Ω` is the completion of an algebraic closure of `F̂`. Here `Ω` is an algebraically closed complete valued field, and `F` is a subfield of `Ω`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Lemma 6.2.3 (roots come down), part 1.
* The handbook, Volume 9, Section 7.3, Proposition 7.3.7 (Proposition 6.6.5).
* The handbook, Volume 9, Section 7.2, facts (F1) and (F6).
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Module Singularity.Algebra Singularity.T3CompletionDegree
  Singularity.T3PDegreeAtMostM Singularity.T3AxSenTate Singularity.T3ClosurePDegree

namespace Singularity

namespace T3PBasisClosure

/-! ### Lemma 6.2.3, part 1 -/

section PBasis

variable {Ω : Type*} [Field Ω]

/-- **A `p`-monomial in a subfield.** For a finite set `B ⊆ L`, the `p`-monomial `∏ b^α(b)` as an element of the subfield `L`. -/
def pMonomialIn (L : Subfield Ω) {p : ℕ} {B : Finset Ω} (hB : (B : Set Ω) ⊆ L) (α : B → Fin p) :
    L :=
  ⟨pMonomial B α, prod_mem fun b _ => pow_mem (hB (Finset.mem_coe.2 b.2)) _⟩

/-- **A `p`-basis of a subfield** (Volume 9, Section 7.2, of the handbook). A finite set `B` of elements of `Ω` is a `p`-basis of the subfield `L` if `B ⊆ L` and the `p`-monomials in `B` are a basis of `L` over `L^p`. -/
def IsPBasisIn (L : Subfield Ω) (p : ℕ) (B : Finset Ω) : Prop :=
  ∃ hB : (B : Set Ω) ⊆ L, LinearIndependent (pthPowers L p) (pMonomialIn L (p := p) hB) ∧
    Submodule.span (pthPowers L p) (Set.range (pMonomialIn L (p := p) hB)) = ⊤

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **Lemma 6.2.3, part 1** (Volume 9 of the handbook, roots come down). Let `C ≤ L` be subfields of `Ω` with `L` finite over `C`, and let `B ⊆ C` be a finite `p`-basis of `L`. Then `B` is a `p`-basis of `C`. The `p`-monomials in `B` are linearly independent over `C^p ⊆ L^p`. By Lemma 6.2.1, `[C : C^p] = [L : L^p] = p^|B|`, so they are a basis. -/
theorem isPBasisIn_of_le {C L : Subfield Ω} (hCL : C ≤ L) (hfin : C.relfinrank L ≠ 0)
    {B : Finset Ω} (hBC : (B : Set Ω) ⊆ C) (hB : IsPBasisIn L p B) : IsPBasisIn C p B := by
  classical
  obtain ⟨hBL, hli, hsp⟩ := hB
  have hli' : LinearIndependent (pthPowers C p) (pMonomialIn C (p := p) hBC) := by
    rw [linearIndependent_iff'] at hli ⊢
    intro s g hg i hi
    let g' : (B → Fin p) → pthPowers L p := fun j =>
      ⟨⟨((g j : C) : Ω), hCL (g j : C).2⟩, map_mem_pthPowers (Subfield.inclusion hCL) (g j).2⟩
    have h := hli s g' (by
      apply Subtype.ext
      have := congrArg (fun y : C => (y : Ω)) hg
      simpa [g', pMonomialIn, Subfield.smul_def] using this) i hi
    apply Subtype.ext
    apply Subtype.ext
    have := congrArg (fun y : pthPowers L p => ((y : L) : Ω)) h
    simpa [g'] using this
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard : Fintype.card (B → Fin p) = finrank (pthPowers C p) C := by
    have e1 : finrank (pthPowers L p) L = Fintype.card (B → Fin p) :=
      finrank_eq_card_basis (Basis.mk hli hsp.ge)
    have e2 : pDegree L p = pDegree C p := pDegree_eq_of_relfinrank_ne_zero hCL hfin
    unfold pDegree at e2
    rw [← e1, e2]
  exact ⟨hBC, hli', hli'.span_eq_top_of_card_eq_finrank hcard⟩

end PBasis

/-! ### The valuation of an algebraic extension -/

section Integral

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- **An integral element over a field with values at most `1`.** Let `A` be a subfield of `Ω` with `v a ≤ 1` for each `a ∈ A`. Then each element of `Ω` that is integral over `A` has a value at most `1`. If `v x > 1`, then the leading term of the monic equation of `x` has a larger value than the other terms. -/
theorem valuation_le_one_of_isIntegral {A : Subfield Ω} (hA : ∀ a ∈ A, v a ≤ 1) {x : Ω}
    (hx : IsIntegral A x) : v x ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  by_contra! h
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rwa [Polynomial.Monic, leadingCoeff_C] at hm
    simp [hc] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun v at hf
  simp only [Valuation.map_neg, map_pow] at hf
  refine absurd hf (ne_of_lt (v.map_sum_lt ?_ ?_))
  · simp [hn, (h.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt (hA _ (f.coeff i).2) (pow_lt_pow_right₀ h hi)

/-- **The valuation of `A` is not trivial.** Let `F` be algebraic over a subfield `A` of `Ω`, and let the valuation of `F` be not trivial. Then the valuation of `A` is not trivial. -/
theorem exists_mem_of_isIntegral {A F : Subfield Ω} (hF : ∀ y ∈ F, IsIntegral A y)
    (hFv : ∃ x ∈ F, v x ≠ 0 ∧ v x ≠ 1) : ∃ a ∈ A, v a ≠ 0 ∧ v a ≠ 1 := by
  by_contra! h
  obtain ⟨x, hx, h0, h1⟩ := hFv
  have hA : ∀ a ∈ A, v a ≤ 1 := fun a ha => by
    by_cases ha0 : v a = 0
    · rw [ha0]
      exact zero_le_one
    · exact (h a ha ha0).le
  have hx0 : x ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have a := valuation_le_one_of_isIntegral v hA (hF x hx)
  have b := valuation_le_one_of_isIntegral v hA (hF x hx).inv
  rw [map_inv₀] at b
  exact h1 (le_antisymm a ((inv_le_one₀ (v.pos_iff.2 hx0)).1 b))

end Integral

/-! ### Fact (F1), Step 1 and Proposition 7.3.7 -/

section Valued

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [CompleteSpace Ω]

/-- **A finite extension of a closed field is closed.** Fact (F1) of Volume 9, Section 7.2, of the handbook, in the form that Step 1 of the proof of Proposition 7.3.7 uses. Let `D` be a closed subfield of the complete field `Ω` with a valuation that is not trivial, and let `T` be a finite set of elements of `Ω` that are integral over `D`. Then the field `D(T)` is closed in `Ω`. It is a finite dimensional vector space over the complete field `D`. -/
theorem isClosed_closure_union {D : Subfield Ω} (hDc : IsClosed (D : Set Ω))
    (hDv : ∃ x ∈ D, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) (T : Finset Ω)
    (hT : ∀ t ∈ T, IsIntegral D t) :
    IsClosed (Subfield.closure ((D : Set Ω) ∪ T) : Set Ω) := by
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  obtain ⟨x₀, hx₀, h0, h1⟩ := hDv
  let : NontriviallyNormedField D := NontriviallyNormedField.ofNormNeOne
    ⟨⟨x₀, hx₀⟩, fun h => h0 (by rw [show x₀ = 0 from congrArg Subtype.val h, map_zero]), by
      show ‖x₀‖ ≠ 1
      rw [norm_eq]
      exact_mod_cast h1⟩
  have : CompleteSpace D := hDc.completeSpace_coe
  have : ContinuousSMul D Ω :=
    ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  set E := IntermediateField.adjoin D (T : Set Ω)
  have : FiniteDimensional D E := IntermediateField.finiteDimensional_adjoin fun t ht => hT t ht
  have h := Submodule.closed_of_finiteDimensional (𝕜 := D) E.toSubalgebra.toSubmodule
  have e : Subfield.closure ((D : Set Ω) ∪ T) = E.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    congr
    ext y
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [e]
  exact h

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] in
/-- **The Frobenius map and the closure.** Let `K` be a subfield of `Ω` and `u ∈ Ω`. If `y` is in the closure of `K(u)`, then `y ^ p` is in the closure of `K(u^p)`. The Frobenius map is continuous, and it maps `K(u)` into `K(u^p)`. -/
theorem pow_mem_topologicalClosure {K : Subfield Ω} {u y : Ω}
    (hy : y ∈ (Subfield.closure (insert u (K : Set Ω))).topologicalClosure) :
    y ^ p ∈ (Subfield.closure (insert (u ^ p) (K : Set Ω))).topologicalClosure := by
  rw [← SetLike.mem_coe, coe_topologicalClosure] at hy ⊢
  have hle : Subfield.closure (insert u (K : Set Ω)) ≤
      (Subfield.closure (insert (u ^ p) (K : Set Ω))).comap (frobenius Ω p) := by
    rw [Subfield.closure_le]
    rintro w (rfl | hw)
    · rw [SetLike.mem_coe, Subfield.mem_comap, frobenius_def]
      exact Subfield.subset_closure (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Subfield.mem_comap, frobenius_def]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (pow_mem hw p))
  refine map_mem_closure (f := fun z : Ω => z ^ p) (continuous_pow p) hy fun w hw => ?_
  have := hle hw
  rwa [Subfield.mem_comap, frobenius_def] at this

/-- **Step 1 of the proof of Proposition 7.3.7** (Volume 9 of the handbook, which is Proposition 6.6.5). Let `k ≤ F` be subfields of `Ω`, let `x` be a family of `m` elements of `F`, and put `K = k(x)`. Let `F` be finitely generated over `k`, let `F` be algebraic over `K(u)` for each `u ∈ F` that is transcendental over `K`, and let the valuation of `F` be not trivial. Let a subset `B` of `{x_1, ..., x_m}` be a `p`-basis of the closure `F̂` of `F`. Then each `u ∈ F` that is transcendental over `K` is in the closure of `K(u^p)`. The proof uses Lemma 6.2.3, part 1, and fact (F1) (`isClosed_closure_union`). -/
theorem mem_topologicalClosure_adjoin_pow {k F : Subfield Ω} {m : ℕ} (x : Fin m → Ω)
    (hkF : k ≤ F) (hxF : ∀ i, x i ∈ F) (hfg : ∃ T : Finset Ω, Subfield.closure ((k : Set Ω) ∪ T) = F)
    (htr : ∀ u ∈ F, ¬ IsIntegral (genField k x) u →
      ∀ y ∈ F, IsIntegral (Subfield.closure (insert u (genField k x : Set Ω))) y)
    (hFv : ∃ y ∈ F, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1) {B : Finset Ω}
    (hBx : (B : Set Ω) ⊆ Set.range x) (hB : IsPBasisIn F.topologicalClosure p B) {u : Ω}
    (huF : u ∈ F) (hu : ¬ IsIntegral (genField k x) u) :
    u ∈ (Subfield.closure (insert (u ^ p) (genField k x : Set Ω))).topologicalClosure := by
  set K := genField k x with hKdef
  set Ku := Subfield.closure (insert u (K : Set Ω)) with hKu
  set D := Ku.topologicalClosure with hD
  obtain ⟨T, hT⟩ := hfg
  have hkK : k ≤ K := fun y hy => Subfield.subset_closure (Or.inl hy)
  have hxK : ∀ i, x i ∈ K := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have hKKu : K ≤ Ku := fun y hy => Subfield.subset_closure (Set.mem_insert_of_mem u hy)
  have hKuD : Ku ≤ D := Subfield.le_topologicalClosure Ku
  have hKF : K ≤ F := Subfield.closure_le.2 (Set.union_subset hkF (Set.range_subset_iff.2 hxF))
  have hKuF : Ku ≤ F := Subfield.closure_le.2 (Set.insert_subset huF hKF)
  have hFFc : F ≤ F.topologicalClosure := Subfield.le_topologicalClosure F
  have hDFc : D ≤ F.topologicalClosure := Subfield.topologicalClosure_minimal Ku
    (hKuF.trans hFFc) (Subfield.isClosed_topologicalClosure F)
  have hint : ∀ y ∈ F, IsIntegral Ku y := htr u huF hu
  have hTint : ∀ t ∈ T, IsIntegral D t := fun t ht =>
    isIntegral_of_le hKuD (hint t (hT ▸ Subfield.subset_closure (Or.inr ht)))
  have hDv : ∃ y ∈ D, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1 := by
    obtain ⟨a, ha, h⟩ := exists_mem_of_isIntegral Valued.v hint hFv
    exact ⟨a, hKuD ha, h⟩
  -- Fact (F1): `D(T)` is closed, so `F̂ ⊆ D(T)` is finite over `D`.
  set E := Subfield.closure ((D : Set Ω) ∪ T) with hE
  have hEc : IsClosed (E : Set Ω) :=
    isClosed_closure_union (Subfield.isClosed_topologicalClosure Ku) hDv T hTint
  have hDE : D ≤ E := fun y hy => Subfield.subset_closure (Or.inl hy)
  have hFE : F ≤ E := by
    rw [← hT, Subfield.closure_le]
    rintro y (hy | hy)
    · exact hDE (hKuD (hKKu (hkK hy)))
    · exact Subfield.subset_closure (Or.inr hy)
  have hFcE : F.topologicalClosure ≤ E := Subfield.topologicalClosure_minimal F hFE hEc
  have hfin : D.relfinrank F.topologicalClosure ≠ 0 := by
    have h := relfinrank_closure_ne_zero D T hTint
    rw [← Subfield.relfinrank_mul_relfinrank hDFc hFcE] at h
    exact left_ne_zero_of_mul h
  have hBK : ∀ b ∈ B, b ∈ K := fun b hb => by
    obtain ⟨i, rfl⟩ := hBx hb
    exact hxK i
  have hBD : (B : Set Ω) ⊆ D := fun b hb => hKuD (hKKu (hBK b hb))
  -- Lemma 6.2.3, part 1: `B` is a `p`-basis of `D`.
  obtain ⟨hBD', -, hsp⟩ := isPBasisIn_of_le hDFc hfin hBD hB
  set S := (Subfield.closure (insert (u ^ p) (K : Set Ω))).topologicalClosure with hS
  have hKS : K ≤ S := fun y hy =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert_of_mem _ hy))
  have : CharP D p := (algebraMap D Ω).charP (algebraMap D Ω).injective p
  have key : ∀ y : D, y ∈ Submodule.span (pthPowers D p) (Set.range (pMonomialIn D (p := p) hBD')) →
      (y : Ω) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      exact hKS (prod_mem fun b _ => pow_mem (hBK b b.2) _)
    | zero => exact zero_mem S
    | add y y' _ _ h h' => exact add_mem h h'
    | smul c y _ h =>
      have hc : ((c : D) : Ω) ∈ S := by
        have hc' : (c : D) ∈ (pthPowers D p : Set D) := c.2
        rw [coe_pthPowers_eq_range] at hc'
        obtain ⟨w, hw⟩ := hc'
        rw [← hw]
        exact pow_mem_topologicalClosure w.2
      exact mul_mem hc h
  exact key ⟨u, hKuD (Subfield.subset_closure (Set.mem_insert u _))⟩ (hsp ▸ Submodule.mem_top)

variable [IsAlgClosed Ω]

/-- **Proposition 7.3.7** (Volume 9 of the handbook, which is Proposition 6.6.5). Let `k ≤ F` be subfields of `Ω`, let `x` be a family of `m` elements of `F`, and put `K = k(x)`. Let `F` be finitely generated over `k`, let `F` be algebraic over `K(u)` for each `u ∈ F` that is transcendental over `K`, and let the valuation of `F` be not trivial. Assume that each value of `Ω` is a value of `K̃`, and that each element of `Ω` of value `0` (in the additive notation) has a residue in `K̃`. If a subset `B` of `{x_1, ..., x_m}` is a `p`-basis of the closure `F̂` of `F`, then `F̂ ⊆ C_x`, the closure of `K̃`. -/
theorem topologicalClosure_subset_closure_algClosure {k F : Subfield Ω} {m : ℕ} (x : Fin m → Ω)
    (hkF : k ≤ F) (hxF : ∀ i, x i ∈ F) (hfg : ∃ T : Finset Ω, Subfield.closure ((k : Set Ω) ∪ T) = F)
    (htr : ∀ u ∈ F, ¬ IsIntegral (genField k x) u →
      ∀ y ∈ F, IsIntegral (Subfield.closure (insert u (genField k x : Set Ω))) y)
    (hFv : ∃ y ∈ F, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1)
    (hval : ∀ y : Ω, y ≠ 0 → ∃ c ∈ algebraicClosure (genField k x) Ω, Valued.v c = Valued.v y)
    (hres : ∀ y : Ω, Valued.v y = 1 →
      ∃ c ∈ algebraicClosure (genField k x) Ω, Valued.v (y - c) < 1)
    {B : Finset Ω} (hBx : (B : Set Ω) ⊆ Set.range x) (hB : IsPBasisIn F.topologicalClosure p B) :
    (F.topologicalClosure : Set Ω) ⊆ closure (algClosure (genField k x) : Set Ω) := by
  set K := genField k x with hKdef
  rw [coe_topologicalClosure]
  refine closure_minimal (fun u huF => ?_) isClosed_closure
  by_cases hu : IsIntegral K u
  · exact subset_closure (mem_algebraicClosure_iff'.2 hu)
  have h1 := mem_topologicalClosure_adjoin_pow x hkF hxF hfg htr hFv hBx hB huF hu
  rw [← SetLike.mem_coe, coe_topologicalClosure] at h1
  have hle : Subfield.closure (insert (u ^ p) (K : Set Ω)) ≤
      ((algebraicClosure K Ω)⟮u ^ p⟯).toSubfield := by
    rw [Subfield.closure_le]
    rintro w (rfl | hw)
    · exact IntermediateField.mem_adjoin_simple_self _ _
    · exact IntermediateField.algebraMap_mem _
        (⟨w, mem_algebraicClosure_iff'.2 (isIntegral_algebraMap (x := (⟨w, hw⟩ : K)))⟩ :
          algebraicClosure K Ω)
  have h2 : T3ActionClosure.IsApprox Valued.v ((algebraicClosure K Ω)⟮u ^ p⟯ : Set Ω) u := by
    intro γ hγ
    obtain ⟨r, hr, hvr⟩ := mem_closure_iff_valuation.1 h1 γ hγ
    exact ⟨r, hle hr, hvr⟩
  have h3 := T3PthPowerDistance.mem_fieldClosure_of_isApprox_adjoin Valued.v K hval hres h2
  rw [mem_closure_iff_valuation]
  intro γ hγ
  obtain ⟨a, ha⟩ := T3ClosureAction.exists_valuation_sub_lt Valued.v h3 hγ
  exact ⟨_, a.2, ha⟩

end Valued

end T3PBasisClosure

end Singularity
