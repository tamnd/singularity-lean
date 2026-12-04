/-
Copyright (c) 2026 Singularity Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionEmbedding
import Singularity.Valuation.Abhyankar.Basic

/-!
# Target T3: the case `d ≤ m`

This file is a part of the proof of Target T3 (issue #673, box B4). It proves Theorem 7.3.12 (Theorem 6.8.3) of Volume 9 of the handbook, the case `d ≤ m`. Let `(F, ν)` be in the Setting, with `[F̂ : F̂^p] = p ^ d` and `d ≤ m`. Then there is `x ∈ F^m` with values that are linearly independent over `ℚ`, `p`-independent in `F`, such that `F ⊆ C_x`. For each `t` with `(x, t)` a `p`-basis of `F` and each `a` with `F = k(x, t, a)`, all but finitely many `λ ∈ k` give `t' = a + λ t` with `F | k(x, t')` finite and separable, `k(x, t')` dense in `F`, and `F` inside `k(x, t')^h`.

## Main definitions

* `Singularity.T3CaseDAtMostM.IsHRFamily`: `x` gives the coordinates of HR(`F`). This is the conclusion of Theorem 7.3.4 and of the second part of Theorem 7.3.12.

## Main results

* `Singularity.T3CaseDAtMostM.algebraicIndependent_of_linearIndependent`: elements with values that are linearly independent over `ℚ` are algebraically independent over `k` (the facts on `K` in Section 7.3).
* `Singularity.T3CaseDAtMostM.isIntegral_closure_insert`: the transcendence degree condition of Proposition 7.3.7, from `trdeg_k F ≤ m + 1`.
* `Singularity.T3CaseDAtMostM.exists_mem_algebraicClosure_valuation_eq`: each value of `Ω` is a value of `K̃`, from fact (F6) and the rational rank `m`.
* `Singularity.T3CaseDAtMostM.forall_mem_fieldClosure_of_good_family`: `F ⊆ C_x` for each `x` with values that are linearly independent over `ℚ` whose first `d` elements form a `p`-basis of `F̂`.
* `Singularity.T3CaseDAtMostM.exists_good_x`: the first part of Theorem 7.3.12, a good `x` with `F ⊆ C_x`.
* `Singularity.T3CaseDAtMostM.isHRFamily_of_forall_mem`: the second part of Theorem 7.3.12. If `F ⊆ C_x`, then `x` gives the coordinates of HR(`F`) (`Singularity.T3CaseDAtMostM.IsHRFamily`).
* `Singularity.T3CaseDAtMostM.caseDAtMostM`: Theorem 7.3.12 (Theorem 6.8.3).

## The proof

Lemma 7.3.10, part 1 (`Singularity.T3PBasisChoice.exists_good_family`), gives `x` and `t` such that the values of `x` are linearly independent over `ℚ`, `(x, t)` is a `p`-basis of `F`, and `x_1, ..., x_d` is a `p`-basis of `F̂`. The map `F → Ω` keeps the values, so `F̂` is the closure of `F` in `Ω`, and `x_1, ..., x_d` is a `p`-basis of this closure (`Singularity.T3CompletionEmbedding`). Proposition 7.3.7 (`Singularity.T3PBasisClosure.topologicalClosure_subset_closure_algClosure`) gives `F̂ ⊆ C_x`. Its hypotheses come from the Setting:

* The values of `x` are linearly independent over `ℚ`, and `k` has the value `1`, so `x` is algebraically independent over `k` (`Singularity.algebraicIndependent_sumElim_of_valuation`). If `u` is transcendental over `k(x)`, then `(x, u)` is a transcendence basis of `F`, because `trdeg_k F ≤ m + 1`. So `F` is algebraic over `k(x, u)`.
* Each value of `Ω` has a power that is a value of `F` (fact (F6)). The rational rank of `Γ_F` is `m`, so this value has a power that is the value of a monomial in `x`. A root of this monomial in `Ω` is algebraic over `k(x)` and has the value.
* Each element of `Ω` of value `1` has a residue in `k` (the residue field of `Ω` is `k`, by fact (F6)).

Theorem 7.3.4 (`Singularity.T3DenseGenerator.exists_finite_forall_mem_henselizationOver`) gives the rest. Its `p`-basis is over `k`. The field `k` is perfect, so a `p`-basis over the prime field is a `p`-basis over `k` (`Singularity.T3CompletionEmbedding.isPBasis_iff_bot`).

## The scope

* The Setting enters as hypotheses: `k` is perfect and has the value `1`, `F` is finitely generated over `k` with `trdeg_k F ≤ m + 1`, the rational rank of `Γ_F` is `m` (`m` values that are linearly independent over `ℚ`, and no `m + 1`), `[F : F^p] = p ^ (m + 1)`, and `F` is a subfield of a complete algebraically closed field `Ω`, with the same values, whose values are in `ℚΓ_F` and whose residue field is `k`. In the handbook `Ω` is the completion of an algebraic closure of `F̂`, and facts (F3) and (F6) of Section 7.2 give these properties.
* The bound `d ≤ m` is a hypothesis. Corollary 7.3.13 gets it from `d = s` and Lemma 3.55.6, part 1.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: the Setting and the quoted facts (F3) and (F6).
* The handbook, Volume 9, Section 7.3: Theorem 7.3.4, Proposition 7.3.7, Lemma 7.3.10 and Theorem 7.3.12.
-/

open scoped NNReal

open Module Singularity.Algebra Singularity.T3CompletionEmbedding Singularity.T3PBasisChoice
  Singularity.T3ClosurePDegree Singularity.T3DenseGenerator Singularity.T3ClosureAction
  Singularity.T3CompletionDegree Singularity.T3ActionClosure

namespace Singularity

namespace T3CaseDAtMostM

/-! ### Algebraic elements and the transcendence degree -/

section Algebraic

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {Ω : Type*} [Field Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

/-- **Algebraic elements go to integral elements.** Let `D` be a subfield of `Ω` that contains the image of `k` and of `S ⊆ F`. If `y ∈ F` is algebraic over the ring `k[S]`, then its image is integral over `D`. -/
theorem isIntegral_of_isAlgebraic_adjoin {S : Set F} {D : Subfield Ω}
    (hkD : (algebraMap k Ω).fieldRange ≤ D) (hSD : ∀ s ∈ S, algebraMap F Ω s ∈ D) {y : F}
    (hy : IsAlgebraic (Algebra.adjoin k S) y) : IsIntegral D (algebraMap F Ω y) := by
  have hmem : ∀ z ∈ Algebra.adjoin k S, algebraMap F Ω z ∈ D := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact hSD z hz
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hkD (RingHom.mem_fieldRange.2 ⟨c, rfl⟩)
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact mul_mem ha hb
  let φ : Algebra.adjoin k S →+* D :=
    ((algebraMap F Ω).comp (algebraMap (Algebra.adjoin k S) F)).codRestrict D fun z => hmem z z.2
  have hφ : Function.Injective φ := fun a b h => by
    have h' : algebraMap F Ω (a : F) = algebraMap F Ω (b : F) := congrArg Subtype.val h
    exact Subtype.ext ((algebraMap F Ω).injective h')
  have hcomp : (algebraMap D Ω).comp φ =
      (algebraMap F Ω).comp (algebraMap (Algebra.adjoin k S) F) :=
    RingHom.ext fun _ => rfl
  obtain ⟨q, hq0, hq⟩ := hy
  refine IsAlgebraic.isIntegral ⟨q.map φ, (Polynomial.map_ne_zero_iff hφ).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hq, map_zero]

/-- **No `m + 2` algebraically independent elements.** If `trdeg_k F ≤ m + 1`, then no family of `m + 2` elements of `F` is algebraically independent over `k`. -/
theorem not_algebraicIndependent_of_trdeg_le {m : ℕ} (htrdeg : Algebra.trdeg k F ≤ m + 1)
    (s : Option (Option (Fin m)) → F) : ¬ AlgebraicIndependent k s := by
  intro hs
  let e : Fin (m + 2) ≃ Option (Option (Fin m)) :=
    (finSuccEquiv (m + 1)).trans (Equiv.optionCongr (finSuccEquiv m))
  have h := (hs.comp e e.injective).lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast] at h
  have htrdeg' : Algebra.trdeg k F ≤ ((m + 1 : ℕ) : Cardinal) := by exact_mod_cast htrdeg
  have h3 := h.trans (Cardinal.lift_le.2 htrdeg')
  rw [Cardinal.lift_natCast] at h3
  have h4 : m + 2 ≤ m + 1 := by exact_mod_cast h3
  omega

/-- **The transcendence degree condition of Proposition 7.3.7.** Let `trdeg_k F ≤ m + 1`, and let `x ∈ F^m` be algebraically independent over `k`. If the image of `u ∈ F` is not integral over the field `k(x)` in `Ω`, then the image of each `y ∈ F` is integral over the field `k(x, u)` in `Ω`. -/
theorem isIntegral_closure_insert {m : ℕ} (htrdeg : Algebra.trdeg k F ≤ m + 1) {x : Fin m → F}
    (hx : AlgebraicIndependent k x) {u : F}
    (hu : ¬ IsIntegral (genField (algebraMap k Ω).fieldRange fun i => algebraMap F Ω (x i))
      (algebraMap F Ω u)) (y : F) :
    IsIntegral (Subfield.closure (insert (algebraMap F Ω u)
      (genField (algebraMap k Ω).fieldRange fun i => algebraMap F Ω (x i) : Set Ω)))
      (algebraMap F Ω y) := by
  set G := genField (algebraMap k Ω).fieldRange fun i => algebraMap F Ω (x i)
  have hkG : (algebraMap k Ω).fieldRange ≤ G := fun z hz => Subfield.subset_closure (Or.inl hz)
  have hxG : ∀ i, algebraMap F Ω (x i) ∈ G := fun i =>
    Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have hut : Transcendental (Algebra.adjoin k (Set.range x)) u := fun h =>
    hu (isIntegral_of_isAlgebraic_adjoin hkG (by rintro _ ⟨i, rfl⟩; exact hxG i) h)
  have hxu := (hx.option_iff_transcendental u).2 hut
  by_contra hy
  refine not_algebraicIndependent_of_trdeg_le htrdeg _
    ((hxu.option_iff_transcendental y).2 fun h => hy ?_)
  refine isIntegral_of_isAlgebraic_adjoin
    (hkG.trans fun z hz => Subfield.subset_closure (Set.mem_insert_of_mem _ hz)) ?_ h
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => exact Subfield.subset_closure (Set.mem_insert _ _)
  | some i => exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hxG i))

end Algebraic

/-! ### The values -/

section Values

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Valued F ℝ≥0]

/-- **Independent values give algebraic independence** (Volume 9, Section 7.3, the facts on `K`, of the handbook). Let the nonzero elements of `k` have the value `1`. If the values of `x_1, ..., x_m ∈ F` are linearly independent over `ℚ`, then `x` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_linearIndependent
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1) {m : ℕ} {x : Fin m → F}
    (hli : LinearIndependent ℚ fun i => logValue (x i)) : AlgebraicIndependent k x := by
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hli.ne_zero i (by simp [h, logValue])
  let xu : Fin m → Fˣ := fun i => Units.mk0 (x i) (hx0 i)
  let φ : Additive ℝ≥0ˣ →+ ℝ :=
    { toFun := fun u => Real.log (((Additive.toMul u : ℝ≥0ˣ) : ℝ≥0) : ℝ)
      map_zero' := by simp
      map_add' := fun a b => by
        rw [toMul_add, Units.val_mul, NNReal.coe_mul,
          Real.log_mul (NNReal.coe_ne_zero.2 (Units.ne_zero _))
            (NNReal.coe_ne_zero.2 (Units.ne_zero _))] }
  have hy : ∀ P : MvPolynomial Empty k, P ≠ 0 →
      Valued.v (MvPolynomial.aeval (Empty.elim : Empty → F) P) = 1 := by
    intro P hP
    rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.aeval_C]
    refine hk _ fun h0 => hP ?_
    rw [MvPolynomial.eq_C_of_isEmpty P, h0, map_zero]
  have h := algebraicIndependent_sumElim_of_valuation (k := k) Valued.v xu ?_
    (Empty.elim : Empty → F) hy
  · exact h.comp Sum.inl Sum.inl_injective
  · refine LinearIndependent.of_comp φ.toIntLinearMap ?_
    have h := hli.restrict_scalars (R := ℤ) (fun a b h => by simpa using h)
    convert h using 1
    funext i
    rfl

/-- **Each value of `Ω` is a value of `K̃`.** Let `F → Ω` keep the values, and let `K ⊆ Ω` be a subfield that contains the image of `x`. Let the values of `x_1, ..., x_m` be linearly independent over `ℚ`, and let no `m + 1` values of `F` be linearly independent over `ℚ`. If `y ∈ Ω` is not `0` and `v(y)^n = v(z)` for some `n > 0` and `z ∈ F`, then `y` has the value of an element of `Ω` that is algebraic over `K`. -/
theorem exists_mem_algebraicClosure_valuation_eq {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
    [IsAlgClosed Ω] [Algebra F Ω] (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    {m : ℕ} {x : Fin m → F} (hli : LinearIndependent ℚ fun i => logValue (x i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (K : Subfield Ω) (hxK : ∀ i, algebraMap F Ω (x i) ∈ K) {y : Ω} (hy : y ≠ 0) {n : ℕ}
    (hn : 0 < n) {z : F} (hz : Valued.v y ^ n = Valued.v z) :
    ∃ c ∈ algebraicClosure K Ω, Valued.v c = Valued.v y := by
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hli.ne_zero i (by simp [h, logValue])
  have hvy : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact pow_ne_zero n hvy hz
  have hspan : logValue z ∈ Submodule.span ℚ (Set.range fun i => logValue (x i)) := by
    by_contra hns
    apply hrank (Fin.cons z x)
    convert linearIndependent_finCons.2 ⟨hli, hns⟩ using 1
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hspan
  choose e he using fun i => Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
  set D := ∏ j, (c j).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (c j).den_pos
  set N : Fin m → ℤ := fun i => (c i).num * e i with hNdef
  have hN : ∀ i, (D : ℚ) * c i = (N i : ℚ) := fun i => by
    rw [he i]
    simp only [hNdef]
    push_cast
    rw [← Rat.mul_den_eq_num (c i)]
    ring
  have hlog : (D : ℝ) * logValue z = ∑ i, (N i : ℝ) * logValue (x i) := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast hN i
  have hpos : ∀ w : F, w ≠ 0 → (0 : ℝ) < ((Valued.v w : ℝ≥0) : ℝ) := fun w hw =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hw))
  have hreal : ((Valued.v z : ℝ≥0) : ℝ) ^ D = ∏ i, ((Valued.v (x i) : ℝ≥0) : ℝ) ^ N i := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos (hpos z hz0) D))
      (Set.mem_Ioi.2 (Finset.prod_pos fun i _ => zpow_pos (hpos _ (hx0 i)) _)) ?_
    rw [Real.log_pow, Real.log_prod (fun i _ => (zpow_pos (hpos _ (hx0 i)) _).ne')]
    simp only [Real.log_zpow]
    exact hlog
  have hnn : Valued.v z ^ D = ∏ i, Valued.v (x i) ^ N i := by
    apply NNReal.coe_injective
    push_cast
    exact hreal
  set w : Ω := ∏ i, algebraMap F Ω (x i) ^ N i with hw
  have hwK : w ∈ K := prod_mem fun i _ => zpow_mem (hxK i) _
  have hnD : 0 < n * D := Nat.mul_pos hn hDpos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq w hnD
  refine ⟨r, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow hnD ?_), ?_⟩
  · rw [hr]
    exact isIntegral_algebraMap (x := (⟨w, hwK⟩ : K))
  · have h1 : Valued.v r ^ (n * D) = Valued.v y ^ (n * D) := by
      rw [← map_pow, hr, hw, map_prod, pow_mul, hz, hnn]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀, hv]
    exact (pow_left_inj₀ (by positivity) (by positivity) hnD.ne').1 h1

end Values

/-! ### Theorem 7.3.12 -/

section HRFamily

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (Ω : Type*) [Field Ω]
  [Valued Ω ℝ≥0] [Algebra F Ω] (p : ℕ) [DecidableEq F]

/-- **The coordinates of HR(`F`) for `x`** (the conclusion of Theorem 7.3.4 and of the second part of Theorem 7.3.12, Volume 9 of the handbook, which are Theorems 6.6.3 and 6.8.3). For each `t ∉ x` with `(x, t)` a `p`-basis of `F` over `k` and each `a` with `F = k(x, t, a)`, there is a finite set `Λ ⊆ k` such that for each `λ ∉ Λ` the element `t' = a + λ t` has these properties: `(x, t')` is a `p`-basis of `F`, `F | k(x, t')` is separable, `k(x, t')` is dense in `F`, and `F` lies in the henselization `k(x, t')^h` in `Ω`. -/
def IsHRFamily {m : ℕ} (x : Fin m → F) : Prop :=
  ∀ t a : F, t ∉ Finset.univ.image x → IsPBasis k p (insert t (Finset.univ.image x)) →
    IntermediateField.adjoin k (insert a (insert t ((Finset.univ.image x : Finset F) : Set F))) = ⊤ →
    ∃ Λ : Set k, Λ.Finite ∧ ∀ l : k, l ∉ Λ →
      IsPBasis k p (insert (a + algebraMap k F l * t) (Finset.univ.image x)) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k
        ((insert (a + algebraMap k F l * t) (Finset.univ.image x) : Finset F) : Set F)) F ∧
      (∀ y : F, IsApprox (Valued.v : Valuation Ω ℝ≥0)
        (imageField (Ω := Ω) (IntermediateField.adjoin k
          ((insert (a + algebraMap k F l * t) (Finset.univ.image x) : Finset F) : Set F)) :
          Set Ω) (algebraMap F Ω y)) ∧
      ∀ y : F, algebraMap F Ω y ∈ henselizationOver (F := imageField (Ω := Ω)
        (IntermediateField.adjoin k
          ((insert (a + algebraMap k F l * t) (Finset.univ.image x) : Finset F) : Set F)))
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring

end HRFamily

section Main

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Valued F ℝ≥0]
  [(Valued.v : Valuation F ℝ≥0).IsNontrivial] {p : ℕ} [Fact p.Prime] [CharP F p] [DecidableEq F]
  {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

omit [DecidableEq F] [CompleteSpace Ω] [IsAlgClosed Ω] in
/-- If `F → Ω` keeps the values and the valuation of `F` is not trivial, then the valuation of `Ω` is not trivial. -/
theorem isNontrivial_of_valuation_eq (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y) :
    (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := by
  obtain ⟨a, ha0, ha1⟩ :=
    (Valuation.IsNontrivial.exists_val_nontrivial : ∃ a : F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
  exact ⟨⟨algebraMap F Ω a, by rw [hv]; exact ha0, by rw [hv]; exact ha1⟩⟩

/-- **The second part of Theorem 7.3.12** (Volume 9 of the handbook, which is Theorem 6.8.3, and Theorem 7.3.4, which is Theorem 6.6.3). Let `k` be perfect with the value `1`, and let `F → Ω` keep the values. If `F ⊆ C_x`, the closure of the algebraic closure of `k(x)` in `Ω`, then `x` gives the coordinates of HR(`F`). -/
theorem isHRFamily_of_forall_mem [Algebra.EssFiniteType k F] {m : ℕ}
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1) {x : Fin m → F}
    (hC : ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
      (algebraicClosure (imageField (Ω := Ω)
        (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω)) :
    IsHRFamily k Ω p x := by
  have := isNontrivial_of_valuation_eq hv
  have : Fact (IsSequentiallyComplete (Valued.v : Valuation Ω ℝ≥0)) :=
    ⟨isSequentiallyComplete_of_completeSpace⟩
  have hkΩ : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F Ω, hv]
    exact hk c hc
  intro t a ht hpb hgen
  exact exists_finite_forall_mem_henselizationOver Valued.v hkΩ ht hpb a hgen hC

/-- **`F ⊆ C_x` for a good family** (Volume 9 of the handbook, the first part of the proof of Theorem 7.3.12, which is Theorem 6.8.3). Let `(F, ν)` be in the Setting, and let `x ∈ F^m` have values that are linearly independent over `ℚ`, such that `x_1, ..., x_d` is a `p`-basis of `F̂`. Then `F ⊆ C_x`, the closure of the algebraic closure of `k(x)` in `Ω`. The proof applies Proposition 7.3.7 in `Ω`. -/
theorem forall_mem_fieldClosure_of_good_family [DecidableEq (UniformSpace.Completion F)] {m d : ℕ}
    (hdm : d ≤ m)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1)
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1)
    {x : Fin m → F} (hli : LinearIndependent ℚ fun i => logValue (x i))
    (hpbN : IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
      (Finset.univ.image fun i : Fin d => ((x (Fin.castLE hdm i) : F) : UniformSpace.Completion F))) :
    ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
      (algebraicClosure (imageField (Ω := Ω)
        (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω) := by
  classical
  have := isNontrivial_of_valuation_eq hv
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hf : IsUniformInducing (algebraMap F Ω) := isUniformInducing_of_valuation_eq _ hv
  set k' := (algebraMap k Ω).fieldRange with hk'
  set G := genField k' fun i => algebraMap F Ω (x i) with hG
  have hkG : k' ≤ G := fun z hz => Subfield.subset_closure (Or.inl hz)
  have hxG : ∀ i, algebraMap F Ω (x i) ∈ G := fun i =>
    Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have hkF : k' ≤ (algebraMap F Ω).fieldRange := by
    intro z hz
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hz
    exact RingHom.mem_fieldRange.2 ⟨algebraMap k F c, (IsScalarTower.algebraMap_apply k F Ω c).symm⟩
  have hfg' : ∃ T : Finset Ω, Subfield.closure ((k' : Set Ω) ∪ T) = (algebraMap F Ω).fieldRange := by
    obtain ⟨T, hT⟩ := hfg
    refine ⟨T.image (algebraMap F Ω), ?_⟩
    rw [Finset.coe_image, ← imageField_adjoin (k := k) (Ω := Ω) (T : Set F), hT]
    show (⊤ : IntermediateField k F).toSubfield.map (algebraMap F Ω) = _
    rw [IntermediateField.top_toSubfield, RingHom.fieldRange_eq_map]
  have htr : ∀ u ∈ (algebraMap F Ω).fieldRange, ¬ IsIntegral G u →
      ∀ y ∈ (algebraMap F Ω).fieldRange, IsIntegral (Subfield.closure (insert u (G : Set Ω))) y := by
    intro u hu hnu y hy
    obtain ⟨u, rfl⟩ := RingHom.mem_fieldRange.1 hu
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact isIntegral_closure_insert htrdeg (algebraicIndependent_of_linearIndependent hk hli) hnu y
  have hFv : ∃ y ∈ (algebraMap F Ω).fieldRange, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1 := by
    obtain ⟨a, ha0, ha1⟩ :=
      (Valuation.IsNontrivial.exists_val_nontrivial : ∃ a : F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    exact ⟨algebraMap F Ω a, RingHom.mem_fieldRange.2 ⟨a, rfl⟩, by rw [hv]; exact ha0,
      by rw [hv]; exact ha1⟩
  have hval : ∀ y : Ω, y ≠ 0 → ∃ c ∈ algebraicClosure G Ω, Valued.v c = Valued.v y := by
    intro y hy
    obtain ⟨n, hn, z, hz⟩ := hΩval y hy
    exact exists_mem_algebraicClosure_valuation_eq hv hli hrank G hxG hy hn hz
  have hres : ∀ y : Ω, Valued.v y = 1 →
      ∃ c ∈ algebraicClosure G Ω, Valued.v (y - c) < 1 := by
    intro y hy
    obtain ⟨c, hc⟩ := hΩres y hy
    refine ⟨algebraMap k Ω c, mem_algebraicClosure_iff'.2 ?_, hc⟩
    exact isIntegral_algebraMap
      (x := (⟨algebraMap k Ω c, hkG (RingHom.mem_fieldRange.2 ⟨c, rfl⟩)⟩ : G))
  have hB := isPBasisIn_topologicalClosure (algebraMap F Ω) hf hpbN
  have hBx : (((Finset.univ.image fun i : Fin d =>
      ((x (Fin.castLE hdm i) : F) : UniformSpace.Completion F)).image
        (completionHom (algebraMap F Ω) hf) : Finset Ω) : Set Ω) ⊆
      Set.range fun i => algebraMap F Ω (x i) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨Fin.castLE hdm i, (completionHom_coe _ hf _).symm⟩
  have hcl := T3PBasisClosure.topologicalClosure_subset_closure_algClosure
    (fun i => algebraMap F Ω (x i)) hkF (fun i => RingHom.mem_fieldRange.2 ⟨x i, rfl⟩) hfg' htr
    hFv hval hres hBx hB
  intro y
  rw [mem_fieldClosure_algebraicClosure_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    imageField_adjoin_eq_genField]
  exact hcl ((algebraMap F Ω).fieldRange.le_topologicalClosure (RingHom.mem_fieldRange.2 ⟨y, rfl⟩))

/-- **Theorem 7.3.12, the good `x`** (Volume 9 of the handbook, which is Theorem 6.8.3). Let `(F, ν)` be in the Setting, with `[F : F^p] = p ^ (m + 1)` and `[F̂ : F̂^p] = p ^ d` with `d ≤ m`. Then there are `x ∈ F^m` and `t ∈ F` such that the values of `x` are linearly independent over `ℚ`, `x_1, ..., x_m, t` are pairwise different and form a `p`-basis of `F`, and `F ⊆ C_x`, the closure of the algebraic closure of `k(x)` in `Ω`. -/
theorem exists_good_x {m d : ℕ} (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1) (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1) :
    ∃ x : Fin m → F, ∃ t : F, LinearIndependent ℚ (fun i => logValue (x i)) ∧
      Function.Injective x ∧ t ∉ Finset.univ.image x ∧
      IsPBasis (⊥ : Subfield F) p (insert t (Finset.univ.image x)) ∧
      ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
        (algebraicClosure (imageField (Ω := Ω)
          (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω) := by
  classical
  obtain ⟨x, t, hli, hinj, ht, hpb, hpbN⟩ := exists_good_family hm hd hdm hrk
  exact ⟨x, t, hli, hinj, ht, hpb, forall_mem_fieldClosure_of_good_family hdm hv hk hfg htrdeg
    hrank hΩval hΩres hli hpbN⟩

/-- **Theorem 7.3.12** (Volume 9 of the handbook, which is Theorem 6.8.3, the case `d ≤ m`). Let `(F, ν)` be in the Setting: `k` is perfect and has the value `1`, `F` is finitely generated over `k` with `trdeg_k F ≤ m + 1`, the rational rank of `Γ_F` is `m`, `[F : F^p] = p ^ (m + 1)`, and `F` lies in a complete algebraically closed field `Ω` with the same values, with values in `ℚΓ_F` and residue field `k`. Let `[F̂ : F̂^p] = p ^ d` with `d ≤ m`. Then there is `x ∈ F^m` with values that are linearly independent over `ℚ`, such that `(x, t)` is a `p`-basis of `F` for some `t`, and `F ⊆ C_x`. For each `t` with `(x, t)` a `p`-basis of `F` and each `a` with `F = k(x, t, a)`, there is a finite set `Λ ⊆ k` such that for each `λ ∉ Λ` the element `t' = a + λ t` has these properties: `(x, t')` is a `p`-basis of `F`, `F | k(x, t')` is separable, `k(x, t')` is dense in `F`, and `F` lies in the henselization `k(x, t')^h` in `Ω` (`IsHRFamily`). So HR(`F`) holds. -/
theorem caseDAtMostM [Algebra.EssFiniteType k F] {m d : ℕ}
    (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1) (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1) :
    ∃ x : Fin m → F, LinearIndependent ℚ (fun i => logValue (x i)) ∧ Function.Injective x ∧
      (∃ t : F, t ∉ Finset.univ.image x ∧ IsPBasis k p (insert t (Finset.univ.image x))) ∧
      (∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
        (algebraicClosure (imageField (Ω := Ω)
          (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω)) ∧
      IsHRFamily k Ω p x := by
  obtain ⟨x, t, hli, hinj, ht, hpb, hC⟩ :=
    exists_good_x hv hk hfg htrdeg hm hd hdm hrk hrank hΩval hΩres
  exact ⟨x, hli, hinj, ⟨t, ht, (isPBasis_iff_bot hkp _).2 hpb⟩, hC,
    isHRFamily_of_forall_mem hv hk hC⟩

end Main

end T3CaseDAtMostM

end Singularity
