/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Charts.HahnModel
import Singularity.Charts.RadiusPos
import Singularity.Charts.Proof.MoveLift
import Singularity.Charts.Proof.MovePoint

/-!
# Points with coefficients in a flat of finite rank

Fix an intermediate field `κ₀` of `κ / k` and the algebraic matroid of `κ` over `κ₀`. Fact 3 of
the move system (`GradedMoveFixingFlat κ₀`, proved in item Θ2d) says that a Hahn series `b` whose
coefficients leave a flat `A` first at the index `γ` can be moved by a graded-trivial automorphism
fixing every series with coefficients in `A` to any series that agrees with `b` up to `γ`. This file
draws two consequences, used for the rank bound of item Θ2d and for the field `bound` of the move
system of item Θ2e.

* `Singularity.Charts.GradedMoveFixingFlat`: Fact 3, as a proposition, with the test case
  `gradedMoveFixingFlat_top`: over `κ₀ = κ` the only flat is `κ` and Fact 3 holds vacuously.
* `Singularity.Charts.coeff_mem_closure_of_isAlgebraic`: if the coefficients of a ring hom
  `Q : L →+* Ω` on `k` and on a set `s` lie in the closure of `S`, so do the coefficients of `Q f`
  for every `f` algebraic over `k[s]`. Otherwise the moves of Fact 3 give infinitely many distinct
  conjugates of `Q f`, all roots of one nonzero polynomial.
* `Singularity.Charts.exists_gradedTrivial_coeff_mem_closure_finite`: up to a graded-trivial
  automorphism, every coefficient of every value of a point of a finitely generated `L` that has the
  residues of `k` lies in the closure of a finite set. The near-identity extension moves the values
  on `k` to constants, and Fact 3 handles the finitely many generators one at a time.

* `Singularity.Charts.isRkFinite_residueField`: the residue field of such a point (item b7) has
  finite rank, since a graded-trivial automorphism keeps the residues of units.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal Polynomial Singularity.Dimension

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Fact 3 of the move system.** For a flat `A` of the algebraic matroid of `κ` over `κ₀`, a series
`b` whose coefficients lie in `A` below the index `γ` but not at `γ`, and a series `b'` with the
coefficients of `b` up to `γ`, some graded-trivial automorphism sends `b` to `b'` and fixes every
series with coefficients in `A`. Proved in item Θ2d from `exists_gradedTrivial_extend`. -/
def GradedMoveFixingFlat (κ₀ : IntermediateField k κ) : Prop :=
  ∀ A : Set κ, (AlgebraicIndependent.matroid κ₀ κ).IsFlat A →
  ∀ (b b' : HahnSeries ℝ κ) (γ : ℝ), b.coeff γ ∉ A → (∀ δ < γ, b.coeff δ ∈ A) →
    (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) →
    ∃ ρ ∈ gradedTrivial (κ := κ), ρ b = b' ∧
      ∀ c : HahnSeries ℝ κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c

/-- Over `κ₀ = κ` every element of `κ` is algebraic over `κ₀`, so the only flat is `κ` and Fact 3
holds vacuously. -/
theorem gradedMoveFixingFlat_top : GradedMoveFixingFlat (⊤ : IntermediateField k κ) := by
  intro A hA b b' γ hγ _ _
  refine absurd ?_ hγ
  rw [← hA.closure]
  refine (AlgebraicIndependent.matroid _ κ).closure_subset_closure (Set.empty_subset A) ?_
  rw [mem_closure_algebraicMatroid_iff]
  have hmem : b.coeff γ ∈ Algebra.adjoin (⊤ : IntermediateField k κ) (∅ : Set κ) := by
    rw [Algebra.adjoin_empty]
    exact Algebra.mem_bot.2 ⟨⟨b.coeff γ, IntermediateField.mem_top⟩, rfl⟩
  exact isAlgebraic_algebraMap (⟨b.coeff γ, hmem⟩ : Algebra.adjoin _ (∅ : Set κ))

variable {L : IntermediateField k (HahnSeries ℝ κ)} {κ₀ : IntermediateField k κ}

/-- The constants `k` have their coefficients in the closure of any set. -/
theorem coeff_algebraMap_mem_closure (S : Set κ) (c : k) (r : ℝ) :
    (algebraMap k (HahnSeries ℝ κ) c).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
  rw [← coe_closureField, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  split_ifs
  · rw [show algebraMap k κ c = algebraMap κ₀ κ (algebraMap k κ₀ c) from
      (IsScalarTower.algebraMap_apply k κ₀ κ c)]
    exact (closureField κ₀ S).algebraMap_mem _
  · exact zero_mem _

/-- **Algebraic coefficients.** Assume Fact 3 over `κ₀`. If the coefficients of `Q` on `k` and on `s`
lie in the closure of `S`, then so do the coefficients of `Q f` for every `f` algebraic over
`k[s]`. -/
theorem coeff_mem_closure_of_isAlgebraic (hfact3 : GradedMoveFixingFlat κ₀) {S : Set κ}
    {s : Set L} {f : L} (hf : IsAlgebraic (Algebra.adjoin k s) f) (Q : L →+* HahnSeries ℝ κ)
    (hk : ∀ c : k, ∀ r,
      (Q (algebraMap k L c)).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S)
    (hQ : ∀ t ∈ s, ∀ r, (Q t).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S) :
    ∀ r, (Q f).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
  classical
  set A := (AlgebraicIndependent.matroid κ₀ κ).closure S with hA
  by_contra hcon
  push Not at hcon
  have hne : {r | (Q f).coeff r ∉ A}.Nonempty := hcon
  have hsub : {r | (Q f).coeff r ∉ A} ⊆ (Q f).support := fun r hr h0 =>
    hr (by rw [h0, hA, ← coe_closureField]; exact zero_mem _)
  have hwf : Set.IsWF {r | (Q f).coeff r ∉ A} := (Q f).isWF_support.mono hsub
  set γ := hwf.min hne
  have hγ : (Q f).coeff γ ∉ A := hwf.min_mem hne
  have hlt : ∀ δ < γ, (Q f).coeff δ ∈ A := fun δ hδ => by
    by_contra h
    exact hwf.not_lt_min hne h hδ
  have key : ∀ n : ℕ, ∃ ρ ∈ gradedTrivial (κ := κ),
      ρ (Q f) = Q f + HahnSeries.single (γ + 1 + n) 1 ∧
        ∀ c : HahnSeries ℝ κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c := fun n =>
    hfact3 A (Matroid.isFlat_closure _) (Q f) _ γ hγ hlt fun δ hδ => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne, add_zero]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      intro h
      linarith
  choose ρ _ hρf hρA using key
  have hagree : ∀ n (x : L), x ∈ Algebra.adjoin k s → ρ n (Q x) = Q x := fun n x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem t ht => exact hρA n _ (hQ t ht)
    | algebraMap c => exact hρA n _ (hk c)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨p, hp0, hpf⟩ := hf
  set φ : Algebra.adjoin k s →+* HahnSeries ℝ κ := Q.comp (algebraMap (Algebra.adjoin k s) L)
  have hφ : Function.Injective φ := Q.injective.comp Subtype.val_injective
  have hq0 : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 hp0
  have hroot : ∀ n : ℕ, Q f + HahnSeries.single (γ + 1 + n) 1 ∈ (p.map φ).roots.toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← hρf n]
    have hcomp : ((ρ n : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ).toRingHom.comp Q).comp
        (algebraMap (Algebra.adjoin k s) L) = φ := by
      exact RingHom.ext fun x => hagree n x x.2
    have h := Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin k s) L)
      ((ρ n : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ).toRingHom.comp Q) f
    rw [hcomp, ← Polynomial.aeval_def, hpf, map_zero] at h
    exact h.symm
  have hinj : Function.Injective fun n : ℕ => Q f + HahnSeries.single (γ + 1 + n) (1 : κ) := by
    intro n m hnm
    have h := congrArg (fun x => HahnSeries.coeff x (γ + 1 + n)) (add_left_cancel hnm)
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single] at h
    split_ifs at h with h'
    · have h'' : (n : ℝ) = m := add_left_cancel h'
      exact_mod_cast h''
    · exact absurd h one_ne_zero
  exact Set.infinite_range_of_injective hinj ((p.map φ).roots.toFinset.finite_toSet.subset
    (Set.range_subset_iff.2 hroot))

/-- One step of the induction: a graded-trivial move fixing every series with coefficients in the
closure of `S` puts the coefficients of `Q x` in the closure of a finite set containing `S`. -/
theorem exists_gradedTrivial_coeff_mem_closure_insert (hfact3 : GradedMoveFixingFlat κ₀)
    (S : Finset κ) (b : HahnSeries ℝ κ) :
    ∃ ρ ∈ gradedTrivial (κ := κ), ∃ S' : Finset κ, S ⊆ S' ∧
      (∀ c : HahnSeries ℝ κ,
        (∀ δ, c.coeff δ ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S) → ρ c = c) ∧
      ∀ r, (ρ b).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S' := by
  classical
  set A := (AlgebraicIndependent.matroid κ₀ κ).closure (S : Set κ) with hA
  by_cases hall : ∀ r, b.coeff r ∈ A
  · exact ⟨1, one_mem _, S, subset_rfl, fun c _ => rfl, hall⟩
  push Not at hall
  have hsub : {r | b.coeff r ∉ A} ⊆ b.support := fun r hr h0 =>
    hr (by rw [h0, hA, ← coe_closureField]; exact zero_mem _)
  have hwf : Set.IsWF {r | b.coeff r ∉ A} := b.isWF_support.mono hsub
  set γ := hwf.min hall
  have hγ : b.coeff γ ∉ A := hwf.min_mem hall
  have hlt : ∀ δ < γ, b.coeff δ ∈ A := fun δ hδ => by
    by_contra h
    exact hwf.not_lt_min hall h hδ
  let b' : HahnSeries ℝ κ :=
    { coeff := fun δ => if δ ≤ γ then b.coeff δ else 0
      isPWO_support' := b.isPWO_support.mono fun δ hδ => by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hδ
        exact hδ.2 }
  obtain ⟨ρ, hρ, hρb, hρA⟩ := hfact3 A (Matroid.isFlat_closure _) b b' γ hγ hlt fun δ hδ => by
    simp [b', hδ]
  refine ⟨ρ, hρ, insert (b.coeff γ) S, Finset.subset_insert _ _, hρA, fun r => ?_⟩
  have hmono : A ⊆ (AlgebraicIndependent.matroid κ₀ κ).closure ↑(insert (b.coeff γ) S) :=
    (AlgebraicIndependent.matroid κ₀ κ).closure_subset_closure (by simp)
  rw [hρb]
  change (if r ≤ γ then b.coeff r else 0) ∈ _
  split_ifs with hr
  · rcases hr.lt_or_eq with hr | rfl
    · exact hmono (hlt r hr)
    · exact (AlgebraicIndependent.matroid κ₀ κ).subset_closure _ (Set.subset_univ _) (by simp)
  · rw [← coe_closureField]
    exact zero_mem _

/-- **Flat-support input.** Assume Fact 3 over `κ₀`. For a point `P` of a finitely generated `L`
with the residues of `k`, some graded-trivial automorphism `ρ` puts every coefficient of every
value of `P` in the closure of a finite set, and sends the values of `P` on `k` to the constants. -/
theorem exists_gradedTrivial_coeff_mem_closure_finite {p : ℕ} [Fact p.Prime] [CharP κ p]
    [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) (hL : L.FG) (hfact3 : GradedMoveFixingFlat κ₀)
    (P : IsoPoint L) (hP : ∀ c : k, residue (P.1 (algebraMap k L c)) = algebraMap k κ c) :
    ∃ ρ ∈ gradedTrivial (κ := κ), ∃ S : Finset κ,
      (∀ c : k, ρ (P.1 (algebraMap k L c)) = algebraMap k (HahnSeries ℝ κ) c) ∧
      ∀ f : L, ∀ r, (ρ (P.1 f)).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
  classical
  -- The values on `k`: the near-identity extension moves them to the constants.
  obtain ⟨g₀, hg₀, hg₀k⟩ := exists_gradedTrivial_comp_eq (k := k) h0
    (P.1.comp (algebraMap k L)) (algebraMap k (HahnSeries ℝ κ)) fun c hc => by
      have h1 : absVal (P.1 (algebraMap k L c)) = 1 := by
        rw [P.2]
        change absVal (algebraMap k (HahnSeries ℝ κ) c) = 1
        rw [HahnSeries.algebraMap_apply,
          absVal_C (((algebraMap k κ).injective.ne_iff' (map_zero _)).2 hc)]
      have hle : absVal (algebraMap k (HahnSeries ℝ κ) c - P.1 (algebraMap k L c)) ≤ 1 := by
        refine (absVal.map_sub _ _).trans (max_le ?_ h1.le)
        rw [HahnSeries.algebraMap_apply]
        exact absVal_C_le_one _
      rw [RingHom.comp_apply, h1, ← residue_eq_zero_iff hle, residue, HahnSeries.coeff_sub,
        HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
      exact sub_eq_zero.2 (hP c).symm
  set Q₀ : L →+* HahnSeries ℝ κ := (g₀ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ).toRingHom.comp P.1
  have hQ₀k : ∀ c : k, Q₀ (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c := hg₀k
  -- The generators, one at a time.
  obtain ⟨t, ht⟩ := hL
  have hind : ∀ T : Finset L, ∃ ρ ∈ gradedTrivial (κ := κ), ∃ S : Finset κ,
      (∀ c : k, ρ (Q₀ (algebraMap k L c)) = Q₀ (algebraMap k L c)) ∧
      (∀ c : k, ∀ r, (ρ (Q₀ (algebraMap k L c))).coeff r ∈
        (AlgebraicIndependent.matroid κ₀ κ).closure S) ∧
      ∀ x ∈ T, ∀ r, (ρ (Q₀ x)).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, one_mem _, ∅, fun c => rfl, fun c r => ?_, by simp⟩
      change (Q₀ (algebraMap k L c)).coeff r ∈ _
      rw [hQ₀k]
      exact coeff_algebraMap_mem_closure _ c r
    | insert x T _ ih =>
      obtain ⟨ρ, hρ, S, hk, hSk, hST⟩ := ih
      obtain ⟨ρ', hρ', S', hSS', hρ'A, hρ'x⟩ :=
        exists_gradedTrivial_coeff_mem_closure_insert hfact3 S (ρ (Q₀ x))
      have hmono : (AlgebraicIndependent.matroid κ₀ κ).closure (S : Set κ) ⊆
          (AlgebraicIndependent.matroid κ₀ κ).closure S' :=
        (AlgebraicIndependent.matroid κ₀ κ).closure_subset_closure (by exact_mod_cast hSS')
      refine ⟨ρ' * ρ, mul_mem hρ' hρ, S', fun c => ?_, fun c r => ?_, fun y hy r => ?_⟩
      · rw [RingAut.mul_apply, hk c]
        refine hρ'A _ ?_
        rw [← hk c]
        exact hSk c
      · rw [RingAut.mul_apply, hρ'A _ (hSk c)]
        exact hmono (hSk c r)
      · rw [RingAut.mul_apply]
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hρ'x r
        · rw [hρ'A _ (hST y hy)]
          exact hmono (hST y hy r)
  obtain ⟨ρ, hρ, S, hk, hSk, hST⟩ := hind (t.subtype (· ∈ L) : Finset L)
  refine ⟨ρ * g₀, mul_mem hρ hg₀, S, fun c => ?_, ?_⟩
  · change ρ (Q₀ (algebraMap k L c)) = _
    rw [hk c, hQ₀k]
  set Q : L →+* HahnSeries ℝ κ := (ρ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ).toRingHom.comp Q₀
  have hQk : ∀ c : k, ∀ r, (Q (algebraMap k L c)).coeff r ∈
      (AlgebraicIndependent.matroid κ₀ κ).closure S := hSk
  -- Sums, products and inverses of good elements are algebraic over them, hence good.
  have hG2 : ∀ a b : L, (∀ r, (Q a).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S) →
      (∀ r, (Q b).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S) →
      ∀ f ∈ Algebra.adjoin k ({a, b} : Set L),
        ∀ r, (Q f).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
    intro a b ha hb f hf
    refine coeff_mem_closure_of_isAlgebraic hfact3 (s := {a, b}) (f := f) ?_ Q hQk ?_
    · exact isAlgebraic_algebraMap (⟨f, hf⟩ : Algebra.adjoin k ({a, b} : Set L))
    · rintro u (rfl | rfl)
      exacts [ha, hb]
  have hGinv : ∀ a : L, (∀ r, (Q a).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S) →
      ∀ r, (Q a⁻¹).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
    intro a ha
    refine coeff_mem_closure_of_isAlgebraic hfact3 (s := {a}) (f := a⁻¹) ?_ Q hQk ?_
    · by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact isAlgebraic_zero
      let a' : Algebra.adjoin k ({a} : Set L) := ⟨a, Algebra.subset_adjoin rfl⟩
      refine ⟨C a' * X - C 1, fun h => ?_, ?_⟩
      · have h1 : a' = 0 := by
          simpa [Polynomial.coeff_one] using congrArg (fun q => coeff q 1) h
        exact ha0 (congrArg Subtype.val h1)
      · simp only [map_sub, map_mul, aeval_C, aeval_X, map_one]
        change a * a⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ ha0, sub_self]
    · rintro u rfl
      exact ha
  -- Every element of `L` is built from the generators by field operations.
  have hgood : ∀ x (hx : x ∈ IntermediateField.adjoin k (t : Set (HahnSeries ℝ κ))),
      ∀ r, (Q ⟨x, ht ▸ hx⟩).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      exact hST ⟨x, ht ▸ IntermediateField.subset_adjoin k _ hx⟩ (Finset.mem_subtype.2 hx)
    | algebraMap c => exact hQk c
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, ht ▸ add_mem hx hy⟩ : L) = ⟨x, ht ▸ hx⟩ + ⟨y, ht ▸ hy⟩ :=
        Subtype.ext (by rw [IntermediateField.coe_add])
      rw [e]
      exact hG2 _ _ ihx ihy _ (add_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, ht ▸ mul_mem hx hy⟩ : L) = ⟨x, ht ▸ hx⟩ * ⟨y, ht ▸ hy⟩ :=
        Subtype.ext (by rw [IntermediateField.coe_mul])
      rw [e]
      exact hG2 _ _ ihx ihy _ (mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
    | inv x hx ihx =>
      have e : (⟨x⁻¹, ht ▸ inv_mem hx⟩ : L) = (⟨x, ht ▸ hx⟩ : L)⁻¹ :=
        Subtype.ext (by rw [IntermediateField.coe_inv])
      rw [e]
      exact hGinv _ ihx
  intro f r
  rw [RingAut.mul_apply]
  exact hgood f (ht ▸ f.2) r

/-- **The residue field of a point has finite rank.** Under the hypotheses of
`exists_gradedTrivial_coeff_mem_closure_finite`, the residue field of `P` has finite rank in the
algebraic matroid of `κ` over `κ₀`. A graded-trivial automorphism `ρ` keeps the residue of a value
of absolute value `1`, and the residue of the moved value is its coefficient of `t^0`, which lies in
the closure of a finite set. -/
theorem isRkFinite_residueField {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (hL : L.FG) (hfact3 : GradedMoveFixingFlat κ₀)
    (P : IsoPoint L) (hP : ∀ c : k, residue (P.1 (algebraMap k L c)) = algebraMap k κ c) :
    (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite (pointResidueField L P : Set κ) := by
  obtain ⟨ρ, hρ, S, -, hS⟩ := exists_gradedTrivial_coeff_mem_closure_finite h0 hL hfact3 P hP
  have hle : pointResidueField L P ≤ (closureField κ₀ (S : Set κ)).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨f, hf1, rfl⟩
    have hne : P.1 f ≠ 0 := fun h => by simp [h] at hf1
    have h1 := hρ (P.1 f) hne
    rw [hf1] at h1
    rw [← Monomialization.residue_eq_of_absVal_sub_lt_one h1]
    change (ρ (P.1 f)).coeff 0 ∈ (closureField κ₀ (S : Set κ) : Set κ)
    rw [coe_closureField]
    exact hS f 0
  refine ((AlgebraicIndependent.matroid κ₀ κ).isRkFinite_of_finite
    S.finite_toSet).closure.subset fun x hx => ?_
  rw [← coe_closureField]
  exact hle hx

end

end Singularity.Charts
