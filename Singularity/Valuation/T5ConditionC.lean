/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClassO
import Singularity.Valuation.T4ClosureForm
import Singularity.Valuation.T1DominanceInputs
import Singularity.Valuation.T2ChartStep

/-!
# Coordinates, dense subfields and condition (C)

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the parts of Volume 9, Section 9.65 of the handbook that fit the Lean frame of Target T5: the algebraic core of Lemma 9.65.1, Step 0 of Theorem 9.65.3, Corollary 9.65.4 (the six forms of condition (C)), Corollary 9.65.7 (fields without (C)), Proposition 9.65.9, part 1, and Proposition 9.65.11, parts 1 and 2.

## The frame

Let `Ω` be a field over `F` with a valuation ring `W` such that `W ∩ F = V`. In the class (O) of `Singularity.T5ClassO.IsClassO`, the field `Ω` is algebraically closed and algebraic over `F`, and `V` has rank one. The handbook takes the completion `F̂`. Here the closure `M` of `F` in `Ω` (`Singularity.T4ClosureForm.closureField`) takes the place of `F̂`. The field `F` lies in the closure of a field `E ⊆ Ω` if each element of `F` is a limit of elements of `E` (`IsDenseIn`). Coordinates of `F` are elements `y_1, ..., y_m` of `M` whose values form a basis of the value group of `F` (`IsCoordinates`).

The six forms of (C) of Corollary 9.65.4 are these:

* (i) `HasSmallDenseFieldIn`: a field `E' ⊆ M`, finitely generated over `k`, with `trdeg_k E' ≤ m + 1` and `F` in the closure of `E'`.
* (ii) `HasConditionCForCoordinates`: coordinates `y` and `t ∈ M` with `F` in the closure of `k(y, t)`.
* (iii) `ConditionC`: condition (C), in the closure form `Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`.
* (iv) `HasDenseSimpleExtension`: some `z ∈ F` with `K₀(z)` dense in `F`.
* (v) `HasSmallDenseSubfield`: a dense subfield of `F`, finitely generated over `k`, with transcendence degree at most `m + 1`.
* (vi) `HasConditionCForIndependent`: `x'_1, ..., x'_{m'}` in `M` with values that are linearly independent over `ℚ`, and `t ∈ M`, with `F` in the closure of `k(x', t)`.

In (v) the handbook does not ask for finite generation, because a subfield of a function field is finitely generated. Mathlib does not have this fact, so (v) asks for it.

## What is proved

* Lemma 9.65.1, the algebraic part: the kernel of a derivation is a subfield (`kerSubfield`), a derivation in characteristic `p` vanishes on `p`-th powers (`derivation_pow_char`), the elements `ζ` with `D_j ζ_i = δ_ij` are `p`-independent (`not_mem_closure_of_derivation`), and the matrix `(D_j b_i)` of a generating family `b` is invertible (`det_ne_zero_of_closure_eq_top`). The continuity of the derivations and the completeness of `Ω` are not in this file.
* Theorem 9.65.3, Step 0: coordinates are algebraically independent over `k` (`algebraicIndependent_of_isCoordinates`).
* Corollary 9.65.4: the implications (iii) ⇒ (iv) ⇒ (v) ⇒ (i), (iv) ⇒ (iii), (iii) ⇒ (ii) ⇒ (vi) ⇒ (i). The step (vi) ⇒ (i) uses `m' ≤ m` (Lemma 9.62.3, part 1, `le_of_isValueIndependent`). With the named statements below, the six forms are equivalent (`conditionC_tfae`).
* Corollary 9.65.7: on the class (O), no `z ∈ F` has `K₀(z)` dense in `F` (`not_hasDenseSimpleExtension_of_isClassO`). With the named statements, parts 1 to 4 (`not_forms_of_not_conditionC`, `trdeg_eq_of_denseSubfield`, `isClassO_no_small_dense`).
* Proposition 9.65.9, part 1: `x_i` does not lie in the closure of `k(x_j : j ≠ i)(t_1, t_2)` (`not_forall_lt_of_not_conditionC`), with the named statements.
* Proposition 9.65.11, part 1, the density: a field `E'` of the henselization class is dense in `F` (`denseSubfield_of_mem_henselization`). Part 2, with the named statements: `E'` lies in the closure of no small field (`not_le_closure_of_mem_henselization`).

## The named statements

Two steps of Corollary 9.65.4 are named statements. They are definitions of propositions, not axioms.

* `CoordinatesGiveConditionC` is Theorem 9.65.3, part 3, the step (ii) ⇒ (iii). The handbook proves it with the étale exchange in several variables (Theorem 9.65.2), a Newton iteration in the completion, and with Corollary 9.10.10, part 1, which rests on Theorem 4.1.2, part 1 ([Kuh10]). The completions with the Newton contraction are a large analytic tool that the library does not have.
* `SmallDenseFieldGivesCoordinates` is the step (i) ⇒ (ii). It is quoted literature: Theorem 4.1.2, part 1, of the handbook ([Kuh10], the henselian rationality), with Proposition 3.55.7, part 2.

The file does not use `AlgebraicTypeTermination`, `AlgebraicTypeTerminationCellFour` or `SecondLevelExchange`.

## What is not proved

* Theorem 9.65.2 (the étale exchange in several variables) and Theorem 9.65.3, parts 1 and 2. They need analytically bounded systems and their completions.
* Corollary 9.65.7, parts 5 and 6, Remark 9.65.12 and Proposition 9.65.11, parts 3 to 6. They need the tools of Proposition 9.62.6 and of Section 9.72.

## References

* Volume 9, Section 9.65 of the handbook.
* Volume 9, Sections 3.57, 9.10 and 9.62 of the handbook.
-/

open IntermediateField Singularity.T1DescentAssembly

universe u

namespace Singularity

namespace T5ConditionC

open T4ClosureForm T5ClassO

/-! ### Part A: derivations and `p`-bases -/

section Derivations

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The kernel of a derivation** (Volume 9, proof of Lemma 9.65.1, part 2, of the handbook). The elements `a` with `D a = 0` form a subfield. -/
def kerSubfield (D : Derivation k K K) : Subfield K where
  carrier := {a | D a = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem mem_kerSubfield {D : Derivation k K K} {a : K} : a ∈ kerSubfield D ↔ D a = 0 :=
  Iff.rfl

/-- **A derivation vanishes on `p`-th powers** (Volume 9, Lemma 9.65.1, part 1, of the handbook). In characteristic `p`, `D(y ^ p) = p y ^ (p - 1) D y = 0`. -/
theorem derivation_pow_char (p : ℕ) [CharP K p] (D : Derivation k K K) (y : K) :
    D (y ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- **The dual elements are independent** (Volume 9, Lemma 9.65.1, part 2, of the handbook, the `p`-independence). Let `D_j ζ_i = 1` if `i = j` and `0` otherwise, and let each `D_j` vanish on `P`. Then `ζ_j` does not lie in the field that `P` and the `ζ_i` with `i ≠ j` generate. The kernel of `D_j` is a field that contains `P` and the `ζ_i` with `i ≠ j`, and it does not contain `ζ_j`. -/
theorem not_mem_closure_of_derivation {ι : Type*} [DecidableEq ι] (D : ι → Derivation k K K) (ζ : ι → K)
    (hζ : ∀ i j, D j (ζ i) = if i = j then 1 else 0) {P : Set K}
    (hP : ∀ j, ∀ a ∈ P, D j a = 0) (j : ι) :
    ζ j ∉ Subfield.closure (P ∪ ζ '' {i | i ≠ j}) := by
  intro h
  have hle : Subfield.closure (P ∪ ζ '' {i | i ≠ j}) ≤ kerSubfield (D j) := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨i, hi, rfl⟩)
    · exact mem_kerSubfield.2 (hP j a ha)
    · refine mem_kerSubfield.2 ?_
      rw [hζ, ite_eq_right_iff]
      exact fun h' => absurd h' hi
  have h1 : D j (ζ j) = 0 := mem_kerSubfield.1 (hle h)
  rw [hζ] at h1
  simp at h1

/-- **The `p`-independence of the dual elements** (Volume 9, Lemma 9.65.1, part 2, of the handbook). In characteristic `p`, let `D_j ζ_i = 1` if `i = j` and `0` otherwise. Then `ζ_j ∉ K^p(ζ_i : i ≠ j)`. -/
theorem not_mem_closure_pow_of_derivation (p : ℕ) [CharP K p] {ι : Type*} [DecidableEq ι]
    (D : ι → Derivation k K K) (ζ : ι → K) (hζ : ∀ i j, D j (ζ i) = if i = j then 1 else 0)
    (j : ι) : ζ j ∉ Subfield.closure (Set.range (fun y : K => y ^ p) ∪ ζ '' {i | i ≠ j}) :=
  not_mem_closure_of_derivation D ζ hζ (fun j' _ ha => by
    obtain ⟨y, rfl⟩ := ha
    exact derivation_pow_char p (D j') y) j

/-- **The Jacobian matrix of a generating family is invertible** (Volume 9, Lemma 9.65.1, part 3, of the handbook). Let `D_j ζ_i = 1` if `i = j` and `0` otherwise, let each `D_j` vanish on `P`, and let `P` and `b` generate `K`. Then the matrix `J = (D_j b_i)` has a determinant that is not zero. Let `J c = 0`. The derivation `D = Σ c_j D_j` vanishes on `P` and on each `b_i`, so it vanishes on `K`, and `c_j = D ζ_j = 0`. -/
theorem det_ne_zero_of_closure_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → Derivation k K K) (ζ : ι → K) (hζ : ∀ i j, D j (ζ i) = if i = j then 1 else 0)
    {P : Set K} (hP : ∀ j, ∀ a ∈ P, D j a = 0) (b : ι → K)
    (hb : Subfield.closure (P ∪ Set.range b) = ⊤) :
    (Matrix.of fun i j => D j (b i)).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hD : ∀ a, (∑ j, c j • D j) a = ∑ j, c j * D j a := by
    intro a
    have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := K) (M := K))
      (fun j => c j • D j) Finset.univ) a
    simp [smul_eq_mul]
  have hle : Subfield.closure (P ∪ Set.range b) ≤ kerSubfield (∑ j, c j • D j) := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨i, rfl⟩)
    · refine mem_kerSubfield.2 ?_
      rw [hD]
      exact Finset.sum_eq_zero fun j _ => by rw [hP j a ha, mul_zero]
    · refine mem_kerSubfield.2 ?_
      rw [hD]
      have h := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  apply hc0
  funext j
  have hj : ζ j ∈ Subfield.closure (P ∪ Set.range b) := by
    rw [hb]
    exact Subfield.mem_top _
  have h := mem_kerSubfield.1 (hle hj)
  rw [hD] at h
  simpa [hζ] using h

end Derivations

/-! ### Transcendence degrees of generated fields -/

section Trdeg

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A field generated by `n` elements has transcendence degree at most `n`.** -/
theorem trdeg_adjoin_le (S : Finset K) :
    Algebra.trdeg k (adjoin k (S : Set K)) ≤ S.card := by
  set E := adjoin k (S : Set K)
  set s : Set E := Subtype.val ⁻¹' (S : Set K)
  have hs : ∀ a : E, a ∈ adjoin k s := by
    intro a
    have hS : E.val '' s = (S : Set K) := by
      ext b
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact hc
      · intro hb
        exact ⟨⟨b, subset_adjoin k _ hb⟩, hb, rfl⟩
    have h : (a : K) ∈ (adjoin k s).map E.val := by
      rw [adjoin_map, hS]
      exact a.2
    obtain ⟨c, hc, hca⟩ := h
    have hca' : c = a := Subtype.ext hca
    rwa [hca'] at hc
  have : Algebra.IsAlgebraic (adjoin k s) E :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a, hs a⟩ : adjoin k s)⟩
  have halg := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k s).trans ?_
  calc Cardinal.mk s ≤ Cardinal.mk (S : Set K) :=
        Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective
    _ = S.card := by simp

/-- **A field generated by a finite family has transcendence degree at most its size.** -/
theorem trdeg_adjoin_range_le {ι : Type*} [Fintype ι] (f : ι → K) :
    Algebra.trdeg k (adjoin k (Set.range f)) ≤ Fintype.card ι := by
  classical
  have h := trdeg_adjoin_le (k := k) (Finset.univ.image f)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  refine h.trans ?_
  exact_mod_cast Finset.card_image_le.trans (by simp)

omit [Field K] in
/-- The range of `Option.elim t f` is `insert t (range f)`. -/
theorem range_option_elim {ι : Type*} (t : K) (f : ι → K) :
    Set.range (fun o : Option ι => o.elim t f) = insert t (Set.range f) := by
  ext a
  constructor
  · rintro ⟨(_ | i), rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

/-- **The field `k(f, t)` has transcendence degree at most `n + 1`.** -/
theorem trdeg_adjoin_insert_le {ι : Type*} [Fintype ι] (t : K) (f : ι → K) :
    Algebra.trdeg k (adjoin k (insert t (Set.range f))) ≤ (Fintype.card ι + 1 : ℕ) := by
  rw [← range_option_elim]
  refine (trdeg_adjoin_range_le _).trans ?_
  rw [Fintype.card_option]

/-- **The field `k(f, t, t')` has transcendence degree at most `n + 2`.** -/
theorem trdeg_adjoin_insert_insert_le {ι : Type*} [Fintype ι] (t' t : K) (f : ι → K) :
    Algebra.trdeg k (adjoin k (insert t' (insert t (Set.range f)))) ≤
      (Fintype.card ι + 2 : ℕ) := by
  rw [← range_option_elim t f, ← range_option_elim]
  refine (trdeg_adjoin_range_le _).trans ?_
  rw [Fintype.card_option, Fintype.card_option]

end Trdeg

/-! ### Part B: the forms of condition (C) -/

section Forms

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k F) in
/-- **The field `F` lies in the closure of `E`** (Volume 9, Definition 3.45.4 and Section 9.65, the setting, of the handbook). Each element of `F` is a limit in `Ω` of elements of `E ⊆ Ω`. -/
def IsDenseIn (W : ValuationSubring Ω) (E : IntermediateField k Ω) : Prop :=
  ∀ a : F, ∀ y : Ω, y ≠ 0 → ∃ c ∈ E, W.valuation (algebraMap F Ω a - c) < W.valuation y

variable (k F) in
/-- **Coordinates of `F`** (Volume 9, Section 9.65, the setting, of the handbook). The elements `y_1, ..., y_m` lie in the closure `M` of `F` in `Ω`, their values are linearly independent over `ℚ`, and each value of `F` is the value of a Laurent monomial in `y`. So the values of `y` form a basis of the value group of `F`. -/
def IsCoordinates (W : ValuationSubring Ω) {m : ℕ} (y : Fin m → Ω) : Prop :=
  (∀ i, y i ∈ closureField k F W) ∧ IsValueIndependent W y ∧
    ∀ a : F, a ≠ 0 → ∃ n : Fin m → ℤ,
      W.valuation (algebraMap F Ω a) = W.valuation (laurentMonomial y n)

variable (k F) in
/-- **The form (i) of condition (C)** (Volume 9, Corollary 9.65.4 of the handbook). There is a field `E' ⊆ M`, finitely generated over `k`, with `trdeg_k E' ≤ m + 1` and `F` in the closure of `E'`. -/
def HasSmallDenseFieldIn (W : ValuationSubring Ω) (m : ℕ) : Prop :=
  ∃ E : IntermediateField k Ω, E.FG ∧ E ≤ closureField k F W ∧
    Algebra.trdeg k E ≤ (m + 1 : ℕ) ∧ IsDenseIn k F W E

variable (k F) in
/-- **The form (ii) of condition (C)** (Volume 9, Corollary 9.65.4 of the handbook). There are coordinates `y` of `F` and `t ∈ M` with `F` in the closure of `k(y, t)`. -/
def HasConditionCForCoordinates (W : ValuationSubring Ω) (m : ℕ) : Prop :=
  ∃ (y : Fin m → Ω) (t : Ω), IsCoordinates k F W y ∧ t ∈ closureField k F W ∧
    IsDenseIn k F W (adjoin k (insert t (Set.range y)))

variable (k) in
/-- **Condition (C), the form (iii)** (Volume 9, Definition 9.10.1 and Corollary 9.65.4 of the handbook). Some `t ∈ Ω` gives the data of the closure form of Target T4: `F` lies in the closure of `k(x, t)`. This is the condition that fails in the class (O) of `Singularity.T5ClassO.IsClassO`. -/
def ConditionC (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) :
    Prop :=
  ∃ t : Ω, IsCompleteOverFirstLevelIn k V W x t

variable (k) in
/-- **The form (iv) of condition (C)** (Volume 9, Corollary 9.65.4 of the handbook). Some `z ∈ F` has `K₀(z) = k(x, z)` dense in `F`. -/
def HasDenseSimpleExtension (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) : Prop :=
  ∃ z : F, DenseSubfield V.valuation (adjoin k (insert z (Set.range x))).toSubfield

variable (k) in
/-- **The form (v) of condition (C)** (Volume 9, Corollary 9.65.4 of the handbook). The field `F` has a dense subfield, finitely generated over `k`, with transcendence degree at most `m + 1`. The handbook does not ask for finite generation, because each subfield of a function field is finitely generated. Mathlib does not have this fact. -/
def HasSmallDenseSubfield (V : ValuationSubring F) (m : ℕ) : Prop :=
  ∃ E : IntermediateField k F, E.FG ∧ Algebra.trdeg k E ≤ (m + 1 : ℕ) ∧
    DenseSubfield V.valuation E.toSubfield

variable (k F) in
/-- **The form (vi) of condition (C)** (Volume 9, Corollary 9.65.4 of the handbook). There are `x'_1, ..., x'_{m'}` in `M` with values that are linearly independent over `ℚ`, and `t ∈ M`, with `F` in the closure of `k(x', t)`. -/
def HasConditionCForIndependent (W : ValuationSubring Ω) : Prop :=
  ∃ (m' : ℕ) (x' : Fin m' → Ω) (t : Ω), (∀ i, x' i ∈ closureField k F W) ∧
    t ∈ closureField k F W ∧ IsValueIndependent W x' ∧
      IsDenseIn k F W (adjoin k (insert t (Set.range x')))

end Forms

/-! ### The named statements -/

/-- **Condition (C) for other coordinates gives (C)** (Volume 9, Theorem 9.65.3, part 3, of the handbook, the step (ii) ⇒ (iii) of Corollary 9.65.4). Let `(x, t₁, t₂)` be data of Part T5-R with `m ≥ 2`, let `Ω` be an algebraically closed field, algebraic over `F`, with `W ∩ F = V`, and let `V` have rank one. If `F` lies in the closure of `k(y, t)` for some coordinates `y` of `F` and some `t` in the closure of `F`, then (C) holds.

This is a definition of a proposition, not an axiom. The handbook proves it with the étale exchange in several variables (Theorem 9.65.2), a Newton iteration in the completion of a field with an analytically bounded system, and with Corollary 9.10.10, part 1, which rests on Theorem 4.1.2, part 1 ([Kuh10]). The library does not have these completions. -/
def CoordinatesGiveConditionC (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), 2 ≤ m → IsRationalSecondLevel k V x t₁ t₂ →
        HasConditionCForCoordinates k F W m → ConditionC k V W x

/-- **A small field with `F` in its closure gives coordinates** (Volume 9, proof of Corollary 9.65.4, the step (i) ⇒ (ii), of the handbook). In the setting of `CoordinatesGiveConditionC`, let `F` lie in the closure of a field `E' ⊆ M`, finitely generated over `k`, with `trdeg_k E' ≤ m + 1`. Then `F` lies in the closure of `k(y, t)` for some coordinates `y` of `F` and some `t ∈ M`.

This is a definition of a proposition, not an axiom. It is quoted literature: the handbook proves it with Theorem 4.1.2, part 1 (the henselian rationality of [Kuh10]) and Proposition 3.55.7, part 2. -/
def SmallDenseFieldGivesCoordinates (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), 2 ≤ m → IsRationalSecondLevel k V x t₁ t₂ →
        HasSmallDenseFieldIn k F W m → HasConditionCForCoordinates k F W m

/-! ### The proved implications -/

section Implications

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- The image of a Laurent monomial is the Laurent monomial in the images. -/
theorem algebraMap_laurentMonomial (x : Fin m → F) (n : Fin m → ℤ) :
    algebraMap F Ω (laurentMonomial x n) = laurentMonomial (algebraMap F Ω ∘ x) n :=
  map_laurentMonomial (algebraMap F Ω) x n

/-- **The values of `Ω` are not smaller than all values of `F`.** Let `Ω` be algebraic over `F`, and let `V` have rank one. Then each `y ≠ 0` in `Ω` has a nonzero `b ∈ F` with `v b < v y`. -/
theorem exists_valuation_lt [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {y : Ω} (hy : y ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ W.valuation (algebraMap F Ω b) < W.valuation y := by
  have hnf := Singularity.Algebra.not_isField_of_ringKrullDim_eq_one hV
  rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hnf
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnf
  have he0' : (e : F) ≠ 0 := fun h => he0 (Subtype.ext h)
  have he1 : V.valuation (e : F) < 1 := (ValuationSubring.valuation_lt_one_iff V e).mp he
  have he1' : W.valuation (algebraMap F Ω e) < 1 := by
    have h := (valuation_lt_iff_of_comap_eq hW (e : F) 1).1 (by rwa [map_one])
    rwa [map_one, map_one] at h
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_comap_eq hW hV he1' hy
  exact ⟨(e : F) ^ n, pow_ne_zero _ he0', by rwa [map_pow, map_pow]⟩

/-- **A dense subfield of `F` gives a field with `F` in its closure in `Ω`.** Let `Ω` be algebraic over `F`, and let `V` have rank one. If `E` is dense in `F`, then `F` lies in the closure of the image of `E` in `Ω`. -/
theorem isDenseIn_map [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {E : IntermediateField k F}
    (hE : DenseSubfield V.valuation E.toSubfield) :
    IsDenseIn k F W (E.map (IsScalarTower.toAlgHom k F Ω)) := by
  intro a y hy
  obtain ⟨b, hb0, hb⟩ := exists_valuation_lt hW hV hy
  obtain ⟨c, hc, hac⟩ := hE a b hb0
  refine ⟨algebraMap F Ω c, ⟨c, hc, rfl⟩, ?_⟩
  have h := (valuation_lt_iff_of_comap_eq hW (a - c) b).1 hac
  rw [map_sub] at h
  exact h.trans hb

/-- **The field `F` is immediate over `K₀`** (Volume 9, Section 9.8 of the handbook). On the data of Part T5-R, each subfield `L` of `F` is immediate over `K₀ = k(x)`, because `F/k(x, t₁)` and `k(x, t₁)/K₀` are immediate. -/
theorem isImmediateOver_of_rationalSecondLevel (h : IsRationalSecondLevel k V x t₁ t₂)
    (L : IntermediateField k F) : IsImmediateOver V (adjoin k (Set.range x)) L := by
  obtain ⟨-, h01, -, h1F, -⟩ := h
  refine ⟨fun z _ => ?_, fun z _ hz1 => ?_⟩
  · obtain ⟨c₁, hc₁, h1⟩ := h1F.1 z mem_top
    obtain ⟨c, hc, h2⟩ := h01.1 c₁ hc₁
    exact ⟨c, hc, h1.trans h2⟩
  · obtain ⟨c₁, hc₁, h1⟩ := h1F.2 z mem_top hz1
    have hc1 : V.valuation c₁ = 1 := by
      rw [← hz1]
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hz1])
    obtain ⟨c, hc, h2⟩ := h01.2 c₁ hc₁ hc1
    refine ⟨c, hc, ?_⟩
    have hsum : z - c = (z - c₁) + (c₁ - c) := by ring
    rw [hsum]
    exact Valuation.map_add_lt _ h1 h2

/-- **Each value of `F` is the value of a Laurent monomial in `x`** (Volume 9, Lemma 4.3.5 and Section 9.8 of the handbook). On the data of Part T5-R, `F` is immediate over `K₀`, and each value of `K₀` is the value of a Laurent monomial. -/
theorem exists_valuation_eq_laurentMonomial (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) {a : F} (ha : a ≠ 0) :
    ∃ n : Fin m → ℤ, V.valuation a = V.valuation (laurentMonomial x n) := by
  obtain ⟨c, hc, h1⟩ := (isImmediateOver_of_rationalSecondLevel h ⊤).1 a mem_top
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact ha ((Valuation.zero_iff _).1 h1)
  obtain ⟨n, hn⟩ := T1DominanceInputs.exists_valuation_eq_laurentMonomial_of_mem_adjoin (W := V)
    (fun c hc => T5Bridge.valuation_algebraMap_eq_one hk hc) h.1.1 h.1.2 hc hc0
  exact ⟨n, h1.trans hn⟩

/-- **The data in the form (iv)** (Volume 9, Corollary 9.65.4 of the handbook). On the data of Part T5-R, `(F, x, z)` has the data of Target T4 if and only if `K₀(z)` is dense in `F`. -/
theorem isCompleteOverFirstLevel_iff (h : IsRationalSecondLevel k V x t₁ t₂) (z : F) :
    IsCompleteOverFirstLevel k V x z ↔
      DenseSubfield V.valuation (adjoin k (insert z (Set.range x))).toSubfield :=
  ⟨fun hT => hT.2.2, fun hd => ⟨h.1, isImmediateOver_of_rationalSecondLevel h _, hd⟩⟩

/-- **Step 0 of Theorem 9.65.3: coordinates are algebraically independent** (Volume 9, Theorem 9.65.3, Step 0, of the handbook). A nonzero polynomial in `y` has the value of its smallest monomial, so it does not vanish at `y`. -/
theorem algebraicIndependent_of_isCoordinates (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) {m' : ℕ} {y : Fin m' → Ω}
    (hy : IsCoordinates k F W y) : AlgebraicIndependent k y := by
  refine T1DominanceInputs.algebraicIndependent_of_hasFreeValues (fun c hc => ?_) hy.2.1.1
    hy.2.1.2
  rw [IsScalarTower.algebraMap_apply k F Ω]
  exact (valuation_eq_one_iff_of_comap_eq hW _).1 (T5Bridge.valuation_algebraMap_eq_one hk hc)

/-- **(iii) ⇒ (iv) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 and Remark 8.1.4 of the handbook). If (C) holds, then some `z ∈ F` has `K₀(z)` dense in `F`. This is the perturbation of Lemmas 3.57.3 and 3.57.4 (`Singularity.T4ClosureForm.exists_isCompleteOverFirstLevel`). -/
theorem hasDenseSimpleExtension_of_conditionC {p : ℕ} (hp : p.Prime) [IsAlgClosed k] [CharP k p]
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hW : W.comap (algebraMap F Ω) = V) (hC : ConditionC k V W x) :
    HasDenseSimpleExtension k V x := by
  obtain ⟨t, hT⟩ := hC
  obtain ⟨a, ha⟩ := exists_isCompleteOverFirstLevel (perturbationInClosureExt_holds p) hp hk hV hW hT
  exact ⟨a, ha.2.2⟩

/-- **(iv) ⇒ (iii) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook). Let `Ω` be algebraic over `F`, and let `V` have rank one. On the data of Part T5-R, if `K₀(z)` is dense in `F`, then `t = z` gives the data of the closure form: (C) holds at `z`. -/
theorem isCompleteOverFirstLevelIn_of_dense [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂) {z : F}
    (hz : DenseSubfield V.valuation (adjoin k (insert z (Set.range x))).toSubfield) :
    IsCompleteOverFirstLevelIn k V W x (algebraMap F Ω z) := by
  refine ⟨h.1, ?_, ?_, fun y hy => ⟨z, ?_⟩⟩
  · have hi := (isImmediateOver_map_iff (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2
      (isImmediateOver_of_rationalSecondLevel h (adjoin k (insert z (Set.range x))))
    rw [map_adjoin_range, map_adjoin_insert] at hi
    exact hi
  · intro a y hy
    have hd := isDenseIn_map hW hV hz a y hy
    rw [map_adjoin_insert] at hd
    exact hd
  · rw [sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)

/-- **(iv) ⇒ (iii) of Corollary 9.65.4**, in the words of the forms. -/
theorem conditionC_of_hasDenseSimpleExtension [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂) (hz : HasDenseSimpleExtension k V x) :
    ConditionC k V W x := by
  obtain ⟨z, hz⟩ := hz
  exact ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV h hz⟩

/-- **(iii) ⇔ (iv) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook), with no named statement. -/
theorem conditionC_iff_hasDenseSimpleExtension {p : ℕ} (hp : p.Prime) [IsAlgClosed k] [CharP k p]
    [Algebra.IsAlgebraic F Ω] (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hW : W.comap (algebraMap F Ω) = V) (h : IsRationalSecondLevel k V x t₁ t₂) :
    ConditionC k V W x ↔ HasDenseSimpleExtension k V x :=
  ⟨hasDenseSimpleExtension_of_conditionC hp hk hV hW, conditionC_of_hasDenseSimpleExtension hW hV h⟩

/-- **(iv) ⇒ (v) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook). The field `K₀(z)` is finitely generated, with transcendence degree at most `m + 1`. -/
theorem hasSmallDenseSubfield_of_hasDenseSimpleExtension (h : HasDenseSimpleExtension k V x) :
    HasSmallDenseSubfield k V m := by
  obtain ⟨z, hz⟩ := h
  refine ⟨adjoin k (insert z (Set.range x)), fg_adjoin_of_finite ((Set.finite_range x).insert z),
    ?_, hz⟩
  refine (trdeg_adjoin_insert_le z x).trans ?_
  rw [Fintype.card_fin]

/-- **(v) ⇒ (i) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook). Let `Ω` be algebraic over `F`, and let `V` have rank one. The image in `Ω` of a dense subfield `E` of `F` lies in `M`, it is finitely generated, it has the transcendence degree of `E`, and `F` lies in its closure. -/
theorem hasSmallDenseFieldIn_of_hasSmallDenseSubfield [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : HasSmallDenseSubfield k V m) : HasSmallDenseFieldIn k F W m := by
  obtain ⟨E, hfg, htr, hd⟩ := h
  refine ⟨E.map (IsScalarTower.toAlgHom k F Ω), ?_, ?_, ?_, isDenseIn_map hW hV hd⟩
  · obtain ⟨t, ht, rfl⟩ := fg_def.1 hfg
    rw [adjoin_map]
    exact fg_adjoin_of_finite (ht.image _)
  · rintro _ ⟨c, -, rfl⟩
    exact algebraMap_mem_closureField W c
  · rw [← (E.equivMap (IsScalarTower.toAlgHom k F Ω)).trdeg_eq]
    exact htr

/-- **(iii) ⇒ (ii) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook). On the data of Part T5-R, the images of `x` in `Ω` are coordinates of `F`. So (C) at `t` is the form (ii) with `y = x`. -/
theorem hasConditionCForCoordinates_of_conditionC (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ConditionC k V W x) : HasConditionCForCoordinates k F W m := by
  obtain ⟨t, hT⟩ := hC
  refine ⟨algebraMap F Ω ∘ x, t, ⟨fun i => algebraMap_mem_closureField W (x i),
    isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hT.1, fun a ha => ?_⟩,
    mem_closureField W hT, hT.2.2.1⟩
  obtain ⟨n, hn⟩ := exists_valuation_eq_laurentMonomial hk h ha
  refine ⟨n, ?_⟩
  rw [← algebraMap_laurentMonomial]
  exact (valuation_eq_iff_of_comap_eq hW _ _).1 hn

/-- **(ii) ⇒ (vi) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook), with `x' = y`. -/
theorem hasConditionCForIndependent_of_coordinates (h : HasConditionCForCoordinates k F W m) :
    HasConditionCForIndependent k F W := by
  obtain ⟨y, t, hy, ht, hd⟩ := h
  exact ⟨m, y, t, hy.1, ht, hy.2.1, hd⟩

/-- **At most `m` values are independent** (Volume 9, Lemma 9.62.3, part 1, of the handbook). On the data of Part T5-R, let `x'_1, ..., x'_{m'}` lie in the closure `M` of `F` and have values that are linearly independent over `ℚ`. Then `m' ≤ m`. Each value of `x'_i` is the value of a Laurent monomial `x^{B_i}`. The map `e ↦ e B` from `ℤ^{m'}` to `ℤ^m` is injective, because `x'^e` has the value of `x^{e B}`. -/
theorem le_of_isValueIndependent (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (h : IsRationalSecondLevel k V x t₁ t₂) {m' : ℕ}
    {x' : Fin m' → Ω} (hx' : ∀ i, x' i ∈ closureField k F W) (hind : IsValueIndependent W x') :
    m' ≤ m := by
  have hB : ∀ i, ∃ n : Fin m → ℤ,
      W.valuation (x' i) = W.valuation (laurentMonomial (algebraMap F Ω ∘ x) n) := by
    intro i
    obtain ⟨a, ha⟩ := exists_valuation_eq W (hx' i) (hind.1 i)
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at ha
      exact hind.1 i ha
    obtain ⟨n, hn⟩ := exists_valuation_eq_laurentMonomial hk h ha0
    refine ⟨n, ha.trans ?_⟩
    rw [← algebraMap_laurentMonomial]
    exact (valuation_eq_iff_of_comap_eq hW _ _).1 hn
  choose B hB using hB
  have hX : ∀ j, (algebraMap F Ω ∘ x) j ≠ 0 := fun j => (map_ne_zero _).2 (h.1.1 j)
  have hinj : Function.Injective (Matrix.vecMulLinear (Matrix.of B)) := by
    rw [injective_iff_map_eq_zero]
    intro e he
    change Matrix.vecMul e (Matrix.of B) = 0 at he
    apply hind.2 e
    have h1 : W.valuation (∏ i, x' i ^ e i) =
        W.valuation (laurentMonomial (fun l => laurentMonomial (algebraMap F Ω ∘ x) (Matrix.of B l)) e) := by
      simp only [laurentMonomial, map_prod, map_zpow₀, hB, Matrix.of_apply]
    rw [h1, ← T2ChartStep.laurentMonomial_vecMul' hX e (Matrix.of B), he, laurentMonomial_zero, map_one]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle

/-- **(vi) ⇒ (i) of Corollary 9.65.4** (Volume 9, Corollary 9.65.4 of the handbook). On the data of Part T5-R, the field `k(x', t)` lies in `M`, it is finitely generated, and it has transcendence degree at most `m' + 1 ≤ m + 1` (`le_of_isValueIndependent`). -/
theorem hasSmallDenseFieldIn_of_independent (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hvi : HasConditionCForIndependent k F W) : HasSmallDenseFieldIn k F W m := by
  obtain ⟨m', x', t, hx', ht, hind, hd⟩ := hvi
  have hm := le_of_isValueIndependent hW hk h hx' hind
  refine ⟨adjoin k (insert t (Set.range x')), fg_adjoin_of_finite ((Set.finite_range x').insert t),
    ?_, ?_, hd⟩
  · rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [ht, hx' i]
  · refine (trdeg_adjoin_insert_le t x').trans ?_
    rw [Fintype.card_fin]
    exact_mod_cast Nat.add_le_add_right hm 1

end Implications

/-! ### The six forms of (C) -/

section Equivalence

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The six forms of (C)** (Volume 9, Corollary 9.65.4 of the handbook). On the data of Part T5-R with `m ≥ 2`, the forms (i) to (vi) of (C) are equivalent, if the named statements `SmallDenseFieldGivesCoordinates` (quoted literature, [Kuh10]) and `CoordinatesGiveConditionC` (Theorem 9.65.3, part 3) hold. All other steps are proved in this file. -/
theorem conditionC_tfae (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (h : IsRationalSecondLevel k V x t₁ t₂) :
    [HasSmallDenseFieldIn k F W m, HasConditionCForCoordinates k F W m, ConditionC k V W x,
      HasDenseSimpleExtension k V x, HasSmallDenseSubfield k V m,
      HasConditionCForIndependent k F W].TFAE := by
  tfae_have 1 → 2 := hsmall hp k F Ω V W hW hk hV m x t₁ t₂ hm h
  tfae_have 2 → 3 := hcoord hp k F Ω V W hW hk hV m x t₁ t₂ hm h
  tfae_have 3 → 4 := hasDenseSimpleExtension_of_conditionC hp hk hV hW
  tfae_have 4 → 5 := hasSmallDenseSubfield_of_hasDenseSimpleExtension
  tfae_have 5 → 1 := hasSmallDenseFieldIn_of_hasSmallDenseSubfield hW hV
  tfae_have 2 → 6 := hasConditionCForIndependent_of_coordinates
  tfae_have 6 → 1 := hasSmallDenseFieldIn_of_independent hW hk h
  tfae_finish

/-- **Fields without (C)** (Volume 9, Corollary 9.65.7, parts 1 to 3, of the handbook). On the data of Part T5-R with `m ≥ 2`, let (C) fail. If the named statements hold, then `F` has no dense subfield of transcendence degree at most `m + 1` that is finitely generated (part 1), no small field `E'' ⊆ M` has `F` in its closure (part 2), and (C) fails for all coordinates and for all families `x'` with independent values (part 3). -/
theorem not_forms_of_not_conditionC (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ConditionC k V W x) :
    ¬ HasSmallDenseSubfield k V m ∧ ¬ HasSmallDenseFieldIn k F W m ∧
      ¬ HasConditionCForCoordinates k F W m ∧ ¬ HasConditionCForIndependent k F W := by
  have H := conditionC_tfae hsmall hcoord hp hW hk hV hm h
  exact ⟨fun h5 => hC ((H.out 5 3).1 h5), fun h1 => hC ((H.out 1 3).1 h1),
    fun h2 => hC ((H.out 2 3).1 h2), fun h6 => hC ((H.out 6 3).1 h6)⟩

/-- **Each dense subfield has transcendence degree `m + 2`** (Volume 9, Corollary 9.65.7, part 4, of the handbook). On the data of Part T5-R with `m ≥ 2`, let (C) fail, and let the named statements hold. Then each dense subfield `E'` of `F` that is finitely generated over `k` has `trdeg_k E' = m + 2`. -/
theorem trdeg_eq_of_denseSubfield (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ConditionC k V W x) {E : IntermediateField k F} (hfg : E.FG)
    (hE : DenseSubfield V.valuation E.toSubfield) : Algebra.trdeg k E = (m + 2 : ℕ) := by
  have h1 : Algebra.trdeg k E ≤ (m + 2 : ℕ) := by
    rw [← T5Bridge.trdeg_eq hk h]
    exact trdeg_le_of_injective E.val (E.val : E →+* F).injective
  have h2 : ¬ Algebra.trdeg k E ≤ (m + 1 : ℕ) := fun hle =>
    (not_forms_of_not_conditionC hsmall hcoord hp hW hk hV hm h hC).1 ⟨E, hfg, hle, hE⟩
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (h1.trans_lt (Cardinal.natCast_lt_aleph0))
  rw [hn] at h1 h2 ⊢
  norm_cast at h1 h2 ⊢
  omega

omit [IsAlgClosed k] [IsAlgClosed Ω] in
/-- **The class (O) has no dense simple extension of `K₀`** (Volume 9, Corollary 9.65.7 of the handbook, the form (iv)). On a field of the class (O), no `z ∈ F` has `K₀(z)` dense in `F`. This uses no named statement. -/
theorem not_hasDenseSimpleExtension_of_isClassO (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) : ¬ HasDenseSimpleExtension k V x :=
  fun hz => hO.2.2.2.2.1 (conditionC_of_hasDenseSimpleExtension hW hV hO.1 hz)

/-- **Fields of the class (O)** (Volume 9, Corollary 9.65.7, parts 1 to 4, of the handbook). Let `F` lie in the class (O), with `m ≥ 2`, and let the named statements hold. Then `F` has no small dense subfield, no small field `E'' ⊆ M` has `F` in its closure, (C) fails for all coordinates and all families with independent values, and each dense subfield of `F` that is finitely generated has transcendence degree `m + 2`. -/
theorem isClassO_no_small_dense (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (hO : IsClassO k V W x t₁ t₂) :
    (¬ HasSmallDenseSubfield k V m ∧ ¬ HasSmallDenseFieldIn k F W m ∧
      ¬ HasConditionCForCoordinates k F W m ∧ ¬ HasConditionCForIndependent k F W) ∧
      ∀ E : IntermediateField k F, E.FG → DenseSubfield V.valuation E.toSubfield →
        Algebra.trdeg k E = (m + 2 : ℕ) :=
  ⟨not_forms_of_not_conditionC hsmall hcoord hp hW hk hV hm hO.1 hO.2.2.2.2.1,
    fun _ hfg hE => trdeg_eq_of_denseSubfield hsmall hcoord hp hW hk hV hm hO.1 hO.2.2.2.2.1 hfg hE⟩

/-- **The coordinate `x_i` is not a limit of the other generators** (Volume 9, Proposition 9.65.9, part 1, of the handbook). On the data of Part T5-R with `m ≥ 2`, let (C) fail, and let the named statements hold. Then `x_i` does not lie in the closure of `E'_i = k(x_j : j ≠ i)(t₁, t₂)`. Otherwise the closure of `E'_i` contains `F = E'_i(x_i)`, and `E'_i` has transcendence degree at most `m + 1`, against Corollary 9.65.7, part 2. -/
theorem not_forall_lt_of_not_conditionC (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ConditionC k V W x) (i : Fin m) :
    ¬ ∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
      (Set.range fun j : {j : Fin m // j ≠ i} => algebraMap F Ω (x j)))),
        W.valuation (algebraMap F Ω (x i) - c) < W.valuation y := by
  intro hxi
  set E := adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
    (Set.range fun j : {j : Fin m // j ≠ i} => algebraMap F Ω (x j)))) with hE
  apply (not_forms_of_not_conditionC hsmall hcoord hp hW hk hV hm h hC).2.1
  refine ⟨E, fg_adjoin_of_finite (((Set.finite_range _).insert _).insert _), ?_, ?_, ?_⟩
  · rw [hE, adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨j, rfl⟩) <;> exact algebraMap_mem_closureField W _
  · refine (trdeg_adjoin_insert_insert_le _ _ _).trans ?_
    have hcard : Fintype.card {j : Fin m // j ≠ i} < m := by
      have := Fintype.card_subtype_lt (p := fun j : Fin m => j ≠ i) (x := i) (fun h => h rfl)
      rwa [Fintype.card_fin] at this
    exact_mod_cast (by omega : Fintype.card {j : Fin m // j ≠ i} + 2 ≤ m + 1)
  · have hlim : ∀ a : F, algebraMap F Ω a ∈ T1CompleteCase.limits W.valuation E := by
      intro a
      have ha : a ∈ adjoin k (insert t₂ (insert t₁ (Set.range x))) := by
        rw [h.2.2.2.2.2.2]
        exact mem_top
      have hmap : algebraMap F Ω a ∈ (adjoin k (insert t₂ (insert t₁ (Set.range x)))).map
          (IsScalarTower.toAlgHom k F Ω) := ⟨a, ha, rfl⟩
      rw [adjoin_map] at hmap
      refine (adjoin_le_iff.2 ?_) hmap
      rintro _ ⟨b, hb, rfl⟩
      rcases hb with rfl | rfl | ⟨j, rfl⟩
      · exact T1CompleteCase.le_limits _ _ (subset_adjoin k _ (Set.mem_insert _ _))
      · exact T1CompleteCase.le_limits _ _
          (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · by_cases hj : j = i
        · rw [hj]
          exact T4PBasis.mem_limits_of_forall (V := W) hxi
        · exact T1CompleteCase.le_limits _ _ (subset_adjoin k _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩)))
    intro a y hy
    exact T1CompleteCase.mem_limits_iff.1 (hlim a) (W.valuation y) ((Valuation.ne_zero_iff _).2 hy)

end Equivalence

/-! ### Part D: the henselization class -/

section Henselization

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω}

/-- **A field of the henselization class is dense** (Volume 9, Proposition 9.65.11, part 1, of the handbook, and Lemma 3.57.1, part 1). Let `V` have rank one, and let `E' ⊆ F` with `F` in the henselization of `E'` in `Ω`. Then `E'` is dense in `F`: each element of the henselization is a limit of elements of `E'`. -/
theorem denseSubfield_of_mem_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {E : IntermediateField k F}
    (hE : ∀ a : F, algebraMap F Ω a ∈ henselization W.valuation
      (E.map (IsScalarTower.toAlgHom k F Ω))) :
    DenseSubfield V.valuation E.toSubfield :=
  denseSubfield_of_map hW fun z _ hy => exists_valuation_sub_lt_of_mem_henselization W
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) _ (hE z)
    ((map_ne_zero (algebraMap F Ω)).2 hy)

/-- **A field of the henselization class lies in the closure of no small field** (Volume 9, Proposition 9.65.11, part 2, of the handbook). On the data of Part T5-R with `m ≥ 2`, let (C) fail, and let the named statements hold. Let `F` lie in the henselization of `E' ⊆ F`. Then `E'` lies in the closure of no field `E'' ⊆ M` that is finitely generated over `k` with `trdeg_k E'' ≤ m + 1`. Otherwise `F` lies in the closure of `E''`, against Corollary 9.65.7, part 2. -/
theorem not_le_closure_of_mem_henselization {p : ℕ} [IsAlgClosed k] [CharP k p]
    (hsmall : SmallDenseFieldGivesCoordinates.{u} p) (hcoord : CoordinatesGiveConditionC.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hm : 2 ≤ m)
    (h : IsRationalSecondLevel k V x t₁ t₂) (hC : ¬ ConditionC k V W x)
    {E : IntermediateField k F}
    (hE : ∀ a : F, algebraMap F Ω a ∈ henselization W.valuation
      (E.map (IsScalarTower.toAlgHom k F Ω))) :
    ¬ ∃ E'' : IntermediateField k Ω, E''.FG ∧ E'' ≤ closureField k F W ∧
      Algebra.trdeg k E'' ≤ (m + 1 : ℕ) ∧ ∀ e ∈ E, ∀ y : Ω, y ≠ 0 →
        ∃ d ∈ E'', W.valuation (algebraMap F Ω e - d) < W.valuation y := by
  rintro ⟨E'', hfg, hle, htr, hEE⟩
  apply (not_forms_of_not_conditionC hsmall hcoord hp hW hk hV hm h hC).2.1
  refine ⟨E'', hfg, hle, htr, fun a y hy => ?_⟩
  obtain ⟨c, hc, hac⟩ := exists_valuation_sub_lt_of_mem_henselization W
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) _ (hE a) hy
  obtain ⟨e, he, rfl⟩ := hc
  change W.valuation (algebraMap F Ω a - algebraMap F Ω e) < W.valuation y at hac
  obtain ⟨d, hd, hed⟩ := hEE e he y hy
  refine ⟨d, hd, ?_⟩
  have hsum : algebraMap F Ω a - d = (algebraMap F Ω a - algebraMap F Ω e) +
      (algebraMap F Ω e - d) := by ring
  rw [hsum]
  exact Valuation.map_add_lt _ hac hed

end Henselization

end T5ConditionC

end Singularity
