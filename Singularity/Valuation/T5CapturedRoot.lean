/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FrobeniusLadder
import Singularity.Valuation.T5ChartState
import Singularity.Valuation.T2Transfer

/-!
# The captured root and the chart of degree one (Target T5, Section 9.98, Parts B, C and E)

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the parts of Volume 9, Section 9.98 of the handbook that use no outside resolution theorem: the easy direction of Lemma 9.98.4, the algebra of Lemma 9.98.5, part 3, and the case `n = 1` of the proof of Theorem 9.98.11.

## Cofinal Krasner approximation

The Lean form of Krasner approximability (`Singularity.T5FrobeniusLadder.IsKrasnerApproximable`) uses the automorphisms of `Ω` over the base field. Over a subfield `U` of `Ω` it is the condition CKA(`U`, `y`) of Definition 9.98.3. So Lemma 9.98.4 compares `IsKrasnerApproximable w U y` with `IsKrasnerApproximable w L y` for a tower `U ⊆ L ⊆ Ω`.

## What is proved

* Lemma 9.98.4, the direction (⇒), for each tower `U ⊆ L ⊆ Ω`: `isKrasnerApproximant_of_tower` and `isKrasnerApproximable_of_tower`. The proof does not use that `L` is complete.
* Lemma 9.98.5, part 3: the polynomial `G_P(U) = P(a + d₁U)/P(a)` is `shiftPoly P a d₁`. `coeff_zero_shiftPoly` (the constant term is `1`), `aeval_shiftPoly` (`P(a + d₁u) = P(a) G_P(u)`), `shiftPoly_mul`, `map_shiftPoly`, `shiftPoly_eq_prod_roots` (the product formula `G_P(U) = ∏ (1 + d₁/(a - θ) U)`), `valuation_coeff_shiftPoly_le_one` (the coefficients have value at most `1`, that is `ν ≥ 0`) and `valuation_sub_root_eq` (the root `a` keeps the distances `ν(t - θ)`).
* The case `n = 1` of the proof of Theorem 9.98.11: `exists_state_of_shift`. Let `E` have M, let `F = E(t)` with `t` transcendental over `E`, let `a, d ∈ E` with `d ≠ 0` and `v((t - a)/d) < 1`, and let each element of a finite set `Σ ⊆ F^×` be `P₁(t)/P₂(t)` with `P(a) ≠ 0` and the coefficients of `G_P` in the valuation ring of `E` for `P = P₁, P₂`. Then a state of `F` makes each element of `Σ` a monomial and orders `Σ` by divisibility. The proof is the one of the handbook: M(`E`) for the values `P(a)` and the coefficients of `G_P`, rule (C), and the chart `R₁[u]` with `u = (t - a)/d` (Lemma 3.45.17), on which each `G_P(u)` is a unit.

## What is not proved

* Lemma 9.98.4, the direction (⇐). It asks for the closure `L` of `U` in `Ω`, which is not in Lean, and for Krasner's lemma over `L`.
* Lemma 9.98.5, parts 1 and 2. Part 2 uses Lemma 9.95.15, which is not in Lean.

The file `Singularity.Valuation.T5SupportedModification` uses these results for Theorem 9.98.11 and Corollary 9.98.12.
-/

open Polynomial

namespace Singularity

namespace T5CapturedRoot

open T5FrobeniusLadder T9Rules

/-! ### Part B: Lemma 9.98.4, the direction (⇒) -/

section Krasner

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation Ω Γ₀}
  {U L : Type*} [Field U] [Field L] [Algebra U L] [Algebra U Ω] [Algebra L Ω]
  [IsScalarTower U L Ω]

/-- **Lemma 9.98.4, (⇒), for one approximant** (Volume 9 of the handbook). The conjugates of `a` over `L` are among its conjugates over `U`. So a Krasner approximant of `t` over `U` is a Krasner approximant of `t` over `L`. -/
theorem isKrasnerApproximant_of_tower {t a : Ω} (h : IsKrasnerApproximant w U t a) :
    IsKrasnerApproximant w L t a :=
  fun σ hσ => h (σ.restrictScalars U) hσ

/-- **Lemma 9.98.4, (⇒)** (Volume 9 of the handbook). Let `U ⊆ L ⊆ Ω`. If CKA(`U`, `t`) holds, then `t` is Krasner approximable over `L`. An element that is separable over `U` is separable over `L`. -/
theorem isKrasnerApproximable_of_tower {t : Ω} (h : IsKrasnerApproximable w U t) :
    IsKrasnerApproximable w L t := by
  intro γ hγ
  obtain ⟨a, ha, hlt, hK⟩ := h γ hγ
  exact ⟨a, ha.tower_top L, hlt, isKrasnerApproximant_of_tower hK⟩

end Krasner

/-! ### Part C: Lemma 9.98.5, part 3 -/

section Shift

variable {E : Type*} [Field E]

/-- **The polynomial `G_P`** (Volume 9, Lemma 9.98.5, part 3, of the handbook). `G_P(U) = P(a + dU)/P(a)`. -/
noncomputable def shiftPoly (P : E[X]) (a d : E) : E[X] :=
  C (P.eval a)⁻¹ * P.comp (C a + C d * X)

/-- **The constant term of `G_P` is `1`** (Lemma 9.98.5, part 3). -/
theorem coeff_zero_shiftPoly {P : E[X]} {a : E} (d : E) (h : P.eval a ≠ 0) :
    (shiftPoly P a d).coeff 0 = 1 := by
  rw [shiftPoly, coeff_C_mul, coeff_zero_eq_eval_zero, eval_comp]
  simp [inv_mul_cancel₀ h]

/-- **`G_P` is multiplicative in `P`** (Lemma 9.98.5, part 3). -/
theorem shiftPoly_mul (P Q : E[X]) (a d : E) :
    shiftPoly (P * Q) a d = shiftPoly P a d * shiftPoly Q a d := by
  rw [shiftPoly, shiftPoly, shiftPoly, mul_comp, eval_mul, mul_inv, C_mul]
  ring

/-- **`G_P` of a constant is `1`** (Lemma 9.98.5, part 3). -/
theorem shiftPoly_C {c : E} (hc : c ≠ 0) (a d : E) : shiftPoly (C c) a d = 1 := by
  rw [shiftPoly, C_comp, eval_C, ← C_mul, inv_mul_cancel₀ hc, C_1]

/-- **`G_P` of a linear factor** (Lemma 9.98.5, part 3). For `a ≠ θ`, `G_{X - θ}(U) = 1 + d/(a - θ) U`. -/
theorem shiftPoly_X_sub_C {a θ : E} (h : a ≠ θ) (d : E) :
    shiftPoly (X - C θ) a d = 1 + C (d / (a - θ)) * X := by
  have h' : a - θ ≠ 0 := sub_ne_zero.2 h
  rw [shiftPoly, sub_comp, X_comp, C_comp, eval_sub, eval_X, eval_C,
    show C a + C d * X - C θ = C (a - θ) + C d * X by rw [C_sub]; ring, mul_add, ← mul_assoc,
    ← C_mul, ← C_mul, inv_mul_cancel₀ h', C_1, div_eq_inv_mul]

/-- **`G_P` of a product of linear factors** (Lemma 9.98.5, part 3). If `a` is not a root, then `G_P(U) = ∏_θ (1 + d/(a - θ) U)`. -/
theorem shiftPoly_C_mul_prod (s : Multiset E) {c : E} (hc : c ≠ 0) {a : E} (ha : ∀ θ ∈ s, a ≠ θ)
    (d : E) : shiftPoly (C c * (s.map fun θ => X - C θ).prod) a d =
      (s.map fun θ => 1 + C (d / (a - θ)) * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [shiftPoly_C hc]
  | cons θ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, shiftPoly_mul,
      shiftPoly_X_sub_C (ha θ (Multiset.mem_cons_self θ s)),
      ih fun θ' hθ' => ha θ' (Multiset.mem_cons_of_mem hθ'), Multiset.map_cons, Multiset.prod_cons]

/-- **The product formula for `G_P`** (Lemma 9.98.5, part 3). Over an algebraically closed field, `G_P(U) = ∏_θ (1 + d/(a - θ) U)`, where `θ` runs over the roots of `P` with multiplicity. -/
theorem shiftPoly_eq_prod_roots [IsAlgClosed E] {P : E[X]} (hP : P ≠ 0) {a : E}
    (ha : P.eval a ≠ 0) (d : E) :
    shiftPoly P a d = (P.roots.map fun θ => 1 + C (d / (a - θ)) * X).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  refine shiftPoly_C_mul_prod _ (leadingCoeff_ne_zero.2 hP) (fun θ hθ hθa => ha ?_) d
  rw [hθa]
  exact (mem_roots hP).1 hθ

/-- **`G_P` commutes with a map of fields** (Lemma 9.98.5, part 3). -/
theorem map_shiftPoly {K : Type*} [Field K] (φ : E →+* K) (P : E[X]) (a d : E) :
    (shiftPoly P a d).map φ = shiftPoly (P.map φ) (φ a) (φ d) := by
  simp [shiftPoly, Polynomial.map_comp, eval_map, eval₂_at_apply]

/-- **`P(a + d u) = P(a) G_P(u)`** (Lemma 9.98.5, part 3). -/
theorem aeval_shiftPoly {F : Type*} [Field F] [Algebra E F] {P : E[X]} {a : E} (ha : P.eval a ≠ 0)
    (d : E) (u : F) : algebraMap E F (P.eval a) * aeval u (shiftPoly P a d) =
      aeval (algebraMap E F a + algebraMap E F d * u) P := by
  rw [shiftPoly, map_mul, aeval_C, aeval_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one,
    one_mul]
  simp

/-- A product of polynomials with coefficients in a subring has coefficients in it. -/
theorem coeff_mul_mem {K : Type*} [CommRing K] (S : Subring K) {P Q : K[X]}
    (hP : ∀ n, P.coeff n ∈ S) (hQ : ∀ n, Q.coeff n ∈ S) (n : ℕ) : (P * Q).coeff n ∈ S := by
  rw [coeff_mul]
  exact sum_mem fun x _ => mul_mem (hP _) (hQ _)

/-- A product of polynomials `1 + b X` with `b` in a subring has coefficients in it. -/
theorem coeff_prod_one_add_mem {K : Type*} [CommRing K] (S : Subring K) (s : Multiset K)
    (hs : ∀ b ∈ s, b ∈ S) (n : ℕ) : ((s.map fun b => 1 + C b * X).prod).coeff n ∈ S := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine coeff_mul_mem S (fun m => ?_) (ih fun b' hb' => hs b' (Multiset.mem_cons_of_mem hb')) n
    rw [coeff_add, coeff_one, coeff_C_mul_X]
    refine S.add_mem ?_ ?_
    · split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · split_ifs
      · exact hs b (Multiset.mem_cons_self b s)
      · exact S.zero_mem

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The coefficients of `G_P` have value at most `1`** (Lemma 9.98.5, part 3). Over an algebraically closed field, if `v(d) ≤ v(a - θ)` for each root `θ` of `P`, then each coefficient of `G_P` has value at most `1`. In additive notation, the coefficients have value `≥ 0`. -/
theorem valuation_coeff_shiftPoly_le_one [IsAlgClosed E] (v : Valuation E Γ₀) {P : E[X]}
    (hP : P ≠ 0) {a d : E} (ha : P.eval a ≠ 0) (hd : ∀ θ ∈ P.roots, v d ≤ v (a - θ)) (n : ℕ) :
    v ((shiftPoly P a d).coeff n) ≤ 1 := by
  have hmap : (P.roots.map fun θ => 1 + C (d / (a - θ)) * X) =
      ((P.roots.map fun θ => d / (a - θ)).map fun b => 1 + C b * X) := by
    rw [Multiset.map_map]
    rfl
  rw [shiftPoly_eq_prod_roots hP ha d, hmap]
  refine coeff_prod_one_add_mem v.integer _ (fun b hb => ?_) n
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hb
  have hθa : a - θ ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at ha
    exact ha ((mem_roots hP).1 hθ)
  change v (d / (a - θ)) ≤ 1
  rw [map_div₀]
  exact div_le_one_of_le₀ (hd θ hθ) zero_le

/-- **The root keeps the distances** (Volume 9, the proof of Lemma 9.98.5, part 3). If `v(t - a) < v(t - θ)`, then `v(a - θ) = v(t - θ)`. -/
theorem valuation_sub_root_eq {K : Type*} [Field K] (v : Valuation K Γ₀) {t a θ : K}
    (h : v (t - a) < v (t - θ)) : v (a - θ) = v (t - θ) := by
  have h' : v (a - t) < v (t - θ) := by rwa [Valuation.map_sub_swap]
  rw [show a - θ = (a - t) + (t - θ) by ring]
  exact Valuation.map_add_eq_of_lt_right v h'

end Shift

/-! ### Part E: the case `n = 1` of Theorem 9.98.11 -/

section DegreeOne

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  [IsScalarTower k E F]

/-- **A good polynomial for the shift** (Volume 9, the proof of Theorem 9.98.11, case `n = 1`, of the handbook). `P(a) ≠ 0`, and the coefficients of `G_P` lie in the valuation ring `V'` of `E`. -/
def IsShiftGood (V' : ValuationSubring E) (a d : E) (P : E[X]) : Prop :=
  P.eval a ≠ 0 ∧ ∀ n, (shiftPoly P a d).coeff n ∈ V'

/-- A product of good polynomials is good. -/
theorem IsShiftGood.mul {V' : ValuationSubring E} {a d : E} {P Q : E[X]}
    (hP : IsShiftGood V' a d P) (hQ : IsShiftGood V' a d Q) : IsShiftGood V' a d (P * Q) := by
  refine ⟨by rw [eval_mul]; exact mul_ne_zero hP.1 hQ.1, fun n => ?_⟩
  rw [shiftPoly_mul]
  exact coeff_mul_mem V'.toSubring hP.2 hQ.2 n

/-- The element `u = (t - a)/d` generates `F` over `E` if `t` does. -/
theorem adjoin_shift_eq_top {t : F} (htop : IntermediateField.adjoin E {t} = ⊤) (a : E) {d : E}
    (hd : d ≠ 0) : IntermediateField.adjoin E {(t - algebraMap E F a) / algebraMap E F d} = ⊤ := by
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_simple_le_iff]
  set u := (t - algebraMap E F a) / algebraMap E F d with hu
  have hd' : algebraMap E F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have ht : algebraMap E F a + algebraMap E F d * u = t := by
    rw [hu]
    field_simp
    ring
  have key : algebraMap E F a + algebraMap E F d * u ∈ IntermediateField.adjoin E {u} :=
    add_mem (IntermediateField.algebraMap_mem _ a) (mul_mem (IntermediateField.algebraMap_mem _ d)
      (IntermediateField.mem_adjoin_simple_self E u))
  rwa [ht] at key

/-- The element `u = (t - a)/d` is transcendental over `E` if `t` is. -/
theorem transcendental_shift {t : F} (ht : Transcendental E t) (a : E) {d : E} (hd : d ≠ 0) :
    Transcendental E ((t - algebraMap E F a) / algebraMap E F d) := by
  intro hu
  apply ht
  have hd' : algebraMap E F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have heq : t = algebraMap E F a + algebraMap E F d * ((t - algebraMap E F a) / algebraMap E F d) := by
    field_simp
    ring
  rw [heq, ← mem_algebraicClosure_iff]
  rw [← mem_algebraicClosure_iff] at hu
  exact add_mem (IntermediateField.algebraMap_mem _ a)
    (mul_mem (IntermediateField.algebraMap_mem _ d) hu)

/-- **Lemma 9.98.5, part 3, in the chart: `G_P(u)` is a unit** (Volume 9, the proof of Theorem 9.98.11, case `n = 1`). In a chart ring `R'` of `u` over `(R, D)` (`IsChart`), a polynomial with constant term `1` and coefficients in `R` takes at `u` a value in `R'` whose inverse is in `R'`. -/
theorem aeval_mem_and_inv_mem {W : ValuationSubring F} {R : Subalgebra k E} {D : Finset R} {u : F}
    {R' : Subalgebra k F} {ι : R →+* R'} (hC : T5ChartState.IsChart W R D u R' ι) {G : E[X]}
    (h0 : G.coeff 0 = 1) (hc : ∀ n, G.coeff n ∈ R) : aeval u G ∈ R' ∧ (aeval u G)⁻¹ ∈ R' := by
  have hmem : ∀ Q : E[X], (∀ n, Q.coeff n ∈ R) → aeval u Q ∈ R' := by
    intro Q hQ
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hC.algebraMap_mem (hQ i)) (pow_mem hC.mem_var i)
  have hr : aeval u G.divX ∈ R' := hmem _ fun n => by rw [coeff_divX]; exact hc (n + 1)
  refine ⟨hmem G hc, ?_⟩
  have hunit := hC.isUnit_one_add ⟨_, hr⟩
  have heq : aeval u G = ((1 + ⟨u, hC.mem_var⟩ * ⟨_, hr⟩ : R') : F) := by
    conv_lhs => rw [← X_mul_divX_add G]
    rw [h0, map_add, map_mul, aeval_X, aeval_C, map_one]
    push_cast
    ring
  rw [heq]
  exact inv_mem_of_isUnit hunit

variable {V : ValuationSubring F}

/-- **Theorem 9.98.11, case `n = 1`** (Volume 9 of the handbook). Let `E` have M for the restriction of `V`, let `t ∈ F` be transcendental over `E` with `F = E(t)`, and let `a, d ∈ E` with `d ≠ 0` and `v((t - a)/d) < 1`. Let `Σ` be a finite set of nonzero elements of `F`, with `s = P₁(t)/P₂(t)` for each `s ∈ Σ`, such that `P₁` and `P₂` are good for the shift (`IsShiftGood`). Then there is a state of `F` in which each element of `Σ` is a monomial and `Σ` is totally ordered by divisibility.

The proof is the one of the handbook. M(`E`) applied to the values `P(a)` and to the coefficients of the polynomials `G_P` gives a state `(R₁, D₁)` of `E` in which the values `P(a)` are monomials and totally ordered by divisibility, and rule (C) puts the coefficients of `G_P` in `R₁`. The chart `B = R₁[u]` localized, with `u = (t - a)/d` (Lemma 3.45.17), is a state of `F`, and `P(t) = P(a) G_P(u)` with `G_P(u)` a unit of `B`. -/
theorem exists_state_of_shift (hM : HasPropertyM k (V.comap (algebraMap E F))) {t : F}
    (ht : Transcendental E t) (htop : IntermediateField.adjoin E {t} = ⊤) {a d : E} (hd : d ≠ 0)
    (hu : V.valuation ((t - algebraMap E F a) / algebraMap E F d) < 1) (S : Finset F)
    (num den : F → E[X]) (hnd : ∀ s ∈ S, s = aeval t (num s) / aeval t (den s))
    (hnum : ∀ s ∈ S, IsShiftGood (V.comap (algebraMap E F)) a d (num s))
    (hden : ∀ s ∈ S, IsShiftGood (V.comap (algebraMap E F)) a d (den s)) :
    ∃ (A : Subalgebra k F) (D : Finset A), IsState V A D ∧ (∀ s ∈ S, IsMonomial A D s) ∧
      IsTotallyOrderedByDivisibility A S := by
  classical
  set V' := V.comap (algebraMap E F) with hV'
  set Z : Finset E[X] := S.image num ∪ S.image den ∪
    (S ×ˢ S).image (fun p => num p.1 * den p.2) with hZ
  have hnumZ : ∀ s ∈ S, num s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  have hdenZ : ∀ s ∈ S, den s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  have hprodZ : ∀ s ∈ S, ∀ s' ∈ S, num s * den s' ∈ Z := fun s hs s' hs' => by
    rw [hZ]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, s'), Finset.mk_mem_product hs hs', rfl⟩)
  have hgood : ∀ g ∈ Z, IsShiftGood V' a d g := by
    intro g hg
    rw [hZ, Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hnum s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hden s hs
    · obtain ⟨⟨s, s'⟩, hp, rfl⟩ := Finset.mem_image.mp hg
      rw [Finset.mem_product] at hp
      exact (hnum s hp.1).mul (hden s' hp.2)
  -- The coefficients of the polynomials `G_P`.
  set Y : Finset E := Z.biUnion fun g => (shiftPoly g a d).support.image (shiftPoly g a d).coeff
    with hY
  set T : Finset E := insert 1 (Z.image (fun g => g.eval a) ∪ Y) with hT
  have hT0 : ∀ x ∈ T, x ≠ 0 := by
    intro x hx
    rw [hT, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact one_ne_zero
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact (hgood g hg).1
    · obtain ⟨g, -, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact mem_support_iff.mp hn
  have h1T : (1 : E) ∈ T := Finset.mem_insert_self _ _
  have hevT : ∀ g ∈ Z, g.eval a ∈ T := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
  -- Step 1: M(`E`).
  obtain ⟨A₀, D₀, h₀⟩ := hM.1
  obtain ⟨R, D, hlater, hmonoE, hordE⟩ := hM.2 A₀ D₀ h₀ T hT0
  have hE := hlater.1
  have hcoeff : ∀ g ∈ Z, ∀ n, (shiftPoly g a d).coeff n ∈ R := by
    intro g hg n
    by_cases hn : (shiftPoly g a d).coeff n = 0
    · rw [hn]; exact zero_mem _
    have hnT : (shiftPoly g a d).coeff n ∈ T := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ (mem_support_iff.mpr hn)⟩))
    exact hE.mem_of_dividesIn ((hgood g hg).2 n) hn (hordE _ hnT 1 h1T)
  -- Step 2: the chart.
  set u := (t - algebraMap E F a) / algebraMap E F d with hu_def
  obtain ⟨R', ι, hC⟩ := T5ChartState.exists_isChart hE (transcendental_shift ht a hd) hu
    (adjoin_shift_eq_top htop a hd)
  have hR : ∀ x ∈ R, algebraMap E F x ∈ R' := fun x hx => hC.algebraMap_mem hx
  have hD : ∀ x ∈ D, ∃ y ∈ D.image ι, (y : F) = algebraMap E F x :=
    fun x hx => ⟨ι x, Finset.mem_image_of_mem _ hx, hC.coe_map x⟩
  have hd' : algebraMap E F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have htu : t = algebraMap E F a + algebraMap E F d * u := by
    rw [hu_def]
    field_simp
    ring
  -- Step 3: each `g(t)` is `g(a)` times a unit of the chart.
  have hU : T9Steps.IsUnitFactor R' t Z a := by
    intro g hg
    have ha := (hgood g hg).1
    have hg0 : g ≠ 0 := fun h0 => ha (by rw [h0, eval_zero])
    have hφ : algebraMap E F (g.eval a) ≠ 0 := (_root_.map_ne_zero _).2 ha
    have heq : aeval t g / algebraMap E F (g.eval a) = aeval u (shiftPoly g a d) := by
      rw [div_eq_iff hφ, htu, ← aeval_shiftPoly ha d u, mul_comm]
    obtain ⟨hm, hi⟩ := aeval_mem_and_inv_mem hC (coeff_zero_shiftPoly d ha) (hcoeff g hg)
    refine ⟨ha, fun h0 => ht ⟨g, hg0, h0⟩, ?_, ?_⟩
    · rw [heq]; exact hm
    · rw [heq]; exact hi
  have hmono : ∀ g ∈ Z, IsMonomial R D (g.eval a) := fun g hg => hmonoE _ (hevT g hg)
  have hcomp : ∀ g ∈ Z, ∀ g' ∈ Z,
      DividesIn R (g.eval a) (g'.eval a) ∨ DividesIn R (g'.eval a) (g.eval a) :=
    fun g hg g' hg' => hordE _ (hevT g hg) _ (hevT g' hg')
  obtain ⟨hmS, hoS⟩ := T9Steps.isMonomial_and_isTotallyOrdered hC.isState hR hD hU hmono hcomp
    num den hnd hnumZ hdenZ hprodZ
  exact ⟨R', D.image ι, hC.isState, hmS, hoS⟩

end DegreeOne

end T5CapturedRoot

end Singularity
