/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Chart.RescaledRoot
import Singularity.Monomialization.OneVariable.Cases
import Singularity.Monomialization.OneVariable.Conjugates
import Singularity.Monomialization.OneVariable.Progress
import Singularity.Monomialization.OneVariable.Smallness

/-!
# Descent from `l(a)`

Lemma 15.5.2 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`, for `Ω` algebraically closed: small resolving charts over `l(a)`, in which `U^q - a` is a multiple of a monomial `β` with `|β| < ρ`, give `RC(l, U, ψ)`, when `a` is an isolated simple root at radius `ρ` of its minimal polynomial `f` over `l`, and `f` is also its minimal polynomial over `l^h`.

The proof is the book's. Step 1 bounds the coefficients of `f` by Proposition 13.3.2 (H3). Step 2 takes a chart `S` of `l` and the affine model `A' = D_0[a]` of `l(a)`. Step 3 takes a chart `C'` over `l(a)` from the hypothesis. Step 4 refines `C'` so that the Hasse ratios `η_i = (U^q - a)^(i-1) f^[i](a) / f'(a)` are multiples of the full monomial; this uses the bound `|f^[i](a)| ρ^(i-1) ≤ |f'(a)|` of Definition 15.4.1. Step 5 descends to a chart `C` of `l(U)` by Proposition 13.3.4(c), which needs `[l(U)(a) : l(U)] = deg f`: the monic factors of `f` over `l(U)` have coefficients algebraic over `l`, and `l` is algebraically closed in `l(U)`. Step 6 checks that `C` is a resolving chart, small for `h`.

## Main results

* `IsIsolatedSimpleRoot.taylor_eq`: the product formula of Definition 15.4.1, `f(a + X) = f'(a) X ∏ (1 + X / (a - a'))` over the other roots `a'`.
* `IsIsolatedSimpleRoot.absVal_hasseDeriv_mul_pow_le`: `|f^[i](a)| ρ^(i-1) ≤ |f'(a)|` for an isolated simple root `a` at radius `ρ`.
* `absVal_coeff_minpoly_le_one`: Step 1 of the proof of Lemma 15.5.2.
* `mem_of_isAlgebraic_of_mem_adjoinOne`: `l` is algebraically closed in `l(U)` for `U` transcendental over `l`.
* `natDegree_minpoly_eq_relfinrank`: `[l(U)(a) : l(U)] = [l(a) : l]` for `U` transcendental over `l`.
* `IsSmallFor.of_ring_le`: smallness passes to a refinement in which the old full monomial is adapted.
* `exists_data_resolvingChart_of_adjoin`: Lemma 15.5.2 pointwise, for one `h`, `A` and `Ψ`, with the model `A'` and the set `Ψ'` over `l(a)` at which a chart is needed.
* `resolvingChartsExist_of_adjoin`: Lemma 15.5.2.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Hasse

/-- Multiplying by a linear factor `X - x` with `ρ ≤ |x|` keeps the bound `|P_j| ρ^j ≤ |P_0|`. -/
theorem absVal_coeff_mul_X_sub_C_le {P : (HahnSeries ℝ κ)[X]} {ρ : ℝ≥0} {x : HahnSeries ℝ κ}
    (hP : ∀ j, absVal (P.coeff j) * ρ ^ j ≤ absVal (P.coeff 0)) (hx : ρ ≤ absVal x) (j : ℕ) :
    absVal ((P * (X - C x)).coeff j) * ρ ^ j ≤ absVal ((P * (X - C x)).coeff 0) := by
  have h0 : absVal ((P * (X - C x)).coeff 0) = absVal (P.coeff 0) * absVal x := by
    simp [mul_coeff_zero]
  rcases j with _ | j
  · simp
  rw [coeff_mul_X_sub_C, h0]
  refine (mul_le_mul_of_nonneg_right (Valuation.map_sub _ _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  refine max_le ?_ ?_
  · rw [pow_succ, ← mul_assoc]
    exact mul_le_mul' (hP j) hx
  · rw [map_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hP (j + 1)) zero_le

/-- A product `c ∏ (X - x)` over linear factors with `ρ ≤ |x|` has `|P_j| ρ^j ≤ |P_0|`. -/
theorem absVal_coeff_C_mul_prod_le (c : HahnSeries ℝ κ) {ρ : ℝ≥0} (s : Multiset (HahnSeries ℝ κ))
    (hs : ∀ x ∈ s, ρ ≤ absVal x) (j : ℕ) :
    absVal ((C c * (s.map fun x => X - C x).prod).coeff j) * ρ ^ j ≤
      absVal ((C c * (s.map fun x => X - C x).prod).coeff 0) := by
  induction s using Multiset.induction_on generalizing j with
  | empty => rcases j with _ | j <;> simp [coeff_C]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (X - C x)]
    exact absVal_coeff_mul_X_sub_C_le (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      (hs x (Multiset.mem_cons_self x s)) j

open Classical in
/-- Definition 15.4.1, the Taylor expansion at an isolated simple root, for `Ω` algebraically closed: `f(a + X) = Q X` with `Q = c ∏ (X - (a' - a))` over the other roots `a'` of `f`, `c` the leading coefficient, `Q(0) = f'(a)`, and no other root equals `a`. -/
theorem IsIsolatedSimpleRoot.taylor_eq_mul_X [IsAlgClosed (HahnSeries ℝ κ)]
    {f : (HahnSeries ℝ κ)[X]} {a : HahnSeries ℝ κ} {ρ : ℝ≥0} (h : IsIsolatedSimpleRoot f a ρ) :
    taylor a f = C f.leadingCoeff *
        (((f.roots.erase a).map (· - a)).map fun x => X - C x).prod * X ∧
      (C f.leadingCoeff * (((f.roots.erase a).map (· - a)).map fun x => X - C x).prod).coeff 0 =
        f.derivative.eval a ∧
      ∀ r ∈ f.roots.erase a, r ≠ a := by
  obtain ⟨-, hf0, hfa, hf'a, -⟩ := h
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hf0).2 hfa)
  have hse : f.roots.erase a = s := by rw [hs, Multiset.erase_cons_head]
  rw [hse]
  set Q := C f.leadingCoeff * ((s.map (· - a)).map fun x => X - C x).prod
  have ht : taylor a f = Q * X := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits f).natDegree_eq_card_roots.symm, hs]
    rw [taylor_apply, mul_comp, C_comp, multiset_prod_comp, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons]
    have hX : ∀ x, X + C a - C x = X - C (x - a) := fun x => by rw [C_sub]; ring
    simp only [Q, Multiset.map_map, Function.comp_def, sub_comp, X_comp, C_comp, hX, sub_self,
      map_zero, sub_zero]
    ring
  have hQ0 : Q.coeff 0 = f.derivative.eval a := by
    rw [← taylor_coeff_one, ht, ← coeff_mul_X]
  refine ⟨ht, hQ0, ?_⟩
  rintro r hr rfl
  apply hf'a
  rw [← hQ0, ← X_dvd_iff]
  refine dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map.2 ⟨0, ?_, by simp⟩)) _
  exact Multiset.mem_map.2 ⟨r, hr, sub_self r⟩

open Classical in
/-- Definition 15.4.1, the product formula: if `a` is an isolated simple root of `f` and `Ω` is algebraically closed, then `f(a + X) = f'(a) X ∏ (1 + X / (a - a'))` over the other roots `a'` of `f`, with multiplicity. -/
theorem IsIsolatedSimpleRoot.taylor_eq [IsAlgClosed (HahnSeries ℝ κ)]
    {f : (HahnSeries ℝ κ)[X]} {a : HahnSeries ℝ κ} {ρ : ℝ≥0} (h : IsIsolatedSimpleRoot f a ρ) :
    taylor a f = C (f.derivative.eval a) * X *
      ((f.roots.erase a).map fun r => 1 + C (a - r)⁻¹ * X).prod := by
  obtain ⟨ht, hQ0, hsa⟩ := h.taylor_eq_mul_X
  set P := ((f.roots.erase a).map fun r => 1 + C (a - r)⁻¹ * X).prod
  have hP : (((f.roots.erase a).map (· - a)).map fun x => X - C x).prod =
      C ((f.roots.erase a).map fun r => a - r).prod * P := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
    have hne : a - r ≠ 0 := sub_ne_zero.2 (hsa r hr).symm
    simp only [Function.comp_apply]
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, one_mul]
    simp only [C_sub]
    ring
  have hP0 : P.coeff 0 = 1 := by
    simp [P, coeff_zero_eq_eval_zero, eval_multiset_prod]
  rw [hP, ← mul_assoc, ← C_mul] at ht hQ0
  rw [mul_coeff_zero, coeff_C_zero, hP0, mul_one] at hQ0
  rw [ht, hQ0]
  ring

/-- Definition 15.4.1, the Hasse bound: if `a` is an isolated simple root of `f` at radius `ρ` and `Ω` is algebraically closed, then `|f^[i](a)| ρ^(i-1) ≤ |f'(a)|` for `i ≥ 1`. The Taylor expansion of `f` at `a` is `c X ∏ (X - (a' - a))` over the other roots `a'`, and `|a' - a| ≥ ρ`. -/
theorem IsIsolatedSimpleRoot.absVal_hasseDeriv_mul_pow_le [IsAlgClosed (HahnSeries ℝ κ)]
    {f : (HahnSeries ℝ κ)[X]} {a : HahnSeries ℝ κ} {ρ : ℝ≥0} (h : IsIsolatedSimpleRoot f a ρ)
    {i : ℕ} (hi : 1 ≤ i) :
    absVal ((hasseDeriv i f).eval a) * ρ ^ (i - 1) ≤ absVal (f.derivative.eval a) := by
  classical
  obtain ⟨ht, hQ0, hsa⟩ := h.taylor_eq_mul_X
  obtain ⟨-, -, -, -, hiso⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel, ← taylor_coeff, ht, coeff_mul_X, ← hQ0]
  refine absVal_coeff_C_mul_prod_le _ _ (fun x hx => ?_) n
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  exact hiso r (Multiset.mem_of_mem_erase hr) (hsa r hr)

end Hasse

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ}

/-- An element integral over `F` is integral over every subfield `F' ⊇ F` of `Ω`. -/
theorem isIntegral_of_le {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F')
    {x : HahnSeries ℝ κ} (hx : IsIntegral F x) : IsIntegral F' x :=
  ⟨_, (minpoly.monic hx).map (IntermediateField.inclusion h : F →+* F'), by
    rw [← aeval_def, aeval_map_inclusion, minpoly.aeval]⟩

/-- Step 1 of the proof of Lemma 15.5.2, for `Ω` algebraically closed: if `a` is separable over `l` with the same minimal polynomial `f` over `l` and over `l^h`, and `|a| ≤ 1`, then the coefficients of `f` have absolute value at most `1`. The roots of `f` are the `l^h`-conjugates of `a`, of absolute value `|a|` by Proposition 13.3.2 (H3). -/
theorem absVal_coeff_minpoly_le_one [IsAlgClosed (HahnSeries ℝ κ)] (ha : IsSeparable l a)
    (hdeg : (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree)
    (ha1 : absVal a ≤ 1) (i : ℕ) : absVal ((minpoly l a).coeff i : HahnSeries ℝ κ) ≤ 1 := by
  have hle := le_henselizationIn l
  have hai := ha.isIntegral
  set f := (minpoly l a).map (algebraMap l (HahnSeries ℝ κ))
  have hfm : f.Monic := (minpoly.monic hai).map _
  have hmap : (minpoly l a).map (IntermediateField.inclusion hle : l →+* henselizationIn l) =
      minpoly (henselizationIn l) a := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral_of_le hle hai)) ((minpoly.monic hai).map _)
      (minpoly.dvd _ a (by rw [aeval_map_inclusion]; exact minpoly.aeval l a)) ?_
    rw [natDegree_map, hdeg]
  have hsep : IsSeparable (henselizationIn l) a := mem_separableClosure_iff.1
    (mem_separableClosure_of_le hle (mem_separableClosure_iff.2 ha))
  have hroot : ∀ r ∈ f.roots, absVal r ≤ 1 := fun r hr => by
    have hr' : aeval r (minpoly (henselizationIn l) a) = 0 := by
      rw [← hmap, aeval_map_inclusion, aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hfm.ne_zero).1 hr
    have := absVal_aeval_eq_of_isConjRoot_henselizationIn l hsep
      (isConjRoot_of_aeval_eq_zero hsep.isIntegral hr') X
    rw [aeval_X, aeval_X] at this
    rw [this]
    exact ha1
  have h := coeff_prod_X_sub_C_mem_integer f.roots (fun x => x) hroot i
  rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfm
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm, coeff_map] at h
  exact h

/-- The subfield `l` is algebraically closed in `l(U)` for `U` transcendental over `l`: an element `c = p(U)/q(U)` of `l(U)` algebraic over `l` and not in `l` would make `p - c q` a non-zero polynomial over `l(c)` vanishing at `U`, and `U` algebraic over `l`. -/
theorem mem_of_isAlgebraic_of_mem_adjoinOne (hU : Transcendental l U) {c : HahnSeries ℝ κ}
    (hc : c ∈ adjoinOne l U) (hca : IsAlgebraic l c) : c ∈ l := by
  obtain ⟨p, q, rfl⟩ := exists_eq_div_of_mem_adjoinOne hc
  by_cases hq : aeval U q = 0
  · rw [hq, div_zero]
    exact zero_mem l
  by_contra hcl
  set c := aeval U p / aeval U q
  set ι := (IntermediateField.inclusion (le_adjoinOne l c) : l →+* adjoinOne l c)
  set P := p.map ι - C ⟨c, mem_adjoinOne_self⟩ * q.map ι
  have hP0 : P ≠ 0 := by
    intro hP
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq (map_zero _)
    set i := q.natDegree
    have := congrArg (fun g => ((g.coeff i : adjoinOne l c) : HahnSeries ℝ κ)) hP
    simp only [P, ι, coeff_sub, coeff_C_mul, coeff_map, coeff_zero, ZeroMemClass.coe_zero,
      AddSubgroupClass.coe_sub, MulMemClass.coe_mul, sub_eq_zero] at this
    have hi' : (q.coeff i : HahnSeries ℝ κ) ≠ 0 := fun h0 =>
      leadingCoeff_ne_zero.2 hq0 (Subtype.ext h0)
    refine hcl ?_
    rw [eq_div_of_mul_eq hi' this.symm]
    exact div_mem (p.coeff i).2 (q.coeff i).2
  refine hU (isAlgebraic_trans (le_adjoinOne l c) (fun _ hy => isAlgebraic_of_mem_adjoinOne hca hy)
    ⟨P, hP0, ?_⟩)
  simp only [P, map_sub, map_mul, aeval_C, IntermediateField.algebraMap_apply, ι,
    aeval_map_inclusion]
  rw [div_mul_cancel₀ _ hq, sub_self]

/-- For `U` transcendental over `l` and `a` integral over `l`, the minimal polynomial of `a` over `l` has degree `[l(U)(a) : l(U)]`: a monic factor of it over `l(U)` has coefficients integral over `l`, hence in `l`. -/
theorem natDegree_minpoly_eq_relfinrank (hU : Transcendental l U) (ha : IsIntegral l a) :
    ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))).natDegree =
      (adjoinOne l U).relfinrank (adjoinOne (adjoinOne l U) a) := by
  set K := adjoinOne l U
  have hle := le_adjoinOne l U
  have haK : IsIntegral K a := isIntegral_of_le hle ha
  rw [relfinrank_adjoinOne haK, natDegree_map]
  refine le_antisymm ?_ (natDegree_minpoly_le_of_le hle ha)
  set q := (minpoly K a).map (algebraMap K (HahnSeries ℝ κ))
  have hqm : q.Monic := (minpoly.monic haK).map _
  have hdvd : q ∣ (minpoly l a).map (algebraMap l (HahnSeries ℝ κ)) := by
    have h := Polynomial.map_dvd (algebraMap K (HahnSeries ℝ κ))
      (minpoly.dvd K a (by rw [aeval_map_inclusion]; exact minpoly.aeval l a) :
        minpoly K a ∣ (minpoly l a).map (IntermediateField.inclusion hle : l →+* K))
    rwa [map_map] at h
  have hlifts : q ∈ lifts (algebraMap l (HahnSeries ℝ κ)) := by
    refine (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, ?_⟩, rfl⟩
    refine mem_of_isAlgebraic_of_mem_adjoinOne hU ?_
      (isIntegral_coeff_of_dvd _ q (minpoly.monic ha) hqm hdvd n).isAlgebraic
    rw [coeff_map]
    exact (minpoly K a |>.coeff n).2
  obtain ⟨p', hp', hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic hlifts hqm
  have h := minpoly.min l a hmon (by
    rw [aeval_def, eval₂_eq_eval_map, hp', eval_map, ← aeval_def, minpoly.aeval])
  rw [← natDegree_map (algebraMap K (HahnSeries ℝ κ)), ← hdeg]
  exact natDegree_le_natDegree h

/-- Smallness passes to a chart of the same field whose ring contains `R_C` and in which the full monomial of `C` is adapted. -/
theorem IsSmallFor.of_ring_le {L : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ}
    (hC : IsMonomialChart L C) (hC' : IsMonomialChart L C') (hR : C.ring ≤ C'.ring)
    (hz : IsAdapted C' (∏ i, C.z i)) {f : HahnSeries ℝ κ} (hf : IsSmallFor C f) :
    IsSmallFor C' f := by
  unfold IsSmallFor at hf ⊢
  by_cases hr : C.r = 0
  · have hr' : C'.r = 0 := by
      rw [← hr]
      exact_mod_cast hC'.r_eq.trans hC.r_eq.symm
    have h1 : ∀ C : Chart k κ, C.r = 0 → ∏ i, C.z i = 1 := fun C h => by
      have : IsEmpty (Fin C.r) := by rw [h]; infer_instance
      exact Finset.prod_of_isEmpty _
    rw [h1 C' hr']
    rw [h1 C hr] at hf
    exact hR hf
  · have hz1 : absVal (∏ i, C.z i) < 1 := by
      have i : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr⟩
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one fun j _ =>
        (hC.absVal_z_lt_one j).le)).trans_lt (hC.absVal_z_lt_one i)
    have hz0 : ∏ i, C.z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC.z_ne_zero i
    rw [← div_mul_div_cancel₀ hz0]
    exact mul_mem (hR hf) (hz.2.2 hz1)

/-- **Lemma 15.5.2**, descent from `l(a)`, pointwise, for `Ω` algebraically closed: let `(l, U)` be a state such that `l` has LM, and `ψ ∈ l[Y]`. Let `a ∈ Ω` be separable over `l`, with the same minimal polynomial `f` over `l` and over `l^h`. Let `ρ ≤ 1` be such that `a` is an isolated simple root of `f` at radius `ρ`, and let `q` be such that `|U^q - a| < ρ`. Then for every `h ∈ l[Y]` small integral at `U`, every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are an affine model `A'` of `l(a)` and a finite `Ψ' ⊆ l(a)^×` such that a resolving chart `C'` for `(l(a), U, ψ; A', Ψ')`, small for `h`, with a monomial `β` of `C'` such that `|β| < ρ` and `(U^q - a) / β ∈ R_{C'}`, gives a resolving chart for `(l, U, ψ; A, Ψ)` small for `h`. Here `A' = D₀[a]`, for `D₀` generated by `A`, the model of a chart of `l` and the coefficients of `f`. -/
theorem exists_data_resolvingChart_of_adjoin [IsAlgClosed (HahnSeries ℝ κ)]
    (hs : IsState l U) (hLM : HasLM l) {ψ : l[X]}
    (ha : IsSeparable l a)
    (hdeg : (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree) {ρ : ℝ≥0}
    (hρ : ρ ≤ 1)
    (hiso : IsIsolatedSimpleRoot ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))) a ρ)
    {q : ℕ} (hUa : absVal (U ^ q - a) < ρ) {h : l[X]} (hh : IsSmallIntegral l U h)
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn l A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ (A' : Subalgebra k (HahnSeries ℝ κ)) (Ψ' : Finset (HahnSeries ℝ κ)),
      IsAffineModelIn (adjoinOne l a) A' ∧ (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) ∧
      ∀ (C' : Chart k κ) (β : HahnSeries ℝ κ),
        IsResolvingChart (adjoinOne l a) U
          (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a))
          A' Ψ' C' →
        IsSmallFor C' (aeval U h) → IsMonomial C' β → absVal β < ρ →
        (U ^ q - a) / β ∈ C'.ring →
        ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C ∧ IsSmallFor C (aeval U h) := by
  classical
  set f := (minpoly l a).map (algebraMap l (HahnSeries ℝ κ))
  have hai := ha.isIntegral
  have hfm : f.Monic := (minpoly.monic hai).map _
  have hlU := le_adjoinOne l U
  have hla := le_adjoinOne l a
  have hne : ∀ {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {β : HahnSeries ℝ κ},
      IsMonomialChart L C →
      IsMonomial C β → β ≠ 0 := by
    rintro L C _ hCm ⟨e, he, m, rfl⟩
    exact mul_ne_zero he.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hCm.z_ne_zero i))
  -- Step 1: `|a| ≤ 1`, and the coefficients of `f` have absolute value at most `1`.
  have ha1 : absVal a ≤ 1 := by
    rw [← sub_sub_cancel (U ^ q) a]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hUa.le.trans hρ))
    rw [map_pow]
    exact pow_le_one₀ zero_le hs.absVal_le_one
  have hfc : ∀ i, f.coeff i ∈ l ∧ absVal (f.coeff i) ≤ 1 := fun i => by
    rw [coeff_map]
    exact ⟨((minpoly l a).coeff i).2, absVal_coeff_minpoly_le_one ha hdeg ha1 i⟩
  -- Step 2: a chart `S` of `l` and the affine model `A' = D₀[a]` of `l(a)`.
  set Ψh : Finset (HahnSeries ℝ κ) := h.coeffs.image (↑)
  have hΨh : ∀ g ∈ Ψh, g ∈ l ∧ g ≠ 0 := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨(h.coeff n).2, by simpa using mem_support_iff.1 hn⟩
  obtain ⟨S, hS, hSA, hSΨ⟩ := hLM A hA (Ψ ∪ f.coeffs ∪ Ψh) (by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · exact hΨ g hg
      · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hg
        exact ⟨(hfc n).1, mem_support_iff.1 hn⟩
    · exact hΨh g hg)
  have hSm : ∀ x ∈ S.model, absVal x ≤ 1 := hS.model.2.2.2
  set D₀ := S.model ⊔ A ⊔ Algebra.adjoin k (f.coeffs : Set (HahnSeries ℝ κ))
  have hAD₀ : A ≤ D₀ := le_sup_right.trans le_sup_left
  have hSD₀ : S.model ≤ D₀ := le_sup_left.trans le_sup_left
  have hD₀S : D₀ ≤ S.ring := sup_le (sup_le (fun x hx => mem_localRing_of_mem hx)
    fun x hx => hSA.1 hx) (Algebra.adjoin_le fun x hx => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
      exact (hSΨ _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))).2.1 (hfc n).2)
  have hD₀l : D₀ ≤ l.toSubalgebra := sup_le (sup_le (fun x hx => hS.model.2.1 hx)
    fun x hx => hA.2.1 hx) (Algebra.adjoin_le fun x hx => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
      exact (hfc n).1)
  have hD₀ : IsAffineModelIn l D₀ := by
    refine ⟨(hS.model.1.sup hA.1).sup (Subalgebra.fg_adjoin_finset _), fun x hx => hD₀l hx,
      fun g hg => ?_, fun x hx => absVal_le_one_of_mem_localRing hSm (hD₀S hx)⟩
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hA.2.2.1 g hg
    exact ⟨x, hAD₀ hx, y, hAD₀ hy, hy0, rfl⟩
  -- Step 3: a chart `C'` over `l(a)`, in which `Ψ`, the coordinates of `S`, the coefficients
  -- of `h`, `f'(a)` and the non-zero Hasse derivatives `f^[i](a)` are adapted monomials.
  have hcoeff : ∀ i j, (hasseDeriv i f).coeff j ∈ adjoinOne l a := fun i j => by
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem _ _) (hla (hfc _).1)
  have heval : ∀ i, (hasseDeriv i f).eval a ∈ adjoinOne l a := fun i => by
    rw [eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (hcoeff i j) (pow_mem mem_adjoinOne_self j)
  have hf' : f.derivative.eval a ∈ adjoinOne l a := by
    rw [← hasseDeriv_one']
    exact heval 1
  set H := (Finset.range (f.natDegree + 1)).filter fun i => (hasseDeriv i f).eval a ≠ 0
  set Ψ' := Ψ ∪ Finset.univ.image S.z ∪ Ψh ∪
    insert (f.derivative.eval a) (H.image fun i => (hasseDeriv i f).eval a)
  have hΨΨ' : ∀ g ∈ Ψ, g ∈ Ψ' := fun g hg =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
  have hSΨ' : ∀ i, S.z i ∈ Ψ' := fun i => Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hf'Ψ' : f.derivative.eval a ∈ Ψ' := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hHΨ' : ∀ i ∈ H, (hasseDeriv i f).eval a ∈ Ψ' := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine ⟨_, Ψ', isAffineModelIn_adjoin_insert hD₀ ha1, ?_,
    fun C' β hC' hC'h hβ hβρ hUβ => ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 hg with hg | hg
        · exact (hΨ g hg).imp_left (hla ·)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
          exact ⟨hla (hS.model.localRing_subset (hS.z_mem i)), hS.z_ne_zero i⟩
      · exact (hΨh g hg).imp_left (hla ·)
    · rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨hf', hiso.2.2.2.1⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact ⟨heval i, (Finset.mem_filter.1 hi).2⟩
  have hz' := hC'.isMonomialChart.z_ne_zero
  have hβ0 : β ≠ 0 := hne hC'.isMonomialChart hβ
  -- Step 4: refine `C'` so that the quotients `β^(i-1) f^[i](a) / f'(a)` are adapted; the Hasse
  -- ratios are then multiples of the full monomial.
  set m : ℕ → HahnSeries ℝ κ := fun i => β ^ (i - 1) * (hasseDeriv i f).eval a / f.derivative.eval a
  obtain ⟨C'', hC'', hR, hΘ⟩ := hC'.exists_refine (insert (∏ i, C'.z i) (H.image m)) (by
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact isMonomial_prod hz' _ fun i _ => isMonomial_z i
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      simp only [m, div_eq_mul_inv]
      exact isMonomial_mul hz' (isMonomial_mul hz' (isMonomial_pow hz' hβ _)
        (hC'.isAdapted _ (hHΨ' i hi)).1) (isMonomial_inv (hC'.isAdapted _ hf'Ψ').1))
  have hm := hC''.isMonomialChart
  have hsmall : IsSmallFor C'' (aeval U h) :=
    hC'h.of_ring_le hC'.isMonomialChart hm hR (hΘ _ (Finset.mem_insert_self _ _))
  have hη : ∀ i, 2 ≤ i → i ≤ f.natDegree → (U ^ q - a) ^ (i - 1) * (hasseDeriv i f).eval a /
      f.derivative.eval a / ∏ j, C''.z j ∈ C''.ring := by
    intro i hi hin
    by_cases h0 : (hasseDeriv i f).eval a = 0
    · simp [h0]
    have hiH : i ∈ H := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hin), h0⟩
    have hmi : absVal (m i) < 1 := by
      simp only [m, map_div₀, map_mul, map_pow]
      rw [div_lt_one ((Valuation.pos_iff _).2 hiso.2.2.2.1)]
      calc absVal β ^ (i - 1) * absVal ((hasseDeriv i f).eval a)
          < ρ ^ (i - 1) * absVal ((hasseDeriv i f).eval a) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hβρ zero_le (by omega))
              ((Valuation.pos_iff _).2 h0)
        _ ≤ absVal (f.derivative.eval a) := by
            rw [mul_comm]
            exact hiso.absVal_hasseDeriv_mul_pow_le (by omega)
    have hmz := (hΘ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m hiH))).2.2 hmi
    rw [show (U ^ q - a) ^ (i - 1) * (hasseDeriv i f).eval a / f.derivative.eval a /
        ∏ j, C''.z j = ((U ^ q - a) / β) ^ (i - 1) * (m i / ∏ j, C''.z j) by
      simp only [m, div_pow]
      field_simp]
    exact mul_mem (pow_mem (hR hUβ) _) hmz
  -- Step 5: descent to a chart `C` of `K = l(U)` with monomial denominators over `D = D₀[U]`,
  -- by Proposition 13.3.4(c).
  set D := Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) with hD
  have hD₀D : D₀ ≤ D := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hDfg : D.FG := by
    obtain ⟨t, ht⟩ := hD₀.1
    refine ⟨insert U t, ?_⟩
    rw [hD, Finset.coe_insert, ← ht, Algebra.adjoin_insert_adjoin]
  have hDK : (D : Set (HahnSeries ℝ κ)) ⊆ adjoinOne l U := by
    refine Algebra.adjoin_le (S := (adjoinOne l U).toSubalgebra) ?_
    rintro x (rfl | hx)
    · exact mem_adjoinOne_self
    · exact hlU (hD₀l hx)
  have hfD : ∀ i, f.coeff i ∈ D := fun i => by
    by_cases h0 : f.coeff i = 0
    · rw [h0]
      exact zero_mem D
    · exact hD₀D (le_sup_right (a := S.model ⊔ A)
        (Algebra.subset_adjoin (coeff_mem_coeffs h0)))
  have hden : HasMonomialDenominators C''
      (Algebra.adjoin k (insert a (D : Set (HahnSeries ℝ κ)))) := by
    have := hC''.hasMonomialDenominators
    rw [Algebra.adjoin_insert_adjoin, Set.insert_comm, ← Algebra.adjoin_insert_adjoin] at this
    exact this
  obtain ⟨-, -, C, hCm, hCD, -, -, htr⟩ := exists_isMonomialChart_rescaledRoot
    (isFunctionFieldIn_adjoinOne hs.isFunctionFieldIn U) hDfg hDK hfm hfD hiso.2.2.1
    (natDegree_minpoly_eq_relfinrank hs.transcendental hai)
    (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) q)
    (by rw [adjoinOne_comm]; exact hm) hden (hC''.isAdapted _ hf'Ψ').1 hη
  -- Step 6: `C` is a resolving chart for `(l, U, ψ; A, Ψ)`, small for `h`.
  have hCmod : ∀ x ∈ C.model, absVal x ≤ 1 := hCm.model.2.2.2
  have hz := hCm.z_ne_zero
  have haevalK : ∀ g : l[X], aeval U g ∈ adjoinOne l U := fun g => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact mul_mem (hlU (g.coeff i).2) (pow_mem mem_adjoinOne_self i)
  refine ⟨C, ⟨hCm, ?_, fun g hg => (htr g (hlU (hΨ g hg).1)).2.1.2 (hC''.isAdapted g (hΨΨ' g hg)),
    ?_, fun hU => ?_⟩, (htr _ (haevalK h)).2.2.2 hsmall⟩
  · -- Monomial denominators over `A[U]`, through `D`.
    have hSC : S.ring ≤ C.ring := localRing_le_localRing fun x hx => hCD.1 (hD₀D (hSD₀ hx))
    have hSz : ∀ i, IsMonomial C (S.z i) := fun i =>
      (htr _ (hlU (hS.model.localRing_subset (hS.z_mem i)))).1.2 (hC''.isAdapted _ (hSΨ' i)).1
    have hAU : Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) ≤ D :=
      Algebra.adjoin_mono (Set.insert_subset_insert fun x hx => hAD₀ hx)
    refine hasMonomialDenominators_trans hz
      (A := (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))).toSubring)
      (fun x hx => hCD.1 (hAU hx)) hCD fun d hd => ?_
    have hd' : d ∈ Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) := hd
    clear hd
    induction hd' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, one_mem _, isMonomial_one, by
          rw [mul_one]
          exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      · obtain ⟨b, hbA, hb, hxb⟩ := hSA.2 x (hD₀S hx)
        exact ⟨b, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hbA),
          isMonomial_of_subchart hSm hCmod hz hSC hSz hb,
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ hxb)⟩
    | algebraMap c =>
      exact ⟨1, one_mem _, isMonomial_one, by
        rw [mul_one]
        exact Subalgebra.algebraMap_mem _ c⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hbm, hxb⟩ := hx
      obtain ⟨b', hb', hbm', hyb⟩ := hy
      refine ⟨b * b', mul_mem hb hb', isMonomial_mul hz hbm hbm', ?_⟩
      rw [show (x + y) * (b * b') = x * b * b' + b * (y * b') by ring]
      exact add_mem (mul_mem hxb hb') (mul_mem hb hyb)
    | mul x y _ _ hx hy =>
      obtain ⟨b, hb, hbm, hxb⟩ := hx
      obtain ⟨b', hb', hbm', hyb⟩ := hy
      refine ⟨b * b', mul_mem hb hb', isMonomial_mul hz hbm hbm', ?_⟩
      rw [mul_mul_mul_comm]
      exact mul_mem hxb hyb
  · have := hC''.isMonomial_aeval
    rw [aeval_map_inclusion] at this
    exact (htr _ (haevalK ψ)).1.2 this
  · obtain ⟨βU, hβU, hβUU, hUβU⟩ := hC''.exists_monomial hU
    have hβU0 : βU ≠ 0 := hne hm hβU
    have hU0 : U ≠ 0 := fun h0 => hβU0 ((Valuation.zero_iff absVal).1 (by rw [hβUU, h0, map_zero]))
    have hUC'' : IsMonomial C'' U := by
      have hunit : IsUnitIn C''.ring (U / βU) := (isUnitIn_localRing_iff hm.model.2.2.2).2
        ⟨hUβU, by rw [map_div₀, hβUU, div_self ((Valuation.ne_zero_iff _).2 hU0)]⟩
      rw [← div_mul_cancel₀ U hβU0]
      exact isMonomial_mul hm.z_ne_zero (isMonomial_of_isUnitIn hunit) hβU
    refine ⟨U, (htr U mem_adjoinOne_self).1.2 hUC'', rfl, ?_⟩
    rw [div_self hU0]
    exact one_mem _

/-- **Lemma 15.5.2**, descent from `l(a)`, in the big field `Ω = κ((t^ℝ))`, for `Ω` algebraically closed, from Proposition 13.3.4(c) (`exists_isMonomialChart_rescaledRoot`): let `(l, U)` be a state such that `l` has LM, and `ψ ∈ l[Y]`. Let `a ∈ Ω` be separable over `l`, with the same minimal polynomial `f` over `l` and over `l^h`. Let `ρ ≤ 1` be such that `a` is an isolated simple root of `f` at radius `ρ`, and let `q` be such that `|U^q - a| < ρ`. Assume that for every `h ∈ l[Y]` small integral at `U`, every affine model `A'` of `l(a)` and every finite `Ψ' ⊆ l(a)^×` there are a resolving chart `C'` for `(l(a), U, ψ; A', Ψ')`, small for `h`, and a monomial `β` of `C'` with `|β| < ρ` and `(U^q - a) / β ∈ R_{C'}`. Then `RC(l, U, ψ)` holds. -/
theorem resolvingChartsExist_of_adjoin [IsAlgClosed (HahnSeries ℝ κ)]
    (hs : IsState l U) (hLM : HasLM l) {ψ : l[X]}
    (ha : IsSeparable l a)
    (hdeg : (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree) {ρ : ℝ≥0}
    (hρ : ρ ≤ 1)
    (hiso : IsIsolatedSimpleRoot ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))) a ρ)
    {q : ℕ} (hUa : absVal (U ^ q - a) < ρ)
    (hC : ∀ h : l[X], IsSmallIntegral l U h →
      ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn (adjoinOne l a) A' →
        ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) →
          ∃ (C' : Chart k κ) (β : HahnSeries ℝ κ),
            IsResolvingChart (adjoinOne l a) U
              (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a))
              A' Ψ' C' ∧
            IsSmallFor C' (aeval U h) ∧ IsMonomial C' β ∧ absVal β < ρ ∧
            (U ^ q - a) / β ∈ C'.ring) :
    ResolvingChartsExist l U ψ := by
  intro h hh A hA Ψ hΨ
  obtain ⟨A', Ψ', hA', hΨ', H⟩ :=
    exists_data_resolvingChart_of_adjoin hs hLM ha hdeg hρ hiso hUa hh A hA Ψ hΨ
  obtain ⟨C', β, hC', hC'h, hβ, hβρ, hUβ⟩ := hC h hh A' hA' Ψ' hΨ'
  exact H C' β hC' hC'h hβ hβρ hUβ

end Singularity.Monomialization
