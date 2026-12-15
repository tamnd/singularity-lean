/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Defs

/-!
# Word families at the points where the polynomial does not vanish

Statement C, issue #1435 (R1 block B3.3). Let `(u, h)` be a word family. A polynomial relation over
`L` that holds at a point whose tuples are jointly generic over the values `s` holds at every point
with the same values, since the evaluation at a generic family is injective on polynomials with
coefficients in `L(s)`. So relations between value words at a generic family pass to every family
at which `u` does not vanish. In particular `h α` is additive and the values of `h` commute at
every tuple `α` with `u(α) ≠ 0`, because they do so at generic tuples, where `u` does not vanish.

The products `valueWord h 1 β z` of values at such tuples are then additive in `z`, and they
commute with the automorphisms.

* `aeval_ne_zero_of_isGenericTupleOver`: `u` does not vanish at generic tuples.
* `aeval_affinePoint_eq_zero`: polynomial relations at a generic family pass to other families.
* `IsWordFamily.valueWord_eq_one`: relations between value words pass to other families.
* `IsWordFamily.map_add_of_aeval_ne_zero` and `IsWordFamily.commute_of_aeval_ne_zero`.
* `IsWordFamily.smul_valueWord`: the automorphisms act on value words through tuples and values.
* `valueWord_one_succ`, `valueWord_one_zero`, `valueWord_one_add` and `valueWord_one_single`:
  products of values.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set

universe u v w w'

section Generic

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {N : ℕ}

/-- A nonzero polynomial over `L` does not vanish at a generic tuple. -/
theorem aeval_ne_zero_of_isGenericTupleOver {u : MvPolynomial (Fin N) L} (hu : u ≠ 0) {B : Set κ}
    {α : Fin N → κ} (hα : Words.IsGenericTupleOver L B α) : MvPolynomial.aeval α u ≠ 0 := by
  intro h0
  have e : MvPolynomial.aeval α (MvPolynomial.map
      (algebraMap L (IntermediateField.adjoin L B)) u) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h0
  have h1 := hα (e.trans (map_zero _).symm)
  exact hu (MvPolynomial.map_injective _ (algebraMap L (IntermediateField.adjoin L B)).injective
    (h1.trans (map_zero _).symm))

/-- A polynomial relation over `L` at a point whose tuples, taken from a family `y` generic over
the values `s`, holds at the point with the tuples taken from any family `y'`. -/
theorem aeval_affinePoint_eq_zero {J : Type w'} {m : ℕ} (a : Fin m → J) (y y' : J → Fin N → κ)
    (s : Fin m → κ) (hy : Words.IsGenericFamilyOver L (range s) y)
    (f : MvPolynomial ((Fin m × Fin N) ⊕ Fin m) L)
    (hf : MvPolynomial.aeval (affinePoint (fun k => y (a k)) s) f = 0) :
    MvPolynomial.aeval (affinePoint (fun k => y' (a k)) s) f = 0 := by
  set K := IntermediateField.adjoin L (range s)
  let x : (Fin m × Fin N) ⊕ Fin m → MvPolynomial (J × Fin N) K := Sum.elim
    (fun q => MvPolynomial.X (a q.1, q.2)) fun k =>
      MvPolynomial.C ⟨s k, IntermediateField.subset_adjoin L _ ⟨k, rfl⟩⟩
  have key : ∀ z : J → Fin N → κ, MvPolynomial.aeval (affinePoint (fun k => z (a k)) s) f =
      MvPolynomial.aeval (fun q : J × Fin N => z q.1 q.2) (MvPolynomial.aeval x f) := fun z => by
    set φ := (MvPolynomial.aeval (R := K) (fun q : J × Fin N => z q.1 q.2)).restrictScalars L
    rw [show affinePoint (fun k => z (a k)) s = fun i => φ (x i) from funext fun i => by
      rcases i with ⟨k, i⟩ | k <;> simp [x, affinePoint, φ]]
    change _ = φ (MvPolynomial.aeval x f)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [key] at hf ⊢
  rw [hy (hf.trans (map_zero _).symm), map_zero]

variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {u : MvPolynomial (Fin N) L}
  {h : (Fin N → κ) → κ → G}

/-- A relation between value words at tuples taken from a family `y` generic over the values `s`
holds at the tuples taken from any family `y'` at which `u` does not vanish. -/
theorem IsWordFamily.valueWord_eq_one (hu : IsWordFamily L u h) {J : Type w'} {m : ℕ}
    (ε : Fin m → ℤ) (a : Fin m → J) (y y' : J → Fin N → κ) (s : Fin m → κ)
    (hy : Words.IsGenericFamilyOver L (range s) y) (hU' : ∀ j, MvPolynomial.aeval (y' j) u ≠ 0)
    (h1 : valueWord h ε (fun k => y (a k)) s = 1) : valueWord h ε (fun k => y' (a k)) s = 1 :=
  hu.specializes m ε _ _ s s (fun _ => aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hy.apply _))
    (fun _ => hU' _) (aeval_affinePoint_eq_zero a y y' s hy) h1

/-- The automorphisms act on value words at tuples where `u` does not vanish through the tuples and
the values. -/
theorem IsWordFamily.smul_valueWord (hu : IsWordFamily L u h) (σ : κ ≃ₐ[L] κ) {m : ℕ}
    (ε : Fin m → ℤ) (β : Fin m → Fin N → κ) (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    (z : Fin m → κ) :
    σ • valueWord h ε β z = valueWord h ε (fun j i => σ (β j i)) fun j => σ (z j) := by
  change MulDistribMulAction.toMonoidHom G σ (valueWord h ε β z) = _
  rw [valueWord, valueWord, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  rw [Function.comp_apply, map_zpow, MulDistribMulAction.toMonoidHom_apply,
    hu.smul_eq σ _ _ (hβ j)]

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- At every tuple where `u` does not vanish, `h` is additive. -/
theorem IsWordFamily.map_add_of_aeval_ne_zero (hu : IsWordFamily L u h) {α : Fin N → κ}
    (hα : MvPolynomial.aeval α u ≠ 0) (s t : κ) : h α (s + t) = h α s * h α t := by
  obtain ⟨y, hy⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range ![s, t, s + t]))
    (Fin 1) N
  have h1 : valueWord h ![1, 1, -1] (fun k => y ((fun _ => (0 : Fin 1)) k)) ![s, t, s + t] = 1 := by
    have e := hu.map_add _ ((hy.apply 0).mono (empty_subset _)) s t
    simp only [valueWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, zpow_one,
      zpow_neg, mul_one, Fin.succ_zero_eq_one]
    rw [e]
    group
  have h2 := hu.valueWord_eq_one ![1, 1, -1] (fun _ => 0) y (fun _ => α) _ hy (fun _ => hα) h1
  simp only [valueWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, zpow_one, zpow_neg, mul_one] at h2
  exact (mul_inv_eq_one.1 (by rw [← mul_assoc] at h2; exact h2)).symm

/-- At tuples where `u` does not vanish, the values of `h` commute. -/
theorem IsWordFamily.commute_of_aeval_ne_zero (hu : IsWordFamily L u h) {α β : Fin N → κ}
    (hα : MvPolynomial.aeval α u ≠ 0) (hβ : MvPolynomial.aeval β u ≠ 0) (s t : κ) :
    Commute (h α s) (h β t) := by
  obtain ⟨y, hy⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range ![s, t, s, t]))
    (Fin 2) N
  have h1 : valueWord h ![1, 1, -1, -1] (fun k => y (![0, 1, 0, 1] k)) ![s, t, s, t] = 1 := by
    have c := hu.commute _ _ ((hy.apply 0).mono (empty_subset _))
      ((hy.apply 1).mono (empty_subset _)) s t
    simp only [valueWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, zpow_one, zpow_neg, mul_one]
    rw [← mul_assoc, ← mul_assoc, c.eq]
    group
  have h2 := hu.valueWord_eq_one ![1, 1, -1, -1] ![0, 1, 0, 1] y ![α, β] _ hy
    (fun j => by fin_cases j <;> assumption) h1
  simp only [valueWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, zpow_one,
    zpow_neg, mul_one] at h2
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
  exact h2

end Generic

section Products

variable {κ : Type v} {G : Type w} [Group G] {N : ℕ} {h : (Fin N → κ) → κ → G}

/-- The product of values splits off its first factor. -/
theorem valueWord_one_succ {m : ℕ} (β : Fin (m + 1) → Fin N → κ) (z : Fin (m + 1) → κ) :
    valueWord h (fun _ => 1) β z =
      h (β 0) (z 0) * valueWord h (fun _ => 1) (Fin.tail β) (Fin.tail z) := by
  simp [valueWord, List.ofFn_succ, Fin.tail]

variable [AddCommGroup κ]

/-- If every `h (β j)` maps `0` to `1`, the product of values at `0` is `1`. -/
theorem valueWord_one_zero {m : ℕ} {β : Fin m → Fin N → κ} (h0 : ∀ j, h (β j) 0 = 1) :
    valueWord h (fun _ => 1) β 0 = 1 := by
  simp [valueWord, h0]

/-- If the maps `h (β j)` are additive and their values commute, the product of values is
additive. -/
theorem valueWord_one_add {m : ℕ} {β : Fin m → Fin N → κ}
    (hadd : ∀ j s t, h (β j) (s + t) = h (β j) s * h (β j) t)
    (hcomm : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) (z z' : Fin m → κ) :
    valueWord h (fun _ => 1) β (z + z') =
      valueWord h (fun _ => 1) β z * valueWord h (fun _ => 1) β z' := by
  induction m with
  | zero => simp [valueWord]
  | succ m ih =>
    have hc : ∀ s w, Commute (h (β 0) s) (valueWord h (fun _ => 1) (Fin.tail β) w) := fun s w => by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      simpa [Fin.tail] using hcomm 0 j.succ s (w j)
    rw [valueWord_one_succ, valueWord_one_succ, valueWord_one_succ, Pi.add_apply, hadd,
      show Fin.tail (z + z') = Fin.tail z + Fin.tail z' from rfl,
      ih (β := Fin.tail β) (fun j => hadd j.succ) fun i j => hcomm i.succ j.succ]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, (hc _ _).eq, mul_assoc]

/-- If every `h (β j)` maps `0` to `1`, the product of values at a vector with one nonzero
coordinate `s` at `j` is `h (β j) s`. -/
theorem valueWord_one_single {m : ℕ} {β : Fin m → Fin N → κ} (h0 : ∀ j, h (β j) 0 = 1)
    (j : Fin m) (s : κ) : valueWord h (fun _ => 1) β (Pi.single j s) = h (β j) s := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [valueWord_one_succ]
    cases j using Fin.cases with
    | zero =>
      rw [Pi.single_eq_same, show Fin.tail (Pi.single (0 : Fin (m + 1)) s : Fin (m + 1) → κ) = 0
        from funext fun k => Pi.single_eq_of_ne (Fin.succ_ne_zero k) s,
        valueWord_one_zero (β := Fin.tail β) fun k => h0 k.succ, mul_one]
    | succ i =>
      rw [show (Pi.single i.succ s : Fin (m + 1) → κ) 0 = 0 from
          Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _, h0, one_mul,
        show Fin.tail (Pi.single i.succ s : Fin (m + 1) → κ) = (Pi.single i s : Fin m → κ)
        from funext fun k => by
          by_cases e : k = i
          · subst e
            simp [Fin.tail]
          · simp [Fin.tail, e],
        ih (β := Fin.tail β) (fun k => h0 k.succ)]
      rfl

end Products

end Singularity.Charts.Letter
