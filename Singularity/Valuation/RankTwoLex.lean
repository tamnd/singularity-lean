/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Order.Monoid.Prod
import Singularity.Valuation.LexConvexSubgroup
import Singularity.Valuation.MonomialValuationConstruction
import Singularity.Valuation.RankDimension

/-!
# The rank two valuation of `k(x, y)` with values in `ℤ ×ₗ ℤ`

This file builds the rank two valuation used in Examples 13.4.7, 13.5.5 and 13.5.6 of Volume 10
of the handbook. Let `k` be a field and `K = k(x, y)`. For `f = x^a g` with `x ∤ g`, put
`v(f) = (a, ord_y g(0, y))` in `ℤ ×ₗ ℤ`, the group `ℤ^2` with the lexicographic order. This is
the monomial valuation of Volume 3, Lemma 1.6.1 with `v(x) = (1, 0)` and `v(y) = (0, 1)`
(`Singularity.monomialAddValuationFrac`). In Lean, `x = X 0` and `y = X 1`. Mathlib writes a
valuation with values in an additive group as an `AddValuation`, which is a Mathlib `Valuation`
with values in `Multiplicative (WithTop (ℤ ×ₗ ℤ))ᵒᵈ`.

The file proves these claims.

* The value of `x^i y^j` is `(i, j)`, constants have value `0`, and each `(a, b) ∈ ℤ^2` is a value.
* The rank is two: the valuation ring `𝒪_v` has Krull dimension `2`. This uses a general result
  of this file: if an additive valuation `v` with values in `Γ` takes every value in `Γ`, then the
  value group of `𝒪_v` is `Γ` as an ordered group, so `dim 𝒪_v` is the number of convex subgroups
  of `Γ` minus one (Volume 3, Corollary 1.2.4 of the handbook). The group `ℤ ×ₗ ℤ` has three
  convex subgroups (Volume 3, Example 1.2.7).
* The rank one coarsening is `ord_x`: the first coordinate of `v` is the monomial valuation with
  `ord_x(x) = 1` and `ord_x(y) = 0`. So `𝒪_v` lies in the ring of `ord_x`, and the maximal ideal
  of the ring of `ord_x` lies in the maximal ideal of `v`. On `k[x, y]` the middle prime is `(x)`.
* The centre of `v` on `𝔸^2 = Spec k[x, y]` is the origin `(x, y)`.
* The values of Example 13.5.5: `v(y^2 - x) = (0, 2)`, `v(x / y) = (1, -1)` and
  `v(x / y^2) = (1, -2)`, and the last two are positive.
* The values of Example 13.5.6. On the cone `x y = z^2`, the function field is `k(z, y)`, with
  `x = z^2 / y`. With the same valuation in the variables `(z, y)`, `v(z) = (1, 0)`,
  `v(y) = (0, 1)` and `v(x) = (2, -1)`.

Example 13.4.7 uses the rank one valuation `ord_x`, which is the coarsening above.

The ring of `ord_x` is the local ring `k[x, y]_(x)`, a discrete valuation ring; this and the
other remaining claims of the examples are in `Singularity.Valuation.RankTwoLexExamples`.

## Main results

* `Singularity.convexSubgroupEquiv`: an order preserving isomorphism of ordered groups carries
  convex subgroups to convex subgroups.
* `Singularity.exists_mulEquiv_units_valueGroup`: the value group of `𝒪_v` is the group of values.
* `Singularity.ringKrullDim_valuationSubring_toValuation`: `dim 𝒪_v` is the number of convex
  subgroups of the group of values minus one.
* `Singularity.RankTwo.natCard_convexSubgroup`: `ℤ ×ₗ ℤ` has three convex subgroups.
* `Singularity.RankTwo.v`: the valuation, with `v_x`, `v_y`, `v_C` and `exists_v_eq`.
* `Singularity.RankTwo.ringKrullDim_valuationSubring`: `dim 𝒪_v = 2`.
* `Singularity.RankTwo.fstTop_v`: the first coordinate of `v` is `ord_x`.
* `Singularity.RankTwo.v_pos_iff_constantCoeff_eq_zero`: the centre is the origin.
* `Singularity.RankTwo.v_y_sq_sub_x`, `v_x_div_y`, `v_x_div_y_sq`, `v_cone_x`: the example values.
-/

namespace Singularity

open MvPolynomial Finsupp

section ConvexSubgroup

variable {G G' : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [CommGroup G']
  [LinearOrder G'] [IsOrderedMonoid G']

/-- An isomorphism of groups that preserves the order carries convex subgroups to convex
subgroups. -/
def convexSubgroupEquiv (e : G ≃* G') (he : ∀ a b, e a ≤ e b ↔ a ≤ b) :
    {H : Subgroup G // IsConvexSubgroup H} ≃ {H : Subgroup G' // IsConvexSubgroup H} := by
  have he' : ∀ a b, e.symm a ≤ e.symm b ↔ a ≤ b := fun a b => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  exact
    { toFun := fun H => ⟨H.1.comap (e.symm : G' →* G), fun a b h1 h2 hb =>
        H.2 (by rw [← map_one e.symm, MonoidHom.coe_ofClass, he']; exact h1)
          (by rw [MonoidHom.coe_ofClass, he']; exact h2) hb⟩
      invFun := fun H => ⟨H.1.comap (e : G →* G'), fun a b h1 h2 hb =>
        H.2 (by rw [← map_one e, MonoidHom.coe_ofClass, he]; exact h1)
          (by rw [MonoidHom.coe_ofClass, he]; exact h2) hb⟩
      left_inv := fun H => Subtype.ext (by ext x; simp)
      right_inv := fun H => Subtype.ext (by ext x; simp) }

omit [IsOrderedMonoid G] [IsOrderedMonoid G'] in
/-- Let `a : M →* G` and `b : M →* G'` be surjective, and let `a x ≤ a y` if and only if
`b x ≤ b y`. Then `G` and `G'` are isomorphic as ordered groups, by an isomorphism `e` with
`e (a x) = b x`. -/
theorem exists_mulEquiv_of_surjective {M : Type*} [Group M] (a : M →* G) (b : M →* G')
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ x y, a x ≤ a y ↔ b x ≤ b y) :
    ∃ e : G ≃* G', (∀ x, e (a x) = b x) ∧ ∀ γ δ, e γ ≤ e δ ↔ γ ≤ δ := by
  have hker : a.ker = b.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, le_antisymm_iff, le_antisymm_iff,
      ← map_one a, ← map_one b, h, h]
  let e := (QuotientGroup.quotientKerEquivOfSurjective a ha).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective b hb))
  have he : ∀ x, e (a x) = b x := by
    intro x
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective a ha).symm (a x) =
        (x : M ⧸ a.ker) := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [e, MulEquiv.trans_apply, h1, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨e, he, fun γ δ => ?_⟩
  obtain ⟨x, rfl⟩ := ha γ
  obtain ⟨y, rfl⟩ := ha δ
  rw [he, he, h]

end ConvexSubgroup

section ValueGroup

variable {K : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

/-- The ring of an additive valuation `v` is the set of `z` with `v(z) ≥ 0`. -/
theorem mem_valuationSubring_toValuation {z : K} :
    z ∈ v.toValuation.valuationSubring ↔ 0 ≤ v z := by
  rw [Valuation.mem_valuationSubring_iff, AddValuation.toValuation_apply, ← ofAdd_zero,
    Multiplicative.ofAdd_le]
  exact OrderDual.toDual_le_toDual

theorem toValuation_le_iff (x y : K) : v.toValuation x ≤ v.toValuation y ↔ v y ≤ v x := by
  rw [AddValuation.toValuation_apply, AddValuation.toValuation_apply, Multiplicative.ofAdd_le]
  exact OrderDual.toDual_le_toDual

/-- The value of a unit, in `Γ`. -/
noncomputable def unitsValue (z : Kˣ) : Γ :=
  (v z).untop ((v.ne_top_iff).2 z.ne_zero)

theorem coe_unitsValue (z : Kˣ) : ((unitsValue v z : Γ) : WithTop Γ) = v z :=
  WithTop.coe_untop _ _

/-- The map `z ↦ -v(z)` from `Kˣ` to `Γ`, written multiplicatively. The sign makes it preserve
the order of the value group of `𝒪_v`, which Mathlib writes multiplicatively. -/
noncomputable def negUnitsValueHom : Kˣ →* Multiplicative Γ where
  toFun z := Multiplicative.ofAdd (-unitsValue v z)
  map_one' := by
    have : unitsValue v 1 = 0 := WithTop.coe_injective (by
      rw [coe_unitsValue, Units.val_one, v.map_one, WithTop.coe_zero])
    rw [this, neg_zero, ofAdd_zero]
  map_mul' z w := by
    have : unitsValue v (z * w) = unitsValue v z + unitsValue v w := WithTop.coe_injective (by
      rw [WithTop.coe_add, coe_unitsValue, coe_unitsValue, coe_unitsValue, Units.val_mul,
        v.map_mul])
    rw [this, neg_add, ofAdd_add]

/-- **The value group of `𝒪_v` is the group of values.** Let the additive valuation `v` take
every value in `Γ`. Then the value group of the ring `𝒪_v` is isomorphic to `Γ` as an ordered
group. Mathlib writes the value group multiplicatively, as `𝒪_v.ValueGroupˣ`, so `Γ` is written
`Multiplicative Γ`. -/
theorem exists_mulEquiv_units_valueGroup (hv : ∀ g : Γ, ∃ z : K, v z = g) :
    ∃ e : (v.toValuation.valuationSubring).ValueGroupˣ ≃* Multiplicative Γ,
      ∀ γ δ, e γ ≤ e δ ↔ γ ≤ δ := by
  set A := v.toValuation.valuationSubring
  let a : Kˣ →* A.ValueGroupˣ := Units.map A.valuation.toMonoidWithZeroHom.toMonoidHom
  have ha : Function.Surjective a := by
    intro γ
    obtain ⟨x, hx⟩ := A.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hx, map_zero])
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hb : Function.Surjective (negUnitsValueHom v) := by
    intro g
    obtain ⟨z, hz⟩ := hv (-Multiplicative.toAdd g)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [v.map_zero] at hz
      exact WithTop.top_ne_coe hz
    refine ⟨Units.mk0 z hz0, ?_⟩
    have : unitsValue v (Units.mk0 z hz0) = -Multiplicative.toAdd g :=
      WithTop.coe_injective (by rw [coe_unitsValue, Units.val_mk0, hz])
    change Multiplicative.ofAdd (-unitsValue v (Units.mk0 z hz0)) = g
    rw [this, neg_neg, ofAdd_toAdd]
  have h : ∀ x y, a x ≤ a y ↔ negUnitsValueHom v x ≤ negUnitsValueHom v y := by
    intro x y
    change A.valuation (x : K) ≤ A.valuation (y : K) ↔
      Multiplicative.ofAdd (-unitsValue v x) ≤ Multiplicative.ofAdd (-unitsValue v y)
    rw [← (Valuation.isEquiv_valuation_valuationSubring v.toValuation).le_iff_le,
      toValuation_le_iff, ← coe_unitsValue, ← coe_unitsValue, WithTop.coe_le_coe,
      Multiplicative.ofAdd_le, neg_le_neg_iff]
  obtain ⟨e, -, he⟩ := exists_mulEquiv_of_surjective a _ ha hb h
  exact ⟨e, he⟩

/-- **The dimension of `𝒪_v` is the rank of the group of values.** Let the additive valuation `v`
take every value in `Γ`, and let `Γ` have finitely many convex subgroups. Then `dim 𝒪_v` is the
number of convex subgroups of `Γ` minus one (Volume 3, Corollary 1.2.4 of the handbook). -/
theorem ringKrullDim_valuationSubring_toValuation (hv : ∀ g : Γ, ∃ z : K, v z = g)
    [Finite {H : Subgroup (Multiplicative Γ) // IsConvexSubgroup H}] :
    ringKrullDim v.toValuation.valuationSubring =
      ((Nat.card {H : Subgroup (Multiplicative Γ) // IsConvexSubgroup H} - 1 : ℕ) :
        WithBot ℕ∞) := by
  obtain ⟨e, he⟩ := exists_mulEquiv_units_valueGroup v hv
  have := Finite.of_equiv _ (convexSubgroupEquiv e he).symm
  rw [ringKrullDim_eq_natCard_convexSubgroup_sub_one, Nat.card_congr (convexSubgroupEquiv e he)]

end ValueGroup

namespace RankTwo

section Lex

/-- The group `ℤ ×ₗ ℤ` is the lexicographic group `ℤ^2` of `Singularity.LexZn`. -/
def lexEquiv : Multiplicative (ℤ ×ₗ ℤ) ≃* LexZn 2 where
  toFun g := Multiplicative.ofAdd
    (toLex ![(ofLex (Multiplicative.toAdd g)).1, (ofLex (Multiplicative.toAdd g)).2])
  invFun h := Multiplicative.ofAdd (toLex (LexZn.coord h 0, LexZn.coord h 1))
  left_inv g := rfl
  right_inv h := Multiplicative.toAdd.injective (ofLex.injective (funext fun i => by
    fin_cases i <;> rfl))
  map_mul' g h := Multiplicative.toAdd.injective (ofLex.injective (funext fun i => by
    fin_cases i <;> rfl))

theorem lexEquiv_le_iff (a b : Multiplicative (ℤ ×ₗ ℤ)) : lexEquiv a ≤ lexEquiv b ↔ a ≤ b := by
  refine StrictMono.le_iff_le fun g h hlt => ?_
  have hlt' : toLex (ofLex (Multiplicative.toAdd g)) < toLex (ofLex (Multiplicative.toAdd h)) :=
    hlt
  rcases Prod.Lex.toLex_lt_toLex.1 hlt' with h1 | ⟨h1, h2⟩
  · exact LexZn.lt_of_coord 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) h1
  · refine LexZn.lt_of_coord 1 (fun j hj => ?_) h2
    have : j = 0 := Fin.ext (by have := Fin.lt_def.1 hj; simp at this; omega)
    subst this
    exact h1

/-- **The group `ℤ ×ₗ ℤ` has three convex subgroups** (Volume 3, Example 1.2.7 of the handbook):
`0`, `0 × ℤ` and `ℤ^2`. So its rank is two. -/
theorem natCard_convexSubgroup :
    Nat.card {H : Subgroup (Multiplicative (ℤ ×ₗ ℤ)) // IsConvexSubgroup H} = 3 := by
  rw [Nat.card_congr (convexSubgroupEquiv lexEquiv lexEquiv_le_iff), LexZn.natCard_convexSubgroup]

instance : Finite {H : Subgroup (Multiplicative (ℤ ×ₗ ℤ)) // IsConvexSubgroup H} :=
  Finite.of_equiv _ ((LexZn.finEquivConvexSubgroup 2).trans
    (convexSubgroupEquiv lexEquiv lexEquiv_le_iff).symm)

theorem toLex_add (a b c d : ℤ) :
    (toLex (a, b) : ℤ ×ₗ ℤ) + toLex (c, d) = toLex (a + c, b + d) := rfl

theorem toLex_sub (a b c d : ℤ) :
    (toLex (a, b) : ℤ ×ₗ ℤ) - toLex (c, d) = toLex (a - c, b - d) := rfl

/-- A lexicographic pair `(a, b)` is positive if and only if `a > 0`, or `a = 0` and `b > 0`. -/
theorem coe_pos_iff (a b : ℤ) :
    (0 : WithTop (ℤ ×ₗ ℤ)) < ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ↔
      0 < a ∨ (a = 0 ∧ 0 < b) := by
  have e : (0 : WithTop (ℤ ×ₗ ℤ)) < ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ↔
      toLex ((0 : ℤ), (0 : ℤ)) < toLex (a, b) := WithTop.coe_lt_coe
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

/-- A lexicographic pair `(a, b)` is nonnegative if and only if `a > 0`, or `a = 0` and
`b ≥ 0`. -/
theorem coe_nonneg_iff (a b : ℤ) :
    (0 : WithTop (ℤ ×ₗ ℤ)) ≤ ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ↔
      0 < a ∨ (a = 0 ∧ 0 ≤ b) := by
  have e : (0 : WithTop (ℤ ×ₗ ℤ)) ≤ ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ↔
      toLex ((0 : ℤ), (0 : ℤ)) ≤ toLex (a, b) := WithTop.coe_le_coe
  rw [e, Prod.Lex.toLex_le_toLex]
  exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

end Lex

variable {k : Type*} [Field k]

/-- The weights `v(x) = (1, 0)` and `v(y) = (0, 1)` in `ℤ ×ₗ ℤ`. -/
def gamma : Fin 2 → ℤ ×ₗ ℤ := ![toLex (1, 0), toLex (0, 1)]

/-- The weights of the coarsening `ord_x`: `ord_x(x) = 1` and `ord_x(y) = 0`. -/
def gammaOne : Fin 2 → ℤ := ![1, 0]

/-- The function field `K = k(x, y)`, with `x = X 0` and `y = X 1`. -/
abbrev K (k : Type*) [Field k] := FractionRing (MvPolynomial (Fin 2) k)

/-- The variable `x` of `k(x, y)`. -/
noncomputable def x (k : Type*) [Field k] : K k := algebraMap (MvPolynomial (Fin 2) k) (K k) (X 0)

/-- The variable `y` of `k(x, y)`. -/
noncomputable def y (k : Type*) [Field k] : K k := algebraMap (MvPolynomial (Fin 2) k) (K k) (X 1)

/-- **The rank two valuation** of Examples 13.5.5 and 13.5.6 of Volume 10 of the handbook: for
`f = x^a g` with `x ∤ g`, `v(f) = (a, ord_y g(0, y))`. -/
noncomputable def v : AddValuation (K k) (WithTop (ℤ ×ₗ ℤ)) := monomialAddValuationFrac gamma

/-- The rank one valuation `ord_x`, the order of vanishing along the line `x = 0`. -/
noncomputable def ordX : AddValuation (K k) (WithTop ℤ) := monomialAddValuationFrac gammaOne

/-- The value of the monomial `x^i y^j` is `(i, j)`. -/
theorem weight_gamma (a : Fin 2 →₀ ℕ) :
    weight gamma a = toLex ((a 0 : ℤ), (a 1 : ℤ)) := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_two, gamma, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  apply ofLex.injective
  ext <;> simp

theorem weight_gammaOne (a : Fin 2 →₀ ℕ) : weight gammaOne a = (a 0 : ℤ) := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, gammaOne]

/-- Distinct monomials have distinct values. -/
theorem weight_gamma_injective : Function.Injective (weight gamma : (Fin 2 →₀ ℕ) → ℤ ×ₗ ℤ) := by
  intro a b h
  rw [weight_gamma, weight_gamma] at h
  have h' := congrArg ofLex h
  simp only [ofLex_toLex, Prod.mk.injEq, Nat.cast_inj] at h'
  ext i
  fin_cases i
  · exact h'.1
  · exact h'.2

/-- For a polynomial `f`, `v(f)` is the least value `(i, j)` of a monomial `x^i y^j` in `f`. -/
theorem v_algebraMap (f : MvPolynomial (Fin 2) k) :
    v (algebraMap _ (K k) f) =
      f.support.inf fun a => ((toLex ((a 0 : ℤ), (a 1 : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  rw [v, monomialAddValuationFrac_algebraMap, monomialWeight]
  simp only [weight_gamma]

/-- For a polynomial `f`, `ord_x(f)` is the order of `f` in `x`: the least `i` with a monomial
`x^i y^j` in `f`. -/
theorem ordX_algebraMap (f : MvPolynomial (Fin 2) k) :
    ordX (algebraMap _ (K k) f) = f.support.inf fun a => ((a 0 : ℤ) : WithTop ℤ) := by
  rw [ordX, monomialAddValuationFrac_algebraMap, monomialWeight]
  simp only [weight_gammaOne]

theorem v_x : v (x k) = ((toLex (1, 0) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) :=
  monomialAddValuationFrac_X gamma 0

theorem v_y : v (y k) = ((toLex (0, 1) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) :=
  monomialAddValuationFrac_X gamma 1

/-- The valuation is trivial on `k`. -/
theorem v_C {c : k} (hc : c ≠ 0) : v (algebraMap (MvPolynomial (Fin 2) k) (K k) (C c)) = 0 :=
  monomialAddValuationFrac_C gamma hc

theorem ordX_x : ordX (x k) = 1 := monomialAddValuationFrac_X gammaOne 0

theorem ordX_y : ordX (y k) = 0 := monomialAddValuationFrac_X gammaOne 1

/-- The value of `x^i y^j / (x^p y^q)` is `(i - p, j - q)`. -/
theorem v_mk'_monomial (s t : Fin 2 →₀ ℕ) :
    v (IsLocalization.mk' (K k) (monomial s (1 : k))
      ⟨monomial t 1, mem_nonZeroDivisors_of_ne_zero (by simp)⟩) =
      ((toLex (((s 0 : ℤ) - t 0), ((s 1 : ℤ) - t 1)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  classical
  have hw : ∀ u : Fin 2 →₀ ℕ, monomialWeight gamma (monomial u (1 : k)) =
      ((toLex ((u 0 : ℤ), (u 1 : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    intro u
    simp [monomialWeight, support_monomial, weight_gamma]
  rw [v, monomialAddValuationFrac_mk', hw, hw, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    toLex_sub]

/-- **Each pair is a value**: the value group of `v` is all of `ℤ ×ₗ ℤ`. -/
theorem exists_v_eq (g : ℤ ×ₗ ℤ) : ∃ z : K k, v z = g := by
  refine ⟨_, (v_mk'_monomial (k := k)
    (Finsupp.single 0 (ofLex g).1.toNat + Finsupp.single 1 (ofLex g).2.toNat)
    (Finsupp.single 0 (-(ofLex g).1).toNat + Finsupp.single 1 (-(ofLex g).2).toNat)).trans ?_⟩
  congr 1
  apply ofLex.injective
  ext <;> simp <;> omega

/-- **The valuation has rank two**: `dim 𝒪_v = 2`. -/
theorem ringKrullDim_valuationSubring :
    ringKrullDim (v (k := k)).toValuation.valuationSubring = 2 := by
  have h := ringKrullDim_valuationSubring_toValuation (v (k := k)) (exists_v_eq (k := k))
  rw [natCard_convexSubgroup] at h
  rw [h]
  rfl

/-- Let `v(z) = (a, b)`. Then `z ∈ 𝒪_v` if and only if `a > 0`, or `a = 0` and `b ≥ 0`. -/
theorem mem_valuationSubring_iff (z : K k) (a b : ℤ)
    (h : v z = ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ))) :
    z ∈ (v (k := k)).toValuation.valuationSubring ↔ 0 < a ∨ (a = 0 ∧ 0 ≤ b) := by
  rw [mem_valuationSubring_toValuation, h, coe_nonneg_iff]

/-- The first coordinate `pr_1`, extended to `WithTop`. -/
def fstTop (t : WithTop (ℤ ×ₗ ℤ)) : WithTop ℤ := WithTop.map (fun g => (ofLex g).1) t

theorem fstTop_coe (g : ℤ ×ₗ ℤ) : fstTop (g : WithTop (ℤ ×ₗ ℤ)) = ((ofLex g).1 : WithTop ℤ) :=
  rfl

theorem fstTop_top : fstTop ⊤ = ⊤ := rfl

theorem fstTop_add (s t : WithTop (ℤ ×ₗ ℤ)) : fstTop (s + t) = fstTop s + fstTop t := by
  induction s using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe <;>
    simp [fstTop, ← WithTop.coe_add]

theorem monotone_fstTop : Monotone fstTop := by
  intro s t h
  induction t using WithTop.recTopCoe
  · simp [fstTop_top]
  induction s using WithTop.recTopCoe
  · simp at h
  rw [fstTop_coe, fstTop_coe, WithTop.coe_le_coe]
  exact Prod.Lex.monotone_fst_ofLex (WithTop.coe_le_coe.mp h)

theorem fstTop_monomialWeight (f : MvPolynomial (Fin 2) k) :
    fstTop (monomialWeight gamma f) = monomialWeight gammaOne f := by
  classical
  apply le_antisymm
  · rw [le_monomialWeight_iff]
    intro a ha
    calc fstTop (monomialWeight gamma f) ≤ fstTop (weight gamma a : WithTop (ℤ ×ₗ ℤ)) :=
          monotone_fstTop (monomialWeight_le ha)
      _ = (weight gammaOne a : WithTop ℤ) := by
          rw [fstTop_coe, weight_gamma, weight_gammaOne]; rfl
  · by_cases hf : f = 0
    · subst hf; simp [monomialWeight_zero, fstTop_top]
    obtain ⟨a, ha, hva⟩ := exists_monomialWeight_eq (γ := gamma) hf
    rw [hva, fstTop_coe, weight_gamma]
    calc monomialWeight gammaOne f ≤ (weight gammaOne a : WithTop ℤ) := monomialWeight_le ha
      _ = _ := by rw [weight_gammaOne]; rfl

/-- **The rank one coarsening is `ord_x`.** The first coordinate of `v` is `ord_x` on all of
`K`. -/
theorem fstTop_v (z : K k) : fstTop (v z) = ordX z := by
  obtain ⟨⟨f, g⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) k)) z
  dsimp only
  have hz : IsLocalization.mk' (K k) f g * algebraMap _ (K k) (g : MvPolynomial (Fin 2) k) =
      algebraMap _ (K k) f := IsLocalization.mk'_spec _ _ _
  have h1 := congrArg (fun t => fstTop (v t)) hz
  have h2 := congrArg (fun t => ordX t) hz
  simp only [AddValuation.map_mul, fstTop_add] at h1 h2
  have hg0 : (g : MvPolynomial (Fin 2) k) ≠ 0 := nonZeroDivisors.ne_zero g.2
  have e1 : ∀ p : MvPolynomial (Fin 2) k,
      fstTop (v (algebraMap _ (K k) p)) = ordX (algebraMap _ (K k) p) := by
    intro p
    simp only [v, ordX, monomialAddValuationFrac_algebraMap]
    exact fstTop_monomialWeight _
  have hne : ordX (algebraMap _ (K k) (g : MvPolynomial (Fin 2) k)) ≠ ⊤ := by
    simp only [ordX, monomialAddValuationFrac_algebraMap]
    rw [Ne, monomialWeight_eq_top_iff]
    exact hg0
  rw [e1, e1, ← h2] at h1
  exact WithTop.add_right_cancel hne h1

/-- A lexicographic pair is positive if its first coordinate is positive. -/
theorem lt_of_fstTop_pos {t : WithTop (ℤ ×ₗ ℤ)} (h : 0 < fstTop t) : 0 < t := by
  induction t using WithTop.recTopCoe
  · exact WithTop.coe_lt_top 0
  case coe g =>
    rw [fstTop_coe] at h
    have h' : (0 : ℤ) < (ofLex g).1 := by exact_mod_cast h
    have : (0 : ℤ ×ₗ ℤ) < g := by
      change toLex ((0 : ℤ), (0 : ℤ)) < g
      rw [← toLex_ofLex g, Prod.Lex.toLex_lt_toLex]
      exact Or.inl h'
    exact_mod_cast this

/-- The ring `𝒪_v` lies in the ring of `ord_x`. -/
theorem ordX_nonneg_of_v_nonneg {z : K k} (h : 0 ≤ v z) : 0 ≤ ordX z := by
  rw [← fstTop_v]
  have := monotone_fstTop h
  rwa [show fstTop (0 : WithTop (ℤ ×ₗ ℤ)) = 0 from rfl] at this

/-- The maximal ideal of the ring of `ord_x` lies in the maximal ideal of `v`. -/
theorem v_pos_of_ordX_pos {z : K k} (h : 0 < ordX z) : 0 < v z := by
  rw [← fstTop_v] at h
  exact lt_of_fstTop_pos h

/-- The first coordinate of `v(z)` is `ord_x(z)`. -/
theorem ordX_eq_of_v_eq (z : K k) (a b : ℤ)
    (h : v z = ((toLex (a, b) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ))) : ordX z = a := by
  rw [← fstTop_v, h, fstTop_coe]
  rfl

/-- **The middle prime meets `k[x, y]` in `(x)`**: a polynomial `f` has `ord_x(f) > 0` if and
only if `x` divides `f`. -/
theorem ordX_pos_iff_X_zero_dvd (f : MvPolynomial (Fin 2) k) :
    0 < ordX (algebraMap _ (K k) f) ↔ X 0 ∣ f := by
  classical
  have h0 : (0 : WithTop ℤ) < ⊤ := WithTop.coe_lt_top 0
  rw [ordX_algebraMap, Finset.lt_inf_iff h0]
  constructor
  · intro h
    rw [X_dvd_iff_modMonomial_eq_zero]
    ext s
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hs : Finsupp.single (0 : Fin 2) 1 ≤ s
    · exact coeff_modMonomial_of_le _ hs
    · rw [coeff_modMonomial_of_not_le _ hs]
      by_contra hc
      have h1 := h s (MvPolynomial.mem_support_iff.mpr hc)
      have h0 : s 0 = 0 := by
        by_contra h0
        exact hs (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))
      rw [h0] at h1
      exact absurd h1 (by simp)
  · rintro ⟨g, rfl⟩ b hb
    rw [MvPolynomial.mem_support_iff, coeff_X_mul'] at hb
    split_ifs at hb with hb1
    · have : b 0 ≠ 0 := Finsupp.mem_support_iff.mp hb1
      have : (0 : ℤ) < (b 0 : ℤ) := by omega
      exact_mod_cast this
    · exact absurd rfl hb

/-- **The centre of `v` on `𝔸^2 = Spec k[x, y]` is the origin**: a polynomial `f` has `v(f) > 0`
if and only if `f(0, 0) = 0`. -/
theorem v_pos_iff_constantCoeff_eq_zero (f : MvPolynomial (Fin 2) k) :
    0 < v (algebraMap _ (K k) f) ↔ constantCoeff f = 0 := by
  classical
  have h0 : (0 : WithTop (ℤ ×ₗ ℤ)) < ⊤ := WithTop.coe_lt_top 0
  rw [v_algebraMap, Finset.lt_inf_iff h0, MvPolynomial.constantCoeff_eq]
  have key : ∀ a : Fin 2 →₀ ℕ, ((0 : WithTop (ℤ ×ₗ ℤ)) <
      ((toLex ((a 0 : ℤ), (a 1 : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ))) ↔ a ≠ 0 := by
    intro a
    rw [coe_pos_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩) rfl
      · simp at h
      · simp at h2
    · intro ha
      by_cases h1 : a 0 = 0
      · right
        refine ⟨by simp [h1], ?_⟩
        have h0 : a 1 ≠ 0 := by
          intro h0
          apply ha
          ext i
          fin_cases i
          · exact h1
          · exact h0
        omega
      · left
        omega
  simp only [key]
  constructor
  · intro h
    by_contra hc
    exact h 0 (MvPolynomial.mem_support_iff.mpr hc) rfl
  · intro h a ha ha0
    rw [ha0, MvPolynomial.mem_support_iff] at ha
    exact ha h

section Examples

theorem y_ne_zero : y k ≠ 0 := by
  rw [y, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact X_ne_zero 1

/-- **Example 13.5.5**: `v(y^2 - x) = (0, 2)`. -/
theorem v_y_sq_sub_x :
    v (y k ^ 2 - x k) = ((toLex (0, 2) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  have hy2 : v (y k ^ 2) = ((toLex (0, 2) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    rw [pow_two, AddValuation.map_mul, v_y, ← WithTop.coe_add, toLex_add]
    rfl
  rw [AddValuation.map_sub_eq_of_lt_left, hy2]
  rw [hy2, v_x, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (by norm_num)

/-- **Example 13.5.5**: `v(x / y) = (1, -1)`, which is positive. -/
theorem v_x_div_y :
    v (x k / y k) = ((toLex (1, -1) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ∧ 0 < v (x k / y k) := by
  have h : v (x k / y k) = ((toLex (1, -1) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    rw [AddValuation.map_div, v_x, v_y, ← WithTop.LinearOrderedAddCommGroup.coe_sub, toLex_sub]
    rfl
  refine ⟨h, ?_⟩
  rw [h, coe_pos_iff]
  exact Or.inl one_pos

/-- **Example 13.5.5**: `v(x / y^2) = (1, -2)`, which is positive. -/
theorem v_x_div_y_sq :
    v (x k / y k ^ 2) = ((toLex (1, -2) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ∧
      0 < v (x k / y k ^ 2) := by
  have h : v (x k / y k ^ 2) = ((toLex (1, -2) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    rw [AddValuation.map_div, pow_two, AddValuation.map_mul, v_x, v_y, ← WithTop.coe_add,
      toLex_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub, toLex_sub]
    rfl
  refine ⟨h, ?_⟩
  rw [h, coe_pos_iff]
  exact Or.inl one_pos

/-- **Example 13.5.6**, the cone `x y = z^2`. Its function field is `k(z, y)`, with `x = z^2 / y`.
Here the variables of `K` are read as `z = X 0` and `y = X 1`, so `x k` plays the role of `z`.
Then `x = z^2 / y` satisfies `x y = z^2`, and `v(x) = (2, -1)`. -/
theorem v_cone_x :
    x k ^ 2 / y k * y k = x k ^ 2 ∧
      v (x k ^ 2 / y k) = ((toLex (2, -1) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  refine ⟨div_mul_cancel₀ _ y_ne_zero, ?_⟩
  rw [AddValuation.map_div, pow_two, AddValuation.map_mul, v_x, v_y, ← WithTop.coe_add,
    toLex_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub, toLex_sub]
  rfl

end Examples

end RankTwo

end Singularity
