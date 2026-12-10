/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Places of the function field of a Weierstrass curve

This file is for Proposition 23.3.5 of the handbook (Volume 10, Section 23.3), on the route of
Steps 3 and 4 that does not use Appendix A.6.9. Let `E` be a Weierstrass curve over a field `F`,
with coordinate ring `F[x, y]` and function field `F(E)`.

## Main definitions

* `Singularity.infinityValuation E`: the valuation of `F(E)` at the point at infinity `O`, the
  valuation at infinity of `F(x)` applied to the norm from `F[x, y]` down to `F[x]`.
* `Singularity.placeAtInfinity E`: the place of `F(E)` at `O`, as a valuation subring.
* `Singularity.evalAt h`: for a nonsingular affine point `P = (x₀, y₀)` of `E`, evaluation of
  `F[x, y]` at `P`, a ring map to `F`.
* `Singularity.affinePointIdeal h`: the maximal ideal of `P`, the kernel of `evalAt h`.
* `Singularity.placeAt h`: the place of `F(E)` at `P`, the local ring of `F[x, y]` at `P`, which
  is a valuation subring since its maximal ideal is principal.

## Main results

* `Singularity.algebraMap_mk_X_notMem_placeAtInfinity`: `x` is not in the place at infinity.
* `Singularity.algebraMap_mem_placeAtInfinity`: the constants lie in the place at infinity.
* `Singularity.mem_placeAt_iff`: `f` lies in the place at `P` if and only if `f b = a` for some
  `a, b` in `F[x, y]` with `b(P) ≠ 0`.
* `Singularity.exists_eq_affinePointIdeal`: over an algebraically closed field, every nonzero
  prime of the coordinate ring of an elliptic curve is the ideal of an affine point.
* `Singularity.eq_placeAtInfinity_or_eq_placeAt`: over an algebraically closed field, every
  proper valuation subring of `F(E)` that contains `F` is the place at infinity or the place at an
  affine point, for `E` elliptic.
-/

universe u

namespace Singularity

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate WithZero

variable {F : Type u} [Field F] (E : WeierstrassCurve F)

section Infinity

open scoped Classical

instance : Module.Finite F[X] E.toAffine.CoordinateRing :=
  .of_basis (CoordinateRing.basis E.toAffine)

lemma finrank_coordinateRing : Module.finrank F[X] E.toAffine.CoordinateRing = 2 := by
  rw [Module.finrank_eq_card_basis (CoordinateRing.basis E.toAffine), Fintype.card_fin]

/-- The valuation at infinity of `F(X)`, read on polynomials, is monotone in the degree. -/
lemma inftyValuation_le_iff {a b : F[X]} (hb : b ≠ 0) :
    RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) a) ≤
        RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) b) ↔ a.degree ≤ b.degree := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ ha, RatFunc.inftyValuation.polynomial _ hb,
    WithZero.exp_le_exp, Nat.cast_le, degree_eq_natDegree ha, degree_eq_natDegree hb,
    Nat.cast_le]

lemma inftyValuation_lt_iff {a b : F[X]} (hb : b ≠ 0) :
    RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) a) <
        RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) b) ↔ a.degree < b.degree := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, degree_zero, bot_lt_iff_ne_bot, ne_eq, degree_eq_bot, hb,
      not_false_eq_true, iff_true]
    exact (Valuation.pos_iff _).mpr (RatFunc.algebraMap_ne_zero hb)
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ ha, RatFunc.inftyValuation.polynomial _ hb,
    WithZero.exp_lt_exp, Nat.cast_lt, degree_eq_natDegree ha, degree_eq_natDegree hb,
    Nat.cast_lt]

lemma degree_norm_add_le (f g : E.toAffine.CoordinateRing) :
    (Algebra.norm F[X] (f + g)).degree ≤
      max (Algebra.norm F[X] f).degree (Algebra.norm F[X] g).degree := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  obtain ⟨p', q', rfl⟩ := exists_smul_basis_eq g
  have hfg : p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y +
      (p' • 1 + q' • mk E.toAffine Y) = (p + p') • 1 + (q + q') • mk E.toAffine Y := by
    rw [add_smul, add_smul]; abel
  rw [hfg, degree_norm_smul_basis, degree_norm_smul_basis, degree_norm_smul_basis]
  have h1 : 2 • (p + p').degree ≤ max (2 • p.degree) (2 • p'.degree) := by
    rcases le_max_iff.mp (degree_add_le p p') with h | h
    · exact le_max_of_le_left (nsmul_le_nsmul_right h 2)
    · exact le_max_of_le_right (nsmul_le_nsmul_right h 2)
  have h2 : 2 • (q + q').degree + 3 ≤ max (2 • q.degree + 3) (2 • q'.degree + 3) := by
    rcases le_max_iff.mp (degree_add_le q q') with h | h
    · exact le_max_of_le_left (add_le_add_left (nsmul_le_nsmul_right h 2) 3)
    · exact le_max_of_le_right (add_le_add_left (nsmul_le_nsmul_right h 2) 3)
  refine max_le (h1.trans ?_) (h2.trans ?_) <;> apply max_le_max <;> simp

/-- The valuation at infinity on the coordinate ring: the valuation at infinity of `F(X)`
applied to the norm from the coordinate ring down to `F[X]`. -/
noncomputable def infinityValuationAux : Valuation E.toAffine.CoordinateRing ℤᵐ⁰ where
  toFun f := RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) (Algebra.norm F[X] f))
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by simp only [map_mul]
  map_add_le_max' f g := by
    rcases le_max_iff.mp (degree_norm_add_le E f g) with h | h
    · rcases eq_or_ne (Algebra.norm F[X] f) 0 with hf | hf
      · rw [Algebra.norm_eq_zero_iff] at hf
        simp [hf]
      exact le_max_of_le_left ((inftyValuation_le_iff hf).mpr h)
    · rcases eq_or_ne (Algebra.norm F[X] g) 0 with hg | hg
      · rw [Algebra.norm_eq_zero_iff] at hg
        simp [hg]
      exact le_max_of_le_right ((inftyValuation_le_iff hg).mpr h)

lemma infinityValuationAux_apply (f : E.toAffine.CoordinateRing) :
    infinityValuationAux E f =
      RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) (Algebra.norm F[X] f)) := rfl

lemma le_supp_primeCompl :
    nonZeroDivisors E.toAffine.CoordinateRing ≤ (infinityValuationAux E).supp.primeCompl := by
  intro f hf
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, infinityValuationAux_apply,
    map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F)),
    Algebra.norm_eq_zero_iff]
  exact nonZeroDivisors.ne_zero hf

/-- The valuation of the function field `F(E)` at the point at infinity `O`. It is the
valuation `-2 ord_O`, normalised so that `x` has value `exp 2` and `y` has value `exp 3`. -/
noncomputable def infinityValuation : Valuation E.toAffine.FunctionField ℤᵐ⁰ :=
  (infinityValuationAux E).extendToLocalization (le_supp_primeCompl E) _

lemma infinityValuation_algebraMap (f : E.toAffine.CoordinateRing) :
    infinityValuation E (algebraMap _ E.toAffine.FunctionField f) = infinityValuationAux E f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

/-- The place of `F(E)` at the point at infinity `O`, as a valuation subring. -/
noncomputable def placeAtInfinity : ValuationSubring E.toAffine.FunctionField :=
  (infinityValuation E).valuationSubring

lemma mem_placeAtInfinity_iff (f : E.toAffine.FunctionField) :
    f ∈ placeAtInfinity E ↔ infinityValuation E f ≤ 1 := Iff.rfl

/-- The class of `x` is not in the place at infinity: `x` has a pole at `O`. -/
theorem algebraMap_mk_X_notMem_placeAtInfinity :
    algebraMap _ E.toAffine.FunctionField (mk E.toAffine (C X)) ∉ placeAtInfinity E := by
  have hx : mk E.toAffine (C X) = (X : F[X]) • (1 : E.toAffine.CoordinateRing) +
      (0 : F[X]) • mk E.toAffine Y := by
    rw [zero_smul, add_zero, smul, mul_one]
  rw [mem_placeAtInfinity_iff, infinityValuation_algebraMap, infinityValuationAux_apply, hx,
    norm_smul_basis, not_le]
  simp only [zero_mul, mul_zero, sub_zero, zero_pow two_ne_zero]
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ (pow_ne_zero 2 X_ne_zero),
    natDegree_pow, natDegree_X]
  simp

end Infinity

section Points

variable {E} {x₀ y₀ : F}

/-- Evaluation of the coordinate ring at an affine point `(x₀, y₀)` of `W(E)`. -/
noncomputable def evalAt (h : E.toAffine.Nonsingular x₀ y₀) :
    E.toAffine.CoordinateRing →+* F :=
  AdjoinRoot.lift (evalRingHom x₀) y₀ (by rw [eval₂_evalRingHom]; exact h.1)

lemma evalAt_mk (h : E.toAffine.Nonsingular x₀ y₀) (p : F[X][Y]) :
    evalAt h (mk E.toAffine p) = p.evalEval x₀ y₀ := by
  rw [evalAt, AdjoinRoot.lift_mk, eval₂_evalRingHom]

@[simp]
lemma evalAt_mk_C_X (h : E.toAffine.Nonsingular x₀ y₀) : evalAt h (mk E.toAffine (C X)) = x₀ := by
  rw [evalAt_mk]
  simp [evalEval_C]

@[simp]
lemma evalAt_mk_Y (h : E.toAffine.Nonsingular x₀ y₀) : evalAt h (mk E.toAffine Y) = y₀ := by
  rw [evalAt_mk]
  simp [evalEval]

lemma evalAt_algebraMap (h : E.toAffine.Nonsingular x₀ y₀) (c : F) :
    evalAt h (algebraMap F E.toAffine.CoordinateRing c) = c := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, AdjoinRoot.of, RingHom.comp_apply,
    evalAt_mk]
  simp

/-- The maximal ideal of the coordinate ring at an affine point `P = (x₀, y₀)`: the functions
that vanish at `P`. -/
noncomputable def affinePointIdeal (h : E.toAffine.Nonsingular x₀ y₀) :
    Ideal E.toAffine.CoordinateRing :=
  RingHom.ker (evalAt h)

lemma mem_affinePointIdeal_iff (h : E.toAffine.Nonsingular x₀ y₀) (f : E.toAffine.CoordinateRing) :
    f ∈ affinePointIdeal h ↔ evalAt h f = 0 :=
  RingHom.mem_ker

instance (h : E.toAffine.Nonsingular x₀ y₀) : (affinePointIdeal h).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, evalAt_algebraMap h c⟩

lemma XClass_mem_affinePointIdeal (h : E.toAffine.Nonsingular x₀ y₀) :
    XClass E.toAffine x₀ ∈ affinePointIdeal h := by
  rw [mem_affinePointIdeal_iff, XClass, evalAt_mk]
  simp [evalEval_C]

lemma YClass_mem_affinePointIdeal (h : E.toAffine.Nonsingular x₀ y₀) :
    YClass E.toAffine (C y₀) ∈ affinePointIdeal h := by
  rw [mem_affinePointIdeal_iff, YClass, evalAt_mk]
  simp

lemma isMaximal_XYIdeal (h : E.toAffine.Equation x₀ y₀) :
    (XYIdeal E.toAffine x₀ (C y₀)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ <|
    (quotientXYIdealEquiv (W' := E.toAffine) h).toMulEquiv.isField (Field.toIsField F)

lemma affinePointIdeal_eq_XYIdeal (h : E.toAffine.Nonsingular x₀ y₀) :
    affinePointIdeal h = XYIdeal E.toAffine x₀ (C y₀) :=
  ((isMaximal_XYIdeal h.1).eq_of_le (Ideal.IsMaximal.ne_top inferInstance) <| Ideal.span_le.mpr <|
    Set.insert_subset_iff.mpr ⟨XClass_mem_affinePointIdeal h,
      Set.singleton_subset_iff.mpr (YClass_mem_affinePointIdeal h)⟩).symm

/-- The basic relation at an affine point: `(Y - y₀) (Y + y₀ + a₁ X + a₃) = (X - x₀) g`. -/
lemma YClass_mul_eq (h : E.toAffine.Equation x₀ y₀) :
    YClass E.toAffine (C y₀) * mk E.toAffine (Y + C (C y₀ + C E.a₁ * X + C E.a₃)) =
      XClass E.toAffine x₀ * mk E.toAffine
        (C (X ^ 2 + C x₀ * X + C (x₀ ^ 2) + C E.a₂ * (X + C x₀) + C (E.a₄ - E.a₁ * y₀))) := by
  rw [YClass, XClass, ← map_mul, ← map_mul]
  refine AdjoinRoot.mk_eq_mk.mpr ⟨1, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' : (C (C (y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ -
      (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆))) : F[X][Y]) = 0 := by
    rw [h, sub_self, map_zero, map_zero]
  rw [WeierstrassCurve.Affine.polynomial]
  simp only [map_add, map_sub, map_mul, map_pow] at h' ⊢
  linear_combination -h'

/-- The local ring of `W(E)` at a nonsingular affine point, as a subalgebra of `F(E)`. -/
noncomputable abbrev localRingAt (h : E.toAffine.Nonsingular x₀ y₀) :
    Subalgebra E.toAffine.CoordinateRing E.toAffine.FunctionField :=
  Localization.subalgebra.ofField _ (affinePointIdeal h).primeCompl
    (affinePointIdeal h).primeCompl_le_nonZeroDivisors

instance : IsNoetherianRing E.toAffine.CoordinateRing :=
  inferInstanceAs (IsNoetherianRing (F[X][Y] ⧸ Ideal.span {E.toAffine.polynomial}))

lemma map_affinePointIdeal_eq_span (h : E.toAffine.Nonsingular x₀ y₀)
    {a b u g : E.toAffine.CoordinateRing} (hI : affinePointIdeal h = Ideal.span {a, b})
    (hu : u ∉ affinePointIdeal h) (hbu : b * u = a * g) :
    (affinePointIdeal h).map (algebraMap _ (localRingAt h)) =
      Ideal.span {algebraMap _ (localRingAt h) a} := by
  have ha : a ∈ affinePointIdeal h := hI ▸ Ideal.subset_span (Set.mem_insert _ _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha)))
  rw [hI, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨Ideal.mem_span_singleton_self _, ?_⟩
  obtain ⟨v, hv⟩ := IsLocalization.map_units (localRingAt h)
    (⟨u, hu⟩ : (affinePointIdeal h).primeCompl)
  rw [SetLike.mem_coe, Ideal.mem_comap]
  have : algebraMap _ (localRingAt h) b =
      algebraMap _ (localRingAt h) a * (algebraMap _ (localRingAt h) g * ↑v⁻¹) := by
    have hv' : (v : localRingAt h) = algebraMap _ _ u := hv
    rw [← mul_assoc, ← map_mul, ← hbu, map_mul, ← hv', mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem valuationRing_localRingAt (h : E.toAffine.Nonsingular x₀ y₀) :
    ValuationRing (localRingAt h) := by
  have : IsLocalRing (localRingAt h) :=
    IsLocalization.AtPrime.isLocalRing (localRingAt h) (affinePointIdeal h)
  have : IsNoetherianRing (localRingAt h) :=
    IsLocalization.isNoetherianRing (affinePointIdeal h).primeCompl _ inferInstance
  refine ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (localRingAt h)).out 5 2).mp ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (affinePointIdeal h) (localRingAt h)]
  have hrel := YClass_mul_eq h.1
  rcases (nonsingular_iff _ _).mp h |>.2 with hX | hY
  · refine ⟨⟨_, map_affinePointIdeal_eq_span h
      (by rw [affinePointIdeal_eq_XYIdeal, XYIdeal, Set.pair_comm]) ?_ hrel.symm⟩⟩
    rw [mem_affinePointIdeal_iff, evalAt_mk]
    simp only [evalEval_C, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    contrapose! hX
    linear_combination -hX
  · refine ⟨⟨_, map_affinePointIdeal_eq_span h (affinePointIdeal_eq_XYIdeal h) ?_ hrel⟩⟩
    rw [mem_affinePointIdeal_iff, evalAt_mk]
    simp only [evalEval, eval_add, eval_X, eval_C, eval_mul]
    contrapose! hY
    linear_combination hY

/-- The place of `F(E)` at a nonsingular affine point `P = (x₀, y₀)`: the local ring of `W(E)`
at `P`, a valuation subring of `F(E)`. -/
noncomputable def placeAt (h : E.toAffine.Nonsingular x₀ y₀) :
    ValuationSubring E.toAffine.FunctionField where
  toSubring := (localRingAt h).toSubring
  mem_or_inv_mem' f := by
    have := valuationRing_localRingAt h
    rcases ValuationRing.isInteger_or_isInteger (localRingAt h) f with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl (ha ▸ a.2)
    · exact Or.inr (ha ▸ a.2)

lemma algebraMap_ne_zero_of_notMem (h : E.toAffine.Nonsingular x₀ y₀)
    {b : E.toAffine.CoordinateRing} (hb : b ∉ affinePointIdeal h) :
    algebraMap _ E.toAffine.FunctionField b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 => hb (h0 ▸ Ideal.zero_mem _)

theorem mem_placeAt_iff (h : E.toAffine.Nonsingular x₀ y₀) (f : E.toAffine.FunctionField) :
    f ∈ placeAt h ↔ ∃ a b : E.toAffine.CoordinateRing, b ∉ affinePointIdeal h ∧
      f * algebraMap _ _ b = algebraMap _ _ a := by
  change (∃ (a s : E.toAffine.CoordinateRing) (_ : s ∈ (affinePointIdeal h).primeCompl),
    f = algebraMap _ _ a * (algebraMap _ _ s)⁻¹) ↔ _
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    exact ⟨a, s, hs, inv_mul_cancel_right₀ (algebraMap_ne_zero_of_notMem h hs) _⟩
  · rintro ⟨a, b, hb, hf⟩
    exact ⟨a, b, hb, by rw [← hf, mul_inv_cancel_right₀ (algebraMap_ne_zero_of_notMem h hb)]⟩

lemma algebraMap_mem_placeAt (h : E.toAffine.Nonsingular x₀ y₀)
    (a : E.toAffine.CoordinateRing) : algebraMap _ E.toAffine.FunctionField a ∈ placeAt h :=
  (mem_placeAt_iff h _).mpr ⟨a, 1, fun h1 => Ideal.IsMaximal.ne_top inferInstance
    ((Ideal.eq_top_iff_one _).mpr h1), by rw [map_one, mul_one]⟩

end Points

section Classification

/-! ### Every place of `F(E)` over `F` is `O` or an affine point -/

open scoped Classical

variable {E}

lemma le_of_two_nsmul_le {a b : WithBot ℕ} (h : 2 • a ≤ 2 • b) : a ≤ b := by
  rw [two_nsmul, two_nsmul] at h
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe m =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe n =>
      have h' : m + m ≤ n + n := by rw [← WithBot.coe_le_coe]; push_cast; exact h
      exact WithBot.coe_le_coe.mpr (by omega)

lemma lt_of_two_nsmul_lt {a b : WithBot ℕ} (h : 2 • a < 2 • b) : a < b := by
  rw [two_nsmul, two_nsmul] at h
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe n =>
    induction a using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe n
    | coe m =>
      have h' : m + m < n + n := by rw [← WithBot.coe_lt_coe]; push_cast; exact h
      exact WithBot.coe_lt_coe.mpr (by omega)

lemma add_one_le_of_two_nsmul_add_three_le {a b : WithBot ℕ} (h : 2 • a + 3 ≤ 2 • b) :
    a + 1 ≤ b := by
  rw [two_nsmul, two_nsmul] at h
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe m =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe n =>
      have h' : m + m + 3 ≤ n + n := by rw [← WithBot.coe_le_coe]; push_cast; exact h
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      omega

lemma add_one_lt_of_two_nsmul_add_three_lt {a b : WithBot ℕ} (h : 2 • a + 3 < 2 • b) :
    a + 1 < b := by
  rw [two_nsmul, two_nsmul] at h
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe n =>
    induction a using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe n
    | coe m =>
      have h' : m + m + 3 < n + n := by rw [← WithBot.coe_lt_coe]; push_cast; exact h
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe]
      omega

/-- If `f ^ 2 = t f + n` with `t` and `n` integral for `w`, then `f` is integral for `w`. -/
lemma valuation_le_one_of_sq_eq {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {f t n : K} (hf : f ^ 2 = t * f + n) (ht : w t ≤ 1) (hn : w n ≤ 1) :
    w f ≤ 1 := by
  by_contra! h1
  have hf0 : f ≠ 0 := by rintro rfl; simp at h1
  have hg : w f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h2 : (1 : K) = t * f⁻¹ + n * (f⁻¹ * f⁻¹) := by
    field_simp
    linear_combination hf
  have h3 : w (1 : K) < 1 := by
    rw [h2]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' ht).trans_lt hg
    · rw [map_mul, map_mul, ← mul_assoc]
      exact (mul_le_of_le_one_left' ((mul_le_of_le_one_left' hn).trans hg.le)).trans_lt hg
  simp at h3

/-- If `f ^ 2 = t f + n` with `w t < 1` and `w n < 1`, then `w f < 1`. -/
lemma valuation_lt_one_of_sq_eq {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {f t n : K} (hf : f ^ 2 = t * f + n) (ht : w t < 1) (hn : w n < 1) :
    w f < 1 := by
  by_contra! h1
  have hf0 : f ≠ 0 := by rintro rfl; simp at h1
  have hg : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  have h2 : (1 : K) = t * f⁻¹ + n * (f⁻¹ * f⁻¹) := by
    field_simp
    linear_combination hf
  have h3 : w (1 : K) < 1 := by
    rw [h2]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_right' hg).trans_lt ht
    · rw [map_mul, map_mul]
      exact (mul_le_of_le_one_right' (mul_le_one' hg hg)).trans_lt hn
  simp at h3

/-- An element of a valuation subring with value less than `1` has inverse outside it. -/
lemma inv_notMem_of_valuation_lt_one {K : Type*} [Field K] (V : ValuationSubring K) {g : K}
    (hg0 : g ≠ 0) (hg : V.valuation g < 1) : g⁻¹ ∉ V := by
  intro h2
  rw [← V.valuation_le_one_iff, map_inv₀] at h2
  have : (1 : V.ValueGroup) ≤ V.valuation g :=
    calc (1 : V.ValueGroup) = V.valuation g * (V.valuation g)⁻¹ :=
          (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hg0)).symm
      _ ≤ V.valuation g := mul_le_of_le_one_right' h2
  exact this.not_gt hg

/-- Two valuation subrings `A ≤ B` agree if every `g ∈ A` with `g⁻¹ ∉ A` has `g⁻¹ ∉ B`. -/
lemma valuationSubring_eq_of_le {K : Type*} [Field K] {A B : ValuationSubring K} (hAB : A ≤ B)
    (h : ∀ g : K, g ∈ A → g⁻¹ ∉ A → g⁻¹ ∉ B) : A = B := by
  refine le_antisymm hAB fun f hfB => ?_
  by_contra hfA
  rcases A.mem_or_inv_mem f with hf | hf
  · exact hfA hf
  · exact h f⁻¹ hf (by rwa [inv_inv]) (by rwa [inv_inv])

lemma functionField_algebraMap_C (c : F) :
    algebraMap F[X] E.toAffine.FunctionField (C c) = algebraMap F E.toAffine.FunctionField c := by
  rw [IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing,
    IsScalarTower.algebraMap_apply F E.toAffine.CoordinateRing E.toAffine.FunctionField,
    IsScalarTower.algebraMap_apply F F[X] E.toAffine.CoordinateRing, Polynomial.algebraMap_eq]

lemma algebraMap_polynomial_ne_zero {A : F[X]} (hA : A ≠ 0) :
    algebraMap F[X] E.toAffine.FunctionField A ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing,
    map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0
  have h1 : A • (1 : E.toAffine.CoordinateRing) + (0 : F[X]) • mk E.toAffine Y = 0 := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, h0]
  exact hA (smul_basis_eq_zero h1).1

lemma infinityValuation_algebraMap_polynomial (r : F[X]) :
    infinityValuation E (algebraMap F[X] E.toAffine.FunctionField r) =
      RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) (r ^ 2)) := by
  rw [IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing, infinityValuation_algebraMap,
    infinityValuationAux_apply, Algebra.norm_algebraMap_of_basis (CoordinateRing.basis E.toAffine),
    Fintype.card_fin]

/-- The constants lie in the place at infinity. -/
theorem algebraMap_mem_placeAtInfinity (c : F) :
    algebraMap F E.toAffine.FunctionField c ∈ placeAtInfinity E := by
  rw [← functionField_algebraMap_C, mem_placeAtInfinity_iff,
    infinityValuation_algebraMap_polynomial]
  have := (inftyValuation_le_iff (F := F) (a := C c ^ 2) one_ne_zero).mpr
    (by rw [degree_one, ← C_pow]; exact degree_C_le)
  rwa [map_one, map_one] at this

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation E.toAffine.FunctionField Γ)

/-- For a valuation that is trivial on `F` and has `w x > 1`, a nonzero polynomial `A` in `x`
has value `w(x) ^ deg A`. -/
lemma valuation_algebraMap_polynomial
    (hC : ∀ c : F, c ≠ 0 → w (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1)
    (hX : 1 < w (algebraMap F[X] E.toAffine.FunctionField X)) {A : F[X]} (hA : A ≠ 0) :
    w (algebraMap F[X] E.toAffine.FunctionField A) =
      w (algebraMap F[X] E.toAffine.FunctionField X) ^ A.natDegree := by
  induction hn : A.natDegree using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have hlead : w (algebraMap F[X] E.toAffine.FunctionField
      (C A.leadingCoeff * X ^ A.natDegree)) =
      w (algebraMap F[X] E.toAffine.FunctionField X) ^ n := by
    rw [map_mul, map_pow, map_mul, map_pow, hC _ (leadingCoeff_ne_zero.mpr hA), one_mul, hn]
  have hpos : 0 < w (algebraMap F[X] E.toAffine.FunctionField X) ^ n :=
    pow_pos (zero_lt_one.trans hX) n
  rw [← eraseLead_add_C_mul_X_pow A, map_add, Valuation.map_add_eq_of_lt_right, hlead]
  rw [hlead]
  rcases eq_or_ne A.eraseLead 0 with h0 | h0
  · rw [h0, map_zero, map_zero]; exact hpos
  rcases A.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
  · rw [ih _ (hn ▸ h) h0 rfl]
    exact pow_lt_pow_right₀ hX (hn ▸ h)
  · exact absurd h h0

lemma valuation_le_of_degree_le
    (hC : ∀ c : F, c ≠ 0 → w (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1)
    (hX : 1 < w (algebraMap F[X] E.toAffine.FunctionField X)) {A B : F[X]} (hB : B ≠ 0)
    (h : A.degree ≤ B.degree) :
    w (algebraMap F[X] E.toAffine.FunctionField A) ≤
      w (algebraMap F[X] E.toAffine.FunctionField B) := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [map_zero, map_zero]; exact zero_le
  rw [valuation_algebraMap_polynomial w hC hX hA, valuation_algebraMap_polynomial w hC hX hB]
  exact pow_le_pow_right₀ hX.le (natDegree_le_natDegree h)

lemma valuation_lt_of_degree_lt
    (hC : ∀ c : F, c ≠ 0 → w (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1)
    (hX : 1 < w (algebraMap F[X] E.toAffine.FunctionField X)) {A B : F[X]} (hB : B ≠ 0)
    (h : A.degree < B.degree) :
    w (algebraMap F[X] E.toAffine.FunctionField A) <
      w (algebraMap F[X] E.toAffine.FunctionField B) := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [map_zero, map_zero, Valuation.pos_iff]; exact algebraMap_polynomial_ne_zero hB
  rw [valuation_algebraMap_polynomial w hC hX hA, valuation_algebraMap_polynomial w hC hX hB]
  exact pow_lt_pow_right₀ hX (natDegree_lt_natDegree hA h)

/-- The quadratic relation `c ^ 2 = T c - N` of `c = p + q y`, with trace `T` and norm `N`. -/
lemma sq_smul_basis (p q : F[X]) :
    (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) ^ 2 =
      (p + p - q * (C E.a₁ * X + C E.a₃)) •
          (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) -
        Algebra.norm F[X] (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) •
          (1 : E.toAffine.CoordinateRing) := by
  rw [← sub_eq_zero, norm_smul_basis]
  have h0 : mk E.toAffine (Y ^ 2 + C (C E.a₁ * X + C E.a₃) * Y -
      C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆)) = 0 := AdjoinRoot.mk_self
  rw [← mul_zero (mk E.toAffine (C (q ^ 2))), ← h0]
  simp only [smul, mul_one, map_add, map_sub, map_mul, map_pow]
  ring

lemma algebraMap_sq_smul_basis (p q : F[X]) :
    algebraMap _ E.toAffine.FunctionField
        (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) ^ 2 =
      algebraMap F[X] E.toAffine.FunctionField (p + p - q * (C E.a₁ * X + C E.a₃)) *
          algebraMap _ E.toAffine.FunctionField
            (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) -
        algebraMap F[X] E.toAffine.FunctionField
          (Algebra.norm F[X] (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y)) := by
  rw [← map_pow, sq_smul_basis, map_sub, Algebra.smul_def (p + p - _),
    Algebra.smul_def (Algebra.norm F[X] _), mul_one, map_mul,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- Every element of `F(E)` times a nonzero polynomial in `x` is of the form `p + q y`. -/
lemma exists_mul_algebraMap_eq (f : E.toAffine.FunctionField) :
    ∃ p q r : F[X], r ≠ 0 ∧ f * algebraMap F[X] E.toAffine.FunctionField r =
      algebraMap _ _ (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E.toAffine.CoordinateRing) f
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := E.toAffine.FunctionField) hb
  obtain ⟨p₀, q₀, rfl⟩ := exists_smul_basis_eq b
  obtain ⟨p, q, hpq⟩ := exists_smul_basis_eq (a * mk E.toAffine
    (C p₀ + C q₀ * (-(Y : F[X][Y]) - C (C E.a₁ * X + C E.a₃))))
  refine ⟨p, q, Algebra.norm F[X] (p₀ • (1 : E.toAffine.CoordinateRing) + q₀ • mk E.toAffine Y),
    ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff]; exact nonZeroDivisors.ne_zero hb
  have hb' : p₀ • (1 : E.toAffine.CoordinateRing) + q₀ • mk E.toAffine Y =
      mk E.toAffine (C p₀ + C q₀ * Y) := by
    rw [smul, smul, mul_one, map_add, map_mul]
  rw [hpq, IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing,
    AdjoinRoot.algebraMap_eq, coe_norm_smul_basis, map_mul, ← hb', map_mul, map_mul]
  rw [hb'] at hb0 ⊢
  field_simp

lemma sq_eq_of_mul_eq {f : E.toAffine.FunctionField} {p q r : F[X]} (hr : r ≠ 0)
    (hfr : f * algebraMap F[X] E.toAffine.FunctionField r =
      algebraMap _ _ (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y)) :
    f ^ 2 = algebraMap F[X] E.toAffine.FunctionField (p + p - q * (C E.a₁ * X + C E.a₃)) /
        algebraMap F[X] E.toAffine.FunctionField r * f +
      -algebraMap F[X] E.toAffine.FunctionField
          (Algebra.norm F[X] (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y)) /
        algebraMap F[X] E.toAffine.FunctionField (r ^ 2) := by
  have h := algebraMap_sq_smul_basis (E := E) p q
  have hρ := algebraMap_polynomial_ne_zero (E := E) hr
  rw [← hfr] at h
  rw [map_pow]
  field_simp
  linear_combination h

lemma degree_trace_le {p q r : F[X]} (hp : p.degree ≤ r.degree) (hq : q.degree + 1 ≤ r.degree) :
    (p + p - q * (C E.a₁ * X + C E.a₃)).degree ≤ r.degree := by
  have h1 : (q * (C E.a₁ * X + C E.a₃)).degree ≤ r.degree :=
    (degree_mul_le _ _).trans ((add_le_add le_rfl degree_linear_le).trans hq)
  exact (degree_sub_le _ _).trans (max_le ((degree_add_le p p).trans (max_le hp hp)) h1)

lemma degree_trace_lt {p q r : F[X]} (hp : p.degree < r.degree) (hq : q.degree + 1 < r.degree) :
    (p + p - q * (C E.a₁ * X + C E.a₃)).degree < r.degree := by
  have h1 : (q * (C E.a₁ * X + C E.a₃)).degree < r.degree :=
    (degree_mul_le _ _).trans_lt ((add_le_add le_rfl degree_linear_le).trans_lt hq)
  exact (degree_sub_le _ _).trans_lt (max_lt ((degree_add_le p p).trans_lt (max_lt hp hp)) h1)

/-- A valuation trivial on `F` with a pole at `x` is integral on the place at infinity. -/
lemma valuation_le_one_of_mem_placeAtInfinity
    (hC : ∀ c : F, c ≠ 0 → w (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1)
    (hX : 1 < w (algebraMap F[X] E.toAffine.FunctionField X)) {f : E.toAffine.FunctionField}
    (hf : f ∈ placeAtInfinity E) : w f ≤ 1 := by
  obtain ⟨p, q, r, hr, hfr⟩ := exists_mul_algebraMap_eq f
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hN : (Algebra.norm F[X]
      (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y)).degree ≤ (r ^ 2).degree := by
    rw [← inftyValuation_le_iff hr2, ← infinityValuationAux_apply,
      ← infinityValuation_algebraMap, ← hfr, map_mul, infinityValuation_algebraMap_polynomial]
    exact mul_le_of_le_one_left' hf
  have hdeg := hN
  rw [degree_norm_smul_basis, degree_pow, max_le_iff] at hdeg
  refine valuation_le_one_of_sq_eq w (sq_eq_of_mul_eq hr hfr) ?_ ?_
  · rw [map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff w).mpr (algebraMap_polynomial_ne_zero hr))).mpr
      (valuation_le_of_degree_le w hC hX hr (degree_trace_le (le_of_two_nsmul_le hdeg.1)
        (add_one_le_of_two_nsmul_add_three_le hdeg.2)))
  · rw [map_div₀, Valuation.map_neg]
    exact (div_le_one₀ ((Valuation.pos_iff w).mpr (algebraMap_polynomial_ne_zero hr2))).mpr
      (valuation_le_of_degree_le w hC hX hr2 hN)

lemma valuation_lt_one_of_infinityValuation_lt_one
    (hC : ∀ c : F, c ≠ 0 → w (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1)
    (hX : 1 < w (algebraMap F[X] E.toAffine.FunctionField X)) {f : E.toAffine.FunctionField}
    (hf : infinityValuation E f < 1) : w f < 1 := by
  obtain ⟨p, q, r, hr, hfr⟩ := exists_mul_algebraMap_eq f
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hN : (Algebra.norm F[X]
      (p • (1 : E.toAffine.CoordinateRing) + q • mk E.toAffine Y)).degree < (r ^ 2).degree := by
    rw [← inftyValuation_lt_iff hr2, ← infinityValuationAux_apply,
      ← infinityValuation_algebraMap, ← hfr, map_mul, infinityValuation_algebraMap_polynomial]
    exact mul_lt_of_lt_one_left ((Valuation.pos_iff _).mpr (RatFunc.algebraMap_ne_zero hr2)) hf
  have hdeg := hN
  rw [degree_norm_smul_basis, degree_pow, max_lt_iff] at hdeg
  refine valuation_lt_one_of_sq_eq w (sq_eq_of_mul_eq hr hfr) ?_ ?_
  · rw [map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff w).mpr (algebraMap_polynomial_ne_zero hr))).mpr
      (valuation_lt_of_degree_lt w hC hX hr (degree_trace_lt (lt_of_two_nsmul_lt hdeg.1)
        (add_one_lt_of_two_nsmul_add_three_lt hdeg.2)))
  · rw [map_div₀, Valuation.map_neg]
    exact (div_lt_one₀ ((Valuation.pos_iff w).mpr (algebraMap_polynomial_ne_zero hr2))).mpr
      (valuation_lt_of_degree_lt w hC hX hr2 hN)

lemma valuation_C_eq_one (V : ValuationSubring E.toAffine.FunctionField)
    (hF : ∀ c : F, algebraMap F E.toAffine.FunctionField c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F[X] E.toAffine.FunctionField (C c)) = 1 := by
  rw [functionField_algebraMap_C]
  refine le_antisymm ((V.valuation_le_one_iff _).mpr (hF c)) ?_
  have h1 := (V.valuation_le_one_iff _).mpr (hF c⁻¹)
  calc (1 : V.ValueGroup)
      = V.valuation (algebraMap F E.toAffine.FunctionField c *
          algebraMap F E.toAffine.FunctionField c⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    _ ≤ _ := by rw [map_mul]; exact mul_le_of_le_one_right' h1

/-- A valuation subring containing `F` but not `x` is the place at infinity. -/
theorem eq_placeAtInfinity_of_notMem (V : ValuationSubring E.toAffine.FunctionField)
    (hF : ∀ c : F, algebraMap F E.toAffine.FunctionField c ∈ V)
    (hX : algebraMap F[X] E.toAffine.FunctionField X ∉ V) : V = placeAtInfinity E := by
  have hC := valuation_C_eq_one V hF
  have hX' : 1 < V.valuation (algebraMap F[X] E.toAffine.FunctionField X) := by
    rw [← not_le, V.valuation_le_one_iff]; exact hX
  refine (valuationSubring_eq_of_le (fun f hf => (V.valuation_le_one_iff f).mp
    (valuation_le_one_of_mem_placeAtInfinity _ hC hX' hf)) fun g hg hg' => ?_).symm
  have hg0 : g ≠ 0 := by rintro rfl; exact hg' (by rw [inv_zero]; exact zero_mem _)
  have hlt : infinityValuation E g < 1 := by
    by_contra! h1
    exact hg' ((mem_placeAtInfinity_iff E _).mpr (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1))
  exact inv_notMem_of_valuation_lt_one V hg0
    (valuation_lt_one_of_infinityValuation_lt_one _ hC hX' hlt)

/-- An ideal containing `X - x₀` and `Y - y₀`, other than the unit ideal, is the ideal of the
point `(x₀, y₀)`. -/
lemma eq_affinePointIdeal_of_mem {p : Ideal E.toAffine.CoordinateRing} (hp : p ≠ ⊤) {x₀ y₀ : F}
    (h : E.toAffine.Nonsingular x₀ y₀) (hx : XClass E.toAffine x₀ ∈ p)
    (hy : YClass E.toAffine (C y₀) ∈ p) : p = affinePointIdeal h := by
  rw [affinePointIdeal_eq_XYIdeal]
  exact ((isMaximal_XYIdeal h.1).eq_of_le hp (Ideal.span_le.mpr
    (Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩))).symm

/-- Over an algebraically closed field, every nonzero prime of the coordinate ring of an elliptic
curve is the ideal of an affine point. -/
theorem exists_eq_affinePointIdeal [IsAlgClosed F] [E.IsElliptic]
    (p : Ideal E.toAffine.CoordinateRing) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ (x₀ y₀ : F) (h : E.toAffine.Nonsingular x₀ y₀), p = affinePointIdeal h := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hJ : p.under F[X] ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem ha0 ha (Algebra.IsIntegral.isIntegral a)
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (p.under F[X])).principal
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hJ (by rw [hg]; exact Submodule.span_singleton_eq_bot.mpr rfl)
  have hgI : (Ideal.span {g}).IsPrime := by
    have := Ideal.IsPrime.under F[X] p
    rwa [hg] at this
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp hgI
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root g (degree_pos_of_irreducible hgp.irreducible).ne'
  obtain ⟨k, hk⟩ := dvd_iff_isRoot.mpr hx₀
  obtain ⟨u, rfl⟩ := (hgp.irreducible.isUnit_or_isUnit hk).resolve_left (not_isUnit_X_sub_C x₀)
  have hX : X - C x₀ ∈ p.under F[X] := by
    rw [hg]
    exact Ideal.mem_span_singleton'.mpr ⟨↑u⁻¹, by
      rw [hk, mul_comm, mul_assoc, Units.mul_inv, mul_one]⟩
  have hxp : XClass E.toAffine x₀ ∈ p := hX
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X + C (-(x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  have he₁ : E.toAffine.Equation x₀ y₁ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hy₁
    linear_combination hy₁
  have hptop : p ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have hmem : YClass E.toAffine (C y₁) * mk E.toAffine (Y + C (C y₁ + C E.a₁ * X + C E.a₃)) ∈
      p := by
    rw [YClass_mul_eq he₁]; exact Ideal.mul_mem_right _ _ hxp
  rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with hy | hy
  · exact ⟨x₀, y₁, equation_iff_nonsingular.mp he₁, eq_affinePointIdeal_of_mem hptop _ hxp hy⟩
  · have he₂ := (WeierstrassCurve.Affine.equation_neg x₀ y₁).mpr he₁
    refine ⟨x₀, _, equation_iff_nonsingular.mp he₂, eq_affinePointIdeal_of_mem hptop _ hxp ?_⟩
    have : YClass E.toAffine (C (E.toAffine.negY x₀ y₁)) =
        mk E.toAffine (Y + C (C y₁ + C E.a₁ * X + C E.a₃)) -
          mk E.toAffine (C (C E.a₁)) * XClass E.toAffine x₀ := by
      rw [YClass, XClass, ← map_mul, ← map_sub, WeierstrassCurve.Affine.negY]
      congr 1
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    rw [this]
    exact Ideal.sub_mem _ hy (Ideal.mul_mem_left _ _ hxp)

/-- A proper valuation subring containing the coordinate ring is the place at an affine
point. -/
theorem exists_eq_placeAt_of_forall_mem [IsAlgClosed F] [E.IsElliptic]
    (V : ValuationSubring E.toAffine.FunctionField) (hV : V ≠ ⊤)
    (hR : ∀ a : E.toAffine.CoordinateRing, algebraMap _ E.toAffine.FunctionField a ∈ V) :
    ∃ (x₀ y₀ : F) (h : E.toAffine.Nonsingular x₀ y₀), V = placeAt h := by
  let ψ : E.toAffine.CoordinateRing →+* V := (algebraMap _ _).codRestrict V.toSubring hR
  let p := (IsLocalRing.maximalIdeal V).comap ψ
  have hpv (a : E.toAffine.CoordinateRing) :
      a ∈ p ↔ V.valuation (algebraMap _ E.toAffine.FunctionField a) < 1 :=
    Ideal.mem_comap.trans (V.valuation_lt_one_iff (ψ a))
  have hone (b : E.toAffine.CoordinateRing) (hb : b ∉ p) :
      V.valuation (algebraMap _ E.toAffine.FunctionField b) = 1 := by
    rw [hpv, not_lt] at hb
    exact le_antisymm ((V.valuation_le_one_iff _).mpr (hR b)) hb
  have hp0 : p ≠ ⊥ := by
    intro hp
    apply hV
    rw [eq_top_iff]
    intro f _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E.toAffine.CoordinateRing) f
    have hbp : b ∉ p := by rw [hp, Ideal.mem_bot]; exact nonZeroDivisors.ne_zero hb
    rw [← V.valuation_le_one_iff, map_div₀, hone b hbp, div_one]
    exact (V.valuation_le_one_iff _).mpr (hR a)
  have : p.IsPrime := Ideal.IsPrime.comap ψ
  obtain ⟨x₀, y₀, h, hph⟩ := exists_eq_affinePointIdeal p hp0
  refine ⟨x₀, y₀, h, (valuationSubring_eq_of_le (fun f hf => ?_) fun g hg hg' => ?_).symm⟩
  · obtain ⟨a, b, hb, hfab⟩ := (mem_placeAt_iff h f).mp hf
    rw [← hph] at hb
    have h1 := congrArg V.valuation hfab
    rw [map_mul, hone b hb, mul_one] at h1
    rw [← V.valuation_le_one_iff, h1]
    exact (V.valuation_le_one_iff _).mpr (hR a)
  · obtain ⟨a, b, hb, hgab⟩ := (mem_placeAt_iff h g).mp hg
    have hg0 : g ≠ 0 := by rintro rfl; exact hg' (by rw [inv_zero]; exact zero_mem _)
    have ha : a ∈ affinePointIdeal h := by
      by_contra ha
      exact hg' ((mem_placeAt_iff h _).mpr ⟨b, a, ha, by
        rw [← hgab, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]⟩)
    rw [← hph] at ha hb
    have h1 := congrArg V.valuation hgab
    rw [map_mul, hone b hb, mul_one] at h1
    exact inv_notMem_of_valuation_lt_one V hg0 (h1 ▸ (hpv a).mp ha)

/-- **Classification of places.** Over an algebraically closed field `F`, every proper valuation
subring of `F(E)` containing `F` is the place at infinity or the place at an affine point. -/
theorem eq_placeAtInfinity_or_eq_placeAt [IsAlgClosed F] [E.IsElliptic]
    (V : ValuationSubring E.toAffine.FunctionField)
    (hF : ∀ c : F, algebraMap F E.toAffine.FunctionField c ∈ V) (hV : V ≠ ⊤) :
    V = placeAtInfinity E ∨ ∃ (x₀ y₀ : F) (h : E.toAffine.Nonsingular x₀ y₀), V = placeAt h := by
  by_cases hR : ∀ a : E.toAffine.CoordinateRing, algebraMap _ E.toAffine.FunctionField a ∈ V
  · exact Or.inr (exists_eq_placeAt_of_forall_mem V hV hR)
  refine Or.inl (eq_placeAtInfinity_of_notMem V hF fun hX => hR fun a => ?_)
  have hP (A : F[X]) : algebraMap F[X] E.toAffine.FunctionField A ∈ V := by
    rw [A.as_sum_range_C_mul_X_pow, map_sum]
    exact sum_mem fun i _ => by
      rw [map_mul, map_pow, functionField_algebraMap_C]; exact mul_mem (hF _) (pow_mem hX _)
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq a
  refine (V.valuation_le_one_iff _).mp (valuation_le_one_of_sq_eq V.valuation
    (by rw [algebraMap_sq_smul_basis, sub_eq_add_neg]) ((V.valuation_le_one_iff _).mpr (hP _)) ?_)
  rw [Valuation.map_neg]; exact (V.valuation_le_one_iff _).mpr (hP _)

end Classification

end Singularity
