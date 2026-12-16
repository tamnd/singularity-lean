/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LiftPoint

/-!
# Near arcs are moved little

This file is part of item F36 of the plan for Statement F (issue #1434), the movedLe step of the
invisible branch. It proves the direction "near implies movedLe": the bound
`Singularity.Arc.CurveSetting.LiftArcMovedLe` on the arc of a lift follows from nearness of the
arc coefficients to the image of `K`, or from equivariance of a lift that is rational at its
scale. Only this direction is proved here; no converse is claimed. It also records the residue
condition that the bound forces on the lift `D` of the action (Lemma R).

* Lemma N. If an isometry `h` fixes `η(K)` and a set `M` pointwise, and every higher coefficient
  of an arc lies within `c |η(g)| / Λ^m` of a point of `M`, then `h` moves every coefficient by at
  most that much: `|h(x) - x| = |h(x - a) - (x - a)| ≤ |x - a|`. A set `M` that every such `h`
  fixes is the perfect hull of `η(K)`, since Frobenius is injective.
* Lemma H. Two ring maps `K → P[[X]]` with the same constant terms that agree on `k` and on a
  family `t` over which `K` is separable are equal (Hensel uniqueness): for `g ∈ K` with minimal
  polynomial `f` over `k(t)`, the images `a` and `b` of `g` are roots of the same polynomial, and
  `(b - a) (f'(a) + q (b - a)) = 0`, where the second factor has constant term the image of
  `f'(g) ≠ 0`. So an isometry that fixes `η(K)` and the values of an arc on `t` fixes every
  coefficient of the arc. This is uniqueness and equivariance only; the construction of a lift
  that is rational at its scale is not part of this file.
* Lemma T. For the arc of a lift at scale `λ`, the bound `|h(φ_m(g)) - φ_m(g)| |λ|^m ≤ c |η(g)|`
  is the twisted bound `|h(a_m) - (h(λ)/λ)^m a_m| ≤ c |η(g)|` on the coefficients `a_m` of the
  lift, since `h(λ^(-m) a) - λ^(-m) a = h(λ)^(-m) (h(a) - (h(λ)/λ)^m a)` and `|h(λ)| = |λ|`.
* Lemma R. The moved bound for one lift of `D` at scale `λ` forces the residue condition
  `|h(D_m(η(g))) - (h(λ)/λ)^m D_m(η(g))| < 1` on the unit ball, which does not mention the lift,
  since the coefficients of a lift of `D` on the unit ball agree with the values of `D` modulo the
  open unit ball. So the moved bound is an obstruction on the lift `D` of the action and the
  scale, and no choice of lift removes it.

## Main definitions

* `Singularity.Arc.perfectHullSet`: the elements of `P` with a `p^e`-th power in `η(K)`.

## Main results

* `Singularity.Arc.arcCoeffsMovedLe_of_near` and
  `Singularity.Arc.exists_arcCoeffsMovedLe_of_arcCoeffsNear` (Lemma N).
* `Singularity.Hull.IsIsometryFixing.union_perfectHullSet`.
* `Singularity.Arc.ringHom_powerSeries_ext` and `Singularity.Arc.arcCoeffsMovedLe_zero_of_map_eq`
  (Lemma H).
* `Singularity.Arc.CurveSetting.arcCoeffsMovedLe_arc_iff` (Lemma T).
* `Singularity.Arc.CurveSetting.liftArcMovedLe_of_arcCoeffsNear`,
  `Singularity.Arc.CurveSetting.liftArcMovedLe_of_coeff_mem` and
  `Singularity.Arc.CurveSetting.liftArcMovedLe_of_twist`.
* `Singularity.Arc.CurveSetting.residue_moved_of_liftArcMovedLe` (Lemma R).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Arc

open Hull

section Moved

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0}

/-- Lemma N: an isometry fixing `η(K)` and the set `M` pointwise moves each coefficient of an arc
whose coefficients lie near `M` by at most the nearness bound. -/
theorem arcCoeffsMovedLe_of_near {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P} {Λ c : ℝ≥0}
    {M : Set P} (hφ : ∀ g, constantCoeff (φ g) = η g)
    (hnear : ∀ g m, 0 < m → ∃ a ∈ M, w (coeff m (φ g) - a) * Λ ^ m ≤ c * w (η g))
    {h : P ≃ₐ[k] P} (hh : IsIsometryFixing w ((η.fieldRange : Set P) ∪ M) h) :
    ArcCoeffsMovedLe w η φ Λ h c := by
  intro g m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, hφ, hh.2 _ (Or.inl (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩)),
      sub_self, map_zero, zero_mul]
    exact zero_le
  · obtain ⟨a, ha, hle⟩ := hnear g m hm
    refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) hle
    have he : h (coeff m (φ g)) - coeff m (φ g) =
        h (coeff m (φ g) - a) - (coeff m (φ g) - a) := by
      rw [map_sub, hh.2 a (Or.inr ha)]
      ring
    rw [he]
    exact (Valuation.map_sub _ _ _).trans (max_le (hh.1 _).le le_rfl)

/-- Lemma N with the nearness predicate `ArcCoeffsNear`. -/
theorem exists_arcCoeffsMovedLe_of_arcCoeffsNear {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P}
    {Λ : ℝ≥0} {M : Set P} (hφ : ∀ g, constantCoeff (φ g) = η g)
    (hnear : ArcCoeffsNear w η φ Λ M) {h : P ≃ₐ[k] P}
    (hh : IsIsometryFixing w ((η.fieldRange : Set P) ∪ M) h) :
    ∃ c : ℝ≥0, c < 1 ∧ ArcCoeffsMovedLe w η φ Λ h c := by
  obtain ⟨c, hc, hn⟩ := hnear
  exact ⟨c, hc, arcCoeffsMovedLe_of_near hφ hn hh⟩

variable (p : ℕ) in
/-- The perfect hull of `η(K)` inside `P`: the elements with a `p^e`-th power in `η(K)`. -/
def perfectHullSet (η : K →ₐ[k] P) : Set P :=
  {x | ∃ e : ℕ, x ^ p ^ e ∈ η.fieldRange}

/-- An isometry fixing `η(K)` fixes the perfect hull of `η(K)`, since Frobenius is injective. -/
theorem _root_.Singularity.Hull.IsIsometryFixing.union_perfectHullSet (p : ℕ) [ExpChar P p]
    {η : K →ₐ[k] P} {h : P ≃ₐ[k] P} (hh : IsIsometryFixing w (η.fieldRange : Set P) h) :
    IsIsometryFixing w ((η.fieldRange : Set P) ∪ perfectHullSet p η) h := by
  refine ⟨hh.1, ?_⟩
  rintro x (hx | ⟨e, hx⟩)
  · exact hh.2 x hx
  · have h1 : (h x - x) ^ p ^ e = 0 := by
      rw [sub_pow_expChar_pow, ← map_pow, hh.2 _ hx, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h1)

omit [Algebra k P] in
/-- Lemma H, uniqueness: two ring maps `K → P[[X]]` that agree on `k` and on `t` and have the
same constant terms are equal when `K` is separable over `k(t)`. -/
theorem ringHom_powerSeries_ext {ι : Type*} {t : ι → K}
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    {φ₁ φ₂ : K →+* PowerSeries P} (hk : ∀ c : k, φ₁ (algebraMap k K c) = φ₂ (algebraMap k K c))
    (ht : ∀ i, φ₁ (t i) = φ₂ (t i))
    (h0 : ∀ g, constantCoeff (φ₁ g) = constantCoeff (φ₂ g)) : φ₁ = φ₂ := by
  let E : IntermediateField k K :=
    { carrier := {x | φ₁ x = φ₂ x}
      mul_mem' := fun {a b} (ha : φ₁ a = φ₂ a) (hb : φ₁ b = φ₂ b) => by
        change φ₁ (a * b) = φ₂ (a * b)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        change φ₁ 1 = φ₂ 1
        rw [map_one, map_one]
      add_mem' := fun {a b} (ha : φ₁ a = φ₂ a) (hb : φ₁ b = φ₂ b) => by
        change φ₁ (a + b) = φ₂ (a + b)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change φ₁ 0 = φ₂ 0
        rw [map_zero, map_zero]
      algebraMap_mem' := hk
      inv_mem' := fun x (hx : φ₁ x = φ₂ x) => by
        change φ₁ x⁻¹ = φ₂ x⁻¹
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [inv_zero, map_zero, map_zero]
        · calc φ₁ x⁻¹ = φ₁ x⁻¹ * φ₂ (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0, map_one, mul_one]
            _ = φ₁ (x⁻¹ * x) * φ₂ x⁻¹ := by rw [map_mul, map_mul, hx]; ring
            _ = φ₂ x⁻¹ := by rw [inv_mul_cancel₀ hx0, map_one, one_mul] }
  have hF : IntermediateField.adjoin k (Set.range t) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ht i)
  have hψ : φ₂.comp (algebraMap (IntermediateField.adjoin k (Set.range t)) K) =
      φ₁.comp (algebraMap (IntermediateField.adjoin k (Set.range t)) K) :=
    RingHom.ext fun x => (hF x.2).symm
  refine RingHom.ext fun g => ?_
  have hsep := Algebra.IsSeparable.isSeparable (IntermediateField.adjoin k (Set.range t)) g
  have heval : ∀ φ' : K →+* PowerSeries P,
      ∀ q : Polynomial (IntermediateField.adjoin k (Set.range t)),
      (q.map (φ'.comp (algebraMap _ K))).eval (φ' g) = φ' (Polynomial.aeval g q) := by
    intro φ' q
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, Polynomial.aeval_def]
  have h1 := heval φ₁ (minpoly _ g)
  have h2 := heval φ₂ (minpoly _ g)
  rw [minpoly.aeval, map_zero] at h1 h2
  rw [hψ] at h2
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion
    ((minpoly (IntermediateField.adjoin k (Set.range t)) g).map
      (φ₁.comp (algebraMap _ K))) (φ₁ g) (φ₂ g - φ₁ g)
  rw [add_sub_cancel, h1, h2, zero_add] at hq
  have hfac : (φ₂ g - φ₁ g) *
      (((minpoly (IntermediateField.adjoin k (Set.range t)) g).map
        (φ₁.comp (algebraMap _ K))).derivative.eval (φ₁ g) + q * (φ₂ g - φ₁ g)) = 0 := by
    linear_combination -hq
  rcases mul_eq_zero.1 hfac with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    have hc := congrArg constantCoeff h
    rw [map_add, map_mul, map_sub, h0 g, sub_self, mul_zero, add_zero, map_zero,
      Polynomial.derivative_map, heval] at hc
    exact Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval _ g)
      ((map_eq_zero_iff (constantCoeff.comp φ₁) (constantCoeff.comp φ₁).injective).1 hc)

/-- Lemma H, equivariance: an automorphism fixing `η(K)` and the values of an arc on `t`
coefficientwise fixes every coefficient of the arc, when `K` is separable over `k(t)`. -/
theorem arcCoeffsMovedLe_zero_of_map_eq {ι : Type*} {t : ι → K}
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P} (hφ : ∀ g, constantCoeff (φ g) = η g)
    {h : P ≃ₐ[k] P} (hh : ∀ x ∈ η.fieldRange, h x = x)
    (ht : ∀ i, PowerSeries.map (h : P →+* P) (φ (t i)) = φ (t i)) (Λ : ℝ≥0) :
    ArcCoeffsMovedLe w η φ Λ h 0 := by
  have hk : ∀ c : k, ((PowerSeries.map (h : P →+* P)).comp (φ : K →+* PowerSeries P))
      (algebraMap k K c) = (φ : K →+* PowerSeries P) (algebraMap k K c) := by
    intro c
    change PowerSeries.map (h : P →+* P) (φ (algebraMap k K c)) = φ (algebraMap k K c)
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply, map_C]
    exact congrArg C (h.commutes c)
  have h0 : ∀ g, constantCoeff (((PowerSeries.map (h : P →+* P)).comp
      (φ : K →+* PowerSeries P)) g) = constantCoeff ((φ : K →+* PowerSeries P) g) := by
    intro g
    change constantCoeff (PowerSeries.map (h : P →+* P) (φ g)) = constantCoeff (φ g)
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hφ]
    exact hh _ (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩)
  have he := ringHom_powerSeries_ext (t := t) hk ht h0
  intro g m
  have hm := congrArg (coeff m) (RingHom.congr_fun he g)
  change coeff m (PowerSeries.map (h : P →+* P) (φ g)) = coeff m (φ g) at hm
  rw [coeff_map] at hm
  change h (coeff m (φ g)) = coeff m (φ g) at hm
  rw [hm, sub_self, map_zero, zero_mul, zero_mul]

end Moved

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} {φ₀ : S.A →+* PowerSeries S.P}
  (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀)

include hφ₀ in
/-- The constant term of the arc of a lift at `g` is `η(g)`. -/
private theorem constantCoeff_arc (g : K) : constantCoeff (S.arc hφ₀ g) = S.η g := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact (isConvergentArc_arc hφ₀).const g

/-- Lemma T: the bound on the moved coefficients of the arc of a lift is the bound on the
coefficients of the lift moved by the twist `h(λ)/λ` of the scale. -/
theorem arcCoeffsMovedLe_arc_iff {h : S.P ≃ₐ[k] S.P} (hh : ∀ x, S.w (h x) = S.w x) (c : ℝ≥0) :
    ArcCoeffsMovedLe S.w S.η (S.arc hφ₀) (S.w S.lam) h c ↔ ∀ g m,
      S.w (h (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) -
        (h S.lam / S.lam) ^ m * coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) ≤ c * S.w (S.η g) := by
  have hhl : h S.lam ≠ 0 := (map_ne_zero h).2 S.lam_ne
  have hw0 : S.w S.lam ≠ 0 := (Valuation.ne_zero_iff _).2 S.lam_ne
  refine forall_congr' fun g => forall_congr' fun m => ?_
  have he : h (coeff m (S.arc hφ₀ g)) - coeff m (S.arc hφ₀ g) =
      (h S.lam)⁻¹ ^ m * (h (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) -
        (h S.lam / S.lam) ^ m * coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) := by
    rw [coeff_arc, map_mul, map_pow, map_inv₀, mul_sub, ← mul_assoc, ← mul_pow, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ hhl, one_mul]
  rw [he, map_mul, map_pow, map_inv₀, hh, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hw0, one_pow,
    one_mul]

/-- The bound on the arc of a lift holds when its coefficients lie near the perfect hull of
`η(K)`. -/
theorem liftArcMovedLe_of_arcCoeffsNear
    (hnear : ArcCoeffsNear S.w S.η (S.arc hφ₀) (S.w S.lam) (perfectHullSet p S.η)) :
    S.LiftArcMovedLe hφ₀ := by
  have : ExpChar S.P p := ExpChar.prime Fact.out
  intro h hh
  exact exists_arcCoeffsMovedLe_of_arcCoeffsNear (constantCoeff_arc hφ₀) hnear
    (hh.union_perfectHullSet p)

/-- The bound on the arc of a lift holds, with `c = 0`, when its coefficients lie in `η(K)`. -/
theorem liftArcMovedLe_of_coeff_mem (hmem : ∀ g m, coeff m (S.arc hφ₀ g) ∈ S.η.fieldRange) :
    S.LiftArcMovedLe hφ₀ := fun h hh =>
  ⟨0, one_pos, fun g m => le_of_eq (by rw [hh.2 _ (hmem g m), sub_self, map_zero, zero_mul,
    zero_mul])⟩

/-- Lemma H for the arc of a lift: if `K` is separable over `k(t)` and every isometry `h` fixing
`η(K)` moves the lift at each `η(t_i)` by the twist `h(λ)/λ` of the scale, then the bound on the
arc holds with `c = 0`. -/
theorem liftArcMovedLe_of_twist {ι : Type*} {t : ι → K}
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    (ht : ∀ h : S.P ≃ₐ[k] S.P, IsIsometryFixing S.w (S.η.fieldRange : Set S.P) h → ∀ i,
      PowerSeries.map (h : S.P →+* S.P) (φ₀ ⟨S.η (t i), S.mem_A (t i)⟩) =
        PowerSeries.rescale (h S.lam / S.lam) (φ₀ ⟨S.η (t i), S.mem_A (t i)⟩)) :
    S.LiftArcMovedLe hφ₀ := by
  intro h hh
  have hhl : h S.lam ≠ 0 := (map_ne_zero h).2 S.lam_ne
  refine ⟨0, one_pos, arcCoeffsMovedLe_zero_of_map_eq (t := t) (constantCoeff_arc hφ₀) hh.2
    (fun i => ?_) _⟩
  ext m
  have hm := congrArg (coeff m) (ht h hh i)
  rw [coeff_map, coeff_rescale] at hm
  rw [coeff_map, coeff_arc, map_mul, map_pow, map_inv₀]
  simp only [RingHom.coe_coe] at hm ⊢
  rw [hm, ← mul_assoc, ← mul_pow, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hhl, one_mul]

/-- **The residue condition of the moved bound** (Lemma R). If the arc of one restricted series
lift of `D` at the scale `λ` satisfies the moved bound, then every isometry `h` fixing `η(K)`
moves the values of `D` on the unit ball of `η(K)` by the twist `ρ = h(λ)/λ` modulo the open unit
ball: `|h(D_m(η(g))) - ρ^m D_m(η(g))| < 1`. The conclusion mentions only `D` and `λ`, not the
lift. So if it fails for some `h`, then no restricted series lift of `D` satisfies the moved bound
at scale `λ`. A different lift changes the coefficients only by elements of the open unit ball,
and a different scale changes `ρ` only by the scalar `h(c)/c`. In such a case it is `D` that has
to be chosen differently. Under the field `const`, the bound in the conclusion holds for every
lift of the action, every scale and every isometry, so this lemma never rules out a lift; the
lift-independent test lies below the residue level. -/
theorem residue_moved_of_liftArcMovedLe (hmv : S.LiftArcMovedLe hφ₀) {h : S.P ≃ₐ[k] S.P}
    (hh : IsIsometryFixing S.w (S.η.fieldRange : Set S.P) h) {g : K} (hg : S.w (S.η g) ≤ 1)
    (m : ℕ) :
    S.w (h (S.D m ⟨S.η g, S.mem_A g⟩ : S.P) -
      (h S.lam / S.lam) ^ m * (S.D m ⟨S.η g, S.mem_A g⟩ : S.P)) < 1 := by
  obtain ⟨c, hc, hmc⟩ := hmv h hh
  have h1 : S.w (h (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) -
      (h S.lam / S.lam) ^ m * coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) < 1 :=
    ((arcCoeffsMovedLe_arc_iff hφ₀ hh.1 c).1 hmc g m).trans_lt
      ((mul_le_of_le_one_right (by positivity) hg).trans_lt hc)
  have h2 : S.w (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩) - (S.D m ⟨S.η g, S.mem_A g⟩ : S.P)) < 1 :=
    hφ₀.2.1 ⟨S.η g, S.mem_A g⟩ hg m
  have hρ : S.w (h S.lam / S.lam) = 1 := by
    rw [map_div₀, hh.1, div_self ((Valuation.ne_zero_iff _).2 S.lam_ne)]
  have e : h (S.D m ⟨S.η g, S.mem_A g⟩ : S.P) -
      (h S.lam / S.lam) ^ m * (S.D m ⟨S.η g, S.mem_A g⟩ : S.P) =
      (h (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) -
        (h S.lam / S.lam) ^ m * coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) -
      h (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩) - (S.D m ⟨S.η g, S.mem_A g⟩ : S.P)) +
      (h S.lam / S.lam) ^ m *
        (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩) - (S.D m ⟨S.η g, S.mem_A g⟩ : S.P)) := by
    rw [map_sub]
    ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt
    (max_lt ((Valuation.map_sub _ _ _).trans_lt (max_lt h1 ?_)) ?_)
  · rw [hh.1]
    exact h2
  · rw [map_mul, map_pow, hρ, one_pow, one_mul]
    exact h2

end CurveSetting

end Arc

end Singularity
