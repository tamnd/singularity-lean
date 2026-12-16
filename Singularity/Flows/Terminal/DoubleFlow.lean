/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.FlowContraction

/-!
# The double flow as a single flow followed by a translation

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3a of item T4. Let `θ : K → K⟦X⟧` be a ring map with `θ_0 = id`, and `Θ = θ^{(t)} ∘ θ^{(s)} : K → K[[s, t]]` its double flow (`Singularity.doubleFlow`), whose coefficient of `s^l t^m` is `θ_m θ_l g`. Let `T : K → K[[X_i : i ∈ ι]]` be a ring map with constant term the identity, such as the Taylor map along a finite `p`-basis `τ`, and let `ε_i ∈ K[[s, t]]` have no constant term. The translated flow

  `Φ_ε(g) = ∑_{m, I} D^{(I)}(θ_m g) (s + t)^m ε^I`

is the flow at `s + t` followed by the translation of the `p`-basis by `ε`: it applies `θ`, then `T` to each coefficient, then substitutes `s + t` for the variable of `θ` and `ε_i` for `X_i`. It is a ring map with constant term the identity. When `T` is the Taylor map of a `p`-basis `τ` and `Θ(τ_i) = Φ_ε(τ_i)` for every `i`, the uniqueness in Theorem 3.3.5(c) gives `Θ = Φ_ε` on all of `K`. For `ε = 0` the translated flow is the flow at `s + t`, whose coefficient of `s^l t^m` is `C(m + l, l) θ_{m + l} g`. So the defect `θ_m θ_l g - C(m + l, l) θ_{m + l} g` is the coefficient of `s^l t^m` in `Φ_ε(g) - Φ_0(g)`, which collects the terms with `I ≠ 0`.

## Main definitions

* `Singularity.translationSubst ε`: the substitution `u ↦ s + t`, `X_i ↦ ε_i`.
* `Singularity.translatedFlow θ T hε`: the ring map `Φ_ε : K → K[[s, t]]`.

## Main results

* `Singularity.constantCoeff_translatedFlow`: `Φ_ε` has constant term the identity.
* `Singularity.translatedFlow_zero_apply`: `Φ_0(g) = θ(g)(s + t)`.
* `Singularity.IsRingPBasis.doubleFlow_eq_translatedFlow`: if `Θ` and `Φ_ε` agree on a finite `p`-basis, they are equal.
* `Singularity.coeff_doubleFlow_sub_choose`: if `Θ = Φ_ε`, the defect `θ_m θ_l g - C(m + l, l) θ_{m + l} g` is the coefficient of `s^l t^m` in `Φ_ε(g) - Φ_0(g)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

variable {K : Type*} [Field K] {ι : Type*}

/-- The exponent `s^l t^m` of `K[[s, t]]`, with `s = X (inl ())` and `t = X (inr ())`. -/
theorem sumSplit_symm_single (l m : ℕ) :
    (sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m) =
      Finsupp.single (Sum.inl ()) l + Finsupp.single (Sum.inr ()) m := by
  rw [AddEquiv.symm_apply_eq]
  ext <;> simp [sumSplit]

/-- The substitution `u ↦ s + t`, `X_i ↦ ε_i` from `K[[u, X_i : i ∈ ι]]` to `K[[s, t]]`. The variable `u` is `X (inl ())` and `X_i` is `X (inr i)`. -/
def translationSubst (ε : ι → MvPowerSeries (Unit ⊕ Unit) K) :
    Unit ⊕ ι → MvPowerSeries (Unit ⊕ Unit) K :=
  Sum.elim (fun _ => X (Sum.inl ()) + X (Sum.inr ())) ε

variable {ε : ι → MvPowerSeries (Unit ⊕ Unit) K}

theorem constantCoeff_translationSubst (hε : ∀ i, constantCoeff (ε i) = 0) (j : Unit ⊕ ι) :
    constantCoeff (translationSubst ε j) = 0 := by
  rcases j with _ | i
  · simp [translationSubst]
  · exact hε i

theorem hasSubst_translationSubst [Finite ι] (hε : ∀ i, constantCoeff (ε i) = 0) :
    HasSubst (translationSubst ε) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_translationSubst hε)

variable [Finite ι]

/-- **The translated flow** `Φ_ε : K → K[[s, t]]`, `Φ_ε(g) = ∑_{m, I} D^{(I)}(θ_m g) (s + t)^m ε^I`, where `D^{(I)} h` is the coefficient of `X^I` in `T(h)`: the flow `θ` at `s + t`, followed by the translation of the variables of `T` by `ε`. -/
def translatedFlow (θ : K →+* PowerSeries K) (T : K →+* MvPowerSeries ι K)
    (hε : ∀ i, constantCoeff (ε i) = 0) : K →+* MvPowerSeries (Unit ⊕ Unit) K :=
  (substAlgHom (R := K) (hasSubst_translationSubst hε)).toRingHom.comp
    ((extendCoeffwise (σ := Unit) T).comp θ)

theorem translatedFlow_apply (θ : K →+* PowerSeries K) (T : K →+* MvPowerSeries ι K)
    (hε : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    translatedFlow θ T hε g =
      subst (translationSubst ε) (extendCoeffwise (σ := Unit) T (θ g)) := by
  simp only [translatedFlow, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]

/-- The translated flow has constant term the identity. -/
theorem constantCoeff_translatedFlow {θ : K →+* PowerSeries K} {T : K →+* MvPowerSeries ι K}
    (hθ : ∀ g, PowerSeries.constantCoeff (θ g) = g) (hT : ∀ g, constantCoeff (T g) = g)
    (hε : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    constantCoeff (translatedFlow θ T hε g) = g := by
  rw [translatedFlow_apply, constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_translationSubst hε) (constantCoeff_translationSubst hε),
    constantCoeff_extendCoeffwise, hT]
  exact hθ g

/-- The substitution `u ↦ u`, `X_i ↦ 0` sends the coefficientwise extension of `T` to the series itself, when `T` has constant term the identity. -/
theorem subst_inl_extendCoeffwise {T : K →+* MvPowerSeries ι K}
    (hT : ∀ g, constantCoeff (T g) = g) (f : MvPowerSeries Unit K) :
    subst (Sum.elim (fun _ => (X () : MvPowerSeries Unit K)) 0)
      (extendCoeffwise (σ := Unit) T f) = f := by
  classical
  set b : Unit ⊕ ι → MvPowerSeries Unit K := Sum.elim (fun _ => X ()) 0
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero (by rintro (_ | i) <;> simp [b])
  -- the monomial `b^d` is `u^n` when `d = n e_u` and `0` otherwise
  have hprod (d : Unit ⊕ ι →₀ ℕ) : d.prod (fun j k => b j ^ k) =
      if d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) then X () ^ d (Sum.inl ()) else 0 := by
    split_ifs with hd
    · rw [hd, Finsupp.prod_single_index (by simp), Finsupp.single_eq_same]
      rfl
    · obtain ⟨i, hi⟩ : ∃ i, d (Sum.inr i) ≠ 0 := by
        by_contra! h
        refine hd (Finsupp.ext fun j => ?_)
        rcases j with ⟨⟩ | i
        · simp
        · simp [h i]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) ?_
      simp [b, zero_pow hi]
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_subst hb, finsum_eq_single _ (Finsupp.single (Sum.inl ()) (e ()))]
  · rw [hprod, ite_eq_left (by simp), Finsupp.single_eq_same, coeff_extendCoeffwise]
    have hs : sumSplit Unit ι (Finsupp.single (Sum.inl ()) (e ())) =
        (Finsupp.single () (e ()), 0) := by
      ext <;> simp [sumSplit]
    rw [hs, coeff_zero_eq_constantCoeff_apply, hT, coeff_X_pow,
      ite_eq_left (Finsupp.unique_single e), smul_eq_mul, mul_one, ← Finsupp.unique_single e]
  · intro d hd
    rw [hprod]
    split_ifs with h
    · rw [coeff_X_pow, ite_eq_right, smul_zero]
      intro he
      refine hd (h.trans ?_)
      rw [he, Finsupp.single_eq_same]
    · rw [map_zero, smul_zero]

/-- For `ε = 0` the translated flow is the flow at `s + t`: `Φ_0(g) = θ(g)(s + t)`. -/
theorem translatedFlow_zero_apply (θ : K →+* PowerSeries K) {T : K →+* MvPowerSeries ι K}
    (hT : ∀ g, constantCoeff (T g) = g) (g : K) :
    translatedFlow θ T (ε := 0) (fun _ => map_zero _) g =
      subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K))
        (θ g) := by
  set c : Unit → MvPowerSeries (Unit ⊕ Unit) K := fun _ => X (Sum.inl ()) + X (Sum.inr ())
  set b : Unit ⊕ ι → MvPowerSeries Unit K := Sum.elim (fun _ => X ()) 0
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero (by rintro (_ | i) <;> simp [b])
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero fun _ => by simp [c]
  have hcb : translationSubst (0 : ι → MvPowerSeries (Unit ⊕ Unit) K) =
      fun j => subst c (b j) := by
    funext j
    rcases j with _ | i
    · simp [translationSubst, b, subst_X hc, c]
    · simp only [translationSubst, Sum.elim_inr, Pi.zero_apply, b]
      rw [← coe_substAlgHom hc, map_zero]
  rw [translatedFlow_apply, hcb, ← subst_comp_subst_apply hb hc, subst_inl_extendCoeffwise hT]

variable {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype ι] [DecidableEq ι] {τ : ι → K}

/-- **The double flow is a translated flow.** Let `τ` be a finite `p`-basis of `K` with Taylor map `T_τ`. If the double flow `Θ = θ^{(t)} ∘ θ^{(s)}` and the translated flow `Φ_ε` agree on every `τ_i`, then they are equal, by the uniqueness in Theorem 3.3.5(c). -/
theorem IsRingPBasis.doubleFlow_eq_translatedFlow (hτ : IsRingPBasis p τ)
    {θ : K →+* PowerSeries K} (hθ : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    (hε : ∀ i, constantCoeff (ε i) = 0)
    (h : ∀ i, doubleFlow θ (τ i) = translatedFlow θ hτ.taylor hε (τ i)) :
    doubleFlow θ = translatedFlow θ hτ.taylor hε :=
  (hτ.existsUnique_ringHom_mvPowerSeries (fun i => doubleFlow θ (τ i))
    fun _ => constantCoeff_doubleFlow hθ _).unique
    ⟨constantCoeff_doubleFlow hθ, fun _ => rfl⟩
    ⟨constantCoeff_translatedFlow hθ hτ.taylor_constantCoeff hε, fun i => (h i).symm⟩

omit [Fact p.Prime] [CharP K p] [Fintype ι] [DecidableEq ι] in
/-- **The defect as a translation.** If the double flow `Θ` is the translated flow `Φ_ε`, then `θ_m θ_l g - C(m + l, l) θ_{m + l} g` is the coefficient of `s^l t^m` in `Φ_ε(g) - Φ_0(g)`. -/
theorem coeff_doubleFlow_sub_choose {θ : K →+* PowerSeries K} {T : K →+* MvPowerSeries ι K}
    (hT : ∀ g, constantCoeff (T g) = g) (hε : ∀ i, constantCoeff (ε i) = 0)
    (h : doubleFlow θ = translatedFlow θ T hε) (g : K) (l m : ℕ) :
    PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
        ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g) =
      coeff (Finsupp.single (Sum.inl ()) l + Finsupp.single (Sum.inr ()) m)
        (translatedFlow θ T hε g - translatedFlow θ T (ε := 0) (fun _ => map_zero _) g) := by
  rw [map_sub, ← h, translatedFlow_zero_apply θ hT, coeff_doubleFlow, ← sumSplit_symm_single,
    coeff_subst_inl_add_inr, coeff_powerSeries]
  have h1 : (sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m)
      (Sum.inl ()) = l := by
    simp [sumSplit_symm_single]
  have h2 : (sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m)
      (Sum.inr ()) = m := by
    simp [sumSplit_symm_single]
  have h3 : (m + l).choose m = (m + l).choose l := Nat.choose_symm_add
  rw [h1, h2, Finsupp.single_eq_same, add_comm l m, h3]

end Singularity
