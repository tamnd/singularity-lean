/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Singularity.Flows.Proof.Model.PDegree
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Congruences of ring maps into power series

This file is the first half of part (a) of step F26-8 of item F26 of the plan for Statement F
(issue #1434), the step `Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one
level.* of the subsection "The descent on levels" of Section 19.3). It gives the algebra used in
`Singularity.Flows.Proof.Level.Isometric.Automorphism` to show that the linear part of the Taylor
series of the state frame is invertible.

A derivation `D` of a field `F` with values in a ring `A` is the same as a ring map
`F → A[T]/(T^2)` lifting the identity. Here such maps are compared as ring maps into power series
modulo the order ideal `(T)^2`: the members on which two ring maps agree modulo an ideal form a
subfield, and agreement modulo order `n ≥ 1` passes to `p`-th powers modulo order `n + 1`.

## Main results

* `Singularity.congrSubfield`: the members on which two ring maps of a field agree modulo an ideal
  form a subfield.
* `Singularity.pow_mem_congrSubfield`: agreement up to order `n ≥ 1` on `x` gives agreement up to
  order `n + 1` on `x^p`.
* `Singularity.directionHom`: the restriction of a series to the line through the origin in a
  direction `d`, with `Singularity.directionHom_sub_C_mem_iff` relating it to the derivative along
  `d`.
* `Singularity.Model.mem_of_isPBasis`: a subring of `K` containing `k`, a `p`-basis `t` over `k` and
  all `p`-th powers is `K`, since `K = k K^p[t]`.
* `Singularity.Model.ringHom_ext_of_isPBasis`: two ring maps `K → R[[X]]` with the same constant
  terms that agree on `k` and on a `p`-basis over `k` are equal. Unlike
  `Singularity.IsRingPBasis.ringHom_mvPowerSeries_ext` the field `k` need not be perfect.
-/

open MvPowerSeries Singularity.Algebra

noncomputable section

namespace Singularity

section Congr

variable {F B : Type*} [Field F] [CommRing B]

/-- The members on which two ring maps of a field agree modulo an ideal form a subfield. -/
def congrSubfield (α β : F →+* B) (I : Ideal B) : Subfield F where
  carrier := {x | α x - β x ∈ I}
  mul_mem' {x y} hx hy := by
    change α (x * y) - β (x * y) ∈ I
    rw [map_mul, map_mul,
      show α x * α y - β x * β y = α x * (α y - β y) + (α x - β x) * β y by ring]
    exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_right _ hx)
  one_mem' := by
    change α 1 - β 1 ∈ I
    rw [map_one, map_one, sub_self]
    exact I.zero_mem
  add_mem' {x y} hx hy := by
    change α (x + y) - β (x + y) ∈ I
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hx hy
  zero_mem' := by
    change α 0 - β 0 ∈ I
    rw [map_zero, map_zero, sub_self]
    exact I.zero_mem
  neg_mem' {x} hx := by
    change α (-x) - β (-x) ∈ I
    rw [map_neg, map_neg, neg_sub_neg, ← neg_sub]
    exact I.neg_mem hx
  inv_mem' x hx := by
    change α x⁻¹ - β x⁻¹ ∈ I
    rcases eq_or_ne x 0 with rfl | h0
    · rw [inv_zero, map_zero, map_zero, sub_self]
      exact I.zero_mem
    · have h : α x⁻¹ - β x⁻¹ = α x⁻¹ * β x⁻¹ * -(α x - β x) := by
        have ha : α x⁻¹ * α x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
        have hb : β x⁻¹ * β x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
        linear_combination (β x⁻¹) * ha - (α x⁻¹) * hb
      rw [h]
      exact I.mul_mem_left _ (I.neg_mem hx)

theorem mem_congrSubfield {α β : F →+* B} {I : Ideal B} {x : F} :
    x ∈ congrSubfield α β I ↔ α x - β x ∈ I :=
  Iff.rfl

variable {σ R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- If two ring maps agree on `x` up to order `n ≥ 1`, they agree on `x^p` up to order `n + 1`. -/
theorem pow_mem_congrSubfield {α β : F →+* MvPowerSeries σ R} {n : ℕ} (hn : 1 ≤ n) {x : F}
    (hx : x ∈ congrSubfield α β (orderIdeal σ R n)) :
    x ^ p ∈ congrSubfield α β (orderIdeal σ R (n + 1)) := by
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_ringHom (C_injective (σ := σ) (R := R)) p
  rw [mem_congrSubfield, map_pow, map_pow, ← sub_pow_char]
  exact orderIdeal_anti (by nlinarith [hp.out.two_le]) (pow_mem_orderIdeal hx p)

/-- A subring containing the members of a family `x` with `F = F^p[x]` and all `p`-th powers is
everything. -/
theorem mem_of_mem_frobeniusAdjoin [CharP F p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → F}
    (hx : ∀ g, g ∈ frobeniusAdjoin p x) (A : Subring F) (h1 : ∀ i, x i ∈ A)
    (hpow : ∀ y : F, y ^ p ∈ A) (g : F) : g ∈ A := by
  obtain ⟨c, hc⟩ := mem_frobeniusAdjoin.mp (hx g)
  rw [hc]
  exact A.sum_mem fun e _ => A.mul_mem (hpow _) (A.prod_mem fun i _ => A.pow_mem (h1 i) _)

end Congr

section Direction

variable {σ A : Type*} [CommRing A] [Fintype σ]

theorem hasSubst_direction (d : σ → A) :
    HasSubst (fun b => d b • (X () : MvPowerSeries Unit A)) :=
  hasSubst_of_constantCoeff_zero fun b => by simp

/-- The restriction of a series to the line through the origin in the direction `d`: the
substitution `X_b ↦ d_b T`. -/
def directionHom (d : σ → A) : MvPowerSeries σ A →+* MvPowerSeries Unit A :=
  (substAlgHom (hasSubst_direction d)).toRingHom

theorem directionHom_apply (d : σ → A) (f : MvPowerSeries σ A) :
    directionHom d f = subst (fun b => d b • (X () : MvPowerSeries Unit A)) f := by
  rw [directionHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]

theorem constantCoeff_directionHom (d : σ → A) (f : MvPowerSeries σ A) :
    constantCoeff (directionHom d f) = constantCoeff f := by
  rw [directionHom_apply, constantCoeff_subst_of_constantCoeff_zero (hasSubst_direction d)
    (fun b => by simp)]

/-- The derivative of a series along the direction `d`. -/
theorem coeff_directionHom (d : σ → A) (f : MvPowerSeries σ A) :
    coeff (Finsupp.single () 1) (directionHom d f) =
      ∑ b, coeff (Finsupp.single b 1) f * d b := by
  classical
  rw [directionHom_apply, Polydisc.coeff_single_subst (fun b => by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [coeff_X]

/-- A series without constant term has order at least `2` if and only if its linear terms vanish. -/
theorem mem_orderIdeal_two_iff {f : MvPowerSeries σ A} (h0 : constantCoeff f = 0) :
    f ∈ orderIdeal σ A 2 ↔ ∀ b, coeff (Finsupp.single b 1) f = 0 := by
  classical
  refine ⟨fun hf b => Polydisc.coeff_eq_zero_of_le_order (mem_orderIdeal.1 hf) (by simp),
    fun h => ?_⟩
  have h2 := Polydisc.two_le_order_sub_linear f
  simp only [h0, h, map_zero, sub_zero, zero_smul, Finset.sum_const_zero] at h2
  exact mem_orderIdeal.2 (by exact_mod_cast h2)

/-- The restriction to the line in the direction `d` is constant up to order `2` if and only if
the derivative along `d` vanishes. -/
theorem directionHom_sub_C_mem_iff (d : σ → A) {f : MvPowerSeries σ A} {c : A}
    (hc : constantCoeff f = c) :
    directionHom d f - C c ∈ orderIdeal Unit A 2 ↔
      ∑ b, coeff (Finsupp.single b 1) f * d b = 0 := by
  classical
  rw [mem_orderIdeal_two_iff (by rw [map_sub, constantCoeff_directionHom, constantCoeff_C, hc,
    sub_self])]
  have hne : Finsupp.single () 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨fun h => ?_, fun h b => ?_⟩
  · have h' := h ()
    rwa [map_sub, coeff_C, ite_eq_right hne, sub_zero, coeff_directionHom] at h'
  · cases b
    rwa [map_sub, coeff_C, ite_eq_right hne, sub_zero, coeff_directionHom]

end Direction

namespace Model

section Frame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {n : ℕ} {t : Fin n → K}

/-- A subring of `K` containing `k`, the members of a `p`-basis `t` over `k` and all `p`-th powers
is `K`. -/
theorem mem_of_isPBasis [DecidableEq K] (hB : IsPBasis k p (Finset.univ.image t)) (A : Subring K)
    (hk : ∀ c : k, algebraMap k K c ∈ A) (ht : ∀ m, t m ∈ A) (hpow : ∀ x : K, x ^ p ∈ A)
    (x : K) : x ∈ A := by
  have hx := mem_adjoin_powField_top hB 1 x
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
    exact ht m
  | algebraMap r =>
    obtain ⟨r, hr⟩ := r
    change r ∈ A
    have hr' : r ∈ Algebra.adjoin k ((fun g : K => g ^ p ^ 1) ''
        ((⊤ : IntermediateField k K) : Set K)) := hr
    clear hr
    induction hr' using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, -, rfl⟩ := hy
      change g ^ p ^ 1 ∈ A
      rw [pow_one]
      exact hpow g
    | algebraMap c => exact hk c
    | add y z _ _ hy hz => exact A.add_mem hy hz
    | mul y z _ _ hy hz => exact A.mul_mem hy hz
  | add y z _ _ hy hz => exact A.add_mem hy hz
  | mul y z _ _ hy hz => exact A.mul_mem hy hz

variable {σ R : Type*} [CommRing R] [CharP R p]

/-- Two ring maps `K → R[[X]]` with the same constant terms that agree up to order `N` on `k` and on
a `p`-basis `t` over `k` agree up to order `N` on `K`. -/
theorem sub_mem_orderIdeal_of_isPBasis [DecidableEq K] (hB : IsPBasis k p (Finset.univ.image t))
    {α β : K →+* MvPowerSeries σ R} {N : ℕ}
    (h0 : ∀ x, constantCoeff (α x) = constantCoeff (β x))
    (hk : ∀ c : k, α (algebraMap k K c) - β (algebraMap k K c) ∈ orderIdeal σ R N)
    (ht : ∀ m, α (t m) - β (t m) ∈ orderIdeal σ R N) (x : K) :
    α x - β x ∈ orderIdeal σ R N := by
  have key : ∀ n, n + 1 ≤ N → ∀ x, x ∈ congrSubfield α β (orderIdeal σ R (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _ x
      rw [mem_congrSubfield, zero_add, mem_orderIdeal_one, map_sub, sub_eq_zero]
      exact h0 x
    | succ n ih =>
      intro hn
      exact mem_of_isPBasis hB (congrSubfield α β _).toSubring
        (fun c => orderIdeal_anti hn (hk c)) (fun m => orderIdeal_anti hn (ht m))
        fun y => pow_mem_congrSubfield (by omega) (ih (by omega) y)
  rcases N with _ | N
  · exact mem_orderIdeal.2 (by simp)
  · exact key N le_rfl x

/-- **Uniqueness of expansions.** Two ring maps `K → R[[X]]` with the same constant terms that agree
on `k` and on a `p`-basis `t` over `k` are equal. -/
theorem ringHom_ext_of_isPBasis [DecidableEq K] (hB : IsPBasis k p (Finset.univ.image t))
    {α β : K →+* MvPowerSeries σ R} (h0 : ∀ x, constantCoeff (α x) = constantCoeff (β x))
    (hk : ∀ c : k, α (algebraMap k K c) = β (algebraMap k K c)) (ht : ∀ m, α (t m) = β (t m)) :
    α = β :=
  RingHom.ext fun x => sub_eq_zero.1 (eq_zero_of_forall_mem_orderIdeal fun N =>
    sub_mem_orderIdeal_of_isPBasis hB h0
      (fun c => by rw [hk, sub_self]; exact zero_mem _)
      (fun m => by rw [ht, sub_self]; exact zero_mem _) x)

end Frame

end Model

end Singularity
