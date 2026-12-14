/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Tower
import Singularity.Flows.Proof.Wound.Defs

/-!
# Wound transporters: a character vanishing on the stabilizer

This file is part of item F32 of the plan for the proof of Statement F (issue #1434). It proves `Singularity.Wound.CharacterVanishingOnStabilizer`: for a wound set `J` of bounded total degree and a unipotent tower of positive length, there is a character of the tower, not identically zero, which vanishes on the points stabilizing the span of `J` and is integral at the points carrying the span of `J` to a space with an integral monic triangular basis.

Fix a monomial order `mo` in which `X l < X a` for `l < a`. A lower unitriangular substitution then changes a polynomial only below its leading monomial (`Singularity.Wound.linearSubst_sub_mem_supportedLT`).

The span of `J` has a reduced echelon basis `G` with leading monomials `π` (`Singularity.Wound.IsReducedEchelon`): `G s` has coefficient `1` at `π s`, coefficient `0` at the other `π t`, and no monomials above `π s`. Subtracting from `x` the combination `∑ s, x.coeff (π s) • G s` is a linear projection (`Singularity.Wound.reduce`) whose kernel is the span of `G`, over every coefficient ring. The reduced substitutions `reduce (g G s)` (`Singularity.Wound.reducedSubst`) therefore all vanish exactly when `g` stabilizes the span of `J`, and they commute with changes of coefficients.

At the generic point of the tower, woundness of `J` forces some reduced substitution to be nonzero. Take the one with the least leading monomial `π s₀`, and let `β₀` be its leading monomial. The character is the coefficient at `β₀` of the reduced substitution of the generic matrix at `s₀`.

* It is additive on points, since the reduced substitutions with smaller leading monomial vanish on the tower and a lower unitriangular substitution only changes coefficients below `β₀` (`Singularity.Wound.coeff_reducedSubst_mul`).
* It vanishes on the stabilizer, and it is nonzero at the generic point.
* At a point `g` carrying the span to a space `W` with a monic triangular basis `G'` over `O`, the polynomial `g G s₀` differs from the basis member of the same leading monomial by an element of `W` below `π s₀`, and such elements lie in the span of `J`. So the reduced substitution is the reduction of a member of `G'`, whose coefficients lie in `O` (`Singularity.Wound.coeff_reducedSubst_mem`).

## Main definitions

* `Singularity.Wound.supportedLE mo R β` and `Singularity.Wound.supportedLT mo R β`: the polynomials with monomials at most, or below, `β`.
* `Singularity.Wound.IsReducedEchelon mo G π`: `G` is a reduced echelon family with leading monomials `π`.
* `Singularity.Wound.reduce G π`: the reduction modulo a reduced echelon family.
* `Singularity.Wound.reducedSubst G π R g s`: the reduction of the substitution of `g` in `G s`.

## Main results

* `Singularity.Wound.exists_isReducedEchelon_of_boundedTotalDegree`: the span of a set of bounded total degree has a reduced echelon basis.
* `Singularity.Wound.IsReducedEchelon.stabilizes_iff`: a matrix stabilizes the span exactly when its reduced substitutions vanish.
* `Singularity.Wound.characterVanishingOnStabilizer`: the proof of `Singularity.Wound.CharacterVanishingOnStabilizer`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

section Order

variable {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) (R : Type*) [CommRing R]

/-- The polynomials whose monomials are at most `β` for the monomial order `mo`. -/
def supportedLE (β : Fin m →₀ ℕ) : Submodule R (MvPolynomial (Fin m) R) where
  carrier := {x | ∀ α, mo.toSyn β < mo.toSyn α → x.coeff α = 0}
  add_mem' hx hy α hα := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx α hα, hy α hα, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx α hα := by rw [coeff_smul, hx α hα, smul_zero]

/-- The polynomials whose monomials are below `β` for the monomial order `mo`. -/
def supportedLT (β : Fin m →₀ ℕ) : Submodule R (MvPolynomial (Fin m) R) where
  carrier := {x | ∀ α, mo.toSyn β ≤ mo.toSyn α → x.coeff α = 0}
  add_mem' hx hy α hα := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx α hα, hy α hα, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx α hα := by rw [coeff_smul, hx α hα, smul_zero]

variable {mo R}

theorem supportedLT_le_supportedLE (β : Fin m →₀ ℕ) : supportedLT mo R β ≤ supportedLE mo R β :=
  fun _ hx α hα => hx α hα.le

theorem supportedLE_mono {α β : Fin m →₀ ℕ} (h : mo.toSyn α ≤ mo.toSyn β) :
    supportedLE mo R α ≤ supportedLE mo R β :=
  fun _ hx γ hγ => hx γ (h.trans_lt hγ)

theorem supportedLT_mono {α β : Fin m →₀ ℕ} (h : mo.toSyn α ≤ mo.toSyn β) :
    supportedLT mo R α ≤ supportedLT mo R β :=
  fun _ hx γ hγ => hx γ (h.trans hγ)

theorem supportedLE_le_supportedLT {α β : Fin m →₀ ℕ} (h : mo.toSyn α < mo.toSyn β) :
    supportedLE mo R α ≤ supportedLT mo R β :=
  fun _ hx γ hγ => hx γ (h.trans_le hγ)

theorem mem_supportedLE_iff {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R} :
    x ∈ supportedLE mo R β ↔ mo.toSyn (mo.degree x) ≤ mo.toSyn β := by
  refine ⟨fun hx => ?_, fun h α hα => ?_⟩
  · rw [MonomialOrder.degree_le_iff]
    intro c hc
    by_contra h
    exact mem_support_iff.mp hc (hx c (not_le.mp h))
  · by_contra hne
    exact absurd ((mo.le_degree (mem_support_iff.mpr hne)).trans h) (not_le.mpr hα)

theorem mem_supportedLE_degree (x : MvPolynomial (Fin m) R) :
    x ∈ supportedLE mo R (mo.degree x) :=
  mem_supportedLE_iff.2 le_rfl

theorem degree_eq_of_mem_supportedLE {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R}
    (hx : x ∈ supportedLE mo R β) (h : x.coeff β ≠ 0) : mo.degree x = β :=
  mo.toSyn.injective (le_antisymm (mem_supportedLE_iff.1 hx) (mo.le_degree (mem_support_iff.mpr h)))

theorem map_mem_supportedLE {S : Type*} [CommRing S] (f : R →+* S) {β : Fin m →₀ ℕ}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R β) :
    MvPolynomial.map f x ∈ supportedLE mo S β := fun α hα => by
  rw [coeff_map, hx α hα, map_zero]

/-- Products of polynomials supported at most at `β` and `γ` are supported at most at `β + γ`,
and their coefficient at `β + γ` is the product of the top coefficients. -/
theorem mul_mem_supportedLE {β γ : Fin m →₀ ℕ} {y z : MvPolynomial (Fin m) R}
    (hy : y ∈ supportedLE mo R β) (hz : z ∈ supportedLE mo R γ) :
    y * z ∈ supportedLE mo R (β + γ) ∧ (y * z).coeff (β + γ) = y.coeff β * z.coeff γ := by
  have hy' := mem_supportedLE_iff.1 hy
  have hz' := mem_supportedLE_iff.1 hz
  refine ⟨mem_supportedLE_iff.2 (mo.degree_mul_le.trans ?_),
    mo.coeff_mul_of_add_of_degree_le hy' hz'⟩
  rw [map_add, map_add]
  exact add_le_add hy' hz'

theorem mul_mem_supportedLE_of_coeff_eq_one {β γ : Fin m →₀ ℕ} {y z : MvPolynomial (Fin m) R}
    (hy : y ∈ supportedLE mo R β ∧ y.coeff β = 1) (hz : z ∈ supportedLE mo R γ ∧ z.coeff γ = 1) :
    y * z ∈ supportedLE mo R (β + γ) ∧ (y * z).coeff (β + γ) = 1 := by
  obtain ⟨h1, h2⟩ := mul_mem_supportedLE hy.1 hz.1
  exact ⟨h1, by rw [h2, hy.2, hz.2, one_mul]⟩

theorem one_mem_supportedLE :
    (1 : MvPolynomial (Fin m) R) ∈ supportedLE mo R 0 ∧ (1 : MvPolynomial (Fin m) R).coeff 0 = 1 := by
  refine ⟨fun α hα => ?_, AddMonoidAlgebra.coeff_one_zero⟩
  rw [coeff_one, ite_eq_right]
  rintro rfl
  exact lt_irrefl _ hα

end Order

section Triangular

variable {m : ℕ} {mo : MonomialOrder.{0, 0} (Fin m)} {R : Type*} [CommRing R]
  {g : Matrix (Fin m) (Fin m) R}

theorem linearSubst_X_mem_supportedLE (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) (a : Fin m) :
    linearSubst g (X a) ∈ supportedLE mo R (Finsupp.single a 1) ∧
      (linearSubst g (X a)).coeff (Finsupp.single a 1) = 1 := by
  classical
  have hc : ∀ α, (linearSubst g (X a)).coeff α =
      ∑ l, if Finsupp.single l 1 = α then g a l else 0 := by
    intro α
    rw [linearSubst_X, coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [hc]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h
    · subst h
      refine hg.apply_eq_zero (lt_of_not_ge fun hl => ?_)
      rcases hl.lt_or_eq with hl | rfl
      · exact lt_asymm (hmo l a hl) hα
      · exact lt_irrefl _ hα
    · rfl
  · rw [hc, Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
      exact hg.2 a
    · intro l _ hl
      rw [ite_eq_right]
      intro h
      exact hl (Finsupp.single_left_injective one_ne_zero h)
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem linearSubst_monomial_mem_supportedLE (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) (α : Fin m →₀ ℕ) :
    linearSubst g (monomial α 1) ∈ supportedLE mo R α ∧
      (linearSubst g (monomial α 1)).coeff α = 1 := by
  induction α using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one]
    exact one_mem_supportedLE
  | add α β hα hβ =>
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, mul_one], map_mul]
    exact mul_mem_supportedLE_of_coeff_eq_one hα hβ
  | single a k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero =>
      rw [pow_zero, Finsupp.single_zero]
      exact one_mem_supportedLE
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact mul_mem_supportedLE_of_coeff_eq_one ih (linearSubst_X_mem_supportedLE hmo hg a)

/-- **Triangularity.** A lower unitriangular substitution changes a polynomial supported at most
at `β` only below `β`. -/
theorem linearSubst_sub_mem_supportedLT (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R}
    (hx : x ∈ supportedLE mo R β) : linearSubst g x - x ∈ supportedLT mo R β := by
  rw [x.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hαβ : mo.toSyn α ≤ mo.toSyn β := not_lt.mp fun h => mem_support_iff.mp hα (hx α h)
  obtain ⟨h1, h2⟩ := linearSubst_monomial_mem_supportedLE hmo hg α
  have hm : monomial α (x.coeff α) = x.coeff α • monomial α (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ (supportedLT_mono hαβ fun γ hγ => ?_)
  rcases hγ.lt_or_eq with hγ | hγ
  · rw [coeff_sub, h1 γ hγ, coeff_monomial, ite_eq_right, sub_zero]
    rintro rfl
    exact lt_irrefl _ hγ
  · rw [← mo.toSyn.injective hγ, coeff_sub, h2, coeff_monomial, ite_eq_left rfl, sub_self]

theorem linearSubst_mem_supportedLE (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R}
    (hx : x ∈ supportedLE mo R β) : linearSubst g x ∈ supportedLE mo R β := by
  have := add_mem (supportedLT_le_supportedLE β (linearSubst_sub_mem_supportedLT hmo hg hx)) hx
  rwa [sub_add_cancel] at this

theorem linearSubst_mem_supportedLT (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R}
    (hx : x ∈ supportedLT mo R β) : linearSubst g x ∈ supportedLT mo R β := by
  have := add_mem (linearSubst_sub_mem_supportedLT hmo hg (supportedLT_le_supportedLE β hx)) hx
  rwa [sub_add_cancel] at this

theorem coeff_linearSubst_of_mem_supportedLE (hmo : IsIncreasingOnVariables mo)
    (hg : IsLowerUnitriangular g) {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R}
    (hx : x ∈ supportedLE mo R β) : (linearSubst g x).coeff β = x.coeff β := by
  have := linearSubst_sub_mem_supportedLT hmo hg hx β le_rfl
  rwa [coeff_sub, sub_eq_zero] at this

end Triangular

section Echelon

variable {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) {R : Type*} [CommRing R] {k : ℕ}

/-- A reduced echelon family with leading monomials `π`: `G s` has coefficient `1` at `π s`,
coefficient `0` at the other `π t`, and no monomials above `π s`. -/
structure IsReducedEchelon (G : Fin k → MvPolynomial (Fin m) R) (π : Fin k → Fin m →₀ ℕ) :
    Prop where
  coeff_eq : ∀ s t, (G s).coeff (π t) = if s = t then 1 else 0
  mem_supportedLE : ∀ s, G s ∈ supportedLE mo R (π s)

/-- The reduction modulo `G`: subtract `∑ s, x.coeff (π s) • G s` from `x`. -/
noncomputable def reduce (G : Fin k → MvPolynomial (Fin m) R) (π : Fin k → Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R where
  toFun x := x - ∑ s, x.coeff (π s) • G s
  map_add' x y := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_sub]

variable {mo} {G : Fin k → MvPolynomial (Fin m) R} {π : Fin k → Fin m →₀ ℕ}

theorem reduce_apply (G : Fin k → MvPolynomial (Fin m) R) (π : Fin k → Fin m →₀ ℕ)
    (x : MvPolynomial (Fin m) R) : reduce G π x = x - ∑ s, x.coeff (π s) • G s :=
  rfl

theorem map_reduce {S : Type*} [CommRing S] (f : R →+* S) (G : Fin k → MvPolynomial (Fin m) R)
    (π : Fin k → Fin m →₀ ℕ) (x : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (reduce G π x) =
      reduce (fun s => MvPolynomial.map f (G s)) π (MvPolynomial.map f x) := by
  simp only [reduce_apply, map_sub, map_sum, coeff_map, smul_eq_C_mul, map_mul, map_C]

theorem IsReducedEchelon.map {S : Type*} [CommRing S] (hE : IsReducedEchelon mo G π)
    (f : R →+* S) : IsReducedEchelon mo (fun s => MvPolynomial.map f (G s)) π where
  coeff_eq s t := by
    rw [coeff_map, hE.coeff_eq]
    split_ifs <;> simp
  mem_supportedLE s := map_mem_supportedLE f (hE.mem_supportedLE s)

theorem IsReducedEchelon.coeff_reduce (hE : IsReducedEchelon mo G π)
    (x : MvPolynomial (Fin m) R) (t : Fin k) : (reduce G π x).coeff (π t) = 0 := by
  classical
  rw [reduce_apply, coeff_sub, coeff_sum]
  simp only [coeff_smul, hE.coeff_eq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

theorem IsReducedEchelon.reduce_self (hE : IsReducedEchelon mo G π) (t : Fin k) :
    reduce G π (G t) = 0 := by
  classical
  rw [reduce_apply, sub_eq_zero]
  simp only [hE.coeff_eq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem IsReducedEchelon.reduce_eq_zero_iff (hE : IsReducedEchelon mo G π)
    {x : MvPolynomial (Fin m) R} : reduce G π x = 0 ↔ x ∈ Submodule.span R (Set.range G) := by
  constructor
  · intro h
    rw [reduce_apply, sub_eq_zero] at h
    rw [h]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hx
    have : Submodule.span R (Set.range G) ≤ LinearMap.ker (reduce G π) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hE.reduce_self t
    exact LinearMap.mem_ker.mp (this hx)

theorem IsReducedEchelon.reduce_reduce (hE : IsReducedEchelon mo G π)
    (x : MvPolynomial (Fin m) R) : reduce G π (reduce G π x) = reduce G π x := by
  rw [reduce_apply G π (reduce G π x)]
  simp only [hE.coeff_reduce, zero_smul, Finset.sum_const_zero, sub_zero]

theorem IsReducedEchelon.reduce_mem_supportedLT (hE : IsReducedEchelon mo G π)
    {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R β) :
    reduce G π x ∈ supportedLT mo R β := by
  rw [reduce_apply]
  refine sub_mem hx (Submodule.sum_mem _ fun s _ => ?_)
  by_cases hs : mo.toSyn (π s) < mo.toSyn β
  · exact Submodule.smul_mem _ _ (supportedLE_le_supportedLT hs (hE.mem_supportedLE s))
  · rw [hx (π s) (not_lt.mp hs), zero_smul]
    exact zero_mem _

variable (mo)

/-- **Reduced echelon bases.** Every finite set of polynomials over a field spans the same space
as a reduced echelon family. -/
theorem exists_isReducedEchelon {κ : Type*} [Field κ] (s : Finset (MvPolynomial (Fin m) κ)) :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin m) κ) (π : Fin k → Fin m →₀ ℕ),
      IsReducedEchelon mo G π ∧
        Submodule.span κ (Set.range G) = Submodule.span κ (s : Set (MvPolynomial (Fin m) κ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun s => s.elim0, fun s => s.elim0⟩, by simp⟩
  | insert f s _ ih =>
    obtain ⟨k, G, π, hE, hspan⟩ := ih
    rw [Finset.coe_insert, Submodule.span_insert, ← hspan]
    by_cases h0 : reduce G π f = 0
    · refine ⟨k, G, π, hE, ?_⟩
      rw [eq_comm, sup_eq_right, Submodule.span_singleton_le_iff_mem]
      exact hE.reduce_eq_zero_iff.1 h0
    obtain ⟨f', hf'⟩ : ∃ f', f' = reduce G π f := ⟨_, rfl⟩
    rw [← hf'] at h0
    obtain ⟨β, hβdef⟩ : ∃ β, β = mo.degree f' := ⟨_, rfl⟩
    have hβ : f'.coeff β ≠ 0 := by
      rw [hβdef]
      exact mo.coeff_degree_ne_zero_iff.2 h0
    obtain ⟨h, hh⟩ : ∃ h, h = (f'.coeff β)⁻¹ • f' := ⟨_, rfl⟩
    have hh1 : h.coeff β = 1 := by rw [hh, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hβ]
    have hhLE : h ∈ supportedLE mo κ β := by
      rw [hh, hβdef]
      exact Submodule.smul_mem _ _ (mem_supportedLE_degree f')
    have hhπ : ∀ t, h.coeff (π t) = 0 := fun t => by
      rw [hh, coeff_smul, hf', hE.coeff_reduce, smul_zero]
    obtain ⟨G', hG'⟩ : ∃ G' : Fin k → MvPolynomial (Fin m) κ,
        G' = fun t => G t - (G t).coeff β • h := ⟨_, rfl⟩
    refine ⟨k + 1, Fin.cons h G', Fin.cons β π, ⟨fun s t => ?_, fun s => ?_⟩, ?_⟩
    · cases s using Fin.cases <;> cases t using Fin.cases <;>
        simp [hG', hh1, hhπ, hE.coeff_eq, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    · cases s using Fin.cases with
      | zero => simpa using hhLE
      | succ s =>
        simp only [Fin.cons_succ, hG']
        by_cases hc : (G s).coeff β = 0
        · rw [hc, zero_smul, sub_zero]
          exact hE.mem_supportedLE s
        · have hle : mo.toSyn β ≤ mo.toSyn (π s) :=
            not_lt.mp fun hlt => hc (hE.mem_supportedLE s β hlt)
          exact sub_mem (hE.mem_supportedLE s) (Submodule.smul_mem _ _ (supportedLE_mono hle hhLE))
    · rw [Fin.range_cons, Submodule.span_insert]
      have hGQ : ∀ t, G t ∈ κ ∙ f ⊔ Submodule.span κ (Set.range G) := fun t =>
        Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
      have hfQ : f ∈ κ ∙ f ⊔ Submodule.span κ (Set.range G) :=
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self f)
      have hhQ : h ∈ κ ∙ f ⊔ Submodule.span κ (Set.range G) := by
        rw [hh, hf', reduce_apply]
        exact Submodule.smul_mem _ _ (sub_mem hfQ (Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (hGQ t)))
      have hhP : h ∈ κ ∙ h ⊔ Submodule.span κ (Set.range G') :=
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self h)
      have hGP : ∀ t, G t ∈ κ ∙ h ⊔ Submodule.span κ (Set.range G') := by
        intro t
        have hG't : G' t ∈ κ ∙ h ⊔ Submodule.span κ (Set.range G') :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
        have : G t = G' t + (G t).coeff β • h := by rw [hG', sub_add_cancel]
        rw [this]
        exact add_mem hG't (Submodule.smul_mem _ _ hhP)
      have hfP : f ∈ κ ∙ h ⊔ Submodule.span κ (Set.range G') := by
        have : f = f'.coeff β • h + ∑ t, f.coeff (π t) • G t := by
          rw [hh, smul_inv_smul₀ hβ, hf', reduce_apply, sub_add_cancel]
        rw [this]
        exact add_mem (Submodule.smul_mem _ _ hhP)
          (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hGP t))
      refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hhQ) ?_)
        (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hfP) ?_)
      · rw [Submodule.span_le, Set.range_subset_iff]
        intro t
        rw [hG']
        exact sub_mem (hGQ t) (Submodule.smul_mem _ _ hhQ)
      · rw [Submodule.span_le, Set.range_subset_iff]
        exact hGP

/-- The span of a set of bounded total degree has a reduced echelon basis. -/
theorem exists_isReducedEchelon_of_boundedTotalDegree {κ : Type*} [Field κ]
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin m) κ) (π : Fin k → Fin m →₀ ℕ),
      IsReducedEchelon mo G π ∧ Submodule.span κ (Set.range G) = Submodule.span κ J := by
  obtain ⟨s, hs⟩ := hJ.span_fg
  obtain ⟨k, G, π, hE, hG⟩ := exists_isReducedEchelon mo s
  exact ⟨k, G, π, hE, hG.trans hs⟩

end Echelon

section Substitution

variable {m : ℕ} {mo : MonomialOrder.{0, 0} (Fin m)} {κ : Type*} [Field κ] {k : ℕ}
  (G : Fin k → MvPolynomial (Fin m) κ) (π : Fin k → Fin m →₀ ℕ)

/-- The reduced substitution: the reduction modulo `G` of the substitution of `g` in `G s`. -/
noncomputable def reducedSubst (R : Type*) [CommRing R] [Algebra κ R]
    (g : Matrix (Fin m) (Fin m) R) (s : Fin k) : MvPolynomial (Fin m) R :=
  reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π
    (linearSubst g (MvPolynomial.map (algebraMap κ R) (G s)))

/-- The reduced substitution commutes with changes of coefficients. -/
theorem map_reducedSubst {R S : Type*} [CommRing R] [Algebra κ R] [CommRing S] [Algebra κ S]
    (f : R →ₐ[κ] S) (g : Matrix (Fin m) (Fin m) R) (s : Fin k) :
    MvPolynomial.map (f : R →+* S) (reducedSubst G π R g s) = reducedSubst G π S (g.map f) s := by
  simp only [reducedSubst, map_reduce, map_linearSubst, map_map, AlgHom.comp_algebraMap,
    AlgHom.coe_toRingHom]

variable {G π}

/-- **The stabilizer criterion.** A matrix stabilizes the span of `J` exactly when its reduced
substitutions vanish. -/
theorem IsReducedEchelon.stabilizes_iff (hE : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hspan : Submodule.span κ (Set.range G) = Submodule.span κ J)
    {R : Type*} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    Stabilizes (algebraMap κ R) J g ↔ ∀ s, reducedSubst G π R g s = 0 := by
  have hsp : spanMap (algebraMap κ R) (Set.range G) =
      Submodule.span R (Set.range fun t => MvPolynomial.map (algebraMap κ R) (G t)) := by
    rw [spanMap, ← Set.range_comp]
    rfl
  rw [← stabilizes_congr_span hspan, Wound.stabilizes_iff, Set.forall_mem_range, hsp]
  exact forall_congr' fun s => ((hE.map (algebraMap κ R)).reduce_eq_zero_iff).symm

/-- The span of the image of `J` is the span of the image of a reduced echelon basis. -/
theorem spanMap_eq_span_range {J : Set (MvPolynomial (Fin m) κ)}
    (hspan : Submodule.span κ (Set.range G) = Submodule.span κ J)
    {R : Type*} [CommRing R] [Algebra κ R] :
    spanMap (algebraMap κ R) J =
      Submodule.span R (Set.range fun t => MvPolynomial.map (algebraMap κ R) (G t)) := by
  rw [← spanMap_congr_span _ hspan, spanMap, ← Set.range_comp]
  rfl

/-- **Additivity.** If the reduced substitutions of `h` below `π s₀` vanish, and the reduced
substitution of `g` at `s₀` is supported at most at `β₀`, then the coefficients at `β₀` of the
reduced substitutions at `s₀` add up. -/
theorem coeff_reducedSubst_mul (hmo : IsIncreasingOnVariables mo) (hE : IsReducedEchelon mo G π)
    {R : Type*} [CommRing R] [Algebra κ R] {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) {s₀ : Fin k} {β₀ : Fin m →₀ ℕ}
    (hlow : ∀ s, mo.toSyn (π s) < mo.toSyn (π s₀) → reducedSubst G π R h s = 0)
    (hLE : reducedSubst G π R g s₀ ∈ supportedLE mo R β₀) :
    (reducedSubst G π R (g * h) s₀).coeff β₀ =
      (reducedSubst G π R g s₀).coeff β₀ + (reducedSubst G π R h s₀).coeff β₀ := by
  have hER := hE.map (algebraMap κ R)
  obtain ⟨y, hy⟩ : ∃ y, y = linearSubst g (MvPolynomial.map (algebraMap κ R) (G s₀)) := ⟨_, rfl⟩
  have hgy : reducedSubst G π R g s₀ =
      reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π y := by
    rw [hy]
    rfl
  have hghy : reducedSubst G π R (g * h) s₀ =
      reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π (linearSubst h y) := by
    rw [hy, ← linearSubst_mul_apply]
    rfl
  have hysplit : y = ∑ s, y.coeff (π s) • MvPolynomial.map (algebraMap κ R) (G s) +
      reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π y := by
    rw [reduce_apply]
    abel
  have hcoef : ∀ s, s ≠ s₀ → ¬ mo.toSyn (π s) < mo.toSyn (π s₀) → y.coeff (π s) = 0 := by
    intro s hs hlt
    have h1 : (linearSubst g (MvPolynomial.map (algebraMap κ R) (G s₀)) -
        MvPolynomial.map (algebraMap κ R) (G s₀)).coeff (π s) = 0 :=
      linearSubst_sub_mem_supportedLT hmo hg (hER.mem_supportedLE s₀) (π s) (not_lt.mp hlt)
    rw [← hy, coeff_sub, sub_eq_zero, hER.coeff_eq, ite_eq_right (Ne.symm hs)] at h1
    exact h1
  have hcoef₀ : y.coeff (π s₀) = 1 := by
    rw [hy, coeff_linearSubst_of_mem_supportedLE hmo hg (hER.mem_supportedLE s₀), hER.coeff_eq,
      ite_eq_left rfl]
  have e1 : ∑ s, y.coeff (π s) *
      (reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π
        (linearSubst h (MvPolynomial.map (algebraMap κ R) (G s)))).coeff β₀ =
      (reducedSubst G π R h s₀).coeff β₀ := by
    rw [Finset.sum_eq_single s₀]
    · rw [hcoef₀, one_mul]
      rfl
    · intro s _ hs
      by_cases hlt : mo.toSyn (π s) < mo.toSyn (π s₀)
      · have := hlow s hlt
        rw [reducedSubst] at this
        rw [this, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]
      · rw [hcoef s hs hlt, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ s₀) h
  have e2 : (reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π
      (linearSubst h (reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π y))).coeff β₀ =
      (reducedSubst G π R g s₀).coeff β₀ := by
    rw [hgy] at hLE ⊢
    have hw := hER.reduce_mem_supportedLT (linearSubst_sub_mem_supportedLT hmo hh hLE) β₀ le_rfl
    rw [map_sub, coeff_sub, sub_eq_zero, hER.reduce_reduce] at hw
    exact hw
  rw [hghy, hysplit]
  simp only [map_add, map_sum, map_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum,
    coeff_smul, smul_eq_mul]
  rw [e1, e2, add_comm]

end Substitution

section Integral

variable {m : ℕ} {mo : MonomialOrder.{0, 0} (Fin m)}

/-- A nonzero member of the span of a monic family with distinct leading monomials has the leading
monomial of a member of the family. -/
theorem exists_degree_eq_of_mem_span {R : Type*} [Field R] {r : ℕ}
    {G' : Fin r → MvPolynomial (Fin m) R} (hmon : ∀ t, mo.Monic (G' t))
    (hinj : Function.Injective fun t => mo.degree (G' t)) {w : MvPolynomial (Fin m) R}
    (hw : w ∈ Submodule.span R (Set.range G')) (hw0 : w ≠ 0) :
    ∃ t, mo.degree (G' t) = mo.degree w := by
  classical
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hw
  have hne : (Finset.univ.filter fun t => a t ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hw0 (Finset.sum_eq_zero fun t _ => by
      rw [not_not.mp (h (Finset.mem_univ t)), zero_smul])
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image _ (fun t => mo.toSyn (mo.degree (G' t))) hne
  rw [Finset.mem_filter] at ht₀
  have hlt : ∀ t, t ≠ t₀ → a t ≠ 0 →
      mo.toSyn (mo.degree (G' t)) < mo.toSyn (mo.degree (G' t₀)) := fun t ht hat =>
    lt_of_le_of_ne (hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩))
      fun h => ht (hinj (mo.toSyn.injective h))
  have hcoeff : ∀ α, mo.toSyn (mo.degree (G' t₀)) ≤ mo.toSyn α →
      (∑ t, a t • G' t).coeff α = if α = mo.degree (G' t₀) then a t₀ else 0 := by
    intro α hα
    rw [coeff_sum, Finset.sum_eq_single t₀]
    · rw [coeff_smul, smul_eq_mul]
      split_ifs with h
      · rw [h, (hmon t₀).coeff_degree, mul_one]
      · rw [mo.coeff_eq_zero_of_lt (lt_of_le_of_ne hα fun e => h (mo.toSyn.injective e).symm),
          mul_zero]
    · intro t _ ht
      by_cases hat : a t = 0
      · rw [coeff_smul, hat, zero_smul]
      · rw [coeff_smul, mo.coeff_eq_zero_of_lt ((hlt t ht hat).trans_le hα), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ t₀) h
  refine ⟨t₀, mo.toSyn.injective (le_antisymm ?_ ?_)⟩
  · exact mo.le_degree (mem_support_iff.2 (by rw [hcoeff _ le_rfl, ite_eq_left rfl]; exact ht₀.2))
  · by_contra hc
    rw [not_le] at hc
    have := hcoeff _ hc.le
    rw [ite_eq_right fun e => hc.ne (by rw [e])] at this
    exact mo.coeff_degree_ne_zero_iff.2 hw0 this

variable {κ : Type*} [Field κ] {k : ℕ} {G : Fin k → MvPolynomial (Fin m) κ}
  {π : Fin k → Fin m →₀ ℕ}

/-- **Integrality.** If the reduced substitutions of `g` below `π s₀` vanish and `g` carries the
span of `J` to a space with a monic triangular basis over `O`, then the reduced substitution of
`g` at `s₀` has coefficients in `O`. -/
theorem coeff_reducedSubst_mem (hmo : IsIncreasingOnVariables mo) (hE : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hspan : Submodule.span κ (Set.range G) = Submodule.span κ J)
    {R : Type*} [Field R] [Algebra κ R] (O : Subring R) (hO : ∀ x, algebraMap κ R x ∈ O)
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) {s₀ : Fin k}
    (hlow : ∀ s, mo.toSyn (π s) < mo.toSyn (π s₀) → reducedSubst G π R g s = 0)
    (hB : HasMonicTriangularBasisOver mo O
      ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap))
    (β : Fin m →₀ ℕ) : (reducedSubst G π R g s₀).coeff β ∈ O := by
  obtain ⟨r, G', hG'span, hG'O, hmon, hinj⟩ := hB
  have hER := hE.map (algebraMap κ R)
  have hV := spanMap_eq_span_range hspan (R := R)
  obtain ⟨y, hy⟩ : ∃ y, y = linearSubst g (MvPolynomial.map (algebraMap κ R) (G s₀)) := ⟨_, rfl⟩
  have hyW : y ∈ (spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap := by
    rw [hy]
    refine Submodule.mem_map_of_mem ?_
    rw [hV]
    exact Submodule.subset_span ⟨s₀, rfl⟩
  have hyLE : y ∈ supportedLE mo R (π s₀) := by
    rw [hy]
    exact linearSubst_mem_supportedLE hmo hg (hER.mem_supportedLE s₀)
  have hy1 : y.coeff (π s₀) = 1 := by
    rw [hy, coeff_linearSubst_of_mem_supportedLE hmo hg (hER.mem_supportedLE s₀), hER.coeff_eq,
      ite_eq_left rfl]
  have hydeg : mo.degree y = π s₀ := degree_eq_of_mem_supportedLE hyLE (by rw [hy1]; exact one_ne_zero)
  obtain ⟨t₀, ht₀⟩ := exists_degree_eq_of_mem_span hmon hinj (by rw [hG'span]; exact hyW)
    fun h => by
      rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hy1
      exact zero_ne_one hy1
  rw [hydeg] at ht₀
  have hz : y - G' t₀ ∈ supportedLT mo R (π s₀) := by
    intro α hα
    rcases hα.lt_or_eq with hα | hα
    · rw [coeff_sub, hyLE α hα, mo.coeff_eq_zero_of_lt (by rw [ht₀]; exact hα), sub_zero]
    · rw [← mo.toSyn.injective hα, coeff_sub, hy1, ← ht₀, (hmon t₀).coeff_degree, sub_self]
  have hzW : y - G' t₀ ∈ (spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap := by
    refine sub_mem hyW ?_
    rw [← hG'span]
    exact Submodule.subset_span ⟨t₀, rfl⟩
  -- The part of the image below `π s₀` lies in the span of `J`.
  have hzV : y - G' t₀ ∈ Submodule.span R
      (Set.range fun t => MvPolynomial.map (algebraMap κ R) (G t)) := by
    obtain ⟨v, hv, hvz⟩ := Submodule.mem_map.1 hzW
    rw [AlgHom.toLinearMap_apply] at hvz
    have hvLT : v ∈ supportedLT mo R (π s₀) := by
      have := linearSubst_mem_supportedLT hmo hg.inv hz
      rwa [← hvz, hg.linearSubst_inv_apply] at this
    rw [hV] at hv
    have hv' := hER.reduce_eq_zero_iff.2 hv
    rw [reduce_apply, sub_eq_zero] at hv'
    rw [← hvz, hv', map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    by_cases hlt : mo.toSyn (π s) < mo.toSyn (π s₀)
    · exact Submodule.smul_mem _ _ (hER.reduce_eq_zero_iff.1 (hlow s hlt))
    · rw [hvLT (π s) (not_lt.mp hlt), zero_smul]
      exact zero_mem _
  have hred : reducedSubst G π R g s₀ =
      reduce (fun t => MvPolynomial.map (algebraMap κ R) (G t)) π (G' t₀) := by
    have h0 := hER.reduce_eq_zero_iff.2 hzV
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0, hy]
    rfl
  rw [hred, reduce_apply, coeff_sub, coeff_sum]
  refine sub_mem (hG'O t₀ β) (Subring.sum_mem _ fun s _ => ?_)
  rw [coeff_smul, smul_eq_mul, coeff_map]
  exact mul_mem (hG'O t₀ _) (hO _)

end Integral

/-- The generic `m × m` matrix, with entries the variables `X (a, l)`. -/
noncomputable def genericMatrix (κ : Type*) [CommRing κ] (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a l => X (a, l)

section Character

variable {m n : ℕ} {mo : MonomialOrder.{0, 0} (Fin m)} {κ : Type u} [Field κ] {k : ℕ}
  {G : Fin k → MvPolynomial (Fin m) κ} {π : Fin k → Fin m →₀ ℕ}

theorem genericMatrix_map {R : Type*} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (genericMatrix κ m).map (aeval (entries g)) = g := by
  ext a l
  simp [genericMatrix, entries]

/-- The coefficients of the reduced substitutions of the generic matrix evaluate to those of every
matrix. -/
theorem aeval_coeff_reducedSubst_genericMatrix {R : Type*} [CommRing R] [Algebra κ R]
    (g : Matrix (Fin m) (Fin m) R) (s : Fin k) (β : Fin m →₀ ℕ) :
    aeval (entries g) ((reducedSubst G π _ (genericMatrix κ m) s).coeff β) =
      (reducedSubst G π R g s).coeff β := by
  have := map_reducedSubst G π (aeval (entries g)) (genericMatrix κ m) s
  rw [genericMatrix_map] at this
  rw [← this, coeff_map]
  rfl

/-- **Woundness.** At the generic point of a tower of positive length, some reduced substitution
is nonzero. -/
theorem exists_reducedSubst_ne_zero (hE : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hspan : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (T : UnipotentTower κ m n) (hn : 0 < n) (hW : IsWound J) :
    ∃ s, reducedSubst G π _ T.S s ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → Polynomial (SeparableClosure κ),
      x₀ = fun i => if i = ⟨0, hn⟩ then Polynomial.X else 0 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = T.S.map (aeval x₀) := ⟨_, rfl⟩
  have hγu : IsLowerUnitriangular γ := hγ ▸ T.isLowerUnitriangular.map (aeval x₀).toRingHom
  have hst : Stabilizes (algebraMap κ (Polynomial (SeparableClosure κ))) J γ := by
    rw [hE.stabilizes_iff hspan]
    intro s
    rw [hγ, ← map_reducedSubst, hall s, map_zero]
  have halg : algebraMap κ (Polynomial (SeparableClosure κ)) =
      Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) :=
    RingHom.ext fun c => Polynomial.algebraMap_apply c
  rw [halg] at hst
  have h1 : ∀ F : MvPolynomial (Fin n) κ, Polynomial.constantCoeff (aeval x₀ F) =
      algebraMap κ (SeparableClosure κ) (aeval (0 : Fin n → κ) F) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => simp [Polynomial.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      have : Polynomial.constantCoeff (x₀ i) = 0 := by
        simp only [hx₀]
        split_ifs <;> simp
      simp only [map_mul, aeval_X, hp, this, Pi.zero_apply, map_zero, mul_zero]
  have hcc : γ.map Polynomial.constantCoeff = 1 := by
    ext a l
    have h0 := congrFun (congrFun T.map_zero a) l
    rw [Matrix.map_apply] at h0
    rw [Matrix.map_apply, hγ, Matrix.map_apply, h1, h0, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hone : γ = 1 := hW γ hγu hst hcc
  have hξ := T.aeval_entries_ξ x₀ ⟨0, hn⟩
  rw [← hγ, hone] at hξ
  have hent : entries (1 : Matrix (Fin m) (Fin m) (Polynomial (SeparableClosure κ))) =
      algebraMap κ (Polynomial (SeparableClosure κ)) ∘ entries (1 : Matrix (Fin m) (Fin m) κ) := by
    funext z
    simp only [entries, Function.comp_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hent, aeval_algebraMap_apply, Polynomial.algebraMap_apply] at hξ
  simp only [hx₀, ite_true] at hξ
  exact Polynomial.X_ne_C _ hξ.symm

/-- **The character.** Given a reduced echelon basis of the span of `J` and a tower whose generic
point has a nonzero reduced substitution, the coefficient at the leading monomial of the reduced
substitution with least leading monomial `π s₀` is a character with the required properties. -/
theorem exists_character (hmo : IsIncreasingOnVariables mo) (T : UnipotentTower κ m n)
    (hE : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hspan : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (hne : ∃ s, reducedSubst G π _ T.S s ≠ 0) :
    ∃ c : MvPolynomial (Fin m × Fin m) κ, T.IsCharacter c ∧ aeval (entries T.S) c ≠ 0 ∧
      (∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
        Stabilizes (algebraMap κ R) J g → aeval (entries g) c = 0) ∧
      ∀ (R : Type u) [Field R] [Algebra κ R] (O : Subring R), (∀ x, algebraMap κ R x ∈ O) →
        ∀ g ∈ T.points R, HasMonicTriangularBasisOver mo O
          ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap) →
          aeval (entries g) c ∈ O := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => reducedSubst G π _ T.S s ≠ 0) (fun s => mo.toSyn (π s))
    (by obtain ⟨s, hs⟩ := hne; exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩⟩)
  rw [Finset.mem_filter] at hs₀
  have hlow : ∀ s, mo.toSyn (π s) < mo.toSyn (π s₀) → reducedSubst G π _ T.S s = 0 := by
    intro s hs
    by_contra h
    exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)) (not_le.mpr hs)
  have hpt : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin k),
      reducedSubst G π R (T.S.map (aeval x)) s =
        MvPolynomial.map (aeval x : MvPolynomial (Fin n) κ →ₐ[κ] R).toRingHom
          (reducedSubst G π _ T.S s) :=
    fun R _ _ x s => (map_reducedSubst G π (aeval x) T.S s).symm
  have hlowpt : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, ∀ s,
      mo.toSyn (π s) < mo.toSyn (π s₀) → reducedSubst G π R g s = 0 := by
    rintro R _ _ g ⟨x, rfl⟩ s hs
    rw [hpt, hlow s hs, map_zero]
  have hLEpt : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
      reducedSubst G π R g s₀ ∈ supportedLE mo R (mo.degree (reducedSubst G π _ T.S s₀)) := by
    rintro R _ _ g ⟨x, rfl⟩
    rw [hpt]
    exact map_mem_supportedLE _ (mem_supportedLE_degree _)
  refine ⟨(reducedSubst G π _ (genericMatrix κ m) s₀).coeff
    (mo.degree (reducedSubst G π _ T.S s₀)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg h hh
    simp only [aeval_coeff_reducedSubst_genericMatrix]
    exact coeff_reducedSubst_mul hmo hE (UnipotentTower.isLowerUnitriangular_of_mem_points hg)
      (UnipotentTower.isLowerUnitriangular_of_mem_points hh) (hlowpt R h hh) (hLEpt R g hg)
  · rw [aeval_coeff_reducedSubst_genericMatrix]
    exact mo.coeff_degree_ne_zero_iff.2 hs₀.2
  · intro R _ _ g _ hst
    rw [aeval_coeff_reducedSubst_genericMatrix, (hE.stabilizes_iff hspan g).1 hst s₀,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro R _ _ O hO g hg hB
    rw [aeval_coeff_reducedSubst_genericMatrix]
    exact coeff_reducedSubst_mem hmo hE hspan O hO
      (UnipotentTower.isLowerUnitriangular_of_mem_points hg) (hlowpt R g hg) hB _

/-- **A character vanishing on the stabilizer** (`Singularity.Wound.CharacterVanishingOnStabilizer`).
For a wound set `J` of bounded total degree and a tower of positive length, there is a character
of the tower, not identically zero, which vanishes on the points stabilizing the span of `J` and
is integral at the points carrying the span of `J` to a space with an integral monic triangular
basis. -/
theorem characterVanishingOnStabilizer : CharacterVanishingOnStabilizer.{u} := by
  intro κ _ m n T J mo hmo hn hJ hW
  obtain ⟨k, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree mo hJ
  exact exists_character hmo T hE hspan (exists_reducedSubst_ne_zero hE hspan T hn hW)

end Character

end Wound

end Singularity
