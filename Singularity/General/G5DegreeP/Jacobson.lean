/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.ValuativeFoliation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The Jacobson correspondence in degree p

This file proves the named hypothesis `JacobsonDegreeP p` of `Singularity/General/G5DegreeP/Statements.lean` for every `p` (issue #1271, G5.2-1b). Let `p` be a prime, let `k` be a field of characteristic `p`, and let `M'` be an intermediate field of `M/k` with `M ^ p ⊆ M'` and `[M : M'] = p`. Then there is a `p`-closed `k`-derivation `D ≠ 0` of `M` with kernel `M'`. With it, the arrow G5.2 to G5.1 needs only the two hypotheses `SmoothQuotientInDim` and `MultiplicativeQuotientInDim` (`insDesc_of_valFol_of_quotients`).

* Target: G5.1, G5.2.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 5 (The degree p step).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 02, Section 7.2; issue #1271 (G5.2-1b); tracking issue #1236.

## The proof

Pick `a ∈ M` outside `M'`. The degree `[M'(a) : M']` divides `p` and is not `1`, so it is `p` and `M = M'(a) = M'[a]`. The minimal polynomial `f` of `a` over `M'` divides `X ^ p - a ^ p` and has degree `p`, so `f = X ^ p - a ^ p`, and its derivative is `0` in characteristic `p`. For `g ∈ M'[X]` put `D (g (a)) = g' (a)`. This is well defined: if `g (a) = h (a)`, then `g - h = f q` and `g' - h' = f q'` vanishes at `a`. The rule for the derivative of a product makes `D` a derivation (`derivationOfMinpoly`). The `p`-th derivative of a polynomial is `0` in characteristic `p`, so `D ^ p = 0`, and `D` is `p`-closed with `c = 0`. `D a = 1`, so `D ≠ 0`. If `D x = 0`, write `x = g (a)` with `g` of degree less than `p`. Then `g' (a) = 0` with `g'` of degree less than `p`, so `g' = 0`, and as `1, ..., p - 1` are units, `g` is a constant, so `x ∈ M'`.

## Main results

* `derivationOfMinpoly`: for a generator `a` of `L` over a field `K` whose minimal polynomial has derivative `0`, the `K`-derivation `g (a) ↦ g' (a)` of `L`.
* `jacobsonDegreeP_holds`: `JacobsonDegreeP p` holds for every `p`.
* `insDesc_of_valFol_of_quotients`: G5.2 gives G5.1 from `SmoothQuotientInDim` and `MultiplicativeQuotientInDim` alone.

## References

* N. Jacobson, *Lectures in abstract algebra III*, Van Nostrand (1964), Chapter IV.
* Note 02, Section 7.2.
-/

universe u

open Module Polynomial

namespace Singularity.General

section Construction

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L] {a : L}

/-- If the minimal polynomial of `a` has derivative `0`, then `g (a) = h (a)` gives `g' (a) = h' (a)`. -/
theorem aeval_derivative_eq_of_aeval_eq (hf : derivative (minpoly K a) = 0) {g h : K[X]}
    (hgh : aeval a g = aeval a h) : aeval a (derivative g) = aeval a (derivative h) := by
  obtain ⟨q, hq⟩ := minpoly.dvd K a (show aeval a (g - h) = 0 by rw [map_sub, hgh, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← derivative_sub, hq, derivative_mul, hf, zero_mul, zero_add,
    map_mul, minpoly.aeval, zero_mul]

/-- The function `g (a) ↦ g' (a)` on `L`, for `a` that generates `L` over `K`. -/
noncomputable def derivFunOfMinpoly (hs : ∀ x : L, ∃ g : K[X], aeval a g = x) (x : L) : L :=
  aeval a (derivative (hs x).choose)

theorem derivFunOfMinpoly_aeval (hf : derivative (minpoly K a) = 0)
    (hs : ∀ x : L, ∃ g : K[X], aeval a g = x) (g : K[X]) :
    derivFunOfMinpoly hs (aeval a g) = aeval a (derivative g) :=
  aeval_derivative_eq_of_aeval_eq hf (hs _).choose_spec

/-- **The derivation `d/da`.** Let `a` generate `L` over the field `K`, and let the minimal polynomial of `a` have derivative `0`. Then `g (a) ↦ g' (a)` is a `K`-derivation of `L`. -/
noncomputable def derivationOfMinpoly (hf : derivative (minpoly K a) = 0)
    (hs : ∀ x : L, ∃ g : K[X], aeval a g = x) : Derivation K L L where
  toFun := derivFunOfMinpoly hs
  map_add' x y := by
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨h, rfl⟩ := hs y
    rw [← map_add, derivFunOfMinpoly_aeval hf, derivFunOfMinpoly_aeval hf,
      derivFunOfMinpoly_aeval hf, derivative_add, map_add]
  map_smul' c x := by
    obtain ⟨g, rfl⟩ := hs x
    rw [RingHom.id_apply, ← map_smul (aeval a) c g, derivFunOfMinpoly_aeval hf, derivFunOfMinpoly_aeval hf,
      derivative_smul, map_smul]
  map_one_eq_zero' := by
    change derivFunOfMinpoly hs 1 = 0
    rw [← map_one (aeval (R := K) a), derivFunOfMinpoly_aeval hf, derivative_one, map_zero]
  leibniz' x y := by
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨h, rfl⟩ := hs y
    change derivFunOfMinpoly hs (aeval a g * aeval a h) =
      aeval a g • derivFunOfMinpoly hs (aeval a h) + aeval a h • derivFunOfMinpoly hs (aeval a g)
    rw [← map_mul, derivFunOfMinpoly_aeval hf, derivFunOfMinpoly_aeval hf,
      derivFunOfMinpoly_aeval hf, derivative_mul, map_add, map_mul, map_mul, smul_eq_mul,
      smul_eq_mul]
    ring

theorem derivationOfMinpoly_aeval (hf : derivative (minpoly K a) = 0)
    (hs : ∀ x : L, ∃ g : K[X], aeval a g = x) (g : K[X]) :
    derivationOfMinpoly hf hs (aeval a g) = aeval a (derivative g) :=
  derivFunOfMinpoly_aeval hf hs g

theorem iterate_derivationOfMinpoly_aeval (hf : derivative (minpoly K a) = 0)
    (hs : ∀ x : L, ∃ g : K[X], aeval a g = x) (n : ℕ) (g : K[X]) :
    (⇑(derivationOfMinpoly hf hs))^[n] (aeval a g) = aeval a (derivative^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivationOfMinpoly_aeval,
      ← Function.iterate_succ_apply' derivative]

end Construction

/-- In characteristic `p`, the `p`-th derivative of a polynomial is `0`. -/
theorem iterate_derivative_charP {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (hp : p.Prime)
    (g : K[X]) : derivative^[p] g = 0 := by
  refine Polynomial.ext fun m => ?_
  rw [coeff_iterate_derivative, coeff_zero, nsmul_eq_mul,
    (CharP.cast_eq_zero_iff K p _).2
      ((Nat.dvd_factorial hp.pos le_rfl).trans (Nat.factorial_dvd_descFactorial _ _)), zero_mul]

/-- **The Jacobson correspondence in degree `p`** (issue #1271, G5.2-1b). `JacobsonDegreeP p` holds for every `p`: for a prime `p`, a field `k` of characteristic `p` and an intermediate field `M'` of `M/k` with `M ^ p ⊆ M'` and `[M : M'] = p`, the derivation `d/da` for any `a ∈ M` outside `M'` is a `p`-closed `k`-derivation of `M`, not zero, with kernel `M'`. -/
theorem jacobsonDegreeP_holds (p : ℕ) : JacobsonDegreeP.{u} p := by
  intro hp k M _ _ _ _ M' hpow hfin
  have hp0 : p ≠ 0 := hp.ne_zero
  have : CharP M' p := charP_of_injective_algebraMap (algebraMap k M').injective p
  have : FiniteDimensional M' M := Module.finite_of_finrank_pos (hfin ▸ hp.pos)
  obtain ⟨a, ha⟩ : ∃ a : M, a ∉ M' := by
    by_contra! h
    have hbot : (⊥ : IntermediateField M' M) = ⊤ :=
      eq_top_iff.2 fun x _ => IntermediateField.mem_bot.2 ⟨⟨x, h x⟩, rfl⟩
    have h1 := IntermediateField.finrank_top' (F := M') (E := M)
    rw [← hbot, IntermediateField.finrank_bot, hfin] at h1
    exact hp.one_lt.ne h1
  have hint : IsIntegral M' a := .of_finite M' a
  have hdeg : finrank M' (IntermediateField.adjoin M' {a}) = p := by
    have hd : finrank M' (IntermediateField.adjoin M' {a}) ∣ p := by
      have := IntermediateField.finrank_dvd_of_le_right (K := M')
        (le_top : IntermediateField.adjoin M' {a} ≤ ⊤)
      rwa [IntermediateField.finrank_top', hfin] at this
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · refine absurd (IntermediateField.adjoin_simple_eq_bot_iff.1
        (IntermediateField.finrank_eq_one_iff.1 h1)) fun h => ha ?_
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 h
      rw [← hy]
      exact y.2
    · exact h1
  have htop : IntermediateField.adjoin M' {a} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [hdeg, IntermediateField.finrank_top', hfin])
  have hs : ∀ x : M, ∃ g : M'[X], aeval a g = x := by
    intro x
    have hx : x ∈ Algebra.adjoin M' {a} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop,
        IntermediateField.top_toSubalgebra]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, hg⟩
  have hnat : (minpoly M' a).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hint, hdeg]
  set b : M' := ⟨a ^ p, hpow a⟩
  have hmin : minpoly M' a = X ^ p - C b := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C b hp0)
      (minpoly.dvd M' a ?_) ?_).symm
    · simp [b]
    · rw [natDegree_X_pow_sub_C, hnat]
  have hf : derivative (minpoly M' a) = 0 := by
    rw [hmin, derivative_sub, derivative_X_pow, derivative_C, CharP.cast_eq_zero, C_0, zero_mul,
      sub_zero]
  set D0 := derivationOfMinpoly hf hs
  have hD : ∀ g : M'[X], D0 (aeval a g) = aeval a (derivative g) :=
    derivationOfMinpoly_aeval hf hs
  refine ⟨D0.restrictScalars k, ?_, ⟨0, fun x => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · intro h
    have h1 : D0 a = 1 := by simpa using hD X
    have h2 := congrArg (fun D : Derivation k M M => D a) h
    simp only [Derivation.restrictScalars_apply, h1, Derivation.zero_apply] at h2
    exact one_ne_zero h2
  · obtain ⟨g, rfl⟩ := hs x
    rw [zero_mul, Derivation.coe_restrictScalars, iterate_derivationOfMinpoly_aeval,
      iterate_derivative_charP p hp, map_zero]
  · rw [Derivation.restrictScalars_apply] at hx
    obtain ⟨g, rfl⟩ := hs x
    have hne1 : minpoly M' a ≠ 1 := fun h => by
      rw [h, natDegree_one] at hnat
      exact hp0 hnat.symm
    have hr : aeval a (g %ₘ minpoly M' a) = aeval a g :=
      aeval_modByMonic_eq_self_of_root (minpoly.aeval M' a)
    have hrdeg : (g %ₘ minpoly M' a).natDegree < p :=
      hnat ▸ natDegree_modByMonic_lt g (minpoly.monic hint) hne1
    set r := g %ₘ minpoly M' a
    rw [← hr, hD] at hx
    have hr' : derivative r = 0 := by
      by_contra h
      have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M' a h hx)
      have h2 := natDegree_derivative_le r
      omega
    have hc : r = C (r.coeff 0) := by
      refine Polynomial.ext fun n => ?_
      rcases n with _ | m
      · rw [coeff_C_zero]
      · rw [coeff_C_succ]
        by_cases hm : m + 1 < p
        · have h1 := congrArg (fun q => coeff q m) hr'
          simp only [coeff_derivative, coeff_zero] at h1
          refine (mul_eq_zero.1 h1).resolve_right ?_
          have h2 : ((m + 1 : ℕ) : M') ≠ 0 := by
            rw [Ne, CharP.cast_eq_zero_iff M' p]
            exact fun h => absurd (Nat.le_of_dvd m.succ_pos h) (by omega)
          exact_mod_cast h2
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← hr, hc, aeval_C, IntermediateField.algebraMap_apply]
    exact (r.coeff 0).2
  · rw [Derivation.restrictScalars_apply]
    have h1 : x = aeval a (C (⟨x, hx⟩ : M')) := by
      rw [aeval_C]
      rfl
    rw [h1, hD, derivative_C, map_zero]

/-- **G5.2 gives G5.1 from the two quotient lemmas** (note 02, Section 7.2). Let `p` be a prime. Assume Lemma 7.2.1 (`SmoothQuotientInDim`) and Lemma 7.2.2 (`MultiplicativeQuotientInDim`). Then `ValFolInDim p m` gives `InsDescInDim p m`. This is `insDesc_of_valFol` with the Jacobson correspondence in degree `p` proved (`jacobsonDegreeP_holds`). -/
theorem insDesc_of_valFol_of_quotients {p m : ℕ} (hp : p.Prime)
    (hS : SmoothQuotientInDim.{u} p m) (hM : MultiplicativeQuotientInDim.{u} p m)
    (h : ValFolInDim.{u} p m) : InsDescInDim.{u} p m :=
  insDesc_of_valFol hp (jacobsonDegreeP_holds p) hS hM h

end Singularity.General
