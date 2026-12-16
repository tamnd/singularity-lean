/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisRing
import Singularity.Statements.FFinite
import Mathlib.RingTheory.EssentialFiniteness

/-!
# The Frobenius push-forward

Let `R` be a ring of prime characteristic `p`. The module `F_* R` of Volume 1, Section 6.1 of the handbook is the ring `R` as an `R`-algebra through the Frobenius `r ↦ r ^ p`. In Lean it is the type synonym `FrobeniusPushforward R p`, with the action `a • x = a ^ p * x`.

## Main definitions

* `Singularity.Algebra.FrobeniusPushforward R p`: the ring `R` as an `R`-algebra through the Frobenius.
* `Singularity.Algebra.FrobeniusPushforward.of`: the identity map from `R` to `F_* R`.

## Main results

* `Singularity.Algebra.finite_frobeniusPushforward_of_isFFiniteField`: `F_* R` is a finite `R`-module if `R` is essentially of finite type over an F-finite field (Proposition 3.4.2).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

/-- The ring `R` as an `R`-algebra through the Frobenius `r ↦ r ^ p`. This is the module `F_* R`. -/
def FrobeniusPushforward (R : Type u) (_p : ℕ) : Type u := R

namespace FrobeniusPushforward

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

instance : CommRing (FrobeniusPushforward R p) := inferInstanceAs (CommRing R)

/-- The identity map from `R` to `F_* R`. -/
def of : R ≃+* FrobeniusPushforward R p := RingEquiv.refl R

instance : Algebra R (FrobeniusPushforward R p) :=
  ((of R p).toRingHom.comp (frobenius R p)).toAlgebra

variable {R p}

theorem smul_of (a b : R) : a • of R p b = of R p (a ^ p * b) := rfl

theorem symm_smul (a : R) (x : FrobeniusPushforward R p) :
    (of R p).symm (a • x) = a ^ p * (of R p).symm x := rfl

end FrobeniusPushforward

open FrobeniusPushforward

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **`F_* R` is a finite `R`-module** if `R` is essentially of finite type over an F-finite field `k` of characteristic `p` (Proposition 3.4.2).

Let `β_1, …, β_m` span `k` over `k^p`, and let `y` be finitely many generators of `R` over `k` up to localization. Each element `a f` with `a ∈ k` and `f ∈ R^p[y]` is a sum of terms `g^p β_j y^c`, `c ∈ {0, …, p - 1}^σ`, so the subalgebra `k[y]` lies in the `R^p`-span of the `β_j y^c`. An element `x = (x t) t^(p-1) (1/t)^p` with `t, x t ∈ k[y]` and `t` a unit then lies in this span as well. -/
theorem finite_frobeniusPushforward_of_isFFiniteField (k : Type*) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) [Algebra k R] [Algebra.EssFiniteType k R] :
    Module.Finite R (FrobeniusPushforward R p) := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k R).mp ‹Algebra.EssFiniteType k R›
  let y : σ → R := fun s => s
  have : Module.Finite k (FrobeniusPushforward k p) := hk
  obtain ⟨m, β, hβ⟩ := Module.Finite.exists_fin (R := k) (M := FrobeniusPushforward k p)
  let v : Fin m × (σ → Fin p) → FrobeniusPushforward R p := fun jc =>
    of R p (algebraMap k R ((of k p).symm (β jc.1)) * taylorMonomial y fun l => (jc.2 l : ℕ))
  set N := Submodule.span R (Set.range v)
  -- `a f ∈ N` for `a ∈ k` and `f ∈ R^p[y]`
  have hkf : ∀ (a : k) (f : R), f ∈ frobeniusAdjoin p y → of R p (algebraMap k R a * f) ∈ N := by
    intro a f hf
    obtain ⟨g, rfl⟩ := mem_frobeniusAdjoin.mp hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (hβ ▸ Submodule.mem_top : of k p a ∈ Submodule.span k (Set.range β))
    have ha : a = ∑ j, c j ^ p * (of k p).symm (β j) := by
      rw [← (of k p).symm_apply_apply a, ← hc, map_sum]
      rfl
    rw [ha, map_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun e _ => ?_
    have h : of R p (algebraMap k R (c j ^ p * (of k p).symm (β j)) *
        (g e ^ p * taylorMonomial y fun l => (e l : ℕ))) =
        (algebraMap k R (c j) * g e) • v (j, e) := by
      rw [smul_of]
      congr 1
      simp only [map_mul, map_pow]
      ring
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, e), rfl⟩)
  -- `a z ∈ N` for `a ∈ k` and `z ∈ k[y]`
  have hadj : ∀ z ∈ Algebra.adjoin k (σ : Set R), ∀ a : k, of R p (algebraMap k R a * z) ∈ N := by
    intro z hz
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro a
      refine hkf a z ?_
      induction hz using Submonoid.closure_induction with
      | mem w hw => exact coord_mem_frobeniusAdjoin p y ⟨w, hw⟩
      | one => exact Subring.one_mem _
      | mul w w' _ _ hw hw' => exact Subring.mul_mem _ hw hw'
    | zero =>
      intro a
      rw [mul_zero, map_zero]
      exact zero_mem _
    | add z z' _ _ hz hz' =>
      intro a
      rw [mul_add, map_add]
      exact add_mem (hz a) (hz' a)
    | smul b z _ hz =>
      intro a
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      exact hz (a * b)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hspan : N = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨t, htA, ht, hxt⟩ := hσ ((of R p).symm x)
    have hmem := hadj _ (Subalgebra.mul_mem _ hxt (Subalgebra.pow_mem _ htA (p - 1))) 1
    rw [map_one, one_mul] at hmem
    have e' : (↑ht.unit⁻¹ : R) ^ p * ((of R p).symm x * t * t ^ (p - 1)) = (of R p).symm x := by
      rw [mul_assoc _ t, ← pow_succ', Nat.sub_add_cancel hp1, mul_comm ((↑ht.unit⁻¹ : R) ^ p),
        mul_assoc, ← mul_pow, ht.mul_val_inv, one_pow, mul_one]
    have e : x = (↑ht.unit⁻¹ : R) • of R p ((of R p).symm x * t * t ^ (p - 1)) := by
      rw [smul_of, e', RingEquiv.apply_symm_apply]
    rw [e]
    exact Submodule.smul_mem _ _ hmem
  exact ⟨hspan ▸ Submodule.fg_span (Set.finite_range v)⟩

end Singularity.Algebra
