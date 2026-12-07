/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.AllFields.PClosure
import Singularity.AllFields.Witness

/-!
# Finitely generated fields of definition do not suffice

Proposition 23.2.9 of Volume 10 of the handbook, for the field `K = L((s))` of Laurent series over `L = 𝔽_p(t₁, t₂, …)`. A series `y ∈ 𝔽_p[[s]]` lies, together with `s`, in the closure `K_{s}`, which is F-finite and over which `K` is separable.

## Main definitions

* `InfLaurent.ofPowerSeries p`: the embedding `𝔽_p[[s]] → K`.

## Main results

* `InfLaurent.isPIndependent_s`: Worked example 23.2.8(i) with `N = 0`, the set `{s}` is `p`-independent in `K`.
* `InfLaurent.subset_pClosure`: Proposition 23.2.9, second claim, `{s, y} ⊆ K_{s}` for every `y ∈ 𝔽_p[[s]]`.

## The proofs

The variable `s` is not a `p`-th power in `K`, because the order of a `p`-th power is divisible by `p` and the order of `s` is `1`. For `q = p^e` every power series is `f = ∑_{j < q} s^j f_j(s^q)` with `f_j ∈ 𝔽_p[[s]]`, and `f_j(s^q) = f_j^q` because the Frobenius map of `𝔽_p` is the identity. So `f ∈ K^q(s)` for every `e`, without Theorem 3.2.3(c) for `𝔽_p((s))`.

## What is not here

The first claim of Proposition 23.2.9, that no subfield finitely generated over `𝔽_p` containing `s` and a transcendental `y` is separably placed in `K`, is not in this file yet.
-/

open Singularity.Algebra

namespace Singularity

variable (p : ℕ) [hp : Fact p.Prime]

/-- The embedding `𝔽_p[[s]] → K = L((s))`. -/
noncomputable def InfLaurent.ofPowerSeries : PowerSeries (ZMod p) →+* InfLaurent p :=
  (HahnSeries.ofPowerSeries ℤ (InfRatFun p)).comp (PowerSeries.map (algebraMap (ZMod p) _))

theorem InfLaurent.ofPowerSeries_X : InfLaurent.ofPowerSeries p PowerSeries.X = InfLaurent.s p := by
  simp [InfLaurent.ofPowerSeries, InfLaurent.s]

/-- **Worked example 23.2.8(i)** with `N = 0`: the set `{s}` is `p`-independent in `K = L((s))`. -/
theorem InfLaurent.isPIndependent_s :
    IsPIndependent (⊥ : Subfield (InfLaurent p)) p {InfLaurent.s p} := by
  classical
  have hb : InfLaurent.s p ∉ IntermediateField.adjoin
      (pSubring (K := InfLaurent p) (⊥ : Subfield (InfLaurent p)) p)
      ((∅ : Finset (InfLaurent p)) : Set (InfLaurent p)) := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot]
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ : (g : InfLaurent p) ∈ (frobenius (InfLaurent p) p).range := by
      rw [← pSubring_bot (K := InfLaurent p) p]
      exact g.2
    have hs : x ^ p = HahnSeries.single 1 1 := by
      rw [← frobenius_def]
      exact hx.trans hg
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact HahnSeries.single_ne_zero (a := (1 : ℤ)) (one_ne_zero (α := InfRatFun p))
        (by simpa [hp.out.ne_zero] using hs.symm)
    have h := congrArg HahnSeries.order hs
    rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at h
    exact hp.out.not_dvd_one (by exact_mod_cast (Dvd.intro _ h : (p : ℤ) ∣ 1))
  rw [isPIndependent_iff_finrank, ← insert_empty_eq, finrank_adjoin_insert hb, Finset.coe_empty,
    IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
  simp

/-- Every power series is `f = ∑_{j < q} X^j f_j(X^q)`. -/
private theorem eq_sum_X_pow_mul_expand {R : Type*} [CommRing R] (q : ℕ) (hq : q ≠ 0)
    (f : PowerSeries R) : f = ∑ j ∈ Finset.range q,
      PowerSeries.X ^ j * PowerSeries.expand q hq (PowerSeries.mk fun m => f.coeff (q * m + j)) := by
  ext n
  rw [map_sum, Finset.sum_eq_single (n % q)]
  · simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand, Nat.mod_le n q,
      Nat.dvd_sub_mod n, ↓reduceIte, PowerSeries.coeff_mk]
    rw [Nat.mul_div_cancel' (Nat.dvd_sub_mod n), Nat.sub_add_cancel (Nat.mod_le n q)]
  · intro j hj hjn
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hjle
    · rw [PowerSeries.coeff_expand, ite_eq_right_iff]
      rintro ⟨m, hm⟩
      refine absurd ?_ hjn
      rw [show n = j + q * m by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
    · rfl
  · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hq))) h

/-- Over `𝔽_p`, the expansion `f(X^{p^n})` is `f^{p^n}`. -/
private theorem expand_eq_pow (n : ℕ) (f : PowerSeries (ZMod p)) :
    PowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) f = f ^ p ^ n := by
  rw [← PowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero,
    RingHom.ext_zmod (iterateFrobenius (ZMod p) p n) (RingHom.id _), PowerSeries.map_id, id]

/-- Every element of `𝔽_p[[s]]` lies in the closure `K_{s}`. -/
theorem InfLaurent.ofPowerSeries_mem_pClosure (f : PowerSeries (ZMod p)) :
    InfLaurent.ofPowerSeries p f ∈ pClosure p {InfLaurent.s p} := by
  refine Subfield.mem_iInf.2 fun e => ?_
  rw [eq_sum_X_pow_mul_expand (p ^ (e + 1)) (pow_ne_zero _ hp.out.ne_zero) f, map_sum]
  have hs : InfLaurent.s p ∈ Subfield.closure (Set.range (fun x : InfLaurent p => x ^ p ^ (e + 1)) ∪
      (({InfLaurent.s p} : Finset (InfLaurent p)) : Set (InfLaurent p))) :=
    Subfield.subset_closure (Or.inr (Finset.mem_singleton_self _))
  refine sum_mem fun j _ => ?_
  rw [expand_eq_pow, map_mul, map_pow, map_pow, InfLaurent.ofPowerSeries_X]
  exact mul_mem (pow_mem hs _) (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))

/-- **Proposition 23.2.9**, second claim. For every `y ∈ 𝔽_p[[s]]`, the set `{s, y}` lies in the closure `K_{s}`, which is F-finite with `K / K_{s}` separable (Proposition 23.2.4). -/
theorem InfLaurent.subset_pClosure (y : PowerSeries (ZMod p)) :
    ({InfLaurent.s p, InfLaurent.ofPowerSeries p y} : Set (InfLaurent p)) ⊆
      pClosure p {InfLaurent.s p} :=
  Set.insert_subset_iff.2 ⟨Singularity.subset_pClosure (Finset.mem_singleton_self _),
    Set.singleton_subset_iff.2 (InfLaurent.ofPowerSeries_mem_pClosure p y)⟩

end Singularity
