/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Combinations over `p`-th powers

This file is part 2a of item F37L of the plan for Statement F (issue #1434), toward
`Singularity.Arc.ExistsOrthonormalPBasisOfLocalization` of `Proof/Action/RestrictedLiftDefs.lean`.
It collects the algebra of the sums `∑_I z^I c_I^p` in a ring of characteristic `p`, where `I`
runs over `{0, ..., p - 1}^s`.

* `Singularity.Arc.pComb p z c` is the sum `∑_I z^I c_I^p`. It is additive in `c`, and the sums
  with `c_I` in a subring `R₀` containing the `z_i` form a subring
  (`Singularity.Arc.pCombSubring`): a product `z^I z^J (c c')^p` is `z^K (z^L c c')^p` with
  `K = (I + J) mod p` and `L = (I + J) div p`.
* An abelian group killed by a prime `p` is not a union of at most `p` proper subgroups
  (`Singularity.Arc.exists_eq_top_of_forall_exists_mem`). If `y ∉ W_a` and `g ∈ W_a`, the
  elements `y + k g` with `k < p` avoid `W_a`, so two of them lie in the same `W_i`, and then
  `g ∈ W_i`.
* If every `y` has a multiple `f^e y` of the form `∑_I z^I c_I^p`, then the exponent can be
  taken a multiple of `p` (`Singularity.Arc.exists_pow_mul_eq_pComb`): the elements with a
  multiple `f^(p k + r) y` of this form make `p` subgroups covering the ring, so one of them is
  everything.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset

namespace Singularity

namespace Arc

section Cover

/-- An abelian group killed by a prime `p` is not a union of at most `p` proper subgroups. -/
theorem exists_eq_top_of_forall_exists_mem {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    (hG : ∀ x : G, p • x = 0) {ι : Type*} (W : ι → AddSubgroup G) (s : Finset ι)
    (hs : s.card ≤ p) (h : ∀ x, ∃ i ∈ s, x ∈ W i) : ∃ i ∈ s, W i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi, -⟩ := h 0
    simp at hi
  | insert a s ha ih =>
    by_cases hW : W a = ⊤
    · exact ⟨a, Finset.mem_insert_self a s, hW⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∉ W a := by
      by_contra hc
      exact hW (eq_top_iff.2 fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩)
    rw [Finset.card_insert_of_notMem ha] at hs
    have hcov : ∀ g, ∃ i ∈ s, g ∈ W i := by
      intro g
      by_cases hg : g ∈ W a
      · have hk : ∀ k : ℕ, ∃ i ∈ s, y + k • g ∈ W i := by
          intro k
          obtain ⟨i, hi, hmem⟩ := h (y + k • g)
          rcases Finset.mem_insert.1 hi with rfl | hi
          · refine absurd ?_ hy
            simpa using (W i).sub_mem hmem ((W i).nsmul_mem hg k)
          · exact ⟨i, hi, hmem⟩
        choose i hi hmem using hk
        obtain ⟨k, hk, k', hk', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (s := Finset.range p) (t := s) (f := i) (by rw [Finset.card_range]; omega)
          (fun k _ => hi k)
        rw [Finset.mem_range] at hk hk'
        refine ⟨i k, hi k, ?_⟩
        set m : ℤ := (k : ℤ) - k'
        have e : y + k • g - (y + k' • g) = m • g := by
          rw [add_sub_add_left_eq_sub, sub_smul, natCast_zsmul, natCast_zsmul]
        have hm : m • g ∈ W (i k) := by
          have := (W (i k)).sub_mem (hmem k) (heq ▸ hmem k')
          rwa [e] at this
        have hpm : IsCoprime (p : ℤ) m := by
          rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)]
          intro hd
          have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
          exact hne (by omega)
        obtain ⟨u, v, huv⟩ := hpm
        have hpg : (p : ℤ) • g = 0 := by rw [natCast_zsmul]; exact hG g
        have : g = u • ((p : ℤ) • g) + v • (m • g) := by
          rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
        rw [this, hpg, smul_zero, zero_add]
        exact (W (i k)).zsmul_mem hm v
      · obtain ⟨i, hi, hmem⟩ := h g
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd hmem hg
        · exact ⟨i, hi, hmem⟩
    obtain ⟨i, hi, hWi⟩ := ih (by omega) hcov
    exact ⟨i, Finset.mem_insert_of_mem hi, hWi⟩

end Cover

section Comb

variable {T : Type*} [CommRing T] (p : ℕ) {s : ℕ}

/-- The sum `∑_I z^I c_I^p` over `I ∈ {0, ..., p - 1}^s`. -/
def pComb (z : Fin s → T) (c : (Fin s → Fin p) → T) : T :=
  ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p

theorem map_pComb {T' : Type*} [CommRing T'] (φ : T →+* T') (z : Fin s → T)
    (c : (Fin s → Fin p) → T) : φ (pComb p z c) = pComb p (φ ∘ z) (φ ∘ c) := by
  simp [pComb, map_sum, map_mul, map_prod, map_pow]

theorem pComb_smul (z : Fin s → T) (c : (Fin s → Fin p) → T) (t : T) :
    pComb p z (fun I => t * c I) = t ^ p * pComb p z c := by
  simp only [pComb, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

variable [Fact p.Prime]

theorem pComb_zero (z : Fin s → T) : pComb p z 0 = 0 := by
  simp [pComb, zero_pow (Fact.out : p.Prime).ne_zero]

theorem pComb_single (z : Fin s → T) (J : Fin s → Fin p) (x : T) :
    pComb p z (Pi.single J x) = (∏ i, z i ^ (J i : ℕ)) * x ^ p := by
  classical
  rw [pComb, Fintype.sum_eq_single J fun I hI => by
    simp [Pi.single_eq_of_ne hI, zero_pow (Fact.out : p.Prime).ne_zero]]
  simp

variable [CharP T p]

theorem pComb_add (z : Fin s → T) (c c' : (Fin s → Fin p) → T) :
    pComb p z (c + c') = pComb p z c + pComb p z c' := by
  simp only [pComb, Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem pComb_neg (z : Fin s → T) (c : (Fin s → Fin p) → T) :
    pComb p z (-c) = -pComb p z c := by
  have h := pComb_add p z c (-c)
  rw [add_neg_cancel, pComb_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem pComb_sub (z : Fin s → T) (c c' : (Fin s → Fin p) → T) :
    pComb p z (c - c') = pComb p z c - pComb p z c' := by
  rw [sub_eq_add_neg, pComb_add, pComb_neg, ← sub_eq_add_neg]

/-- The sums `∑_I z^I c_I^p` with `c_I ∈ R₀`, as an additive subgroup. -/
def pCombAddSubgroup (z : Fin s → T) (R₀ : Subring T) : AddSubgroup T where
  carrier := {y | ∃ c : (Fin s → Fin p) → T, (∀ I, c I ∈ R₀) ∧ pComb p z c = y}
  zero_mem' := ⟨0, fun _ => R₀.zero_mem, pComb_zero p z⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun I => R₀.add_mem (hc I) (hc' I), pComb_add p z c c'⟩
  neg_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨-c, fun I => R₀.neg_mem (hc I), pComb_neg p z c⟩

theorem mem_pCombAddSubgroup {z : Fin s → T} {R₀ : Subring T} {y : T} :
    y ∈ pCombAddSubgroup p z R₀ ↔ ∃ c : (Fin s → Fin p) → T, (∀ I, c I ∈ R₀) ∧ pComb p z c = y :=
  Iff.rfl

/-- A monomial `z^α x^p` with `x ∈ R₀` is a sum `∑_I z^I c_I^p` with `c_I ∈ R₀`. -/
theorem monomial_mem_pCombAddSubgroup {z : Fin s → T} {R₀ : Subring T} (hz : ∀ i, z i ∈ R₀)
    (α : Fin s → ℕ) {x : T} (hx : x ∈ R₀) :
    (∏ i, z i ^ α i) * x ^ p ∈ pCombAddSubgroup p z R₀ := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let J : Fin s → Fin p := fun i => ⟨α i % p, Nat.mod_lt _ hp⟩
  refine ⟨Pi.single J ((∏ i, z i ^ (α i / p)) * x), fun I => ?_, ?_⟩
  · by_cases hI : I = J
    · subst hI
      rw [Pi.single_eq_same]
      exact R₀.mul_mem (R₀.prod_mem fun i _ => R₀.pow_mem (hz i) _) hx
    · rw [Pi.single_eq_of_ne hI]
      exact R₀.zero_mem
  · rw [pComb_single, mul_pow, ← Finset.prod_pow, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']

/-- The sums `∑_I z^I c_I^p` with `c_I` in a subring `R₀` containing the `z_i` form a subring. -/
def pCombSubring (z : Fin s → T) (R₀ : Subring T) (hz : ∀ i, z i ∈ R₀) : Subring T :=
  { pCombAddSubgroup p z R₀ with
    one_mem' := by
      simpa using monomial_mem_pCombAddSubgroup p hz 0 R₀.one_mem
    mul_mem' := by
      rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      simp only [pComb, Finset.sum_mul_sum]
      refine (pCombAddSubgroup p z R₀).sum_mem fun I _ =>
        (pCombAddSubgroup p z R₀).sum_mem fun J _ => ?_
      have e : (∏ i, z i ^ (I i : ℕ)) * c I ^ p * ((∏ i, z i ^ (J i : ℕ)) * c' J ^ p) =
          (∏ i, z i ^ ((I i : ℕ) + J i)) * (c I * c' J) ^ p := by
        simp only [pow_add, Finset.prod_mul_distrib, mul_pow]
        ring
      rw [e]
      exact monomial_mem_pCombAddSubgroup p hz _ (R₀.mul_mem (hc I) (hc' J)) }

theorem mem_pCombSubring {z : Fin s → T} {R₀ : Subring T} {hz : ∀ i, z i ∈ R₀} {y : T} :
    y ∈ pCombSubring p z R₀ hz ↔
      ∃ c : (Fin s → Fin p) → T, (∀ I, c I ∈ R₀) ∧ pComb p z c = y :=
  Iff.rfl

/-- If every `y` has a multiple `f^e y` of the form `∑_I z^I c_I^p`, then it has such a multiple
with `e` a multiple of `p`. -/
theorem exists_pow_mul_eq_pComb {z : Fin s → T} {f : T}
    (h : ∀ y, ∃ (e : ℕ) (c : (Fin s → Fin p) → T), f ^ e * y = pComb p z c) (y : T) :
    ∃ (k : ℕ) (c : (Fin s → Fin p) → T), f ^ (p * k) * y = pComb p z c := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hMd⟩ : ∃ M, M = pCombSubring p z ⊤ fun _ => trivial := ⟨_, rfl⟩
  have hM : ∀ x, x ∈ M ↔ ∃ c : (Fin s → Fin p) → T, x = pComb p z c := fun x => by
    rw [hMd]
    exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, fun _ => trivial, hc.symm⟩⟩
  have hfp : f ^ p ∈ M := by
    have := monomial_mem_pCombAddSubgroup p (R₀ := ⊤) (z := z) (fun _ => trivial) 0
      (x := f) trivial
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] at this
    rw [hMd]
    exact this
  let W : ℕ → AddSubgroup T := fun r =>
    { carrier := {y | ∃ k, f ^ (p * k + r) * y ∈ M}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨k, hk⟩ ⟨k', hk'⟩
        refine ⟨k + k', ?_⟩
        have e : f ^ (p * (k + k') + r) * (a + b) =
            (f ^ p) ^ k' * (f ^ (p * k + r) * a) + (f ^ p) ^ k * (f ^ (p * k' + r) * b) := by
          ring
        rw [e]
        exact M.add_mem (M.mul_mem (M.pow_mem hfp _) hk) (M.mul_mem (M.pow_mem hfp _) hk')
      neg_mem' := by
        rintro a ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [mul_neg]
        exact M.neg_mem hk }
  have hcov : ∀ x, ∃ r ∈ Finset.range p, x ∈ W r := by
    intro x
    obtain ⟨e, c, hc⟩ := h x
    refine ⟨e % p, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), e / p, ?_⟩
    rw [Nat.div_add_mod, hM]
    exact ⟨c, hc⟩
  have hG : ∀ x : T, p • x = 0 := fun x => by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  obtain ⟨r, hr, hW⟩ := exists_eq_top_of_forall_exists_mem hp hG W (Finset.range p)
    (by rw [Finset.card_range]) hcov
  rw [Finset.mem_range] at hr
  have hy : f ^ (p - r) * y ∈ W r := hW ▸ AddSubgroup.mem_top _
  obtain ⟨k, hk⟩ := hy
  rw [← mul_assoc, ← pow_add, show p * k + r + (p - r) = p * (k + 1) by
    rw [Nat.mul_succ]; omega, hM] at hk
  obtain ⟨c, hc⟩ := hk
  exact ⟨k + 1, c, hc⟩

end Comb

end Arc

end Singularity
