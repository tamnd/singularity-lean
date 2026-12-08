/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation rings over a Noetherian domain of dimension one

Let `A` be a Noetherian domain of Krull dimension at most `1` with fraction field `K`, and let `V` be a valuation ring of `K` that contains `A` and is not `K`. Then `V` is a discrete valuation ring. This is the part of the theorem of Krull and Akizuki that the proof of A.1.16 of Appendix A of Volume 10 of the handbook, [EGA2, (7.1.7)], needs, and Mathlib does not have it.

The proof avoids the normalization. Write `ℓ(M)` for the length of an `A`-module `M`. For a nonzero `z` in `A` the length `ℓ(A/zA)` is finite (`Ring.ord_ne_top`). Take elements `y₀, ..., y_k` of `V` such that `y₀` divides `z` and each `y_(j+1)` is a proper divisor of `y_j`. Let `d` be a common denominator of the `y_j` and let `Q_j` be the ideal of the `a` in `A` with `d y_j ∣ a` in `V`. Then `z Q_k ⊆ Q₀ ⊊ Q₁ ⊊ ... ⊊ Q_k`, and `ℓ(A/z Q_k) = ℓ(A/Q_k) + ℓ(A/zA)` with `ℓ(A/Q_k)` finite, so `k ≤ ℓ(A/zA)`. A nonzero ideal `I` of `V` contains the image of some nonzero `z` of `A`. If `I` were not principal, `V` would have such chains of every length inside `I`, as the ideals of `V` are totally ordered. So `V` is a principal ideal ring.

## Main results

* `Singularity.length_quotient_smul`: `ℓ(A/zI) = ℓ(A/I) + ℓ(A/zA)` for a nonzero `z`.
* `Singularity.natCast_le_ord_of_chain`: the bound `k ≤ ℓ(A/zA)` on chains of divisors in `V`.
* `Singularity.isDiscreteValuationRing_of_krullDimLE_one`: `V` is a discrete valuation ring.

## References

* [EGA2] A. Grothendieck, Éléments de géométrie algébrique II, Publ. Math. IHÉS 8 (1961).
-/

open IsLocalRing Pointwise

namespace Singularity

variable {A K : Type*} [CommRing A] [IsDomain A]

/-- Multiplication by a nonzero `z` gives `ℓ(A/zI) = ℓ(A/I) + ℓ(A/zA)` for an ideal `I` of a domain `A`, where `ℓ` is the length of `A`-modules and `ℓ(A/zA)` is `Ring.ord A z`. -/
theorem length_quotient_smul {z : A} (hz : z ≠ 0) (I : Ideal A) :
    Module.length A (A ⧸ z • I) = Module.length A (A ⧸ I) + Ring.ord A z :=
  Module.length_eq_add_of_exact (Ideal.mulQuot z I) (Ideal.quotOfMul z I)
    (Ideal.mulQuot_injective I (mem_nonZeroDivisors_of_ne_zero hz))
    (Ideal.quotOfMul_surjective I) (Ideal.exact_mulQuot_quotOfMul I)

variable [IsNoetherianRing A] [Ring.KrullDimLE 1 A]

/-- In a Noetherian domain of dimension at most `1`, the quotient by a nonzero ideal has finite length. -/
theorem length_quotient_ne_top {I : Ideal A} (hI : I ≠ ⊥) : Module.length A (A ⧸ I) ≠ ⊤ := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have h : Ring.ord A a ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha0)
  have hle : Ideal.span {a} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 haI
  exact ne_top_of_le_ne_top h
    (Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))

variable [Field K] [Algebra A K] [IsFractionRing A K] (V : ValuationSubring K)
  (hA : ∀ a : A, algebraMap A K a ∈ V)

/-- Chains of divisors in a valuation ring `V` of `K` that contains `A`. Let `z` be a nonzero element of `A` and let `y₀, y₁, ...` be elements of `V` such that `y₀` divides `z` and each `y_(j+1)` divides `y_j` but not conversely. Then `k ≤ ℓ(A/zA)` for every `k`. -/
theorem natCast_le_ord_of_chain {z : A} (hz : z ≠ 0) (y : ℕ → V)
    (hy0 : y 0 ∣ (algebraMap A K).codRestrict V hA z)
    (hy : ∀ j, y (j + 1) ∣ y j ∧ ¬y j ∣ y (j + 1)) (k : ℕ) : (k : ℕ∞) ≤ Ring.ord A z := by
  set ι := (algebraMap A K).codRestrict V hA with hι
  have hιK : ∀ a, ((ι a : V) : K) = algebraMap A K a := fun a => rfl
  have hιinj : Function.Injective ι := fun a b h =>
    IsFractionRing.injective A K (by rw [← hιK, ← hιK, h])
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
    (Finset.range (k + 1)) (fun j => ((y j : V) : K))
  set d : A := (b : A) with hd
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hιd : ι d ≠ 0 := fun h => hd0 (hιinj (by rw [h, map_zero]))
  have hint : ∀ j ≤ k, ∃ a : A, ι a = ι d * y j := by
    intro j hj
    obtain ⟨a, ha⟩ := hb j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap A K a = algebraMap A K d * ((y j : V) : K)
    rw [ha, Algebra.smul_def]
  have hdiv : ∀ i j, i ≤ j → y j ∣ y i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact (hy j).1.trans ih
  let Q : ℕ → Ideal A := fun j => Ideal.comap ι (Ideal.span {ι d * y j})
  have hmemQ : ∀ j c, c ∈ Q j ↔ ι d * y j ∣ ι c := fun j c => by
    simp only [Q, Ideal.mem_comap, Ideal.mem_span_singleton]
  have hstrict : ∀ j < k, Q j < Q (j + 1) := by
    intro j hj
    refine lt_of_le_not_ge (fun c hc => ?_) (fun hle => ?_)
    · rw [hmemQ] at hc ⊢
      exact (mul_dvd_mul_left (ι d) (hy j).1).trans hc
    · obtain ⟨a, ha⟩ := hint (j + 1) (by omega)
      have haQ : a ∈ Q (j + 1) := by rw [hmemQ, ha]
      have h := (hmemQ j a).1 (hle haQ)
      rw [ha] at h
      exact (hy j).2 ((mul_dvd_mul_iff_left hιd).1 h)
  have hsmul : z • Q k ≤ Q 0 := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hc
    rw [hmemQ] at hc' ⊢
    rw [smul_eq_mul, map_mul, mul_comm (ι z)]
    exact mul_dvd_mul ((dvd_mul_right _ _).trans hc') hy0
  have hQk : Q k ≠ ⊥ := by
    intro h
    have hmem : d * z ∈ Q k := by
      rw [hmemQ, map_mul]
      exact mul_dvd_mul_left _ ((hdiv 0 k (Nat.zero_le k)).trans hy0)
    rw [h, Ideal.mem_bot] at hmem
    exact mul_ne_zero hd0 hz hmem
  have hfin : Order.coheight (Q k : Submodule A A) ≠ ⊤ := by
    rw [← Module.length_quotient]
    exact length_quotient_ne_top hQk
  have hch : ∀ i ≤ k, Order.coheight (Q k : Submodule A A) + i ≤
      Order.coheight (Q (k - i) : Submodule A A) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := Order.coheight_add_one_le (hstrict (k - (i + 1)) (by omega))
      rw [show k - (i + 1) + 1 = k - i by omega] at h1
      calc Order.coheight (Q k : Submodule A A) + ((i + 1 : ℕ) : ℕ∞)
          = Order.coheight (Q k : Submodule A A) + (i : ℕ∞) + 1 := by
            rw [Nat.cast_succ, add_assoc]
        _ ≤ Order.coheight (Q (k - i) : Submodule A A) + 1 := by
            gcongr
            exact ih (by omega)
        _ ≤ _ := h1
  have h0 := hch k le_rfl
  rw [Nat.sub_self] at h0
  have h1 : Order.coheight (Q 0 : Submodule A A) ≤ Order.coheight (z • Q k : Submodule A A) :=
    Order.coheight_anti hsmul
  have h2 : Order.coheight (z • Q k : Submodule A A) =
      Order.coheight (Q k : Submodule A A) + Ring.ord A z := by
    rw [← Module.length_quotient, ← Module.length_quotient]
    exact length_quotient_smul hz (Q k)
  exact (ENat.add_le_add_iff_left hfin).1 (h2 ▸ h0.trans h1)

include hA in
/-- **Valuation rings over a domain of dimension one.** Let `A` be a Noetherian domain of Krull dimension at most `1` with fraction field `K`, and let `V` be a valuation ring of `K` that contains `A` and is not `K`. Then `V` is a discrete valuation ring. This is the consequence of the theorem of Krull and Akizuki used in the proof of A.1.16 of Appendix A of Volume 10 of the handbook. -/
theorem isDiscreteValuationRing_of_krullDimLE_one (hV : maximalIdeal V ≠ ⊥) :
    IsDiscreteValuationRing V := by
  classical
  set ι := (algebraMap A K).codRestrict V hA with hι
  have hpid : IsPrincipalIdealRing V := by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · rw [hI]
      exact bot_isPrincipal
    obtain ⟨w, hwI, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (w : K)
    have hb0 : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hιa : ι a = w * ι b := Subtype.ext (by
      change algebraMap A K a = (w : K) * algebraMap A K b
      rw [← hab, div_mul_cancel₀ _ hb0])
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hw0
      apply Subtype.ext
      rw [← hab, map_zero, zero_div]
      rfl
    have haI : ι a ∈ I := hιa ▸ I.mul_mem_right _ hwI
    by_contra hnp
    have hstep : ∀ u : I, ∃ u' : I, ¬(u : V) ∣ u' := by
      intro u
      by_contra h
      push Not at h
      exact hnp ⟨⟨u, le_antisymm (fun t ht => Ideal.mem_span_singleton.2 (h ⟨t, ht⟩))
        ((Ideal.span_singleton_le_iff_mem I).2 u.2)⟩⟩
    let seq : ℕ → I := fun n =>
      Nat.rec (motive := fun _ => I) ⟨ι a, haI⟩ (fun _ u => Classical.choose (hstep u)) n
    have hseq : ∀ j, ¬((seq j : I) : V) ∣ (seq (j + 1) : V) := fun j =>
      Classical.choose_spec (hstep (seq j))
    have key := natCast_le_ord_of_chain V hA ha0 (fun j => (seq j : V)) dvd_rfl
      (fun j => ⟨(ValuationRing.dvd_total _ _).resolve_left (hseq j), hseq j⟩)
    have hfin : Ring.ord A a ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha0)
    have h := key ((Ring.ord A a).toNat + 1)
    rw [← ENat.natCast_toNat hfin] at h
    exact Nat.not_succ_le_self _ (by exact_mod_cast h)
  exact { toIsPrincipalIdealRing := hpid, toIsLocalRing := inferInstance, not_a_field' := hV }

end Singularity
