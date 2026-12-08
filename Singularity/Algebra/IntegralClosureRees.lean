/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosurePow
import Singularity.Algebra.NormalizationCharP
import Singularity.Algebra.GenericNormality

/-!
# The integral closures of the powers of an ideal are eventually generated in one degree

Handbook: Volume 10, Proposition 6.2.9, Step 3 of the proof.

Let `I` be an ideal of a Noetherian ring `A`, let `S = A[It]` be the Rees algebra and let `C` be the integral closure of `S` in `A[t]`. If `C` is a finite `S`-module, then there is an `e ≥ 1` such that the integral closure of `I ^ (n + 1)` is `I` times the integral closure of `I ^ n` for every `n ≥ e` (`exists_integralClosurePow_succ_eq`). The proof looks at the `S`-submodule of `C` of the polynomials whose coefficient of degree `k` is integral over `I ^ k` for each `k`. It is finitely generated, and `e` exceeds the degrees of a finite set of generators.

It follows that the ideal `L`, the integral closure of `I ^ d` for `d ≥ e`, has integrally closed powers: the integral closure of `L ^ k` is `L ^ k` (`integralClosurePow_integralClosurePow_eq_pow`).

The finiteness of `C` holds when `A` is a domain finitely generated over a field and `I ≠ 0` (`finite_integralClosure_reesAlgebra`), by the finiteness of the normalization of `S`.

## Main results

* `Singularity.Algebra.exists_integralClosurePow_succ_eq`: the bounded generation of the integral closures of the powers of `I`.
* `Singularity.Algebra.integralClosurePow_add_eq`: the integral closure of `I ^ (n + l)` is `I ^ l` times that of `I ^ n` for `n ≥ e`.
* `Singularity.Algebra.integralClosurePow_integralClosurePow_eq_pow`: the powers of the integral closure of `I ^ d` are integrally closed for `d ≥ e`.
* `Singularity.Algebra.finite_integralClosure_reesAlgebra`: the integral closure of the Rees algebra in `A[t]` is finite over it when `A` is a domain of finite type over a field.
-/

open Polynomial

namespace Singularity.Algebra

variable {A : Type*} [CommRing A]

/-- The `A[It]`-submodule of the integral closure of `A[It]` in `A[t]` of the polynomials whose coefficient of degree `k` is integral over `I ^ k` for each `k`. -/
def integralClosurePowSubmodule (I : Ideal A) :
    Submodule (reesAlgebra I) (integralClosure (reesAlgebra I) A[X]) where
  carrier := {f | ∀ k, (f : A[X]).coeff k ∈ integralClosurePow I k}
  add_mem' {f g} hf hg k := by
    rw [Subalgebra.coe_add, coeff_add]
    exact add_mem (hf k) (hg k)
  zero_mem' k := by
    rw [ZeroMemClass.coe_zero, coeff_zero]
    exact zero_mem _
  smul_mem' s f hf k := by
    change ((s : A[X]) * (f : A[X])).coeff k ∈ _
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun x hx => ?_
    rw [← Finset.mem_antidiagonal.mp hx]
    exact mul_mem_integralClosurePow
      (pow_le_integralClosurePow I x.1 ((mem_reesAlgebra_iff I _).mp s.2 x.1)) (hf x.2)

/-- Membership in `integralClosurePowSubmodule I`: the coefficient of degree `k` is integral over `I ^ k` for each `k`. -/
theorem mem_integralClosurePowSubmodule {I : Ideal A}
    {f : integralClosure (reesAlgebra I) A[X]} :
    f ∈ integralClosurePowSubmodule I ↔ ∀ k, (f : A[X]).coeff k ∈ integralClosurePow I k :=
  Iff.rfl

/-- `I` times the integral closure of `I ^ n` lies in the integral closure of `I ^ (n + 1)`. -/
theorem integralClosurePow_one_mul_le (I : Ideal A) (n : ℕ) :
    I * integralClosurePow I n ≤ integralClosurePow I (n + 1) := by
  rw [add_comm]
  exact (Ideal.mul_mono_left (le_integralClosurePow_one I)).trans
    (integralClosurePow_mul_le I 1 n)

/-- **Bounded generation** (Volume 10, Proposition 6.2.9, Step 3 of the handbook). Let `I` be an ideal of a Noetherian ring `A`. If the integral closure of the Rees algebra `A[It]` in `A[t]` is a finite `A[It]`-module, then there is an `e ≥ 1` such that the integral closure of `I ^ (n + 1)` is `I` times the integral closure of `I ^ n` for every `n ≥ e`. -/
theorem exists_integralClosurePow_succ_eq [IsNoetherianRing A] (I : Ideal A)
    [Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I) A[X])] :
    ∃ e ≥ 1, ∀ n ≥ e, integralClosurePow I (n + 1) = I * integralClosurePow I n := by
  have : IsNoetherian (reesAlgebra I) (integralClosure (reesAlgebra I) A[X]) :=
    isNoetherian_of_isNoetherianRing_of_finite (reesAlgebra I)
      (integralClosure (reesAlgebra I) A[X])
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (integralClosurePowSubmodule I)
  obtain ⟨e, he⟩ : ∃ e, e = 1 + T.sup fun f => (f : A[X]).natDegree := ⟨_, rfl⟩
  have hmul : ∀ i j, I * integralClosurePow I i * integralClosurePow I j ≤
      I * integralClosurePow I (i + j) := fun i j => by
    rw [mul_assoc]
    exact Ideal.mul_mono_right (integralClosurePow_mul_le I i j)
  -- every element of the submodule has its high coefficients in `I` times a closure
  have key : ∀ f ∈ integralClosurePowSubmodule I, ∀ m, e ≤ m →
      (f : A[X]).coeff m ∈ I * integralClosurePow I (m - 1) := by
    intro f hf
    rw [← hT] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      intro m hm
      have hdeg : (x : A[X]).natDegree < m := by
        have : (x : A[X]).natDegree ≤ T.sup fun f => (f : A[X]).natDegree :=
          Finset.le_sup (f := fun f : integralClosure (reesAlgebra I) A[X] =>
            (f : A[X]).natDegree) hx
        omega
      rw [coeff_eq_zero_of_natDegree_lt hdeg]
      exact zero_mem _
    | zero =>
      intro m _
      rw [ZeroMemClass.coe_zero, coeff_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro m hm
      rw [Subalgebra.coe_add, coeff_add]
      exact add_mem (hx m hm) (hy m hm)
    | smul s x hxs hx =>
      intro m hm
      have hxM : x ∈ integralClosurePowSubmodule I := by
        rw [← hT]
        exact hxs
      change ((s : A[X]) * (x : A[X])).coeff m ∈ _
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun pq hpq => ?_
      have hpq' := Finset.mem_antidiagonal.mp hpq
      have hs := (mem_reesAlgebra_iff I _).mp s.2 pq.1
      by_cases hq : e ≤ pq.2
      · have hidx : pq.2 - 1 + pq.1 = m - 1 := by omega
        rw [mul_comm ((s : A[X]).coeff pq.1), ← hidx]
        exact hmul _ _ (Ideal.mul_mem_mul (hx pq.2 hq) (pow_le_integralClosurePow I _ hs))
      · have hidx : pq.1 - 1 + pq.2 = m - 1 := by omega
        have hp : pq.1 = pq.1 - 1 + 1 := by omega
        have hs2 : (s : A[X]).coeff pq.1 ∈ I * I ^ (pq.1 - 1) := by
          rw [← pow_succ', ← hp]
          exact hs
        have hs' : (s : A[X]).coeff pq.1 ∈ I * integralClosurePow I (pq.1 - 1) :=
          Ideal.mul_mono_right (pow_le_integralClosurePow I _) hs2
        rw [← hidx]
        exact hmul _ _ (Ideal.mul_mem_mul hs' (hxM pq.2))
  refine ⟨e, by omega, fun n hn => le_antisymm (fun a ha => ?_) (integralClosurePow_one_mul_le I n)⟩
  let f : integralClosure (reesAlgebra I) A[X] := ⟨monomial (n + 1) a, ha⟩
  have hf : f ∈ integralClosurePowSubmodule I := by
    intro k
    change (monomial (n + 1) a).coeff k ∈ _
    rw [coeff_monomial]
    split_ifs with hk
    · exact hk ▸ ha
    · exact zero_mem _
  have := key f hf (n + 1) (by omega)
  change (monomial (n + 1) a).coeff (n + 1) ∈ _ at this
  rwa [coeff_monomial_same, Nat.add_sub_cancel] at this

/-- Iterated bounded generation. If the integral closure of `I ^ (n + 1)` is `I` times that of `I ^ n` for every `n ≥ e`, then the integral closure of `I ^ (n + l)` is `I ^ l` times that of `I ^ n` for every `n ≥ e`. -/
theorem integralClosurePow_add_eq {I : Ideal A} {e : ℕ}
    (he : ∀ n ≥ e, integralClosurePow I (n + 1) = I * integralClosurePow I n) {n : ℕ}
    (hn : e ≤ n) (l : ℕ) : integralClosurePow I (n + l) = I ^ l * integralClosurePow I n := by
  induction l with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ l ih => rw [← Nat.add_assoc, he _ (by omega), ih, ← mul_assoc, pow_succ']

/-- If the integral closures of the powers of `I` are generated in degree at most `e` in the sense of `integralClosurePow_add_eq`, then for `d ≥ e` every power of the integral closure `L` of `I ^ d` is integrally closed: the integral closure of `L ^ k` is `L ^ k`. -/
theorem integralClosurePow_integralClosurePow_eq_pow {I : Ideal A} {e : ℕ}
    (he : ∀ n ≥ e, integralClosurePow I (n + 1) = I * integralClosurePow I n) {d : ℕ}
    (hd : e ≤ d) (k : ℕ) :
    integralClosurePow (integralClosurePow I d) k = integralClosurePow I d ^ k := by
  refine le_antisymm ?_ (pow_le_integralClosurePow _ k)
  cases k with
  | zero => simp [integralClosurePow_zero]
  | succ k =>
    refine (integralClosurePow_le_of_le le_rfl (k + 1)).trans ?_
    rw [Nat.mul_succ, Nat.add_comm, integralClosurePow_add_eq he hd, pow_mul, pow_succ]
    exact Ideal.mul_mono_left (Ideal.pow_right_mono (pow_le_integralClosurePow I d) k)

/-- Let `g ∈ I` and let `p` have degree at most `m`. Then `p * g ^ m` lies in the Rees algebra `A[It]`, since its coefficient of degree `i ≤ m` lies in `I ^ m ⊆ I ^ i`. -/
theorem mul_C_pow_mem_reesAlgebra {I : Ideal A} {g : A} (hg : g ∈ I) {p : A[X]} {m : ℕ}
    (hm : p.natDegree ≤ m) : p * C (g ^ m) ∈ reesAlgebra I := by
  rw [mem_reesAlgebra_iff]
  intro i
  rw [coeff_mul_C]
  by_cases hi : i ≤ m
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow hg m))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact zero_mem _

/-- Let `A` be a domain and `I ≠ 0` an ideal. The fraction field of `A[t]` is a fraction field of the Rees algebra `A[It]`. -/
theorem isFractionRing_reesAlgebra [IsDomain A] {I : Ideal A} (hI : I ≠ ⊥) :
    IsFractionRing (reesAlgebra I) (FractionRing A[X]) := by
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hinj : Function.Injective (algebraMap (reesAlgebra I) (FractionRing A[X])) := by
    rw [Subalgebra.algebraMap_eq, RingHom.coe_comp]
    exact (IsFractionRing.injective A[X] (FractionRing A[X])).comp Subtype.val_injective
  refine
    { map_units := fun y => ?_
      surj := fun z => ?_
      exists_of_eq := fun {x y} hxy => ⟨1, by rw [hinj hxy]⟩ }
  · refine IsUnit.mk0 _ fun h => ?_
    exact nonZeroDivisors.coe_ne_zero y (hinj (h.trans (map_zero _).symm))
  · obtain ⟨⟨p, q⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A[X]) z
    set m := max p.natDegree (q : A[X]).natDegree
    have hgm : (C (g ^ m) : A[X]) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hg0)
    have hq0 : (q : A[X]) * C (g ^ m) ≠ 0 :=
      mul_ne_zero (nonZeroDivisors.coe_ne_zero q) hgm
    let s : reesAlgebra I := ⟨p * C (g ^ m), mul_C_pow_mem_reesAlgebra hgI (le_max_left _ _)⟩
    let t : reesAlgebra I :=
      ⟨(q : A[X]) * C (g ^ m), mul_C_pow_mem_reesAlgebra hgI (le_max_right _ _)⟩
    have ht : t ∈ nonZeroDivisors (reesAlgebra I) :=
      mem_nonZeroDivisors_of_ne_zero fun h => hq0 (congrArg Subtype.val h)
    refine ⟨⟨s, ⟨t, ht⟩⟩, ?_⟩
    dsimp only at hz
    change z * algebraMap A[X] _ ((q : A[X]) * C (g ^ m)) =
      algebraMap A[X] _ (p * C (g ^ m))
    rw [map_mul, map_mul, ← mul_assoc, hz]

/-- Let `A` be a domain that is finitely generated over a field `k` and let `I ≠ 0` be an ideal of `A`. Then the integral closure of the Rees algebra `A[It]` in `A[t]` is a finite `A[It]`-module (Volume 10, Proposition 6.2.9, Step 3 of the handbook). -/
theorem finite_integralClosure_reesAlgebra (k : Type*) [Field k] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {I : Ideal A} (hI : I ≠ ⊥) :
    Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I) A[X]) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType k (reesAlgebra I) := Algebra.FiniteType.trans (S := A)
    inferInstance inferInstance
  have : IsNoetherianRing (reesAlgebra I) := Algebra.FiniteType.isNoetherianRing k _
  have : IsFractionRing (reesAlgebra I) (FractionRing A[X]) := isFractionRing_reesAlgebra hI
  have : Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I) (FractionRing A[X])) :=
    have := finite_integralClosure k (reesAlgebra I)
    finite_integralClosure_of_algEquiv
      (IsLocalization.algEquiv (nonZeroDivisors (reesAlgebra I)) (FractionRing (reesAlgebra I))
        (FractionRing A[X]))
  have : IsNoetherian (reesAlgebra I) (integralClosure (reesAlgebra I) (FractionRing A[X])) :=
    isNoetherian_of_isNoetherianRing_of_finite (reesAlgebra I)
      (integralClosure (reesAlgebra I) (FractionRing A[X]))
  let φ := (IsScalarTower.toAlgHom (reesAlgebra I) A[X] (FractionRing A[X])).mapIntegralClosure
  refine Module.Finite.of_injective φ.toLinearMap fun x y hxy => ?_
  apply Subtype.ext
  apply IsFractionRing.injective A[X] (FractionRing A[X])
  exact congrArg Subtype.val hxy

end Singularity.Algebra
