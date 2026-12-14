/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Exchange

/-!
# The closure is algebraically closed and transitive

This file is a step to Target T5 of the milestone S13 (issue #678). It proves Lemma 9.8.2, part 1, of the handbook (Volume 9) in the form `Singularity.T5Exchange.ClosureAbsorption`: if `c ∈ cl(B)`, then `cl(B(c)) = cl(B)`. So the theorems of `Singularity.T5Exchange` that take `ClosureAbsorption` as a hypothesis hold without it.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The words

Let `Ω` be an algebraically closed field with a valuation ring `W`, and let `B` be an intermediate field of `Ω/k`. The closure `cl(B)` is the set of the elements `y ∈ Ω` such that the distance of `y` from `B^ac` is infinite (`Singularity.T5Exchange.MemClosure`). Here `B^ac` is the algebraic closure of `B` in `Ω`. The set `cl(B)` is the set of the limits of elements of `B^ac` (`memClosure_iff_mem_limits`), so it is an intermediate field (`closureField`).

## The proof

The proof does not use the completeness of a big field, and it does not use the rank. Let `b` be algebraic over `cl(B)`, with the monic minimal polynomial `f = X^n + c_{n-1} X^{n-1} + ... + c_0`. Let `γ ≠ 0` be a value. Each `c_i` is a limit of elements of `B^ac`, so there is a monic polynomial `g = X^n + a_{n-1} X^{n-1} + ... + a_0` with `a_i ∈ B^ac` such that `v(g(b)) = v(g(b) - f(b)) < γ^n`. The field `B^ac` is algebraically closed, so `g = (X - β_1) ⋯ (X - β_n)` with `β_j ∈ B^ac`. Then `v(b - β_1) ⋯ v(b - β_n) < γ^n`, so `v(b - β_j) < γ` for some `j`. So `b ∈ cl(B)`.

## Main results

* `memClosure_iff_mem_limits`: `cl(B)` is the set of the limits of elements of `B^ac`.
* `closureField`, `mem_closureField_iff` and `le_closureField`: `cl(B)` is an intermediate field that contains `B`.
* `memClosure_of_isAlgebraic_closureField`: `cl(B)` is algebraically closed in `Ω` (Lemma 9.8.2, part 1, first claim, in the form for `Ω`).
* `memClosure_of_forall_memClosure`: if each element of `E` lies in `cl(B)`, then `cl(E) ⊆ cl(B)` (Lemma 9.8.2, part 1, second claim).
* `memClosure_of_not_hasFiniteDistance_closureField`: `cl(B)` is closed in `Ω`.
* `closureAbsorption`: the statement `Singularity.T5Exchange.ClosureAbsorption` holds.
* `memClosure_of_hasExchange`, `false_of_hasExchange_of_termination`, `classOTauOneEmpty_of_exchangeOnClassO`, `exchangeOnClassO_iff_classOTauOneEmpty`, `propertyMSecondLevel_of_exchangeOnClassO` and `propertyMSecondLevel_of_exchangeOnClassO'`: the theorems of `Singularity.T5Exchange` without the hypothesis `ClosureAbsorption`.

## What is not proved

* The completeness of `cl(B)` in a complete big field is not in this file. The field `Ω` of `Singularity.T5Exchange` need not be complete, and the proofs of Target T5 in Lean use only the closedness of `cl(B)` in `Ω`.
* The statement "(EX) on the class (O) with `τ(F) = 1`" (`Singularity.T5Exchange.ExchangeOnClassO`), the termination (TERM) on the fields of (O) with `τ(F) = 1` (`Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`) and "(O2) is empty" stay open. The full (TERM) is false at `τ = 1` (handbook Theorem 9.71.8).

## References

* The handbook, Volume 9: Definition 9.8.1 and Lemma 9.8.2.
* [BGR] S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean analysis*, Proposition 3.4.1/3.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ClosureAbsorption

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO T1CompleteCase

universe u

section Closure

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {B : IntermediateField k Ω}

/-- **The closure is the set of the limits of `B^ac`** (Volume 9, Lemma 9.8.2, part 3, of the handbook). The element `y` lies in `cl(B)` if and only if for each value `γ ≠ 0` there is `a ∈ B^ac` with `v(y - a) < γ`. -/
theorem memClosure_iff_mem_limits {y : Ω} :
    MemClosure W B y ↔ y ∈ limits W.valuation (algebraicClosure B Ω) := by
  rw [mem_limits_iff]
  constructor
  · intro h γ hγ
    obtain ⟨e, rfl⟩ := W.valuation_surjective γ
    by_contra hne
    refine h ⟨e, (W.valuation.ne_zero_iff).1 hγ, fun a ha => not_lt.1 fun hlt => hne ?_⟩
    exact ⟨a, mem_algebraicClosure_iff.2 ha, hlt⟩
  · rintro h ⟨e, he, hle⟩
    obtain ⟨c, hc, hlt⟩ := h _ ((W.valuation.ne_zero_iff).2 he)
    exact not_le.2 hlt (hle c (mem_algebraicClosure_iff.1 hc))

variable (W B) in
/-- **The closure `cl(B)` as an intermediate field** (Volume 9, Definition 9.8.1 of the handbook). It is the field of the limits of elements of `B^ac`. -/
noncomputable def closureField : IntermediateField k Ω :=
  (limits W.valuation (algebraicClosure B Ω)).restrictScalars k

theorem mem_closureField_iff {y : Ω} : y ∈ closureField W B ↔ MemClosure W B y := by
  rw [closureField, mem_restrictScalars, memClosure_iff_mem_limits]

/-- The field `B` lies in `cl(B)`. -/
theorem le_closureField : B ≤ closureField W B := fun y hy =>
  (mem_restrictScalars k).2 (le_limits _ _
    (mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨y, hy⟩ : B))))

variable [IsAlgClosed Ω]

/-- **The closure is algebraically closed** (Volume 9, Lemma 9.8.2, part 1, of the handbook, in the form for `Ω`). If `b` is algebraic over `cl(B)`, then `b ∈ cl(B)`.

Let `f` be the minimal polynomial of `b` over `cl(B)`, of degree `n`, and let `γ ≠ 0`. We move each coefficient of `f` below `X^n` to an element of `B^ac` near it, and we get a monic polynomial `g` over `B^ac` with `v(g(b)) < γ^n`. Since `B^ac` is algebraically closed, `g(b)` is the product of the `b - β` for the roots `β ∈ B^ac` of `g`, so `v(b - β) < γ` for a root `β`. -/
theorem memClosure_of_isAlgebraic_closureField {b : Ω} (hb : IsAlgebraic (closureField W B) b) :
    MemClosure W B b := by
  classical
  set A := algebraicClosure B Ω with hA
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed B
  set v := W.valuation with hv
  set f := minpoly (closureField W B) b with hfdef
  have hf : f.Monic := minpoly.monic hb.isIntegral
  have hfb : aeval b f = 0 := minpoly.aeval _ _
  set n := f.natDegree with hn
  have hcoef : ∀ i, (f.coeff i : Ω) ∈ limits v A := fun i =>
    (mem_restrictScalars k).1 (f.coeff i).2
  rw [memClosure_iff_mem_limits, mem_limits_iff]
  intro γ hγ
  set M := max 1 (v b) with hMdef
  have hM : M ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 (v b))).ne'
  have hMn : M ^ n ≠ 0 := pow_ne_zero _ hM
  have hγn : γ ^ n ≠ 0 := pow_ne_zero _ hγ
  have hε : γ ^ n / M ^ n ≠ 0 := div_ne_zero hγn hMn
  have hap : ∀ i, ∃ a ∈ A, v ((f.coeff i : Ω) - a) < γ ^ n / M ^ n := fun i =>
    mem_limits_iff.1 (hcoef i) _ hε
  choose a ha hlt using hap
  -- the polynomial `g` over `B^ac`
  set p : A[X] := ∑ i ∈ Finset.range n, C (⟨a i, ha i⟩ : A) * X ^ i with hpdef
  have hpdeg : p.degree < n := by
    have hmem : p ∈ degreeLT A n := Submodule.sum_mem _ fun i hi => mem_degreeLT.2
      ((degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi))
    exact mem_degreeLT.1 hmem
  set g : A[X] := X ^ n + p with hgdef
  have hg : g.Monic := monic_X_pow_add hpdeg
  have hgdeg : g.natDegree = n := by
    rw [hgdef, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  -- `v(g(b)) < γ^n`
  have hgb : aeval b g = ∑ i ∈ Finset.range n, (a i - (f.coeff i : Ω)) * b ^ i := by
    have h1 : aeval b g = b ^ n + ∑ i ∈ Finset.range n, a i * b ^ i := by
      simp [hgdef, hpdef, map_sum]
    have h2 : b ^ n + ∑ i ∈ Finset.range n, (f.coeff i : Ω) * b ^ i = 0 := by
      rw [hf.as_sum] at hfb
      simpa [map_sum] using hfb
    rw [h1]
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination h2
  have hsmall : v (aeval b g) < γ ^ n := by
    rw [hgb]
    refine Valuation.map_sum_lt _ hγn fun i hi => ?_
    have hi' : i ≤ n := (Finset.mem_range.1 hi).le
    have hbi : v b ^ i ≤ M ^ n :=
      (pow_le_pow_left' (le_max_right 1 (v b)) i).trans
        (pow_le_pow_right' (le_max_left 1 (v b)) hi')
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    calc v ((f.coeff i : Ω) - a i) * v b ^ i ≤ v ((f.coeff i : Ω) - a i) * M ^ n := by
          gcongr
      _ < γ ^ n / M ^ n * M ^ n := by
          gcongr
          · exact zero_lt_iff.2 hMn
          · exact hlt i
      _ = γ ^ n := div_mul_cancel₀ _ hMn
  -- the roots of `g`
  have hsplit : (g.roots.map fun β => X - C β).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg IsAlgClosed.card_roots_eq_natDegree
  have hprod : aeval b g = (g.roots.map fun β : A => b - (β : Ω)).prod := by
    conv_lhs => rw [← hsplit]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp
  have hvprod : v (aeval b g) = (g.roots.map fun β : A => v (b - (β : Ω))).prod := by
    rw [hprod, map_multiset_prod, Multiset.map_map]
    rfl
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ g.roots, v (b - (β : Ω)) < γ := by
    by_contra hall
    have hle : ∀ x ∈ g.roots.map (fun β : A => v (b - (β : Ω))), γ ≤ x := by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact not_lt.1 fun h => hall ⟨β, hβ, h⟩
    have hpow := Multiset.pow_card_le_prod hle
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hgdeg, ← hvprod] at hpow
    exact not_le.2 hsmall hpow
  exact ⟨β, β.2, hβ⟩

/-- **Elements algebraic over the closure lie in the closure.** If each element of `E` lies in `cl(B)` and `b` is algebraic over `E`, then `b ∈ cl(B)`. -/
theorem memClosure_of_isAlgebraic {E : IntermediateField k Ω} (hE : ∀ y ∈ E, MemClosure W B y)
    {b : Ω} (hb : IsAlgebraic E b) : MemClosure W B b :=
  memClosure_of_isAlgebraic_closureField
    (T1Perturbation.isAlgebraic_of_le (fun y hy => mem_closureField_iff.2 (hE y hy)) hb)

/-- **The transitivity of the closure** (Volume 9, Lemma 9.8.2, part 1, of the handbook). If each element of `E` lies in `cl(B)`, then `cl(E) ⊆ cl(B)`. -/
theorem memClosure_of_forall_memClosure {E : IntermediateField k Ω}
    (hE : ∀ y ∈ E, MemClosure W B y) {z : Ω} (hz : MemClosure W E z) : MemClosure W B z := by
  rw [memClosure_iff_mem_limits, mem_limits_iff] at hz ⊢
  intro γ hγ
  obtain ⟨c, hc, hlt⟩ := hz γ hγ
  have hcB : MemClosure W B c := memClosure_of_isAlgebraic hE (mem_algebraicClosure_iff.1 hc)
  obtain ⟨a, ha, hlt'⟩ := mem_limits_iff.1 (memClosure_iff_mem_limits.1 hcB) γ hγ
  refine ⟨a, ha, ?_⟩
  rw [show z - a = (z - c) + (c - a) by ring]
  exact Valuation.map_add_lt _ hlt hlt'

/-- **The closure is closed** (Volume 9, Lemma 9.8.2, part 1, of the handbook, in the form for `Ω`). A limit of elements of `cl(B)` lies in `cl(B)`. -/
theorem memClosure_of_not_hasFiniteDistance_closureField {z : Ω}
    (hz : ¬ HasFiniteDistance W (closureField W B) z) : MemClosure W B z := by
  refine memClosure_of_forall_memClosure (E := closureField W B)
    (fun _ hy => mem_closureField_iff.1 hy) fun ⟨e, he, hle⟩ => hz ⟨e, he, fun c hc => ?_⟩
  exact hle c (isAlgebraic_algebraMap (⟨c, hc⟩ : closureField W B))

/-- **Lemma 9.8.2, part 1, of the handbook, for one element.** If `c ∈ cl(B)` and `z ∈ cl(B(c))`, then `z ∈ cl(B)`. -/
theorem memClosure_of_memClosure_sup {c z : Ω} (hc : MemClosure W B c)
    (hz : MemClosure W (B ⊔ adjoin k {c}) z) : MemClosure W B z :=
  memClosure_of_forall_memClosure (fun _ hy => mem_closureField_iff.1
    (sup_le le_closureField (adjoin_simple_le_iff.2 (mem_closureField_iff.2 hc)) hy)) hz

end Closure

/-- **The statement `ClosureAbsorption` holds** (Volume 9, Lemma 9.8.2, part 1, of the handbook). The hypothesis on the rank in `Singularity.T5Exchange.ClosureAbsorption` is not used. -/
theorem closureAbsorption : ClosureAbsorption.{u} := fun _ _ _ _ _ _ _ _ _ _ _ hc hz =>
  memClosure_of_memClosure_sup hc hz

/-! ### The theorems of `T5Exchange` without the hypothesis `ClosureAbsorption` -/

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The closure `cl(t₁')` contains `N₂`** (`Singularity.T5Exchange.memClosure_of_hasExchange` without the hypothesis `ClosureAbsorption`). -/
theorem memClosure_of_hasExchange (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hEX : HasExchange k W x) {c : F} (hc : IsInClosure k F W (T5Assembly.baseIn k Ω x c)) {t : Ω}
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hnc : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x)))) z :=
  T5Exchange.memClosure_of_hasExchange hW hV hEX closureAbsorption hc ht hnc hz

variable [IsAlgClosed k] [CharP k p]

/-- **Box G8, part 2, at a field** (`Singularity.T5Exchange.false_of_hasExchange_of_termination` without the hypothesis `ClosureAbsorption`). -/
theorem false_of_hasExchange_of_termination (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂) (hEX : HasExchange k W x)
    {t₁' t₂' : Ω}
    (ht₁ : t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (ht₂ : t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hN : IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    (hg : IsGoodOver W
      (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) t₂') :
    False :=
  T5Exchange.false_of_hasExchange_of_termination hp hW hk hV hO hτ hEX closureAbsorption ht₁ ht₂
    hN hg

end Field

section Reduction

variable {p : ℕ}

/-- **Box G8, part 2** (`Singularity.T5Exchange.classOTauOneEmpty_of_exchangeOnClassO` without the hypothesis `ClosureAbsorption`). The exchange on the fields of (O) with `τ(F) = 1` and the termination (TERM) on these fields give that no field of (O) has `τ(F) = 1`. -/
theorem classOTauOneEmpty_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) : ClassOTauOneEmpty.{u} p :=
  T5Exchange.classOTauOneEmpty_of_exchangeOnClassO hEX hT closureAbsorption

/-- **The exchange is the goal on `τ(F) = 1`** (`Singularity.T5Exchange.exchangeOnClassO_iff_classOTauOneEmpty` without the hypothesis `ClosureAbsorption`). Under the termination (TERM) on the fields of (O) with `τ(F) = 1`, the exchange on these fields holds if and only if no field of (O) has `τ(F) = 1`. -/
theorem exchangeOnClassO_iff_classOTauOneEmpty (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ExchangeOnClassO.{u} p ↔ ClassOTauOneEmpty.{u} p :=
  T5Exchange.exchangeOnClassO_iff_classOTauOneEmpty hT closureAbsorption

/-- **Part T5-R from the exchange** (`Singularity.T5Exchange.propertyMSecondLevel_of_exchangeOnClassO` without the hypothesis `ClosureAbsorption`). The exchange on the fields of (O) with `τ(F) = 1`, the termination (TERM) on these fields and "(O2) is empty" give Part T5-R. -/
theorem propertyMSecondLevel_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (h2 : ClassOTwoEmpty.{u} p) :
    PropertyMSecondLevel.{u} p :=
  T5Exchange.propertyMSecondLevel_of_exchangeOnClassO hEX hT closureAbsorption h2

/-- **Part T5-R from the exchange, with the termination HR4** (`Singularity.T5Exchange.propertyMSecondLevel_of_exchangeOnClassO'` without the hypothesis `ClosureAbsorption`).

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `propertyMSecondLevel_of_exchangeOnClassO`. -/
theorem propertyMSecondLevel_of_exchangeOnClassO' (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTermination.{u} p) (h2 : ClassOTwoEmpty.{u} p) :
    PropertyMSecondLevel.{u} p :=
  T5Exchange.propertyMSecondLevel_of_exchangeOnClassO' hEX hT closureAbsorption h2

end Reduction

end T5ClosureAbsorption

end Singularity
