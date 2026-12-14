/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisDifferentials
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The logarithmic module of a derivation and a good ring

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box C1 of the plan for (UP_m) when the value group is not finitely generated. The plan follows the conditional Theorem A11.1 of the research notes. Its links L6, L7 and L8 are the shortest new piece. This file proves them in an abstract form, with no valuation and no completion.

Let `k ⊆ K` be fields, let `R` be a `k`-subalgebra of `K`, and let `D` be a `k`-derivation of `K`. For a family `x` in `K` and an element `t` of `K`, the module `J_R(D)` of Definition 6.7.2 is the `R`-submodule of `K` spanned by `D t` and the quotients `D (x j) / x j`. For a family `ρ` of units of `K`, the module `Λ_D` is the `R`-submodule spanned by the quotients `D (ρ l) / ρ l`.

## Main results

* `logModule`, `logLambda`: the modules `J_R(D)` and `Λ_D`.
* `logDer_mem_of_mem_closure`: for a Laurent monomial `u` in `ρ`, the quotient `D u / u` is in `Λ_D`.
* `apply_mem_span_of_le_jacobson`: Lemma 6.7.3, part 2, in the form of Nakayama's lemma. If the ideal of `R` spanned by a set `Y` is in the Jacobson radical, each element of `R` is a constant of `k` modulo this ideal, and the `R`-span of `D(R)` is finitely generated, then `D(R)` is in the `R`-span of the `D y` for `y ∈ Y`.
* `apply_mem_logModule`: so `D(R) ⊆ J_R(D)` when the ideal spanned by `t` and the `x j` is in the Jacobson radical.
* `logModule_smul`, `logLambda_smul`: `J_R(f D) = f J_R(D)` and `Λ_{f D} = f Λ_D` (Lemma 6.7.3, part 4).
* `exists_span_range_eq_span_singleton`: in a local ring, if the span of a finite family is principal, then one member of the family spans it (Lemma 6.7.3, part 5).
* `logModule_eq_span_sup_logLambda`: Lemma A9.6. If each `x j` is a Laurent monomial in `ρ`, and each `ρ l` is a Laurent monomial in `x` times a unit of `R`, then `J_R(D) = R D(t) + Λ_D`.
* `apply_mem_logLambda_of_mem_span`, `logModule_eq_logLambda`: Lemma A11.4. If `t` is a constant plus a `k`-combination of Laurent monomials in `ρ` that lie in `R`, then `D t ∈ Λ_D`, and so `J_R(D) = Λ_D`.
* `logLambda_ne_bot`: Lemma A11.5. If `ρ` contains the entries `X j` and `T - c` with `c ∈ k(X)`, and `T` and the `X j` form a `p`-basis of `K` over `k`, then `Λ_D ≠ 0` for each `D ≠ 0`.
* `logModule_inv_smul_eq`: link L8. If `J_R(D) = R g` with `g ≠ 0`, then `J_R(g⁻¹ D) = R`.
* `span_range_eq_span_singleton_of_total`: if a finite family is totally ordered by divisibility over `R`, then its span is principal. This is the abstract part of link L5, part 3.

## The proof

The quotient `u ↦ D u / u` is a homomorphism from the units of `K` to the additive group of `K` (`logDer`). So the set of units `u` with `D u / u ∈ Λ_D` is a subgroup, and it contains the Laurent monomials in `ρ`. If such a `u` lies in `R`, then `D u = u (D u / u)` is in `Λ_D`. A derivation over `k` kills the constants, so this gives Lemma A11.4.

For Lemma 6.7.3, part 2, let `S` be the `R`-span of `D(R)` and `N` the `R`-span of the `D y`. Write `f = c + g` with `c ∈ k` and `g` in the ideal `I` spanned by `Y`. The Leibniz rule gives `D g ∈ N + I S` by induction on `g`. So `S ≤ N + I S`, and Nakayama's lemma gives `S ≤ N`. The handbook proves part 2 with a regular system of parameters; this proof needs only that `S` is finitely generated, which holds for a localization of a finitely generated `k`-algebra.

Lemma A9.6 uses part 2 for the units of `R`: if `v` and `v⁻¹` are in `R`, then `D v / v = v⁻¹ D v ∈ J_R(D)`. For Lemma A11.5, the derivations that kill the `X j` kill the field `k(X)`, so they kill `c` and then `T`. A derivation that kills a `p`-basis is `0` (`Singularity.Algebra.derivation_ext_pBasis`).

## The scope of the result

* The statements are abstract. The toric chart of Proposition 7.5.27, its parameters `(x, t)`, the list `ρ = (X, Q_1, ..., Q_i)` and the expression of `t` from the data (D1) are not in Lean. Box C7 of the plan must prove that the chart satisfies the hypotheses of `logModule_eq_logLambda` and `logLambda_ne_bot`.
* Part 3 of link L5 (the quotients are monomials in `x` times units, totally ordered by divisibility, in the chart adapted to `D'`) is not proved here. Only its abstract consequence `span_range_eq_span_singleton_of_total` is.
* Theorem 6.7.4 and Theorem A11.1 are not proved here.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7 (Definition 6.7.2 and Lemma 6.7.3, parts 2, 4 and 5). Chapter 7 has no restatement of Section 6.7. Section 7.5 (Definition 7.5.15, Proposition 7.5.27 and Lemma 7.5.28) gives the chart where the results apply.
* The research notes on Target T3, A11 (Lemma A11.4, Lemma A11.5, links L5 to L8) and A9 (Lemma A9.6).
-/

namespace Singularity

namespace T3LogDerivationModule

open Submodule

open scoped Pointwise

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

section Defs

variable (R : Subalgebra k K) (D : Derivation k K K)

/-- The generators of `J_R(D)`: `D t` at `none` and `D (x j) / x j` at `some j`. -/
def logGen {ι : Type*} (x : ι → K) (t : K) : Option ι → K :=
  fun o => o.elim (D t) fun j => D (x j) / x j

/-- The module `J_R(D)` of Definition 6.7.2 of Volume 9: the `R`-submodule of `K` spanned by `D t` and the quotients `D (x j) / x j`. -/
def logModule {ι : Type*} (x : ι → K) (t : K) : Submodule R K :=
  span R (Set.range (logGen D x t))

/-- The module `Λ_D`: the `R`-submodule of `K` spanned by the quotients `D (ρ l) / ρ l`. -/
def logLambda {κ : Type*} (ρ : κ → Kˣ) : Submodule R K :=
  span R (Set.range fun l => D (ρ l) / (ρ l : K))

end Defs

section LogDer

variable (D : Derivation k K K)

/-- The logarithmic derivative `u ↦ D u / u`, as a homomorphism from the units of `K` to the additive group of `K`. -/
def logDer : Kˣ →* Multiplicative K where
  toFun u := Multiplicative.ofAdd (D u / (u : K))
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    have hu := u.ne_zero
    have hv := v.ne_zero
    rw [Units.val_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

@[simp]
theorem toAdd_logDer (u : Kˣ) : (logDer D u).toAdd = D u / (u : K) := rfl

/-- If the quotients `D (ρ l) / ρ l` are in an additive subgroup `N`, then `D u / u ∈ N` for each Laurent monomial `u` in `ρ`, that is, for each `u` in the subgroup spanned by the `ρ l`. -/
theorem logDer_mem_of_mem_closure {κ : Type*} (ρ : κ → Kˣ) (N : AddSubgroup K)
    (hN : ∀ l, D (ρ l) / (ρ l : K) ∈ N) {u : Kˣ} (hu : u ∈ Subgroup.closure (Set.range ρ)) :
    D u / (u : K) ∈ N := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨l, rfl⟩ := hu
    exact hN l
  | one => simp
  | mul u v _ _ hu hv =>
    rw [← toAdd_logDer, map_mul, toAdd_mul]
    exact N.add_mem hu hv
  | inv u _ hu =>
    rw [← toAdd_logDer, map_inv, toAdd_inv]
    exact N.neg_mem hu

end LogDer

variable (R : Subalgebra k K) (D : Derivation k K K)

/-- For a Laurent monomial `u` in `ρ`, the quotient `D u / u` is in `Λ_D`. -/
theorem logDer_mem_logLambda {κ : Type*} (ρ : κ → Kˣ) {u : Kˣ}
    (hu : u ∈ Subgroup.closure (Set.range ρ)) : D u / (u : K) ∈ logLambda R D ρ :=
  logDer_mem_of_mem_closure D ρ (logLambda R D ρ).toAddSubgroup
    (fun l => subset_span ⟨l, rfl⟩) hu

/-- For a Laurent monomial `u` in `ρ` that lies in `R`, the element `D u` is in `Λ_D`. -/
theorem apply_mem_logLambda {κ : Type*} (ρ : κ → Kˣ) {u : Kˣ}
    (hu : u ∈ Subgroup.closure (Set.range ρ)) (huR : (u : K) ∈ R) :
    D u ∈ logLambda R D ρ := by
  have h := (logLambda R D ρ).smul_mem ⟨u, huR⟩ (logDer_mem_logLambda R D ρ hu)
  have e : (⟨u, huR⟩ : R) • (D u / (u : K)) = D u := by
    have := u.ne_zero
    change (u : K) * (D u / (u : K)) = D u
    field_simp
  rwa [e] at h

/-- `Λ_D = 0` if and only if `D` kills each `ρ l`. -/
theorem logLambda_eq_bot_iff {κ : Type*} (ρ : κ → Kˣ) :
    logLambda R D ρ = ⊥ ↔ ∀ l, D (ρ l) = 0 := by
  rw [logLambda, span_eq_bot]
  constructor
  · intro h l
    have := h _ ⟨l, rfl⟩
    rwa [div_eq_zero_iff, or_iff_left (ρ l).ne_zero] at this
  · rintro h _ ⟨l, rfl⟩
    show D (ρ l : K) / (ρ l : K) = 0
    rw [h l, zero_div]

/-! ### Lemma 6.7.3, part 2 -/

/-- **Lemma 6.7.3, part 2, in the form of Nakayama's lemma.** Let `Y` be a set of elements of `R`. Assume that the ideal `I` spanned by `Y` is in the Jacobson radical of `R`, that each element of `R` is a constant of `k` modulo `I`, and that the `R`-span of `D(R)` is finitely generated. Then each `D f` with `f ∈ R` is in the `R`-span of the `D y` for `y ∈ Y`. -/
theorem apply_mem_span_of_le_jacobson (Y : Set R) (hY : Ideal.span Y ≤ Ideal.jacobson ⊥)
    (hres : ∀ f : R, ∃ c : k, f - algebraMap k R c ∈ Ideal.span Y)
    (hfg : (span R (Set.range fun f : R => D f)).FG) (f : R) :
    D f ∈ span R ((fun y : R => D y) '' Y) := by
  set S := span R (Set.range fun f : R => D f)
  set N := span R ((fun y : R => D y) '' Y)
  have hmem : ∀ g ∈ Ideal.span Y, D g ∈ N ⊔ Ideal.span Y • S := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy => exact mem_sup_left (subset_span ⟨y, hy, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [Subalgebra.coe_add, D.map_add]
      exact add_mem ha hb
    | smul a g hg h =>
      rw [smul_eq_mul, Subalgebra.coe_mul, D.leibniz]
      refine add_mem ((N ⊔ Ideal.span Y • S).smul_mem a h) (mem_sup_right ?_)
      exact smul_mem_smul hg (subset_span ⟨a, rfl⟩)
  have hS : S ≤ N ⊔ Ideal.span Y • S := by
    rw [span_le]
    rintro _ ⟨f, rfl⟩
    obtain ⟨c, hc⟩ := hres f
    have := hmem _ hc
    rwa [Subalgebra.coe_sub, D.map_sub, Subalgebra.coe_algebraMap, D.map_algebraMap,
      sub_zero] at this
  exact le_of_le_smul_of_le_jacobson_bot hfg hY hS (subset_span ⟨f, rfl⟩)

/-- **Lemma 6.7.3, part 2.** If the ideal of `R` spanned by `t` and the `x j` is in the Jacobson radical (for example, if `R` is local and these elements span its maximal ideal), each element of `R` is a constant modulo this ideal, and the `R`-span of `D(R)` is finitely generated, then `D(R) ⊆ J_R(D)`. -/
theorem apply_mem_logModule {ι : Type*} (x : ι → R) (hx : ∀ j, (x j : K) ≠ 0) (t : R)
    (hY : Ideal.span (insert t (Set.range x)) ≤ Ideal.jacobson ⊥)
    (hres : ∀ f : R, ∃ c : k, f - algebraMap k R c ∈ Ideal.span (insert t (Set.range x)))
    (hfg : (span R (Set.range fun f : R => D f)).FG) (f : R) :
    D f ∈ logModule R D (fun j => (x j : K)) t := by
  refine span_le.mpr ?_ (apply_mem_span_of_le_jacobson R D _ hY hres hfg f)
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | ⟨j, rfl⟩
  · exact subset_span ⟨none, rfl⟩
  · have h := (logModule R D (fun j => (x j : K)) t).smul_mem (x j)
      (subset_span ⟨some j, rfl⟩)
    have e : x j • logGen D (fun j => (x j : K)) t (some j) = D (x j) := by
      have := hx j
      change (x j : K) * (D (x j) / (x j : K)) = D (x j)
      field_simp
    rwa [e] at h

/-! ### Lemma 6.7.3, parts 4 and 5 -/

theorem logGen_smul {ι : Type*} (f : K) (x : ι → K) (t : K) :
    logGen (f • D) x t = f • logGen D x t := by
  funext o
  cases o with
  | none => simp [logGen]
  | some j => simp [logGen, mul_div_assoc]

/-- **Lemma 6.7.3, part 4.** `J_R(f D) = f J_R(D)`. -/
theorem logModule_smul {ι : Type*} (f : K) (x : ι → K) (t : K) :
    logModule R (f • D) x t = f • logModule R D x t := by
  rw [logModule, logModule, logGen_smul, ← span_smul,
    show f • logGen D x t = fun o => f • logGen D x t o from rfl, Set.range_smul]

/-- `Λ_{f D} = f Λ_D`. -/
theorem logLambda_smul {κ : Type*} (f : K) (ρ : κ → Kˣ) :
    logLambda R (f • D) ρ = f • logLambda R D ρ := by
  rw [logLambda, logLambda, ← span_smul]
  congr 1
  ext v
  simp [Set.mem_smul_set, mul_div_assoc]

/-- **Lemma 6.7.3, part 5.** In a local ring, if the span of a finite nonempty family in `K` is principal, then one member of the family spans it. -/
theorem exists_span_range_eq_span_singleton [IsLocalRing R] {ι : Type*} [Finite ι] [Nonempty ι]
    (v : ι → K) {g : K} (hg : span R (Set.range v) = span R {g}) :
    ∃ i, span R (Set.range v) = span R {v i} := by
  classical
  have := Fintype.ofFinite ι
  have hv : ∀ i, ∃ a : R, a • g = v i := fun i =>
    mem_span_singleton.mp (hg ▸ subset_span ⟨i, rfl⟩)
  choose a ha using hv
  by_cases hg0 : g = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, ?_⟩
    rw [hg, ← ha i, hg0, smul_zero]
  have hgm : g ∈ span R (Set.range v) := by
    rw [hg]
    exact mem_span_singleton_self g
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun R).mp hgm
  have hsum : ∑ i, c i * a i = 1 := by
    have h1 : (∑ i, c i * a i) • g = g := by
      calc (∑ i, c i * a i) • g = ∑ i, c i • v i := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul, ha]
        _ = g := hc
    have h2 : ((∑ i, c i * a i : R) : K) * g = 1 * g := by
      rw [one_mul]
      exact h1
    exact Subtype.ext (by simpa using mul_right_cancel₀ hg0 h2)
  have hunit : ∃ i, IsUnit (c i * a i) := by
    by_contra h
    rw [not_exists] at h
    have hm : ∑ i, c i * a i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => (IsLocalRing.mem_maximalIdeal _).mpr (h i)
    rw [hsum] at hm
    exact (IsLocalRing.mem_maximalIdeal _).mp hm isUnit_one
  obtain ⟨i, hi⟩ := hunit
  refine ⟨i, ?_⟩
  rw [hg, ← ha i, span_singleton_smul_eq (isUnit_of_mul_isUnit_right hi)]

/-- If a finite family in `K` is totally ordered by divisibility over `R`, then its span is spanned by one member. This is the abstract part of link L5, part 3, of the notes. -/
theorem span_range_eq_span_singleton_of_total {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → K)
    (hv : ∀ i j, v i ∈ span R {v j} ∨ v j ∈ span R {v i}) :
    ∃ i, span R (Set.range v) = span R {v i} := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, s.Nonempty → ∃ j ∈ s, ∀ i ∈ s, v i ∈ span R {v j} := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · refine ⟨a, Finset.mem_insert_self a ∅, fun i hi => ?_⟩
        have hia : i = a := by simpa using hi
        rw [hia]
        exact mem_span_singleton_self _
      obtain ⟨j, hj, hjs⟩ := ih hne
      rcases hv a j with h | h
      · refine ⟨j, Finset.mem_insert_of_mem hj, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h
        · exact hjs i hi
      · refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact mem_span_singleton_self _
        · exact span_le.mpr (Set.singleton_subset_iff.mpr h) (hjs i hi)
  obtain ⟨j, -, hj⟩ := key Finset.univ Finset.univ_nonempty
  refine ⟨j, le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
  · rintro _ ⟨i, rfl⟩
    exact hj i (Finset.mem_univ i)
  · exact Set.singleton_subset_iff.mpr (subset_span ⟨j, rfl⟩)

/-! ### Lemma A9.6 and Lemma A11.4 -/

/-- **Lemma A9.6.** Let `x` be a family of units of `K` and `t ∈ K`. Assume that `D(R) ⊆ J_R(D)`, that (i) each `x j` is a Laurent monomial in `ρ`, and that (ii) each `ρ l` is a Laurent monomial in `x` times a unit `v` of `R` (with `v` and `v⁻¹` in `R`). Then `J_R(D) = R D(t) + Λ_D`. -/
theorem logModule_eq_span_sup_logLambda {ι κ : Type*} (x : ι → Kˣ) (t : K) (ρ : κ → Kˣ)
    (hDR : ∀ f : R, D f ∈ logModule R D (fun j => (x j : K)) t)
    (hi : ∀ j, x j ∈ Subgroup.closure (Set.range ρ))
    (hii : ∀ l, ∃ w ∈ Subgroup.closure (Set.range x), ∃ v : Kˣ, (v : K) ∈ R ∧
      ((v⁻¹ : Kˣ) : K) ∈ R ∧ ρ l = w * v) :
    logModule R D (fun j => (x j : K)) t = span R {D t} ⊔ logLambda R D ρ := by
  set J := logModule R D (fun j => (x j : K)) t
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact mem_sup_left (mem_span_singleton_self _)
    | some j => exact mem_sup_right (logDer_mem_logLambda R D ρ (hi j))
  · refine sup_le (span_le.mpr (Set.singleton_subset_iff.mpr (subset_span ⟨none, rfl⟩))) ?_
    rw [logLambda, span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, hw, v, hvR, hviR, hl⟩ := hii l
    have hsplit : D (ρ l) / (ρ l : K) = D w / (w : K) + D v / (v : K) := by
      rw [← toAdd_logDer, hl, map_mul, toAdd_mul, toAdd_logDer, toAdd_logDer]
    show D (ρ l : K) / (ρ l : K) ∈ J
    rw [hsplit]
    refine add_mem ?_ ?_
    · exact logDer_mem_of_mem_closure D x J.toAddSubgroup
        (fun j => subset_span ⟨some j, rfl⟩) hw
    · rw [Units.val_inv_eq_inv_val] at hviR
      have h : (v : K)⁻¹ * D v ∈ J := J.smul_mem (⟨(v : K)⁻¹, hviR⟩ : R) (hDR ⟨v, hvR⟩)
      rwa [inv_mul_eq_div] at h

/-- **Lemma A11.4, first claim.** If `t` is a constant of `k` plus a `k`-combination of Laurent monomials in `ρ` that lie in `R`, then `D t ∈ Λ_D`. -/
theorem apply_mem_logLambda_of_mem_span {κ : Type*} (ρ : κ → Kˣ) (t : K) (c : k)
    (ht : t - algebraMap k K c ∈ span k
      {μ : K | μ ∈ R ∧ ∃ u ∈ Subgroup.closure (Set.range ρ), (u : K) = μ}) :
    D t ∈ logLambda R D ρ := by
  have hD : D t = D (t - algebraMap k K c) := by
    rw [D.map_sub, D.map_algebraMap, sub_zero]
  have key : span k {μ : K | μ ∈ R ∧ ∃ u ∈ Subgroup.closure (Set.range ρ), (u : K) = μ} ≤
      ((logLambda R D ρ).restrictScalars k).comap (D : K →ₗ[k] K) := by
    rw [span_le]
    rintro μ ⟨hμR, u, hu, rfl⟩
    exact apply_mem_logLambda R D ρ hu hμR
  rw [hD]
  exact key ht

/-- **Lemma A11.4.** Under the hypotheses of Lemma A9.6, if `t` is a constant of `k` plus a `k`-combination of Laurent monomials in `ρ` that lie in `R`, then `J_R(D) = Λ_D`. -/
theorem logModule_eq_logLambda {ι κ : Type*} (x : ι → Kˣ) (t : K) (ρ : κ → Kˣ) (c : k)
    (hDR : ∀ f : R, D f ∈ logModule R D (fun j => (x j : K)) t)
    (hi : ∀ j, x j ∈ Subgroup.closure (Set.range ρ))
    (hii : ∀ l, ∃ w ∈ Subgroup.closure (Set.range x), ∃ v : Kˣ, (v : K) ∈ R ∧
      ((v⁻¹ : Kˣ) : K) ∈ R ∧ ρ l = w * v)
    (ht : t - algebraMap k K c ∈ span k
      {μ : K | μ ∈ R ∧ ∃ u ∈ Subgroup.closure (Set.range ρ), (u : K) = μ}) :
    logModule R D (fun j => (x j : K)) t = logLambda R D ρ := by
  rw [logModule_eq_span_sup_logLambda R D x t ρ hDR hi hii, sup_eq_right, span_le,
    Set.singleton_subset_iff]
  exact apply_mem_logLambda_of_mem_span R D ρ t c ht

/-! ### Lemma A11.5 and link L8 -/

/-- The kernel of a `k`-derivation of `K`, as an intermediate field. -/
def kerField : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [D.map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [D.leibniz_inv, ha, smul_zero]

/-- A `k`-derivation that kills the `X j` kills the field `k(X)`. -/
theorem apply_eq_zero_of_mem_adjoin {ι : Type*} (X : ι → K) (hX : ∀ j, D (X j) = 0) {c : K}
    (hc : c ∈ IntermediateField.adjoin k (Set.range X)) : D c = 0 := by
  have : IntermediateField.adjoin k (Set.range X) ≤ kerField D := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hX j
  exact this hc

/-- **Lemma A11.5.** Let `p` be the characteristic of `K`, and let `B` be a finite `p`-basis of `K` over `k` whose elements are `T` or entries of `X`. Assume that `ρ` contains each `X j` and the element `T - c` with `c ∈ k(X)`. Then `Λ_D ≠ 0` for each `D ≠ 0`. -/
theorem logLambda_ne_bot {p : ℕ} [CharP K p] {B : Finset K} (hB : Singularity.Algebra.IsPBasis k p B)
    {ι κ : Type*} (X : ι → K) (T c : K) (ρ : κ → Kˣ)
    (hBX : ∀ b ∈ B, b = T ∨ ∃ j, b = X j) (hc : c ∈ IntermediateField.adjoin k (Set.range X))
    (hρX : ∀ j, ∃ l, (ρ l : K) = X j) (hρT : ∃ l, (ρ l : K) = T - c) (hD : D ≠ 0) :
    logLambda R D ρ ≠ ⊥ := by
  intro h
  rw [logLambda_eq_bot_iff] at h
  have hX : ∀ j, D (X j) = 0 := fun j => by
    obtain ⟨l, hl⟩ := hρX j
    rw [← hl, h l]
  have hT : D T = 0 := by
    obtain ⟨l, hl⟩ := hρT
    have := h l
    rwa [hl, D.map_sub, apply_eq_zero_of_mem_adjoin D X hX hc, sub_zero] at this
  apply hD
  refine Singularity.Algebra.derivation_ext_pBasis hB fun b hb => ?_
  rcases hBX b hb with rfl | ⟨j, rfl⟩
  · rw [hT, Derivation.zero_apply]
  · rw [hX j, Derivation.zero_apply]

/-- **Link L8.** If `J_R(D) = R g` with `g ≠ 0`, then `J_R(g⁻¹ D) = R`. -/
theorem logModule_inv_smul_eq {ι : Type*} (x : ι → K) (t g : K) (hg : g ≠ 0)
    (hJ : logModule R D x t = span R {g}) :
    logModule R (g⁻¹ • D) x t = span R {1} := by
  rw [logModule_smul, hJ, ← span_smul, Set.smul_set_singleton, smul_eq_mul, inv_mul_cancel₀ hg]

end T3LogDerivationModule

end Singularity
