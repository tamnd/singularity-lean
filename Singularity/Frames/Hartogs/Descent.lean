/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCriterionB
import Singularity.Frames.Hartogs.CoeffBound
import Singularity.Frames.Hartogs.CommuteModMax

/-!
# Visibility descends from the generic translate

This file proves step (G19e) of item PC.7f of the plan for Statement P (issue #1432), Proposition 7.16(c) read for the rescaled flows `φ = q(u X)` and `α = α₀(u′ Y)`. Let `ξ` be the generic translate of the local subring `z` for `φ`.

* `Singularity.Hartogs.movesVisibly_of_movesVisibly_genericTranslate`: if the substitution `g` of step (G19c) is `≡ X` modulo `m_z` and `α` moves `ξ` visibly relative to a set `M′` of unit multiples in `ξ` of a set `M` of boundary factors in `z`, then `α` moves `z` visibly relative to `M`. Step (G19d), `Singularity.Hartogs.coeff_commuteSubst_sub_X_mem`, gives `g ≡ X` under its hypotheses.

The proof is by contraposition. If `α` does not move `z` visibly, the positive degree coefficients of `α(f)`, `f ∈ z`, and of `α(m)/m`, `m ∈ M`, lie in `m_z`. Step (G19c) gives the commutation of the two double expansions with the substitution `g`, which is `≡ X` modulo `m_z` by hypothesis, and step (G19b) moves both facts to `m_ξ`. A unit `c` of `ξ` changes nothing, because `α(c) ≡ c` modulo `m_ξ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σX σY : Type*}

/-- An element of `z` lies in `maxSet z` when it is not a unit of `z`. -/
theorem coe_mem_maxSet_of_not_isUnit {z : LocalSubring K} {a : z.toSubring} (ha : ¬IsUnit a) :
    (a : K) ∈ maxSet z :=
  (coe_mem_maxSet_iff a).2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 ha))

/-- A unit of `z` does not lie in `maxSet z`. -/
theorem coe_not_mem_maxSet_of_isUnit {z : LocalSubring K} {a : z.toSubring} (ha : IsUnit a) :
    (a : K) ∉ maxSet z := fun h =>
  mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 ((coe_mem_maxSet_iff a).1 h)) ha

/-- The rescaled coordinate flow: `q(x_i)(u X) = x_i + w_i X_i`, with `w_i = u x_i` in the multiplicative case and `w_i = u` in the additive case. -/
theorem rescaleFlow_eq_add_C_mul_X {q : K →ₐ[k] MvPowerSeries σX K} {x : σX → K}
    {mult : σX → Prop} [DecidablePred mult]
    (hqx : ∀ i, q (x i) = if mult i then C (x i) * (1 + X i) else C (x i) + X i) (u : K)
    (i : σX) : rescaleFlow u q (x i) = C (x i) + C (if mult i then u * x i else u) * X i := by
  classical
  have hq : q (x i) = C (x i) + C (if mult i then x i else 1) * X i := by
    rw [hqx]
    split_ifs
    · rw [mul_add, mul_one]
    · rw [map_one, one_mul]
  ext d
  rw [coeff_rescaleFlow, hq]
  by_cases h0 : d = 0
  · subst h0
    simp
  by_cases h1 : d = Finsupp.single i 1
  · subst h1
    simp only [map_add, coeff_C, coeff_C_mul, coeff_X, Finsupp.degree_single, pow_one, ite_true,
      mul_one]
    split_ifs <;> ring
  · simp [coeff_C, coeff_X, h0, h1]

variable [Finite σX] [Finite σY]

/-- **Step (G19e), visibility descends.** With `K` separable over `k(x, v)` and `q`, `α₀` fixing every `v_j`, let `ξ` be the generic translate of `z` for `φ = q(u X)`, preserved by `α = α₀(u′ Y)`, with the substitution `g` of step (G19c) `≡ X` modulo `m_z`. Let every `m ∈ M` be a nonzero element of `z` sent by `φ` and `α` to unit multiples over `z`, and every `m′ ∈ M′` a unit of `ξ` times some `m ∈ M`. If `α` moves `ξ` visibly relative to `M′`, then `α` moves `z` visibly relative to `M`.

`CriterionB.MovesVisibly` takes its boundary set inside the ring, so this statement assumes `M ⊆ z`. The paper's 7.16(c) reads visibility in `K` and allows `m ∉ z`; every use has `M` a set of boundary sections, inside `z`. Without `M ⊆ z` the ring-level form fails: an `m ∈ ξ` outside `z` with `α(m) = m U` and some `U_d` a unit makes `α` move `ξ` visibly through `m′ = m`, while `m` is not in the boundary set of `z`. -/
theorem movesVisibly_of_movesVisibly_genericTranslate (z : LocalSubring K)
    (q : K →ₐ[k] MvPowerSeries σX K) (α₀ : K →ₐ[k] MvPowerSeries σY K)
    (hq0 : ∀ f, constantCoeff (q f) = f) (hα₀0 : ∀ f, constantCoeff (α₀ f) = f)
    (x : σX → K) (mult : σX → Prop) [DecidablePred mult] (hx0 : ∀ i, x i ≠ 0)
    (hqx : ∀ i, q (x i) = if mult i then C (x i) * (1 + X i) else C (x i) + X i)
    {u u' : K} (hu0 : u ≠ 0) (hgX : ∀ i d, coeff d (commuteSubst (rescaleFlow u q)
      (rescaleFlow u' α₀) x (fun i => if mult i then u * x i else u) i - X (Sum.inr i)) ∈ maxSet z)
    {ι : Type*} (v : ι → K)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Sum.elim x v))) K]
    (hqv : ∀ j, q (v j) = C (v j)) (hαv : ∀ j, α₀ (v j) = C (v j))
    (hφz : PreservesSubring (rescaleFlow u q) z.toSubring)
    (hαz : PreservesSubring (rescaleFlow u' α₀) z.toSubring) (M M' : Set K)
    (hM : ∀ m ∈ M, m ∈ z.toSubring ∧ m ≠ 0 ∧ MapsToUnitMultiple (rescaleFlow u q) z.toSubring m ∧
      MapsToUnitMultiple (rescaleFlow u' α₀) z.toSubring m)
    (ξ : LocalSubring K) (hξ : ξ = genericTranslate (rescaleFlow u q) z hφz)
    (hαξ : PreservesSubring (rescaleFlow u' α₀) ξ.toSubring)
    (hM' : ∀ m' ∈ M', ∃ m ∈ M, ∃ c : ξ.toSubring, IsUnit c ∧ (m' : K) = c * m)
    (hvis : CriterionB.MovesVisibly (restrictFlow (rescaleFlow u' α₀) hαξ)
      {m : ξ.toSubring | (m : K) ∈ M'}) :
    CriterionB.MovesVisibly (restrictFlow (rescaleFlow u' α₀) hαz) {m : z.toSubring | (m : K) ∈ M} := by
  classical
  subst hξ
  by_contra hnv
  unfold CriterionB.MovesVisibly at hnv
  push Not at hnv
  have hα : ∀ f ∈ z.toSubring, ∀ d ≠ 0, coeff d (rescaleFlow u' α₀ f) ∈ maxSet z :=
    fun f hf d hd => coe_mem_maxSet_of_not_isUnit ((hnv d hd).1 ⟨f, hf⟩)
  have hw : ∀ i, (if mult i then u * x i else u) ≠ 0 := fun i => by
    split_ifs
    exacts [mul_ne_zero hu0 (hx0 i), hu0]
  have hφ0 := constantCoeff_rescaleFlow u hq0
  have hα0 := constantCoeff_rescaleFlow u' hα₀0
  have hcomm := doubleExpand_eq_subst_commuteSubst (rescaleFlow u q) (rescaleFlow u' α₀) hφ0 hα0
    x v (fun i => if mult i then u * x i else u) hw (rescaleFlow_eq_add_C_mul_X hqx u)
    (fun j => rescaleFlow_eq_C u (hqv j)) (fun j => rescaleFlow_eq_C u' (hαv j))
  have hg0 := constantCoeff_commuteSubst hφ0 hα0 x (fun i => if mult i then u * x i else u)
  have hξα := fun f hf d => coeff_sub_C_mem_maxSet_genericTranslate (hφz := hφz) hα0 hαz hg0 hgX
    hcomm hα (f := f) hf d
  have hU : ∀ m ∈ M, ∀ d ≠ 0,
      coeff d (rescaleFlow u' α₀ m) / m ∈ maxSet (genericTranslate (rescaleFlow u q) z hφz) := by
    intro m hm
    obtain ⟨hmz, hm0, hφm, hαm⟩ := hM m hm
    refine coeff_div_mem_maxSet_genericTranslate _ _ hα0 z hφz hαz _ hg0 hgX hcomm hα hm0 hφm hαm
      fun d hd => ?_
    obtain ⟨U, hUz, -, hαU⟩ := hαm
    rw [hαU, coeff_C_mul, mul_div_cancel_left₀ _ hm0]
    refine coe_mem_maxSet_of_not_isUnit (a := ⟨coeff d U, hUz d⟩)
      fun hu => (hnv d hd).2 ⟨m, hmz⟩ hm _ hu (Subtype.ext ?_)
    change coeff d (rescaleFlow u' α₀ m) = coeff d U * m
    rw [hαU, coeff_C_mul, mul_comm]
  obtain ⟨d, hd, hcase⟩ := hvis
  rcases hcase with ⟨f, hf⟩ | ⟨m', hm', c', hc', heq⟩
  · exact coe_not_mem_maxSet_of_isUnit hf
      ((coeff_mem_maxSet_genericTranslate _ _ hα0 z hφz hαz _ hg0 hgX hcomm hα).2 f f.2 d hd)
  obtain ⟨m, hmM, c, hc, hm'c⟩ := hM' m' hm'
  obtain ⟨-, hm0, -, U, hUz, hU1, hαU⟩ := hM m hmM
  have hUm : ∀ n, coeff n (U - 1) ∈ maxSet (genericTranslate (rescaleFlow u q) z hφz) :=
    fun n => by
      rw [map_sub, coeff_one]
      split_ifs with hn
      · rw [hn, coeff_zero_eq_constantCoeff_apply, hU1, sub_self]
        exact zero_mem_maxSet _
      · rw [sub_zero]
        have h' := hU m hmM n hn
        rwa [hαU, coeff_C_mul, mul_div_cancel_left₀ _ hm0] at h'
  have hcU := coeff_mul_sub_mul_mem_maxSet (F := rescaleFlow u' α₀ c) (F₀ := C (c : K)) (G := U)
    (G₀ := 1) (fun n => le_genericTranslate (hUz n))
    (fun n => by
      rw [coeff_C]
      split_ifs
      exacts [c.2, Subring.zero_mem _])
    (hξα c c.2) hUm d
  rw [mul_one, map_sub, coeff_C, ite_eq_right hd, sub_zero] at hcU
  have h1 : coeff d (rescaleFlow u' α₀ m') = (c' : K) * m' := congrArg Subtype.val heq
  have h2 : coeff d (rescaleFlow u' α₀ (m' : K)) = m * coeff d (rescaleFlow u' α₀ c * U) := by
    rw [hm'c, map_mul, hαU, mul_left_comm, coeff_C_mul]
  have h3 : ((c' * c : (genericTranslate (rescaleFlow u q) z hφz).toSubring) : K) =
      coeff d (rescaleFlow u' α₀ c * U) := by
    apply mul_left_cancel₀ hm0
    rw [← h2, h1, hm'c, Subring.coe_mul]
    ring
  exact coe_not_mem_maxSet_of_isUnit (hc'.mul hc) (by rw [h3]; exact hcU)

end Singularity.Hartogs
