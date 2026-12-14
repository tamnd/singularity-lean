/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3AdmissibleSequence
import Singularity.Valuation.KeyPolynomial.MacLaneUnique
import Singularity.Valuation.KeyPolynomial.MacLaneVaquie

/-!
# A value group that is not finitely generated gives an infinite admissible sequence

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D5 of the plan for (UP_m) when the value group is not finitely generated. It proves Lemma 7.5.21 and the equivalence of parts 1 and 2 of Proposition 7.5.22 of Volume 9 of the handbook, with the results of the literature that the handbook quotes as a named hypothesis.

## The setting

The setting is the setting of `Singularity/Valuation/T3AdmissibleSequence.lean`: `K` is a field (the field `K_0` of Setting RF), and `ν` is a valuation of `K[X]` with multiplicative values. The structure `IsRF ν k` holds the facts of Setting RF that the proofs use. The group `Γ_0` of the values of the constants is `constGroup ν`, and the value group `Γ` is `valueGroup ν`.

## The named hypothesis

Lemma 7.5.21, part 1, needs one fact on a limit step, part 4 of Lemma 7.5.45 of Volume 9 of the handbook (the limit step in rank one). The structure `LimitStepFacts ν` states this fact in the language of polynomials, as a named hypothesis and not as an axiom. Its one field says: for a continuous family `F` of augmentations of `μ` below `ν` and a limit key polynomial `φ` of `F` of a larger degree, if `ν` has support `0` and the residue field of `w` is the residue field of `v` (the condition `hres`), then the index of `Γ_0` in the group of the limit values of the polynomials of degree less than `deg φ` is `deg φ`. Here `w` is the valuation of the field `L = K[X]/(φ)` of Lemma 7.5.45, part 2. The index is `e(w/v)`, and `deg φ = [L : K_0]`.

As a statement about all valuations `ν`, `LimitStepFacts ν` is false, also in rank one (Remark 7.5.46). Let `H` be the henselization of `k(t^{1/p^∞})` for the `t`-adic valuation, with `k` algebraically closed of characteristic `p`, and let `P = X ^ p - X - 1/t`. A continuous family of degree `1` that approximates a root of `P` has `P` as a limit key polynomial. The residue field does not grow, but the index is `1` and `deg P = p`, since `H(θ)/H` is immediate of degree `p`. Part 4 of Lemma 7.5.45 needs a defectless henselization. So the hypothesis is used only for the valuations `rfValuation k V x w` of Setting RF in rank one (`Singularity.T3RationalMProof.LimitStepFactsRF`). For these valuations, `Singularity.T3LimitStepRF.limitStepFactsRF_of_defectless` proves it by Lemma 7.5.45, with a defectless henselization (Corollary 5.12.4, part 1) as the only named hypothesis.

## Main definitions

* `LimitStepFacts ν`: the named hypothesis above.
* `IsLevel ν Q l w`: the invariant of the level `l` of the elementary chain. The valuation `w` agrees with `ν` on the constants, `w ≤ ν` in additive notation, and some monic `φ` of degree `d_{l+1}` has `w(φ) < ν(φ)` in additive notation, with `w = ν` in degree less than `d_{l+1}`.
* `elemSeq ν`: the sequence of the elementary chain. At each level it takes a monic polynomial of degree `d_{l+1}` with the largest value, if there is one.

## Main results

* `map_eq_augmentedValuationFun`: if the terms of the `Q_l`-expansion of `f` have exponents in distinct classes modulo `e_l`, then `ν(f)` is the value of the augmentation `[w; Q_l, ν(Q_l)]`.
* `isLevel_succ`: the step from the level `l` to the level `l + 1` of an admissible sequence.
* `completeFamily_forall_isStable`: Lemma 7.5.21 in the language of the elementary chain. In case (P) of Proposition 7.5.19 the complete family of the degree `d_{l+1}` has no limit key polynomial.
* `valueGroup_le_grp_of_idx_eq_zero`, `valueGroup_le_grp_of_not_exists`: in cases (V) and (P) of Proposition 7.5.19, `Γ ⊆ Γ_l` for some `l`.
* `exists_isAdmissible_of_not_fg`, `not_fg_valueGroup_iff`: Proposition 7.5.22, parts 1 and 2. In Setting RF, with `Γ_0` finitely generated and the named hypothesis, `Γ` is not finitely generated if and only if there is an infinite admissible sequence.

## The proof

The handbook proves part 1 gives part 2 through the MacLane-Vaquié chain (part 3). This file takes a shorter route that the elementary chain of Proposition 7.5.19 makes possible. It builds the sequence `elemSeq ν` and keeps the invariant `IsLevel` along the way. At the level `l`, there are three cases.

* A monic `Q_l` of degree `d_{l+1}` has the largest value and `e_l` is finite. Then the sequence goes on: `isLevel_succ` gives the invariant at the level `l + 1` with `w' = [w; Q_l, ν(Q_l)]`.
* A monic `Q_l` of degree `d_{l+1}` has the largest value and `e_l` is infinite (case (V)). Then `ν = w'`, and `Γ ⊆ Γ_{l+1}`.
* No monic polynomial of degree `d_{l+1}` has the largest value (case (P)). Then each such polynomial has its value in `Γ_l` (Lemma 7.5.17), and the complete family of the degree `d_{l+1}` reaches `ν` without a limit step by Lemma 7.5.21, so `Γ ⊆ Γ_l`.

Each `Γ_l` is finitely generated and lies in `Γ`. So if `Γ` is not finitely generated, the sequence never stops, and it is an infinite admissible sequence. The converse is `not_fg_valueGroup` of `T3AdmissibleSequence.lean`.

## The scope of the result

* The named hypothesis `LimitStepFacts` stands for Lemma 7.5.45, part 4. It is not proved here. It is false for some valuations (Remark 7.5.46). For the valuations of Setting RF in rank one, `Singularity/Valuation/T3LimitStepRF.lean` proves it.
* Part 3 of Proposition 7.5.22 (the depth of the MacLane-Vaquié chain) and the claim that the sequence can be chosen in `L_0[y]` (Lemma 7.5.20) are not proved here.
* The finite generation of `Γ_0` is a hypothesis. `constGroup_fg` derives it from a family of monomials `IsMonomialBasis ν u` with a finitely generated group of exponents, as Lemma 7.5.10 gives for `ℤ^m`.
-/

open Polynomial

namespace Singularity

namespace T3CaseAInfinite

open T3AdmissibleSequence

universe u

variable {K : Type*} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]

section Sum

/-- The value of a finite sum whose nonzero terms have pairwise distinct values is the largest value of a term. -/
theorem map_sum_eq_sup {R : Type*} [Ring R] (v : Valuation R Γ₀) {ι : Type*} (s : Finset ι)
    (F : ι → R) (h : ∀ i ∈ s, ∀ j ∈ s, v (F i) = v (F j) → v (F i) ≠ 0 → i = j) :
    v (∑ i ∈ s, F i) = s.sup fun i => v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty, Valuation.map_zero]
    exact le_antisymm zero_le bot_le
  | @insert a s ha ih =>
    have ih' := ih fun i hi j hj =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sup_insert, ← ih']
    by_cases hne : v (F a) = v (∑ i ∈ s, F i)
    · have h0 : v (F a) = 0 := by
        by_contra h0
        have hs : s.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          rw [Finset.sum_empty, Valuation.map_zero] at hne
          exact h0 hne
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup s hs fun i => v (F i)
        have haj := h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (by rw [hne, ih', hjeq]) h0
        rw [haj] at ha
        exact ha hj
      have hs0 : v (∑ i ∈ s, F i) = 0 := by rw [← hne]; exact h0
      have hsum : v (F a + ∑ i ∈ s, F i) = 0 :=
        le_antisymm ((Valuation.map_add _ _ _).trans (max_le h0.le hs0.le)) zero_le
      rw [hsum, h0, hs0, sup_idem]
    · exact Valuation.map_add_of_distinct_val _ hne

end Sum

section Expansion

variable {φ : K[X]}

/-- The coefficient `a_j` of the `φ`-expansion of `f` is `0` if `deg f < j deg φ`. -/
theorem expansionCoeff_eq_zero_of_lt_mul (hφ : φ.Monic) {j : ℕ} {f : K[X]}
    (h : f.natDegree < j * φ.natDegree) : expansionCoeff φ f j = 0 := by
  induction j generalizing f with
  | zero => simp at h
  | succ j ih =>
    rw [expansionCoeff_succ]
    by_cases hlt : f.degree < φ.degree
    · rw [(divByMonic_eq_zero_iff hφ).2 hlt, expansionCoeff_zero]
    · have hle : φ.natDegree ≤ f.natDegree := natDegree_le_natDegree (not_lt.1 hlt)
      refine ih ?_
      rw [natDegree_divByMonic f hφ]
      rw [Nat.succ_mul] at h
      omega

/-- If `g` is monic of degree `n deg φ`, then the coefficient `a_n` of its `φ`-expansion is `1`. -/
theorem expansionCoeff_eq_one (hφ : φ.Monic) (hd : 0 < φ.natDegree) {g : K[X]} {n : ℕ}
    (hg : g.Monic) (hgd : g.natDegree = n * φ.natDegree) : expansionCoeff φ g n = 1 := by
  have hpow : (φ ^ n).Monic := hφ.pow n
  have hpd : g.natDegree = (φ ^ n).natDegree := by rw [hφ.natDegree_pow, hgd, mul_comm]
  have hr : expansionCoeff φ (g - φ ^ n) n = 0 := by
    by_cases h0 : g - φ ^ n = 0
    · rw [h0, expansionCoeff_zero]
    · refine expansionCoeff_eq_zero_of_lt_mul hφ ?_
      rw [← hgd, hpd]
      exact natDegree_lt_natDegree h0 (degree_sub_lt_of_monic hpow hg hpd)
  have h1 : expansionCoeff φ (φ ^ n) n = 1 := by
    have := expansionCoeff_pow_mul_add hφ (1 : K[X]) n 0
    rw [mul_one, zero_add] at this
    rw [this, expansionCoeff_zero_eq_modByMonic, modByMonic_eq_self_iff hφ, degree_one]
    exact natDegree_pos_iff_degree_pos.1 hd
  calc expansionCoeff φ g n = expansionCoeff φ (φ ^ n + (g - φ ^ n)) n := by rw [add_sub_cancel]
    _ = 1 := by rw [expansionCoeff_add, h1, hr, add_zero]

end Expansion

section Groups

variable {ν : Valuation K[X] Γ₀}

/-- The value group contains the value of each polynomial. -/
theorem valUnit_mem_valueGroup (f : K[X]) : valUnit ν f ∈ valueGroup ν := by
  by_cases h : ν f = 0
  · rw [show valUnit ν f = 1 by simp [valUnit, h]]
    exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨f, coe_valUnit h⟩

/-- The value group is in `G` if the value of each `f` with `ν f ≠ 0` is in `G`. -/
theorem valueGroup_le_of_forall {G : Subgroup Γ₀ˣ}
    (h : ∀ f : K[X], ν f ≠ 0 → valUnit ν f ∈ G) : valueGroup ν ≤ G := by
  refine (Subgroup.closure_le G).2 fun u hu => ?_
  obtain ⟨f, hf⟩ := hu
  have hne : ν f ≠ 0 := hf ▸ u.ne_zero
  rw [← (valUnit_eq_iff hne).2 hf.symm]
  exact h f hne

/-- Each group `Γ_l` lies in the value group. -/
theorem grp_le_valueGroup (Q : ℕ → K[X]) (l : ℕ) : grp ν Q l ≤ valueGroup ν := by
  induction l with
  | zero =>
    intro u hu
    obtain ⟨b, -, hb⟩ := mem_constGroup.1 hu
    exact Subgroup.subset_closure ⟨C b, hb.symm⟩
  | succ l ih => exact sup_le ih (Subgroup.zpowers_le.2 (valUnit_mem_valueGroup _))

/-- If `Γ_0` is finitely generated, then each group `Γ_l` is finitely generated. -/
theorem grp_fg (hC : (constGroup ν).FG) (Q : ℕ → K[X]) (l : ℕ) : (grp ν Q l).FG := by
  induction l with
  | zero => exact hC
  | succ l ih =>
    refine ih.sup ((Subgroup.fg_iff _).2 ⟨{valUnit ν (Q l)}, ?_, Set.finite_singleton _⟩)
    exact (Subgroup.zpowers_eq_closure _).symm

/-- The index of `Γ_0` in `Γ_l` is `d_{l+1}`. -/
theorem relIndex_grp (Q : ℕ → K[X]) (l : ℕ) : (constGroup ν).relIndex (grp ν Q l) = deg ν Q l := by
  induction l with
  | zero => rw [grp_zero, Subgroup.relIndex_self, deg_zero]
  | succ l ih =>
    rw [deg_succ, ← ih, mul_comm, idx,
      Subgroup.relIndex_mul_relIndex _ _ _ (constGroup_le_grp Q l) (grp_le_grp_succ Q l)]

/-- `Γ_0` is finitely generated if it is filled by a family of monomials with a finitely generated group of exponents. Lemma 7.5.10 gives such a family for `ℤ^m` in Setting RF. -/
theorem constGroup_fg {A : Type*} [CommGroup A] [Group.FG A] {u : A →* Kˣ}
    (hu : IsMonomialBasis ν u) : (constGroup ν).FG := by
  let f : A →* Γ₀ˣ := (Units.map ((ν.comap (C : K →+* K[X]) : K →*₀ Γ₀) : K →* Γ₀)).comp u
  have hrange : f.range = constGroup ν := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨u a, rfl⟩
    · intro x hx
      obtain ⟨b, hb, hbx⟩ := mem_constGroup.1 hx
      obtain ⟨a, ha⟩ := hu.surjective b hb
      refine ⟨a, Units.ext ?_⟩
      show ν (C ((u a : Kˣ) : K)) = (x : Γ₀)
      rw [← ha, hbx]
  rw [← hrange]
  infer_instance

end Groups

/-- **The limit step of Lemma 7.5.21**, as a named hypothesis (not an axiom). This is part 4 of Lemma 7.5.45 of Volume 9 of the handbook. Let `F` be a continuous family of augmentations `[μ; φ_i, γ_i]` below `ν` in additive notation, let `ν` agree with `μ` on the constants and in degree less than the degree of the family, and let `φ` be a limit key polynomial of `F` of a larger degree `D`. Let `ν` have support `0`, and let each polynomial `g` of degree less than `D` with the limit value `1` have a constant `c` with a smaller limit value of `g - c` (the residue field does not grow). Then the index of `Γ_0` in the group generated by the limit values of the polynomials of degree less than `D` is `D`.

By Lemma 7.5.45, part 2, the limit augmentation `[F; φ, ∞]` has support `(φ)`. So it gives a valuation `w` of `L = K[X]/(φ)`, a field of degree `D` over `K`, with `w(g(θ))` the limit value of `g` for `deg g < D`. Its value group is the group above, so `e(w/v)` is the index above, and `f(w/v) = 1` by the condition on the residues. By parts 1 and 3, `φ` is irreducible over the henselization of `K`, and `w` is the only extension of `v` to `L`. Part 4 gives `e(w/v) f(w/v) = D` if the henselization of `K` is defectless.

This statement is false for some valuations `ν` of rank one (Remark 7.5.46). For the henselization `H` of `k(t^{1/p^∞})` and the Artin-Schreier polynomial `P = X ^ p - X - 1/t`, a continuous family of degree `1` that approximates a root of `P` has the limit key polynomial `P`, and the residue field does not grow, but the index is `1` and `deg P = p`. The defect of `H(θ)/H` causes this. Thus this hypothesis is used only for the valuations `rfValuation k V x w` of Setting RF in rank one (`Singularity.T3RationalMProof.LimitStepFactsRF`), where the henselization of `K_0` is defectless (Corollary 5.12.4, part 1). For them, `Singularity.T3LimitStepRF.limitStepFactsRF_of_defectless` proves it. -/
structure LimitStepFacts (ν : Valuation K[X] Γ₀) : Prop where
  relIndex_eq : ∀ (μ : Valuation K[X] Γ₀) (ι : Type u) [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    (F : ContinuousFamily μ ι), (∀ c, ν (C c) = μ (C c)) →
    (∀ i f, ν f ≤ augmentedValuationFun μ (F.key i) (F.value i) f) →
    (∀ i (a : K[X]), a.degree < (F.key i).degree → ν a = μ a) →
    ∀ φ : K[X], F.IsLimitKeyPolynomial φ → (∀ i, (F.key i).natDegree < φ.natDegree) →
    (∀ f : K[X], ν f = 0 → f = 0) →
    (∀ g : K[X], g.degree < φ.degree → F.stableValue g = 1 →
      ∃ c : K, F.stableValue (g - C c) < 1) →
    (constGroup ν).relIndex
      (Subgroup.closure {u : Γ₀ˣ | ∃ g : K[X], g.degree < φ.degree ∧ (u : Γ₀) = F.stableValue g}) =
      φ.natDegree

/-- The invariant of the level `l` of the elementary chain. The valuation `w` agrees with `ν` on the constants, `w ≤ ν` in additive notation, and some monic `φ` of degree `d_{l+1}` has `w(φ) < ν(φ)` in additive notation, with `w = ν` in degree less than `d_{l+1}`. -/
structure IsLevel (ν : Valuation K[X] Γ₀) (Q : ℕ → K[X]) (l : ℕ) (w : Valuation K[X] Γ₀) :
    Prop where
  map_C : ∀ c, ν (C c) = w (C c)
  le : ∀ f, ν f ≤ w f
  exists_lt : ∃ φ : K[X], φ.Monic ∧ φ.natDegree = deg ν Q l ∧ ν φ < w φ ∧
    ∀ f : K[X], f.degree < φ.degree → ν f = w f

variable {ν : Valuation K[X] Γ₀} {Q : ℕ → K[X]} {l : ℕ}

section Level

/-- **The values of an expansion.** Let `Q_0, ..., Q_{l-1}` be admissible, let `Q_l` be monic of degree `d_{l+1}`, and let `w` agree with `ν` in degree less than `d_{l+1}`. If the nonzero terms of the `Q_l`-expansion of `f` have exponents in distinct classes modulo `e_l`, then `ν(f)` is the value of `f` for the augmentation `[w; Q_l, ν(Q_l)]`. The terms have values in distinct classes modulo `Γ_l`, so they are distinct (Lemma 7.5.16, part 3). -/
theorem map_eq_augmentedValuationFun (hrf : ∀ f : K[X], ν f = 0 → f = 0)
    (hQ : IsAdmissible ν Q l) {w : Valuation K[X] Γ₀} (hm : (Q l).Monic)
    (hd : (Q l).natDegree = deg ν Q l) (hlow : ∀ f : K[X], f.degree < (Q l).degree → ν f = w f)
    {f : K[X]} (hdist : ∀ i j, expansionCoeff (Q l) f i ≠ 0 → expansionCoeff (Q l) f j ≠ 0 →
      ((idx ν Q l : ℕ) : ℤ) ∣ (i : ℤ) - j → i = j) :
    ν f = augmentedValuationFun w (Q l) (ν (Q l)) f := by
  have hd0 : 0 < (Q l).natDegree := by rw [hd]; exact hQ.deg_pos
  have hQ0 : ν (Q l) ≠ 0 := fun h => hm.ne_zero (hrf _ h)
  have hcoeff : ∀ j, expansionCoeff (Q l) f j ≠ 0 →
      (expansionCoeff (Q l) f j).natDegree < deg ν Q l := fun j hj => by
    rw [← hd]
    exact natDegree_lt_natDegree hj (degree_expansionCoeff_lt hm f j)
  conv_lhs => rw [eq_sum_expansionCoeff hm hd0 f]
  rw [map_sum_eq_sup]
  · refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hlow _ (degree_expansionCoeff_lt hm f j)]
  · intro i _ j _ heq hne
    rw [map_mul, map_mul, map_pow, map_pow] at heq
    rw [map_mul, map_pow] at hne
    have hai : ν (expansionCoeff (Q l) f i) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have haj : ν (expansionCoeff (Q l) f j) ≠ 0 := fun h => hne (by rw [heq, h, zero_mul])
    have hai' : expansionCoeff (Q l) f i ≠ 0 := fun h => hai (by rw [h, Valuation.map_zero])
    have haj' : expansionCoeff (Q l) f j ≠ 0 := fun h => haj (by rw [h, Valuation.map_zero])
    set A := valUnit ν (expansionCoeff (Q l) f i)
    set B := valUnit ν (expansionCoeff (Q l) f j)
    set g := valUnit ν (Q l)
    have hu : A * g ^ i = B * g ^ j := Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        coe_valUnit hai, coe_valUnit haj, coe_valUnit hQ0]
      exact heq)
    have hA := valUnit_mem_grp hrf hQ (hcoeff i hai') hai'
    have hB := valUnit_mem_grp hrf hQ (hcoeff j haj') haj'
    have hmem : g ^ ((i : ℤ) - j) ∈ grp ν Q l := by
      have : g ^ ((i : ℤ) - j) = A⁻¹ * B := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_iff_eq_mul, mul_assoc, ← hu,
          inv_mul_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hA) hB
    exact hdist i j hai' haj' ((zpow_mem_grp_iff Q l _).1 hmem)

/-- The value of a product `a φ^j` as a unit. -/
theorem valUnit_eq_mul_pow {f a φ : K[X]} {j : ℕ} (ha : ν a ≠ 0) (hφ : ν φ ≠ 0)
    (h : ν f = ν a * ν φ ^ j) : valUnit ν f = valUnit ν a * valUnit ν φ ^ j := by
  have hf : ν f ≠ 0 := by rw [h]; exact mul_ne_zero ha (pow_ne_zero _ hφ)
  rw [valUnit_eq_iff hf, h, Units.val_mul, Units.val_pow_eq_pow_val, coe_valUnit ha,
    coe_valUnit hφ]

/-- **The base of the elementary chain.** If some value is larger than `1`, then the monomial valuation `[v; X, ν(X) t]` with `t > 1` gives the invariant of the level `0`. -/
theorem exists_isLevel_zero (hrf : ∀ f : K[X], ν f = 0 → f = 0) {t : Γ₀} (ht : 1 < t)
    (Q : ℕ → K[X]) : ∃ w, IsLevel ν Q 0 w := by
  have hX0 : ν X ≠ 0 := fun h => X_ne_zero (hrf _ h)
  have hC : ∀ a : K, ν (C a) = ν.comap (C : K →+* K[X]) a := fun a => rfl
  refine ⟨monomialValuation (ν.comap (C : K →+* K[X])) (ν X * t),
    ⟨fun c => by rw [monomialValuation_C, hC], fun f => ?_, X, monic_X, ?_, ?_, fun f hf => ?_⟩⟩
  · refine (map_le_monomialValuation hC f).trans ?_
    rw [monomialValuation_apply, monomialValuation_apply]
    refine monomialValuationFun_le_iff.2 fun i => ?_
    refine (mul_le_mul' le_rfl (pow_le_pow_left' ?_ i)).trans (le_monomialValuationFun f i)
    exact le_mul_of_one_le_right' ht.le
  · rw [natDegree_X, deg_zero]
  · rw [monomialValuation_X]
    exact lt_mul_of_one_lt_right (zero_lt_iff.2 hX0) ht
  · have hf0 : f.natDegree = 0 := by
      by_cases h0 : f = 0
      · rw [h0, natDegree_zero]
      · have := natDegree_lt_natDegree h0 hf
        rw [natDegree_X] at this
        omega
    rw [eq_C_of_natDegree_eq_zero hf0, monomialValuation_C, hC]

/-- An admissible sequence of length `l` goes on to the length `l + 1` if `Q_l` is monic of degree `d_{l+1}` with the largest value and `e_l` is finite. -/
theorem IsAdmissible.succ (hQ : IsAdmissible ν Q l) (hm : (Q l).Monic)
    (hd : (Q l).natDegree = deg ν Q l)
    (hleast : ∀ g : K[X], g.Monic → g.natDegree = deg ν Q l → ν (Q l) ≤ ν g)
    (hidx : idx ν Q l ≠ 0) : IsAdmissible ν Q (l + 1) where
  monic j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [hQ.monic j hj, hm]
  natDegree_eq j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [hQ.natDegree_eq j hj, hd]
  isLeast j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [hQ.isLeast j hj, hleast]
  idx_ne_zero j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [hQ.idx_ne_zero j hj, hidx]

/-- **The step of the elementary chain.** For an admissible sequence of length `l + 1`, the invariant of the level `l` with `w` gives the invariant of the level `l + 1` with `w' = [w; Q_l, ν(Q_l)]`. -/
theorem isLevel_succ {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (hQ : IsAdmissible ν Q (l + 1)) {w : Valuation K[X] Γ₀} (hw : IsLevel ν Q l w) :
    ∃ w', IsLevel ν Q (l + 1) w' := by
  obtain ⟨φ₀, hm₀, hd₀, hlt₀, hlow₀⟩ := hw.exists_lt
  have hml := hQ.monic l l.lt_succ_self
  have hdl := hQ.natDegree_eq l l.lt_succ_self
  have hQl := hQ.mono l.le_succ
  have hd0 : 0 < (Q l).natDegree := by rw [hdl]; exact hQl.deg_pos
  have hidx := hQ.idx_ne_zero l l.lt_succ_self
  obtain ⟨-, hltQ, hlowQ, hk⟩ := keyPolynomial_of_map_le_of_natDegree_eq hw.le hm₀ hlt₀ hlow₀ hml
    (hdl.trans hd₀.symm) (hQ.isLeast l l.lt_succ_self φ₀ hm₀ hd₀)
  obtain ⟨-, -, -, g, hg, hgd, hglt⟩ := exists_lt_pow_idx hrf hQ
  have hgd' : g.natDegree = idx ν Q l * (Q l).natDegree := by rw [hgd, deg_succ, hdl]
  refine ⟨augmentedValuation w (Q l) (ν (Q l)) hk hltQ.le,
    ⟨fun c => by rw [augmentedValuation_C, hw.map_C], fun f => ?_, g, hg, hgd, ?_, fun f hf => ?_⟩⟩
  · rw [augmentedValuation_apply]
    exact map_le_augmentedValuationFun_of_map_eq hml hd0 hlowQ f
  · rw [augmentedValuation_apply]
    calc ν g < ν (Q l ^ idx ν Q l) := hglt
      _ = w (expansionCoeff (Q l) g (idx ν Q l)) * ν (Q l) ^ idx ν Q l := by
        rw [expansionCoeff_eq_one hml hd0 hg hgd', map_one, one_mul, map_pow]
      _ ≤ augmentedValuationFun w (Q l) (ν (Q l)) g := le_augmentedValuationFun hml hd0 g _
  · rw [augmentedValuation_apply]
    refine map_eq_augmentedValuationFun hrf.map_eq_zero hQl hml hdl hlowQ
      fun i j hi hj hdvd => ?_
    have hfd : f.natDegree < idx ν Q l * (Q l).natDegree := by
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hi (expansionCoeff_zero _)
      rw [← hgd']
      exact natDegree_lt_natDegree hf0 hf
    have hbound : ∀ m, expansionCoeff (Q l) f m ≠ 0 → m < idx ν Q l := fun m hm => by
      by_contra hge
      push Not at hge
      exact hm (expansionCoeff_eq_zero_of_lt_mul hml
        (hfd.trans_le (Nat.mul_le_mul_right _ hge)))
    have hi' := hbound i hi
    have hj' := hbound j hj
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- **Case (V) of Proposition 7.5.19.** If `Q_l` is monic of degree `d_{l+1}` with the largest value and `e_l` is infinite, then `ν = [w; Q_l, ν(Q_l)]`, and each value lies in `Γ_{l+1}`. -/
theorem valueGroup_le_grp_of_idx_eq_zero {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (hQ : IsAdmissible ν Q l) {w : Valuation K[X] Γ₀} (hw : IsLevel ν Q l w)
    (hm : (Q l).Monic) (hd : (Q l).natDegree = deg ν Q l)
    (hleast : ∀ g : K[X], g.Monic → g.natDegree = deg ν Q l → ν (Q l) ≤ ν g)
    (h0 : idx ν Q l = 0) : valueGroup ν ≤ grp ν Q (l + 1) := by
  obtain ⟨φ₀, hm₀, hd₀, hlt₀, hlow₀⟩ := hw.exists_lt
  obtain ⟨-, -, hlowQ, -⟩ := keyPolynomial_of_map_le_of_natDegree_eq hw.le hm₀ hlt₀ hlow₀ hm
    (hd.trans hd₀.symm) (hleast φ₀ hm₀ hd₀)
  have hQ0 : ν (Q l) ≠ 0 := fun h => hm.ne_zero (hrf.map_eq_zero _ h)
  refine valueGroup_le_of_forall fun f hf => ?_
  have heq := map_eq_augmentedValuationFun hrf.map_eq_zero hQ hm hd hlowQ (f := f)
    fun i j _ _ hdvd => by
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      omega
  obtain ⟨j, hj⟩ := exists_eq_augmentedValuationFun (μ := w) (φ := Q l) (γ := ν (Q l)) f
  rw [← hj] at heq
  set a := expansionCoeff (Q l) f j
  have hwa : w a = ν a := (hlowQ a (degree_expansionCoeff_lt hm f j)).symm
  rw [hwa] at heq
  have ha : ν a ≠ 0 := fun h => hf (by rw [heq, h, zero_mul])
  have ha' : a ≠ 0 := fun h => ha (by rw [h, Valuation.map_zero])
  rw [valUnit_eq_mul_pow ha hQ0 heq]
  refine Subgroup.mul_mem _ (grp_le_grp_succ Q l (valUnit_mem_grp hrf.map_eq_zero hQ ?_ ha'))
    (Subgroup.pow_mem _ (valUnit_mem_grp_succ Q l) _)
  rw [← hd]
  exact natDegree_lt_natDegree ha' (degree_expansionCoeff_lt hm f j)

/-- The stable values of a family of augmentations by monic polynomials of degree `d_{l+1}` with values in `Γ_l` lie in `Γ_l`. -/
theorem mem_grp_of_isStable (hrf : ∀ f : K[X], ν f = 0 → f = 0) (hQ : IsAdmissible ν Q l)
    {w : Valuation K[X] Γ₀} {ι : Type*} [LinearOrder ι] (F : ContinuousFamily w ι)
    (hkd : ∀ i, (F.key i).natDegree = deg ν Q l) (hkv : ∀ i, F.value i = ν (F.key i))
    (hlowF : ∀ i (a : K[X]), a.degree < (F.key i).degree → ν a = w a)
    (hall : ∀ ψ : K[X], ψ.Monic → ψ.natDegree = deg ν Q l → valUnit ν ψ ∈ grp ν Q l)
    {g : K[X]} (hg : F.IsStable g) {u : Γ₀ˣ} (hu : (u : Γ₀) = F.stableValue g) :
    u ∈ grp ν Q l := by
  obtain ⟨i, hi⟩ := hg.exists_forall_eq
  have hval := hi i le_rfl
  rw [ContinuousFamily.val_apply] at hval
  obtain ⟨j, hj⟩ := exists_eq_augmentedValuationFun (μ := w) (φ := F.key i) (γ := F.value i) g
  have hmon := (F.keyPolynomial i).monic
  set a := expansionCoeff (F.key i) g j
  have hadeg := degree_expansionCoeff_lt hmon g j
  have heq : ν a * ν (F.key i) ^ j = u := by
    rw [hlowF i a hadeg, ← hkv, hj, hval, hu]
  have ha : ν a ≠ 0 := fun h => u.ne_zero (by rw [← heq, h, zero_mul])
  have ha' : a ≠ 0 := fun h => ha (by rw [h, Valuation.map_zero])
  have hk0 : ν (F.key i) ≠ 0 := fun h => hmon.ne_zero (hrf _ h)
  have hu' : u = valUnit ν a * valUnit ν (F.key i) ^ j := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_valUnit ha, coe_valUnit hk0, heq])
  rw [hu']
  refine Subgroup.mul_mem _ (valUnit_mem_grp hrf hQ ?_ ha') (Subgroup.pow_mem _ (hall _ hmon (hkd i)) _)
  rw [← hkd i]
  exact natDegree_lt_natDegree ha' hadeg

/-- **Lemma 7.5.21 (no limit step)**, in the language of the elementary chain. Let `Q_0, ..., Q_{l-1}` be admissible, with the invariant of the level `l`, and let no monic polynomial of degree `d_{l+1}` have the largest value (case (P) of Proposition 7.5.19). Then each polynomial is stable for the complete family of the degree `d_{l+1}`: the family has no limit key polynomial. The proof follows the handbook. A limit key polynomial `φ` of degree `D > d_{l+1}` gives a field `L` of degree `D` with one extension `w` of `v`. The values of `w` lie in `Γ_l`, of index `d_{l+1}` over `Γ_0`, and the residue field does not grow. This contradicts `e(w/v) f(w/v) = D`, the named hypothesis `LimitStepFacts`. -/
theorem completeFamily_forall_isStable {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (H : LimitStepFacts ν) (hQ : IsAdmissible ν Q l) {w : Valuation K[X] Γ₀}
    (hC : ∀ c, ν (C c) = w (C c)) (hle : ∀ f, ν f ≤ w f) {φ₀ : K[X]} (hm₀ : φ₀.Monic)
    (hd₀ : φ₀.natDegree = deg ν Q l) (hlt₀ : ν φ₀ < w φ₀)
    (hlow₀ : ∀ f : K[X], f.degree < φ₀.degree → ν f = w f)
    (hnot : ¬ ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = deg ν Q l ∧
      ∀ g : K[X], g.Monic → g.natDegree = deg ν Q l → ν ψ ≤ ν g) :
    ∀ f, (completeFamily hle hm₀ hlt₀ hlow₀).IsStable f := by
  have hnomax : ∀ ψ₀ : K[X], ψ₀.Monic → ψ₀.natDegree = φ₀.natDegree →
      ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = φ₀.natDegree ∧ ν ψ < ν ψ₀ := by
    intro ψ₀ h1 h2
    by_contra hc
    push Not at hc
    exact hnot ⟨ψ₀, h1, h2.trans hd₀, fun g hg hgd => hc g hg (hgd.trans hd₀.symm)⟩
  have hall : ∀ ψ : K[X], ψ.Monic → ψ.natDegree = deg ν Q l → valUnit ν ψ ∈ grp ν Q l := by
    intro ψ hψ hψd
    by_contra hmem
    exact hnot ⟨ψ, hψ, hψd, isLeast_of_valUnit_not_mem hrf.map_eq_zero hQ hψ hψd hmem⟩
  have := completeValues_nonempty (ν := ν) hm₀
  have := completeValues_noMaxOrder (ν := ν) hnomax
  set F := completeFamily hle hm₀ hlt₀ hlow₀
  obtain ⟨hν, hlowF⟩ := completeFamily_le (hle := hle) (hm := hm₀) (hlt := hlt₀) (hlow := hlow₀)
  by_contra hst
  push Not at hst
  obtain ⟨φ, hφ⟩ := ContinuousFamily.exists_isLimitKeyPolynomial hst
  have hkd : ∀ i, (F.key i).natDegree = φ₀.natDegree := fun i => (completeKey_spec i).2.1
  have hdlt : φ₀.natDegree < φ.natDegree := by
    obtain ⟨i⟩ := ‹Nonempty (completeValues ν φ₀)ᵒᵈ›
    refine lt_of_le_of_ne ((hkd i).symm.trans_le (hφ.natDegree_key_le i)) fun h => ?_
    exact hφ.not_isStable (completeFamily_isStable hφ.monic h.symm)
  have hdeg : ∀ i, (F.key i).natDegree < φ.natDegree := fun i => (hkd i).trans_lt hdlt
  have hres : ∀ g : K[X], g.degree < φ.degree → F.stableValue g = 1 →
      ∃ c : K, F.stableValue (g - C c) < 1 := by
    intro g hg h1
    rw [F.stableValue_eq_of_isStable hν hlowF (hφ.isStable_of_degree_lt hg)] at h1
    obtain ⟨c, hc⟩ := hrf.residue g 1 one_ne_zero (by rw [h1, Valuation.map_one])
    refine ⟨algebraMap k K c, ?_⟩
    have hdeg' : (g - C (algebraMap k K c)).degree < φ.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hg
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 hφ.natDegree_pos)))
    rw [F.stableValue_eq_of_isStable hν hlowF (hφ.isStable_of_degree_lt hdeg')]
    rwa [mul_one, Valuation.map_one] at hc
  have hindex := H.relIndex_eq w _ F hC hν hlowF φ hφ hdeg hrf.map_eq_zero hres
  have hS : Subgroup.closure {u : Γ₀ˣ | ∃ g : K[X], g.degree < φ.degree ∧
      (u : Γ₀) = F.stableValue g} ≤ grp ν Q l := by
    refine (Subgroup.closure_le _).2 fun u hu => ?_
    obtain ⟨g, hg, hug⟩ := hu
    exact mem_grp_of_isStable hrf.map_eq_zero hQ F (fun i => (hkd i).trans hd₀)
      (fun i => (completeKey_spec i).2.2.symm) hlowF hall (hφ.isStable_of_degree_lt hg) hug
  have hle' := Subgroup.relIndex_le_of_le_right hS
    (by rw [relIndex_grp]; exact hQ.deg_pos.ne')
  rw [hindex, relIndex_grp] at hle'
  omega

/-- **Case (P) of Proposition 7.5.19.** If no monic polynomial of degree `d_{l+1}` has the largest value, then each value lies in `Γ_l`. The complete family of the degree `d_{l+1}` reaches `ν` without a limit step (Lemma 7.5.21), and its stable values lie in `Γ_l`. -/
theorem valueGroup_le_grp_of_not_exists {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (H : LimitStepFacts ν) (hQ : IsAdmissible ν Q l) {w : Valuation K[X] Γ₀}
    (hw : IsLevel ν Q l w)
    (hnot : ¬ ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = deg ν Q l ∧
      ∀ g : K[X], g.Monic → g.natDegree = deg ν Q l → ν ψ ≤ ν g) :
    valueGroup ν ≤ grp ν Q l := by
  obtain ⟨φ₀, hm₀, hd₀, hlt₀, hlow₀⟩ := hw.exists_lt
  have hnomax : ∀ ψ₀ : K[X], ψ₀.Monic → ψ₀.natDegree = φ₀.natDegree →
      ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = φ₀.natDegree ∧ ν ψ < ν ψ₀ := by
    intro ψ₀ h1 h2
    by_contra hc
    push Not at hc
    exact hnot ⟨ψ₀, h1, h2.trans hd₀, fun g hg hgd => hc g hg (hgd.trans hd₀.symm)⟩
  have hall : ∀ ψ : K[X], ψ.Monic → ψ.natDegree = deg ν Q l → valUnit ν ψ ∈ grp ν Q l := by
    intro ψ hψ hψd
    by_contra hmem
    exact hnot ⟨ψ, hψ, hψd, isLeast_of_valUnit_not_mem hrf.map_eq_zero hQ hψ hψd hmem⟩
  have := completeValues_nonempty (ν := ν) hm₀
  have := completeValues_noMaxOrder (ν := ν) hnomax
  have hst := completeFamily_forall_isStable hrf H hQ hw.map_C hw.le hm₀ hd₀ hlt₀ hlow₀ hnot
  set F := completeFamily hw.le hm₀ hlt₀ hlow₀
  obtain ⟨hν, hlowF⟩ := completeFamily_le (hle := hw.le) (hm := hm₀) (hlt := hlt₀)
    (hlow := hlow₀)
  refine valueGroup_le_of_forall fun f hf => ?_
  refine mem_grp_of_isStable hrf.map_eq_zero hQ F
    (fun i => (completeKey_spec i).2.1.trans hd₀) (fun i => (completeKey_spec i).2.2.symm) hlowF
    hall (hst f) ?_
  rw [F.stableValue_eq_of_isStable hν hlowF (hst f), coe_valUnit hf]

end Level

section Chain

variable (ν) in
open Classical in
/-- A monic polynomial of degree `d` with the largest value, if there is one, and `0` otherwise. -/
noncomputable def pick (d : ℕ) : K[X] :=
  if h : ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = d ∧ ∀ g : K[X], g.Monic → g.natDegree = d → ν ψ ≤ ν g
  then h.choose else 0

theorem pick_spec {d : ℕ}
    (h : ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = d ∧ ∀ g : K[X], g.Monic → g.natDegree = d → ν ψ ≤ ν g) :
    (pick ν d).Monic ∧ (pick ν d).natDegree = d ∧
      ∀ g : K[X], g.Monic → g.natDegree = d → ν (pick ν d) ≤ ν g := by
  classical
  rw [pick, dite_eq_left h]
  exact h.choose_spec

variable (ν) in
/-- The state `(Γ_l, d_{l+1})` of the elementary chain at the level `l`. -/
noncomputable def state : ℕ → Subgroup Γ₀ˣ × ℕ
  | 0 => (constGroup ν, 1)
  | n + 1 =>
    ((state n).1 ⊔ Subgroup.zpowers (valUnit ν (pick ν (state n).2)),
      (state n).1.relIndex ((state n).1 ⊔ Subgroup.zpowers (valUnit ν (pick ν (state n).2))) *
        (state n).2)

variable (ν) in
/-- **The elementary chain** of Proposition 7.5.19. The polynomial of the level `l` is a monic polynomial of degree `d_{l+1}` with the largest value, if there is one. -/
noncomputable def elemSeq (n : ℕ) : K[X] :=
  pick ν (state ν n).2

theorem grp_elemSeq_and_deg (n : ℕ) :
    grp ν (elemSeq ν) n = (state ν n).1 ∧ deg ν (elemSeq ν) n = (state ν n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hg : grp ν (elemSeq ν) (n + 1) = (state ν (n + 1)).1 := by
      show grp ν (elemSeq ν) n ⊔ Subgroup.zpowers (valUnit ν (elemSeq ν n)) = _
      rw [ih.1]
      rfl
    refine ⟨hg, ?_⟩
    rw [deg_succ, idx, hg, ih.1, ih.2]
    rfl

theorem deg_elemSeq (n : ℕ) : deg ν (elemSeq ν) n = (state ν n).2 :=
  (grp_elemSeq_and_deg n).2

theorem elemSeq_eq (n : ℕ) : elemSeq ν n = pick ν (deg ν (elemSeq ν) n) := by
  rw [deg_elemSeq]
  rfl

/-- **Proposition 7.5.22, part 1 gives part 2.** In Setting RF, let `Γ_0` be finitely generated, and assume the named hypothesis `LimitStepFacts`. If the value group `Γ` is not finitely generated, then the elementary chain is an infinite admissible sequence. -/
theorem isAdmissible_elemSeq_of_not_fg {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (hC : (constGroup ν).FG) (H : LimitStepFacts ν) (hnfg : ¬ (valueGroup ν).FG) (l : ℕ) :
    IsAdmissible ν (elemSeq ν) l := by
  -- a value larger than `1`
  have ht : ∃ t : Γ₀, 1 < t := by
    by_contra h
    push Not at h
    refine hnfg ?_
    have hbot : valueGroup ν = ⊥ := by
      refine le_bot_iff.1 (valueGroup_le_of_forall fun f hf => ?_)
      rw [Subgroup.mem_bot]
      have h1 : valUnit ν f ≤ 1 := by
        rw [← Units.val_le_val, Units.val_one]
        exact h _
      have h2 : (valUnit ν f)⁻¹ ≤ 1 := by
        rw [← Units.val_le_val, Units.val_one]
        exact h _
      exact le_antisymm h1 (inv_le_one'.1 h2)
    rw [hbot]
    exact (Subgroup.fg_iff _).2 ⟨∅, Subgroup.closure_empty, Set.finite_empty⟩
  obtain ⟨t, ht⟩ := ht
  -- the chain does not stop
  have hstop : ∀ n, ¬ valueGroup ν ≤ grp ν (elemSeq ν) n := fun n h => by
    refine hnfg ?_
    rw [le_antisymm h (grp_le_valueGroup _ n)]
    exact grp_fg hC _ n
  have key : ∀ n, IsAdmissible ν (elemSeq ν) n ∧ ∃ w, IsLevel ν (elemSeq ν) n w := by
    intro n
    induction n with
    | zero =>
      exact ⟨⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
        exists_isLevel_zero hrf.map_eq_zero ht (elemSeq ν)⟩
    | succ n ih =>
      obtain ⟨hQ, w, hw⟩ := ih
      by_cases hex : ∃ ψ : K[X], ψ.Monic ∧ ψ.natDegree = deg ν (elemSeq ν) n ∧
          ∀ g : K[X], g.Monic → g.natDegree = deg ν (elemSeq ν) n → ν ψ ≤ ν g
      · have hspec := pick_spec hex
        rw [← elemSeq_eq] at hspec
        obtain ⟨hm, hd, hleast⟩ := hspec
        by_cases h0 : idx ν (elemSeq ν) n = 0
        · exact absurd (valueGroup_le_grp_of_idx_eq_zero hrf hQ hw hm hd hleast h0) (hstop _)
        · have hQ' := IsAdmissible.succ hQ hm hd hleast h0
          exact ⟨hQ', isLevel_succ hrf hQ' hw⟩
      · exact absurd (valueGroup_le_grp_of_not_exists hrf H hQ hw hex) (hstop _)
  exact (key l).1

/-- **Proposition 7.5.22, part 1 gives part 2.** In Setting RF, with `Γ_0` finitely generated and the named hypothesis `LimitStepFacts`, a value group that is not finitely generated gives an infinite admissible sequence. -/
theorem exists_isAdmissible_of_not_fg {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (hC : (constGroup ν).FG) (H : LimitStepFacts ν) (hnfg : ¬ (valueGroup ν).FG) :
    ∃ Q : ℕ → K[X], ∀ l, IsAdmissible ν Q l :=
  ⟨elemSeq ν, isAdmissible_elemSeq_of_not_fg hrf hC H hnfg⟩

/-- **Proposition 7.5.22, parts 1 and 2.** In Setting RF, with `Γ_0` finitely generated and the named hypothesis `LimitStepFacts`, the value group `Γ` is not finitely generated if and only if there is an infinite admissible sequence. -/
theorem not_fg_valueGroup_iff {k : Type*} [Field k] [Algebra k K] (hrf : IsRF ν k)
    (hC : (constGroup ν).FG) (H : LimitStepFacts ν) :
    ¬ (valueGroup ν).FG ↔ ∃ Q : ℕ → K[X], ∀ l, IsAdmissible ν Q l :=
  ⟨exists_isAdmissible_of_not_fg hrf hC H, fun ⟨_, hQ⟩ => (not_fg_valueGroup hrf hQ).2⟩

/-- **Proposition 7.5.22, parts 1 and 2, with monomials.** The same equivalence when `Γ_0` is filled by a family of monomials with a finitely generated group of exponents (Lemma 7.5.10 gives `ℤ^m`). -/
theorem not_fg_valueGroup_iff_of_isMonomialBasis {k : Type*} [Field k] [Algebra k K]
    {A : Type*} [CommGroup A] [Group.FG A] {u : A →* Kˣ} (hrf : IsRF ν k)
    (hu : IsMonomialBasis ν u) (H : LimitStepFacts ν) :
    ¬ (valueGroup ν).FG ↔ ∃ Q : ℕ → K[X], ∀ l, IsAdmissible ν Q l :=
  not_fg_valueGroup_iff hrf (constGroup_fg hu) H

end Chain

end T3CaseAInfinite

end Singularity
