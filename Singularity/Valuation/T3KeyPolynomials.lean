/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CaseAInfinite

/-!
# The elementary chain of key polynomials and its three cases (box B2.2 of Target T3)

This file is part of the Lean work on Target T3 (milestone S11, issue #673), item B2.2 of box B2: the property M of `E = k(x, t)` in case (a) of Theorem 3.47.2 of Volume 9 (Theorem 7.5.30). It proves Proposition 7.5.19 of Volume 9 of the handbook (Proposition 3.46.11), the elementary chain: the construction of the admissible sequence, the three outcomes (V), (A) and (P), the fact that the outcome, the length and the data do not depend on the choices, and the consequences for the values in each case. It also proves the three cases of Theorem 3.46.15 by the value group (Proposition 7.5.22 and the consequences of Lemma 7.5.21, Lemma 3.46.13).

## The setting

We use the setting of `Singularity.T3AdmissibleSequence`: `K` is a field (the field `K_0` of Setting RF), and `ν` is a valuation of `K[X]` with multiplicative values. So the largest value of the handbook is the least value here. The polynomial `Q j` of Lean is `Q_{j+1}` of the handbook, `deg ν Q l` is `d_{l+1}`, `grp ν Q l` is `Γ_l`, and `idx ν Q l` is `e_{l+1}`. The index is `0` if it is infinite.

## Main definitions

* `IsMaxMonic ν d ψ`: `ψ` is monic of degree `d`, and `ν(ψ) = max S(d)`.
* `IsCaseV ν Q l`: case (V) of Proposition 7.5.19. The sequence `Q 0, ..., Q (l - 1)` is admissible, `Q l` has the largest value in `S(d_{l+1})`, and the index `e_{l+1}` is infinite.
* `IsCaseA ν Q`: case (A). The sequence `Q` is an infinite admissible sequence.
* `IsCaseP ν Q l`: case (P). The sequence `Q 0, ..., Q (l - 1)` is admissible, and `S(d_{l+1})` has no largest value.

## Main results

* `exists_cases`: Proposition 7.5.19, existence. One of the cases (V), (A) and (P) occurs.
* `map_eq_of_isAdmissible`, `grp_eq_of_isAdmissible`, `idx_eq_of_isAdmissible`, `deg_eq_of_isAdmissible`: the data `γ_j`, `Γ_j`, `e_j` and `d_j` do not depend on the choice of the `Q_j`.
* `IsCaseV.not_isAdmissible_succ`, `IsCaseP.not_isAdmissible_succ`: in cases (V) and (P) at level `l` there is no admissible sequence of length `l + 1`.
* `not_isCaseV_of_isCaseA`, `not_isCaseP_of_isCaseA`, `not_isCaseP_of_isCaseV`: the three cases exclude each other.
* `IsCaseV.length_eq`, `IsCaseP.length_eq`: the length `l` does not depend on the choices.
* `IsCaseV.zpow_not_mem_grp`, `IsCaseV.zpow_not_mem_constGroup`: in case (V), `γ_{l+1} ∉ ℚΓ_l` and `γ_{l+1} ∉ ℚΓ_0`.
* `IsCaseV.exists_valUnit_eq`, `IsCaseV.valueGroup_le`, `IsCaseV.grp_inf_zpowers`: in case (V), the value of each `f ≠ 0` is `a γ_{l+1}^j` with `a ∈ Γ_l` and `j ≥ 0`, and `Γ = Γ_l ⊕ ℤγ_{l+1}`.
* `IsCaseP.valUnit_mem_grp`: in case (P), `S(d_{l+1}) ⊆ Γ_l`.
* `exists_pow_mem_constGroup`: for an admissible sequence, `Γ_l ⊆ ℚΓ_0`.
* `IsCaseA.grp_lt_grp_succ`, `IsCaseA.lt_deg`, `IsCaseA.exists_pow_mem_constGroup`, `IsCaseA.not_fg_valueGroup`: in case (A), the chain of the `Γ_l` is strictly increasing, `d_l → ∞`, `Γ ⊂ ℚΓ_0`, and `Γ` is not finitely generated.
* `exists_isLevel`: the invariant of the level `l` of the elementary chain (the induction of Lemma 7.5.21).
* `IsCaseV.valueGroup_eq`, `IsCaseP.valueGroup_eq`: Theorem 3.46.15, `Γ = Γ_{l+1}` in case (V) and `Γ = Γ_l` in case (P).
* `IsCaseV.fg`, `IsCaseP.fg`: in cases (V) and (P), `Γ` is finitely generated if `Γ_0` is.
* `exists_isCaseA_iff_not_fg`, `exists_isCaseV_iff`, `exists_isCaseP_iff`: Theorem 3.46.15 and Proposition 7.5.22. Case (A) occurs if and only if `Γ` is not finitely generated; case (V) if and only if some value is not in `ℚΓ_0`; case (P) if and only if `Γ` is finitely generated and `Γ ⊆ ℚΓ_0`.

## The proof

The proof follows the handbook. The groups `Γ_j`, the indices and the degrees depend only on the values `ν(Q_i)` for `i < j` (`grp_congr`, `idx_congr`, `deg_congr`). So a change of `Q` at the places `j ≥ l` does not change the admissibility of length `l`. The construction `Singularity.T3CaseAInfinite.elemSeq ν` chooses in each degree a monic polynomial with the largest value if there is one. If neither (V) nor (P) occurs, then it is admissible of each length by induction, so it is an infinite admissible sequence. In case (P), the complete family of the degree `d_{l+1}` reaches `ν` without a limit step (Lemma 7.5.21, `Singularity.T3CaseAInfinite.valueGroup_le_grp_of_not_exists`), so `Γ = Γ_l`. For the independence of the choices, two admissible sequences of length `l` have the same values: by induction, the degrees `d_{j+1}` agree, and both `ν(Q_j)` and `ν(Q'_j)` are the largest value of `S(d_{j+1})`.

## Comparison with the handbook

Case (V) of the handbook asks that `γ_{l+1} ∉ ℚΓ_0`. Here case (V) asks that the index `e_{l+1}` is infinite, that is `γ_{l+1} ∉ ℚΓ_l`. The two conditions are equivalent, because `Γ_l ⊆ ℚΓ_0` (`exists_pow_mem_constGroup`, and `IsCaseV.zpow_not_mem_constGroup` for one direction). The minimum rule of case (V) is proved in the form that the handbook uses for the value group: the value of `f` is `a γ_{l+1}^j` with `a ∈ Γ_l`. The proof divides by `Q_l` with remainder and uses induction on the degree, in place of the full `Q_{l+1}`-expansion. The claim that `Γ` is free of rank `m + 1` needs Lemma 7.5.10 (Lemma 3.46.2), which is not proved here.

## The scope of the result

* Lemma 7.5.20 (Lemma 3.46.12, the coefficients in `L_0`) is not proved here. It is proved for a valuation of rank one in `Singularity.T3RFKeyChain`.
* Case (P) of Theorem 3.46.15 (`IsCaseP.valueGroup_le` and the results that use it) uses the named hypothesis `Singularity.T3CaseAInfinite.LimitStepFacts`. It holds three results of the literature that Lemma 7.5.21 (Lemma 3.46.13) quotes: [Nar21, Proposition 3.5], [NN, Section 7] (Theorem 7.5.13) and the theorem of Kuhlmann [Kuh10, Theorem 1.1] (Theorem 7.5.11, Theorem 3.46.3). This is item B2.3 of box B2: no new named hypothesis is added for it.
* The ranks of Theorem 3.46.15 (`Γ` free of rank `m` or `m + 1`) are not stated. The cases are stated with `ℚΓ_0` in place of the rank.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5 (Theorem 7.5.11, Definition 7.5.15, Lemma 7.5.17, Proposition 7.5.19, Lemma 7.5.21 and Proposition 7.5.22). These restate Theorem 3.46.3, Definition 3.46.7, Lemma 3.46.9, Proposition 3.46.11, Lemma 3.46.13 and Theorem 3.46.15 of Section 3.46.
* [NN] E. Nart and J. Novacoski, the theorem on limit key polynomials quoted in Theorem 7.5.13 of Volume 9.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
* [Nar21] E. Nart, MacLane-Vaquié chains of valuations on a polynomial ring, arXiv 1911.01714.
-/

namespace Singularity

namespace T3KeyPolynomials

open Polynomial T3AdmissibleSequence

universe u

variable {K : Type*} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]

/-! ### The cases of Proposition 7.5.19 -/

section Defs

variable (ν : Valuation K[X] Γ₀)

/-- The polynomial `ψ` is monic of degree `d`, and its value is the largest value `max S(d)` of a monic polynomial of degree `d` (the least value in multiplicative notation). -/
def IsMaxMonic (d : ℕ) (ψ : K[X]) : Prop :=
  ψ.Monic ∧ ψ.natDegree = d ∧ ∀ g : K[X], g.Monic → g.natDegree = d → ν ψ ≤ ν g

/-- **Case (V) of Proposition 7.5.19** (Proposition 3.46.11). The sequence `Q 0, ..., Q (l - 1)` is admissible, `Q l` is monic of degree `d_{l+1}` with the value `max S(d_{l+1})`, and the index `e_{l+1}` of `Γ_l` in `Γ_l + ℤγ_{l+1}` is infinite. -/
def IsCaseV (Q : ℕ → K[X]) (l : ℕ) : Prop :=
  IsAdmissible ν Q l ∧ IsMaxMonic ν (deg ν Q l) (Q l) ∧ idx ν Q l = 0

/-- **Case (A) of Proposition 7.5.19** (Proposition 3.46.11). The sequence `Q` is an infinite admissible sequence. -/
def IsCaseA (Q : ℕ → K[X]) : Prop :=
  ∀ l, IsAdmissible ν Q l

/-- **Case (P) of Proposition 7.5.19** (Proposition 3.46.11). The sequence `Q 0, ..., Q (l - 1)` is admissible, and the set `S(d_{l+1})` of the values of the monic polynomials of degree `d_{l+1}` has no largest element. -/
def IsCaseP (Q : ℕ → K[X]) (l : ℕ) : Prop :=
  IsAdmissible ν Q l ∧ ∀ ψ : K[X], ¬ IsMaxMonic ν (deg ν Q l) ψ

end Defs

variable {ν : Valuation K[X] Γ₀}

/-! ### The data depend only on the values -/

section Congr

theorem valUnit_congr {f g : K[X]} (h : ν f = ν g) : valUnit ν f = valUnit ν g := by
  by_cases h0 : ν g = 0
  · have hf : ν f = 0 := h.trans h0
    simp [valUnit, h0, hf]
  · rw [valUnit_eq_iff (by rwa [h]), h, coe_valUnit h0]

/-- The group `Γ_j` depends only on the values `ν(Q_i)` for `i < j`. -/
theorem grp_congr {Q Q' : ℕ → K[X]} {j : ℕ} (h : ∀ i < j, ν (Q i) = ν (Q' i)) :
    grp ν Q j = grp ν Q' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e1 : grp ν Q (j + 1) = grp ν Q j ⊔ Subgroup.zpowers (valUnit ν (Q j)) := rfl
    have e2 : grp ν Q' (j + 1) = grp ν Q' j ⊔ Subgroup.zpowers (valUnit ν (Q' j)) := rfl
    rw [e1, e2, ih fun i hi => h i (hi.trans j.lt_succ_self), valUnit_congr (h j j.lt_succ_self)]

/-- The index `e_{j+1}` depends only on the values `ν(Q_i)` for `i ≤ j`. -/
theorem idx_congr {Q Q' : ℕ → K[X]} {j : ℕ} (h : ∀ i ≤ j, ν (Q i) = ν (Q' i)) :
    idx ν Q j = idx ν Q' j := by
  unfold idx
  rw [grp_congr fun i hi => h i hi.le, grp_congr fun i hi => h i (Nat.lt_succ_iff.1 hi)]

/-- The degree `d_{j+1}` depends only on the values `ν(Q_i)` for `i < j`. -/
theorem deg_congr {Q Q' : ℕ → K[X]} {j : ℕ} (h : ∀ i < j, ν (Q i) = ν (Q' i)) :
    deg ν Q j = deg ν Q' j := by
  induction j with
  | zero => rw [deg_zero, deg_zero]
  | succ j ih =>
    rw [deg_succ, deg_succ, idx_congr fun i hi => h i (Nat.lt_succ_of_le hi),
      ih fun i hi => h i (hi.trans j.lt_succ_self)]

/-- Admissibility of length `l` depends only on `Q 0, ..., Q (l - 1)`. -/
theorem isAdmissible_congr {Q Q' : ℕ → K[X]} {l : ℕ} (h : ∀ i < l, Q i = Q' i)
    (hQ : IsAdmissible ν Q l) : IsAdmissible ν Q' l := by
  have hdeg : ∀ j < l, deg ν Q j = deg ν Q' j := fun j hj =>
    deg_congr fun i hi => by rw [h i (hi.trans hj)]
  have hidx : ∀ j < l, idx ν Q j = idx ν Q' j := fun j hj =>
    idx_congr fun i hi => by rw [h i (lt_of_le_of_lt hi hj)]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← h j hj]
    exact hQ.monic j hj
  · rw [← h j hj, ← hdeg j hj]
    exact hQ.natDegree_eq j hj
  · intro g hg hgd
    rw [← h j hj]
    exact hQ.isLeast j hj g hg (by rw [hgd, hdeg j hj])
  · rw [← hidx j hj]
    exact hQ.idx_ne_zero j hj

theorem isAdmissible_zero (Q : ℕ → K[X]) : IsAdmissible ν Q 0 :=
  ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j),
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- An admissible sequence of length `l + 1` is an admissible sequence of length `l` with a next polynomial `Q l` of the largest value in `S(d_{l+1})` and a finite index `e_{l+1}`. -/
theorem isAdmissible_succ_iff {Q : ℕ → K[X]} {l : ℕ} :
    IsAdmissible ν Q (l + 1) ↔
      IsAdmissible ν Q l ∧ IsMaxMonic ν (deg ν Q l) (Q l) ∧ idx ν Q l ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.mono l.le_succ, ⟨h.monic l l.lt_succ_self, h.natDegree_eq l l.lt_succ_self,
      h.isLeast l l.lt_succ_self⟩, h.idx_ne_zero l l.lt_succ_self⟩
  · rintro ⟨h, ⟨hm, hd, hl⟩, hi⟩
    exact T3CaseAInfinite.IsAdmissible.succ h hm hd hl hi

end Congr

/-! ### Existence -/

section Existence

/-- **Proposition 7.5.19, existence** (Proposition 3.46.11). One of the cases (V), (A) and (P) occurs. The proof uses the elementary chain `Singularity.T3CaseAInfinite.elemSeq`, which takes in each degree a monic polynomial with the largest value if there is one. If neither (V) nor (P) occurs, then the chain is admissible of each length by induction. -/
theorem exists_cases (ν : Valuation K[X] Γ₀) :
    (∃ Q l, IsCaseV ν Q l) ∨ (∃ Q, IsCaseA ν Q) ∨ (∃ Q l, IsCaseP ν Q l) := by
  by_contra hcon
  simp only [not_or, not_exists] at hcon
  obtain ⟨hV, hA, hP⟩ := hcon
  refine hA (T3CaseAInfinite.elemSeq ν) fun n => ?_
  induction n with
  | zero => exact isAdmissible_zero _
  | succ n ih =>
    have hex : ∃ ψ, IsMaxMonic ν (deg ν (T3CaseAInfinite.elemSeq ν) n) ψ := by
      by_contra h
      exact hP _ n ⟨ih, fun ψ hψ => h ⟨ψ, hψ⟩⟩
    have hspec := T3CaseAInfinite.pick_spec hex
    rw [← T3CaseAInfinite.elemSeq_eq] at hspec
    obtain ⟨hm, hd, hl⟩ := hspec
    by_cases h0 : idx ν (T3CaseAInfinite.elemSeq ν) n = 0
    · exact (hV _ n ⟨ih, ⟨hm, hd, hl⟩, h0⟩).elim
    · exact T3CaseAInfinite.IsAdmissible.succ ih hm hd hl h0

end Existence

/-! ### The data do not depend on the choices -/

section Canonical

variable {Q Q' : ℕ → K[X]} {l : ℕ}

/-- **Proposition 7.5.19, the values are canonical.** Two admissible sequences of length `l` have the same values `γ_{j+1} = ν(Q_j)` for `j < l`. -/
theorem map_eq_of_isAdmissible (hQ : IsAdmissible ν Q l) (hQ' : IsAdmissible ν Q' l) :
    ∀ j < l, ν (Q j) = ν (Q' j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hdeg : deg ν Q j = deg ν Q' j := deg_congr fun i hi => ih i hi (hi.trans hj)
    exact le_antisymm
      (hQ.isLeast j hj _ (hQ'.monic j hj) (by rw [hQ'.natDegree_eq j hj, hdeg]))
      (hQ'.isLeast j hj _ (hQ.monic j hj) (by rw [hQ.natDegree_eq j hj, hdeg]))

/-- **Proposition 7.5.19, the groups are canonical.** Two admissible sequences of length `l` have the same groups `Γ_j` for `j ≤ l`. -/
theorem grp_eq_of_isAdmissible (hQ : IsAdmissible ν Q l) (hQ' : IsAdmissible ν Q' l) {j : ℕ}
    (hj : j ≤ l) : grp ν Q j = grp ν Q' j :=
  grp_congr fun i hi => map_eq_of_isAdmissible hQ hQ' i (lt_of_lt_of_le hi hj)

/-- **Proposition 7.5.19, the indices are canonical.** Two admissible sequences of length `l` have the same indices `e_{j+1}` for `j < l`. -/
theorem idx_eq_of_isAdmissible (hQ : IsAdmissible ν Q l) (hQ' : IsAdmissible ν Q' l) {j : ℕ}
    (hj : j < l) : idx ν Q j = idx ν Q' j :=
  idx_congr fun i hi => map_eq_of_isAdmissible hQ hQ' i (lt_of_le_of_lt hi hj)

/-- **Proposition 7.5.19, the degrees are canonical.** Two admissible sequences of length `l` have the same degrees `d_{j+1}` for `j ≤ l`. -/
theorem deg_eq_of_isAdmissible (hQ : IsAdmissible ν Q l) (hQ' : IsAdmissible ν Q' l) {j : ℕ}
    (hj : j ≤ l) : deg ν Q j = deg ν Q' j :=
  deg_congr fun i hi => map_eq_of_isAdmissible hQ hQ' i (lt_of_lt_of_le hi hj)

/-- In case (V) at level `l` there is no admissible sequence of length `l + 1`: its index `e_{l+1}` would be the infinite index of case (V). -/
theorem IsCaseV.not_isAdmissible_succ (hV : IsCaseV ν Q l) (hQ' : IsAdmissible ν Q' (l + 1)) :
    False := by
  obtain ⟨hQ, hmax, h0⟩ := hV
  have hQ'l := hQ'.mono l.le_succ
  have hvals := map_eq_of_isAdmissible hQ hQ'l
  have hdeg : deg ν Q l = deg ν Q' l := deg_eq_of_isAdmissible hQ hQ'l le_rfl
  have hl : ν (Q l) = ν (Q' l) := le_antisymm
    (hmax.2.2 _ (hQ'.monic l l.lt_succ_self) (by rw [hQ'.natDegree_eq l l.lt_succ_self, hdeg]))
    (hQ'.isLeast l l.lt_succ_self _ hmax.1 (by rw [hmax.2.1, hdeg]))
  have hidx : idx ν Q l = idx ν Q' l := idx_congr fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    exacts [hvals i hi, hl]
  exact hQ'.idx_ne_zero l l.lt_succ_self (by rw [← hidx, h0])

/-- In case (P) at level `l` there is no admissible sequence of length `l + 1`: its polynomial `Q'_l` would have the largest value in `S(d_{l+1})`. -/
theorem IsCaseP.not_isAdmissible_succ (hP : IsCaseP ν Q l) (hQ' : IsAdmissible ν Q' (l + 1)) :
    False := by
  have hdeg : deg ν Q l = deg ν Q' l := deg_eq_of_isAdmissible hP.1 (hQ'.mono l.le_succ) le_rfl
  refine hP.2 (Q' l) ⟨hQ'.monic l l.lt_succ_self, ?_, fun g hg hgd => ?_⟩
  · rw [hQ'.natDegree_eq l l.lt_succ_self, hdeg]
  · exact hQ'.isLeast l l.lt_succ_self g hg (by rw [hgd, hdeg])

/-- **Proposition 7.5.19, the cases exclude each other: (A) and (V).** -/
theorem not_isCaseV_of_isCaseA (hA : IsCaseA ν Q') : ¬ IsCaseV ν Q l := fun hV =>
  hV.not_isAdmissible_succ (hA (l + 1))

/-- **Proposition 7.5.19, the cases exclude each other: (A) and (P).** -/
theorem not_isCaseP_of_isCaseA (hA : IsCaseA ν Q') : ¬ IsCaseP ν Q l := fun hP =>
  hP.not_isAdmissible_succ (hA (l + 1))

/-- **Proposition 7.5.19, the cases exclude each other: (V) and (P).** -/
theorem not_isCaseP_of_isCaseV {l' : ℕ} (hV : IsCaseV ν Q l) : ¬ IsCaseP ν Q' l' := fun hP => by
  rcases lt_trichotomy l l' with h | rfl | h
  · exact hV.not_isAdmissible_succ (hP.1.mono h)
  · have hdeg : deg ν Q l = deg ν Q' l := deg_eq_of_isAdmissible hV.1 hP.1 le_rfl
    exact hP.2 (Q l) (hdeg ▸ hV.2.1)
  · exact hP.not_isAdmissible_succ (hV.1.mono h)

/-- **Proposition 7.5.19, the length is canonical in case (V).** -/
theorem IsCaseV.length_eq {l' : ℕ} (hV : IsCaseV ν Q l) (hV' : IsCaseV ν Q' l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · exact (hV.not_isAdmissible_succ (hV'.1.mono h)).elim
  · exact h
  · exact (hV'.not_isAdmissible_succ (hV.1.mono h)).elim

/-- **Proposition 7.5.19, the length is canonical in case (P).** -/
theorem IsCaseP.length_eq {l' : ℕ} (hP : IsCaseP ν Q l) (hP' : IsCaseP ν Q' l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · exact (hP.not_isAdmissible_succ (hP'.1.mono h)).elim
  · exact h
  · exact (hP'.not_isAdmissible_succ (hP.1.mono h)).elim

/-- **Proposition 7.5.19, the value `γ_{l+1}` is canonical in case (V).** -/
theorem IsCaseV.map_eq {l' : ℕ} (hV : IsCaseV ν Q l) (hV' : IsCaseV ν Q' l') :
    ν (Q l) = ν (Q' l') := by
  obtain rfl := hV.length_eq hV'
  have hdeg : deg ν Q l = deg ν Q' l := deg_eq_of_isAdmissible hV.1 hV'.1 le_rfl
  exact le_antisymm (hV.2.1.2.2 _ hV'.2.1.1 (by rw [hV'.2.1.2.1, hdeg]))
    (hV'.2.1.2.2 _ hV.2.1.1 (by rw [hV.2.1.2.1, hdeg]))

end Canonical

/-! ### The values in each case -/

section Values

variable {Q : ℕ → K[X]} {l : ℕ}

/-- **Proposition 7.5.19, `Γ_l ⊆ ℚΓ_0`.** For an admissible sequence of length `l`, each element of `Γ_l` has a positive power in `Γ_0`. -/
theorem exists_pow_mem_constGroup (hQ : IsAdmissible ν Q l) {x : Γ₀ˣ} (hx : x ∈ grp ν Q l) :
    ∃ n : ℕ, 0 < n ∧ x ^ n ∈ constGroup ν := by
  induction l generalizing x with
  | zero => exact ⟨1, one_pos, by simpa using hx⟩
  | succ l ih =>
    have he := hQ.idx_ne_zero l l.lt_succ_self
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    have hmem : (y * valUnit ν (Q l) ^ k) ^ idx ν Q l ∈ grp ν Q l := by
      rw [mul_pow]
      refine Subgroup.mul_mem _ (Subgroup.pow_mem _ hy _) ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      exact Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact pow_idx_mem Q l) k
    obtain ⟨n, hn, hn'⟩ := ih (hQ.mono l.le_succ) hmem
    exact ⟨idx ν Q l * n, Nat.mul_pos (Nat.pos_of_ne_zero he) hn, by rwa [pow_mul]⟩

/-- **Proposition 7.5.19, case (V): `γ_{l+1} ∉ ℚΓ_l`.** In case (V) no nonzero power of `γ_{l+1}` lies in `Γ_l`. -/
theorem IsCaseV.zpow_not_mem_grp (hV : IsCaseV ν Q l) {n : ℤ} (hn : n ≠ 0) :
    valUnit ν (Q l) ^ n ∉ grp ν Q l := fun h => by
  rw [zpow_mem_grp_iff, hV.2.2, Nat.cast_zero, zero_dvd_iff] at h
  exact hn h

/-- **Proposition 7.5.19, case (V): `γ_{l+1} ∉ ℚΓ_0`.** In case (V) no nonzero power of `γ_{l+1}` lies in `Γ_0`. -/
theorem IsCaseV.zpow_not_mem_constGroup (hV : IsCaseV ν Q l) {n : ℤ} (hn : n ≠ 0) :
    valUnit ν (Q l) ^ n ∉ constGroup ν := fun h =>
  hV.zpow_not_mem_grp hn (constGroup_le_grp Q l h)

/-- **Proposition 7.5.19, case (V): the minimum rule.** In case (V), the value of each nonzero `f` is `a γ_{l+1}^j` with `a ∈ Γ_l` and `j ≥ 0`. The proof divides `f` by `Q_l` with remainder: `f = r + Q_l q` with `deg r < d_{l+1}`. The value of `r` lies in `Γ_l` (Lemma 7.5.16, part 3), and the value of `Q_l q` is `a γ_{l+1}^{j+1}`, which is not in `Γ_l`. So the two values are different, and the value of `f` is one of them. -/
theorem IsCaseV.exists_valUnit_eq (hrf : ∀ f : K[X], ν f = 0 → f = 0) (hV : IsCaseV ν Q l) :
    ∀ f : K[X], f ≠ 0 → ∃ a ∈ grp ν Q l, ∃ j : ℕ, valUnit ν f = a * valUnit ν (Q l) ^ j := by
  have hmon : (Q l).Monic := hV.2.1.1
  have hd : (Q l).natDegree = deg ν Q l := hV.2.1.2.1
  have hdpos : 0 < (Q l).natDegree := hd ▸ hV.1.deg_pos
  have hQ0 : ν (Q l) ≠ 0 := fun h => hmon.ne_zero (hrf _ h)
  suffices H : ∀ n, ∀ f : K[X], f.natDegree = n → f ≠ 0 →
      ∃ a ∈ grp ν Q l, ∃ j : ℕ, valUnit ν f = a * valUnit ν (Q l) ^ j from
    fun f hf => H _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    have hfqr : f.modByMonic (Q l) + Q l * (f.divByMonic (Q l)) = f := modByMonic_add_div f (Q l)
    have hr : (f.modByMonic (Q l)).natDegree < deg ν Q l := by
      by_cases hr0 : f.modByMonic (Q l) = 0
      · rw [hr0, natDegree_zero]
        exact hV.1.deg_pos
      · rw [← hd]
        exact natDegree_lt_natDegree hr0 (degree_modByMonic_lt f hmon)
    by_cases hq : f.divByMonic (Q l) = 0
    · rw [hq, mul_zero, add_zero] at hfqr
      refine ⟨valUnit ν f, ?_, 0, by rw [pow_zero, mul_one]⟩
      rw [← hfqr] at hf ⊢
      exact valUnit_mem_grp hrf hV.1 hr hf
    · have hnd : (Q l).natDegree ≤ n := by
        by_contra hlt
        push Not at hlt
        refine hq ((divByMonic_eq_zero_iff hmon).2 ?_)
        rw [degree_eq_natDegree hf, degree_eq_natDegree hmon.ne_zero, hn]
        exact_mod_cast hlt
      have hqd : (f.divByMonic (Q l)).natDegree = n - (Q l).natDegree := by
        rw [natDegree_divByMonic f hmon, hn]
      obtain ⟨a, ha, j, hj⟩ := ih _ (by omega) (f.divByMonic (Q l)) hqd hq
      have hq0 : ν (f.divByMonic (Q l)) ≠ 0 := fun h => hq (hrf _ h)
      have hprod : valUnit ν (Q l * (f.divByMonic (Q l))) = a * valUnit ν (Q l) ^ (j + 1) := by
        rw [valUnit_mul hQ0 hq0, hj, pow_succ]
        ac_rfl
      by_cases hr0 : f.modByMonic (Q l) = 0
      · rw [hr0, zero_add] at hfqr
        exact ⟨a, ha, j + 1, by rw [← hfqr, hprod]⟩
      · have hrmem : valUnit ν (f.modByMonic (Q l)) ∈ grp ν Q l := valUnit_mem_grp hrf hV.1 hr hr0
        have hne : ν (f.modByMonic (Q l)) ≠ ν (Q l * (f.divByMonic (Q l))) := by
          intro heq
          have h1 := valUnit_congr heq
          rw [hprod] at h1
          have h2 : valUnit ν (Q l) ^ ((j + 1 : ℕ) : ℤ) ∈ grp ν Q l := by
            rw [zpow_natCast]
            have : valUnit ν (Q l) ^ (j + 1) = a⁻¹ * valUnit ν (f.modByMonic (Q l)) := by
              rw [h1, inv_mul_cancel_left]
            rw [this]
            exact Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hrmem
          exact hV.zpow_not_mem_grp (by omega) h2
        have hval := Valuation.map_add_of_distinct_val (v := ν) hne
        rw [hfqr] at hval
        rcases max_choice (ν (f.modByMonic (Q l))) (ν (Q l * (f.divByMonic (Q l)))) with h | h
        · rw [h] at hval
          exact ⟨valUnit ν (f.modByMonic (Q l)), hrmem, 0, by rw [valUnit_congr hval, pow_zero, mul_one]⟩
        · rw [h] at hval
          exact ⟨a, ha, j + 1, by rw [valUnit_congr hval, hprod]⟩

/-- **Proposition 7.5.19, case (V): `Γ = Γ_l + ℤγ_{l+1}`.** In case (V) each value lies in `Γ_{l+1}`. -/
theorem IsCaseV.valueGroup_le (hrf : ∀ f : K[X], ν f = 0 → f = 0) (hV : IsCaseV ν Q l) :
    valueGroup ν ≤ grp ν Q (l + 1) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x ⟨f, hf⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact x.ne_zero hf
  have hx : valUnit ν f = x := by
    rw [valUnit_eq_iff (hf ▸ x.ne_zero)]
    exact hf.symm
  obtain ⟨a, ha, j, hj⟩ := hV.exists_valUnit_eq hrf f hf0
  rw [← hx, hj]
  exact Subgroup.mul_mem _ (grp_le_grp_succ Q l ha)
    (Subgroup.pow_mem _ (valUnit_mem_grp_succ Q l) j)

/-- **Proposition 7.5.19, case (V): the sum `Γ_l + ℤγ_{l+1}` is direct.** -/
theorem IsCaseV.grp_inf_zpowers (hV : IsCaseV ν Q l) :
    grp ν Q l ⊓ Subgroup.zpowers (valUnit ν (Q l)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_inf] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx2
  by_cases hn : n = 0
  · rw [Subgroup.mem_bot, hn, zpow_zero]
  · exact absurd hx1 (hV.zpow_not_mem_grp hn)

/-- **Proposition 7.5.19, case (P): `S(d_{l+1}) ⊆ Γ_l`.** In case (P) at level `l`, the value of each monic polynomial of degree `d_{l+1}` lies in `Γ_l` (Lemma 7.5.17, part 2). -/
theorem IsCaseP.valUnit_mem_grp (hrf : ∀ f : K[X], ν f = 0 → f = 0) (hP : IsCaseP ν Q l)
    {g : K[X]} (hg : g.Monic) (hgd : g.natDegree = deg ν Q l) : valUnit ν g ∈ grp ν Q l := by
  by_contra h
  exact hP.2 g ⟨hg, hgd, isLeast_of_valUnit_not_mem hrf hP.1 hg hgd h⟩

variable {k : Type*} [Field k] [Algebra k K]

/-- **Proposition 7.5.19, case (A): the groups increase strictly.** In case (A), `Γ_l ⊊ Γ_{l+1}`. -/
theorem IsCaseA.grp_lt_grp_succ (hrf : IsRF ν k) (hA : IsCaseA ν Q) (l : ℕ) :
    grp ν Q l < grp ν Q (l + 1) := by
  refine lt_of_le_of_ne (grp_le_grp_succ Q l) fun h => ?_
  have hQ := hA (l + 1)
  have hnot := valUnit_not_mem_of_isLeast hrf (hA l) (hQ.monic l l.lt_succ_self)
    (hQ.natDegree_eq l l.lt_succ_self) (hQ.isLeast l l.lt_succ_self)
  exact hnot (h ▸ valUnit_mem_grp_succ Q l)

/-- **Proposition 7.5.19, case (A): `d_l → ∞`.** In case (A), `l < d_{l+1}`. -/
theorem IsCaseA.lt_deg (hrf : IsRF ν k) (hA : IsCaseA ν Q) (l : ℕ) : l < deg ν Q l := by
  induction l with
  | zero => simp
  | succ l ih =>
    exact (Nat.succ_le_of_lt ih).trans_lt (deg_lt_deg_succ hrf (hA (l + 1)) l.lt_succ_self)

/-- **Proposition 7.5.19, case (A): `Γ ⊂ ℚΓ_0`.** In case (A), each value of a nonzero polynomial has a positive power in `Γ_0`. -/
theorem IsCaseA.exists_pow_mem_constGroup (hrf : IsRF ν k) (hA : IsCaseA ν Q) {f : K[X]}
    (hf : f ≠ 0) : ∃ n : ℕ, 0 < n ∧ valUnit ν f ^ n ∈ constGroup ν := by
  obtain ⟨l, hl⟩ := (not_fg_valueGroup hrf hA).1 f hf
  exact T3KeyPolynomials.exists_pow_mem_constGroup (hA l) hl

/-- **Proposition 7.5.19, case (A): `Γ` is not finitely generated.** In case (A), each value lies in some `Γ_l`, and the value group is not finitely generated (`Singularity.T3AdmissibleSequence.not_fg_valueGroup`). -/
theorem IsCaseA.not_fg_valueGroup (hrf : IsRF ν k) (hA : IsCaseA ν Q) :
    (∀ f : K[X], f ≠ 0 → ∃ l, valUnit ν f ∈ grp ν Q l) ∧ ¬ (valueGroup ν).FG :=
  T3AdmissibleSequence.not_fg_valueGroup hrf hA

end Values

/-! ### The three cases and the value group (Theorem 3.46.15) -/

section ThreeCases

open T3CaseAInfinite

variable {k : Type*} [Field k] [Algebra k K] {Q : ℕ → K[X]} {l : ℕ}

/-- If no value is larger than `1`, then the value group is trivial. -/
theorem valueGroup_eq_bot (h : ∀ t : Γ₀, t ≤ 1) : valueGroup ν = ⊥ := by
  refine le_bot_iff.1 (valueGroup_le_of_forall fun f _ => ?_)
  rw [Subgroup.mem_bot]
  have h1 : valUnit ν f ≤ 1 := by
    rw [← Units.val_le_val, Units.val_one]
    exact h _
  have h2 : (valUnit ν f)⁻¹ ≤ 1 := by
    rw [← Units.val_le_val, Units.val_one]
    exact h _
  exact le_antisymm h1 (inv_le_one'.1 h2)

/-- **The levels of the elementary chain** (Lemma 7.5.21, Lemma 3.46.13). If some value is larger than `1`, then each admissible sequence of length `l` has a valuation `w` with the invariant of the level `l`: `w = ν` in degree less than `d_{l+1}`, and `w` is below `ν` at a monic polynomial of degree `d_{l+1}`. -/
theorem exists_isLevel (hrf : IsRF ν k) {t : Γ₀} (ht : 1 < t) (hQ : IsAdmissible ν Q l) :
    ∃ w, IsLevel ν Q l w := by
  induction l with
  | zero => exact exists_isLevel_zero hrf.map_eq_zero ht Q
  | succ l ih =>
    obtain ⟨w, hw⟩ := ih (hQ.mono l.le_succ)
    exact isLevel_succ hrf hQ hw

/-- **Theorem 3.46.15, case (V): `Γ = Γ_l ⊕ ℤγ_{l+1}`** (Proposition 7.5.19). In case (V) the value group is `Γ_{l+1}`. -/
theorem IsCaseV.valueGroup_eq (hrf : IsRF ν k) (hV : IsCaseV ν Q l) :
    valueGroup ν = grp ν Q (l + 1) :=
  le_antisymm (hV.valueGroup_le hrf.map_eq_zero) (grp_le_valueGroup Q (l + 1))

/-- **Theorem 3.46.15, case (P): `Γ = Γ_l`** (Lemma 7.5.21, Lemma 3.46.13). In case (P) each value lies in `Γ_l`. The proof is `Singularity.T3CaseAInfinite.valueGroup_le_grp_of_not_exists`: the complete family of the degree `d_{l+1}` reaches `ν` without a limit step. It uses the named hypothesis `LimitStepFacts`, which holds the theorem of Kuhlmann [Kuh10, Theorem 1.1] (Theorem 3.46.3, Theorem 7.5.11), the result [Nar21, Proposition 3.5] and the result [NN, Section 7]. -/
theorem IsCaseP.valueGroup_le (hrf : IsRF ν k) (H : LimitStepFacts ν) (hP : IsCaseP ν Q l) :
    valueGroup ν ≤ grp ν Q l := by
  by_cases ht : ∃ t : Γ₀, 1 < t
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨w, hw⟩ := exists_isLevel hrf ht hP.1
    exact valueGroup_le_grp_of_not_exists hrf H hP.1 hw fun ⟨ψ, hψ⟩ => hP.2 ψ hψ
  · push Not at ht
    rw [valueGroup_eq_bot ht]
    exact bot_le

/-- **Theorem 3.46.15, case (P): `Γ = Γ_l`.** -/
theorem IsCaseP.valueGroup_eq (hrf : IsRF ν k) (H : LimitStepFacts ν) (hP : IsCaseP ν Q l) :
    valueGroup ν = grp ν Q l :=
  le_antisymm (hP.valueGroup_le hrf H) (grp_le_valueGroup Q l)

/-- **Theorem 3.46.15, case (V): `Γ` is finitely generated** if `Γ_0` is finitely generated. -/
theorem IsCaseV.fg (hrf : IsRF ν k) (hC : (constGroup ν).FG) (hV : IsCaseV ν Q l) :
    (valueGroup ν).FG := by
  rw [hV.valueGroup_eq hrf]
  exact grp_fg hC Q (l + 1)

/-- **Theorem 3.46.15, case (P): `Γ` is finitely generated** if `Γ_0` is finitely generated. -/
theorem IsCaseP.fg (hrf : IsRF ν k) (hC : (constGroup ν).FG) (H : LimitStepFacts ν)
    (hP : IsCaseP ν Q l) : (valueGroup ν).FG := by
  rw [hP.valueGroup_eq hrf H]
  exact grp_fg hC Q l

/-- **Theorem 3.46.15, case (A)** (Proposition 7.5.22, parts 1 and 2). In Setting RF, with `Γ_0` finitely generated, case (A) occurs if and only if `Γ` is not finitely generated. -/
theorem exists_isCaseA_iff_not_fg (hrf : IsRF ν k) (hC : (constGroup ν).FG)
    (H : LimitStepFacts ν) : (∃ Q, IsCaseA ν Q) ↔ ¬ (valueGroup ν).FG :=
  (not_fg_valueGroup_iff hrf hC H).symm

/-- **Theorem 3.46.15, case (V).** In Setting RF, case (V) occurs if and only if some value is not in `ℚΓ_0`: no positive power of it lies in `Γ_0`. -/
theorem exists_isCaseV_iff (hrf : IsRF ν k) (H : LimitStepFacts ν) :
    (∃ Q l, IsCaseV ν Q l) ↔
      ∃ f : K[X], f ≠ 0 ∧ ∀ n : ℕ, 0 < n → valUnit ν f ^ n ∉ constGroup ν := by
  constructor
  · rintro ⟨Q, l, hV⟩
    refine ⟨Q l, hV.2.1.1.ne_zero, fun n hn hmem => ?_⟩
    refine hV.zpow_not_mem_constGroup (n := n) (by exact_mod_cast hn.ne') ?_
    rwa [zpow_natCast]
  · rintro ⟨f, hf, hn⟩
    rcases exists_cases ν with hV | ⟨Q, hA⟩ | ⟨Q, l, hP⟩
    · exact hV
    · obtain ⟨n, hn0, hmem⟩ := hA.exists_pow_mem_constGroup hrf hf
      exact (hn n hn0 hmem).elim
    · have hmem : valUnit ν f ∈ grp ν Q l := by
        rw [← hP.valueGroup_eq hrf H]
        exact valUnit_mem_valueGroup f
      obtain ⟨n, hn0, hmem'⟩ := exists_pow_mem_constGroup hP.1 hmem
      exact (hn n hn0 hmem').elim

/-- **Theorem 3.46.15, case (P).** In Setting RF, with `Γ_0` finitely generated, case (P) occurs if and only if `Γ` is finitely generated and `Γ ⊆ ℚΓ_0`: each value has a positive power in `Γ_0`. -/
theorem exists_isCaseP_iff (hrf : IsRF ν k) (hC : (constGroup ν).FG) (H : LimitStepFacts ν) :
    (∃ Q l, IsCaseP ν Q l) ↔
      (valueGroup ν).FG ∧
        ∀ f : K[X], f ≠ 0 → ∃ n : ℕ, 0 < n ∧ valUnit ν f ^ n ∈ constGroup ν := by
  constructor
  · rintro ⟨Q, l, hP⟩
    refine ⟨hP.fg hrf hC H, fun f _ => ?_⟩
    have hmem : valUnit ν f ∈ grp ν Q l := by
      rw [← hP.valueGroup_eq hrf H]
      exact valUnit_mem_valueGroup f
    exact exists_pow_mem_constGroup hP.1 hmem
  · rintro ⟨hfg, hall⟩
    rcases exists_cases ν with ⟨Q, l, hV⟩ | ⟨Q, hA⟩ | hP
    · obtain ⟨n, hn0, hmem⟩ := hall (Q l) hV.2.1.1.ne_zero
      exact (hV.zpow_not_mem_constGroup (n := n) (by exact_mod_cast hn0.ne')
        (by rwa [zpow_natCast])).elim
    · exact ((hA.not_fg_valueGroup hrf).2 hfg).elim
    · exact hP

end ThreeCases

end T3KeyPolynomials

end Singularity
