/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Flows.Proof.Level.DeckDefs
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Flows.Proof.Unwind.Truncated
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# The field of the base variables is finite over the field of the quotient coordinates

This file is part 1d of item F26 of the plan for Statement F (issue #1434). It proves the fields
`isSphericallyComplete_Kj`, `uj_eq`, `isOrthonormalPBasis_uj` and `exists_basis` of
`Singularity.Model.LevelTower` from the first stage of the tower.

The first stage (`Singularity.Model.LevelBase`) is a spherically complete field `K'` of a valued
field `(Q, v)` with an orthonormal `p`-basis `u`, and an isometric ring map `ξ` from the bounded
series over `P` in `n` variables to `Q`. It sends the bounded series in the quotient coordinates
`W` into `K'`, their quotients are dense in `K'`, and `W` goes to `u`. The field `Kj` is generated
by `K'` and the images of the series in the `j` base variables.

When `W` is a quotient polydisc (`Singularity.Polydisc.IsQuotientPolydisc`), its freeness clause
gives integral series `b_1, ..., b_d` such that every bounded series `f` is `∑ c_i(W) b_i` with
`|c_i| ≤ |f|`. So the `ξ(b_i)` span `Kj` over `K'`: their span contains every `ξ(g)` and is closed
under products, so it is a finite domain over `K'`, hence a field. They are orthonormal over `K'`,
first for coefficients `ξ(c(W))`, then for their quotients, then for all of `K'`, which is immediate
over these quotients. Hence `Kj ≅ K'^d` with the max norm is spherically complete. Over a perfect
field `P` of characteristic `p`, every bounded series is `∑ g_α^p X^α` with `0 ≤ α_i < p`, and the
sup norm of such a sum is the largest `|g_α|^p`. So the base variables `uj = ξ(X)` form an
orthonormal `p`-basis of `Kj`.

## Main definitions

* `Singularity.Model.LevelBase`: the first stage of a level tower.
* `Singularity.Model.LevelBase.Kj` and `Singularity.Model.LevelBase.uj`.

## Main results

* `Singularity.Model.LevelBase.exists_basis`: `Kj` has an orthonormal basis over `K'` whose
  `p^e`-th powers are close to `K'`.
* `Singularity.Model.LevelBase.isSphericallyComplete_Kj`: `Kj` is spherically complete.
* `Singularity.Model.LevelBase.isOrthonormalPBasis_uj`: the base variables are an orthonormal
  `p`-basis of `Kj`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc LineFlows

section Series

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The subring of the series in the variables `σ` bounded on the closed unit polydisc. -/
abbrev unitBoundedSeries (σ : Type*) : Subring (MvPowerSeries σ P) :=
  gaussBounded (seminormOfValuation w (RingHom.id P)) (isNonarchimedean_seminormOfValuation w) 1
    fun _ => one_pos

variable {w} {σ : Type*}

/-- The sup norm on the closed unit polydisc is nonnegative. -/
theorem unitNorm_nonneg' (f : MvPowerSeries σ P) : 0 ≤ unitNorm w f :=
  gaussNorm_nonneg _ _ _ fun a => apply_nonneg _ a

/-- A bound `M` on the values of the coefficients bounds the series and its sup norm. -/
theorem isUnitBounded_of_coeff_le {f : MvPowerSeries σ P} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, (w (coeff u f) : ℝ) ≤ M) : IsUnitBounded w f ∧ unitNorm w f ≤ M := by
  have h' : ∀ u, gaussTerm (seminormOfValuation w (RingHom.id P)) 1 f u ≤ M := fun u => by
    rw [gaussTerm_one]; exact h u
  exact ⟨⟨M, h'⟩, gaussNorm_le_of_forall_le hM h'⟩

/-- Each coefficient of a bounded series is bounded by its sup norm. -/
theorem coeff_le_unitNorm {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) (u : σ →₀ ℕ) :
    (w (coeff u f) : ℝ) ≤ unitNorm w f :=
  coeff_le_gaussNorm w hf u

/-- A series with integral coefficients is bounded, with sup norm at most `1`. -/
theorem isUnitBounded_of_integral {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) :
    IsUnitBounded w f ∧ unitNorm w f ≤ 1 :=
  isUnitBounded_of_coeff_le zero_le_one fun u => by exact_mod_cast hf u

/-- The variables are bounded. -/
theorem isUnitBounded_X (i : σ) : IsUnitBounded w (X i : MvPowerSeries σ P) := by
  classical
  exact (isUnitBounded_of_coeff_le zero_le_one fun u => by
    exact_mod_cast valuation_coeff_X_le_one w i u).1

variable {n j : ℕ} (hj : j ≤ n)

/-- Extending the variables is renaming them along `Fin.castLE`. -/
theorem extendVars_eq_rename (f : MvPowerSeries (Fin j) P) :
    extendVars hj f = rename (Fin.castLEEmb hj) f := by
  rw [rename_eq_subst]
  rfl

/-- The coefficients of a series with extended variables. -/
theorem coeff_embDomain_extendVars (f : MvPowerSeries (Fin j) P) (x : Fin j →₀ ℕ) :
    coeff (Finsupp.embDomain (Fin.castLEEmb hj) x) (extendVars hj f) = coeff x f := by
  rw [extendVars_eq_rename, coeff_embDomain_rename]

/-- Every coefficient of a series with extended variables is a coefficient of the series or `0`. -/
theorem coeff_extendVars (f : MvPowerSeries (Fin j) P) (u : Fin n →₀ ℕ) :
    (∃ x, coeff u (extendVars hj f) = coeff x f) ∨ coeff u (extendVars hj f) = 0 := by
  by_cases hu : u ∈ Set.range (Finsupp.mapDomain (Fin.castLEEmb hj))
  · obtain ⟨x, rfl⟩ := hu
    exact Or.inl ⟨x, by rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_extendVars]⟩
  · rw [extendVars_eq_rename]
    exact Or.inr (coeff_rename_eq_zero _ _ hu)

/-- A series is bounded if and only if it is bounded with extended variables. -/
theorem isUnitBounded_extendVars_iff {f : MvPowerSeries (Fin j) P} :
    IsUnitBounded w (extendVars hj f) ↔ IsUnitBounded w f := by
  have h0 := unitNorm_nonneg' (w := w) (extendVars hj f)
  have h1 := unitNorm_nonneg' (w := w) f
  refine ⟨fun h => (isUnitBounded_of_coeff_le h0 fun x => ?_).1,
    fun h => (isUnitBounded_of_coeff_le h1 fun u => ?_).1⟩
  · rw [← coeff_embDomain_extendVars hj]
    exact coeff_le_unitNorm h _
  · rcases coeff_extendVars hj f u with ⟨x, hx⟩ | hx
    · rw [hx]; exact coeff_le_unitNorm h x
    · simp [hx, unitNorm_nonneg']

/-- Extending the variables keeps the sup norm of a bounded series. -/
theorem unitNorm_extendVars {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    unitNorm w (extendVars hj f) = unitNorm w f := by
  refine le_antisymm (isUnitBounded_of_coeff_le (unitNorm_nonneg' (w := w) f) fun u => ?_).2
    (isUnitBounded_of_coeff_le (unitNorm_nonneg' (w := w) (extendVars hj f)) fun x => ?_).2
  · rcases coeff_extendVars hj f u with ⟨x, hx⟩ | hx
    · rw [hx]; exact coeff_le_unitNorm hf x
    · simp [hx, unitNorm_nonneg']
  · rw [← coeff_embDomain_extendVars hj]
    exact coeff_le_unitNorm ((isUnitBounded_extendVars_iff hj).2 hf) _

/-- Substituting integral series without constant terms keeps a series bounded and does not
increase its sup norm. -/
theorem isUnitBounded_subst {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) {g : MvPowerSeries (Fin j) P}
    (hg : IsUnitBounded w g) :
    IsUnitBounded w (subst W g) ∧ unitNorm w (subst W g) ≤ unitNorm w g := by
  have hb := fun m => isUnitBounded_of_integral (hW m).1
  have hle : ∀ m, gaussNorm (seminormOfValuation w (RingHom.id P)) 1 (W m) ≤ (1 : Fin j → ℝ) m :=
    fun m => (hb m).2
  have hs := hasSubst_of_constantCoeff_zero fun m => (hW m).2
  exact ⟨IsGaussBounded.subst (r := 1) (ρ := 1) (isNonarchimedean_seminormOfValuation w)
      (fun _ => one_pos) hs (fun m => (hb m).1) hle hg,
    gaussNorm_subst_le (r := 1) (ρ := 1) (isNonarchimedean_seminormOfValuation w)
      (fun _ => one_pos) hs (fun m => (hb m).1) hle hg⟩

section Frobenius

variable {p : ℕ} [Fintype σ]

/-- A monomial with exponents below `p` as a product of powers of the variables. -/
theorem prod_X_pow_eq_monomial_digitExp (α : σ → Fin p) :
    (∏ i, X i ^ (α i : ℕ) : MvPowerSeries σ P) = monomial (Unwind.digitExp p α) 1 := by
  classical
  have h : ∀ s : Finset σ, (∏ i ∈ s, X i ^ (α i : ℕ) : MvPowerSeries σ P) =
      monomial (∑ i ∈ s, Finsupp.single i (α i : ℕ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  rw [h, Unwind.digitExp, Finsupp.equivFunOnFinite_symm_eq_sum]

/-- The part of `f` at the exponents congruent to `α` modulo `p`, shifted by `-α`. -/
def digitSlice (α : σ → Fin p) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun I => coeff (I + Unwind.digitExp p α) f

/-- The coefficient at `p q + α` of `∑_β G_β X^β`, when every `G_β` vanishes at the exponents not
divisible by `p`, is the coefficient of `G_α` at `p q`. -/
theorem coeff_sum_digit [DecidableEq σ] (G : (σ → Fin p) → MvPowerSeries σ P)
    (hG : ∀ β J m, ¬ p ∣ J m → coeff J (G β) = 0) (q : σ →₀ ℕ) (α : σ → Fin p) :
    coeff (p • q + Unwind.digitExp p α) (∑ β, G β * ∏ i, X i ^ (β i : ℕ)) =
      coeff (p • q) (G α) := by
  classical
  simp only [prod_X_pow_eq_monomial_digitExp, map_sum, coeff_mul_monomial, mul_one]
  rw [Finset.sum_eq_single α]
  · simp only [le_add_self, ↓reduceIte, add_tsub_cancel_right]
  · intro β _ hβ
    obtain ⟨m, hm⟩ : ∃ m, β m ≠ α m := by
      by_contra h
      push Not at h
      exact hβ (funext h)
    split_ifs with hle
    · refine hG β _ m fun hdvd => hm (Fin.ext ?_)
      have h1 := hle m
      obtain ⟨k, hk⟩ := hdvd
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Unwind.digitExp_apply,
        Finsupp.coe_tsub, Pi.sub_apply] at h1 hk
      have h2 : p * k + β m = p * q m + α m := by omega
      have h3 := congrArg (· % p) h2
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (β m).isLt, Nat.mod_eq_of_lt (α m).isLt] using h3
    · rfl
  · intro h
    exact absurd (Finset.mem_univ α) h

variable [hp : Fact p.Prime] [CharP P p]

omit [Fintype σ] in
/-- In characteristic `p`, the `p`-th power of a series vanishes at the exponents not divisible
by `p`. -/
theorem coeff_pow_of_not_dvd (F : MvPowerSeries σ P) {J : σ →₀ ℕ} {m : σ} (hm : ¬ p ∣ J m) :
    coeff J (F ^ p) = 0 := by
  rw [← map_frobenius_expand p hp.out.ne_zero (f := F), coeff_map,
    coeff_expand_of_not_dvd _ _ _ hm, map_zero]

/-- **The sup norm of a `p`-th power decomposition.** `|F_α|^p ≤ |∑_β F_β^p X^β|`. -/
theorem unitNorm_pow_le_sum [DecidableEq σ] (F : (σ → Fin p) → MvPowerSeries σ P)
    (hF : ∀ α, IsUnitBounded w (F α)) (α : σ → Fin p) :
    unitNorm w (F α) ^ p ≤ unitNorm w (∑ β, F β ^ p * ∏ i, X i ^ (β i : ℕ)) := by
  have hS : IsUnitBounded w (∑ β, F β ^ p * ∏ i, X i ^ (β i : ℕ)) :=
    (unitBoundedSeries w σ).sum_mem fun β _ => (unitBoundedSeries w σ).mul_mem
      ((unitBoundedSeries w σ).pow_mem (hF β) p)
      ((unitBoundedSeries w σ).prod_mem fun i _ =>
        (unitBoundedSeries w σ).pow_mem (isUnitBounded_X i) _)
  rw [unitNorm, ← gaussNorm_pow_of_isGaussBounded (r := 1) (isNonarchimedean_seminormOfValuation w)
    (fun _ => one_pos) (hF α)]
  refine gaussNorm_le_of_forall_le (unitNorm_nonneg' _) fun t => ?_
  rw [gaussTerm_one]
  by_cases ht : ∀ m, p ∣ t m
  · obtain ⟨q, rfl⟩ := exists_eq_smul_of_forall_dvd ht
    rw [← coeff_sum_digit (fun β => F β ^ p) (fun β J m hm => coeff_pow_of_not_dvd _ hm) q α]
    exact coeff_le_unitNorm hS _
  · push Not at ht
    obtain ⟨m, hm⟩ := ht
    rw [coeff_pow_of_not_dvd _ hm, map_zero, NNReal.coe_zero]
    exact unitNorm_nonneg' _

variable [PerfectRing P p]

/-- **The `p`-th power decomposition.** Over a perfect field of characteristic `p`, every series
is `∑_α g_α^p X^α` with `0 ≤ α_i < p`. -/
theorem eq_sum_pthRootSeries [DecidableEq σ] (f : MvPowerSeries σ P) :
    f = ∑ α : σ → Fin p, pthRootSeries p (digitSlice α f) ^ p * ∏ i, X i ^ (α i : ℕ) := by
  ext t
  obtain ⟨q, α, rfl⟩ : ∃ (q : σ →₀ ℕ) (α : σ → Fin p), t = p • q + Unwind.digitExp p α :=
    ⟨t.mapRange (· / p) (Nat.zero_div p), fun i => ⟨t i % p, Nat.mod_lt _ hp.out.pos⟩, by
      ext i
      simp [Unwind.digitExp_apply, Nat.div_add_mod]⟩
  rw [coeff_sum_digit _ (fun β J m hm => coeff_pow_of_not_dvd _ hm), coeff_pthRootSeries_pow_smul]
  rfl

/-- The `p`-th roots in the decomposition of a bounded series are bounded. -/
theorem isUnitBounded_pthRootSeries_digitSlice {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (α : σ → Fin p) : IsUnitBounded w (pthRootSeries p (digitSlice α f)) := by
  obtain ⟨B, hB⟩ := exists_coeff_le w hf
  refine (isGaussBounded_of_coeff_le w (B := max 1 B) fun u => ?_).1
  rw [coeff_pthRootSeries]
  set z := (frobeniusEquiv P p).symm (coeff (p • u) (digitSlice α f))
  have hz : w z ^ p ≤ B := by
    rw [← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
    exact hB _
  by_contra h
  push Not at h
  exact absurd ((le_self_pow₀ ((le_max_left _ _).trans h.le) hp.out.ne_zero).trans hz)
    (not_le.2 ((le_max_right _ _).trans_lt h))

end Frobenius

end Series

section Approx

variable {Q : Type*} [Field Q] (v : Valuation Q ℝ≥0)

/-- Elements of a subfield generated by the image of a ring map are quotients of images. -/
theorem exists_mul_eq_of_mem_closure {R : Type*} [CommRing R] (φ : R →+* Q) {y : Q}
    (hy : y ∈ Subfield.closure (Set.range φ)) : ∃ a b, φ b ≠ 0 ∧ φ b * y = φ a := by
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at hy
  obtain ⟨y1, hy1, z1, hz1, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hy1
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hz1
  by_cases hb : φ b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, by field_simp⟩

/-- Finitely many elements of the subfield generated by the image of a ring map have a common
denominator in the image. -/
theorem exists_common_denom {R : Type*} [CommRing R] (φ : R →+* Q) {ι : Type*} [Fintype ι]
    (y : ι → Q) (hy : ∀ i, y i ∈ Subfield.closure (Set.range φ)) :
    ∃ (s : R) (n : ι → R), φ s ≠ 0 ∧ ∀ i, φ s * y i = φ (n i) := by
  classical
  choose a b hb h using fun i => exists_mul_eq_of_mem_closure φ (hy i)
  refine ⟨∏ i, b i, fun i => a i * ∏ k ∈ Finset.univ.erase i, b k, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  · rw [map_prod, map_mul, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun k => φ (b k)) (Finset.mem_univ i)]
    linear_combination (∏ k ∈ Finset.univ.erase i, φ (b k)) * h i

/-- If every nonzero element of `S` is closer to `F` than its value, a finite family in `S` is
approximated by a family in `F` with the same values, within a given positive bound of the
values. -/
theorem exists_approx_family {F S : Set Q} (h0 : (0 : Q) ∈ F)
    (hS : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ F, v (x - y) < v x) {ι : Type*} (c : ι → Q) (hc : ∀ i, c i ∈ S)
    {M : ℝ≥0} (hM : 0 < M) (hcM : ∀ i, v (c i) ≤ M) :
    ∃ q : ι → Q, (∀ i, q i ∈ F) ∧ ∀ i, v (q i) = v (c i) ∧ v (c i - q i) < M := by
  have : ∀ i, ∃ y ∈ F, v y = v (c i) ∧ v (c i - y) < M := fun i => by
    by_cases h : c i = 0
    · exact ⟨0, h0, by simp [h], by simpa [h] using hM⟩
    · obtain ⟨y, hy, hlt⟩ := hS _ (hc i) h
      exact ⟨y, hy, v.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap]),
        hlt.trans_le (hcM i)⟩
  choose q hq h using this
  exact ⟨q, hq, h⟩

end Approx

section Base

variable {P Q : Type*} [Field P] [Field Q] (w : Valuation P ℝ≥0) (v : Valuation Q ℝ≥0) (p : ℕ)
  [ExpChar Q p] {n j : ℕ} (hj : j ≤ n) (W : Fin j → MvPowerSeries (Fin j) P)

/-- The first stage of a level tower (the data of `Singularity.Model.LevelTower` before `Kj`).

* `K'` is a spherically complete subfield of `(Q, v)` with an orthonormal `p`-basis `u`.
* `ξ` is an isometric ring map from the bounded series over `P` in `n` variables to `Q`. The
  bounded series in `W` go into `K'`, their quotients are dense in `K'`, and `W` goes to `u`. -/
structure LevelBase where
  /-- The field of the base. -/
  K' : Subfield Q
  isSphericallyComplete : IsSphericallyComplete (v.comap K'.subtype)
  /-- The orthonormal `p`-basis of `K'`. -/
  u : Fin j → K'
  isOrthonormalPBasis_u : IsOrthonormalPBasis p (v.comap K'.subtype) u
  /-- The generic point: bounded series over `P` in `n` variables evaluated in `Q`. -/
  ξ : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → Q
  ξ_add : ∀ f g h, h.1 = f.1 + g.1 → ξ h = ξ f + ξ g
  ξ_mul : ∀ f g h, h.1 = f.1 * g.1 → ξ h = ξ f * ξ g
  valuation_ξ : ∀ f, (v (ξ f) : ℝ) = unitNorm w f.1
  ξ_mem_K' : ∀ f (g : MvPowerSeries (Fin j) P), IsUnitBounded w g →
    f.1 = extendVars hj (subst W g) → ξ f ∈ K'
  exists_div_K' : ∀ x ∈ K', x ≠ 0 → ∃ (a b : {f // IsUnitBounded w f})
    (g g' : MvPowerSeries (Fin j) P), IsUnitBounded w g ∧ IsUnitBounded w g' ∧
      a.1 = extendVars hj (subst W g) ∧ b.1 = extendVars hj (subst W g') ∧
        v (x - ξ a / ξ b) < v x
  u_eq : ∀ i f, f.1 = extendVars hj (W i) → (u i : Q) = ξ f

variable {w p W}

/-- Substitution of the integral series `W` without constant terms, on the bounded series. -/
def substBounded (hW0 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) :
    unitBoundedSeries w (Fin j) →+* unitBoundedSeries w (Fin j) :=
  ((substAlgHom (hasSubst_of_constantCoeff_zero fun m => (hW0 m).2)).toRingHom.comp
    (unitBoundedSeries w (Fin j)).subtype).codRestrict _ fun g =>
      show IsUnitBounded w _ by simpa [coe_substAlgHom] using (isUnitBounded_subst hW0 g.2).1

theorem coe_substBounded (hW0 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0)
    (g : unitBoundedSeries w (Fin j)) :
    (substBounded hW0 g : MvPowerSeries (Fin j) P) = subst W g.1 := by
  simp [substBounded, coe_substAlgHom]

/-- An integral family as bounded series. -/
def basisBdd {d : ℕ} {b : Fin d → MvPowerSeries (Fin j) P} (hb : ∀ i, HasIntegralCoeffs w (b i))
    (i : Fin d) : unitBoundedSeries w (Fin j) :=
  ⟨b i, (isUnitBounded_of_integral (hb i)).1⟩

namespace LevelBase

variable {v hj} (B : LevelBase w v p hj W)

/-- The field generated by `K'` and the images of the series in the base variables. -/
def Kj : Subfield Q :=
  B.K' ⊔ Subfield.closure
    {x | ∃ (f : {f // IsUnitBounded w f}) (g : MvPowerSeries (Fin j) P),
      f.1 = extendVars hj g ∧ x = B.ξ f}

theorem Kj_eq : B.Kj = B.K' ⊔ Subfield.closure
    {x | ∃ (f : {f // IsUnitBounded w f}) (g : MvPowerSeries (Fin j) P),
      f.1 = extendVars hj g ∧ x = B.ξ f} :=
  rfl

theorem K'_le_Kj : B.K' ≤ B.Kj :=
  le_sup_left

theorem ξ_one {f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}} (hf : f.1 = 1) :
    B.ξ f = 1 := by
  have h := B.ξ_mul f f f (by rw [hf, mul_one])
  have h0 : B.ξ f ≠ 0 := by
    intro h0
    have := B.valuation_ξ f
    rw [h0, map_zero, hf, unitNorm, gaussNorm_one (r := 1) (fun _ => one_pos)] at this
    norm_num at this
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem ξ_zero {f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}} (hf : f.1 = 0) :
    B.ξ f = 0 := by
  have h := B.ξ_add f f f (by rw [hf, add_zero])
  simpa using h

/-- The evaluation `g ↦ ξ(g)` of the bounded series in the base variables, a ring map. -/
def evalBase : unitBoundedSeries w (Fin j) →+* Q where
  toFun g := B.ξ ⟨extendVars hj g.1, (isUnitBounded_extendVars_iff hj).2 g.2⟩
  map_one' := B.ξ_one (by simp [extendVars_eq_rename])
  map_mul' f g := B.ξ_mul _ _ _ (by simp [extendVars_eq_rename])
  map_zero' := B.ξ_zero (by simp [extendVars_eq_rename])
  map_add' f g := B.ξ_add _ _ _ (by simp [extendVars_eq_rename])

theorem ξ_eq_evalBase {f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}}
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) (h : f.1 = extendVars hj g) :
    B.ξ f = B.evalBase ⟨g, hg⟩ :=
  congrArg B.ξ (Subtype.ext h)

theorem valuation_evalBase (g : unitBoundedSeries w (Fin j)) :
    (v (B.evalBase g) : ℝ) = unitNorm w (g : MvPowerSeries (Fin j) P) :=
  (B.valuation_ξ _).trans (unitNorm_extendVars hj g.2)

theorem evalBase_mem_Kj (g : unitBoundedSeries w (Fin j)) : B.evalBase g ∈ B.Kj :=
  (le_sup_right : _ ≤ B.Kj) (Subfield.subset_closure ⟨_, g.1, rfl, rfl⟩)

/-- The base variables in `Kj`. -/
def uj (i : Fin j) : B.Kj :=
  ⟨B.evalBase ⟨X i, isUnitBounded_X i⟩, B.evalBase_mem_Kj _⟩

theorem uj_eq (i : Fin j) (f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f})
    (hf : f.1 = X (Fin.castLE hj i)) : (B.uj i : Q) = B.ξ f :=
  (B.ξ_eq_evalBase (isUnitBounded_X i)
    (hf.trans (by rw [extendVars_eq_rename, rename_X]; rfl))).symm

theorem valuation_uj (i : Fin j) : v (B.uj i : Q) = 1 := by
  have h := B.valuation_evalBase ⟨X i, isUnitBounded_X i⟩
  rw [unitNorm, gaussNorm_X (r := 1) (fun _ => one_pos), Pi.one_apply] at h
  exact_mod_cast h

section Basis

variable (hW0 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0)

/-- The evaluation `g ↦ ξ(g(W))` of the bounded series in the quotient coordinates. -/
def evalQuot : unitBoundedSeries w (Fin j) →+* Q :=
  B.evalBase.comp (substBounded hW0)

theorem evalQuot_mk {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    B.evalQuot hW0 ⟨g, hg⟩ = B.evalBase ⟨subst W g, (isUnitBounded_subst hW0 hg).1⟩ :=
  congrArg B.evalBase (Subtype.ext (coe_substBounded hW0 _))

theorem evalQuot_mem (g : unitBoundedSeries w (Fin j)) : B.evalQuot hW0 g ∈ B.K' :=
  B.ξ_mem_K' _ g.1 g.2 (congrArg (extendVars hj) (coe_substBounded hW0 g))

theorem valuation_evalQuot_le (g : unitBoundedSeries w (Fin j)) :
    (v (B.evalQuot hW0 g) : ℝ) ≤ unitNorm w g.1 := by
  have h := B.valuation_evalBase (substBounded hW0 g)
  rw [coe_substBounded] at h
  exact h.trans_le (isUnitBounded_subst hW0 g.2).2

/-- `K'` is immediate over the quotients of the `ξ(g(W))`. -/
theorem exists_evalQuot_approx {x : Q} (hx : x ∈ B.K') (hx0 : x ≠ 0) :
    ∃ y ∈ Subfield.closure (Set.range (B.evalQuot hW0)), v (x - y) < v x := by
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := B.exists_div_K' x hx hx0
  refine ⟨B.ξ a / B.ξ b, ?_, hlt⟩
  rw [(B.ξ_eq_evalBase _ ha).trans (B.evalQuot_mk hW0 hg).symm,
    (B.ξ_eq_evalBase _ hb).trans (B.evalQuot_mk hW0 hg').symm]
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)

variable {d : ℕ} {b : Fin d → MvPowerSeries (Fin j) P} (hb : ∀ i, HasIntegralCoeffs w (b i))

/-- The images `ξ(b_i)` of an integral family. -/
def basisVal (i : Fin d) : Q :=
  B.evalBase (basisBdd hb i)

theorem basisVal_mem_Kj (i : Fin d) : B.basisVal hb i ∈ B.Kj :=
  B.evalBase_mem_Kj _

theorem valuation_basisVal_le (i : Fin d) : v (B.basisVal hb i) ≤ 1 := by
  have h : (v (B.basisVal hb i) : ℝ) ≤ 1 :=
    (B.valuation_evalBase (basisBdd hb i)).trans_le (isUnitBounded_of_integral (hb i)).2
  exact_mod_cast h

variable (hfree : ∀ f, IsUnitBounded w f → ∃ c : Fin d → MvPowerSeries (Fin j) P,
  (∀ i, IsUnitBounded w (c i)) ∧ f = ∑ i, subst W (c i) * b i)

include hfree in
/-- Every `ξ(g)` is `∑ ξ(c_i(W)) ξ(b_i)`. -/
theorem evalBase_eq_sum (g : unitBoundedSeries w (Fin j)) :
    ∃ c : Fin d → unitBoundedSeries w (Fin j),
      B.evalBase g = ∑ i, B.evalQuot hW0 (c i) * B.basisVal hb i := by
  obtain ⟨c, hc, hg⟩ := hfree g.1 g.2
  refine ⟨fun i => ⟨c i, hc i⟩, ?_⟩
  have : g = ∑ i, substBounded hW0 ⟨c i, hc i⟩ * basisBdd hb i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_substBounded]
    exact hg
  rw [this, map_sum]
  simp only [map_mul]
  rfl

include hW0 hfree in
theorem evalBase_mem_span (g : unitBoundedSeries w (Fin j)) :
    B.evalBase g ∈ Submodule.span B.K' (Set.range (B.basisVal hb)) := by
  obtain ⟨c, hc⟩ := B.evalBase_eq_sum hW0 hb hfree g
  rw [hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (⟨_, B.evalQuot_mem hW0 (c i)⟩ : B.K')
    (Submodule.subset_span ⟨i, rfl⟩)

include hW0 hb hfree in
/-- The `K'`-span of the `ξ(b_i)`, a subalgebra of `Q`. -/
def spanAlgebra : Subalgebra B.K' Q :=
  (Submodule.span B.K' (Set.range (B.basisVal hb))).toSubalgebra
    (by simpa using B.evalBase_mem_span hW0 hb hfree 1)
    fun x y hx hy => by
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      have := B.evalBase_mem_span hW0 hb hfree (basisBdd hb i * basisBdd hb k)
      rwa [map_mul] at this

include hW0 hb hfree in
/-- The `K'`-span of the `ξ(b_i)` is a field: it is finite over `K'`. -/
def spanField : Subfield Q :=
  { (B.spanAlgebra hW0 hb hfree).toSubring with
    inv_mem' := fun x hx =>
      (IsIntegral.of_mem_of_fg (B.spanAlgebra hW0 hb hfree)
        (Submodule.fg_span (Set.finite_range (B.basisVal hb))) x hx).inv_mem hx }

theorem Kj_le_spanField : B.Kj ≤ B.spanField hW0 hb hfree := by
  refine sup_le (fun c hc => (B.spanAlgebra hW0 hb hfree).algebraMap_mem (⟨c, hc⟩ : B.K'))
    (Subfield.closure_le.2 ?_)
  rintro _ ⟨f, g, hfg, rfl⟩
  have hg := (isUnitBounded_extendVars_iff hj).1 (by rw [← hfg]; exact f.2)
  rw [B.ξ_eq_evalBase hg hfg]
  exact B.evalBase_mem_span hW0 hb hfree _

include hW0 hfree in
/-- Every element of `Kj` is a combination of the `ξ(b_i)` with coefficients in `K'`. -/
theorem exists_coord {x : Q} (hx : x ∈ B.Kj) :
    ∃ c : Fin d → Q, (∀ i, c i ∈ B.K') ∧ x = ∑ i, c i * B.basisVal hb i := by
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun _).1 (B.Kj_le_spanField hW0 hb hfree hx)
  exact ⟨fun i => c i, fun i => (c i).2, hc.symm⟩

variable (horth : ∀ c : Fin d → MvPowerSeries (Fin j) P, (∀ i, IsUnitBounded w (c i)) →
  ∀ i, unitNorm w (c i) ≤ unitNorm w (∑ i', subst W (c i') * b i'))

include horth in
theorem valuation_evalQuot_le_sum (c : Fin d → unitBoundedSeries w (Fin j)) (i : Fin d) :
    v (B.evalQuot hW0 (c i)) ≤ v (∑ i', B.evalQuot hW0 (c i') * B.basisVal hb i') := by
  have h2 : ∑ i', B.evalQuot hW0 (c i') * B.basisVal hb i' =
      B.evalBase (∑ i', substBounded hW0 (c i') * basisBdd hb i') := by
    simp only [map_sum, map_mul]
    rfl
  rw [h2, ← NNReal.coe_le_coe, B.valuation_evalBase]
  refine (B.valuation_evalQuot_le hW0 (c i)).trans
    ((horth (fun i => (c i).1) (fun i => (c i).2) i).trans_eq ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_substBounded]
  rfl

include horth in
theorem valuation_le_sum_of_closure (q : Fin d → Q)
    (hq : ∀ i, q i ∈ Subfield.closure (Set.range (B.evalQuot hW0))) (i : Fin d) :
    v (q i) ≤ v (∑ i', q i' * B.basisVal hb i') := by
  obtain ⟨s, c, hs, hc⟩ := exists_common_denom (B.evalQuot hW0) q hq
  have h := B.valuation_evalQuot_le_sum hW0 hb horth c i
  simp_rw [← hc] at h
  have e : ∑ i', B.evalQuot hW0 s * q i' * B.basisVal hb i' =
      B.evalQuot hW0 s * ∑ i', q i' * B.basisVal hb i' := by
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  rw [e, map_mul, map_mul] at h
  exact le_of_mul_le_mul_left h ((Valuation.pos_iff v).2 hs)

include hW0 horth in
/-- **Orthonormality over `K'`.** `|c_i| ≤ |∑ c_i ξ(b_i)|` for `c_i ∈ K'`. -/
theorem valuation_le_sum (c : Fin d → Q) (hc : ∀ i, c i ∈ B.K') (i : Fin d) :
    v (c i) ≤ v (∑ i', c i' * B.basisVal hb i') := by
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun i => v (c i)) ⟨i, Finset.mem_univ i⟩
  rcases eq_or_ne (v (c i0)) 0 with h0 | h0
  · exact ((hi0 i (Finset.mem_univ i)).trans h0.le).trans zero_le
  obtain ⟨q, hq, hqc⟩ := exists_approx_family v
    (Subfield.closure (Set.range (B.evalQuot hW0))).zero_mem
    (fun x hx hx0 => B.exists_evalQuot_approx hW0 hx hx0) c hc (pos_iff_ne_zero.2 h0)
    fun i => hi0 i (Finset.mem_univ i)
  have hlt : v (∑ i', c i' * B.basisVal hb i' - ∑ i', q i' * B.basisVal hb i') < v (c i0) := by
    rw [← Finset.sum_sub_distrib]
    refine v.map_sum_lt h0 fun k _ => ?_
    rw [← sub_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le (B.valuation_basisVal_le hb k)).trans_lt (hqc k).2
  have hge : v (c i0) ≤ v (∑ i', q i' * B.basisVal hb i') := by
    rw [← (hqc i0).1]
    exact B.valuation_le_sum_of_closure hW0 hb horth q hq i0
  rw [v.map_eq_of_sub_lt (hlt.trans_le hge)]
  exact (hi0 i (Finset.mem_univ i)).trans hge

include hW0 hb hfree horth in
theorem isSphericallyComplete_of_basis : IsSphericallyComplete (v.comap B.Kj.subtype) := by
  intro S hS
  have hcoord : ∀ y : B.Kj, ∃ c : Fin d → B.K', (y : Q) = ∑ i, (c i : Q) * B.basisVal hb i :=
    fun y => by
      obtain ⟨c, hc, h⟩ := B.exists_coord hW0 hb hfree y.2
      exact ⟨fun i => ⟨c i, hc i⟩, h⟩
  choose co hco using hcoord
  have hdist : ∀ (y y' : B.Kj) i, v ((co y i : Q) - co y' i) ≤ v ((y : Q) - y') :=
    fun y y' i => by
      rw [hco y, hco y', ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      exact B.valuation_le_sum hW0 hb horth (fun i => (co y i : Q) - co y' i)
        (fun i => sub_mem (co y i).2 (co y' i).2) i
  have hz : ∀ i, ∃ z : B.K', ∀ s ∈ S, v ((z : Q) - co s.1 i) ≤ s.2 := fun i => by
    obtain ⟨z, hz⟩ := B.isSphericallyComplete ((fun s : B.Kj × ℝ≥0 => (co s.1 i, s.2)) '' S) (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
      exact (hdist s.1 s'.1 i).trans (hS s hs s' hs'))
    exact ⟨z, fun s hs => hz _ ⟨s, hs, rfl⟩⟩
  choose z hz using hz
  refine ⟨⟨∑ i, (z i : Q) * B.basisVal hb i,
    sum_mem fun i _ => mul_mem (B.K'_le_Kj (z i).2) (B.basisVal_mem_Kj hb i)⟩, fun s hs => ?_⟩
  show v ((∑ i, (z i : Q) * B.basisVal hb i) - s.1) ≤ s.2
  rw [hco s.1, ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun i _ => ?_
  rw [← sub_mul, map_mul]
  exact (mul_le_of_le_one_right zero_le (B.valuation_basisVal_le hb i)).trans (hz i s hs)

include hW0 hb hfree horth in
/-- `Kj` is immediate over the quotients of the `ξ(g)`. -/
theorem exists_evalBase_approx {x : Q} (hx : x ∈ B.Kj) (hx0 : x ≠ 0) :
    ∃ y ∈ Subfield.closure (Set.range B.evalBase), v (x - y) < v x := by
  obtain ⟨c, hc, rfl⟩ := B.exists_coord hW0 hb hfree hx
  have hpos : 0 < v (∑ i, c i * B.basisVal hb i) := (Valuation.pos_iff v).2 hx0
  obtain ⟨q, hq, hqc⟩ := exists_approx_family v
    (Subfield.closure (Set.range (B.evalQuot hW0))).zero_mem
    (fun x hx hx0 => B.exists_evalQuot_approx hW0 hx hx0) c hc hpos
    fun i => B.valuation_le_sum hW0 hb horth c hc i
  have hle : Subfield.closure (Set.range (B.evalQuot hW0)) ≤
      Subfield.closure (Set.range B.evalBase) :=
    Subfield.closure_mono (by rintro _ ⟨g, rfl⟩; exact ⟨substBounded hW0 g, rfl⟩)
  refine ⟨∑ i, q i * B.basisVal hb i,
    sum_mem fun i _ => mul_mem (hle (hq i)) (Subfield.subset_closure ⟨_, rfl⟩), ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt hpos.ne' fun i _ => ?_
  rw [← sub_mul, map_mul]
  exact (mul_le_of_le_one_right zero_le (B.valuation_basisVal_le hb i)).trans_lt (hqc i).2

end Basis

/-- **The orthonormal basis of `Kj` over `K'`** (field `exists_basis` of
`Singularity.Model.LevelTower`). The images `ξ(b_i)` of the free basis of a quotient polydisc
have value at most `1`, `p^e`-th powers within less than `1` of `K'`, span `Kj` over `K'`, and are
orthonormal over `K'`. -/
theorem exists_basis (hW : IsQuotientPolydisc w p W) : ∃ (d e : ℕ) (b : Fin d → Q),
    (∀ i, b i ∈ B.Kj ∧ v (b i) ≤ 1 ∧ ∃ c ∈ B.K', v (b i ^ p ^ e - c) < 1) ∧
    (∀ x ∈ B.Kj, ∃ c : Fin d → Q, (∀ i, c i ∈ B.K') ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → Q, (∀ i, c i ∈ B.K') → ∀ i, v (c i) ≤ v (∑ i', c i' * b i') := by
  obtain ⟨hW0, -, ⟨d, b, hb, hfree, horth⟩, e, c, hc, hfrob⟩ := hW
  refine ⟨d, e, B.basisVal hb, fun i => ⟨B.basisVal_mem_Kj hb i, B.valuation_basisVal_le hb i, ?_⟩,
    fun x hx => B.exists_coord hW0 hb hfree hx, B.valuation_le_sum hW0 hb horth⟩
  obtain ⟨g, hg, hle⟩ := hfrob (b i) (hb i)
  have hgb := (isUnitBounded_of_integral hg).1
  refine ⟨B.evalQuot hW0 ⟨g, hgb⟩, B.evalQuot_mem hW0 _, ?_⟩
  have h := B.valuation_evalBase (basisBdd hb i ^ p ^ e - substBounded hW0 ⟨g, hgb⟩)
  rw [map_sub, map_pow] at h
  have h' : (v (B.basisVal hb i ^ p ^ e - B.evalQuot hW0 ⟨g, hgb⟩) : ℝ) < 1 := by
    refine (h.trans_le ?_).trans_lt hc
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, coe_substBounded]
    exact hle
  exact_mod_cast h'

/-- **`Kj` is spherically complete** (field `isSphericallyComplete_Kj` of
`Singularity.Model.LevelTower`). -/
theorem isSphericallyComplete_Kj (hW : IsQuotientPolydisc w p W) :
    IsSphericallyComplete (v.comap B.Kj.subtype) := by
  obtain ⟨hW0, -, ⟨d, b, hb, hfree, horth⟩, -⟩ := hW
  exact B.isSphericallyComplete_of_basis hW0 hb hfree horth

section PBasis

variable [hp : Fact p.Prime] [CharP P p] [PerfectRing P p]

/-- `x` is a combination `∑ a_α^p uj^α` with coefficients `a_α` in `Kj`. -/
def IsPCombination (x : Q) : Prop :=
  ∃ a : (Fin j → Fin p) → Q, (∀ α, a α ∈ B.Kj) ∧
    x = ∑ α, a α ^ p * ∏ i, (B.uj i : Q) ^ (α i : ℕ)

omit [CharP P p] [PerfectRing P p] in
theorem isPCombination_zero : B.IsPCombination 0 :=
  ⟨0, fun _ => zero_mem _, by simp [zero_pow hp.out.ne_zero]⟩

omit hp [CharP P p] [PerfectRing P p] in
theorem isPCombination_add {x y : Q} (hx : B.IsPCombination x) (hy : B.IsPCombination y) :
    B.IsPCombination (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨a', ha', rfl⟩ := hy
  exact ⟨a + a', fun α => add_mem (ha α) (ha' α),
    by simp only [Pi.add_apply, add_pow_expChar, add_mul, Finset.sum_add_distrib]⟩

omit hp [CharP P p] [PerfectRing P p] in
theorem isPCombination_pow_mul {x y : Q} (hy : y ∈ B.Kj) (hx : B.IsPCombination x) :
    B.IsPCombination (y ^ p * x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun α => y * a α, fun α => mul_mem hy (ha α),
    by simp only [Finset.mul_sum, mul_pow, mul_assoc]⟩

omit [CharP P p] [PerfectRing P p] in
theorem isPCombination_sum {ι : Type*} (s : Finset ι) (x : ι → Q)
    (h : ∀ i ∈ s, B.IsPCombination (x i)) : B.IsPCombination (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => B.isPCombination_add) B.isPCombination_zero h

theorem isPCombination_evalBase (g : unitBoundedSeries w (Fin j)) :
    B.IsPCombination (B.evalBase g) := by
  have hg : g = ∑ α : Fin j → Fin p, (⟨pthRootSeries p (digitSlice α g.1),
      isUnitBounded_pthRootSeries_digitSlice g.2 α⟩ : unitBoundedSeries w (Fin j)) ^ p *
        ∏ i, (⟨X i, isUnitBounded_X i⟩ : unitBoundedSeries w (Fin j)) ^ (α i : ℕ) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finsetProd]
    exact eq_sum_pthRootSeries g.1
  refine ⟨fun α => B.evalBase ⟨pthRootSeries p (digitSlice α g.1),
    isUnitBounded_pthRootSeries_digitSlice g.2 α⟩, fun α => B.evalBase_mem_Kj _, ?_⟩
  conv_lhs => rw [hg]
  simp only [map_sum, map_mul, map_pow, map_prod]
  rfl

omit hp [CharP P p] [PerfectRing P p] in
theorem exists_u_expansion (c : B.K') : ∃ a : (Fin j → Fin p) → Q, (∀ α, a α ∈ B.K') ∧
    (c : Q) = ∑ α, a α ^ p * ∏ i, (B.u i : Q) ^ (α i : ℕ) := by
  have hc : c ∈ Submodule.span (frobenius B.K' p).fieldRange
      (Set.range fun α : Fin j → Fin p => ∏ i, B.u i ^ (α i : ℕ)) := by
    rw [B.isOrthonormalPBasis_u.1.1.2]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
  choose a ha using fun α => RingHom.mem_fieldRange.1 (g α).2
  refine ⟨fun α => a α, fun α => (a α).2, ?_⟩
  simp only [← hg, Subfield.smul_def, smul_eq_mul, ← ha, frobenius_def,
    AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd]

theorem isPCombination_mul_evalBase
    (hW0 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) {c : Q} (hc : c ∈ B.K')
    (g : unitBoundedSeries w (Fin j)) : B.IsPCombination (c * B.evalBase g) := by
  obtain ⟨a, ha, h⟩ := B.exists_u_expansion ⟨c, hc⟩
  have hu : ∀ i, (B.u i : Q) = B.evalBase ⟨W i, (isUnitBounded_of_integral (hW0 i).1).1⟩ :=
    fun i => B.u_eq i _ rfl
  simp only [hu] at h
  rw [show c = _ from h, Finset.sum_mul]
  refine B.isPCombination_sum _ _ fun α _ => ?_
  rw [mul_assoc]
  refine B.isPCombination_pow_mul (B.K'_le_Kj (ha α)) ?_
  have := B.isPCombination_evalBase
    ((∏ i, (⟨W i, (isUnitBounded_of_integral (hW0 i).1).1⟩ : unitBoundedSeries w (Fin j)) ^
      (α i : ℕ)) * g)
  simpa only [map_mul, map_prod, map_pow] using this

section Basis

variable (hW0 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) {d : ℕ}
  {b : Fin d → MvPowerSeries (Fin j) P} (hb : ∀ i, HasIntegralCoeffs w (b i))
  (hfree : ∀ f, IsUnitBounded w f → ∃ c : Fin d → MvPowerSeries (Fin j) P,
    (∀ i, IsUnitBounded w (c i)) ∧ f = ∑ i, subst W (c i) * b i)
  (horth : ∀ c : Fin d → MvPowerSeries (Fin j) P, (∀ i, IsUnitBounded w (c i)) →
    ∀ i, unitNorm w (c i) ≤ unitNorm w (∑ i', subst W (c i') * b i'))

include hW0 hb hfree in
theorem isPCombination_of_mem {x : Q} (hx : x ∈ B.Kj) : B.IsPCombination x := by
  obtain ⟨c, hc, rfl⟩ := B.exists_coord hW0 hb hfree hx
  exact B.isPCombination_sum _ _ fun i _ => B.isPCombination_mul_evalBase hW0 (hc i) _

omit [PerfectRing P p] in
include hW0 hb hfree horth in
/-- **Orthogonality of `uj`.** `|a_α|^p ≤ |∑_β a_β^p uj^β|` for `a_β ∈ Kj`. -/
theorem valuation_le_pCombination (a : (Fin j → Fin p) → Q) (ha : ∀ α, a α ∈ B.Kj)
    (α : Fin j → Fin p) : v (a α) ^ p ≤ v (∑ β, a β ^ p * ∏ i, (B.uj i : Q) ^ (β i : ℕ)) := by
  obtain ⟨α0, -, hα0⟩ :=
    Finset.exists_max_image Finset.univ (fun β => v (a β)) ⟨α, Finset.mem_univ α⟩
  have hU : ∀ β : Fin j → Fin p, v (∏ i, (B.uj i : Q) ^ (β i : ℕ)) = 1 := fun β => by
    simp [map_prod, map_pow, B.valuation_uj]
  rcases eq_or_ne (v (a α0)) 0 with h0 | h0
  · rw [show v (a α) = 0 from le_antisymm ((hα0 α (Finset.mem_univ α)).trans h0.le) zero_le,
      zero_pow hp.out.ne_zero]
    exact zero_le
  obtain ⟨y, hy, hya⟩ := exists_approx_family v (Subfield.closure (Set.range B.evalBase)).zero_mem
    (fun x hx hx0 => B.exists_evalBase_approx hW0 hb hfree horth hx hx0) a ha
    (pos_iff_ne_zero.2 h0) fun β => hα0 β (Finset.mem_univ β)
  obtain ⟨s, m, hs, hm⟩ := exists_common_denom B.evalBase y hy
  have hkey : v (a α0) ^ p ≤ v (∑ β, y β ^ p * ∏ i, (B.uj i : Q) ^ (β i : ℕ)) := by
    have h1 : B.evalBase s ^ p * ∑ β, y β ^ p * ∏ i, (B.uj i : Q) ^ (β i : ℕ) =
        B.evalBase (∑ β, m β ^ p *
          ∏ i, (⟨X i, isUnitBounded_X i⟩ : unitBoundedSeries w (Fin j)) ^ (β i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, map_prod, Finset.mul_sum, ← hm, mul_pow]
      exact Finset.sum_congr rfl fun β _ => by rw [mul_assoc]; rfl
    have hA : v (B.evalBase (m α0)) ^ p ≤ v (B.evalBase (∑ β, m β ^ p *
        ∏ i, (⟨X i, isUnitBounded_X i⟩ : unitBoundedSeries w (Fin j)) ^ (β i : ℕ))) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, B.valuation_evalBase, B.valuation_evalBase]
      exact (unitNorm_pow_le_sum (fun β => (m β : MvPowerSeries (Fin j) P)) (fun β => (m β).2)
        α0).trans_eq (by simp)
    rw [← hm, ← h1, map_mul, map_mul, map_pow, mul_pow, (hya α0).1] at hA
    exact le_of_mul_le_mul_left hA (pow_pos ((Valuation.pos_iff v).2 hs) p)
  have hlt : v (∑ β, a β ^ p * ∏ i, (B.uj i : Q) ^ (β i : ℕ) -
      ∑ β, y β ^ p * ∏ i, (B.uj i : Q) ^ (β i : ℕ)) < v (a α0) ^ p := by
    rw [← Finset.sum_sub_distrib]
    refine v.map_sum_lt (pow_ne_zero _ h0) fun β _ => ?_
    rw [← sub_mul, ← sub_pow_expChar, map_mul, hU, mul_one, map_pow]
    exact pow_lt_pow_left₀ (hya β).2 zero_le hp.out.ne_zero
  rw [v.map_eq_of_sub_lt (hlt.trans_le hkey)]
  exact (pow_le_pow_left₀ zero_le (hα0 α (Finset.mem_univ α)) p).trans hkey

end Basis

/-- **The base variables are an orthonormal `p`-basis of `Kj`** (field `isOrthonormalPBasis_uj`
of `Singularity.Model.LevelTower`). -/
theorem isOrthonormalPBasis_uj (hW : IsQuotientPolydisc w p W) :
    IsOrthonormalPBasis p (v.comap B.Kj.subtype) B.uj := by
  obtain ⟨hW0, -, ⟨d, b, hb, hfree, horth⟩, -⟩ := hW
  have hval : ∀ (a : (Fin j → Fin p) → B.Kj) α,
      (v.comap B.Kj.subtype) (a α ^ p * ∏ i, B.uj i ^ (α i : ℕ)) = v (a α : Q) ^ p :=
    fun a α => by simp [Valuation.comap_apply, map_prod, B.valuation_uj]
  have horth' : ∀ a : (Fin j → Fin p) → B.Kj,
      (v.comap B.Kj.subtype) (∑ α, a α ^ p * ∏ i, B.uj i ^ (α i : ℕ)) =
        Finset.univ.sup fun α => (v.comap B.Kj.subtype) (a α ^ p * ∏ i, B.uj i ^ (α i : ℕ)) :=
    fun a => by
      refine le_antisymm ((v.comap B.Kj.subtype).map_sum_le fun α _ =>
        Finset.le_sup (f := fun α => (v.comap B.Kj.subtype) (a α ^ p * ∏ i, B.uj i ^ (α i : ℕ)))
          (Finset.mem_univ α)) (Finset.sup_le fun α _ => ?_)
      rw [hval]
      have := B.valuation_le_pCombination hW0 hb hfree horth (fun α => a α) (fun α => (a α).2) α
      simpa [Valuation.comap_apply] using this
  refine ⟨⟨⟨Fintype.linearIndependent_iff.2 fun g hg α => ?_, ?_⟩, horth'⟩, B.valuation_uj⟩
  · choose a ha using fun β => RingHom.mem_fieldRange.1 (g β).2
    have h0 : ∑ β, a β ^ p * ∏ i, B.uj i ^ (β i : ℕ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, ← ha, frobenius_def]
    have h1 := horth' a
    rw [h0, map_zero] at h1
    have h2 : v (a α : Q) ^ p ≤ 0 := (hval a α).symm.le.trans
      ((Finset.le_sup (f := fun β => (v.comap B.Kj.subtype) (a β ^ p * ∏ i, B.uj i ^ (β i : ℕ)))
        (Finset.mem_univ α)).trans h1.symm.le)
    have h3 : (a α : Q) = 0 := by
      have := le_antisymm h2 zero_le
      rwa [pow_eq_zero_iff hp.out.ne_zero, Valuation.zero_iff] at this
    have h4 : a α = 0 := Subtype.ext h3
    exact Subtype.ext (by rw [← ha, h4, map_zero]; rfl)
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨a, ha, hx⟩ := B.isPCombination_of_mem hW0 hb hfree x.2
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun α => ⟨frobenius B.Kj p ⟨a α, ha α⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [hx]
    simp [Subfield.smul_def, frobenius_def]

end PBasis

end LevelBase

end Base

end Model

end Singularity
