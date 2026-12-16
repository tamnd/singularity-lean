/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.Kaplansky.Transcendental

/-!
# Maximal immediate subfields

This file is item F26-1b of the plan for Statement F (issue #1434). Let `E` be an algebraically closed field with a rank one valuation `v` for which `E` is spherically complete. Every subfield `F` of `E` lies in a subfield `K'` of `E` that is spherically complete and immediate over `F`: every nonzero `x ∈ K'` is within less than `|x|` of an element of `F`. An orthonormal `p`-basis of `F` stays an orthonormal `p`-basis of `K'`. In the level towers of Section 19.3 (`Singularity.Model.LevelTower`), the field `K'` is such a field over the field of fractions of the substituted series.

## Main definitions

* `Singularity.IsImmediateSubfield v F L`: the subfield `L` is immediate over the subfield `F`.

## Main results

* `Singularity.exists_maximal_isImmediateSubfield`: by Zorn's lemma, each `F` lies in a subfield `K'` that is immediate over `F` and maximal with this property.
* `Singularity.exists_intermediateField_isImmediateSubfield`: if `x ∈ E` has no best approximation in a subfield `K`, then some intermediate field of `E / K` other than `K` is immediate over `K`.
* `Singularity.isSphericallyComplete_of_maximal`: a maximal immediate subfield is spherically complete.
* `Singularity.exists_isSphericallyComplete_isImmediateSubfield`: the existence of `K'`.
* `Singularity.IsOrthonormalPBasis.of_isImmediateSubfield`: an orthonormal `p`-basis of `F` is one of `K'`.

## The proof

Immediacy passes to unions of chains and is transitive, so Zorn's lemma gives a maximal `K'`. Let `B` be a family of closed balls of `K'` that meet pairwise. In `E` they have a common point `x`. If no point of `K'` is common to them, then `x` has no best approximation in `K'`: a point `b ∈ K'` lies outside some ball `(c, r)` of `B`, and then `|x - c| ≤ r < |b - c| = |x - b|`. Kaplansky's argument (`Singularity.Valuation.KaplanskyAlgebraic`) now gives an immediate extension of `K'` inside `E`. If some polynomial over `K'` has a root `β` with `|β - x| < |x - a|` for every `a ∈ K'`, take one of smallest degree. Then `K'(β)` is immediate (`Singularity.isImmediateIn_adjoin_of_limit_root`) and `β ∉ K'`. Otherwise the value of every polynomial `R` at `a ∈ K'` is constant for `a` near `x`, the lemma of Kaplansky on the Taylor expansion gives `|R(x) - R(a)| < |R(x)|` for `a` near `x` and `R(x) ≠ 0`, and so every quotient `r(x) / s(x)` is approximated by `r(a) / s(a)`. So `K'(x)` is immediate and `x ∉ K'`. In both cases, by transitivity, the larger field is immediate over `F`, against maximality.

For the `p`-basis `u` of `F`, approximate each coefficient `a_I ∈ K'` of a combination `∑_I a_I^p u^I` by `b_I ∈ F` with `|a_I - b_I| < |a_I|`. The combination of the `b_I` has the value `max_I |a_I|^p`, and the combination of the differences has a smaller value, so `|∑_I a_I^p u^I| = max_I |a_I|^p`. This gives the linear independence over `K'^p`. Every `f ≠ 0` in `K'` is within less than `|f|` of some `y ∈ F`, which is a combination over `F^p`, so the monomials span `K'` over `K'^p` by spherical completeness (`Singularity.exists_eq_sum_pow_mul_of_isSphericallyComplete`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

open scoped IntermediateField

namespace Singularity

section Immediate

variable {E : Type*} [Field E] (v : Valuation E ℝ≥0)

/-- **Immediate subfields.** The subfield `L` of `E` is immediate over the subfield `F`: every nonzero `x ∈ L` is within less than `|x|` of an element of `F`. -/
def IsImmediateSubfield (F L : Subfield E) : Prop :=
  ∀ x ∈ L, x ≠ 0 → ∃ y ∈ F, v (x - y) < v x

variable {v}

/-- A subfield is immediate over itself. -/
theorem isImmediateSubfield_refl (F : Subfield E) : IsImmediateSubfield v F F := fun x hx hx0 =>
  ⟨x, hx, by rw [sub_self, map_zero]; exact (Valuation.pos_iff v).2 hx0⟩

/-- Immediacy is transitive. -/
theorem IsImmediateSubfield.trans {F L M : Subfield E} (hFL : IsImmediateSubfield v F L)
    (hLM : IsImmediateSubfield v L M) : IsImmediateSubfield v F M := by
  intro x hx hx0
  obtain ⟨y, hy, hxy⟩ := hLM x hx hx0
  have hyx : v y = v x := Kaplansky.valuation_eq_of_sub_lt v hxy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [sub_zero] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨z, hz, hyz⟩ := hFL y hy hy0
  refine ⟨z, hz, ?_⟩
  rw [show x - z = (x - y) + (y - z) by ring]
  exact (v.map_add _ _).trans_lt (max_lt hxy (hyz.trans_eq hyx))

/-- The union of a nonempty chain of subfields immediate over `F` is immediate over `F`. -/
theorem isImmediateSubfield_sSup {F : Subfield E} {c : Set (Subfield E)} (hne : c.Nonempty)
    (hc : IsChain (· ≤ ·) c) (h : ∀ L ∈ c, IsImmediateSubfield v F L) :
    IsImmediateSubfield v F (sSup c) := by
  intro x hx hx0
  obtain ⟨L, hL, hxL⟩ := (Subfield.mem_sSup_of_directedOn hne hc.directedOn).1 hx
  exact h L hL x hxL hx0

variable (v) in
/-- **Maximal immediate subfields.** Each subfield `F` lies in a subfield `K'` that is immediate over `F` and maximal with this property. -/
theorem exists_maximal_isImmediateSubfield (F : Subfield E) :
    ∃ K' : Subfield E, F ≤ K' ∧ IsImmediateSubfield v F K' ∧
      ∀ L : Subfield E, K' ≤ L → IsImmediateSubfield v F L → L ≤ K' := by
  obtain ⟨K', -, hmax⟩ := zorn_le_nonempty₀ {L : Subfield E | F ≤ L ∧ IsImmediateSubfield v F L}
    (fun c hcs hc y hy => ⟨sSup c, ⟨(hcs hy).1.trans (le_sSup hy),
      isImmediateSubfield_sSup ⟨y, hy⟩ hc fun L hL => (hcs hL).2⟩, fun z hz => le_sSup hz⟩)
    F ⟨le_rfl, isImmediateSubfield_refl F⟩
  have hK' : F ≤ K' ∧ IsImmediateSubfield v F K' := hmax.1
  exact ⟨K', hK'.1, hK'.2, fun L hKL hL => hmax.2 ⟨hK'.1.trans hKL, hL⟩ hKL⟩

end Immediate

section Kaplansky

variable {E : Type*} [Field E] [IsAlgClosed E] {v : Valuation E ℝ≥0}

/-- **An immediate extension from a point without best approximation** (Kaplansky, Lemma 8 and Theorems 2 and 3). Let `x ∈ E` have no best approximation in the subfield `K`. Then some intermediate field of `E / K` is immediate over `K` and not `K`: either `K(β)` for a root `β` of smallest degree with `|β - x| < |x - a|` for every `a ∈ K`, or `K(x)` when there is no such root. -/
theorem exists_intermediateField_isImmediateSubfield (K : Subfield E) {x : E}
    (hno : ∀ b : K, ∃ a : K, v (x - a) < v (x - b)) :
    ∃ M : IntermediateField K E, (∃ y ∈ M, y ∉ K) ∧ IsImmediateSubfield v K M.toSubfield := by
  classical
  have hno' : ∀ b : K, ∃ a : K, v (x - algebraMap K E a) < v (x - algebraMap K E b) := hno
  have := approxFilter_neBot hno'
  by_cases hex : ∃ n : ℕ, ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree = n ∧ ∃ β : E, aeval β Q = 0 ∧
      ∀ a : K, v (β - x) < v (x - algebraMap K E a)
  · -- a root of smallest degree that is a limit
    obtain ⟨Q, hQ0, hQn, β, hβ, hlim⟩ := Nat.find_spec hex
    have hT : ∀ R : K[X], R.natDegree < Q.natDegree → ∃ c : ℝ≥0,
        ∀ᶠ a in approxFilter (fun a : K => v (x - algebraMap K E a)),
          v (algebraMap K E (R.eval a)) = c := fun R hR =>
      exists_eventually_valuation_eval_eq v R fun hR0 γ hγ => by
        by_contra hcon
        push Not at hcon
        exact Nat.find_min hex (hQn ▸ hR) ⟨R, hR0, rfl, γ, hγ, hcon⟩
    obtain ⟨-, himm, hβK⟩ := isImmediateIn_adjoin_of_limit_root v hno' hQ0 hβ hlim hT
    refine ⟨K⟮β⟯, ⟨β, IntermediateField.mem_adjoin_simple_self K β, fun h => hβK ?_⟩, ?_⟩
    · exact IntermediateField.mem_bot.2 ⟨⟨β, h⟩, rfl⟩
    · intro y hy hy0
      have hy' : y ∈ K⟮β⟯ := (IntermediateField.mem_toSubfield _ _).1 hy
      obtain ⟨c, hc⟩ := himm.1 y hy' hy0
      have hc0 : algebraMap K E c ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hc
        exact hy0 ((Valuation.zero_iff _).1 hc)
      have hyc : y / algebraMap K E c ∈ K⟮β⟯ :=
        div_mem hy' (IntermediateField.algebraMap_mem _ c)
      obtain ⟨c', hc'⟩ := himm.2 _ hyc
        (by rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)])
      refine ⟨algebraMap K E (c * c'), (c * c').2, ?_⟩
      have hsplit : y - algebraMap K E (c * c') =
          algebraMap K E c * (y / algebraMap K E c - algebraMap K E c') := by
        rw [map_mul, mul_sub, mul_div_cancel₀ _ hc0]
      rw [hsplit, map_mul, ← hc]
      exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 hy0) hc'
  · -- no polynomial has a root that is a limit
    have hT : ∀ R : K[X], ∃ c : ℝ≥0,
        ∀ᶠ a in approxFilter (fun a : K => v (x - algebraMap K E a)),
          v (algebraMap K E (R.eval a)) = c := fun R =>
      exists_eventually_valuation_eval_eq v R fun hR0 γ hγ => by
        by_contra hcon
        push Not at hcon
        exact hex ⟨_, R, hR0, rfl, γ, hγ, hcon⟩
    have hkey : ∀ R : K[X], ∀ᶠ a in approxFilter (fun a : K => v (x - algebraMap K E a)),
        v (aeval x R) = v (algebraMap K E (R.eval a)) ∧
          (v (algebraMap K E (R.eval a)) ≠ 0 →
            v (aeval x R - algebraMap K E (R.eval a)) < v (algebraMap K E (R.eval a))) := by
      intro R
      have h := eventually_valuation_eval₂_eq_of_hasseDeriv (v := v.comap (algebraMap K E)) v
        (algebraMap K E) (fun _ => rfl) (d := fun a : K => v (x - algebraMap K E a)) (s := x)
        (fun _ => rfl) hno' R fun j => hT _
      simpa only [aeval_def, Valuation.comap_apply] using h
    have hxK : x ∉ K := fun h => by
      obtain ⟨a, ha⟩ := hno ⟨x, h⟩
      rw [show ((⟨x, h⟩ : K) : E) = x from rfl, sub_self, map_zero] at ha
      exact not_lt_zero ha
    refine ⟨K⟮x⟯, ⟨x, IntermediateField.mem_adjoin_simple_self K x, hxK⟩, ?_⟩
    intro y hy hy0
    obtain ⟨r, s, rfl⟩ :=
      (IntermediateField.mem_adjoin_simple_iff K _).1 ((IntermediateField.mem_toSubfield _ _).1 hy)
    have hr0 : aeval x r ≠ 0 := fun h => hy0 (by rw [h, zero_div])
    have hs0 : aeval x s ≠ 0 := fun h => hy0 (by rw [h, div_zero])
    obtain ⟨a, ⟨hra, hra'⟩, hsa, hsa'⟩ := ((hkey r).and (hkey s)).exists
    have hr : v (aeval x r - algebraMap K E (r.eval a)) < v (aeval x r) := by
      have h := (Valuation.ne_zero_iff v).2 hr0
      rw [hra] at h ⊢
      exact hra' h
    have hs : v (aeval x s - algebraMap K E (s.eval a)) < v (aeval x s) := by
      have h := (Valuation.ne_zero_iff v).2 hs0
      rw [hsa] at h ⊢
      exact hsa' h
    refine ⟨algebraMap K E (r.eval a / s.eval a), (r.eval a / s.eval a).2, ?_⟩
    rw [map_div₀]
    exact Kaplansky.valuation_div_sub_div_lt v hr hs

/-- **A maximal immediate subfield is spherically complete.** Let `E` be spherically complete, and let `K` be immediate over `F` and maximal with this property. A family of balls of `K` that meet pairwise and have no common point in `K` has a common point `x` in `E`, which has no best approximation in `K`. Then `K` has a larger immediate extension in `E` (`Singularity.exists_intermediateField_isImmediateSubfield`). -/
theorem isSphericallyComplete_of_maximal (hE : IsSphericallyComplete v) {F K : Subfield E}
    (hK : IsImmediateSubfield v F K)
    (hmax : ∀ L : Subfield E, K ≤ L → IsImmediateSubfield v F L → L ≤ K) :
    IsSphericallyComplete (v.comap K.subtype) := by
  intro B hB
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := hE ((fun b : K × ℝ≥0 => ((b.1 : E), b.2)) '' B) (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    exact hB b hb b' hb')
  have hbest : ∀ b : K, ∃ a : K, v (x - a) < v (x - b) := by
    intro b
    obtain ⟨c, hc, hlt⟩ := hno b
    have hxc : v (x - c.1) ≤ c.2 := hx _ ⟨c, hc, rfl⟩
    have hlt' : v (x - c.1) < v ((b : E) - c.1) := hxc.trans_lt hlt
    refine ⟨c.1, ?_⟩
    rw [Valuation.map_sub_swap v x (b : E), show (b : E) - x = ((b : E) - c.1) - (x - c.1) by ring,
      Valuation.map_sub_eq_of_lt_left _ hlt']
    exact hlt'
  obtain ⟨M, ⟨y, hyM, hyK⟩, hM⟩ := exists_intermediateField_isImmediateSubfield K hbest
  have hKM : K ≤ M.toSubfield := fun z hz => M.algebraMap_mem ⟨z, hz⟩
  exact hyK (hmax _ hKM (hK.trans hM) hyM)

/-- **Spherically complete immediate subfields** (item F26-1b of the plan for Statement F). Let `E` be algebraically closed and spherically complete for a rank one valuation `v`. Every subfield `F` of `E` lies in a subfield `K'` that is spherically complete and immediate over `F`. -/
theorem exists_isSphericallyComplete_isImmediateSubfield (hE : IsSphericallyComplete v)
    (F : Subfield E) :
    ∃ K' : Subfield E, F ≤ K' ∧ IsSphericallyComplete (v.comap K'.subtype) ∧
      IsImmediateSubfield v F K' := by
  obtain ⟨K', hFK, hK, hmax⟩ := exists_maximal_isImmediateSubfield v F
  exact ⟨K', hFK, isSphericallyComplete_of_maximal hE hK hmax, hK⟩

end Kaplansky

section PBasis

variable {E : Type*} [Field E] {v : Valuation E ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Values of combinations over an immediate subfield.** Let `u` be an orthonormal `p`-basis of `F`, and let `K` be immediate over `F`. Then `|∑_I a_I^p u^I| = max_I |a_I|^p` for all coefficients `a_I ∈ K`. -/
theorem valuation_sum_of_isImmediateSubfield {F K : Subfield E} (himm : IsImmediateSubfield v F K)
    {u : σ → F} (hu : IsOrthonormalPBasis p (v.comap F.subtype) u) (a : (σ → Fin p) → K) :
    v (∑ α, (a α : E) ^ p * ∏ i, (u i : E) ^ (α i : ℕ)) =
      Finset.univ.sup fun α => v (a α : E) ^ p := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hF : ∀ c : (σ → Fin p) → F, v (∑ α, (c α : E) ^ p * ∏ i, (u i : E) ^ (α i : ℕ)) =
      Finset.univ.sup fun α => v (c α : E) ^ p := fun c => by
    have h := hu.valuation_sum c
    simp only [Valuation.comap_apply, Subfield.coe_subtype] at h
    push_cast at h
    exact h
  have hμ : ∀ α : σ → Fin p, v (∏ i, (u i : E) ^ (α i : ℕ)) = 1 := fun α => by
    have hu1 : ∀ i, v (u i : E) = 1 := hu.2
    simp only [map_prod, map_pow, hu1, one_pow, Finset.prod_const_one]
  -- approximations of the coefficients in `F`
  have hb : ∀ α, ∃ b : F, v ((a α : E) - b) < v (a α : E) ∨ ((a α : E) = 0 ∧ (b : E) = 0) := by
    intro α
    by_cases h : (a α : E) = 0
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
    · obtain ⟨y, hy, hlt⟩ := himm _ (a α).2 h
      exact ⟨⟨y, hy⟩, Or.inl hlt⟩
  choose b hb using hb
  have hbv : ∀ α, v (b α : E) = v (a α : E) := fun α => by
    rcases hb α with h | ⟨h, h'⟩
    · exact Kaplansky.valuation_eq_of_sub_lt v h
    · rw [h, h']
  set M := Finset.univ.sup fun α => v (a α : E) ^ p with hM
  have hsplit : ∑ α, (a α : E) ^ p * ∏ i, (u i : E) ^ (α i : ℕ) =
      ∑ α, (b α : E) ^ p * ∏ i, (u i : E) ^ (α i : ℕ) +
        ∑ α, ((a α : E) - b α) ^ p * ∏ i, (u i : E) ^ (α i : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← add_mul, ← add_pow_char, show (b α : E) + ((a α : E) - b α) = a α by ring]
  have hfirst : v (∑ α, (b α : E) ^ p * ∏ i, (u i : E) ^ (α i : ℕ)) = M := by
    rw [hF b, hM]
    simp only [hbv]
  rcases eq_or_ne M 0 with hM0 | hM0
  · have ha0 : ∀ α, (a α : E) = 0 := fun α => by
      have h : v (a α : E) ^ p ≤ M :=
        Finset.le_sup (f := fun α => v (a α : E) ^ p) (Finset.mem_univ α)
      rw [hM0, nonpos_iff_eq_zero, pow_eq_zero_iff hp0, Valuation.zero_iff] at h
      exact h
    rw [hM0]
    simp [ha0, zero_pow hp0]
  · have hsecond : v (∑ α, ((a α : E) - b α) ^ p * ∏ i, (u i : E) ^ (α i : ℕ)) < M := by
      refine Valuation.map_sum_lt v hM0 fun α _ => ?_
      rw [map_mul, hμ, mul_one, map_pow]
      rcases hb α with h | ⟨h, h'⟩
      · exact (pow_lt_pow_left₀ h zero_le hp0).trans_le
          (Finset.le_sup (f := fun α => v (a α : E) ^ p) (Finset.mem_univ α))
      · rw [h, h', sub_zero, map_zero, zero_pow hp0]
        exact pos_iff_ne_zero.2 hM0
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hsecond.trans_eq hfirst.symm), hfirst]

/-- **The `p`-basis passes to an immediate extension** (item F26-1b of the plan for Statement F). Let `K ⊇ F` be spherically complete and immediate over `F`. Then an orthonormal `p`-basis `u` of `F` is an orthonormal `p`-basis of `K`. -/
theorem IsOrthonormalPBasis.of_isImmediateSubfield {F K : Subfield E} (hFK : F ≤ K)
    (hsc : IsSphericallyComplete (v.comap K.subtype)) (himm : IsImmediateSubfield v F K)
    {u : σ → F} (hu : IsOrthonormalPBasis p (v.comap F.subtype) u) :
    IsOrthonormalPBasis p (v.comap K.subtype) fun i => (⟨u i, hFK (u i).2⟩ : K) := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : CharP K p := (RingHom.charP_iff K.subtype K.subtype.injective p).mpr ‹_›
  set τ : σ → K := fun i => ⟨u i, hFK (u i).2⟩ with hτ
  have hτ1 : ∀ i, (v.comap K.subtype) (τ i) = 1 := hu.2
  have hK : ∀ a : (σ → Fin p) → K, (v.comap K.subtype) (∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) =
      Finset.univ.sup fun α => (v.comap K.subtype) (a α) ^ p := fun a => by
    simp only [Valuation.comap_apply, Subfield.coe_subtype, hτ]
    push_cast
    exact valuation_sum_of_isImmediateSubfield himm hu a
  have hterm : ∀ (a : (σ → Fin p) → K) (α : σ → Fin p),
      (v.comap K.subtype) (a α ^ p * ∏ i, τ i ^ (α i : ℕ)) = (v.comap K.subtype) (a α) ^ p :=
    fun a α => by
      rw [map_mul, map_pow, map_prod]
      simp only [map_pow, hτ1, one_pow, Finset.prod_const_one, mul_one]
  -- linear independence over `K^p`
  have hli : LinearIndependent (frobenius K p).fieldRange
      (fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
    choose a ha using fun β => RingHom.mem_fieldRange.1 (g β).2
    have hsum : ∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun β _ => ?_
      show _ = (g β : K) * _
      rw [← ha β]
      rfl
    have h0 := hK a
    rw [hsum, map_zero] at h0
    have ha0 : (v.comap K.subtype) (a α) ^ p = 0 := le_antisymm
      ((Finset.le_sup (f := fun β => (v.comap K.subtype) (a β) ^ p) (Finset.mem_univ α)).trans
        h0.symm.le) zero_le
    rw [pow_eq_zero_iff hp0, Valuation.zero_iff] at ha0
    apply Subtype.ext
    rw [← ha α, ha0, frobenius_def, zero_pow hp0]
    rfl
  -- approximation by combinations over `F^p`
  have happrox : ∀ f : K, f ≠ 0 → ∃ a : (σ → Fin p) → K,
      (v.comap K.subtype) (f - ∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) <
        (v.comap K.subtype) f := by
    intro f hf
    have hf0 : (f : E) ≠ 0 := fun h => hf (Subtype.ext h)
    obtain ⟨y, hy, hfy⟩ := himm f f.2 hf0
    have hmem : (⟨y, hy⟩ : F) ∈ Submodule.span (frobenius F p).fieldRange
        (Set.range fun α : σ → Fin p => ∏ i, u i ^ (α i : ℕ)) := by
      rw [hu.1.1.2]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    choose b hb using fun α => RingHom.mem_fieldRange.1 (c α).2
    have hc' : ∑ α, b α ^ p * ∏ i, u i ^ (α i : ℕ) = ⟨y, hy⟩ := by
      rw [← hc]
      refine Finset.sum_congr rfl fun α _ => ?_
      show _ = (c α : F) * _
      rw [← hb α]
      rfl
    have hcE : ∑ α, ((b α : F) : E) ^ p * ∏ i, ((u i : F) : E) ^ (α i : ℕ) = y := by
      have h := congrArg (fun z : F => (z : E)) hc'
      push_cast at h
      exact h
    refine ⟨fun α => ⟨b α, hFK (b α).2⟩, ?_⟩
    simp only [Valuation.comap_apply, Subfield.coe_subtype, hτ]
    push_cast
    rw [hcE]
    exact hfy
  -- spanning, from spherical completeness
  have hspan : Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨a, rfl⟩ := exists_eq_sum_pow_mul_of_isSphericallyComplete hsc
      (fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ))
      (fun b j => by
        rw [hK b, hterm b j]
        exact Finset.le_sup (f := fun α => (v.comap K.subtype) (b α) ^ p) (Finset.mem_univ j))
      happrox f
    refine Submodule.sum_mem _ fun α _ => ?_
    have hmem : a α ^ p ∈ (frobenius K p).fieldRange := ⟨a α, frobenius_def _ _⟩
    exact Submodule.smul_mem _ (⟨_, hmem⟩ : (frobenius K p).fieldRange)
      (Submodule.subset_span ⟨α, rfl⟩)
  refine ⟨⟨⟨hli, hspan⟩, fun a => ?_⟩, hτ1⟩
  rw [hK a]
  simp only [hterm]

end PBasis

end Singularity
