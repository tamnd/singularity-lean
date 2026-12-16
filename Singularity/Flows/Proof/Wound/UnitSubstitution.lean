/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Unit substitutions of universal fibres

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).

A unit substitution (`Singularity.Model.IsUnitSubst`) is a family `σ` of integral series without
constant terms that has an integral inverse for substitution. Substituting `σ` into a universal
fibre gives a universal fibre again. Each coefficient of `Ψ'(h) - ι(h)` of a contractive fibre
`Ψ'` in an isometric extension is bounded by some coefficient of `Ψ(h) - η(h)` of a universal
fibre `Ψ`.

Over an algebraically closed field, a polynomial `g` whose constant term is at most some
coefficient `g_d`, `d ≥ 1`, in absolute value has a root in the closed unit disc. The shear
`X_l ↦ X_l + s X^μ` makes the coefficient at `a + K μ` a polynomial in `s` with constant term
`f_(a + K μ)`. When `a_l = 0`, its coefficient at `s^K` is exactly `f_(a + K e_l)`: the whole
exponent `K` of `X_l` moves, so the binomial coefficient is `1`, and the argument works in every
characteristic. This moves any value `c` with `|c| ≤ |f_v|` into a coefficient of `f` by a unit
substitution, in two cases: at least two variables, or `|f_((e+1)v)| ≤ |f_v|` for some `e ≥ 1`.

## Main results

* `Singularity.Model.exists_isRoot_valuation_le_one`: the root in the closed unit disc.
* `Singularity.Model.IsUniversalFibre.unitSubst`: a unit substitution keeps a universal fibre.
* `Singularity.Model.IsUniversalFibre.exists_coeff_ge`: the coefficients of a universal fibre bound
  those of every contractive fibre in an isometric extension.
* `Singularity.Model.exists_coeff_subst_shearSubst_eq`: the shear places a value in a coefficient.
* `Singularity.Model.exists_isUnitSubst_coeff_subst_eq`: placing a value in a coefficient by a
  unit substitution.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc LineFlows

section Root

variable {P : Type*} [Field P]

theorem coeff_mul_isNearOne (w : Valuation P ℝ≥0) {f g : Polynomial P}
    (hf : f.coeff 0 = 1 ∧ ∀ d, 1 ≤ d → w (f.coeff d) < 1)
    (hg : g.coeff 0 = 1 ∧ ∀ d, 1 ≤ d → w (g.coeff d) < 1) :
    (f * g).coeff 0 = 1 ∧ ∀ d, 1 ≤ d → w ((f * g).coeff d) < 1 := by
  have hle : ∀ {q : Polynomial P}, (q.coeff 0 = 1 ∧ ∀ d, 1 ≤ d → w (q.coeff d) < 1) →
      ∀ i, w (q.coeff i) ≤ 1 := fun hq i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hq.1, map_one]
    · exact (hq.2 i hi).le
  refine ⟨by rw [Polynomial.mul_coeff_zero, hf.1, hg.1, one_mul], fun d hd => ?_⟩
  rw [Polynomial.coeff_mul]
  refine Valuation.map_sum_lt w one_ne_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, hf.1, map_one, one_mul]
    exact hg.2 _ (by omega)
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le) (hle hg x.2)) (hf.2 _ h1)

/-- Over an algebraically closed field, a polynomial whose constant term is at most some
coefficient `g_d`, `d ≥ 1`, in absolute value has a root in the closed unit disc. -/
theorem exists_isRoot_valuation_le_one [IsAlgClosed P] (w : Valuation P ℝ≥0)
    {f : Polynomial P} {d : ℕ} (hd : 1 ≤ d) (h : w (f.coeff 0) ≤ w (f.coeff d)) :
    ∃ s, w s ≤ 1 ∧ f.IsRoot s := by
  by_contra! hne
  have h0 : f.coeff 0 ≠ 0 := fun h0 =>
    hne 0 (by simp) (by rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, h0])
  have hroot : ∀ r ∈ f.roots, 1 < w r := fun r hr =>
    lt_of_not_ge fun hle => hne r hle (Polynomial.isRoot_of_mem_roots hr)
  obtain ⟨a, G, hG, hnear⟩ : ∃ (a : P) (G : Polynomial P), f = Polynomial.C a * G ∧
      (G.coeff 0 = 1 ∧ ∀ i, 1 ≤ i → w (G.coeff i) < 1) := by
    refine ⟨f.leadingCoeff * (f.roots.map fun r => -r).prod,
      (f.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod, ?_, ?_⟩
    · calc f = Polynomial.C f.leadingCoeff *
            (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
            (IsAlgClosed.splits f).eq_prod_roots
        _ = Polynomial.C f.leadingCoeff * (f.roots.map fun r =>
            Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X)).prod := by
          congr 2
          refine Multiset.map_congr rfl fun r hr => ?_
          have hr0 : r ≠ 0 := fun h0 => by
            have := hroot r hr
            rw [h0, map_zero] at this
            exact absurd this (not_lt.2 zero_le_one)
          have hC : Polynomial.C r * Polynomial.C r⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
          rw [map_neg]
          linear_combination (-Polynomial.X) * hC
        _ = _ := by
          rw [Multiset.prod_map_mul, map_mul, map_multiset_prod, Multiset.map_map, mul_assoc]
          rfl
    · refine Multiset.prod_induction
        (fun g : Polynomial P => g.coeff 0 = 1 ∧ ∀ i, 1 ≤ i → w (g.coeff i) < 1) _
        (fun _ _ ha hb => coeff_mul_isNearOne w ha hb)
        ⟨Polynomial.coeff_one_zero, fun i hi => by
          rw [Polynomial.coeff_one, ite_eq_right (by omega), map_zero]
          exact one_pos⟩ fun g hg => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hg
      refine ⟨by simp, fun i hi => ?_⟩
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega), Polynomial.coeff_C_mul_X,
        zero_sub, Valuation.map_neg]
      split_ifs
      · rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (hroot r hr)
      · rw [map_zero]
        exact one_pos
  have hc : f.coeff 0 = a := by rw [hG, Polynomial.coeff_C_mul, hnear.1, mul_one]
  have hcd : f.coeff d = a * G.coeff d := by rw [hG, Polynomial.coeff_C_mul]
  have ha : a ≠ 0 := hc ▸ h0
  rw [hc, hcd, map_mul] at h
  exact absurd h (not_le.2 (mul_lt_of_lt_one_right ((Valuation.pos_iff w).2 ha) (hnear.2 d hd)))

end Root

section Subst

variable {P : Type*} [Field P] {m : ℕ}

/-- A unit substitution: integral series without constant terms with an integral inverse for
substitution. -/
structure IsUnitSubst (w : Valuation P ℝ≥0) (σ : Fin m → MvPowerSeries (Fin m) P) : Prop where
  constantCoeff_eq : ∀ l, constantCoeff (σ l) = 0
  coeff_le : ∀ l u, w (coeff u (σ l)) ≤ 1
  exists_inv : ∃ σ' : Fin m → MvPowerSeries (Fin m) P, (∀ l, constantCoeff (σ' l) = 0) ∧
    (∀ l u, w (coeff u (σ' l)) ≤ 1) ∧ ∀ l, subst σ' (σ l) = X l

variable {w : Valuation P ℝ≥0} {σ : Fin m → MvPowerSeries (Fin m) P}

theorem IsUnitSubst.hasSubst (hσ : IsUnitSubst w σ) : HasSubst σ :=
  hasSubst_of_constantCoeff_zero hσ.constantCoeff_eq

theorem IsUnitSubst.subst_sub_C (hσ : IsUnitSubst w σ) (g : MvPowerSeries (Fin m) P) (x : P) :
    subst σ g - C x = subst σ (g - C x) := by
  rw [subst_sub hσ.hasSubst, subst_C]

variable (w) in
theorem isUnitSubst_X : IsUnitSubst w (X : Fin m → MvPowerSeries (Fin m) P) where
  constantCoeff_eq _ := constantCoeff_X _
  coeff_le := valuation_coeff_X_le_one w
  exists_inv := ⟨X, fun _ => constantCoeff_X _, valuation_coeff_X_le_one w,
    fun l => subst_X HasSubst.X l⟩

end Subst

section Fibre

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {m : ℕ} {σ : Fin m → MvPowerSeries (Fin m) P}

/-- The fibre `h ↦ Ψ(h)(σ)` after a unit substitution `σ`. -/
noncomputable def unitSubstFibre (hσ : IsUnitSubst w σ) (Ψ : K →ₐ[k] MvPowerSeries (Fin m) P) :
    K →ₐ[k] MvPowerSeries (Fin m) P :=
  ((substAlgHom hσ.hasSubst).restrictScalars k).comp Ψ

theorem unitSubstFibre_apply (hσ : IsUnitSubst w σ) (Ψ : K →ₐ[k] MvPowerSeries (Fin m) P)
    (h : K) : unitSubstFibre hσ Ψ h = subst σ (Ψ h) := by
  simp [unitSubstFibre]

theorem IsContractiveFibre.constantCoeff_sub_C {Q : Type u} [Field Q] [Algebra k Q]
    {w' : Valuation Q ℝ≥0} {τ : Type*} {B : IntermediateField k K} {ι : K →ₐ[k] Q}
    {Ψ : K →ₐ[k] MvPowerSeries τ Q} (hΨ : IsContractiveFibre w' B ι Ψ) (h : K) :
    constantCoeff (Ψ h - C (ι h)) = 0 := by
  rw [map_sub, hΨ.constantCoeff_eq, constantCoeff_C, sub_self]

variable {B : IntermediateField k K} {η : K →ₐ[k] P}

theorem IsContractiveFibre.unitSubst {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsContractiveFibre w B η Ψ) (hσ : IsUnitSubst w σ) :
    IsContractiveFibre w B η (unitSubstFibre hσ Ψ) where
  constantCoeff_eq h := by
    have := constantCoeff_subst_eq_zero hσ.hasSubst hσ.constantCoeff_eq
      (hΨ.constantCoeff_sub_C h)
    rw [← hσ.subst_sub_C, map_sub, constantCoeff_C, sub_eq_zero] at this
    rwa [unitSubstFibre_apply]
  valuation_coeff_le h u := by
    rw [unitSubstFibre_apply]
    exact coeff_subst_le w hσ.constantCoeff_eq hσ.coeff_le (hΨ.valuation_coeff_le h) u
  eq_C h hh := by rw [unitSubstFibre_apply, hΨ.eq_C h hh, subst_C]

/-- **Item E1.** A unit substitution keeps a universal fibre universal. -/
theorem IsUniversalFibre.unitSubst {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsUniversalFibre w B η y Ψ) (hσ : IsUnitSubst w σ) :
    IsUniversalFibre w B η y (unitSubstFibre hσ Ψ) where
  isContractiveFibre := hΨ.isContractiveFibre.unitSubst hσ
  det_ne_zero := by
    obtain ⟨σ', h0', -, hinv⟩ := hσ.exists_inv
    have hSS : (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) *
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ' a)) = 1 := by
      ext l b
      have h := congrArg (coeff (Finsupp.single b 1)) (hinv l)
      rw [coeff_single_subst h0', coeff_X] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      rw [h]
      simp [Finsupp.single_left_inj one_ne_zero, eq_comm]
    have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (unitSubstFibre hσ Ψ (y a))) =
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))) *
          (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
      ext a b
      rw [Matrix.of_apply, unitSubstFibre_apply, coeff_single_subst hσ.constantCoeff_eq,
        Matrix.mul_apply]
      rfl
    rw [hM, Matrix.det_mul]
    refine mul_ne_zero hΨ.det_ne_zero fun h => ?_
    simpa [Matrix.det_mul, h] using congrArg Matrix.det hSS
  factor Q _ _ w' i hi m' Ψ' hΨ' := by
    obtain ⟨σ', h0', h1', hinv⟩ := hσ.exists_inv
    obtain ⟨τ, hτ, hfac⟩ := hΨ.factor Q w' i hi m' Ψ' hΨ'
    have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).1
    have hσ's : HasSubst σ' := hasSubst_of_constantCoeff_zero h0'
    have hτ'0 : ∀ l, constantCoeff (subst τ (MvPowerSeries.map (i : P →+* Q) (σ' l))) = 0 :=
      fun l => constantCoeff_subst_eq_zero hτs (fun l => (hτ l).1)
        (by rw [constantCoeff_map, h0', map_zero])
    refine ⟨fun l => subst τ (MvPowerSeries.map (i : P →+* Q) (σ' l)),
      fun l => ⟨hτ'0 l, fun u => ?_⟩, fun h => ?_⟩
    · exact coeff_subst_le w' (fun l => (hτ l).1) (fun l => (hτ l).2)
        (fun v => by rw [coeff_map]; exact (hi _).trans_le (h1' l v)) u
    · have hτ' : ∀ s, subst (fun l => subst τ (MvPowerSeries.map (i : P →+* Q) (σ' l)))
          (MvPowerSeries.map (i : P →+* Q) (σ s)) = τ s := fun s => by
        rw [← subst_comp_subst_apply (hσ's.map _) hτs, ← map_subst hσ's, hinv s, map_X,
          subst_X hτs]
      rw [hfac h, unitSubstFibre_apply, map_subst hσ.hasSubst,
        subst_comp_subst_apply (hσ.hasSubst.map _) (hasSubst_of_constantCoeff_zero hτ'0)]
      simp only [hτ']

/-- A sum in a valued field is bounded by one of the bounds of its terms. -/
theorem exists_valuation_sum_le {ι Q : Type*} [Field Q] [Nonempty ι] (w' : Valuation Q ℝ≥0)
    (s : Finset ι) (f : ι → Q) (b : ι → ℝ≥0) (h : ∀ d, w' (f d) ≤ b d) :
    ∃ d, w' (∑ x ∈ s, f x) ≤ b d := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨Classical.arbitrary ι, by simp⟩
  · obtain ⟨d₀, -, hd₀⟩ := s.exists_max_image b hs
    exact ⟨d₀, Valuation.map_sum_le w' fun d hd => (h d).trans (hd₀ d hd)⟩

/-- **Item E2.** Each coefficient of `Ψ'(h) - ι(h)` of a contractive fibre `Ψ'` in an isometric
extension is bounded by some coefficient of `Ψ(h) - η(h)` of a universal fibre `Ψ`. -/
theorem IsUniversalFibre.exists_coeff_ge {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsUniversalFibre w B η y Ψ) {Q : Type u} [Field Q] [Algebra k Q]
    {w' : Valuation Q ℝ≥0} {i : P →ₐ[k] Q} (hi : ∀ x, w' (i x) = w x) {m' : ℕ}
    {Ψ' : K →ₐ[k] MvPowerSeries (Fin m') Q} (hΨ' : IsContractiveFibre w' B (i.comp η) Ψ')
    (h : K) (u : Fin m' →₀ ℕ) :
    ∃ v, w' (coeff u (Ψ' h - C (i (η h)))) ≤ w (coeff v (Ψ h - C (η h))) := by
  obtain ⟨τ, hτ, hfac⟩ := hΨ.factor Q w' i hi m' Ψ' hΨ'
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).1
  have heq : Ψ' h - C (i (η h)) =
      subst τ (MvPowerSeries.map (i : P →+* Q) (Ψ h - C (η h))) := by
    rw [hfac h, map_sub, map_C, subst_sub hτs, subst_C]
    rfl
  rw [heq, coeff_subst hτs, finsum_eq_sum _ (coeff_subst_finite hτs _ u)]
  refine exists_valuation_sum_le w' _ _ (fun d => w (coeff d (Ψ h - C (η h)))) fun d => ?_
  rw [smul_eq_mul, map_mul, coeff_map]
  have h1 : w' (coeff u (d.prod fun s e => τ s ^ e)) ≤ 1 := by
    have := coeff_subst_le w' (fun l => (hτ l).1) (fun l => (hτ l).2)
      (f := monomial d (1 : Q)) (B := 1) (fun v => by
        rw [coeff_monomial]
        split_ifs <;> simp) u
    rwa [subst_monomial hτs, map_one, one_mul] at this
  calc _ ≤ w' (i (coeff d (Ψ h - C (η h)))) * 1 := mul_le_mul_of_nonneg_left h1 zero_le
    _ = w (coeff d (Ψ h - C (η h))) := by rw [mul_one]; exact hi _

end Fibre

section Shear

variable {m : ℕ}

/-- The shear `X_l ↦ X_l + r X^μ`, fixing the other variables. -/
noncomputable def shearSubst {R : Type*} [CommRing R] (l : Fin m) (μ : Fin m →₀ ℕ) (r : R)
    (i : Fin m) : MvPowerSeries (Fin m) R :=
  X i + if i = l then monomial μ r else 0

variable {R : Type*} [CommRing R] {l : Fin m} {μ : Fin m →₀ ℕ}

theorem constantCoeff_shearSubst (hμ : μ ≠ 0) (r : R) (i : Fin m) :
    constantCoeff (shearSubst l μ r i) = 0 := by
  rw [shearSubst, ← coeff_zero_eq_constantCoeff_apply, map_add, coeff_X,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_add]
  split_ifs
  · rw [coeff_monomial, ite_eq_right hμ.symm]
  · exact map_zero _

theorem map_shearSubst {S : Type*} [CommRing S] (h : R →+* S) (r : R) (i : Fin m) :
    MvPowerSeries.map h (shearSubst l μ r i) = shearSubst l μ (h r) i := by
  rw [shearSubst, shearSubst, map_add, map_X]
  split_ifs
  · rw [map_monomial]
  · rw [map_zero]

theorem prod_shearSubst_pow (r : R) (d : Fin m →₀ ℕ) :
    (d.prod fun i n => shearSubst l μ r i ^ n) =
      monomial (d.erase l) 1 * (X l + monomial μ r) ^ d l := by
  rw [← Finsupp.mul_prod_erase' d l (fun i n => shearSubst l μ r i ^ n) fun _ => pow_zero _,
    mul_comm]
  congr 1
  · rw [Finsupp.prod_congr (g2 := fun i n => (X i : MvPowerSeries (Fin m) R) ^ n)]
    · have h := congrFun (subst_self (σ := Fin m) (R := R)) (monomial (d.erase l) 1)
      rw [subst_monomial HasSubst.X, map_one, one_mul] at h
      exact h
    · intro i hi
      have hil : i ≠ l := by
        rintro rfl
        simp at hi
      rw [shearSubst, ite_eq_right hil, add_zero]
  · rw [shearSubst, ite_eq_left rfl]

theorem pow_X_add_monomial (r : R) (n : ℕ) :
    (X l + monomial μ r) ^ n = ∑ k ∈ Finset.range (n + 1),
      monomial (k • μ + (n - k) • Finsupp.single l 1) (r ^ k) * C (n.choose k : R) := by
  rw [X_def, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monomial_pow, monomial_pow, one_pow, monomial_mul_monomial, mul_one, map_natCast]

variable {P : Type*} [Field P]

/-- The coefficient at `s^K` of the coefficient at `a + K μ` of the shear of `X^d`. -/
theorem coeff_coeff_prod_shearSubst {a : Fin m →₀ ℕ} (ha : a l = 0) (K : ℕ)
    (d : Fin m →₀ ℕ) :
    (coeff (a + K • μ) (d.prod fun i n =>
      shearSubst l μ (Polynomial.X : Polynomial P) i ^ n)).coeff K =
      if d = a + Finsupp.single l K then 1 else 0 := by
  rw [prod_shearSubst_pow, pow_X_add_monomial, Finset.mul_sum, map_sum,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ k, (coeff (a + K • μ) (monomial (d.erase l) (1 : Polynomial P) *
      (monomial (k • μ + (d l - k) • Finsupp.single l 1) (Polynomial.X ^ k) *
        C ((d l).choose k : Polynomial P)))).coeff K =
      if a + K • μ = d.erase l + (k • μ + (d l - k) • Finsupp.single l 1) ∧ k = K then
        ((d l).choose k : P) else 0 := by
    intro k
    rw [← mul_assoc, monomial_mul_monomial, one_mul, coeff_mul_C, coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [h2.2, mul_comm, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · rw [mul_comm, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right fun h => h2 ⟨h1, h.symm⟩]
    · exact absurd h2.1 h1
    · rw [zero_mul, Polynomial.coeff_zero]
  simp only [hterm]
  rw [Finset.sum_eq_single K (fun b _ hb => by rw [ite_eq_right fun h => hb h.2])
    (fun hK => by
      rw [Finset.mem_range, not_lt] at hK
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, ite_self])]
  have herase : ∀ {a' : Fin m →₀ ℕ}, a' l = 0 → (a' + Finsupp.single l K).erase l = a' :=
    fun {a'} ha' => by
      ext i
      rcases eq_or_ne i l with rfl | hi
      · simp [ha']
      · rw [Finsupp.erase_ne hi, Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero]
  by_cases hd : d = a + Finsupp.single l K
  · subst hd
    have hl : (a + Finsupp.single l K) l = K := by simp [ha]
    rw [ite_eq_left rfl, ite_eq_left ⟨by rw [herase ha, hl, Nat.sub_self, zero_smul, add_zero], rfl⟩, hl,
      Nat.choose_self, Nat.cast_one]
  · rw [ite_eq_right hd]
    split_ifs with h
    · have h1 : a = d.erase l + (d l - K) • Finsupp.single l 1 :=
        add_right_cancel (b := K • μ) (by rw [h.1]; abel)
      have h2 : d l - K = 0 := by
        have h3 := congrArg (· l) h1
        simp [ha] at h3
        omega
      rcases lt_or_eq_of_le (Nat.sub_eq_zero_iff_le.1 h2) with hlt | heq
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      · refine absurd ?_ hd
        rw [h1, h2, zero_smul, add_zero, ← heq, Finsupp.erase_add_single]
    · rfl

/-- The coefficient at `D` after the shear is a polynomial `Q` in the shear parameter, with
constant term `f_D` and, for `D = a + K μ` with `a_l = 0`, coefficient `f_(a + K e_l)` at
`s^K`. -/
theorem exists_polynomial_coeff_subst_shearSubst (f : MvPowerSeries (Fin m) P) (hμ : μ ≠ 0)
    (D : Fin m →₀ ℕ) :
    ∃ Q : Polynomial P, (∀ s, Q.eval s = coeff D (subst (shearSubst l μ s) f)) ∧
      Q.coeff 0 = coeff D f ∧ ∀ (a : Fin m →₀ ℕ) (K : ℕ), D = a + K • μ → a l = 0 →
        Q.coeff K = coeff (a + Finsupp.single l K) f := by
  have hT : HasSubst (shearSubst l μ (Polynomial.X : Polynomial P)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_shearSubst hμ _)
  have heval : ∀ s : P, (coeff D (subst (shearSubst l μ Polynomial.X)
      (MvPowerSeries.map Polynomial.C f))).eval s = coeff D (subst (shearSubst l μ s) f) := by
    intro s
    have hmapC : MvPowerSeries.map (Polynomial.evalRingHom s)
        (MvPowerSeries.map Polynomial.C f) = f := by
      ext u
      simp [coeff_map]
    have h2 := congrArg (coeff D)
      (map_subst hT (h := Polynomial.evalRingHom s) (MvPowerSeries.map Polynomial.C f))
    rw [coeff_map, hmapC] at h2
    simp only [map_shearSubst, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h2
    exact h2
  refine ⟨_, heval, ?_, fun a K hD ha => ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, heval 0]
    have h0 : shearSubst l μ (0 : P) = X := by
      funext i
      simp [shearSubst]
    rw [h0, congrFun subst_self f, id]
  · subst hD
    have h := (Polynomial.lcoeff P K).toAddMonoidHom.map_finsum
      (coeff_subst_finite hT (MvPowerSeries.map Polynomial.C f) (a + K • μ))
    simp only [LinearMap.toAddMonoidHom_coe, Polynomial.lcoeff_apply] at h
    rw [coeff_subst hT, h, finsum_eq_single _ (a + Finsupp.single l K)]
    · rw [coeff_map, smul_eq_mul, Polynomial.coeff_C_mul, coeff_coeff_prod_shearSubst ha,
        ite_eq_left rfl, mul_one]
    · intro d hd
      rw [coeff_map, smul_eq_mul, Polynomial.coeff_C_mul, coeff_coeff_prod_shearSubst ha,
        ite_eq_right hd, mul_zero]

/-- **Item E4.** A value `c` with `|c|` and `|f_(a + K μ)|` at most `|f_(a + K e_l)|` is the
coefficient at `a + K μ` of `f` after the shear by some `s` with `|s| ≤ 1`. -/
theorem exists_coeff_subst_shearSubst_eq [IsAlgClosed P] (w : Valuation P ℝ≥0)
    (f : MvPowerSeries (Fin m) P) {a : Fin m →₀ ℕ} (hμ : μ ≠ 0) (ha : a l = 0) {K : ℕ}
    (hK : 1 ≤ K) {c : P} (hc : w c ≤ w (coeff (a + Finsupp.single l K) f))
    (hD : w (coeff (a + K • μ) f) ≤ w (coeff (a + Finsupp.single l K) f)) :
    ∃ s, w s ≤ 1 ∧ coeff (a + K • μ) (subst (shearSubst l μ s) f) = c := by
  obtain ⟨Q, heval, h0, hQ⟩ := exists_polynomial_coeff_subst_shearSubst f (l := l) hμ (a + K • μ)
  obtain ⟨s, hs, hroot⟩ := exists_isRoot_valuation_le_one w (f := Q - Polynomial.C c) hK (by
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C,
      ite_eq_right (by omega), sub_zero, h0, hQ a K rfl ha]
    exact Valuation.map_sub_le w hD hc)
  refine ⟨s, hs, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hroot
  rw [← heval, hroot]

theorem valuation_coeff_shearSubst_le (w : Valuation P ℝ≥0) {s : P} (hs : w s ≤ 1)
    (i : Fin m) (u : Fin m →₀ ℕ) : w (coeff u (shearSubst l μ s i)) ≤ 1 := by
  rw [shearSubst, map_add]
  refine Valuation.map_add_le w (valuation_coeff_X_le_one w i u) ?_
  split_ifs
  · rw [coeff_monomial]
    split_ifs
    · exact hs
    · rw [map_zero]
      exact zero_le_one
  · rw [map_zero, map_zero]
    exact zero_le_one

/-- The shear `X_l ↦ X_l + s X_l'`, `l' ≠ l`, with `|s| ≤ 1` is a unit substitution. -/
theorem isUnitSubst_shearSubst_single (w : Valuation P ℝ≥0) {l' : Fin m} (hl : l' ≠ l) {s : P}
    (hs : w s ≤ 1) : IsUnitSubst w (shearSubst l (Finsupp.single l' 1) s) where
  constantCoeff_eq := constantCoeff_shearSubst (Finsupp.single_ne_zero.2 one_ne_zero) s
  coeff_le := valuation_coeff_shearSubst_le w hs
  exists_inv := by
    have hσ' : HasSubst (shearSubst l (Finsupp.single l' 1) (-s)) :=
      hasSubst_of_constantCoeff_zero
        (constantCoeff_shearSubst (Finsupp.single_ne_zero.2 one_ne_zero) _)
    refine ⟨shearSubst l (Finsupp.single l' 1) (-s),
      constantCoeff_shearSubst (Finsupp.single_ne_zero.2 one_ne_zero) _,
      valuation_coeff_shearSubst_le w (by rwa [Valuation.map_neg]), fun i => ?_⟩
    rcases eq_or_ne i l with rfl | hi
    · rw [shearSubst, ite_eq_left rfl, subst_add hσ', subst_X hσ', subst_monomial hσ',
        prod_shearSubst_pow, Finsupp.single_eq_of_ne hl.symm, pow_zero, mul_one,
        Finsupp.erase_single_ne hl.symm, ← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one,
        shearSubst, ite_eq_left rfl, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
    · rw [shearSubst, ite_eq_right hi, add_zero, subst_X hσ', shearSubst, ite_eq_right hi, add_zero]

/-- The shear `X_l ↦ X_l + s X^μ` with `μ` of degree at least `2` and `|s| ≤ 1` is a unit
substitution. Its inverse is the formal inverse `Singularity.Polydisc.inverse`. -/
theorem isUnitSubst_shearSubst_of_two_le (w : Valuation P ℝ≥0) (hμ : 2 ≤ μ.degree) {s : P}
    (hs : w s ≤ 1) : IsUnitSubst w (shearSubst l μ s) where
  constantCoeff_eq := constantCoeff_shearSubst (by rintro rfl; simp at hμ) s
  coeff_le := valuation_coeff_shearSubst_le w hs
  exists_inv := by
    set e : Fin m → MvPowerSeries (Fin m) P := fun i => if i = l then monomial μ s else 0
    have he : ∀ i, 2 ≤ (e i).order := fun i => by
      simp only [e]
      split_ifs
      · have h := nat_le_order (f := monomial μ s) (n := 2) fun u hu => by
          rw [coeff_monomial, ite_eq_right]
          rintro rfl
          omega
        exact_mod_cast h
      · simp
    have hc : ∀ i u, w (coeff u (e i)) ≤ 1 := fun i u => by
      simp only [e]
      split_ifs
      · rw [coeff_monomial]
        split_ifs
        · exact hs
        · rw [map_zero]
          exact zero_le_one
      · rw [map_zero, map_zero]
        exact zero_le_one
    have hb := fun i => isGaussBounded_of_coeff_le w (hc i)
    refine ⟨inverse e, constantCoeff_inverse he, fun i u => ?_, fun i => subst_inverse he i⟩
    have h := gaussNorm_inverse_le (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos) he
      (fun i => (hb i).1) (fun i => (hb i).2) i
    have h2 : (w (coeff u (inverse e i)) : ℝ) ≤ 1 := (coeff_le_gaussNorm w h.1 u).trans h.2
    exact_mod_cast h2

/-- **Item E5.** Over an algebraically closed field, a value `c` with `|c| ≤ |f_v|` is a coefficient
of `f(σ)` for some unit substitution `σ`, when there are at least two variables or when
`|f_((e+1)v)| ≤ |f_v|` for some `e ≥ 1`. -/
theorem exists_isUnitSubst_coeff_subst_eq [IsAlgClosed P] (w : Valuation P ℝ≥0)
    {f : MvPowerSeries (Fin m) P} (hf : constantCoeff f = 0) (c : P) {v : Fin m →₀ ℕ}
    (hv : w c ≤ w (coeff v f))
    (hm : 2 ≤ m ∨ ∃ e, 1 ≤ e ∧ w (coeff ((e + 1) • v) f) ≤ w (coeff v f)) :
    ∃ σ, IsUnitSubst w σ ∧ ∃ D, coeff D (subst σ f) = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨X, isUnitSubst_X w, 0, by
      rw [congrFun subst_self f, id, coeff_zero_eq_constantCoeff_apply, hf]⟩
  have hsmall : ∀ u, w c ≤ w (coeff u f) → u ≠ 0 := by
    rintro u hu rfl
    rw [coeff_zero_eq_constantCoeff_apply, hf, map_zero] at hu
    exact hc ((Valuation.zero_iff w).1 (le_antisymm hu (zero_le)))
  by_cases h2 : 2 ≤ m
  · let b : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => v.degree
    let S := (Finset.Iic b).filter fun u => u.degree = v.degree
    have hS : ∀ u : Fin m →₀ ℕ, u.degree = v.degree → u ∈ S := fun u hu =>
      Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (Finsupp.le_def.2 fun i => by
        simpa [b, ← hu] using Finsupp.le_degree i u), hu⟩
    obtain ⟨v', hv'S, hmax⟩ := S.exists_max_image (fun u => w (coeff u f)) ⟨v, hS v rfl⟩
    have hdeg : v'.degree = v.degree := (Finset.mem_filter.1 hv'S).2
    have hle : w c ≤ w (coeff v' f) := hv.trans (hmax v (hS v rfl))
    obtain ⟨l, hl⟩ : ∃ l, v' l ≠ 0 := by
      by_contra! h
      exact hsmall v' hle (Finsupp.ext h)
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 h2
    obtain ⟨l', hl'⟩ := exists_ne l
    have hv'eq : v'.erase l + Finsupp.single l (v' l) = v' := Finsupp.erase_add_single l v'
    have hdeg' : (v'.erase l + v' l • Finsupp.single l' 1).degree = v.degree := by
      have h := congrArg Finsupp.degree hv'eq
      rw [map_add, Finsupp.degree_single] at h
      rw [map_add, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.degree_single, h, hdeg]
    obtain ⟨s, hs, hcoeff⟩ := exists_coeff_subst_shearSubst_eq w f (l := l)
      (μ := Finsupp.single l' 1) (a := v'.erase l) (Finsupp.single_ne_zero.2 one_ne_zero)
      Finsupp.erase_same (Nat.one_le_iff_ne_zero.2 hl) (c := c) (by rwa [hv'eq])
      (by rw [hv'eq]; exact hmax _ (hS _ hdeg'))
    exact ⟨_, isUnitSubst_shearSubst_single w hl' hs, _, hcoeff⟩
  · obtain ⟨e, he, hle⟩ := hm.resolve_left h2
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra! h
      exact hsmall v hv (Finsupp.ext h)
    have hall : ∀ i : Fin m, i = l := fun i => Fin.ext (by omega)
    have hvs : v = Finsupp.single l (v l) := by
      ext i
      rw [hall i, Finsupp.single_eq_same]
    have hsm : (0 : Fin m →₀ ℕ) + v l • ((e + 1) • Finsupp.single l 1) = (e + 1) • v := by
      ext i
      rw [hall i]
      simp only [zero_add, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      ring
    have hμ : 2 ≤ ((e + 1) • Finsupp.single l 1).degree := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.degree_single]
      omega
    obtain ⟨s, hs, hcoeff⟩ := exists_coeff_subst_shearSubst_eq w f (l := l)
      (μ := (e + 1) • Finsupp.single l 1) (a := 0) (by rintro h; rw [h] at hμ; simp at hμ) rfl
      (Nat.one_le_iff_ne_zero.2 hl) (c := c) (by rwa [zero_add, ← hvs])
      (by rw [hsm, zero_add, ← hvs]; exact hle)
    exact ⟨_, isUnitSubst_shearSubst_of_two_le w hμ hs, _, hcoeff⟩

end Shear

end Model

end Singularity
