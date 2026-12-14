/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.KuhlmannDefect
import Singularity.Monomialization.OneVariable.Barycentre
import Singularity.Monomialization.OneVariable.InsideDefectIrreducible
import Singularity.Monomialization.OneVariable.Regimes

/-!
# A dependent Artin-Schreier defect extension, steps 1 to 3

Example 16.1.5 of Volume 10 of the handbook, steps 1 to 3. Let `E_0 = k(u, w)`, `H = k((u^{ℤ[1/p]}))` and `η = u^{-1/p}` be as in Example 16.1.2 (`kuhlmannBase`, `kuhlmannH`, `kuhlmannEta`), with `u = t`.

* Step 1: the exponents `β_0 = -1/p` and `β_{j+1} = (1 + β_j)/p` lie in `ℤ[1/p]`, increase strictly and stay below `1/(p - 1)` (`kuhlmannBeta`, `kuhlmannBeta_mem_zInvP`, `kuhlmannBeta_lt`, `kuhlmannBeta_strictMono`). So `s = ∑_j u^{β_j}` is a series of `H` (`kuhlmannS`, `kuhlmannS_mem_kuhlmannH`), and in characteristic `p`, `s^p = u^{-1} + us`, `ν(s) = -1/p` and `ν(s - η) ≥ β_1 > 0` (`kuhlmannS_pow`, `order_kuhlmannS`, `absVal_kuhlmannS_sub_kuhlmannEta_lt_one`).
* Step 2: by fact 4 of Example 16.1.2 (`kuhlmannBaseDefect`, for `Ω` algebraically closed), `ν(s - c) = ν(η - c) < 0` for every `c ∈ E_0^h`, and `sup ν(s - E_0^h) = 0` (`absVal_kuhlmannS_sub`, `one_lt_absVal_kuhlmannS_sub`, `distance_kuhlmannS`).
* Step 3: for `Ω` algebraically closed, if `s^p = u^{-1} + us` and `ν(s - c) < 0` for every `c ∈ E_0^h`, then `ψ_s = X^p - uX - u^{-1}` is the minimal polynomial of `s` over `E_0^h`, so it is irreducible and `s` has degree `p` (`natDegree_minpoly_sigma_of_absVal_sub`, `natDegree_minpoly_of_absVal_sub`, `minpoly_of_absVal_sub`, `natDegree_minpoly_kuhlmannS`, `minpoly_kuhlmannS`).

So the hypothesis `hsdeg` of `OneVariable/InsideDefectIrreducible.lean` holds, and for `s` of step 1 the facts on `s` used in Example 16.6.5 hold (`measure_defectExample_kuhlmannS`). The same facts discharge the hypotheses on `s` of the dependent row of Example 16.1.4 in `OneVariable/Regimes.lean` (`dependentRegime_kuhlmannS`, `dependentRegime_irreducible_kuhlmannS`).

## Main results

* `kuhlmannS_pow`, `order_kuhlmannS` and `kuhlmannS_mem_kuhlmannH`: step 1.
* `one_lt_absVal_kuhlmannS_sub` and `distance_kuhlmannS`: step 2.
* `natDegree_minpoly_of_absVal_sub` and `minpoly_kuhlmannS`: step 3.
* `dependentRegime_kuhlmannS` and `dependentRegime_irreducible_kuhlmannS`: the dependent row of Example 16.1.4 and Figure 16.1.1 for this `s`, with no hypothesis on `s`.

## Choices

Step 3 of the book takes the trace of a factor of `ψ_s` of degree `m < p`. Here the same average is the Frobenius barycentre of Proposition 15.3.4 with `q = 1`, applied to a factor of `ψ = Y^p - u^p Y - u^{p-1}` with the zero `σ = us`, whose zeros `σ + nλ` are known from `OneVariable/InsideDefectState.lean`; this needs `Ω` algebraically closed. Fact 4 of Example 16.1.2 is `kuhlmannBaseDefect` of `Examples/KuhlmannDefect.lean`, which also needs `Ω` algebraically closed.

## What is not proved

Nothing of steps 1 to 3 is left open. That `E_0^h(s)/E_0^h` is separable and immediate, so of defect `p`, in step 3, is in `OneVariable/DependentDefectImmediate.lean`. Step 4, the Artin-Schreier generator `ϑ = s/λ` over `F = E_0^h(λ)` and the defect of `F(ϑ)/F`, is in `OneVariable/DependentDefectGenerator.lean`, and the dependence of step 5 in `OneVariable/DependentDefectDependence.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

section Series

variable (F : Type*) [Field F] {p : ℕ}

variable (p) in
/-- The exponents of Example 16.1.5, step 1: `β_0 = -1/p` and `β_{j+1} = (1 + β_j)/p`. -/
noncomputable def kuhlmannBeta : ℕ → ℝ
  | 0 => -(p : ℝ)⁻¹
  | j + 1 => (1 + kuhlmannBeta j) / p

theorem kuhlmannBeta_zero : kuhlmannBeta p 0 = -(p : ℝ)⁻¹ :=
  rfl

theorem kuhlmannBeta_succ (j : ℕ) : kuhlmannBeta p (j + 1) = (1 + kuhlmannBeta p j) / p :=
  rfl

/-- `ℤ[1/p]` is closed under division by `p`. -/
theorem div_mem_zInvP {x : ℝ} (hx : x ∈ zInvP p) : x / p ∈ zInvP p := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨m + 1, ?_⟩
    simp only [pow_succ, mul_inv, div_eq_mul_inv]
  | zero => simp
  | add y z _ _ hy hz => simpa [add_div] using add_mem hy hz
  | neg y _ hy => simpa [neg_div] using neg_mem hy

/-- Example 16.1.5, step 1: `β_j ∈ ℤ[1/p]`. -/
theorem kuhlmannBeta_mem_zInvP (j : ℕ) : kuhlmannBeta p j ∈ zInvP p := by
  induction j with
  | zero => exact neg_mem (AddSubgroup.subset_closure ⟨1, by simp⟩)
  | succ j ih =>
    exact div_mem_zInvP (add_mem (AddSubgroup.subset_closure ⟨0, by simp⟩) ih)

variable [hp : Fact p.Prime]

/-- Example 16.1.5, step 1: `β_j < 1/(p - 1)`, the fixed point of `β ↦ (1 + β)/p`. -/
theorem kuhlmannBeta_lt (j : ℕ) : kuhlmannBeta p j < ((p : ℝ) - 1)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  induction j with
  | zero =>
    rw [kuhlmannBeta_zero]
    exact (neg_neg_of_pos (inv_pos.2 (by linarith))).trans (inv_pos.2 hq)
  | succ j ih =>
    rw [kuhlmannBeta_succ, div_lt_iff₀ (by linarith)]
    have h : ((p : ℝ) - 1)⁻¹ * p = 1 + ((p : ℝ) - 1)⁻¹ := by
      field_simp
      ring
    linarith

/-- Example 16.1.5, step 1: the exponents `β_j` increase strictly. -/
theorem kuhlmannBeta_strictMono : StrictMono (kuhlmannBeta p) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := kuhlmannBeta_lt (p := p) j
  rw [kuhlmannBeta_succ, lt_div_iff₀ (by linarith)]
  have h' : kuhlmannBeta p j * ((p : ℝ) - 1) < 1 := by
    rwa [← lt_div_iff₀ (by linarith), one_div]
  linarith

/-- Example 16.1.5, step 1: `β_j ≥ β_0 = -1/p`. -/
theorem kuhlmannBeta_zero_le (j : ℕ) : -(p : ℝ)⁻¹ ≤ kuhlmannBeta p j :=
  kuhlmannBeta_zero (p := p) ▸ kuhlmannBeta_strictMono.monotone (Nat.zero_le j)

/-- Example 16.1.5, step 1: `β_1 = (1 - 1/p)/p > 0`. -/
theorem kuhlmannBeta_one_pos : 0 < kuhlmannBeta p 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [kuhlmannBeta_succ, kuhlmannBeta_zero]
  refine div_pos ?_ (by linarith)
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  linarith

variable (p) in
/-- The series `s = ∑_j u^{β_j}` of Example 16.1.5, step 1, with `u = t`: the coefficient of `t^g` is `1` for `g` one of the `β_j` and `0` otherwise. -/
noncomputable def kuhlmannS : HahnSeries ℝ F where
  coeff := (Set.range (kuhlmannBeta p)).indicator 1
  isPWO_support' :=
    ((Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone
      kuhlmannBeta_strictMono.monotone).mono (by
        rw [Set.image_univ]
        exact Set.support_indicator_subset)

variable {F}

open scoped Classical in
theorem coeff_kuhlmannS (g : ℝ) :
    (kuhlmannS F p).coeff g = if g ∈ Set.range (kuhlmannBeta p) then 1 else 0 :=
  Set.indicator_apply _ _ _

theorem support_kuhlmannS : (kuhlmannS F p).support = Set.range (kuhlmannBeta p) := by
  ext g
  classical
  rw [mem_support, coeff_kuhlmannS]
  split_ifs with h <;> simp [h]

/-- Example 16.1.5, step 1: `ν(s) = β_0 = -1/p`. -/
theorem order_kuhlmannS : (kuhlmannS F p).order = -(p : ℝ)⁻¹ := by
  have h0 : (kuhlmannS F p).coeff (-(p : ℝ)⁻¹) ≠ 0 := by
    rw [← mem_support, support_kuhlmannS]
    exact ⟨0, rfl⟩
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  have hne : kuhlmannS F p ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h0
  have hm : (kuhlmannS F p).order ∈ (kuhlmannS F p).support :=
    (mem_support _ _).2 (mt HahnSeries.coeff_order_eq_zero.1 hne)
  rw [support_kuhlmannS] at hm
  obtain ⟨j, hj⟩ := hm
  exact hj ▸ kuhlmannBeta_zero_le j

/-- Example 16.1.5, step 1: `s^p = u^{-1} + us` in characteristic `p`. -/
theorem kuhlmannS_pow [CharP F p] :
    kuhlmannS F p ^ p = (single (1 : ℝ) (1 : F))⁻¹ + single 1 1 * kuhlmannS F p := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hinv : (single (1 : ℝ) (1 : F))⁻¹ = single (-1) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [single_mul_single, add_neg_cancel, one_mul, single_zero_one]
  have hkey (g : ℝ) : g / p ∈ Set.range (kuhlmannBeta p) ↔
      g = -1 ∨ g - 1 ∈ Set.range (kuhlmannBeta p) := by
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero =>
        left
        rw [kuhlmannBeta_zero, eq_div_iff hp0] at hj
        rw [← hj]
        field_simp
      | succ j =>
        right
        rw [kuhlmannBeta_succ, div_left_inj' hp0] at hj
        exact ⟨j, by linarith⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨0, by rw [kuhlmannBeta_zero, neg_div, one_div]⟩
      · exact ⟨j + 1, by rw [kuhlmannBeta_succ, hj, add_sub_cancel]⟩
  have hnot : (-1 : ℝ) - 1 ∉ Set.range (kuhlmannBeta p) := by
    rintro ⟨j, hj⟩
    have h1 := kuhlmannBeta_zero_le (p := p) j
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    linarith
  ext g
  have hmul : (single (1 : ℝ) (1 : F) * kuhlmannS F p).coeff g = (kuhlmannS F p).coeff (g - 1) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : F)) (x := kuhlmannS F p) (a := g - 1) (b := 1)
    rwa [sub_add_cancel, one_mul] at h
  rw [KuhlmannBase.coeff_pow_char, HahnSeries.coeff_add, hmul, hinv, HahnSeries.coeff_single, coeff_kuhlmannS,
    coeff_kuhlmannS]
  by_cases hg : g = -1
  · subst hg
    have h1 : (-1 : ℝ) / p ∈ Set.range (kuhlmannBeta p) := (hkey _).2 (Or.inl rfl)
    simp [h1, hnot]
  · by_cases h2 : g - 1 ∈ Set.range (kuhlmannBeta p)
    · simp [hg, h2, (hkey g).2 (Or.inr h2)]
    · have h1 : g / p ∉ Set.range (kuhlmannBeta p) := fun h =>
        ((hkey g).1 h).elim hg h2
      simp [hg, h2, h1, hp.out.ne_zero]

end Series

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p] {u s : HahnSeries ℝ κ}

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- Example 16.1.5, step 1: `s ∈ H`. -/
theorem kuhlmannS_mem_kuhlmannH : kuhlmannS κ p ∈ kuhlmannH k κ p := by
  refine ⟨kuhlmannS k p, ?_, ?_⟩
  · rw [support_kuhlmannS]
    rintro _ ⟨j, rfl⟩
    exact kuhlmannBeta_mem_zInvP j
  · ext g
    classical
    rw [coeff_mapCoeff, coeff_kuhlmannS, coeff_kuhlmannS]
    split_ifs <;> simp

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- Example 16.1.5, step 1: `ν(s - η) ≥ β_1 > 0`, so `|s - η| < 1`. -/
theorem absVal_kuhlmannS_sub_kuhlmannEta_lt_one :
    absVal (kuhlmannS κ p - kuhlmannEta κ p) < 1 := by
  classical
  have hle : kuhlmannBeta p 1 ≤ (kuhlmannS κ p - kuhlmannEta κ p).order := by
    by_cases h0 : kuhlmannS κ p - kuhlmannEta κ p = 0
    · exfalso
      have h := congrArg (fun x => HahnSeries.coeff x (kuhlmannBeta p 1)) h0
      have hne : kuhlmannBeta p 1 ≠ -(p : ℝ)⁻¹ := by
        have h1 := kuhlmannBeta_one_pos (p := p)
        have h2 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
        intro h3
        linarith
      simp only [HahnSeries.coeff_sub, coeff_kuhlmannS, kuhlmannEta, HahnSeries.coeff_single, hne,
        Set.mem_range_self, ↓reduceIte, HahnSeries.coeff_zero, sub_zero] at h
      exact one_ne_zero h
    have hc := mt HahnSeries.coeff_order_eq_zero.1 h0
    set g := (kuhlmannS κ p - kuhlmannEta κ p).order
    rw [HahnSeries.coeff_sub, coeff_kuhlmannS, kuhlmannEta, coeff_single] at hc
    by_cases hg : g ∈ Set.range (kuhlmannBeta p)
    · obtain ⟨j, hj⟩ := hg
      cases j with
      | zero =>
        rw [← hj, kuhlmannBeta_zero] at hc
        simp [Set.mem_range.2 ⟨0, kuhlmannBeta_zero⟩] at hc
      | succ j =>
        rw [← hj]
        exact kuhlmannBeta_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le j))
    · simp only [hg, ↓reduceIte] at hc
      by_cases hg' : g = -(p : ℝ)⁻¹
      · exact absurd ⟨0, hg'.symm⟩ hg
      · simp [hg'] at hc
  refine (absVal_le_absVal_single_one_of_le_order hle).trans_lt ?_
  have h := absVal_single_one_lt_of_lt (κ := κ) (kuhlmannBeta_one_pos (p := p))
  rwa [single_zero_one, Valuation.map_one] at h

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- Example 16.1.5, step 2: if `|η - c| > 1`, then `|s - c| = |η - c|`, as `|s - η| < 1`. -/
theorem absVal_kuhlmannS_sub {c : HahnSeries ℝ κ} (hc : 1 < absVal (kuhlmannEta κ p - c)) :
    absVal (kuhlmannS κ p - c) = absVal (kuhlmannEta κ p - c) := by
  rw [← sub_add_sub_cancel _ (kuhlmannEta κ p)]
  exact absVal.map_add_eq_of_lt_right (absVal_kuhlmannS_sub_kuhlmannEta_lt_one.trans hc)

omit [CharP κ p] in
/-- **Example 16.1.5, step 2.** For `Ω` algebraically closed, `ν(s - c) < 0` for every `c ∈ E_0^h`, by fact 4 of Example 16.1.2 (`kuhlmannBaseDefect`). -/
theorem one_lt_absVal_kuhlmannS_sub [IsAlgClosed (HahnSeries ℝ κ)] :
    ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (kuhlmannS κ p - c) := fun c hc => by
  have hD : KuhlmannBaseDefect k κ p := kuhlmannBaseDefect
  rw [absVal_kuhlmannS_sub (hD.2.2.2.2.1 c hc)]
  exact hD.2.2.2.2.1 c hc

omit [CharP κ p] in
/-- Example 16.1.5, step 2: for `Ω` algebraically closed, `sup ν(s - E_0^h) = 0`, that is, `dist(s, E_0^h) = 1`, by fact 4 of Example 16.1.2. -/
theorem distance_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] :
    distance (henselizationIn (kuhlmannBase k κ p)) (kuhlmannS κ p) = 1 := by
  have hD : KuhlmannBaseDefect k κ p := kuhlmannBaseDefect
  rw [← hD.2.2.2.2.2, distance, distance]
  exact congrArg iInf (funext fun c => absVal_kuhlmannS_sub (hD.2.2.2.2.1 c c.2))

/-- Example 16.1.5, step 3, for `σ = us`: for `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `σ` has degree `p` over `E_0^h`. A factor of `ψ` of degree `m < p` with the zero `σ` has all its zeros `σ + nλ` in `D(σ, |λ|)`, `λ = u^{p/(p-1)}`, so its barycentre `b ∈ E_0^h` has `|σ - b| ≤ |λ|` (Proposition 15.3.4 with `q = 1`), and `|s - b/u| ≤ |u|^{1/(p-1)} < 1`. -/
theorem natDegree_minpoly_sigma_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).natDegree = p := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have : ExpChar k p := ExpChar.prime hp.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have huL : u ∈ henselizationIn (kuhlmannBase k κ p) :=
    le_henselizationIn _ (hu ▸ single_one_mem_kuhlmannBase)
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_defectExamplePoly (k := k) (κ := κ) (p := p)
  have hroot : aeval (u * s) ((defectExamplePoly k κ p).map
      (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
        kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_map_inclusion_defectExamplePoly, ← hu, eval_sub,
      eval_pow, eval_X, eval_add, eval_mul, eval_C, eval_X, eval_C, ← sub_sub]
    exact eval_sigma_defectExample hu0 hs rfl
  have hσint : IsIntegral (henselizationIn (kuhlmannBase k κ p)) (u * s) :=
    ⟨_, hmon, by rwa [aeval_def] at hroot⟩
  have hdvd := minpoly.dvd _ _ hroot
  have hle : (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).natDegree ≤ p :=
    (natDegree_le_of_dvd hdvd hmon.ne_zero).trans hdeg.le
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hpos := minpoly.natDegree_pos hσint
  have hq : (p : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
  have he : (0 : ℝ) < ((p : ℝ) - 1)⁻¹ := inv_pos.2 (by linarith)
  have hlam : single ((p : ℝ) / (p - 1)) (1 : κ) = single ((p : ℝ) - 1)⁻¹ 1 * u := by
    have hexp : (p : ℝ) / (p - 1) = ((p : ℝ) - 1)⁻¹ + 1 := by
      rw [eq_comm, eq_div_iff hq, add_mul, inv_mul_cancel₀ hq, one_mul]
      ring
    rw [hu, single_mul_single, one_mul, hexp]
  have hlam1 : absVal (single ((p : ℝ) - 1)⁻¹ (1 : κ)) < 1 := by
    have h := absVal_single_one_lt_of_lt (κ := κ) he
    rwa [single_zero_one, Valuation.map_one] at h
  have hψ0 : (X ^ p - (Polynomial.C (u ^ p) * X + Polynomial.C (u ^ (p - 1))) :
      (HahnSeries ℝ κ)[X]) ≠ 0 := (monic_X_pow_sub_linear hp.out.one_lt _ _).ne_zero
  have hroots : ∀ τ ∈ ((minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).map
      (algebraMap (henselizationIn (kuhlmannBase k κ p)) (HahnSeries ℝ κ))).roots,
      absVal (u * s - τ) ≤ absVal (single ((p : ℝ) / (p - 1)) (1 : κ)) := by
    intro τ hτ
    have hmap := Polynomial.map_dvd
      (algebraMap (henselizationIn (kuhlmannBase k κ p)) (HahnSeries ℝ κ)) hdvd
    rw [map_map_inclusion_defectExamplePoly, ← hu] at hmap
    have hτ' := Multiset.mem_of_le (roots.le_of_dvd hψ0 hmap) hτ
    rw [roots_defectExample hu hs rfl] at hτ'
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hτ'
    have hn : absVal (n : HahnSeries ℝ κ) ≤ 1 := by
      rw [← map_natCast HahnSeries.C n]
      exact absVal_C_le_one _
    rw [sub_add_cancel_left, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left zero_le hn
  have hR : absVal (single ((p : ℝ) / (p - 1)) (1 : κ)) ≤ absVal (u * s - 0) := by
    have hs1 := hsc 0 (zero_mem _)
    rw [sub_zero] at hs1
    rw [sub_zero, hlam, map_mul, map_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hlam1.le.trans hs1.le) zero_le
  obtain ⟨hbE, hb⟩ := frobeniusBarycentre_estimate p (minpoly.monic hσint) (j := 0)
    (m := (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).natDegree)
    (by rw [pow_zero, one_mul]) (fun h => hlt.not_ge (Nat.le_of_dvd hpos h)) hroots
    (zero_mem _) hR
  simp only [pow_zero, pow_one, Nat.sub_self, one_mul] at hbE hb
  set b := frobeniusBarycentre (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)) 0 1
  have hc : b * u⁻¹ ∈ henselizationIn (kuhlmannBase k κ p) := mul_mem hbE (inv_mem huL)
  have heq : (s - b * u⁻¹) * u = u * s - b := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one, mul_comm]
  have hmul : absVal (s - b * u⁻¹) * absVal u ≤
      absVal (single ((p : ℝ) - 1)⁻¹ (1 : κ)) * absVal u := by
    rw [← map_mul, heq, ← map_mul, ← hlam]
    exact hb
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  exact absurd (hsc _ hc) (not_lt.2 ((le_of_mul_le_mul_right hmul hupos).trans hlam1.le))

/-- **Example 16.1.5, step 3, the degree.** For `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `s` has degree `p` over `E_0^h`: `σ = us` has degree `p`, and `s` and `σ` differ by the factor `u ∈ E_0^h`. -/
theorem natDegree_minpoly_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p := by
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have huL : u ∈ henselizationIn (kuhlmannBase k κ p) :=
    le_henselizationIn _ (hu ▸ single_one_mem_kuhlmannBase)
  have hσ := natDegree_minpoly_sigma_of_absVal_sub hu hs hsc
  have hmon := monic_X_pow_sub_linear hp.out.one_lt
    (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) ⟨u⁻¹, inv_mem huL⟩
  have hdeg := natDegree_X_pow_sub_linear hp.out.one_lt
    (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) ⟨u⁻¹, inv_mem huL⟩
  have hroot : aeval s (X ^ p - (Polynomial.C (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) *
      X + Polynomial.C ⟨u⁻¹, inv_mem huL⟩)) = 0 := by
    rw [map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    change s ^ p - (u * s + u⁻¹) = 0
    rw [hs, add_comm, sub_self]
  have hsint : IsIntegral (henselizationIn (kuhlmannBase k κ p)) s :=
    ⟨_, hmon, by rwa [aeval_def] at hroot⟩
  have hle : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree ≤ p :=
    (natDegree_le_of_dvd (minpoly.dvd _ _ hroot) hmon.ne_zero).trans hdeg.le
  refine le_antisymm hle ?_
  have hc0 : (⟨u⁻¹, inv_mem huL⟩ : henselizationIn (kuhlmannBase k κ p)) ≠ 0 := fun h =>
    inv_ne_zero hu0 (congrArg Subtype.val h)
  have hcomp : aeval (u * s) ((minpoly (henselizationIn (kuhlmannBase k κ p)) s).comp
      (Polynomial.C ⟨u⁻¹, inv_mem huL⟩ * X)) = 0 := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X]
    change aeval (u⁻¹ * (u * s)) (minpoly (henselizationIn (kuhlmannBase k κ p)) s) = 0
    rw [inv_mul_cancel_left₀ hu0]
    exact minpoly.aeval _ _
  have hcdeg : ((minpoly (henselizationIn (kuhlmannBase k κ p)) s).comp
      (Polynomial.C ⟨u⁻¹, inv_mem huL⟩ * X)).natDegree =
        (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hc0, mul_one]
  refine hσ.symm.le.trans ?_
  rw [← hcdeg]
  refine natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ (fun h => ?_) hcomp)
  rw [h, natDegree_zero] at hcdeg
  exact (minpoly.natDegree_pos hsint).ne hcdeg

/-- **Example 16.1.5, step 3, the irreducibility.** For `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `ψ_s = X^p - uX - u^{-1}` is the minimal polynomial of `s` over `E_0^h`, so it is irreducible over `E_0^h`. -/
theorem minpoly_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) s).map
        (algebraMap (henselizationIn (kuhlmannBase k κ p)) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C u * X + Polynomial.C u⁻¹) := by
  have huL : u ∈ henselizationIn (kuhlmannBase k κ p) :=
    le_henselizationIn _ (hu ▸ single_one_mem_kuhlmannBase)
  have hmon := monic_X_pow_sub_linear hp.out.one_lt
    (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) ⟨u⁻¹, inv_mem huL⟩
  have hdeg := natDegree_X_pow_sub_linear hp.out.one_lt
    (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) ⟨u⁻¹, inv_mem huL⟩
  have hroot : aeval s (X ^ p - (Polynomial.C (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) *
      X + Polynomial.C ⟨u⁻¹, inv_mem huL⟩)) = 0 := by
    rw [map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    change s ^ p - (u * s + u⁻¹) = 0
    rw [hs, add_comm, sub_self]
  have hsint : IsIntegral (henselizationIn (kuhlmannBase k κ p)) s :=
    ⟨_, hmon, by rwa [aeval_def] at hroot⟩
  rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsint) hmon (minpoly.dvd _ _ hroot)
    (by rw [hdeg, natDegree_minpoly_of_absVal_sub hu hs hsc])]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C]
  rfl

/-- **Example 16.1.5, step 3, for the series of step 1.** For `Ω` algebraically closed, `s = ∑_j u^{β_j}` has degree `p` over `E_0^h`. -/
theorem natDegree_minpoly_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) (kuhlmannS κ p)).natDegree = p :=
  natDegree_minpoly_of_absVal_sub rfl kuhlmannS_pow (one_lt_absVal_kuhlmannS_sub (k := k))

/-- Example 16.1.5, step 3, for the series of step 1: for `Ω` algebraically closed, `ψ_s = X^p - uX - u^{-1}` is the minimal polynomial of `s` over `E_0^h`. -/
theorem minpoly_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) (kuhlmannS κ p)).map
        (algebraMap (henselizationIn (kuhlmannBase k κ p)) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (single 1 1) * X + Polynomial.C (single 1 1)⁻¹) :=
  minpoly_of_absVal_sub rfl kuhlmannS_pow (one_lt_absVal_kuhlmannS_sub (k := k))

/-- Example 16.6.5 of Volume 10, step 3, for the series `s` of Example 16.1.5: for `Ω` algebraically closed, `μ(l, U, ψ) = (2p, p^2)` for `U = u(s + χ)` with `ν(χ) > 0`. -/
theorem measure_defectExample_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] {χ U : HahnSeries ℝ κ}
    (hU : U = single 1 1 * (kuhlmannS κ p + χ)) (hχ : 0 < χ.order) :
    measure (kuhlmannBase k κ p) U (defectExamplePoly k κ p) = toLex (2 * p, p ^ 2) :=
  measure_defectExample rfl kuhlmannS_pow order_kuhlmannS (one_lt_absVal_kuhlmannS_sub (k := k))
    (natDegree_minpoly_kuhlmannS (k := k)) hU hχ

open scoped Classical in
/-- **Example 16.1.4 of Volume 10, the dependent regime, for the series of Example 16.1.5.** For `Ω` algebraically closed, `u = t`, `l = E_0`, the series `s = ∑_j u^{β_j}` of Example 16.1.5, `χ ∈ H` transcendental over `E_0` with `ν(χ) ≥ 1`, `U = u(s + χ)` and `ψ = Y^p - u^p Y - u^{p-1}`: the third row of Figure 16.1.1 holds with no hypothesis on `s`. The distance `δ = |u|` is not attained and `B_l(U)` is the closed disc `D(U, δ)`, all `p` roots of `ψ` lie in `D^-(U, δ)`, `pot(l, U, ψ) = p`, `(u^{p-1}, 1)` is a Krasner pair of level `1` in case W-in, every value `|U - c|` with `c ∈ l` lies in `|l^×|`, and `l(U) / l` is immediate. -/
theorem dependentRegime_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] {χ U : HahnSeries ℝ κ}
    (hU : U = single 1 1 * (kuhlmannS κ p + χ)) (hχ : 1 ≤ χ.order) (hχH : χ ∈ kuhlmannH k κ p)
    (hχt : Transcendental (kuhlmannBase k κ p) χ) :
    distance (kuhlmannBase k κ p) U = absVal (single (1 : ℝ) (1 : κ)) ∧
      (∀ c ∈ kuhlmannBase k κ p, absVal (U - c) ≠ distance (kuhlmannBase k κ p) U) ∧
      disc (kuhlmannBase k κ p) U = {z | absVal (U - z) ≤ distance (kuhlmannBase k κ p) U} ∧
      (∀ z ∈ (X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
          Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1)))).roots,
        absVal (U - z) < distance (kuhlmannBase k κ p) U) ∧
      pot (kuhlmannBase k κ p) U (defectExamplePoly k κ p) = p ∧
      IsKrasnerPair p (kuhlmannBase k κ p) U (single (1 : ℝ) (1 : κ) ^ (p - 1)) 1 ∧
      (∀ c ∈ kuhlmannBase k κ p, absVal (U - c) ∈ valueSet (kuhlmannBase k κ p)) ∧
      IsCaseWIn (kuhlmannBase k κ p) U (single (1 : ℝ) (1 : κ) ^ (p - 1)) 1 ∧
      IsImmediate (kuhlmannBase k κ p) (absVal.valuationSubring.comap
        (IntermediateField.adjoin (kuhlmannBase k κ p) {U}).val.toRingHom) :=
  dependentRegime_defectExample rfl kuhlmannS_pow order_kuhlmannS kuhlmannS_mem_kuhlmannH
    (one_lt_absVal_kuhlmannS_sub (k := k)) (distance_kuhlmannS (k := k)) hU hχ hχH hχt

/-- **Example 16.1.4 of Volume 10, the dependent regime, the irreducibility, for the series of Example 16.1.5.** For `Ω` algebraically closed, `u = t`, `l = E_0` and `ψ = Y^p - u^p Y - u^{p-1}`: `ψ` is irreducible over `l^h`, every root `z` of `ψ` has degree `p` over `l^h`, and `z ∉ l^h(b)` when `b` is algebraic of degree less than `p` over `l^h`. The degree of `s` over `l^h`, a hypothesis of `dependentRegime_irreducible_defectExample`, is step 3 of Example 16.1.5 (`natDegree_minpoly_kuhlmannS`). -/
theorem dependentRegime_irreducible_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] :
    Irreducible ((defectExamplePoly k κ p).map
      (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
        kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))) ∧
      ∀ z ∈ (X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
          Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1)))).roots,
        (minpoly (henselizationIn (kuhlmannBase k κ p)) z).natDegree = p ∧
        ∀ b : HahnSeries ℝ κ, IsIntegral (henselizationIn (kuhlmannBase k κ p)) b →
          (minpoly (henselizationIn (kuhlmannBase k κ p)) b).natDegree < p →
            z ∉ IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {b} :=
  dependentRegime_irreducible_defectExample rfl kuhlmannS_pow (natDegree_minpoly_kuhlmannS (k := k))

end Singularity.Monomialization
