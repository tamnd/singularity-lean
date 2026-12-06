/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailureDegree
import Singularity.Valuation.T5SettingHAlgMax
import Singularity.Valuation.T5HenselInClosure

/-!
# The first level of `F_ex` is far from the algebraic elements, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.71 of the handbook. It proves the named statement `FirstLevelAlgebraicDistance` of `Singularity.T5ExchangeFailureHahn` (Lemma 9.5.47, part 2, and Lemma 9.6.1, part 1): for each setting, each `β ∈ 𝕄 = k((t^ℝ))` algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`.

## Main results

* `orderTop_seqSeries_sub_lt`: let `e` be strictly increasing with `e j < 1` for each `j`, and let the support of `c` be locally finite. Then `ν(∑ⱼ t^{eⱼ} - c) < 1`.
* `isInClosure_of_mem_henselization`: each element of the henselization of `K₀` in `𝕄` lies in the closure of `K_Γ`. The closure of `K_Γ` is henselian (Lemma 3.57.1, part 1), and it contains `K₀`.
* `FexSetting.isFar`: the statement `IsFar` for each setting.
* `firstLevelAlgebraicDistance_holds`: the named statement `FirstLevelAlgebraicDistance`.
* `towerDegree_holds`, `noAlgebraicPointNear_holds` and `towerInHenselization_holds`: the named statements `TowerDegree` (Theorem 9.71.8, part 1), `NoAlgebraicPointNear` (part 3) and `TowerInHenselization` (part 5).
* `firstLevelImmediate_holds`: the named statement `FirstLevelImmediate` (Theorem 9.71.8, part 2).
* `exchangeFailureFieldExists_of_secondLevelImmediate`: `ExchangeFailureFieldExists p` for a prime `p`, from `HahnAlgClosed` and the two named statements `SecondLevelImmediate` and `ClosureFormFails`.

## The proof

The handbook uses Kaplansky's lemma for the transcendental approximation type of `t₁` over `K₀`. This file uses the facts of the repository in a different order. Let `h` be the henselization of `K₀` in `𝕄`.

1. `h` is algebraically maximal in `𝕄` (fact (M1) of Section 3.55, `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`), since the values `1` and `√2` of `x₁` and `x₂` are linearly independent over `ℤ`.
2. So each `β` algebraic over `K₀` has a best approximation `b ∈ h` (Kaplansky, Theorem 3, `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`).
3. Assume `ν(t₁ - β) ≥ 1`. The partial sums `dₙ = ∑_{j < N} t^{εⱼ}` lie in `K₀ ≤ h`, and `ν(β - dₙ) ≥ ε_N > 1 - 1/N`. So `ν(β - b) ≥ 1`, and `ν(t₁ - b) ≥ 1`.
4. But `b` lies in the closure of `K_Γ`, so the support of `b` is locally finite (Lemma 9.23.16, part 2). Thus `ν(t₁ - b) < 1`. This is a contradiction.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* The named statements `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4) are not proved in this file.

## References

* The handbook, Volume 9, Lemma 9.5.47, Lemma 9.6.1, Section 3.55 (fact (M1)), Lemma 3.57.1 and Section 9.71.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 3.
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion T5SettingHAlgMax
  T5HenselInClosure T5TestTwoHahn

universe u

section Closure

variable {k : Type*} [Field k]

/-- **A series with locally finite support is far from `∑ⱼ t^{eⱼ}`.** Let `e` be strictly increasing with `e j < 1` for each `j`, and let the support of `c` be locally finite. Then `ν(∑ⱼ t^{eⱼ} - c) < 1`. -/
theorem orderTop_seqSeries_sub_lt {e : ℕ → ℝ} (he : StrictMono e) (he1 : ∀ j, e j < 1)
    {c : HahnSeries ℝ k} (hc : IsLocFin c.support) :
    (T5RegimeANonempty.seqSeries e he (fun _ => (1 : k)) - c).orderTop <
      ((1 : ℝ) : WithTop ℝ) := by
  have hpre := (hc 1).preimage he.injective.injOn
  obtain ⟨j, hj⟩ := hpre.exists_notMem
  have hj' : c.coeff (e j) = 0 := by
    by_contra h
    exact hj ⟨(HahnSeries.mem_support _ _).2 h, he1 j⟩
  have hne : (T5RegimeANonempty.seqSeries e he (fun _ => (1 : k)) - c).coeff (e j) ≠ 0 := by
    rw [HahnSeries.coeff_sub, hj', sub_zero, T5RegimeANonempty.coeff_seqSeries]
    exact one_ne_zero
  calc _ ≤ ((e j : ℝ) : WithTop ℝ) := orderTop_le_of_coeff_ne_zero hne
    _ < _ := by exact_mod_cast he1 j

/-- **The henselization of `K₀` lies in the closure of `K_Γ`.** Let `W` be the valuation ring of `ν` in `𝕄`. The closure of `K_Γ` is henselian (Lemma 3.57.1, part 1) and contains `K₀ = k(x)`, so it contains the henselization of `K₀`. -/
theorem isInClosure_of_mem_henselization [IsAlgClosed (HahnSeries ℝ k)]
    {W : ValuationSubring (HahnSeries ℝ k)}
    (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔
      HahnSeries.addVal ℝ k b ≤ HahnSeries.addVal ℝ k a)
    {b : HahnSeries ℝ k} (hb : b ∈ henselization W.valuation (kx k)) :
    IsInClosure (KD k gam) b := by
  let S : T5SettingH.SettingH k gam (HahnSeries ℝ k) (HahnSeries.addVal ℝ k) :=
    ⟨RingHom.id _, fun _ => HahnSeries.addVal_apply⟩
  let EL : IntermediateField k (HahnSeries ℝ k) :=
    (closureField (KD k gam)).toIntermediateField fun c => by
      rw [T5RegimeAMembers.algebraMap_eq_C]
      exact le_closureField _ (C_mem_KD c)
  have hhens : IsHenselianIn W.valuation EL := by
    unfold IsHenselianIn
    rw [ValuationSubring.valuationSubring_valuation]
    exact henselianLocalRing_of_isHenselian S hW (isHenselian_closureField _) (E := EL)
      (fun x => ⟨x, x.2, rfl⟩) fun h hh => ⟨⟨h, hh⟩, rfl⟩
  have hle : kx k ≤ EL := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact le_closureField _ (single_one_mem_KD (gamma_mem i))
  exact mem_closureField.1
    ((isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn EL hhens hle hb)

end Closure

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-- The partial sums `∑_{j < N} t^{εⱼ}` of `t₁` lie in `K₀ = k(x)`. -/
theorem partialSum_mem_kx (N : ℕ) :
    ∑ j ∈ Finset.range N, single (S.ε j) (1 : k) ∈ kx k :=
  sum_mem fun j _ => single_mem_of_mem_gam (kx k) (xM_mem_kx 0) (xM_mem_kx 1) (S.ε_mem j)

variable [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

/-- **Lemma 9.5.47, part 2, and Lemma 9.6.1, part 1.** Each `β ∈ 𝕄` algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`. -/
theorem isFar : S.IsFar := by
  intro β hβ
  have : Fact p.Prime := ⟨S.toFexData.prime_of⟩
  set ν := HahnSeries.addVal ℝ k with hν
  obtain ⟨W, hW⟩ := exists_valuationSubring ν
  have : MulArchimedean W.ValueGroupˣ := mulArchimedean_valueGroup hW
  set Hs := henselization W.valuation (kx k) with hHs
  -- Fact (M1): `h(K₀)` is algebraically maximal.
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k (HahnSeries ℝ k) c) = 1 :=
    fun c hc => by
      rw [valuation_eq_one_iff_zero hW, hν, HahnSeries.addVal_apply,
        T5RegimeAMembers.algebraMap_eq_C, HahnSeries.C_apply, HahnSeries.orderTop_single hc]
      rfl
  have hy0 : ∀ i, xM k i ≠ 0 := fun i => HahnSeries.single_ne_zero one_ne_zero
  have hind : T1DescentAssembly.HasFreeValues W (xM k) := by
    intro n hn
    rw [valuation_eq_one_iff_zero hW, hν, HahnSeries.addVal_apply] at hn
    change (∏ i, (single (gamma i) (1 : k)) ^ n i).orderTop = 0 at hn
    simp only [single_zpow'] at hn
    rw [prod_single', orderTop_single_one, WithTop.coe_eq_zero, Fin.sum_univ_two] at hn
    simp only [gamma, Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul, mul_one] at hn
    have h1 : n 1 = 0 := by
      by_contra h
      have hirr := irrational_sqrt_two.intCast_mul h
      exact hirr.ne_int (-n 0) (by push_cast; linarith)
    have h0 : n 0 = 0 := by
      rw [h1] at hn
      exact_mod_cast (by simpa using hn : ((n 0 : ℤ) : ℝ) = 0)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hindy : AlgebraicIndependent k (xM k) :=
    algebraicIndependent_of_valuation_laurentMonomial W hy0 hk hind
  have hmax : IsAlgebraicallyMaximalIn Hs W.valuation :=
    isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hindy hind
  have hle : kx k ≤ Hs := (isHenselizationIn_henselization W.valuation (kx k)).le
  -- The best approximation `b ∈ h(K₀)` of `β`.
  have hβH : IsAlgebraic Hs β := by
    obtain ⟨f, hf0, hfβ⟩ := hβ
    set φ := (IntermediateField.inclusion hle).toRingHom
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hfβ
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hβH
  have hb' : ∀ a ∈ Hs, ν (β - a) ≤ ν (β - b) := fun a ha => (hW _ _).1 (hb ⟨a, ha⟩)
  by_contra hfar
  have h1 : ((1 : ℝ) : WithTop ℝ) ≤ ν (S.t₁ - β) := by
    rw [hν, HahnSeries.addVal_apply]
    exact not_lt.1 hfar
  -- `ν(β - b) > 1 - 1/N` for each `N ≥ 1`.
  have ht : S.t₁ = T5RegimeANonempty.seqSeries S.ε S.ε_mono fun _ => (1 : k) := rfl
  have hN : ∀ N : ℕ, 1 ≤ N → (((1 - 1 / (N : ℝ) : ℝ)) : WithTop ℝ) < ν (β - b) := by
    intro N hN1
    set d := ∑ j ∈ Finset.range N, single (S.ε j) (1 : k) with hd
    have hdist : ((S.ε N : ℝ) : WithTop ℝ) ≤ ν (β - d) := by
      have h2 : ((S.ε N : ℝ) : WithTop ℝ) ≤ ν (S.t₁ - d) := by
        rw [hν, HahnSeries.addVal_apply, ht]
        exact le_orderTop_seqSeries_sub S.ε S.ε_mono N
      have h3 : ((S.ε N : ℝ) : WithTop ℝ) ≤ ν (β - S.t₁) := by
        rw [AddValuation.map_sub_swap]
        exact le_trans (by exact_mod_cast (S.ε_lt_one N).le) h1
      have h4 := AddValuation.map_add ν (β - S.t₁) (S.t₁ - d)
      rw [sub_add_sub_cancel] at h4
      exact le_trans (le_min h3 h2) h4
    calc (((1 - 1 / (N : ℝ) : ℝ)) : WithTop ℝ) < ((S.ε N : ℝ) : WithTop ℝ) := by
          exact_mod_cast S.one_sub_lt_ε N hN1
      _ ≤ ν (β - d) := hdist
      _ ≤ ν (β - b) := hb' d (hle (S.partialSum_mem_kx N))
  have hβb : ((1 : ℝ) : WithTop ℝ) ≤ ν (β - b) := by
    rcases eq_or_ne (ν (β - b)) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [← hr, WithTop.coe_le_coe]
    by_contra hr1
    push Not at hr1
    obtain ⟨N, hNr⟩ := exists_nat_gt (1 / (1 - r))
    have hr0 : 0 < 1 - r := by linarith
    have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hNr
    have hN1 : 1 ≤ N := by exact_mod_cast hN0
    have h := hN N hN1
    rw [← hr, WithTop.coe_lt_coe] at h
    have h5 : 1 / (N : ℝ) < 1 - r := by
      rw [div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hr0] at hNr
      linarith
    linarith
  -- `ν(t₁ - b) ≥ 1`, but `b` has a locally finite support.
  have hfin : IsLocFin (b : HahnSeries ℝ k).support :=
    isLocFin_support_of_isInClosure_KD (isInClosure_of_mem_henselization hW b.2)
  have hlt := orderTop_seqSeries_sub_lt S.ε_mono S.ε_lt_one hfin
  rw [← ht] at hlt
  have h6 := AddValuation.map_add ν (S.t₁ - β) (β - b)
  rw [sub_add_sub_cancel] at h6
  have h7 : ((1 : ℝ) : WithTop ℝ) ≤ ν (S.t₁ - b) := le_trans (le_min h1 hβb) h6
  rw [hν, HahnSeries.addVal_apply] at h7
  exact absurd hlt (not_lt.2 h7)

/-- `t₁` is transcendental over `K₀ = k(x)`, since `ν(t₁ - t₁) = ∞`. -/
theorem transcendental_t₁ : Transcendental (kx k) S.t₁ := fun h => by
  have h' := S.isFar S.t₁ h
  rw [sub_self, HahnSeries.orderTop_zero] at h'
  exact not_top_lt h'

end FexSetting

/-- **Lemma 9.5.47, part 2, and Lemma 9.6.1, part 1.** The named statement `FirstLevelAlgebraicDistance` holds. -/
theorem firstLevelAlgebraicDistance_holds (p : ℕ) : FirstLevelAlgebraicDistance.{u} p := by
  intro k _ _ _ _ S
  exact S.isFar

/-- **Theorem 9.71.8, part 1.** The named statement `TowerDegree` holds. -/
theorem towerDegree_holds (p : ℕ) : TowerDegree.{u} p :=
  towerDegree_of_firstLevelAlgebraicDistance (firstLevelAlgebraicDistance_holds p)

/-- **Theorem 9.71.8, part 2.** The named statement `FirstLevelImmediate` holds. -/
theorem firstLevelImmediate_holds (p : ℕ) : FirstLevelImmediate.{u} p := by
  intro k _ _ _ _ S
  exact ⟨S.transcendental_u₁_of S.transcendental_t₁, S.isImmediateOver_first⟩

/-- **Theorem 9.71.8, part 3.** The named statement `NoAlgebraicPointNear` holds. -/
theorem noAlgebraicPointNear_holds (p : ℕ) : NoAlgebraicPointNear.{u} p :=
  noAlgebraicPointNear_of_towerDegree (towerDegree_holds p)

/-- **Theorem 9.71.8, part 5.** The named statement `TowerInHenselization` holds. -/
theorem towerInHenselization_holds (p : ℕ) : TowerInHenselization.{u} p :=
  towerInHenselization_of_towerDegree (towerDegree_holds p)

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and two named statements: `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4). The named statement `FirstLevelAlgebraicDistance` is not a hypothesis. -/
theorem exchangeFailureFieldExists_of_secondLevelImmediate {p : ℕ} (hp : p.Prime)
    (hH : HahnAlgClosed.{u}) (h4 : SecondLevelImmediate.{u} p) (hC : ClosureFormFails.{u} p) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_firstLevelAlgebraicDistance hp hH
    (firstLevelAlgebraicDistance_holds p) h4 hC

end T5ExchangeFailureHahn

end Singularity
