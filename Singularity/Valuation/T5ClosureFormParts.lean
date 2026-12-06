/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SecondLevelImmediate

/-!
# The first generator of `F_ex` lies in `F̂^p(x)`, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.71 of the handbook. It proves the named statement `FirstGeneratorInPowerField` of `Singularity.T5ExchangeFailureHahn` (Theorem 9.71.9, part 7: `t₁ ∈ F̂^p(x)`). It also reduces the named statement `FirstGeneratorTranscendental` (Theorem 9.71.9, part 4, first claim) to three smaller named statements. Each of them is one stated result of the handbook.

All fields are subfields of the big field `𝕄 = HahnSeries ℝ k`, with the valuation `ν = orderTop`. The closure of a subfield is `Singularity.T5HenselInClosure.closureField`.

## Main definitions

* `FexSetting.FhatOm`: the field `F̂ ∩ Ω`.
* `FexSetting.AU`: the field `A(U)` for `U = k(x, t₂)`, as a subset of `𝕄`.
* The named statements `FiniteOverClosedIsClosed` ((F1) of Section 6.1: a finite extension of a closed subfield of `𝕄` is closed), `SeparablePartDegree` (Theorem 9.16.2, part 3, for `F_ex`) and `AlgebraicPartInfiniteSecond` (Theorem 9.71.9, part 3: `[A(U) : N(U)] = ∞`).

## Main results

* `mem_of_sum_pow_limit`: a limit of sums `∑ᵢ μᵢ aᵢ^p` with `μᵢ ∈ P` and `aᵢ` in a closed field `K` with `K^p ⊆ P` lies in `P`.
* `FexSetting.isHenselianIn_FhatOm`: `F̂ ∩ Ω` is henselian.
* `FexSetting.henselization_le_FhatOm` and `FexSetting.s_mem_Fhat`: `F^h ⊆ F̂`, so each `sₙ` lies in `F̂`.
* `FexSetting.t₁_eq_sum`: the telescoping identity `t₁ = ∑_{j < n} (-z)^j (s_{j+1}^{q_{j+1}} + c_{j+1}) + (-z)^n sₙ`.
* `FexSetting.t₁_mem_powAdjoin` and `firstGeneratorInPowerField_holds`: Theorem 9.71.9, part 7. The named statement `FirstGeneratorInPowerField` holds, with no hypothesis.
* `firstGeneratorTranscendental_of`: `FirstGeneratorTranscendental` from `FiniteOverClosedIsClosed`, `SeparablePartDegree` and `AlgebraicPartInfiniteSecond`.
* `closureFormFails_of_parts` and `exchangeFailureFieldExists_of_closureParts`: `ClosureFormFails` and `ExchangeFailureFieldExists p` without `SecondLevelImmediate`, `FirstGeneratorInPowerField` and `FirstGeneratorTranscendental` as hypotheses.

## The proof of part 7

1. `F̂ ∩ Ω` is henselian, because `F̂` is henselian (Lemma 3.57.1, part 1) and `Ω` is relatively algebraically closed in `𝕄`. So it contains the henselization `F^h`. By Step 4 of the proof of Theorem 9.71.8, each `sₙ` lies in `F^h`, so `sₙ ∈ F̂`.
2. The equations `sₙ^{qₙ} - z sₙ = sₙ₋₁ - cₙ` give the telescoping identity for `t₁ = s₀`.
3. Write `j + σⱼ = e₁ + e₂√2 + p h` with `0 ≤ e₁, e₂ < p` and `h ∈ Γ`. Then each term of the sum is `∑ₑ μₑ aₑ^p`, with `μₑ = x₁^{e₁} x₂^{e₂} ∈ F̂^p(x)` and `aₑ ∈ F̂`, and `ν(aₑ) ≥ j/p - 3`.
4. The sums `∑_{j < n} aⱼₑ` converge in the closed field `F̂`, so `t₁ = ∑ₑ μₑ Yₑ^p ∈ F̂^p(x)`.

The handbook uses that `F̂^p(x)` is closed. The proof here does not need it: it takes the limits in `F̂` and then takes the `p`-th powers.

## What is not proved

* Target T5 is not proved.
* This file does not prove `FiniteOverClosedIsClosed`, `SeparablePartDegree`, `AlgebraicPartInfiniteSecond` or `CriterionPartThree`. Other modules prove them: `finiteOverClosedIsClosed_holds` (T5ClosureFormLeaves), `separablePartDegree_holds` (T5AlgebraicPart), `secondLevelTowerDegree_holds` (T5SecondLevelDegree) with `algebraicPartInfiniteSecond_of` (T5ClosureFormLeaves), and `criterionPartThree_holds` and `firstGeneratorTranscendental_holds` (EtaleExchange/ExchangeFailureHolds). So `FirstGeneratorTranscendental`, `CriterionPartThree` and `ExchangeFailureFieldExists` hold in Lean.

## References

* The handbook, Volume 9, Section 6.1, Lemma 3.57.1, Theorem 9.16.2, Theorem 9.71.8 and Theorem 9.71.9.
* F.-V. Kuhlmann, Valuation Theory, book in preparation [Kuh-book].
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion T5SettingHAlgMax
  T5HenselInClosure T5TestTwoHahn

universe u

section Limit

variable {k : Type*} [Field k]

/-- `(t^g)^n = t^{n g}`. -/
theorem single_one_pow (g : ℝ) (n : ℕ) :
    HahnSeries.single g (1 : k) ^ n = HahnSeries.single (n * g) 1 := by
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]

/-- A finite sum of elements of value at least `r` has value at least `r`. -/
theorem le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ k) {r : WithTop ℝ}
    (h : ∀ i ∈ s, r ≤ (f i).orderTop) : r ≤ (∑ i ∈ s, f i).orderTop :=
  Finset.sum_induction _ (fun z : HahnSeries ℝ k => r ≤ z.orderTop) (fun _ _ h1 h2 => le_orderTop_add h1 h2)
    (by rw [orderTop_zero]; exact le_top) h

/-- **A limit of sums of `p`-th powers.** Let `K` be a closed subfield of `𝕄`, and let `P` be a subfield of `𝕄` that contains the `p`-th power of each element of `K`. Let `μᵢ ∈ P` for `i` in a finite set, with `ν(μᵢ) ≥ 0`. Let `a j i ∈ K` have `ν(a j i) ≥ r j`, with `r` increasing and not bounded above. If `ν(y - ∑_{j < n} ∑ᵢ μᵢ (a j i)^p) ≥ r n` for each `n`, then `y ∈ P`. The proof: the sums `∑_{j < n} a j i` have limits `Yᵢ ∈ K`, and `y = ∑ᵢ μᵢ Yᵢ^p`. -/
theorem mem_of_sum_pow_limit {p : ℕ} [Fact p.Prime] [CharP (HahnSeries ℝ k) p]
    {K P : Subfield (HahnSeries ℝ k)} (hK : ∀ y, IsInClosure K y → y ∈ K)
    (hKP : ∀ y ∈ K, y ^ p ∈ P) {ι : Type*} [Fintype ι] (μ : ι → HahnSeries ℝ k)
    (hμ : ∀ i, μ i ∈ P) (hμ0 : ∀ i, 0 ≤ (μ i).orderTop) (a : ℕ → ι → HahnSeries ℝ k)
    (haK : ∀ j i, a j i ∈ K) (r : ℕ → ℝ) (hr : Monotone r) (hru : ∀ g : ℝ, ∃ n, g < r n)
    (ha : ∀ j i, (r j : WithTop ℝ) ≤ (a j i).orderTop) {y : HahnSeries ℝ k}
    (hy : ∀ n, (r n : WithTop ℝ) ≤
      (y - ∑ j ∈ Finset.range n, ∑ i, μ i * a j i ^ p).orderTop) : y ∈ P := by
  have hp : p.Prime := Fact.out
  have hcauchy : ∀ i m n, m ≤ n → (r m : WithTop ℝ) ≤
      ((∑ j ∈ Finset.range n, a j i) - ∑ j ∈ Finset.range m, a j i).orderTop := by
    intro i m n hmn
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    exact le_orderTop_sum _ _ fun j hj =>
      le_trans (WithTop.coe_le_coe.2 (hr (Finset.mem_Ico.1 hj).1)) (ha j i)
  have hlim : ∀ i, ∃ L : HahnSeries ℝ k, ∀ n,
      (r n : WithTop ℝ) ≤ (L - ∑ j ∈ Finset.range n, a j i).orderTop :=
    fun i => exists_limit (fun n => ∑ j ∈ Finset.range n, a j i) r hru (hcauchy i)
  choose Y hY using hlim
  have hYK : ∀ i, Y i ∈ K := fun i => hK _ fun R => by
    obtain ⟨n, hn⟩ := hru R
    exact ⟨_, sum_mem fun j _ => haK j i, lt_of_lt_of_le (WithTop.coe_lt_coe.2 hn) (hY i n)⟩
  have hsum : ∀ n, ∑ j ∈ Finset.range n, ∑ i, μ i * a j i ^ p =
      ∑ i, μ i * (∑ j ∈ Finset.range n, a j i) ^ p := fun n => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sum_pow_char]
  have hw : ∑ i, μ i * Y i ^ p ∈ P := sum_mem fun i _ => mul_mem (hμ i) (hKP _ (hYK i))
  suffices hyw : y = ∑ i, μ i * Y i ^ p by
    rw [hyw]
    exact hw
  rw [← sub_eq_zero, ← HahnSeries.orderTop_eq_top]
  by_contra hne
  obtain ⟨R, hR⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨n, hn⟩ := hru (max R 0)
  have hrn : 0 ≤ r n := le_trans (le_max_right _ _) hn.le
  have hdec : y - ∑ i, μ i * Y i ^ p = (y - ∑ i, μ i * (∑ j ∈ Finset.range n, a j i) ^ p) +
      ∑ i, μ i * (∑ j ∈ Finset.range n, a j i - Y i) ^ p := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    ring
  have key : (r n : WithTop ℝ) ≤ (y - ∑ i, μ i * Y i ^ p).orderTop := by
    rw [hdec]
    refine le_orderTop_add (by rw [← hsum]; exact hy n) (le_orderTop_sum _ _ fun i _ => ?_)
    have h1 : (r n : WithTop ℝ) ≤ (∑ j ∈ Finset.range n, a j i - Y i).orderTop := by
      rw [orderTop_sub_comm]
      exact hY i n
    have h2 := le_orderTop_pow h1 hp.one_le
    have h0 : ((0 : ℝ) : WithTop ℝ) ≤ (μ i).orderTop := by
      rw [WithTop.coe_zero]
      exact hμ0 i
    refine le_trans ?_ (coe_le_orderTop_mul h0 h2)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact WithTop.coe_le_coe.2 (by nlinarith)
  rw [← hR] at key
  exact absurd (WithTop.coe_le_coe.1 key) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hn))

/-- **The value group `Γ = ℤ + ℤ√2` modulo `p Γ`.** Each `g ∈ Γ` is `e₁ + e₂√2 + p h` with `0 ≤ e₁, e₂ < p` and `h ∈ Γ`. -/
theorem exists_gam_decomp {p : ℕ} (hp : 0 < p) {g : ℝ} (hg : g ∈ gam) :
    ∃ e : Fin p × Fin p, ∃ h ∈ gam, g = ((e.1 : ℕ) : ℝ) + ((e.2 : ℕ) : ℝ) * √2 + p * h := by
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hg
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hp0.ne')
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hp0.ne')
  have ha' : a < p := by
    have := Int.emod_lt_of_pos n hp0
    rw [ha] at this
    exact_mod_cast this
  have hb' : b < p := by
    have := Int.emod_lt_of_pos m hp0
    rw [hb] at this
    exact_mod_cast this
  refine ⟨(⟨a, ha'⟩, ⟨b, hb'⟩), ((m / p : ℤ) : ℝ) * √2 + ((n / p : ℤ) : ℝ),
    AddSubgroup.mem_closure_pair.2 ⟨m / p, n / p, by simp [zsmul_eq_mul]⟩, ?_⟩
  have hn : (n : ℝ) = a + p * ((n / p : ℤ) : ℝ) := by
    have h := Int.emod_add_mul_ediv n p
    rw [ha] at h
    have h' : (((a : ℤ) + (p : ℤ) * (n / p) : ℤ) : ℝ) = (n : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have hm : (m : ℝ) = b + p * ((m / p : ℤ) : ℝ) := by
    have h := Int.emod_add_mul_ediv m p
    rw [hb] at h
    have h' : (((b : ℤ) + (p : ℤ) * (m / p) : ℤ) : ℝ) = (m : ℝ) := by rw [h]
    push_cast at h'
    linarith
  simp only [zsmul_eq_mul, mul_one]
  rw [hn, hm]
  ring

end Limit

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-! ### The field `F̂ ∩ Ω` is henselian -/

/-- The field `F̂ ∩ Ω` of `Ω`: the elements of `Ω` that lie in `F̂`. -/
noncomputable def FhatOm : IntermediateField k S.Om :=
  (S.Fhat.comap (algebraMap S.Om (HahnSeries ℝ k))).toIntermediateField fun c =>
    S.mem_Fhat_of_mem (S.F.algebraMap_mem c)

/-- `ν(a) > 0` for `a ∈ Ω`, in terms of the valuation ring `W`. -/
theorem W_lt_one_iff (a : S.Om) :
    S.W.valuation a < 1 ↔ 0 < (a : HahnSeries ℝ k).orderTop := by
  have h := vsAlong_lt_iff (algebraMap S.Om (HahnSeries ℝ k)) a 1
  rw [map_one, map_one, orderTop_one] at h
  exact h

/-- `ν(a) = 0` for `a ∈ Ω`, in terms of the valuation ring `W`. -/
theorem W_eq_one_iff (a : S.Om) : S.W.valuation a = 1 ↔ (a : HahnSeries ℝ k).orderTop = 0 :=
  vsAlong_eq_one_iff _ a

set_option maxHeartbeats 800000 in
/-- **`F̂ ∩ Ω` is henselian.** The closure `F̂` is henselian (Lemma 3.57.1, part 1), and a root in `𝕄` of a monic polynomial over `Ω` lies in `Ω`. -/
theorem isHenselianIn_FhatOm : IsHenselianIn S.W.valuation S.FhatOm := by
  classical
  unfold IsHenselianIn
  rw [ValuationSubring.valuationSubring_valuation]
  set E := S.FhatOm with hE
  set R := S.W.comap (algebraMap E S.Om) with hR
  let φ : R →+* HahnSeries ℝ k :=
    (algebraMap S.Om (HahnSeries ℝ k)).comp ((algebraMap E S.Om).comp (algebraMap R E))
  have hφinj : Function.Injective φ := fun a b h => Subtype.ext (Subtype.ext (Subtype.ext h))
  have hφL : ∀ a, φ a ∈ S.Fhat := fun a => (a : E).2
  have hnonneg : ∀ a : R, 0 ≤ (φ a).orderTop := fun a => by
    have h := a.2
    rw [ValuationSubring.mem_comap, W, mem_vsAlong] at h
    exact h
  have hlt : ∀ a : R, a ∈ IsLocalRing.maximalIdeal R ↔ 0 < (φ a).orderTop := fun a => by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff, W_lt_one_iff]
    exact Iff.rfl
  have hunit : ∀ a : R, IsUnit a ↔ (φ a).orderTop = 0 := fun a => by
    rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff, W_eq_one_iff]
    exact Iff.rfl
  refine { (inferInstance : IsLocalRing R) with is_henselian := ?_ }
  intro g hg a₀ h₁ h₂
  have hev : ∀ (P : R[X]) (a : R), (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
    rw [eval_map, eval₂_at_apply]
  obtain ⟨b, hbL, hb0, hba⟩ := isHenselian_closureField S.F.toSubfield (g.map φ) (hg.map φ)
    (fun i => ⟨by rw [coeff_map]; exact hφL _, by rw [coeff_map]; exact hnonneg _⟩) (φ a₀)
    (hφL a₀) (hnonneg a₀) (by rw [hev]; exact (hlt _).1 h₁)
    (by rw [derivative_map, hev]; exact (hunit _).1 h₂)
  have hbnn : 0 ≤ b.orderTop := by
    have h := HahnSeries.min_orderTop_le_orderTop_add (x := b - φ a₀) (y := φ a₀)
    rw [sub_add_cancel] at h
    exact le_trans (le_min hba.le (hnonneg a₀)) h
  -- `b` is a root of a monic polynomial over `Ω`, so `b ∈ Ω`.
  have hbO : IsAlgebraic S.Om b := by
    refine ⟨g.map ((algebraMap E S.Om).comp (algebraMap R E)),
      (hg.map ((algebraMap E S.Om).comp (algebraMap R E))).ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    exact hb0
  have hbOm : b ∈ S.Om := mem_algebraicClosure_iff.2 (hbO.restrictScalars S.F)
  let bE : E := ⟨⟨b, hbOm⟩, hbL⟩
  have hbW : algebraMap E S.Om bE ∈ S.W := by
    rw [W, mem_vsAlong]
    exact hbnn
  let b' : R := ⟨bE, hbW⟩
  have hφb : φ b' = b := rfl
  refine ⟨b', ?_, ?_⟩
  · show g.eval b' = 0
    refine hφinj ?_
    rw [map_zero, ← hev, hφb]
    exact hb0
  · rw [hlt, RingHom.map_sub, hφb]
    exact hba

/-- The telescoping identity of the proof of Theorem 9.71.9, part 7: `t₁ = ∑_{j < n} (-z)^j (s_{j+1}^{q_{j+1}} + c_{j+1}) + (-z)^n sₙ`, with `z = x₁`. -/
theorem t₁_eq_sum (n : ℕ) :
    S.t₁ = ∑ j ∈ Finset.range n, (-xM k 0) ^ j *
      (S.s (j + 1) ^ qn S.q₁ (j + 1) + cn k S.q₁ S.ε (j + 1)) + (-xM k 0) ^ n * S.s n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero, one_mul, zero_add]
    exact S.s_zero.symm
  | succ n ih =>
    have h := S.s_root (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [Finset.sum_range_succ]
    linear_combination ih - (-xM k 0) ^ n * h

theorem one_le_r : 1 ≤ S.r := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h16 := S.le_q₁
  rw [S.q₁_eq, h, pow_zero] at h16
  omega

variable [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

omit [CharP k p] in
/-- **`F^h ⊆ F̂`.** The henselization `F^h` of `F` in `Ω` lies in `F̂ ∩ Ω`, because `F̂ ∩ Ω` is henselian and contains `F`. -/
theorem henselization_le_FhatOm :
    henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange ≤ S.FhatOm := by
  have hN : (IsScalarTower.toAlgHom k S.F S.Om).fieldRange ≤ S.FhatOm := by
    rintro _ ⟨c, rfl⟩
    exact S.mem_Fhat_of_mem c.2
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  exact (isHenselizationIn_henselization S.W.valuation _).le_of_isHenselianIn S.FhatOm
    S.isHenselianIn_FhatOm hN

/-- **`sₙ ∈ F̂`.** By Step 4 of the proof of Theorem 9.71.8 with `α = t₂`, each `sₙ` lies in the henselization `F^h` of `F` in `Ω`, and `F^h ⊆ F̂`. -/
theorem s_mem_Fhat (n : ℕ) : S.s n ∈ S.Fhat := by
  have hle : baseIn k S.Om S.x S.u₁ ≤ (IsScalarTower.toAlgHom k S.F S.Om).fieldRange := by
    rintro _ hc
    obtain ⟨c, -, rfl⟩ := (mem_map _).1 hc
    exact ⟨c, rfl⟩
  exact S.henselization_le_FhatOm
    (S.s_mem_henselization hle ⟨S.u₂, rfl⟩ (fun m => (S.t₂_lim m).ge) n)

/-- **Theorem 9.71.9, part 7: `t₁ ∈ F̂^p(x)`.** -/
theorem t₁_mem_powAdjoin : S.t₁ ∈ S.powAdjoin (Set.range (xM k)) := by
  classical
  have : Fact p.Prime := ⟨S.toFexData.prime_of⟩
  have : CharP (HahnSeries ℝ k) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hxP : ∀ i, xM k i ∈ S.powAdjoin (Set.range (xM k)) :=
    fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have hKP : ∀ y ∈ S.Fhat, y ^ p ∈ S.powAdjoin (Set.range (xM k)) :=
    fun y hy => Subfield.subset_closure (Or.inl ⟨y, hy, rfl⟩)
  have hxF : ∀ i, xM k i ∈ S.Fhat := fun i => S.mem_Fhat_of_mem (S.U_le_F (S.xM_mem_U i))
  have hg0 : gamma 0 = 1 := by simp [gamma]
  have hg1 : gamma 1 = √2 := by simp [gamma]
  have hz0 : (xM k 0).orderTop = ((1 : ℝ) : WithTop ℝ) := by
    simp only [xM, hg0]
    exact orderTop_single_one _
  have hneg : ∀ j : ℕ, ((-1 : HahnSeries ℝ k) ^ j) ^ p = (-1) ^ j := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_pow_char]
  have hneg0 : ∀ j : ℕ, ((-1 : HahnSeries ℝ k) ^ j).orderTop = ((j * 0 : ℝ) : WithTop ℝ) :=
    fun j => orderTop_pow_of_eq (by rw [orderTop_neg, orderTop_one, WithTop.coe_zero]) j
  -- The decomposition of the exponents `j + σⱼ ∈ Γ`.
  have hgmem : ∀ j : ℕ, (j : ℝ) + sig S.q₁ S.ε j ∈ gam := fun j => by
    have h1 : (1 : ℝ) ∈ gam := by simpa [gamma] using gamma_mem 0
    refine add_mem ?_ (S.ε_div_mem j)
    simpa using nsmul_mem h1 j
  choose E2 h2 hh2 hg2 using fun j => exists_gam_decomp hp.pos (hgmem j)
  -- The data of `mem_of_sum_pow_limit`.
  let μ : Fin p × Fin p → HahnSeries ℝ k := fun e => xM k 0 ^ (e.1 : ℕ) * xM k 1 ^ (e.2 : ℕ)
  let E1 : ℕ → Fin p × Fin p := fun j => (⟨j % p, Nat.mod_lt _ hp.pos⟩, ⟨0, hp.pos⟩)
  let R1 : ℕ → HahnSeries ℝ k := fun j =>
    (-1) ^ j * xM k 0 ^ (j / p) * S.s (j + 1) ^ (p ^ (S.r * 2 ^ j - 1))
  let R2 : ℕ → HahnSeries ℝ k := fun j => (-1) ^ j * single (h2 j) 1
  let a : ℕ → Fin p × Fin p → HahnSeries ℝ k := fun j e =>
    (if E1 j = e then R1 j else 0) + (if E2 j = e then R2 j else 0)
  have hR1F : ∀ j, R1 j ∈ S.Fhat := fun j =>
    mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (hxF 0) _))
      (pow_mem (S.s_mem_Fhat _) _)
  have hR2F : ∀ j, R2 j ∈ S.Fhat := fun j =>
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (S.mem_Fhat_of_mem
      (single_mem_of_mem_gam S.F (S.U_le_F (S.xM_mem_U 0)) (S.U_le_F (S.xM_mem_U 1)) (hh2 j)))
  have haK : ∀ j e, a j e ∈ S.Fhat := fun j e => by
    refine add_mem ?_ ?_
    · split_ifs
      · exact hR1F j
      · exact zero_mem _
    · split_ifs
      · exact hR2F j
      · exact zero_mem _
  have hR1v : ∀ j : ℕ, (((j : ℝ) / p - 3 : ℝ) : WithTop ℝ) ≤ (R1 j).orderTop := fun j => by
    have hq : (j : ℝ) / p - 3 ≤ j * 0 + (j / p : ℕ) * 1 + (p ^ (S.r * 2 ^ j - 1) : ℕ) * 0 := by
      have h1 : ((p * (j / p) + j % p : ℕ) : ℝ) = j := by exact_mod_cast Nat.div_add_mod j p
      have h3 : ((j % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt j hp.pos
      push_cast at h1
      rw [mul_zero, mul_zero, zero_add, add_zero, mul_one, sub_le_iff_le_add, div_le_iff₀ hp0]
      nlinarith
    refine le_trans (WithTop.coe_le_coe.2 hq) (coe_le_orderTop_mul (coe_le_orderTop_mul
      (hneg0 j).ge (orderTop_pow_of_eq hz0 _).ge) ?_)
    have hs := orderTop_pow_of_eq (S.orderTop_s (j + 1)) (p ^ (S.r * 2 ^ j - 1))
    rw [hs, WithTop.coe_le_coe]
    have := S.sig_pos (j + 1)
    have : (0 : ℝ) ≤ (p ^ (S.r * 2 ^ j - 1) : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hR2v : ∀ j : ℕ, (((j : ℝ) / p - 3 : ℝ) : WithTop ℝ) ≤ (R2 j).orderTop := fun j => by
    have hq : (j : ℝ) / p - 3 ≤ j * 0 + h2 j := by
      have hs2 : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have he1 : (((E2 j).1 : ℕ) : ℝ) < p := by exact_mod_cast (E2 j).1.2
      have he2 : (((E2 j).2 : ℕ) : ℝ) < p := by exact_mod_cast (E2 j).2.2
      have he2' : (((E2 j).2 : ℕ) : ℝ) * √2 ≤ (((E2 j).2 : ℕ) : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hs2.le (Nat.cast_nonneg _)
      have hsig := S.sig_pos j
      have h := hg2 j
      rw [mul_zero, zero_add, sub_le_iff_le_add, div_le_iff₀ hp0]
      nlinarith
    refine le_trans (WithTop.coe_le_coe.2 hq) (coe_le_orderTop_mul (hneg0 j).ge ?_)
    rw [orderTop_single_one]
  have ha : ∀ (j : ℕ) e, (((j : ℝ) / p - 3 : ℝ) : WithTop ℝ) ≤ (a j e).orderTop := fun j e => by
    refine le_orderTop_add ?_ ?_
    · split_ifs
      · exact hR1v j
      · rw [orderTop_zero]
        exact le_top
    · split_ifs
      · exact hR2v j
      · rw [orderTop_zero]
        exact le_top
  -- Each term of the telescoping sum is `∑ₑ μₑ (a j e)^p`.
  have hT1 : ∀ j, μ (E1 j) * R1 j ^ p = (-xM k 0) ^ j * S.s (j + 1) ^ qn S.q₁ (j + 1) := fun j => by
    have hm : 1 ≤ S.r * 2 ^ j := Nat.mul_pos S.one_le_r (Nat.two_pow_pos j)
    have hzz : xM k 0 ^ (j % p) * (xM k 0 ^ (j / p)) ^ p = xM k 0 ^ j := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div']
    have hss : (S.s (j + 1) ^ (p ^ (S.r * 2 ^ j - 1))) ^ p = S.s (j + 1) ^ qn S.q₁ (j + 1) := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, S.qn_succ_eq]
    simp only [μ, E1, R1]
    rw [pow_zero, mul_one, mul_pow, mul_pow, hneg, hss, neg_pow (xM k 0), ← hzz]
    ring
  have hT2 : ∀ j, μ (E2 j) * R2 j ^ p = (-xM k 0) ^ j * cn k S.q₁ S.ε (j + 1) := fun j => by
    have hc : cn k S.q₁ S.ε (j + 1) = single (sig S.q₁ S.ε j) 1 := by
      rw [cn, Nat.add_sub_cancel]
    simp only [μ, R2]
    rw [hc, mul_pow, hneg, neg_pow (xM k 0), single_one_pow]
    simp only [xM, single_one_pow]
    have hexp : (((E2 j).1 : ℕ) : ℝ) * gamma 0 + (((E2 j).2 : ℕ) : ℝ) * gamma 1 + p * h2 j =
        (j : ℝ) * gamma 0 + sig S.q₁ S.ε j := by
      rw [hg0, hg1]
      linarith [hg2 j]
    calc single ((((E2 j).1 : ℕ) : ℝ) * gamma 0) (1 : k) *
            single ((((E2 j).2 : ℕ) : ℝ) * gamma 1) 1 * ((-1) ^ j * single (p * h2 j) 1)
        = (-1) ^ j * (single ((((E2 j).1 : ℕ) : ℝ) * gamma 0) (1 : k) *
            single ((((E2 j).2 : ℕ) : ℝ) * gamma 1) 1 * single (p * h2 j) 1) := by ring
      _ = (-1) ^ j * (single ((j : ℝ) * gamma 0) (1 : k) * single (sig S.q₁ S.ε j) 1) := by
        rw [single_mul_single, single_mul_single, single_mul_single, hexp]
        simp only [mul_one]
      _ = (-1) ^ j * single ((j : ℝ) * gamma 0) (1 : k) * single (sig S.q₁ S.ε j) 1 := by ring
  have hinner : ∀ j, ∑ e, μ e * a j e ^ p =
      (-xM k 0) ^ j * (S.s (j + 1) ^ qn S.q₁ (j + 1) + cn k S.q₁ S.ε (j + 1)) := fun j => by
    have hsplit : ∑ e, μ e * a j e ^ p = μ (E1 j) * R1 j ^ p + μ (E2 j) * R2 j ^ p := by
      simp only [a, add_pow_char, ite_pow, zero_pow hp.ne_zero, mul_add, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hsplit, hT1, hT2]
    ring
  refine mem_of_sum_pow_limit (K := S.Fhat) (fun y hy => mem_closureField_of_isInClosure hy) hKP μ
    (fun e => mul_mem (pow_mem (hxP 0) _) (pow_mem (hxP 1) _)) (fun e => ?_) a haK
    (fun j => (j : ℝ) / p - 3) (fun m n hmn => ?_) (fun g => ?_) ha (fun n => ?_)
  · -- `ν(μₑ) ≥ 0`
    have h0 : (xM k 0 ^ (e.1 : ℕ)).orderTop = (((e.1 : ℕ) * gamma 0 : ℝ) : WithTop ℝ) :=
      orderTop_pow_of_eq (orderTop_single_one _) _
    have h1 : (xM k 1 ^ (e.2 : ℕ)).orderTop = (((e.2 : ℕ) * gamma 1 : ℝ) : WithTop ℝ) :=
      orderTop_pow_of_eq (orderTop_single_one _) _
    simp only [μ]
    rw [orderTop_mul, h0, h1, ← WithTop.coe_add, hg0, hg1, ← WithTop.coe_zero, WithTop.coe_le_coe]
    positivity
  · -- `r` is increasing
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    show (m : ℝ) / p - 3 ≤ (n : ℝ) / p - 3
    gcongr
  · -- `r` is not bounded above
    obtain ⟨n, hn⟩ := exists_nat_gt ((g + 3) * p)
    refine ⟨n, ?_⟩
    show g < (n : ℝ) / p - 3
    have := (lt_div_iff₀ hp0).2 hn
    linarith
  · -- the approximation
    rw [Finset.sum_congr rfl fun j _ => hinner j, S.t₁_eq_sum n, add_sub_cancel_left]
    have hz : (-xM k 0 : HahnSeries ℝ k).orderTop = ((1 : ℝ) : WithTop ℝ) := by
      rw [orderTop_neg, hz0]
    have hs : ((0 : ℝ) : WithTop ℝ) ≤ (S.s n).orderTop := by
      rw [S.orderTop_s n, WithTop.coe_le_coe]
      exact (S.sig_pos n).le
    refine le_trans ?_ (coe_le_orderTop_mul (orderTop_pow_of_eq hz n).ge hs)
    rw [WithTop.coe_le_coe, mul_one, add_zero]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have : (n : ℝ) / p ≤ n := div_le_self (Nat.cast_nonneg n) hp1
    show (n : ℝ) / p - 3 ≤ n
    linarith

end FexSetting

/-- **Theorem 9.71.9, part 7: `t₁ ∈ F̂^p(x)`.** The named statement `FirstGeneratorInPowerField` holds. -/
theorem firstGeneratorInPowerField_holds (p : ℕ) : FirstGeneratorInPowerField.{u} p := by
  intro k _ _ _ _ S
  exact S.t₁_mem_powAdjoin

/-! ### The reduction of `FirstGeneratorTranscendental` -/

/-- **A finite extension of a closed subfield of `𝕄` is closed** (Volume 9, Section 6.1, fact (F1), and the start of Section 9.10 of the handbook, from [Kuh-book]). Let `L` be a closed subfield of `𝕄 = HahnSeries ℝ k`, and let `y ∈ 𝕄` be algebraic over `L`. Then `L(y)` is closed in `𝕄`. The handbook states it as: a finite extension of a complete valued field of rank one is complete, so a subfield of `𝕄` that is finite over a complete subfield is closed.

This is a definition of a proposition, not an axiom. `finiteOverClosedIsClosed_holds` of `Singularity.Valuation.T5ClosureFormLeaves` proves it. -/
def FiniteOverClosedIsClosed : Prop :=
  ∀ (k : Type u) [Field k] (L : Subfield (HahnSeries ℝ k)), (∀ y, IsInClosure L y → y ∈ L) →
    ∀ y : HahnSeries ℝ k, IsAlgebraic L y →
      ∀ z, IsInClosure (adjoin L {y}).toSubfield z → z ∈ adjoin L {y}

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-- **The field `A(U)` for `U = k(x, t₂)`**, as a subset of `𝕄`: the elements of the henselization `F^h` of `F` in `Ω` that are algebraic over `U`. -/
def AU : Set (HahnSeries ℝ k) :=
  (fun z : S.Om => (z : HahnSeries ℝ k)) ''
    {z | z ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange ∧
      IsAlgebraic (baseIn k S.Om S.x S.u₂) z}

theorem AU_subset_Fhat [IsAlgClosed (HahnSeries ℝ k)] : S.AU ⊆ S.Fhat := by
  rintro _ ⟨z, hz, rfl⟩
  exact S.henselization_le_FhatOm hz.1

/-- The generators `x₁, x₂, t₂` and the constants lie in `L_{t₂}`. -/
theorem mem_Lu_of_mem {a : HahnSeries ℝ k} (ha : a ∈ adjoin k (insert S.t₂ (Set.range (xM k)))) :
    a ∈ Lu S.t₂ :=
  isInClosure_of_mem ha

end FexSetting

/-- **Theorem 9.16.2, part 3, for the Lean form of Setting 9.71.6.** Put `U = k(x, t₂)` and `L = L_{t₂}`. If `[A(U) : N(U)] = ∞`, in the form `IsAlgebraicPartInfinite`, then `L · A(U)` is infinite over `L`. The handbook proves that `A(U)` and `L` are linearly disjoint over `N(U)`, so `[L · A(U) : L] = [A(U) : N(U)]`. The proof uses that `A(U)` is separable over `N(U)` (part 1), that `N(U)` is separably closed in its completion `L` (Fact A of Section 9.16), and Lemma 9.16.1, part 2.

This is a definition of a proposition, not an axiom. `separablePartDegree_of` of `Singularity.Valuation.T5ClosureFormLeaves` proves it from Theorem 9.16.2, parts 1 and 3 (`AlgebraicPartSeparable` and `AlgebraicPartLinearDisjoint`). Both are proved in `Singularity.Valuation.T5AlgebraicPart`, and `separablePartDegree_holds` there proves this statement. -/
def SeparablePartDegree (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k), IsAlgebraicPartInfinite k S.F S.W (baseIn k S.Om S.x S.u₂) →
      ¬ FiniteDimensional (Lu S.t₂) (adjoin (Lu S.t₂) S.AU)

/-- **Theorem 9.71.9, part 3, for the Lean form of Setting 9.71.6.** `[A(U) : N(U)] = ∞` for `U = k(x, t₂)`, in the form `IsAlgebraicPartInfinite`. The handbook proves it with the elements `rₙ ∈ A(U)` of Step 8 of the proof of Theorem 9.71.8 and the degrees `[N(U)(rₙ) : N(U)] = Qₙ/q₁` of Theorem 9.71.9, part 2.

This is a definition of a proposition, not an axiom. `algebraicPartInfiniteSecond_of` of `Singularity.Valuation.T5ClosureFormLeaves` proves it from Theorem 9.71.9, part 2 (`SecondLevelTowerDegree`). `secondLevelTowerDegree_holds` of `Singularity.Valuation.T5SecondLevelDegree` proves that statement. -/
def AlgebraicPartInfiniteSecond (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k), IsAlgebraicPartInfinite k S.F S.W (baseIn k S.Om S.x S.u₂)

/-- **Theorem 9.71.9, part 4, first claim: `t₁` is transcendental over `L_{t₂}`.** The named statement `FirstGeneratorTranscendental`, from three named statements: (F1) of Section 6.1 (`FiniteOverClosedIsClosed`), Theorem 9.16.2, part 3 (`SeparablePartDegree`), and Theorem 9.71.9, part 3 (`AlgebraicPartInfiniteSecond`). The proof is the proof of the handbook. Put `L = L_{t₂}`. If `t₁` is algebraic over `L`, then `L(t₁)` is closed. It contains `F`, so it contains `F̂ ⊇ A(U)`. So `L · A(U) ⊆ L(t₁)` is finite over `L`. This contradicts Theorem 9.16.2, part 3, and Theorem 9.71.9, part 3. -/
theorem firstGeneratorTranscendental_of {p : ℕ} (hF1 : FiniteOverClosedIsClosed.{u})
    (h16 : SeparablePartDegree.{u} p) (h3 : AlgebraicPartInfiniteSecond.{u} p) :
    FirstGeneratorTranscendental.{u} p := by
  intro k _ _ _ _ S halg
  set L := Lu S.t₂ with hL
  set M := adjoin L {S.t₁} with hM
  have hLc : ∀ y, IsInClosure L y → y ∈ L := fun y hy => mem_closureField_of_isInClosure hy
  have hMc := hF1 k L hLc S.t₁ halg
  have hLM : ∀ a ∈ L, a ∈ M := fun a ha => M.algebraMap_mem (⟨a, ha⟩ : L)
  have hFM : ∀ a ∈ S.F, a ∈ M := by
    intro a ha
    have hle : S.F.toSubfield ≤ M.toSubfield := by
      rw [FexSetting.F, adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hg)
      · exact hLM _ (S.mem_Lu_of_mem (IntermediateField.algebraMap_mem _ c))
      · rcases hg with rfl | rfl | ⟨i, rfl⟩
        · exact hLM _ (S.mem_Lu_of_mem (subset_adjoin k _ (Set.mem_insert _ _)))
        · exact mem_adjoin_simple_self L S.t₁
        · exact hLM _ (S.mem_Lu_of_mem
            (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    exact hle ha
  have hFhatM : ∀ y ∈ S.Fhat, y ∈ M := fun y hy => hMc y fun R => by
    obtain ⟨c, hc, hyc⟩ := hy R
    exact ⟨c, hFM c hc, hyc⟩
  have hle : adjoin L S.AU ≤ M :=
    adjoin_le_iff.2 fun y hy => hFhatM y (S.AU_subset_Fhat hy)
  have : FiniteDimensional L M := adjoin.finiteDimensional halg.isIntegral
  exact h16 k S (h3 k S) (FiniteDimensional.of_injective (inclusion hle).toLinearMap
    (inclusion_injective hle))

/-- **Theorem 9.71.9, part 4: condition (C) fails for `F_ex`.** The named statement `ClosureFormFails`, from `CriterionPartThree` (Theorem 9.11.3, part 3) and the three named statements of `firstGeneratorTranscendental_of`. Theorem 9.71.9, part 7, is `firstGeneratorInPowerField_holds`, so it is not a hypothesis. -/
theorem closureFormFails_of_parts {p : ℕ} (h3 : CriterionPartThree.{u} p)
    (hF1 : FiniteOverClosedIsClosed.{u}) (h16 : SeparablePartDegree.{u} p)
    (h93 : AlgebraicPartInfiniteSecond.{u} p) : ClosureFormFails.{u} p :=
  closureFormFails_of (firstGeneratorInPowerField_holds p) h3
    (firstGeneratorTranscendental_of hF1 h16 h93)

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and four named statements: `CriterionPartThree` (Theorem 9.11.3, part 3), `FiniteOverClosedIsClosed` ((F1) of Section 6.1), `SeparablePartDegree` (Theorem 9.16.2, part 3) and `AlgebraicPartInfiniteSecond` (Theorem 9.71.9, part 3). `SecondLevelImmediate`, `FirstGeneratorInPowerField` and `FirstGeneratorTranscendental` are not hypotheses. -/
theorem exchangeFailureFieldExists_of_closureParts {p : ℕ} (hp : p.Prime)
    (hH : HahnAlgClosed.{u}) (h3 : CriterionPartThree.{u} p)
    (hF1 : FiniteOverClosedIsClosed.{u}) (h16 : SeparablePartDegree.{u} p)
    (h93 : AlgebraicPartInfiniteSecond.{u} p) : ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_closureFormFails hp hH (closureFormFails_of_parts h3 hF1 h16 h93)

end T5ExchangeFailureHahn

end Singularity
