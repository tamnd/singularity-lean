/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FirstLevelExtension

/-!
# Perfect density from the closure, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the named statement `Singularity.T5PerfectDescent.PerfectDensityOfClosure`, which is Proposition 9.112.7 of the handbook (Volume 9) after its first sentence. With `Singularity.T5FirstLevelExtension.firstLevelOfFiniteExtension_holds`, it proves the named statement `Singularity.T5SepNG.SeparableNoGoodPairTauOne`, which is (SEP-NG) at `τ = 1` (Theorem 9.112.9).

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `N' = h(F)` be the henselization of `F` in `Ω`, let `B = k(x, t₂)`, and let `F ⊆ cl(B)`. Let `A = A_{N'}(t₂)` be the set of the elements of `N'` that are algebraic over `B`. The values are in multiplicative notation.

## Main results

* `exists_valuation_sub_le_mul_of_le_pow`: the almost trace of Ax for a valuation with values in a linearly ordered commutative group with zero. Let `F` be perfect, let `α` be integral over `F`, let each conjugate `β` of `α` over `F` have `v(β - α) ≤ δ`, and let conjugate elements of `F(α)` over `F` have the same value. Let `l ≥ 1` be such that each value is at most a power of `l`. Then some `a ∈ F` has `v(α - a) ≤ l δ`.
* `perfectDensityOfClosure_holds`: the statement `PerfectDensityOfClosure p` holds. Each `z ∈ N'` is a limit of elements `b ∈ Ω` with `b ^ (p ^ e) ∈ A` for some `e`.
* `separableNoGoodPairTauOne_holds`: the statement `SeparableNoGoodPairTauOne p` holds.
* `targetT5HR_of_sep_of_coordinateStep`, `targetT5_of_sep_of_coordinateStep`, `targetT5HR_of_sep_of_completion` and `targetT5_of_sep_of_completion`: the four top theorems of `Singularity.Valuation.T5FirstLevelExtension` without the hypothesis `PerfectDensityOfClosure`.
* `targetT5HR_of_sep_of_closureCoordinateIn` and `targetT5_of_sep_of_closureCoordinateIn`: the two top theorems of `Singularity.Valuation.T5SepOpen` without the hypothesis `SeparableNoGoodPairTauOne`.
* `exists_isHenselizationIn_of_isAlgebraic_holds` and `exists_isHenselizationIn_of_isInClosure_holds`: Theorem 9.112.6 with `i = 2` and Theorem 9.112.9 for one order, with no named hypothesis.

## The proof

Let `z ∈ N'` and `y ≠ 0`. Let `u ∈ F` have `0 < v(u) < 1`, and put `l = v(u)⁻¹`. Let `K` be the perfect closure of `A` in `Ω`. The field `K` is perfect.

1. **The closure** (Lemma 9.8.2, part 1). Each element of `F` lies in `cl(B)`, and `N'` is the henselization of `F`, so `z` lies in `cl(B)` (`Singularity.T5Exchange.memClosure_of_mem_henselization`). So there is `α`, algebraic over `B`, with `δ = v(z - α) < v(u y)`.
2. **The conjugates** (Lemma 9.102.20 and Theorem 9.103.4, natural irrationalities). Let `γ` be algebraic over `B`. The minimal polynomial `g` of `γ` over `N'` has its roots in the algebraic closure of `B`, so its coefficients are in `A ⊆ K`. So a conjugate of `γ` over `K` is a conjugate of `γ` over `N'` (`Singularity.T3AxSenTate.isConjRoot_of_isConjRoot`). The field `N'` is henselian. So a conjugate `β` of `α` over `K` has `v(z - β) = v(z - α)`, and `v(β - α) ≤ δ`. The elements of `K(α)` are algebraic over `B`, so conjugate elements of `K(α)` over `K` have the same value.
3. **The almost trace** (Lemma 9.103.3, the lemma of Ax). Step 2 and `exists_valuation_sub_le_mul_of_le_pow` give `a ∈ K` with `v(α - a) ≤ l δ < v(y)`. The rank of `W` is one, so each value is at most a power of `l`.
4. **The element `b`.** Put `b = a`. Then `b ^ (p ^ e) ∈ A` for some `e`, so `b ^ (p ^ e) ∈ N'` and it is algebraic over `B`. Also `v(z - b) ≤ max (v(z - α), v(α - b)) < v(y)`.

## The choices

* The handbook works in the completion `𝕄` of `Ω` and proves the lemma of Ax with Hasse derivatives. This file stays inside `Ω` and uses the trace argument of `Singularity.T3SplitCriterion.exists_valuation_sub_le_mul`, with the values in `ℝ≥0` replaced by the values of `W`. The factor `l` is the value `v(u)⁻¹` of an element of `F`, and the archimedean property of a valuation of rank one replaces the real numbers.
* Theorem 9.103.4 states that the closure of `A` is the closure of `N'` in `𝕄`. Step 2 uses only its algebraic core: the isometry of the conjugates of an element of `K(α)` over `K` comes from the conjugates over the henselian field `N'`.

## References

* The handbook, Volume 9, Section 9.112: Proposition 9.112.7 and Theorem 9.112.9.
* The handbook, Volume 9, Lemma 9.8.2, Lemma 9.102.20, Lemma 9.103.3 and Theorem 9.103.4.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5PerfectDensity

universe u

/-! ### The almost trace for a valuation of rank one -/

section AlmostTrace

variable {F L Γ₀ : Type*} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

/-- **The almost trace with a factor `l`** (Volume 9, Lemma 9.103.3 of the handbook, the lemma of Ax, in the trace form of `Singularity.T3SplitCriterion.exists_valuation_sub_le_mul`). Let `F` be a perfect field with `L` an algebraically closed field over `F`, and let `α ∈ L` be integral over `F`. Assume that each conjugate `β` of `α` over `F` has `v (β - α) ≤ δ`, and that conjugate elements of `F(α)` over `F` have the same value. Let `l ≥ 1` be such that each value of `v` is at most a power of `l`. Then some `a ∈ F` has `v (α - a) ≤ l δ`.

Let `c₁ ∈ F(α)` have the trace `1`, let `v c₁ ≤ l ^ n`, and put `c = c₁ ^ (1 / p ^ n)`. Then `v c ≤ l`. The sum of the conjugates `σ c` is `1`, so `a = Tr (c α)` has `a - α = Σ σ c (σ α - α)`. -/
theorem exists_valuation_sub_le_mul_of_le_pow [IsAlgClosed L] (p : ℕ) [hp : Fact p.Prime]
    [CharP L p] [PerfectField F] {α : L} (hα : IsIntegral F α) {δ : Γ₀}
    (hconj : ∀ β : L, IsConjRoot F α β → v (β - α) ≤ δ)
    (hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : L, IsConjRoot F γ β → v β = v γ)
    {l : Γ₀} (hl : 1 ≤ l) (harch : ∀ c : L, ∃ n : ℕ, v c ≤ l ^ n) :
    ∃ a : F, v (α - algebraMap F L a) ≤ l * δ := by
  classical
  set E := IntermediateField.adjoin F {α} with hE
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hα
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  have : CharP E p := (algebraMap E L).charP (algebraMap E L).injective p
  have : PerfectRing E p := PerfectField.toPerfectRing p
  obtain ⟨c₁, hc₁⟩ := Algebra.trace_surjective F E 1
  obtain ⟨n, hn⟩ := harch (c₁ : L)
  set c : E := (iterateFrobeniusEquiv E p n).symm c₁ with hcdef
  have hcp : c ^ p ^ n = c₁ := (iterateFrobeniusEquiv_def E p n c).symm.trans
    ((iterateFrobeniusEquiv E p n).apply_symm_apply c₁)
  -- The value of `c` is at most `l`.
  have hcl : v (c : L) ≤ l := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    refine le_of_pow_le_pow_left₀ hpn zero_le ?_
    rw [← map_pow, ← IntermediateField.coe_pow, hcp]
    exact hn.trans (pow_le_pow_right₀ hl (Nat.lt_pow_self hp.out.one_lt).le)
  have hsum : ∑ σ : E →ₐ[F] L, σ c = 1 :=
    T3AxSenTate.sum_embeddings_eq_one (p := p) (hcp ▸ hc₁)
  set α' : E := IntermediateField.AdjoinSimple.gen F α with hα'
  -- The conjugates of the elements of `E`.
  have hroot : ∀ (σ : E →ₐ[F] L) (x : E), IsConjRoot F (x : L) (σ x) := by
    intro σ x
    rw [isConjRoot_def, minpoly.algHom_eq σ σ.toRingHom.injective,
      ← minpoly.algHom_eq E.val E.val.toRingHom.injective]
    rfl
  refine ⟨Algebra.trace F E (c * α'), ?_⟩
  have heq : algebraMap F L (Algebra.trace F E (c * α')) - α =
      ∑ σ : E →ₐ[F] L, σ c * (σ α' - α) := by
    rw [trace_eq_sum_embeddings (E := L)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, map_mul, ← Finset.sum_mul, hsum, one_mul]
  rw [Valuation.map_sub_swap, heq]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have e1 : v (σ c) ≤ l := by
    rw [hval (c : L) c.2 (σ c) (hroot σ c)]
    exact hcl
  have e2 : v (σ α' - α) ≤ δ := hconj (σ α') (hroot σ α')
  rw [map_mul]
  exact mul_le_mul' e1 e2

end AlmostTrace

/-! ### Perfect density -/

section Density

open T5Assembly T5ClassO T5PerfectDescent

/-- **Perfect density from the closure** (Volume 9, Proposition 9.112.7 of the handbook, after its first sentence, inside `Ω`). The statement `PerfectDensityOfClosure p` holds. Let `(x, t₁, t₂)` be data of T5-R with `F ⊆ cl(k(x, t₂))`. Then for each `z ∈ N' = h(F)` and each `y ≠ 0` there are `b ∈ Ω` and `e` with `b ^ (p ^ e) ∈ N'`, `b ^ (p ^ e)` algebraic over `k(x, t₂)`, and `v(z - b) < v(y)`.

The element `z` lies in `cl(k(x, t₂))`, so some `α`, algebraic over `k(x, t₂)`, is near `z`. Let `K` be the perfect closure of `A = A_{N'}(t₂)`. The conjugates of `α` over `K` are conjugates over the henselian field `N'`, so they are as near to `z` as `α` is (Lemma 9.102.20 and Theorem 9.103.4). The lemma of Ax (Lemma 9.103.3, `exists_valuation_sub_le_mul_of_le_pow`) gives `b ∈ K` near `α`. -/
theorem perfectDensityOfClosure_holds (p : ℕ) : PerfectDensityOfClosure.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hcl z hz y hy
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hNdef
  set B := baseIn k Ω x t₂ with hBdef
  have hNh : HenselianLocalRing (W.comap (algebraMap N Ω)) :=
    T5SettingS.henselianLocalRing_henselization W _
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  -- The field `B = k(x, t₂)` lies in `N'`.
  have hFN : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ N := T5SettingS.le_henselization W _
  have hBN : B ≤ N := fun b hb => by
    obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hb
    exact hFN (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
  -- An element `u` of `F` with `0 < v(u) < 1`.
  obtain ⟨a₀, ha₀, hva₀⟩ := T3RationalDense.exists_valuation_lt_one hV
  set u : Ω := algebraMap F Ω a₀ with hudef
  have hu0 : u ≠ 0 := (map_ne_zero_iff _ (algebraMap F Ω).injective).2 ha₀
  have hu1 : W.valuation u < 1 := by
    have key : V.valuation a₀ < 1 ↔ W.valuation (algebraMap F Ω a₀) < 1 := by
      subst hW
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
        ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
        ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff _ (algebraMap F Ω).injective]
    exact key.1 hva₀
  have hl1 : 1 ≤ W.valuation u⁻¹ :=
    ((Valuation.one_lt_val_iff _ (inv_ne_zero hu0)).2 (by rwa [inv_inv])).le
  -- Each value is at most a power of `v(u)⁻¹`.
  have harch' : ∀ c : Ω, ∃ n : ℕ, W.valuation c ≤ W.valuation u⁻¹ ^ n := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by rw [map_zero]; exact zero_le⟩
    obtain ⟨n, hn⟩ := harch u c⁻¹ hu1 (inv_ne_zero hc)
    refine ⟨n, ?_⟩
    have e1 : (u ^ n * c) * u⁻¹ ^ n = c := by
      rw [mul_comm (u ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
    have e2 : W.valuation (u ^ n * c) ≤ 1 := by
      calc W.valuation (u ^ n * c) = W.valuation u ^ n * W.valuation c := by
            rw [map_mul, map_pow]
        _ ≤ W.valuation c⁻¹ * W.valuation c := mul_le_mul' hn.le le_rfl
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    calc W.valuation c = W.valuation (u ^ n * c) * W.valuation u⁻¹ ^ n := by
          rw [← map_pow W.valuation u⁻¹ n, ← map_mul W.valuation, e1]
      _ ≤ 1 * W.valuation u⁻¹ ^ n := mul_le_mul' e2 le_rfl
      _ = W.valuation u⁻¹ ^ n := one_mul _
  -- Step 1: an element `α`, algebraic over `B`, near `z`.
  have hzcl : T5Exchange.MemClosure W B z :=
    T5Exchange.memClosure_of_mem_henselization harch (fun a ha => by
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 ha
      exact hcl f) hz
  have huy : u * y ≠ 0 := mul_ne_zero hu0 hy
  obtain ⟨α, hαB, hzα⟩ :
      ∃ α : Ω, IsAlgebraic B α ∧ W.valuation (z - α) < W.valuation (u * y) := by
    by_contra hne
    push Not at hne
    exact hzcl ⟨u * y, huy, hne⟩
  -- The fields `M = A_{N'}(t₂)` and its perfect closure `K`.
  set Bs : Subfield Ω := B.toSubfield with hBs
  set Ns : Subfield Ω := N.toSubfield with hNs
  have hBNs : Bs ≤ Ns := fun b hb => hBN hb
  set M : Subfield Ω := T3AxSenTate.algClosure Bs ⊓ Ns with hM
  have : CharP M p := (algebraMap M Ω).charP (algebraMap M Ω).injective p
  set K := perfectClosure M Ω with hK
  have hMK : ∀ w ∈ T3AxSenTate.algClosure Bs ⊓ Ns, w ∈ (algebraMap K Ω).range :=
    fun w hw => ⟨⟨w, K.algebraMap_mem ⟨w, hw⟩⟩, rfl⟩
  have hKroot : ∀ a : K, ∃ n : ℕ, (a : Ω) ^ p ^ n ∈ M := by
    intro a
    obtain ⟨n, b, hb⟩ := (mem_perfectClosure_iff_pow_mem p).mp a.2
    refine ⟨n, ?_⟩
    rw [← hb]
    exact b.2
  have hKB : ∀ a : K, (a : Ω) ∈ T3AxSenTate.algClosure Bs := by
    intro a
    obtain ⟨n, hn⟩ := hKroot a
    have h0 : IsIntegral Bs ((a : Ω) ^ p ^ n) := (Subfield.mem_inf.mp hn).1
    have h1 : IsAlgebraic Bs ((a : Ω) ^ p ^ n) := isAlgebraic_iff_isIntegral.mpr h0
    exact isAlgebraic_iff_isIntegral.mp (IsAlgebraic.of_pow (pow_pos hp.pos n) h1)
  have hBM : Bs ≤ M := fun b hb =>
    Subfield.mem_inf.mpr ⟨(isIntegral_algebraMap : IsIntegral Bs (algebraMap Bs Ω ⟨b, hb⟩)),
      hBNs hb⟩
  have hαBs : IsIntegral Bs α := hαB.isIntegral
  have hαK : IsIntegral K α :=
    IsIntegral.map_of_comp_eq ((algebraMap M K).comp (Subfield.inclusion hBM)) (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) hαBs
  have hαN : IsIntegral N α := T3AxSenTate.isIntegral_of_le hBNs hαBs
  -- Step 2: the conjugates of `α` over `K` are near `α`.
  have hconj : ∀ β : Ω, IsConjRoot K α β → W.valuation (β - α) ≤ W.valuation (z - α) := by
    intro β hβ
    have h1 : IsConjRoot N α β := T3AxSenTate.isConjRoot_of_isConjRoot hBNs hMK hαBs hβ
    have h2 : W.valuation (z - β) = W.valuation (z - α) :=
      T5SettingS.valuation_sub_eq_of_isConjRoot W hαN h1 hz
    calc W.valuation (β - α) = W.valuation ((β - z) + (z - α)) := by rw [sub_add_sub_cancel]
      _ ≤ max (W.valuation (β - z)) (W.valuation (z - α)) := Valuation.map_add _ _ _
      _ = W.valuation (z - α) := by rw [Valuation.map_sub_swap, h2, max_self]
  -- Conjugate elements of `K(α)` over `K` have the same value.
  have hval : ∀ γ ∈ IntermediateField.adjoin K {α}, ∀ β : Ω, IsConjRoot K γ β →
      W.valuation β = W.valuation γ := by
    intro γ hγ β hβ
    have hγB : γ ∈ T3AxSenTate.algClosure Bs := by
      have hle : (IntermediateField.adjoin K {α}).toSubfield ≤ T3AxSenTate.algClosure Bs := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨a, rfl⟩ | hw)
        · exact hKB a
        · rw [Set.mem_singleton_iff.mp hw]
          exact hαBs
      exact hle hγ
    have h1 : IsConjRoot N γ β := T3AxSenTate.isConjRoot_of_isConjRoot hBNs hMK hγB hβ
    have h2 : IsIntegral N γ := T3AxSenTate.isIntegral_of_le hBNs hγB
    exact valuation_eq_of_isConjRoot_of_henselian W h2 h1
  -- Step 3: the almost trace.
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_mul_of_le_pow W.valuation p hαK hconj hval hl1 harch'
  have ha' : W.valuation (α - (a : Ω)) ≤ W.valuation u⁻¹ * W.valuation (z - α) := ha
  have hpos : 0 < W.valuation u⁻¹ := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 (inv_ne_zero hu0))
  have hδ : W.valuation u⁻¹ * W.valuation (z - α) < W.valuation y :=
    calc W.valuation u⁻¹ * W.valuation (z - α) < W.valuation u⁻¹ * W.valuation (u * y) :=
          mul_lt_mul_of_pos_left hzα hpos
      _ = W.valuation y := by rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  have hvu : W.valuation (u * y) ≤ W.valuation y := by
    rw [map_mul]
    exact mul_le_of_le_one_left' hu1.le
  -- Step 4: the element `b = a`.
  obtain ⟨n, hn⟩ := hKroot a
  refine ⟨(a : Ω), n, (Subfield.mem_inf.mp hn).2, ?_, ?_⟩
  · have h0 : IsIntegral Bs ((a : Ω) ^ p ^ n) := (Subfield.mem_inf.mp hn).1
    exact h0.isAlgebraic
  · calc W.valuation (z - a) = W.valuation ((z - α) + (α - (a : Ω))) := by
          rw [sub_add_sub_cancel]
      _ ≤ max (W.valuation (z - α)) (W.valuation (α - (a : Ω))) := Valuation.map_add _ _ _
      _ < W.valuation y := max_lt (hzα.trans_le hvu) (ha'.trans_lt hδ)

end Density

/-! ### (SEP-NG) at `τ = 1` and the top theorems -/

section Top

open T5SepNG T5PerfectDescent T5FirstLevelExtension

/-- **(SEP-NG) at `τ = 1`** (Volume 9, Theorem 9.112.9 of the handbook). The statement `SeparableNoGoodPairTauOne p` holds. This is `Singularity.T5FirstLevelExtension.separableNoGoodPairTauOne_of_perfectDensityOfClosure` with the proved statement `PerfectDensityOfClosure`. -/
theorem separableNoGoodPairTauOne_holds (p : ℕ) : SeparableNoGoodPairTauOne.{u} p :=
  separableNoGoodPairTauOne_of_perfectDensityOfClosure (perfectDensityOfClosure_holds p)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2` and `CoordinateStepIn`.** This is `Singularity.T5FirstLevelExtension.targetT5HR_of_sep_of_perfectDensityOfClosure` with the proved statement `PerfectDensityOfClosure`. The hypotheses are not proved. -/
theorem targetT5HR_of_sep_of_coordinateStep {p : ℕ}
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_perfectDensityOfClosure hCS hS h₂ (perfectDensityOfClosure_holds p)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CoordinateStepIn` and the open statements of T5-R.** This is `Singularity.T5FirstLevelExtension.targetT5_of_sep_of_perfectDensityOfClosure` with the proved statement `PerfectDensityOfClosure`. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_sep_of_coordinateStep {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_perfectDensityOfClosure hO2 hN1 hN2 hCS hS h₂
    (perfectDensityOfClosure_holds p)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2` and `CompletionCoordinateIn`.** This is `Singularity.T5FirstLevelExtension.targetT5HR_of_sep_of_completion_of_perfectDensityOfClosure` with the proved statement `PerfectDensityOfClosure`. The hypotheses are not proved. -/
theorem targetT5HR_of_sep_of_completion {p : ℕ}
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_completion_of_perfectDensityOfClosure hCC hS h₂
    (perfectDensityOfClosure_holds p)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CompletionCoordinateIn` and the open statements of T5-R.** This is `Singularity.T5FirstLevelExtension.targetT5_of_sep_of_completion_of_perfectDensityOfClosure` with the proved statement `PerfectDensityOfClosure`. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_sep_of_completion {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_completion_of_perfectDensityOfClosure hO2 hN1 hN2 hCC hS h₂
    (perfectDensityOfClosure_holds p)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2` and `ClosureCoordinateIn`** (Volume 9, Corollary 9.99.15, (b) implies (a), of the handbook). This is `Singularity.T5SepOpen.targetT5HR_of_sep_of_in` with (SEP-NG) at `τ = 1` discharged by `separableNoGoodPairTauOne_holds`. `ClosureCoordinateIn` follows from `CompletionCoordinateIn` (`Singularity.T5ClosureCoordinate.closureCoordinateIn_of_completionCoordinateIn`). The hypotheses are not proved. -/
theorem targetT5HR_of_sep_of_closureCoordinateIn {p : ℕ}
    (hCCI : T5SepOpen.ClosureCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  T5SepOpen.targetT5HR_of_sep_of_in hCCI hS h₂ (separableNoGoodPairTauOne_holds p)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `ClosureCoordinateIn` and the open statements of T5-R.** This is `Singularity.T5SepOpen.targetT5_of_sep_of_in` with (SEP-NG) at `τ = 1` discharged by `separableNoGoodPairTauOne_holds`. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_sep_of_closureCoordinateIn {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCCI : T5SepOpen.ClosureCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  T5SepOpen.targetT5_of_sep_of_in hO2 hN1 hN2 hCCI hS h₂ (separableNoGoodPairTauOne_holds p)

end Top

/-! ### The steps of Theorem 9.112.9 with no named hypothesis -/

section SepNG

open T5Assembly T5ClassO T5SepNG T5Termination T1CompleteCase T5PerfectDescent

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}

/-- **The generator, with no named hypothesis** (Volume 9, Theorem 9.112.6 with `i = 2`, in the form of the proof of Theorem 9.112.9 of the handbook). This is `T5PerfectDescent.exists_isHenselizationIn_of_isAlgebraic` with Proposition 9.24.26, part 2, discharged by `T5FirstLevelExtension.firstLevelOfFiniteExtension_holds`. -/
theorem exists_isHenselizationIn_of_isAlgebraic_holds (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {a b : F} (hd : IsRationalSecondLevel k V x b a)
    (hfd : HasFiniteDistance V (adjoin k (Set.range x)) b) {β : Ω}
    (hβ : IsAlgebraic (baseIn k Ω x b) β)
    (hI : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β})) :
    ∃ y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β},
      IsHenselizationIn W.valuation
        (adjoin k (insert (algebraMap F Ω a) (insert y (Set.range (algebraMap F Ω ∘ x)))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β}) :=
  T5PerfectDescent.exists_isHenselizationIn_of_isAlgebraic
    (T5FirstLevelExtension.firstLevelOfFiniteExtension_holds p) hp hW hk hV hd hfd hβ hI

/-- **(SEP-NG) at `τ = 1` for one order, with no named hypothesis** (Volume 9, Theorem 9.112.9 of the handbook, the case `F ⊆ cl(b)`). This is `T5PerfectDescent.exists_isHenselizationIn_of_isInClosure` with `PerfectDensityOfClosure` discharged by `perfectDensityOfClosure_holds` and Proposition 9.24.26, part 2, discharged by `T5FirstLevelExtension.firstLevelOfFiniteExtension_holds`. -/
theorem exists_isHenselizationIn_of_isInClosure_holds (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {a b : F} (hab : IsRationalSecondLevel k V x a b)
    (hba : IsRationalSecondLevel k V x b a)
    (hfd : HasFiniteDistance V (adjoin k (Set.range x)) b)
    (hcl : IsInClosure k F W (baseIn k Ω x b)) {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hsep : Algebra.IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hI : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L) :
    ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L :=
  T5PerfectDescent.exists_isHenselizationIn_of_isInClosure (perfectDensityOfClosure_holds p)
    (T5FirstLevelExtension.firstLevelOfFiniteExtension_holds p) hp hW hk hV hab hba hfd hcl hle
    hfin hsep hI

end SepNG

end T5PerfectDensity

end Singularity
