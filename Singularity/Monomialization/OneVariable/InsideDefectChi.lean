/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.TranscendentalSeries
import Singularity.Monomialization.OneVariable.DependentDefectExample
import Singularity.Monomialization.OneVariable.InsideDefectExchanged
import Singularity.Monomialization.OneVariable.InsideDefectHenselization

/-!
# The series `χ` of the dependent defect example exists

Example 16.6.5 of Volume 10 of the handbook asks for `χ ∈ u^2 𝔽_p[[u]] ⊆ H` transcendental over `E_0 = k(u, w)`. Elsewhere `χ` is a hypothesis; here it is constructed, for every perfect field `k` of characteristic `p` and every extension `κ` of `k` with `Ω = κ((t^ℝ))` algebraically closed, the setting of the book.

* By countability there are power series `φ_1, φ_2` over `𝔽_p` such that `u = t`, `f_1 = t^2 φ_1(t)` and `f_2 = t^2 φ_2(t)` are algebraically independent over `𝔽_p` (`exists_algebraicIndependent_ofPowerSeries`), and by Remark 14.1.7 they stay algebraically independent over `k` in `κ((t^ℝ))` (`algebraicIndependent_coeffRingHom`).
* `E_0` has transcendence degree `2` over `k`, so the algebraic closure of `E_0` in `Ω` does too, and it cannot contain all three of `u, f_1, f_2`. As `u ∈ E_0`, one of `f_1, f_2` is transcendental over `E_0` (`exists_chi_defectExample`). Its exponents are natural numbers at least `2`, so it lies in `H` and has `ν ≥ 2`.
* `chiDefect k κ p` is such a series, chosen once (`chiDefect_mem_kuhlmannH`, `two_le_order_chiDefect`, `transcendental_chiDefect`). With it and the series `s` of Example 16.1.5 the results of Example 16.6.5 hold with no hypotheses: steps 1 to 5 (`defectExample_kuhlmannS_chiDefect`), the new state of step 8 (`isState_exchange_kuhlmannS_chiDefect`), steps 10 to 12 (`exists_root_absVal_sub_kuhlmannS_chiDefect`, `pot_adjoin_kuhlmannS_chiDefect_le_one`, `exists_exchangePoint_kuhlmannS_chiDefect`) and the new potential `0` for `p = 2` of step 13 (`fst_measure_kuhlmannS_chiDefect`).

## Main definitions

* `chiDefect k κ p`: a series `χ ∈ u^2 𝔽_p[[u]] ⊆ H` transcendental over `E_0`.

## Main results

* `exists_chi_defectExample`: such a `χ` exists.
* `chiDefect_mem_kuhlmannH`, `two_le_order_chiDefect` and `transcendental_chiDefect`: the properties of `chiDefect`.
* `defectExample_kuhlmannS_chiDefect`: steps 1 to 5 for the series `s` of Example 16.1.5 and `χ = chiDefect`.
* `isState_exchange_kuhlmannS_chiDefect`: step 8 in the same setting.
* `exists_root_absVal_sub_kuhlmannS_chiDefect`, `pot_adjoin_kuhlmannS_chiDefect_le_one` and `exists_exchangePoint_kuhlmannS_chiDefect`: steps 10 to 12 in the same setting.
* `fst_measure_kuhlmannS_chiDefect`: step 13 for `p = 2` in the same setting.
-/

open HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section Support

variable {F κ : Type*} [Field F] [Field κ]

/-- The exponents of `ι(φ(t))`, for a power series `φ` and a field embedding `ι`, are natural numbers `n` with `φ_n ≠ 0`. -/
theorem exists_coeff_ne_zero_of_coeffRingHom_ofPowerSeries (ι : F →+* κ) (φ : PowerSeries F)
    {j : ℝ} (hj : (coeffRingHom ι (ofPowerSeries ℝ F φ)).coeff j ≠ 0) :
    ∃ n : ℕ, (n : ℝ) = j ∧ PowerSeries.coeff n φ ≠ 0 := by
  rw [coeff_coeffRingHom] at hj
  have hj' : (ofPowerSeries ℝ F φ).coeff j ≠ 0 := fun h => hj (by rw [h, map_zero])
  by_cases hr : j ∈ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℝ)
  · obtain ⟨n, rfl⟩ := hr
    refine ⟨n, rfl, ?_⟩
    change (ofPowerSeries ℝ F φ).coeff (n : ℝ) ≠ 0 at hj'
    rwa [ofPowerSeries_apply_coeff] at hj'
  · exact absurd (by rw [ofPowerSeries_apply]; exact embDomain_of_notMem_range hr) hj'

end Support

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p]

variable (k κ p) in
/-- The embedding `𝔽_p → κ` through `k`. -/
private noncomputable def primeEmb : ZMod p →+* κ :=
  (algebraMap k κ).comp (ZMod.castHom (dvd_refl p) k)

/-- For a power series `φ` over `𝔽_p`, the series `t^2 φ(t)` of `κ((t^ℝ))`, if nonzero, lies in `H` and has `ν ≥ 2`. -/
private theorem mem_kuhlmannH_and_two_le_order (φ : PowerSeries (ZMod p))
    (h0 : coeffRingHom (primeEmb k κ p) (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ)) ≠ 0) :
    coeffRingHom (primeEmb k κ p) (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ)) ∈
        kuhlmannH k κ p ∧
      2 ≤ (coeffRingHom (primeEmb k κ p) (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ))).order := by
  refine ⟨⟨coeffRingHom (ZMod.castHom (dvd_refl p) k)
    (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ)), ?_, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨n, rfl, -⟩ := exists_coeff_ne_zero_of_coeffRingHom_ofPowerSeries _ _ hj
    cases n with
    | zero => exact_mod_cast (zInvP p).zero_mem
    | succ m =>
      push_cast
      exact natCast_add_one_mem_zInvP m
  · ext j
    rfl
  · obtain ⟨n, hn, hc⟩ := exists_coeff_ne_zero_of_coeffRingHom_ofPowerSeries _ _
      (fun h => h0 (coeff_order_eq_zero.1 h))
    rw [← hn]
    rw [PowerSeries.coeff_X_pow_mul'] at hc
    split_ifs at hc with h2
    · exact_mod_cast h2
    · exact absurd rfl hc

/-- A transcendental element is not `0`. -/
private theorem ne_zero_of_transcendental' {K : Type*} [Field K] [Algebra K (HahnSeries ℝ κ)]
    {x : HahnSeries ℝ κ} (hx : Transcendental K x) : x ≠ 0 := by
  rintro rfl
  exact hx isAlgebraic_zero

/-- For `Ω` algebraically closed, `E_0 = k(u, w)` has transcendence degree `2` over `k`. -/
theorem trdeg_kuhlmannBase [PerfectRing k p] [IsAlgClosed (HahnSeries ℝ κ)] : Algebra.trdeg k (kuhlmannBase k κ p) = 2 := by
  rw [kuhlmannBase_eq]
  refine trdeg_adjoin_pair transcendental_x ?_
  rw [Set.range_const]
  exact IntermediateField.transcendental_adjoin_iff.1 transcendental_kuhlmannW

/-- **Example 16.6.5 of Volume 10, the series `χ`.** For a perfect field `k` of characteristic `p` and an extension `κ` of `k` with `Ω = κ((t^ℝ))` algebraically closed, there is `χ ∈ u^2 𝔽_p[[u]] ⊆ H`, so `ν(χ) ≥ 2`, transcendental over `E_0 = k(u, w)`: of the series `f_1, f_2` of `exists_algebraicIndependent_ofPowerSeries`, which with `u` are algebraically independent over `k` by Remark 14.1.7, one is transcendental over `E_0`, since `E_0` has transcendence degree `2` over `k`. -/
theorem exists_chi_defectExample [PerfectRing k p] [IsAlgClosed (HahnSeries ℝ κ)] :
    ∃ χ : HahnSeries ℝ κ, χ ∈ kuhlmannH k κ p ∧ 2 ≤ χ.order ∧
      Transcendental (kuhlmannBase k κ p) χ := by
  obtain ⟨φ₁, φ₂, hind⟩ := exists_algebraicIndependent_ofPowerSeries p
  have hk := algebraicIndependent_coeffRingHom (k := k) (primeEmb k κ p) hind
  have hu : coeffRingHom (primeEmb k κ p) (single (1 : ℝ) (1 : ZMod p)) = single 1 1 := by
    ext j
    rw [coeff_coeffRingHom, coeff_single, coeff_single]
    split_ifs <;> simp
  have key : Transcendental (kuhlmannBase k κ p)
        (coeffRingHom (primeEmb k κ p) (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ₁))) ∨
      Transcendental (kuhlmannBase k κ p)
        (coeffRingHom (primeEmb k κ p) (ofPowerSeries ℝ (ZMod p) (PowerSeries.X ^ 2 * φ₂))) := by
    by_contra h
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    let M := algebraicClosure (kuhlmannBase k κ p) (HahnSeries ℝ κ)
    have : FaithfulSMul (kuhlmannBase k κ p) M :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (kuhlmannBase k κ p) M).injective
    have hkM : Algebra.trdeg k M = 2 := by
      rw [← trdeg_add_eq k (kuhlmannBase k κ p) (A := M), trdeg_kuhlmannBase (p := p),
        trdeg_eq_zero, add_zero]
    let y : Fin 3 → M :=
      ![⟨single 1 1, mem_algebraicClosure_iff.2
          (isAlgebraic_algebraMap (⟨_, single_one_mem_kuhlmannBase⟩ : kuhlmannBase k κ p))⟩,
        ⟨_, mem_algebraicClosure_iff.2 (not_not.1 h1)⟩,
        ⟨_, mem_algebraicClosure_iff.2 (not_not.1 h2)⟩]
    have hy : AlgebraicIndependent k y := by
      refine AlgebraicIndependent.of_comp (M.val.restrictScalars k) ?_
      convert hk using 1
      funext i
      fin_cases i
      · exact hu.symm
      · rfl
      · rfl
    have hc := hy.lift_cardinalMk_le_trdeg
    rw [hkM] at hc
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
      Cardinal.lift_ofNat] at hc
    have h32 : ((3 : ℕ) : Cardinal.{u}) ≤ ((2 : ℕ) : Cardinal.{u}) := by exact_mod_cast hc
    exact absurd (Nat.cast_le.1 h32) (by norm_num)
  rcases key with h | h
  · exact ⟨_, (mem_kuhlmannH_and_two_le_order φ₁ (ne_zero_of_transcendental' h)).1,
      (mem_kuhlmannH_and_two_le_order φ₁ (ne_zero_of_transcendental' h)).2, h⟩
  · exact ⟨_, (mem_kuhlmannH_and_two_le_order φ₂ (ne_zero_of_transcendental' h)).1,
      (mem_kuhlmannH_and_two_le_order φ₂ (ne_zero_of_transcendental' h)).2, h⟩

variable [PerfectRing k p] [IsAlgClosed (HahnSeries ℝ κ)]

variable (k κ p) in
/-- **Example 16.6.5 of Volume 10.** A series `χ ∈ u^2 𝔽_p[[u]] ⊆ H` transcendental over `E_0`, chosen once (`exists_chi_defectExample`). -/
noncomputable def chiDefect : HahnSeries ℝ κ :=
  (exists_chi_defectExample (k := k) (κ := κ) (p := p)).choose

/-- `chiDefect` lies in `H`. -/
theorem chiDefect_mem_kuhlmannH : chiDefect k κ p ∈ kuhlmannH k κ p :=
  (exists_chi_defectExample (k := k) (κ := κ) (p := p)).choose_spec.1

/-- `ν(chiDefect) ≥ 2`. -/
theorem two_le_order_chiDefect : 2 ≤ (chiDefect k κ p).order :=
  (exists_chi_defectExample (k := k) (κ := κ) (p := p)).choose_spec.2.1

/-- `chiDefect` is transcendental over `E_0`. -/
theorem transcendental_chiDefect : Transcendental (kuhlmannBase k κ p) (chiDefect k κ p) :=
  (exists_chi_defectExample (k := k) (κ := κ) (p := p)).choose_spec.2.2

/-- **Example 16.6.5 of Volume 10, step 8, with no hypothesis on `χ`.** For `Ω` algebraically closed of characteristic `p`, `u = t`, the series `s` of Example 16.1.5, `χ = chiDefect` and `U = u(s + χ)`, `(l', u)` is a state for the exchanged field `l' = k(w, U)`. -/
theorem isState_exchange_kuhlmannS_chiDefect [CharP κ p] :
    IsState (IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p),
      single 1 1 * (kuhlmannS κ p + chiDefect k κ p)}) (single 1 1) :=
  isState_exchange_defectExample rfl kuhlmannS_pow kuhlmannS_mem_kuhlmannH rfl
    chiDefect_mem_kuhlmannH transcendental_chiDefect

/-- **Example 16.6.5 of Volume 10, step 13, with no hypothesis on `χ`.** For `Ω` algebraically closed of characteristic `p = 2`, `u = t`, the series `s` of Example 16.1.5, `χ = chiDefect` and `U = u(s + χ)`, the first measure entry of `(F, u, ψ')` is `0` for every intermediate field `F` containing `U`. -/
theorem fst_measure_kuhlmannS_chiDefect [CharP κ p] (hp2 : p = 2)
    {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : single 1 1 * (kuhlmannS κ p + chiDefect k κ p) ∈ F) :
    (ofLex (measure F (single 1 1) (defectExchangePoly (⟨_, hUF⟩ : F) p))).1 = 0 :=
  fst_measure_defectExchangePoly_eq_zero hp2 rfl kuhlmannS_pow order_kuhlmannS rfl
    two_le_order_chiDefect hUF

/-- **Example 16.6.5 of Volume 10, steps 1 to 5, with no hypotheses.** For `Ω` algebraically closed of characteristic `p`, `u = t`, `l = E_0`, the series `s` of Example 16.1.5, `χ = chiDefect`, `U = u(s + χ)` and `ψ = Y^p - u^p Y - u^{p-1}`: `(l, U)` is a state with `δ = dist(U, l) = |u|` (step 1), `pot(l, U, ψ) = p` and `μ(l, U, ψ) = (2p, p^2)` (step 3), `(u^{p-1}, 1)` is a Krasner pair in case W-in and `l(U)/l` is immediate (step 4), and `dist(U^p, l) = |u|^{p+1}` (step 5). -/
theorem defectExample_kuhlmannS_chiDefect [CharP κ p] :
    IsState (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) ∧
      distance (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) =
        absVal (single (1 : ℝ) (1 : κ)) ∧
      pot (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p))
        (defectExamplePoly k κ p) = p ∧
      measure (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p))
        (defectExamplePoly k κ p) = toLex (2 * p, p ^ 2) ∧
      IsKrasnerPair p (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p))
        (single (1 : ℝ) (1 : κ) ^ (p - 1)) 1 ∧
      IsCaseWIn (kuhlmannBase k κ p) (single 1 1 * (kuhlmannS κ p + chiDefect k κ p))
        (single (1 : ℝ) (1 : κ) ^ (p - 1)) 1 ∧
      IsImmediate (kuhlmannBase k κ p) (absVal.valuationSubring.comap
        (IntermediateField.adjoin (kuhlmannBase k κ p)
          {single 1 1 * (kuhlmannS κ p + chiDefect k κ p)}).val.toRingHom) ∧
      distance (kuhlmannBase k κ p) ((single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) ^ p) =
        absVal (single (1 : ℝ) (1 : κ)) ^ (p + 1) := by
  have hχ2 := two_le_order_chiDefect (k := k) (κ := κ) (p := p)
  have hχ : 1 ≤ (chiDefect k κ p).order := by linarith
  obtain ⟨hd, -, -, -, hpot, hK, -, hW, hI⟩ :=
    dependentRegime_kuhlmannS (k := k) rfl hχ chiDefect_mem_kuhlmannH transcendental_chiDefect
  exact ⟨isState_defectExample rfl kuhlmannS_pow order_kuhlmannS kuhlmannS_mem_kuhlmannH rfl
      (by linarith) chiDefect_mem_kuhlmannH transcendental_chiDefect, hd, hpot,
    measure_defectExample_kuhlmannS rfl (by linarith), hK, hW, hI,
    distance_pow_defectExample rfl kuhlmannS_pow (one_lt_absVal_kuhlmannS_sub (k := k))
      (distance_kuhlmannS (k := k)) rfl hχ⟩

/-- **Example 16.6.5 of Volume 10, step 10, with no hypotheses.** For `Ω` algebraically closed of characteristic `p`, `u = t`, the series `s` of Example 16.1.5, `χ = chiDefect` and `U = u(s + χ)`, exactly one zero `τ_0` of `ψ' = Φ_u` has `|u - τ_0| < |u|`, and `ν(u - τ_0) = 3 + ν(χ)`. -/
theorem exists_root_absVal_sub_kuhlmannS_chiDefect [CharP κ p] :
    ∃ τ₀ ∈ (defectExchangePoly (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) p).roots,
      absVal (single 1 1 - τ₀) =
        absVal (single (1 : ℝ) (1 : κ)) ^ 3 * absVal (chiDefect k κ p) ∧
      ∀ τ ∈ (defectExchangePoly (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) p).roots,
        τ ≠ τ₀ → absVal (single (1 : ℝ) (1 : κ)) ≤ absVal (single 1 1 - τ) :=
  exists_root_absVal_sub_defectExample rfl kuhlmannS_pow order_kuhlmannS rfl
    two_le_order_chiDefect

/-- **Example 16.6.5 of Volume 10, step 11, with no hypotheses.** For `Ω` algebraically closed of characteristic `p`, the series `s` of Example 16.1.5, `χ = chiDefect`, `U = u(s + χ)` and `l' = k(w, U)`, `pot(l', u, ψ') ≤ 1`. -/
theorem pot_adjoin_kuhlmannS_chiDefect_le_one [CharP κ p] :
    pot (IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p),
        single 1 1 * (kuhlmannS κ p + chiDefect k κ p)}) (single 1 1)
      (defectExchangePoly (⟨single 1 1 * (kuhlmannS κ p + chiDefect k κ p),
        IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)⟩ :
          IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p),
            single 1 1 * (kuhlmannS κ p + chiDefect k κ p)}) p) ≤ 1 :=
  pot_adjoin_defectExchangePoly_le_one rfl kuhlmannS_pow order_kuhlmannS rfl
    two_le_order_chiDefect

/-- **Example 16.6.5 of Volume 10, step 12, with no hypotheses.** For `Ω` algebraically closed of characteristic `p`, the series `s` of Example 16.1.5, `χ = chiDefect` and `U = u(s + χ)`, exactly one root `w_0` of `Y^{p-1} = U^p` has `ν(u - w_0) > 1`, namely `ν(u - w_0) = 3 - 1/p`, and the zero `τ_0` of step 10 is the zero of `ψ'` near `w_0`. -/
theorem exists_exchangePoint_kuhlmannS_chiDefect [CharP κ p] :
    ∃ w₀, w₀ ^ (p - 1) = (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) ^ p ∧
      absVal (single 1 1 - w₀) = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) ∧
      (∀ Y₀, Y₀ ^ (p - 1) = (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) ^ p →
        Y₀ ≠ w₀ → absVal (single 1 1 - Y₀) = absVal (single (1 : ℝ) (1 : κ))) ∧
      ∃ τ₀ ∈ (defectExchangePoly (single 1 1 * (kuhlmannS κ p + chiDefect k κ p)) p).roots,
        absVal (single 1 1 - τ₀) =
          absVal (single (1 : ℝ) (1 : κ)) ^ 3 * absVal (chiDefect k κ p) ∧
        absVal (τ₀ - w₀) = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) :=
  exists_exchangePoint_defectExample rfl kuhlmannS_pow order_kuhlmannS rfl
    two_le_order_chiDefect

end Singularity.Monomialization
