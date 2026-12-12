/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartExchangeChart
import Singularity.Charts.Proof.ResidueExchange
import Singularity.Flows.Proof.Level.Isometric.Residue
import Singularity.Monomialization.Chart.AdjunctionCentre

/-!
# The residue part of Lemma V

Item SC15 of the plan of Statement C (issue #1435), the residue part of Lemma V of the value case of the descent step. Let `C′ = (R′; z′; y′; w′)` be a monomial chart of a subfield `F`, let `u` be transcendental over `F` with `s(F(u)) = s(F)`, and let `ϖ = u^N / z′^ν` have `|ϖ| = 1`. Write `κ(R′) ⊆ κ` for the residue field of `R′`, the image of the residue map, and `λ` for the residue of `ϖ`.

The residues of `w′` are algebraically independent, there are `s(F) = s(F(u))` of them, and they lie in the residue field of `F(u)`, like `λ`. So `λ` is algebraic over `k(res w′) ⊆ κ(R′)` (Proposition 13.2.3(b), `Monomialization.isAlgebraic_residue_adjMonomial`, as `ϖ` is the Laurent monomial `(u, z′)^{(N, -ν)}`). A monic lift `h` to `R′[T]` of the minimal polynomial of `λ` over `κ(R′)` is then a residue polynomial of `ϖ` (`Monomialization.exists_monic_isInCoordIdeal_lift`).

If `|h′(ϖ)| = 1`, then `λ` is a simple root of the reduction of `h`, so it is separable over `κ(R′)`, and `κ(R′)` is separable over `k(res w′)` by (C3); so `λ` is separable over `k(res w′)`.

In general, when `k` is perfect, the residue exchange (`exists_residueExchange_adjoin`) applied to `ρ = res w′`, the subfield `κ(R′)` and `λ` gives a family `w♮` whose members are members of `res w′` or `λ`, algebraically independent, with `κ(R′)(λ)` separable over `k(w♮)`. Lifting each member to the corresponding `w′_l` or to `ϖ` gives residue coordinates of the exchange data. Perfectness is needed: for `k = 𝔽_p(t)`, `s = 0` and a residue `λ = t^{1/p}`, the only family `w♮` is empty and `λ` is not separable over `k`.

## Main results

* `IsMonomialChart.exists_isResidueMinpoly`: a residue polynomial `h` of `ϖ` exists.
* `IsMonomialChart.isSeparable_residue_of_derivative`: if `|h′(ϖ)| = 1`, the residue of `ϖ` is separable over `k(res w′)`.
* `IsMonomialChart.exists_isExchangeData_of_perfectRing`: the exchange data of Lemma V over a perfect field, with residue coordinates taken from `w′` and `ϖ`, with no separability hypothesis.

## Choices

The statement of `exists_isResidueMinpoly` in comment 7627622979 also assumes that `u` is transcendental over `F` and that `rr(F(u)) = rr(F)`. The proof does not use them, so they are dropped.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- The unit `ϖ = u^N / z^ν` of the toric exchange is the Laurent monomial `(u, z)^{(N, -ν)}`. -/
theorem exchangeUnit_eq_adjMonomial (C : Chart k κ) (u : HahnSeries ℝ κ) (N : ℕ)
    (ν : Fin C.r → ℤ) : exchangeUnit C u N ν = adjMonomial C u ((N : ℤ), -ν) := by
  simp only [exchangeUnit, adjMonomial, zMonomial, Pi.neg_apply, zpow_neg,
    Finset.prod_inv_distrib, zpow_natCast, div_eq_mul_inv]

/-- A polynomial over `Ω` with coefficients in `R_A` is the image of a polynomial over `R_A`. -/
private theorem exists_map_eq_of_coeff_mem_localRing {A : Subalgebra k (HahnSeries ℝ κ)}
    {h : Polynomial (HahnSeries ℝ κ)} (hh : ∀ i, h.coeff i ∈ localRing A) :
    ∃ ψ : Polynomial (localRing A), ψ.map (algebraMap (localRing A) (HahnSeries ℝ κ)) = h :=
  (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hh n⟩, rfl⟩)

/-- The residue of `ζ` is a root of the reduction of `ψ` when `|ψ(ζ)| < 1`. -/
private theorem aeval_map_residueHomIn_eq_zero {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : ∀ a ∈ A, absVal a ≤ 1) {ζ : HahnSeries ℝ κ} (hζ : absVal ζ ≤ 1)
    {ψ : Polynomial (localRing A)} (hψ : absVal (Polynomial.aeval ζ ψ) < 1) :
    Polynomial.aeval (residue ζ) (ψ.map (residueHomIn hA)) = 0 := by
  have h0 := (absVal_aeval_lt_one_iff hA hζ ψ).1 hψ
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h0

/-- The residues of `w` lie in the residue field of the ring of a regular local chart. -/
private theorem adjoin_residue_le_residueFieldIn (hC : IsRegularLocalChart L C) :
    IntermediateField.adjoin k (Set.range fun l => residue (C.w l)) ≤
      residueFieldIn hC.model.2.2.2 :=
  IntermediateField.adjoin_le_iff.2 <| by
    rintro _ ⟨l, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨⟨C.w l, hC.w_mem l⟩, rfl⟩

/-- (C3): the residue field of the ring of a regular local chart is separable over `k(res w)`. -/
private theorem isSeparable_of_mem_residueFieldIn (hC : IsRegularLocalChart L C) {x : κ}
    (hx : x ∈ residueFieldIn hC.model.2.2.2) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l))) x := by
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hx
  exact hC.residue_isSeparable f f.2

/-- Lemma V, the residue polynomial: for a monomial chart `C` of `L`, `s(L(u)) = s(L)` and `|ϖ| = 1` for `ϖ = u^N / z^ν`, a monic lift `h` to `R[T]` of the minimal polynomial of the residue of `ϖ` over the residue field of `R` is a residue polynomial of `ϖ`. -/
theorem IsMonomialChart.exists_isResidueMinpoly (hC : IsMonomialChart L C) {u : HahnSeries ℝ κ}
    (hs : residueTrdeg (adjoinTuple L ![u]) = residueTrdeg L) {N : ℕ} {ν : Fin C.r → ℤ}
    (h1 : absVal (exchangeUnit C u N ν) = 1) :
    ∃ h : Polynomial (HahnSeries ℝ κ), IsResidueMinpoly C (exchangeUnit C u N ν) h := by
  have hA := hC.model.2.2.2
  rw [exchangeUnit_eq_adjMonomial] at h1 ⊢
  rw [adjoinTuple_singleton] at hs
  obtain ⟨ψ, hmonic, -, hθ, hdvd⟩ := exists_monic_isInCoordIdeal_lift hA h1.le
    (exists_absVal_aeval_lt_one hC.toIsRegularLocalChart h1.le
      (isAlgebraic_residue_adjMonomial hC hs h1))
  refine ⟨ψ.map (algebraMap (localRing C.model) (HahnSeries ℝ κ)),
    ⟨hmonic.map _, fun i => ?_, ?_, fun f hf hf1 => ?_⟩⟩
  · rw [Polynomial.coeff_map]
    exact (ψ.coeff i).2
  · rwa [Polynomial.eval_map_algebraMap]
  · obtain ⟨φ, rfl⟩ := exists_map_eq_of_coeff_mem_localRing hf
    rw [Polynomial.eval_map_algebraMap] at hf1
    obtain ⟨q, hq⟩ := hdvd φ hf1
    refine ⟨q.map (algebraMap (localRing C.model) (HahnSeries ℝ κ)),
      (φ - ψ * q).map (algebraMap (localRing C.model) (HahnSeries ℝ κ)), fun i => ?_,
      fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.coeff_map]
      exact ((φ - ψ * q).coeff i).2
    · rw [Polynomial.coeff_map]
      exact hq i
    · rw [← Polynomial.map_mul, ← Polynomial.map_add]
      congr 1
      ring

/-- Lemma V, the separable case of the residue part: if `h` is a residue polynomial of `ϖ` with `|ϖ| = 1` and `|h′(ϖ)| = 1`, then the residue of `ϖ` is a simple root of the reduction of `h`, so it is separable over the residue field of `R`, and hence over `k(res w)`. -/
theorem IsMonomialChart.isSeparable_residue_of_derivative (hC : IsMonomialChart L C)
    {ϖ : HahnSeries ℝ κ} {h : Polynomial (HahnSeries ℝ κ)} (hh : IsResidueMinpoly C ϖ h)
    (h1 : absVal ϖ = 1) (hd : absVal (h.derivative.eval ϖ) = 1) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l))) (residue ϖ) := by
  have hA := hC.model.2.2.2
  obtain ⟨ψ, rfl⟩ := exists_map_eq_of_coeff_mem_localRing (A := C.model) hh.coeff_mem
  have hP : Polynomial.aeval (residue ϖ) (ψ.map (residueHomIn hA)) = 0 := by
    have hψ := hh.absVal_eval_lt_one
    rw [Polynomial.eval_map_algebraMap] at hψ
    exact aeval_map_residueHomIn_eq_zero hA h1.le hψ
  have hP' : Polynomial.aeval (residue ϖ) (Polynomial.derivative (ψ.map (residueHomIn hA))) ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map]
    intro h0
    apply residue_ne_zero_of_absVal_eq_one hd
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap, residue_aeval hA h1.le]
    exact h0
  exact isSeparable_trans_of_le (adjoin_residue_le_residueFieldIn hC.toIsRegularLocalChart)
    (fun y hy => isSeparable_of_mem_residueFieldIn hC.toIsRegularLocalChart hy)
    (Polydisc.isSeparable_of_aeval_derivative_ne_zero hP hP')

/-- The residue of `ϖ` is algebraic over the residue field of `R` when `ϖ` has a residue polynomial and `|ϖ| = 1`. -/
private theorem isAlgebraic_residue_of_isResidueMinpoly (hC : IsRegularLocalChart L C)
    {ϖ : HahnSeries ℝ κ} {h : Polynomial (HahnSeries ℝ κ)} (hh : IsResidueMinpoly C ϖ h)
    (h1 : absVal ϖ = 1) : IsAlgebraic (residueFieldIn hC.model.2.2.2) (residue ϖ) := by
  have hA := hC.model.2.2.2
  obtain ⟨ψ, rfl⟩ := exists_map_eq_of_coeff_mem_localRing (A := C.model) hh.coeff_mem
  have hmonic : ψ.Monic := Polynomial.monic_of_injective Subtype.val_injective hh.monic
  have hψ := hh.absVal_eval_lt_one
  rw [Polynomial.eval_map_algebraMap] at hψ
  exact ⟨ψ.map (residueHomIn hA), (hmonic.map _).ne_zero,
    aeval_map_residueHomIn_eq_zero hA h1.le hψ⟩

/-- **Lemma V, the exchange data over a perfect field.** Let `k` be perfect of characteristic `p`, let `C` be a monomial chart of `L`, and let `u` with `|u| < 1` be transcendental over `L` with `rr(L(u)) = rr(L)` and `s(L(u)) = s(L)`, with `N ord u = Σ ν_i ord z_i`, `gcd(N, ν) = 1` and `|ϖ| = 1`, and let `h` be a residue polynomial of `ϖ`. Then the exchange data hold for some new monomial coordinates `ζ` and residue coordinates `w♮` taken from `w` and `ϖ`, and the exponents of `u` in `ζ` are at least `1`. -/
theorem IsMonomialChart.exists_isExchangeData_of_perfectRing (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {u : HahnSeries ℝ κ} (hC : IsMonomialChart L C)
    (hu : Transcendental L u) (hrr : ratRank (adjoinTuple L ![u]) = ratRank L)
    (hs : residueTrdeg (adjoinTuple L ![u]) = residueTrdeg L) (hu1 : absVal u < 1)
    {N : ℕ} (hN : 0 < N) {ν : Fin C.r → ℤ}
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (h1 : absVal (exchangeUnit C u N ν) = 1) {h : Polynomial (HahnSeries ℝ κ)}
    (hh : IsResidueMinpoly C (exchangeUnit C u N ν) h) :
    ∃ (ζ : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ),
      IsExchangeData L C u N ν h ζ w' ∧
        ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
          u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j := by
  obtain ⟨ζ, hζ0, hζ1, hζind, hζeq, hzeq, hprod, γ, n, hγ, hueq⟩ :=
    exists_exchangeBasis hC.z_ne_zero hC.absVal_z_lt_one hC.order_linearIndependent hu1 hN hgcd h1
  obtain ⟨w, hwρ, hw, hsep⟩ := exists_residueExchange_adjoin p hC.residue_algebraicIndependent
    (residueFieldIn hC.model.2.2.2)
    (fun x hx => isSeparable_of_mem_residueFieldIn hC.toIsRegularLocalChart hx)
    (isAlgebraic_residue_of_isResidueMinpoly hC.toIsRegularLocalChart hh h1)
  have hex : ∀ l, ∃ x, (x ∈ Set.range C.w ∨ x = exchangeUnit C u N ν) ∧ residue x = w l := by
    intro l
    rcases hwρ l with ⟨i, hi⟩ | hl
    · exact ⟨C.w i, Or.inl ⟨i, rfl⟩, hi⟩
    · exact ⟨_, Or.inr rfl, hl.symm⟩
  choose w' hw'mem hw'res using hex
  have hw' : (fun l => residue (w' l)) = w := funext hw'res
  refine ⟨ζ, w', ⟨hu, hrr, hs, h1, hh, hζ0, hζ1, hζind, hζeq, hzeq, hprod, ⟨γ, n, hueq⟩,
    hw'mem, ?_, fun f hf => ?_, ?_⟩, γ, n, hγ, hueq⟩
  · rw [hw']
    exact hw
  · rw [hw']
    exact hsep _ (IntermediateField.subset_adjoin k _
      (Set.mem_insert_of_mem _ ((AlgHom.mem_range _).2 ⟨⟨f, hf⟩, rfl⟩)))
  · rw [hw']
    exact hsep _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))

end Singularity.Charts
