/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZero
import Singularity.MainTheorem.SmallDimTwoOmega
import Singularity.Monomialization.Main.StatementsFromLM

/-!
# Statements O and X in transcendence degree one

Corollary 22.3.5 of Volume 10 of the handbook. Over a perfect field `k`, Proposition 22.3.4 (`lmInDim_two`) gives `LM_2(Ω)`. With Proposition 17.3.4 this gives `RC(l, U, ψ)` for every state `(l, U)` of transcendence degree one, and with Corollary 17.3.5 for `d = 1` it gives Statements O and X in transcendence degree one. The proof uses resolution of surfaces [Lip78] (`LipmanSurfaceResolution`), embedded resolution of curves [CJS20, Theorem 0.3] (`EmbeddedResolutionOfCurves`) and Theorem 13.4.5 (`lm_of_corank_eq_zero`), through Proposition 22.3.4. Theorem 13.4.5 uses Theorem 13.4.3 [Kuh10, Theorem 1.1] (`GeneralizedStability`) and Theorem 13.3.7 (`HenselizationInvariance`).

The remark after Corollary 22.3.5 notes that Proposition 20.4.5 for `n = 2` now holds with no open hypothesis: `LM_1(Ω)` (Corollary 14.4.3) and `LM_2(Ω)` (Proposition 22.3.4) replace Corollary 17.4.2 and its Statements O, X and T.

## Main results

* `resolvingChartsExist_of_trdeg_eq_one`: `RC(l, U, ψ)` for every state `(l, U)` with `trdeg_k l = 1` and every non-zero `ψ ∈ l[Y]`.
* `statementOIn_one`, `statementXIn_one`: Statements O and X in transcendence degree one in the big field `Ω = κ((t^ℝ))`.
* `statementO_one`, `statementX_one`: Statements O and X in transcendence degree one over `k`, for every big field of constants `κ`.
* `lmInDim_one`: Corollary 14.4.3 in `Ω`, `LM_1(Ω)`, from Theorem 13.4.5.
* `hasLMAtAllEmbeddings_of_trdeg_le_two`: Proposition 20.4.5 for `n = 2` with no open hypothesis, from `LM_1(Ω)` and `LM_2(Ω)`.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] [PerfectField k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Corollary 22.3.5, `RC(l, U, ψ)`.** For a state `(l, U)` with `trdeg_k l = 1`, the field `l(U)` has transcendence degree two, so it has LM by Proposition 22.3.4, and Proposition 17.3.4 gives `RC(l, U, ψ)` for every non-zero `ψ ∈ l[Y]`. -/
theorem resolvingChartsExist_of_trdeg_eq_one [IsAlgClosed (HahnSeries ℝ κ)]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : GeneralizedStability k κ) (hH : HenselizationInvariance k κ)
    {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} (hs : IsState l U)
    (hd : Algebra.trdeg k l = 1) {ψ : Polynomial l} (hψ : ψ ≠ 0) : ResolvingChartsExist l U ψ :=
  resolvingChartsExist_of_hasLM hs.transcendental hs.absVal_le_one
    (hs.hasLM_adjoinOne (d := 1) (by rw [hd, Nat.cast_one]) (lmInDim_two hL hC hS hH)) hψ

/-- **Corollary 22.3.5, Statement O.** Statement O in transcendence degree one in `Ω`, from Proposition 22.3.4 and Corollary 17.3.5(a) with `d = 1`. -/
theorem statementOIn_one [IsAlgClosed (HahnSeries ℝ κ)] (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ)
    (hH : HenselizationInvariance k κ) {p : ℕ} (hp : 0 < p) : StatementOIn k κ p 1 :=
  statementOIn_of_lmInDim_succ hp (lmInDim_two hL hC hS hH)

/-- **Corollary 22.3.5, Statement X.** Statement X in transcendence degree one in `Ω`, from Proposition 22.3.4 and Corollary 17.3.5(b) with `d = 1`. -/
theorem statementXIn_one [IsAlgClosed (HahnSeries ℝ κ)] (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ)
    (hH : HenselizationInvariance k κ) (p : ℕ) : StatementXIn k κ p 1 :=
  statementXIn_of_lmInDim_succ (lmInDim_two hL hC hS hH)

variable (k) in
/-- **Corollary 22.3.5, Statement O over `k`.** Statement O in transcendence degree one for every big field of constants `κ`, given Theorems 13.4.3 and 13.3.7 for each of them. -/
theorem statementO_one (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      GeneralizedStability k κ)
    (hH : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      HenselizationInvariance k κ)
    {p : ℕ} (hp : 0 < p) : StatementO k p 1 := fun κ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementOIn_one hL hC (hS κ hκ) (hH κ hκ) hp

variable (k) in
/-- **Corollary 22.3.5, Statement X over `k`.** Statement X in transcendence degree one for every big field of constants `κ`, given Theorems 13.4.3 and 13.3.7 for each of them. -/
theorem statementX_one (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      GeneralizedStability k κ)
    (hH : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      HenselizationInvariance k κ)
    (p : ℕ) : StatementX k p 1 := fun κ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementXIn_one hL hC (hS κ hκ) (hH κ hκ) p


/-- **Corollary 14.4.3, in `Ω`.** Over a perfect field `k`, every function field in `Ω` of transcendence degree one has LM. Its rational rank is at least `1`, since its absolute value is not trivial, so its corank `1 - rr(L) - s(L)` is zero, and Theorem 13.4.5 applies. -/
theorem lmInDim_one [IsAlgClosed (HahnSeries ℝ κ)] (hS : GeneralizedStability k κ)
    (hH : HenselizationInvariance k κ) : LMInDim k κ 1 := by
  intro L hL htr
  refine lm_of_corank_eq_zero hS hH hL ?_
  obtain ⟨π, hπL, hπ0, hπ1⟩ := hL.exists_absVal_lt_one
  have h1 := one_le_toNat_ratRank (π := ⟨π, hπL⟩) (pos_iff_ne_zero.2 ((map_ne_zero _).2 hπ0)) hπ1
    (ratRank_add_residueTrdeg_le hL.1).1
  rw [corank, htr, Cardinal.toNat_natCast]
  omega

/-- **Proposition 20.4.5 for `n = 2`**, with no open hypothesis. Over a perfect field `k`, every subfield `K₀ ⊆ Ω` finitely generated over `k` with `trdeg_k K₀ ≤ 2` has LM at all embeddings. Here `LM_1(Ω)` is Corollary 14.4.3 (`lmInDim_one`) and `LM_2(Ω)` is Proposition 22.3.4 (`lmInDim_two`), in place of Corollary 17.4.2. -/
theorem hasLMAtAllEmbeddings_of_trdeg_le_two [IsAlgClosed (HahnSeries ℝ κ)]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : GeneralizedStability k κ) (hH : HenselizationInvariance k κ)
    {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : K₀.FG) (hn : Algebra.trdeg k K₀ ≤ 2) :
    HasLMAtAllEmbeddings K₀ :=
  Charts.hasLMAtAllEmbeddings_of_lmInDim (n := 2) (fun m hm1 hm2 => by
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact lmInDim_one hS hH
    · exact lmInDim_two hL hC hS hH) hK (by exact_mod_cast hn)

end Singularity.Monomialization
