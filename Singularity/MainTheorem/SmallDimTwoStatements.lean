/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZero
import Singularity.MainTheorem.SmallDimTwoOmega
import Singularity.MainTheorem.TerminalPairLowDim
import Singularity.Monomialization.Main.Monomialization
import Singularity.Monomialization.Main.StatementsFromLM

/-!
# Statements O and X in transcendence degree one

Corollary 22.3.5 of Volume 10 of the handbook. Over a perfect field `k`, Proposition 22.3.4 (`lmInDim_two`) gives `LM_2(Ω)`. With Proposition 17.3.4 this gives `RC(l, U, ψ)` for every state `(l, U)` of transcendence degree one, and with Corollary 17.3.5 for `d = 1` it gives Statements O and X in transcendence degree one. The proof uses resolution of surfaces [Lip78] (`LipmanSurfaceResolution`), embedded resolution of curves [CJS20, Theorem 0.3] (`EmbeddedResolutionOfCurves`) and Theorem 13.4.5 (`lm_of_corank_eq_zero`), through Proposition 22.3.4. Theorem 13.4.5 uses Theorem 13.4.3 [Kuh10, Theorem 1.1] (`GeneralizedStability`) and Theorem 13.3.7 (`henselizationInvariance`).

The remark after Corollary 22.3.5 notes that Proposition 20.4.5 for `n = 2` now holds with no open hypothesis: `LM_1(Ω)` (Corollary 14.4.3) and `LM_2(Ω)` (Proposition 22.3.4) replace Corollary 17.4.2 and its Statements O, X and T. In transcendence degree three, Corollary 17.4.2 and Theorem 17.5.1 need only Statements O and X in transcendence degree two, since Statement `T_3` holds for `p > 0` by Corollary 17.2.14(b).

The last sentence of Theorem 14.4.1 passes from `LM_m(Ω)` for `1 ≤ m ≤ n` to function fields `K/k` outside `Ω` with `trdeg_k K ≤ n` and a real absolute value trivial on `k` (`exists_hasLM_of_lmInDim`). Local monomialization in Lean is defined for subfields of `Ω`, so `K` having LM is read through an isometric `k`-embedding into `Ω` whose image has LM (Proposition 13.1.10(b)), with the embedding from the named input `HasIsometricEmbeddings` (Proposition 14.1.1(b), which is also Proposition 13.1.10(a)). With `n = 1` and `LM_1(Ω)` this is the second sentence of Corollary 14.4.3 (`exists_hasLM_of_trdeg_le_one`), and with `n = 2` and `LM_2(Ω)` it is Step 9 of the proof of Proposition 22.3.4 (`exists_hasLM_of_trdeg_le_two`).

## Main results

* `resolvingChartsExist_of_trdeg_eq_one`: `RC(l, U, ψ)` for every state `(l, U)` with `trdeg_k l = 1` and every non-zero `ψ ∈ l[Y]`.
* `statementOIn_one`, `statementXIn_one`: Statements O and X in transcendence degree one in the big field `Ω = κ((t^ℝ))`.
* `statementO_one`, `statementX_one`: Statements O and X in transcendence degree one over `k`, for every big field of constants `κ`.
* `lmInDim_one`: Corollary 14.4.3 in `Ω`, `LM_1(Ω)`, from Theorem 13.4.5.
* `exists_hasLM_of_lmInDim`: the last sentence of Theorem 14.4.1, LM for function fields outside `Ω` through an isometric embedding.
* `exists_hasLM_of_trdeg_le_one`: Corollary 14.4.3 for fields outside `Ω`, of transcendence degree at most one.
* `lm_and_exists_hasLM_of_oneVariable_terminal`: Corollary 14.4.2 with both conclusions, `LM_m(Ω)` for `1 ≤ m ≤ n` and LM for function fields outside `Ω` of transcendence degree at most `n`, through an isometric embedding.
* `lm_and_exists_hasLM_of_statements`, `exists_hasLM_of_statements`: Corollary 17.4.2 with both conclusions, `LM_m(Ω)` for `1 ≤ m ≤ n` and LM for function fields outside `Ω` of transcendence degree at most `n` through an isometric embedding, and the second conclusion over `k` from the cited inputs `MonomializationInputs`.
* `lmInDim_le_two`: `LM_1(Ω)` and `LM_2(Ω)` together.
* `hasLMAtAllEmbeddings_of_trdeg_le_two`: Proposition 20.4.5 for `n = 2` with no open hypothesis, from `LM_1(Ω)` and `LM_2(Ω)`.
* `exists_hasLM_of_trdeg_le_two`: Step 9 of Proposition 22.3.4, LM for function fields of transcendence degree at most two outside `Ω`, through an isometric embedding (Proposition 13.1.10(b)).
* `lmInDim_le_three_of_statementOIn_two`, `monomialization_three_of_statementO_two`: Corollary 17.4.2 and Theorem 17.5.1 in transcendence degree three from Statements O and X in transcendence degree two only, with Statement `T_3` from Corollary 17.2.14(b).
-/

universe u

open NNReal

namespace Singularity.Monomialization

variable {k : Type u} [Field k] [PerfectField k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Corollary 22.3.5, `RC(l, U, ψ)`.** For a state `(l, U)` with `trdeg_k l = 1`, the field `l(U)` has transcendence degree two, so it has LM by Proposition 22.3.4, and Proposition 17.3.4 gives `RC(l, U, ψ)` for every non-zero `ψ ∈ l[Y]`. -/
theorem resolvingChartsExist_of_trdeg_eq_one [IsAlgClosed (HahnSeries ℝ κ)]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : GeneralizedStability k κ)
    {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} (hs : IsState l U)
    (hd : Algebra.trdeg k l = 1) {ψ : Polynomial l} (hψ : ψ ≠ 0) : ResolvingChartsExist l U ψ :=
  resolvingChartsExist_of_hasLM hs.transcendental hs.absVal_le_one
    (hs.hasLM_adjoinOne (d := 1) (by rw [hd, Nat.cast_one]) (lmInDim_two hL hC hS)) hψ

/-- **Corollary 22.3.5, Statement O.** Statement O in transcendence degree one in `Ω`, from Proposition 22.3.4 and Corollary 17.3.5(a) with `d = 1`. -/
theorem statementOIn_one [IsAlgClosed (HahnSeries ℝ κ)] (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ) {p : ℕ}
    (hp : 0 < p) : StatementOIn k κ p 1 :=
  statementOIn_of_lmInDim_succ hp (lmInDim_two hL hC hS)

/-- **Corollary 22.3.5, Statement X.** Statement X in transcendence degree one in `Ω`, from Proposition 22.3.4 and Corollary 17.3.5(b) with `d = 1`. -/
theorem statementXIn_one [IsAlgClosed (HahnSeries ℝ κ)] (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ) (p : ℕ) : StatementXIn k κ p 1 :=
  statementXIn_of_lmInDim_succ (lmInDim_two hL hC hS)

variable (k) in
/-- **Corollary 22.3.5, Statement O over `k`.** Statement O in transcendence degree one for every big field of constants `κ`, given Theorem 13.4.3 for each of them. -/
theorem statementO_one (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      GeneralizedStability k κ)
    {p : ℕ} (hp : 0 < p) : StatementO k p 1 := fun κ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementOIn_one hL hC (hS κ hκ) hp

variable (k) in
/-- **Corollary 22.3.5, Statement X over `k`.** Statement X in transcendence degree one for every big field of constants `κ`, given Theorem 13.4.3 for each of them. -/
theorem statementX_one (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      GeneralizedStability k κ)
    (p : ℕ) : StatementX k p 1 := fun κ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementXIn_one hL hC (hS κ hκ) p

/-- **Corollary 14.4.3, in `Ω`.** Over a perfect field `k`, every function field in `Ω` of transcendence degree one has LM. Its rational rank is at least `1`, since its absolute value is not trivial, so its corank `1 - rr(L) - s(L)` is zero, and Theorem 13.4.5 applies. -/
theorem lmInDim_one [IsAlgClosed (HahnSeries ℝ κ)] (hS : GeneralizedStability k κ) :
    LMInDim k κ 1 := by
  intro L hL htr
  refine lm_of_corank_eq_zero hS hL ?_
  obtain ⟨π, hπL, hπ0, hπ1⟩ := hL.exists_absVal_lt_one
  have h1 := one_le_toNat_ratRank (π := ⟨π, hπL⟩) (pos_iff_ne_zero.2 ((map_ne_zero _).2 hπ0)) hπ1
    (ratRank_add_residueTrdeg_le hL.1).1
  rw [corank, htr, Cardinal.toNat_natCast]
  omega

/-- **Theorem 14.4.1, the last sentence.** Assume Proposition 14.1.1(b) (the named input `hE`) and `LM_m(Ω)` for `1 ≤ m ≤ n`. Let `K/k` be a function field with `trdeg_k K ≤ n` and `v` a real absolute value on `K` trivial on `k`. Then `(K, v)` has LM: some isometric `k`-embedding `σ : K → Ω` has an image with LM, which is how Proposition 13.1.10(b) reads LM of `(K, v)` (`statementM_of_hasLM`). The image `σ(K)` is finitely generated over `k` with the transcendence degree of `K`. It has LM by Proposition 13.1.9 (`Charts.hasLM_of_trivial`) if its absolute value is trivial, and otherwise it is a function field in `Ω` of transcendence degree between `1` and `n` (`Charts.hasLMAtAllEmbeddings_of_lmInDim`). -/
theorem exists_hasLM_of_lmInDim (hE : HasIsometricEmbeddings k κ) {n : ℕ}
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧ Charts.HasLM σ.fieldRange := by
  obtain ⟨σ, hσ⟩ := hE K hK v hv
  have hfg : σ.fieldRange.FG := by
    obtain ⟨t, ht⟩ := hK
    rw [AlgHom.fieldRange_eq_map, ← ht, IntermediateField.adjoin_map]
    exact IntermediateField.fg_adjoin_of_finite (t.finite_toSet.image σ)
  have htr : Algebra.trdeg k σ.fieldRange = Algebra.trdeg k K :=
    (AlgEquiv.ofInjectiveField σ).trdeg_eq.symm
  have h := Charts.hasLMAtAllEmbeddings_of_lmInDim hLM hfg (htr.trans_le hn) σ.fieldRange.val
  rw [IntermediateField.fieldRange_val] at h
  exact ⟨σ, hσ, h⟩

/-- **Corollary 14.4.3, fields outside `Ω`.** Let `k` be perfect and assume Proposition 14.1.1(b) (the named input `hE`). A function field `K/k` with `trdeg_k K ≤ 1` and a real absolute value `v` trivial on `k` has LM, read through an isometric `k`-embedding into `Ω` whose image has LM (Proposition 13.1.10(b)). This is the last sentence of Theorem 14.4.1 for `n = 1` (`exists_hasLM_of_lmInDim`), with `LM_1(Ω)` from the first sentence of the Corollary (`lmInDim_one`). -/
theorem exists_hasLM_of_trdeg_le_one [IsAlgClosed (HahnSeries ℝ κ)]
    (hE : HasIsometricEmbeddings k κ) (hS : GeneralizedStability k κ) {K : Type u} [Field K]
    [Algebra k K] (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ 1) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧ Charts.HasLM σ.fieldRange :=
  exists_hasLM_of_lmInDim hE (n := 1) (fun m hm1 hm2 => by
    obtain rfl : m = 1 := by omega
    exact lmInDim_one hS) hK (by exact_mod_cast hn) v hv

/-- **Corollary 14.4.2**, the induction with Chapter 13. Let `k` be perfect and `Ω` algebraically closed, and assume Theorem 13.4.3 (the named input `hS`) and Proposition 14.1.1(b) (the named input `hE`). Fix `n`. If `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n` (`lm_of_oneVariable_terminal`), and every function field `K/k` with `trdeg_k K ≤ n` and a real absolute value `v` trivial on `k` has LM, read through an isometric `k`-embedding into `Ω` whose image has LM (Proposition 13.1.10(b), `exists_hasLM_of_lmInDim`). -/
theorem lm_and_exists_hasLM_of_oneVariable_terminal [IsAlgClosed (HahnSeries ℝ κ)]
    (hE : HasIsometricEmbeddings k κ) (hS : GeneralizedStability k κ) {n : ℕ}
    (hOV : ∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d)
    (hT : ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) :
    (∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) ∧
      ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K →
        Algebra.trdeg k K ≤ n → ∀ v : Valuation K ℝ≥0,
          (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
          ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧
            Charts.HasLM σ.fieldRange := by
  have hLM := lm_of_oneVariable_terminal hS hOV hT
  exact ⟨hLM, fun K _ _ hK hn v hv => exists_hasLM_of_lmInDim hE hLM hK hn v hv⟩

/-- **Corollary 17.4.2** with both conclusions. Let `k` be perfect of characteristic exponent `p ≥ 2` and `κ` algebraically closed, and assume Theorem 13.4.3 (the named input `h1343`) and Proposition 14.1.1(b) (the named input `hE`). If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds, then `LM_m(Ω)` holds for `1 ≤ m ≤ n` (`lm_of_statements`), and every field `K` finitely generated over `k` with `trdeg_k K ≤ n` and a real absolute value `v` trivial on `k` has LM, read through an isometric `k`-embedding into `Ω` whose image has LM (Proposition 13.1.10(b), `exists_hasLM_of_lmInDim`). -/
theorem lm_and_exists_hasLM_of_statements [IsAlgClosed κ] {p n : ℕ} [ExpChar k p] (hp : 2 ≤ p)
    (hE : HasIsometricEmbeddings k κ) (h1343 : GeneralizedStability k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) :
    (∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) ∧
      ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K →
        Algebra.trdeg k K ≤ n → ∀ v : Valuation K ℝ≥0,
          (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
          ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧
            Charts.HasLM σ.fieldRange := by
  have hLM := lm_of_statements hp h1343 hOX hT
  exact ⟨hLM, fun K _ _ hK hn v hv => exists_hasLM_of_lmInDim hE hLM hK hn v hv⟩

variable (k) in
/-- **Corollary 17.4.2 over `k`**, the second conclusion with only cited inputs. Let `k` be perfect of characteristic `p > 0`, and assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1`, Statement `T_n` and the cited inputs `MonomializationInputs` (Theorem 13.4.3, Kaplansky uniqueness and the Krull bound). Then there is a field `κ ⊇ k` such that every field `K` finitely generated over `k` with `trdeg_k K ≤ n` and a real absolute value `v` trivial on `k` has LM, read through an isometric `k`-embedding into `Ω = κ((t^ℝ))` whose image has LM (Proposition 13.1.10(b)). The field `κ` and `LM_m(Ω)` for `1 ≤ m ≤ n` come from `exists_lmInDim_of_perfect`. -/
theorem exists_hasLM_of_statements {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) (h : MonomializationInputs p n k) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ),
      ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K →
        Algebra.trdeg k K ≤ n → ∀ v : Valuation K ℝ≥0,
          (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
          ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧
            Charts.HasLM σ.fieldRange := by
  obtain ⟨κ, _, _, hE, hLM⟩ := exists_lmInDim_of_perfect k hOX hT h
  exact ⟨κ, inferInstance, inferInstance,
    fun K _ _ hK hn v hv => exists_hasLM_of_lmInDim hE hLM hK hn v hv⟩

/-- `LM_1(Ω)` and `LM_2(Ω)` over a perfect field, from Corollary 14.4.3 (`lmInDim_one`) and Proposition 22.3.4 (`lmInDim_two`). -/
theorem lmInDim_le_two [IsAlgClosed (HahnSeries ℝ κ)] (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ) :
    ∀ m, 1 ≤ m → m ≤ 2 → LMInDim k κ m := by
  intro m hm1 hm2
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact lmInDim_one hS
  · exact lmInDim_two hL hC hS

/-- **Proposition 20.4.5 for `n = 2`**, with no open hypothesis. Over a perfect field `k`, every subfield `K₀ ⊆ Ω` finitely generated over `k` with `trdeg_k K₀ ≤ 2` has LM at all embeddings. Here `LM_1(Ω)` is Corollary 14.4.3 (`lmInDim_one`) and `LM_2(Ω)` is Proposition 22.3.4 (`lmInDim_two`), in place of Corollary 17.4.2. -/
theorem hasLMAtAllEmbeddings_of_trdeg_le_two [IsAlgClosed (HahnSeries ℝ κ)]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hS : GeneralizedStability k κ)
    {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : K₀.FG) (hn : Algebra.trdeg k K₀ ≤ 2) :
    Charts.HasLMAtAllEmbeddings K₀ :=
  Charts.hasLMAtAllEmbeddings_of_lmInDim (lmInDim_le_two hL hC hS) hK (by exact_mod_cast hn)

/-- **Proposition 22.3.4, Step 9**, fields outside `Ω`. Let `k` be perfect, `K/k` a function field with `trdeg_k K ≤ 2` and `v` a real absolute value on `K` trivial on `k`, and assume Proposition 14.1.1(b) (the named input `hE`). Then `(K, v)` has LM: some isometric `k`-embedding `σ : K → Ω` has an image with LM, which is how Proposition 13.1.10(b) reads LM of `(K, v)`. This is the last sentence of Theorem 14.4.1 for `n = 2` (`exists_hasLM_of_lmInDim`), with `LM_1(Ω)` from Corollary 14.4.3 and `LM_2(Ω)` from Steps 1 to 8. -/
theorem exists_hasLM_of_trdeg_le_two [IsAlgClosed (HahnSeries ℝ κ)]
    (hE : HasIsometricEmbeddings k κ) (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (hS : GeneralizedStability k κ) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ 2) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, Charts.absVal (σ a) = v a) ∧ Charts.HasLM σ.fieldRange :=
  exists_hasLM_of_lmInDim hE (lmInDim_le_two hL hC hS) hK (by exact_mod_cast hn) v hv

/-- **Corollary 17.4.2 in transcendence degree three**, from the remark after Corollary 22.3.5. Let `k` be perfect of characteristic `p > 0` and `κ` a big field of constants. Statements O and X in transcendence degree one hold by Corollary 22.3.5, and Statement `T_3` holds by Corollary 17.2.14(b) (`statementT_three`). So Statements O and X in transcendence degree two give `LM_m(Ω)` for `1 ≤ m ≤ 3`. -/
theorem lmInDim_le_three_of_statementOIn_two {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hCP : ThreefoldResolution.{u}) (hE : EmbeddedResolutionOfDivisors.{u})
    (hκ : IsBigFieldConstants k κ) (hS : GeneralizedStability k κ)
    (hO : StatementOIn k κ p 2) (hX : StatementXIn k κ p 2) :
    ∀ m, 1 ≤ m → m ≤ 3 → LMInDim k κ m := by
  haveI := hκ.1
  haveI : ExpChar k p := ExpChar.prime Fact.out
  have hp : p.Prime := Fact.out
  refine lm_of_statements hp.two_le hS (fun d hd hd' => ?_) (statementT_three p hL hCP hE κ hκ)
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact ⟨statementOIn_one hL hC hS hp.pos, statementXIn_one hL hC hS p⟩
  · exact ⟨hO, hX⟩

variable (k) in
/-- **Theorem 17.5.1 in transcendence degree three**, from the remark after Corollary 22.3.5. Let `k` be perfect of characteristic `p > 0`. Statements O and X in transcendence degree one hold by Corollary 22.3.5, and Statement `T_3` holds by Corollary 17.2.14(b) (`statementT_three`). So Statements O and X in transcendence degree two, with the inputs of Theorem 17.5.1, give Statement `M_3(k)` in the weak form. -/
theorem monomialization_three_of_statementO_two {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : LipmanSurfaceResolution.{u}) (hC : EmbeddedResolutionOfCurves.{u})
    (hCP : ThreefoldResolution.{u}) (hE : EmbeddedResolutionOfDivisors.{u})
    (hO : StatementO k p 2) (hX : StatementX k p 2)
    (h : MonomializationInputs p 3 k) : RankOneMonomializationOver k 3 := by
  have hp : p.Prime := Fact.out
  refine monomialization_of_perfect k (fun d hd hd' => ?_) (statementT_three p hL hCP hE) h
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact ⟨statementO_one k hL hC h.generalizedStability hp.pos,
      statementX_one k hL hC h.generalizedStability p⟩
  · exact ⟨hO, hX⟩

end Singularity.Monomialization
