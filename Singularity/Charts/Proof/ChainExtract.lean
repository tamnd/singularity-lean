/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChainDom
import Singularity.Charts.Proof.ChainLift
import Singularity.Valuation.KeyPolynomial.Divisibility
import Singularity.Valuation.KeyPolynomial.MacLaneVaquie

/-!
# Key chains from the chain of MacLane-Vaquié

Item LC-ex-3 of issue #1435: the supplier of key chains for the corank 0 base of the bottom push. Let `a ∈ L` with `|x - a| < 1`, and let `Ψ` be a finite set of polynomials over `L`. Run the chain of MacLane-Vaquié from the monomial valuation centred at `a` towards `F ↦ |F(x)|`. Its ordinary steps give the links of a key chain over `L`, with `Q_0 = X - a`. The chain stops in one of two ways. Either the current valuation agrees with `|·(x)|` on `Ψ`, or a continuous family of augmentations of the current valuation reaches `|·(x)|` on `Ψ`. In the second case one more key polynomial of the family closes the chain. A limit step of degree at most `deg Ψ` would be needed otherwise. Such a step is excluded by the hypothesis `SepLim`, since every limit step of the chain is essential.

## Main results

* `Singularity.ContinuousFamily.IsEssential`: no monic polynomial of the degree of the family has a value above all values of the family, in additive notation.
* `Singularity.ContinuousFamily.IsLimitKeyPolynomial.isEssential`: the family of a limit step is essential.
* `Charts.SepLim`: no essential limit step of degree at most `D` towards `|·(x)|`.
* `Charts.IsKeyChain.snoc`: a key link appended to a key chain gives a key chain.
* `Charts.exists_isKeyChain_chainDom`: a key chain over `L` with `Q_0 = X - a` that dominates each polynomial of `Ψ`.
-/

universe u

open scoped NNReal

open Polynomial

namespace Singularity

namespace ContinuousFamily

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {μ : Valuation K[X] Γ₀} {ι : Type*} [LinearOrder ι]

/-- The family is essential for `ν`: each monic polynomial of the degree of the family has a value at most some `γᵢ`, in multiplicative notation. In additive notation no such polynomial lies above the whole family. -/
def IsEssential (F : ContinuousFamily μ ι) (ν : Valuation K[X] Γ₀) : Prop :=
  ∀ ψ : K[X], ψ.Monic → ∀ i, ψ.natDegree = (F.key i).natDegree → ∃ j, F.value j ≤ ν ψ

/-- The family of a limit step is essential. A monic `ψ` of the degree of the family has the coefficient `1` at index `1` of its expansion along `φᵢ`, so `γᵢ ≤ μᵢ ψ`. If `ψ` is stable, then `μᵢ ψ = ν ψ` for `i` large. A polynomial that is not stable has degree at least the degree of the limit key polynomial, which is larger than the degree of the family. -/
theorem IsLimitKeyPolynomial.isEssential [Nonempty ι] [NoMaxOrder ι] {F : ContinuousFamily μ ι}
    {ν : Valuation K[X] Γ₀} {φ : K[X]}
    (hν : ∀ i f, ν f ≤ augmentedValuationFun μ (F.key i) (F.value i) f)
    (hlow : ∀ i (a : K[X]), a.degree < (F.key i).degree → ν a = μ a)
    (hφ : F.IsLimitKeyPolynomial φ) (hdeg : ∀ i, (F.key i).natDegree < φ.natDegree) :
    F.IsEssential ν := by
  intro ψ hψ i hdi
  by_cases hs : F.IsStable ψ
  · obtain ⟨j, hj⟩ := hs.exists_forall_eq
    have hm := (F.keyPolynomial j).monic
    have hd := (F.keyPolynomial j).natDegree_pos
    have hr := degree_sub_lt_of_monic hm hψ (hdi.trans (F.natDegree_eq i j))
    have h1 : (1 : K[X]).degree < (F.key j).degree := by
      rw [degree_one]
      exact natDegree_pos_iff_degree_pos.1 hd
    have e : expansionCoeff (F.key j) ψ 1 = 1 := by
      have h2 := expansionCoeff_pow_mul_of_degree_lt hm h1 1 1
      have h3 := expansionCoeff_pow_mul_of_degree_lt hm hr 0 1
      rw [pow_one, mul_one, ite_eq_left rfl] at h2
      rw [pow_zero, one_mul, ite_eq_right one_ne_zero] at h3
      rw [show ψ = F.key j + (ψ - F.key j) by ring, expansionCoeff_add, h2, h3, add_zero]
    refine ⟨j, ?_⟩
    calc F.value j = μ (expansionCoeff (F.key j) ψ 1) * F.value j ^ 1 := by
          rw [e, Valuation.map_one, one_mul, pow_one]
      _ ≤ F.val j ψ := le_augmentedValuationFun hm hd ψ 1
      _ = F.stableValue ψ := hj j le_rfl
      _ = ν ψ := stableValue_eq_of_isStable hν hlow hs
  · exact absurd (hφ.natDegree_le ψ hs) (by rw [hdi]; exact (hdeg i).not_ge)

end ContinuousFamily

namespace Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- No essential limit step of MacLane-Vaquié of degree at most `D` towards `F ↦ |F(x)|` on `L[X]`: for each continuous family below `|·(x)|` that agrees with `|·(x)|` below its degree, is essential, and has a limit key polynomial `φ` of larger degree, the degree of `φ` exceeds `D`. -/
def SepLim (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ) (D : ℕ) : Prop :=
  ∀ (μ : Valuation L[X] ℝ≥0) (ι : Type) [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    (F : ContinuousFamily μ ι) (φ : L[X]),
    (∀ i f, evalValuation L x f ≤ augmentedValuationFun μ (F.key i) (F.value i) f) →
    (∀ i (a : L[X]), a.degree < (F.key i).degree → evalValuation L x a = μ a) →
    F.IsLimitKeyPolynomial φ → (∀ i, (F.key i).natDegree < φ.natDegree) →
    F.IsEssential (evalValuation L x) → D < φ.natDegree

variable {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}

/-- A key link appended to a key chain gives a key chain. -/
theorem IsKeyChain.snoc {n : ℕ} {Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)}
    (hQ : IsKeyChain L x n Q) {R : Polynomial (HahnSeries ℝ κ)} (hRL : ∀ j, R.coeff j ∈ L)
    (hR : R.Monic) (hl : IsKeyLink L x (Q (Fin.last n)) R) :
    IsKeyChain L x (n + 1) (Fin.snoc (α := fun _ => Polynomial (HahnSeries ℝ κ)) Q R) := by
  have hc : ∀ i : Fin (n + 1),
      Fin.snoc (α := fun _ => Polynomial (HahnSeries ℝ κ)) Q R i.castSucc = Q i :=
    fun i => Fin.snoc_castSucc (α := fun _ => Polynomial (HahnSeries ℝ κ)) ..
  have hlast : Fin.snoc (α := fun _ => Polynomial (HahnSeries ℝ κ)) Q R (Fin.last (n + 1)) = R :=
    Fin.snoc_last (α := fun _ => Polynomial (HahnSeries ℝ κ)) ..
  have h0 : Fin.snoc (α := fun _ => Polynomial (HahnSeries ℝ κ)) Q R 0 = Q 0 := hc 0
  refine ⟨fun i j => ?_, fun i => ?_, by rw [h0]; exact hQ.natDegree_zero,
    by rw [h0]; exact hQ.absVal_eval_zero_lt_one, fun i => ?_, fun i P hP hd => ?_, fun i => ?_⟩
  · cases i using Fin.lastCases with
    | last => rw [hlast]; exact hRL j
    | cast i => rw [hc]; exact hQ.coeff_mem i j
  · cases i using Fin.lastCases with
    | last => rw [hlast]; exact hR
    | cast i => rw [hc]; exact hQ.monic i
  · cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, hlast, hc]; exact hl.natDegree_dvd
    | cast i => rw [Fin.succ_castSucc, hc, hc]; exact hQ.natDegree_dvd i
  · cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hlast] at hd
      rw [hc]
      exact hl.absVal_eval_eq P hP hd
    | cast i =>
      rw [Fin.succ_castSucc, hc] at hd
      rw [hc]
      exact hQ.absVal_eval_eq i P hP hd
  · cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, hlast, hc]; exact hl.absVal_eval_lt
    | cast i => rw [Fin.succ_castSucc, hc, hc]; exact hQ.absVal_eval_lt i

/-- A polynomial with coefficients in `L` comes from `L[X]`. -/
theorem exists_map_algebraMap_eq_of_coeff_mem {P : Polynomial (HahnSeries ℝ κ)} (hP : ∀ j, P.coeff j ∈ L) :
    ∃ P₀ : L[X], P₀.map (algebraMap L (HahnSeries ℝ κ)) = P :=
  (mem_lifts _).1 (lifts_algebraMap_of_coeff_mem hP)

section Extract

variable (L x)

/-- A state of the chain of MacLane-Vaquié from the monomial valuation centred at `a`: a key chain `Q_0 = X - a, …, Q_n` over `L` with `Q_n = P`, such that `μ` is the truncated value along `P` and the degree of `P` divides the degree of each key polynomial `ψ` of `μ` with `μ ψ ≠ 0`. -/
def ChainState (a : L) (μ : Valuation L[X] ℝ≥0) : Prop :=
  ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)) (P : L[X]), IsKeyChain L x n Q ∧
    Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
    Q (Fin.last n) = P.map (algebraMap L (HahnSeries ℝ κ)) ∧
    (∀ f : L[X], μ f = qAdicAbs x (P.map (algebraMap L (HahnSeries ℝ κ)))
      (f.map (algebraMap L (HahnSeries ℝ κ)))) ∧
    ∀ ψ, KeyPolynomial μ ψ → μ ψ ≠ 0 → P.natDegree ∣ ψ.natDegree

variable {L x}

/-- The monomial valuation centred at `a` is a state, with the chain `Q_0 = X - a`. -/
theorem chainState_start {a : L} (hxa : absVal (x - algebraMap L (HahnSeries ℝ κ) a) < 1) :
    ChainState L x a (startValuation L x a) := by
  have hmap : (X - C a).map (algebraMap L (HahnSeries ℝ κ)) =
      X - C (algebraMap L (HahnSeries ℝ κ) a) := by
    rw [Polynomial.map_sub, map_X, map_C]
  refine ⟨0, fun _ => X - C (algebraMap L (HahnSeries ℝ κ) a), X - C a,
    ⟨fun _ j => ?_, fun _ => monic_X_sub_C _, natDegree_X_sub_C _, ?_, Fin.elim0, fun i => i.elim0,
      Fin.elim0⟩, rfl, hmap.symm, fun f => by rw [hmap]; exact startValuation_eq_qAdicAbs a f,
    fun ψ _ _ => by rw [natDegree_X_sub_C]; exact one_dvd _⟩
  · show (X - C (algebraMap L (HahnSeries ℝ κ) a)).coeff j ∈ L
    rw [← hmap, coeff_map]
    exact ((X - C a).coeff j).2
  · show absVal ((X - C (algebraMap L (HahnSeries ℝ κ) a)).eval x) < 1
    rwa [eval_sub, eval_X, eval_C]

/-- A key polynomial `φ` of a state `μ` with `|φ(x)| < μ φ`, such that `|·(x)|` agrees with `μ` below the degree of `φ`, extends the chain of the state by `φ`. -/
theorem ChainState.exists_snoc {a : L} {μ : Valuation L[X] ℝ≥0} (hS : ChainState L x a μ)
    {φ : L[X]} (hφ : KeyPolynomial μ φ) (hlt : evalValuation L x φ < μ φ)
    (hlow : ∀ f : L[X], f.degree < φ.degree → evalValuation L x f = μ f) :
    ∃ (m : ℕ) (Q : Fin (m + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x m Q ∧
      Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
      Q (Fin.last m) = φ.map (algebraMap L (HahnSeries ℝ κ)) := by
  obtain ⟨n, Q, P, hQ, hQ0, hlast, hμ, hdvd⟩ := hS
  have hinj := (algebraMap L (HahnSeries ℝ κ)).injective
  refine ⟨n + 1, _, hQ.snoc (fun j => ?_) (hφ.monic.map _) ⟨?_, fun F hF hd => ?_, ?_⟩,
    (Fin.snoc_castSucc (α := fun _ => Polynomial (HahnSeries ℝ κ)) (i := 0) ..).trans hQ0,
    Fin.snoc_last (α := fun _ => Polynomial (HahnSeries ℝ κ)) ..⟩
  · rw [coeff_map]
    exact (φ.coeff j).2
  · rw [hlast, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
    exact hdvd φ hφ (ne_of_gt (lt_of_le_of_lt zero_le hlt))
  · obtain ⟨F₀, rfl⟩ := exists_map_algebraMap_eq_of_coeff_mem hF
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at hd
    rw [hlast, ← hμ, ← hlow _ (degree_lt_degree hd), evalValuation_apply]
  · rw [hlast, ← hμ, ← evalValuation_apply]
    exact hlt

/-- An ordinary step of MacLane-Vaquié from a state gives a state. -/
theorem ChainState.augment {a : L} {μ μ' : Valuation L[X] ℝ≥0} (hS : ChainState L x a μ)
    {φ : L[X]} (hle : ∀ f, evalValuation L x f ≤ μ f) (hφ : φ.Monic)
    (hlt : evalValuation L x φ < μ φ)
    (hlow : ∀ f : L[X], f.degree < φ.degree → evalValuation L x f = μ f)
    (h : ∀ f, μ' f = augmentedValuationFun μ φ (evalValuation L x φ) f) :
    ChainState L x a μ' := by
  have hkey := keyPolynomial_of_map_lt hle hφ hlt hlow
  obtain ⟨n, Q, hQ, hQ0, hlast⟩ := hS.exists_snoc hkey hlt hlow
  refine ⟨n, Q, φ, hQ, hQ0, hlast, fun f => ?_, fun ψ hψ hψ0 =>
    hkey.natDegree_dvd_of_augmented h hlt hψ hψ0⟩
  rw [h]
  exact qAdicAbs_map_eq hφ (fun f hf => (hlow f hf).symm) f

/-- End of the chain at a state that agrees with `|·(x)|` on `Ψ`. -/
theorem ChainState.done_of_eq {a : L} {μ : Valuation L[X] ℝ≥0} (hS : ChainState L x a μ)
    {Ψ : Finset L[X]} (hΨ : ∀ F ∈ Ψ, evalValuation L x F = μ F) :
    ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x n Q ∧
      Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
      ∀ F ∈ Ψ, ChainDom x Q n (F.map (algebraMap L (HahnSeries ℝ κ))) := by
  obtain ⟨n, Q, P, hQ, hQ0, hlast, hμ, -⟩ := hS
  refine ⟨n, Q, hQ, hQ0, fun F hF => hQ.chainDom_of_absVal_eq n le_rfl
    (fun j => by rw [coeff_map]; exact (F.coeff j).2) ?_⟩
  show _ = qAdicAbs x (Q (Fin.last n)) _
  rw [hlast, ← hμ, ← hΨ F hF, evalValuation_apply]

/-- End of the chain at a state `μ` with a continuous family of augmentations of `μ` that reaches `|·(x)|` on `Ψ`. A key polynomial `φⱼ` of the family with `j` large closes the chain: the truncated value of `F ∈ Ψ` along `φⱼ` is at most `μⱼ F = |F(x)|`, and at least `|F(x)|` by the ultrametric inequality. -/
theorem ChainState.done_of_family {a : L} {μ : Valuation L[X] ℝ≥0} (hS : ChainState L x a μ)
    {ι : Type*} [LinearOrder ι] [Nonempty ι] (G : ContinuousFamily μ ι)
    (hν : ∀ i f, evalValuation L x f ≤ augmentedValuationFun μ (G.key i) (G.value i) f)
    (hlow : ∀ i (b : L[X]), b.degree < (G.key i).degree → evalValuation L x b = μ b)
    {Ψ : Finset L[X]} (hΨ : ∀ F ∈ Ψ, G.IsStable F ∧ G.stableValue F = evalValuation L x F) :
    ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x n Q ∧
      Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
      ∀ F ∈ Ψ, ChainDom x Q n (F.map (algebraMap L (HahnSeries ℝ κ))) := by
  obtain ⟨j, hj⟩ := G.exists_forall_val_eq Ψ fun F hF => (hΨ F hF).1
  have hkey := G.keyPolynomial j
  have hm := hkey.monic
  have hd := hkey.natDegree_pos
  have hνj : evalValuation L x (G.key j) ≤ G.value j := by
    rw [← G.val_key_of_le (le_refl j)]
    exact hν j _
  obtain ⟨n, Q, hQ, hQ0, hlast⟩ := hS.exists_snoc hkey
    (hνj.trans_lt (G.value_lt j)) (hlow j)
  refine ⟨n, Q, hQ, hQ0, fun F hF => hQ.chainDom_of_absVal_eq n le_rfl
    (fun t => by rw [coeff_map]; exact (F.coeff t).2) ?_⟩
  show _ = qAdicAbs x (Q (Fin.last n)) _
  rw [hlast]
  refine le_antisymm (absVal_eval_le_qAdicAbs (hm.map _)
    (by rw [natDegree_map_eq_of_injective (algebraMap L _).injective]; exact hd) x _) ?_
  rw [← qAdicAbs_map_eq hm (fun b hb => (hlow j b hb).symm), ← evalValuation_apply,
    ← (hΨ F hF).2, ← hj j le_rfl F hF]
  exact augmentedValuationFun_mono hm hd hνj F

/-- The chain of MacLane-Vaquié from the monomial valuation centred at `a`, for polynomials over `L`. Each valuation reached by finitely many steps is a state, unless the chain has already ended. -/
theorem exists_isKeyChain_chainDom_of_finset {a : L}
    (hxa : absVal (x - algebraMap L (HahnSeries ℝ κ) a) < 1) (Ψ : Finset L[X]) {D : ℕ}
    (hD : ∀ F ∈ Ψ, F.natDegree ≤ D) (hsep : SepLim L x D) :
    ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x n Q ∧
      Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
      ∀ F ∈ Ψ, ChainDom x Q n (F.map (algebraMap L (HahnSeries ℝ κ))) := by
  set Done := ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x n Q ∧
      Q 0 = X - C (algebraMap L (HahnSeries ℝ κ) a) ∧
      ∀ F ∈ Ψ, ChainDom x Q n (F.map (algebraMap L (HahnSeries ℝ κ)))
  have hreach : ∀ μ, Relation.ReflTransGen (MacLaneVaquieStep (evalValuation L x))
      (startValuation L x a) μ → Done ∨ ChainState L x a μ := fun μ hr => by
    induction hr with
    | refl => exact Or.inr (chainState_start hxa)
    | tail _ hs ih =>
      rcases ih with hd | hS
      · exact Or.inl hd
      rcases hs with ⟨φ, hle, hφ, hlt, hlow, h⟩ | ⟨ι, G, hν, hlow, φ, hφ, hdeg, h⟩
      · exact Or.inr (hS.augment hle hφ hlt hlow h)
      · have hDφ := hsep _ ι G φ hν hlow hφ hdeg (hφ.isEssential hν hlow hdeg)
        refine Or.inl (hS.done_of_family G hν hlow fun F hF => ?_)
        have hs := hφ.isStable_of_degree_lt (degree_lt_degree ((hD F hF).trans_lt hDφ))
        exact ⟨hs, G.stableValue_eq_of_isStable hν hlow hs⟩
  rcases exists_macLaneVaquie_seq_or_forall_isStable (evalValuation_C_eq_startValuation a)
      (evalValuation_le_startValuation a) with
    ⟨w, hw0, hws, hwν⟩ | ⟨μ, hr, -, ι, _, _, _, G, hν, hlow, hst⟩
  · have hr : ∀ m, Relation.ReflTransGen (MacLaneVaquieStep (evalValuation L x)) (w 0) (w m) :=
      fun m => by
        induction m with
        | zero => exact .refl
        | succ m ih => exact ih.trans (hws m)
    rw [hw0] at hr
    rcases hreach _ (hr D) with hd | hS
    · exact hd
    · exact hS.done_of_eq fun F hF => (hwν D F (hD F hF)).symm
  · rcases hreach μ hr with hd | hS
    · exact hd
    · exact hS.done_of_family G hν hlow fun F _ => hst F

/-- **Chain extraction.** Let `a ∈ L` with `|x - a| < 1`, and let `Ψ` be a finite set of polynomials with coefficients in `L`. If no essential limit step of degree at most the largest degree in `Ψ` leads towards `|·(x)|`, then there is a key chain of `x` over `L` with `Q_0 = X - a` that dominates each polynomial of `Ψ` from its top level down. -/
theorem exists_isKeyChain_chainDom {a : HahnSeries ℝ κ} (ha : a ∈ L) (hxa : absVal (x - a) < 1)
    (Ψ : Finset (Polynomial (HahnSeries ℝ κ))) (hΨ : ∀ F ∈ Ψ, ∀ j, F.coeff j ∈ L)
    (hsep : SepLim L x (Ψ.sup natDegree)) :
    ∃ (n : ℕ) (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)), IsKeyChain L x n Q ∧
      Q 0 = X - C a ∧ ∀ F ∈ Ψ, ChainDom x Q n F := by
  have hinj := (algebraMap L (HahnSeries ℝ κ)).injective
  obtain ⟨n, Q, hQ, hQ0, hdom⟩ := exists_isKeyChain_chainDom_of_finset (a := ⟨a, ha⟩) hxa
    (Ψ.preimage (Polynomial.map (algebraMap L (HahnSeries ℝ κ)))
      (Polynomial.map_injective _ hinj).injOn)
    (D := Ψ.sup natDegree) (fun F hF => (natDegree_map_eq_of_injective hinj F).symm.le.trans
      (Finset.le_sup (f := natDegree) (Finset.mem_preimage.1 hF))) hsep
  refine ⟨n, Q, hQ, hQ0, fun F hF => ?_⟩
  obtain ⟨F₀, rfl⟩ := exists_map_algebraMap_eq_of_coeff_mem (hΨ F hF)
  exact hdom F₀ (Finset.mem_preimage.2 hF)

end Extract

end Charts

end Singularity
