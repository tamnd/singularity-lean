/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TypeFourBase
import Singularity.Valuation.T3CompletedFiniteDescent
import Singularity.Valuation.T3MoveCoordinate
import Singularity.Valuation.T3RankOneDim

/-!
# A coordinate of type 4 in a finite level

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K1 of the proof tree. Box K1 derives the field form `TemkinSplitDiscOver` of Proposition 7.4.15 of Volume 9 of the handbook from the field form `TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3]. The handbook gives this reduction in Theorem 7.4.47, part 2, and Remark 7.4.49. This file proves Steps A, B and C of part 2, in the form of Remark 7.4.49, from `TemkinTypeFourSplit`.

Let `Ω` be an algebraically closed field of characteristic `p`, complete for a valuation `v` of rank one that is not trivial. Let `K` be a subfield of `Ω`, and let `F` be a field over `K` in `Ω`. We use the fields `K_n = level p K n`, the perfect hull `P = perfHull p K`, the closure `C_K = closureAlg K` of the algebraic closure of `K`, the closure `\hat P = baseField p K` of `P` and the closure `𝕄 = topField p K F` of `F.P` of `T3TypeFourBase`.

## Main results

* `Singularity.T3TypeFourCoordinate.exists_baseCoordinate`: Theorem 7.4.47, part 2, Step A. There is `Y₀ ∈ 𝕄` such that `𝕄` lies in the closure of `P(Y₀)`.
* `Singularity.T3TypeFourCoordinate.exists_coordinate`: Theorem 7.4.47, part 2, Steps A, B and C, in the form of Remark 7.4.49. There are `n₀` and `Y` in the field that `F` and `K_{n₀}` generate such that `F` lies in the closure of `K_{n₀}(Y)`.

## The proofs

Let the residue field of `Ω` be the residue field of `K`, let the value group of `F` be torsion over the value group of `K`, let `t ∈ F` be transcendental over `K`, let `F` be finitely generated over `K` and separable over `K(t)`, and let `F ⊄ C_K`.

* Step A. By `T3TypeFourBase.isOneDimTypeFour`, the theorem `TemkinTypeFourSplit` applies to `\hat P` and `𝕄`. It gives a finite set `B ⊆ 𝕄` of elements that are algebraic over `\hat P` and `T ∈ 𝕄` such that `𝕄` lies in the closure of `\hat P(B)(T)`. The field `\hat P` is perfect, so `\hat P(B) = \hat P(α)` for a separable `α`. Take a small `c ∈ \hat P` with `c ≠ 0` and put `Y₀ = α + c T`. Let `N` be the closure of `P(Y₀)`. Then `\hat P ⊆ N`, and `T3CompletedFiniteDescent.mem_and_mem_of_add_mul_mem` (Krasner's lemma) gives `α ∈ N` and `T ∈ N`. So `𝕄 ⊆ N`.
* The distance. If `Y₀ ∈ C_K`, then `N ⊆ C_K`, so `F ⊆ C_K`. This is false. So some `ρ > 0` has `ρ ≤ v(Y₀ - y)` for each `y ∈ C_K`.
* Step B. Take `Y₁` in the field that `F` and `P` generate with `v(Y₁ - Y₀) < ρ`. It lies in the field `L` that `F` and one `K' = K_{n₁}` generate. Let `N' = L^p K'`. Then `t ∉ N'` (`T3SeparableCoordinate.not_mem_powClosure`). Put `Y = Y₁` if `Y₁ ∉ N'`, and `Y = Y₁ + b t` with a small `b ∈ K` otherwise. Then `Y ∉ N'` and `v(Y - Y₀) < ρ`, so `Y ∉ C_K` and `Y` is transcendental over `K'`. So `L` is separable over `K'(Y)` (`T3SeparableCoordinate.isSeparable_of_not_mem`). Lemma 7.4.16 (`T3MoveCoordinate.closure_adjoin_eq`) gives that the closure of `P(Y)` is the closure of `P(Y₀)`, so it contains `𝕄`.
* Step C. Let `H n` be the closure of `K_{n₁ + n}(Y)`. These closed fields increase, and their union is dense in the closure of `P(Y)`. Each generator `g` of `F` over `K` is separable over `K'(Y) ⊆ H 0` and lies in the closure of `P(Y)`. So `T3CompletedFiniteDescent.exists_mem_of_mem_closure_iUnion` puts `g` into one `H N`. Take the largest `N` over the finitely many generators.

## The scope

* The file does not prove that `Y` is transcendental over `\hat K_n`, or that `F_n` is finite over `K_n(Y)`. `TemkinSplitDiscOver` does not ask for these claims.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.16, Theorem 7.4.47, part 2, Steps A, B and C, and Remark 7.4.49.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), Theorem 3.2.3.
-/

open IntermediateField Polynomial
open scoped NNReal

namespace Singularity

namespace T3TypeFourCoordinate

open T3QuotedInputs T3PDegreeAtMostM T3TypeFourBase

universe u

variable {Ω : Type u} [Field Ω]

section Adjoin

/-- The field `l(T)` is the field that `T` and `l` generate. -/
theorem coe_adjoin_simple (l : Subfield Ω) (T : Ω) :
    ((l⟮T⟯ : IntermediateField l Ω) : Set Ω) = Subfield.closure (insert T (l : Set Ω)) := by
  change (Subfield.closure (Set.range (algebraMap l Ω) ∪ {T}) : Set Ω) = _
  have hr : Set.range (algebraMap l Ω) = (l : Set Ω) := Subtype.range_coe
  rw [hr, Set.union_singleton]

/-- A subfield that contains `R` and a set `B` contains `R(B)`. -/
theorem mem_of_mem_adjoin_set {R S : Subfield Ω} (hRS : R ≤ S) {B : Set Ω} (hB : B ⊆ S)
    {a : Ω} (ha : a ∈ adjoin R B) : a ∈ S := by
  have h : adjoin R B ≤ S.toIntermediateField (fun r => hRS r.2) := adjoin_le_iff.2 hB
  exact h ha

variable [Valued Ω ℝ≥0]

/-- The closure of `l(T)` is `adjoinClosure l T`. -/
theorem coe_adjoinClosure (l : Subfield Ω) (T : Ω) :
    (adjoinClosure l T : Set Ω) = closure ((l⟮T⟯ : IntermediateField l Ω) : Set Ω) := by
  rw [coe_adjoin_simple]
  rfl

end Adjoin

section Coordinate

variable [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω]
  [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {K : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}

/-- **Step A: a coordinate over the base** (Volume 9, Theorem 7.4.47, part 2, Step A, and Remark 7.4.49 of the handbook). Under the hypotheses of `T3TypeFourBase.isOneDimTypeFour`, the theorem `TemkinTypeFourSplit` gives `Y₀ ∈ 𝕄` such that `𝕄` lies in the closure of `P(Y₀)`. -/
theorem exists_baseCoordinate (hT : TemkinTypeFourSplit.{u} p)
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    (hFG : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (hnot : ∃ a ∈ F, a ∉ closureAlg K) :
    ∃ Y₀ ∈ topField p K (F : Set Ω),
      topField p K (F : Set Ω) ≤ adjoinClosure (perfHull p K) Y₀ := by
  classical
  set P := baseField p K with hPdef
  set M := topField p K (F : Set Ω) with hMdef
  have hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1 :=
    T3RankOneDim.ringKrullDim_valuationSubring_eq_one _
  obtain ⟨B, T, hB, hTM, hlim⟩ := hT hp.out Ω (Valued.v : Valuation Ω ℝ≥0).valuationSubring hW
    T3BaseChangeHR.isSeqComplete P M (fun _ ha => exists_pow_eq_of_mem_baseField ha)
    (isClosedField_baseField K) (exists_ne_valuation_ne_one hres htor htF ht)
    (residueAlgClosed hres) (isClosedField_topField K _)
    (isOneDimTypeFour hres htor hFG htF ht hsep hnot)
  -- The base `\hat P` is a perfect field.
  have : CharP P p := Subfield.charP P p
  have : PerfectRing P p := PerfectRing.ofSurjective P p fun a => by
    obtain ⟨b, hb, hba⟩ := exists_pow_eq_of_mem_baseField a.2
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [frobenius_def]
    exact Subtype.ext (by simp [hba])
  have : PerfectField P := PerfectRing.toPerfectField P p
  -- A primitive element `α` of `\hat P(B)`.
  set E : IntermediateField P Ω := adjoin P (B : Set Ω) with hEdef
  have hBi : ∀ b ∈ (B : Set Ω), IsIntegral P b := fun b hb => (hB b hb).2.isIntegral
  have : FiniteDimensional P E := finiteDimensional_adjoin hBi
  obtain ⟨α', hα'⟩ := Field.exists_primitive_element P E
  have hEα : E = P⟮(α' : Ω)⟯ := by
    have h1 := lift_adjoin_simple P E α'
    rw [hα', lift_top] at h1
    exact h1
  have hαi : IsIntegral P (α' : Ω) :=
    IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral α')
  have hαs : IsSeparable P (α' : Ω) :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hαi)
  have hPM : P ≤ M := baseField_le_topField K _
  have hαM : (α' : Ω) ∈ M := mem_of_mem_adjoin_set hPM (fun b hb => (hB b hb).1) α'.2
  -- The small constant `c` and the element `Y₀ = α + c T`.
  obtain ⟨a, haK, ha0, ha1⟩ := exists_valuation_ne hres htor htF ht
  have hPv : ∃ x ∈ P, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := ⟨a, le_baseField K haK, ha0, ha1⟩
  obtain ⟨κ, hκ, hκr⟩ := T3CompletedFiniteDescent.exists_pos_le_valuation_sub_root P hαi
  obtain ⟨c, hcP, hc0, hcT⟩ :=
    T3CompletedFiniteDescent.exists_mem_ne_zero_valuation_mul_lt hPv T hκ
  refine ⟨(α' : Ω) + c * T, add_mem hαM (mul_mem (hPM hcP) hTM), fun y hy => ?_⟩
  set N := adjoinClosure (perfHull p K) ((α' : Ω) + c * T) with hNdef
  have hNc : IsClosed (N : Set Ω) := isClosed_adjoinClosure _ _
  have hPN : P ≤ N :=
    Subfield.topologicalClosure_minimal _ (le_adjoinClosure _ _) hNc
  have hNv : ∃ x ∈ N, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := ⟨a, hPN (le_baseField K haK), ha0, ha1⟩
  obtain ⟨hαN, hTN⟩ := T3CompletedFiniteDescent.mem_and_mem_of_add_mul_mem hPN hNc hNv hαs hcP
    hc0 (mem_adjoinClosure _ _) fun r hr hrα => lt_of_lt_of_le hcT (hκr r hr hrα)
  -- The field `𝕄` lies in `N`.
  have hsub : (Subfield.closure (insert T ((P : Set Ω) ∪ (B : Set Ω))) : Set Ω) ⊆ N := by
    refine Subfield.closure_le.2 (Set.insert_subset hTN (Set.union_subset hPN fun b hb => ?_))
    have hbE : b ∈ E := subset_adjoin P _ hb
    rw [hEα] at hbE
    exact T3SeparableCoordinate.mem_of_mem_adjoin hPN hαN hbE
  exact closure_minimal hsub hNc (T3BaseChangeHR.isLimit_iff_mem_closure.1 (hlim y hy))

/-- **Steps A, B and C: a coordinate in a finite level** (Volume 9, Theorem 7.4.47, part 2, Steps A, B and C, and Remark 7.4.49 of the handbook). Let the residue field of `Ω` be the residue field of `K`, let the value group of `F` be torsion over the value group of `K`, let `t ∈ F` be transcendental over `K`, let `F` be finitely generated over `K` and separable over `K(t)`, and let `F ⊄ C_K`. Then there are `n₀` and `Y` in the field that `F` and `K_{n₀}` generate such that each element of `F` lies in the closure of `K_{n₀}(Y)`. -/
theorem exists_coordinate (hT : TemkinTypeFourSplit.{u} p)
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    (hFG : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (hnot : ∃ a ∈ F, a ∉ closureAlg K) :
    ∃ n₀ : ℕ, ∃ Y : Ω, Y ∈ Subfield.closure ((F : Set Ω) ∪ (level p K n₀ : Set Ω)) ∧
      ∀ y ∈ F, y ∈ adjoinClosure (level p K n₀) Y := by
  classical
  obtain ⟨Y₀, hY₀M, hMN⟩ := exists_baseCoordinate hT hres htor hFG htF ht hsep hnot
  set M := topField p K (F : Set Ω) with hMdef
  have hFM : ∀ a ∈ F, a ∈ M := fun a ha => mem_topField_of_mem ha
  have hKv := exists_valuation_ne hres htor htF ht
  -- The distance `ρ` from `Y₀` to `C_K`.
  have hY₀C : Y₀ ∉ closureAlg K := fun h => by
    obtain ⟨a, ha, haC⟩ := hnot
    exact haC (adjoinClosure_le (perfHull_le_closureAlg K) h (isClosed_closureAlg K)
      (hMN (hFM a ha)))
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ y ∈ closureAlg K, ρ ≤ Valued.v (Y₀ - y) := by
    have h : Y₀ ∉ closure (closureAlg K : Set Ω) := by
      rwa [(isClosed_closureAlg K).closure_eq]
    by_contra hcon
    refine h (mem_closure_iff_valuation.2 fun ε hε => ?_)
    by_contra hno
    exact hcon ⟨ε, hε, fun y hy => by
      by_contra hlt
      exact hno ⟨y, hy, not_le.1 hlt⟩⟩
  -- Step B: the element `Y₁` and the level `n₁`.
  have hY₀cl : Y₀ ∈ closure
      (Subfield.closure ((F : Set Ω) ∪ (perfHull p K : Set Ω)) : Set Ω) := hY₀M
  obtain ⟨Y₁, hY₁, hY₁ρ⟩ := mem_closure_iff_valuation.1 hY₀cl ρ hρ
  obtain ⟨n₁, hY₁n⟩ := exists_mem_closure_union (level_mono (p := p) K) (F : Set Ω) hY₁
  set K' := level p K n₁ with hK'def
  set L := Subfield.closure ((F : Set Ω) ∪ (K' : Set Ω)) with hLdef
  have hK'C : K' ≤ closureAlg K := (level_le_perfHull K n₁).trans (perfHull_le_closureAlg K)
  have htC : t ∉ closureAlg K := not_mem_closureAlg hsep hnot
  have ht' : Transcendental K' t := transcendental_of_not_mem hK'C htC
  have hKL : K' ≤ L := fun x hx => Subfield.subset_closure (Or.inr hx)
  have hFL : ∀ a ∈ F, a ∈ L := fun a ha => Subfield.subset_closure (Or.inl ha)
  have htL : t ∈ L := hFL t htF
  have hsepL : ∀ c ∈ L, IsSeparable (adjoin K' {t}) c := by
    have hle : L ≤ (separableClosure (adjoin K' {t}) Ω).toSubfield := by
      refine Subfield.closure_le.2 (Set.union_subset (fun a ha => ?_) (fun a ha => ?_))
      · have hKt : K ≤ (adjoin K' {t}).toSubfield := fun x hx =>
          (adjoin K' {t}).algebraMap_mem ⟨x, le_level K n₁ hx⟩
        exact mem_separableClosure_iff.2 (T3SeparableCoordinate.isSeparable_of_forall_exists
          (fun x => ⟨⟨x.1, T3SeparableCoordinate.mem_of_mem_adjoin hKt
            (subset_adjoin K' {t} (Set.mem_singleton t)) x.2⟩, rfl⟩) (hsep a ha))
      · exact mem_separableClosure_iff.2
          (isSeparable_algebraMap (F := adjoin K' {t}) (K := Ω)
            ⟨a, (adjoin K' {t}).algebraMap_mem ⟨a, ha⟩⟩)
    exact fun c hc => mem_separableClosure_iff.1 (hle hc)
  have htN : t ∉ T3SeparableCoordinate.powClosure p K' L :=
    T3SeparableCoordinate.not_mem_powClosure ht' hsepL
  -- Step B: the element `Y`.
  obtain ⟨b, hbK, hb0, hbt⟩ :=
    T3CompletedFiniteDescent.exists_mem_ne_zero_valuation_mul_lt hKv t hρ
  have hbK' : b ∈ K' := le_level K n₁ hbK
  obtain ⟨Y, hYL, hYN, hYρ⟩ : ∃ Y ∈ L, Y ∉ T3SeparableCoordinate.powClosure p K' L ∧
      Valued.v (Y - Y₀) < ρ := by
    by_cases hY₁N : Y₁ ∈ T3SeparableCoordinate.powClosure p K' L
    · refine ⟨Y₁ + b * t, add_mem hY₁n (mul_mem (hKL hbK') htL),
        T3SeparableCoordinate.add_mul_not_mem htN hY₁N
          (T3SeparableCoordinate.le_powClosure hbK') hb0, ?_⟩
      rw [show Y₁ + b * t - Y₀ = (Y₁ - Y₀) + b * t by ring]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rwa [Valuation.map_sub_swap]) hbt)
    · exact ⟨Y₁, hY₁n, hY₁N, by rwa [Valuation.map_sub_swap]⟩
  have hYC : Y ∉ closureAlg K := fun h =>
    not_le.2 (by rwa [Valuation.map_sub_swap] : Valued.v (Y₀ - Y) < ρ) (hρC Y h)
  have hY' : Transcendental K' Y := transcendental_of_not_mem hK'C hYC
  obtain ⟨S₀, hS₀⟩ := hFG
  have hS₀F : ∀ g ∈ S₀, g ∈ F := fun g hg => by
    rw [← hS₀]
    exact subset_adjoin K _ hg
  have hLG : L ≤ Subfield.closure ((K' : Set Ω) ∪ (S₀ : Set Ω)) := by
    refine Subfield.closure_le.2 (Set.union_subset (fun a ha => ?_)
      fun a ha => Subfield.subset_closure (Or.inl ha))
    have ha' : a ∈ adjoin K (S₀ : Set Ω) := by
      rw [hS₀]
      exact ha
    exact mem_of_mem_adjoin_set
      (fun x hx => Subfield.subset_closure (Or.inl (le_level K n₁ hx)))
      (fun g hg => Subfield.subset_closure (Or.inr hg)) ha'
  have hsepY : ∀ c ∈ L, IsSeparable (adjoin K' {Y}) c :=
    T3SeparableCoordinate.isSeparable_of_not_mem ht' hKL htL hsepL S₀
      (fun g hg => hFL g (hS₀F g hg)) hLG hYL hYN hY'
  -- Lemma 7.4.16: the closure of `P(Y)` contains `𝕄`.
  have hLM : ∀ y ∈ L, y ∈ M := fun y hy => Subfield.le_topologicalClosure _
    (Subfield.closure_mono (Set.union_subset_union_right _ (level_le_perfHull K n₁)) hy)
  have hYcl : Y ∈ closure (((perfHull p K)⟮Y₀⟯ : IntermediateField (perfHull p K) Ω) : Set Ω) := by
    rw [← coe_adjoinClosure]
    exact hMN (hLM Y hYL)
  have heq := T3MoveCoordinate.closure_adjoin_eq
    (fun c hc => hρC c (mem_closureAlg_of_isIntegral (perfHull_le_closureAlg K) hc.isIntegral))
    hYρ hYcl
  have hMY : ∀ y ∈ M, y ∈ adjoinClosure (perfHull p K) Y := fun y hy => by
    have h := hMN hy
    rw [← SetLike.mem_coe, coe_adjoinClosure] at h ⊢
    rwa [heq]
  -- Step C: the finite descent.
  set H : ℕ → Subfield Ω := fun n => adjoinClosure (level p K (n₁ + n)) Y with hHdef
  have hHmono : Monotone H := fun m n hmn => adjoinClosure_le
    ((level_mono K (Nat.add_le_add_left hmn n₁)).trans (le_adjoinClosure _ _))
    (mem_adjoinClosure _ _) (isClosed_adjoinClosure _ _)
  have hHc : ∀ n, IsClosed (H n : Set Ω) := fun n => isClosed_adjoinClosure _ _
  have hHv : ∃ x ∈ H 0, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
    obtain ⟨a, ha, h0, h1⟩ := hKv
    exact ⟨a, le_adjoinClosure _ _ (le_level K _ ha), h0, h1⟩
  have hcl : ∀ y ∈ adjoinClosure (perfHull p K) Y, y ∈ closure (⋃ n, (H n : Set Ω)) := by
    intro y hy
    have hle : perfHull p K ≤ ⨆ n, level p K (n₁ + n) := by
      change (⨆ m, level p K m) ≤ _
      exact iSup_le fun m => (level_mono K (Nat.le_add_left m n₁)).trans
        (le_iSup (fun n => level p K (n₁ + n)) m)
    have hsub : (Subfield.closure (insert Y (perfHull p K : Set Ω)) : Set Ω) ⊆
        ⋃ n, (H n : Set Ω) := by
      intro x hx
      have hx' : x ∈ Subfield.closure ({Y} ∪
          ((⨆ n, level p K (n₁ + n) : Subfield Ω) : Set Ω)) := by
        refine Subfield.closure_mono ?_ hx
        rw [Set.insert_eq]
        exact Set.union_subset_union_right _ hle
      obtain ⟨n, hn⟩ := exists_mem_closure_union
        (fun a b h => level_mono K (Nat.add_le_add_left h n₁)) {Y} hx'
      refine Set.mem_iUnion.2 ⟨n, Subfield.le_topologicalClosure _ ?_⟩
      rw [Set.insert_eq]
      exact hn
    exact closure_mono hsub hy
  have hg : ∀ g ∈ S₀, ∃ N, g ∈ H N := fun g hg => by
    have hsep0 : IsSeparable (H 0) g := T3SeparableCoordinate.isSeparable_of_forall_exists
      (fun x => ⟨⟨x.1, T3SeparableCoordinate.mem_of_mem_adjoin (le_adjoinClosure K' Y)
        (mem_adjoinClosure K' Y) x.2⟩, rfl⟩) (hsepY g (hFL g (hS₀F g hg)))
    exact T3CompletedFiniteDescent.exists_mem_of_mem_closure_iUnion hHmono hHc hHv hsep0
      (hcl g (hMY g (hFM g (hS₀F g hg))))
  choose! Nf hNf using hg
  refine ⟨n₁ + S₀.sup Nf, Y, Subfield.closure_mono
    (Set.union_subset_union_right _ (level_mono K (Nat.le_add_right n₁ _))) hYL,
    fun y hy => ?_⟩
  have hy' : y ∈ adjoin K (S₀ : Set Ω) := by
    rw [hS₀]
    exact hy
  exact mem_of_mem_adjoin_set ((le_level K _).trans (le_adjoinClosure _ _))
    (fun g hg => hHmono (Finset.le_sup (f := Nf) hg) (hNf g hg)) hy'

end Coordinate

end T3TypeFourCoordinate

end Singularity
