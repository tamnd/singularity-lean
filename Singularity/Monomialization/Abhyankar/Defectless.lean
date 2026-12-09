/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ConstantField
import Singularity.Monomialization.Abhyankar.Stability
import Singularity.Monomialization.OneVariable.Henselian
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T2CharZeroMaximal

/-!
# The special case of Kuhlmann's theorem

The special case of Theorem 13.4.3 of Volume 10 of the handbook that Corollary 13.4.4 uses. Let `κ₀` be a trivially valued subfield of `Ω`, and let `x₁, …, x_r ∈ Ω` have orders linearly independent over `ℤ`. Then the henselization `H` of `K₀ = κ₀(x₁, …, x_r)` has no proper finite immediate extension in `Ω`: if `a ∈ Ω` is algebraic over `H` and `H(a)` has the value group and the residue field of `H`, then `a ∈ H` (`mem_henselizationIn_gaussTower`). This is the case `e = f = 1` of the defect formula `[L : H] = e f` that the book takes from Kuhlmann's theorem.

The proof goes through the algebraic closure `S` of `κ₀` in `Ω`, which is algebraically closed and trivially valued. The henselization `H''` of `S(x₁, …, x_r)` is algebraically maximal: in residue characteristic `0` because it is henselian (`Singularity.isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero`), and in characteristic `p > 0` by fact (M1) of Volume 9 (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`), since the orders of the `x_i` are free and the value group is archimedean. The field `H''` is the compositum `H S`: it contains `H` and `S`, and `H S` is henselian, being algebraic over `H`, and contains `S(x)`. Let `D = H(a)`. Every element of `H''(a)` is a combination of elements of `S` with coefficients in `D`, and the residues of `D` lie in the residue field of `κ₀`. So such an element has the value of an element of `D`, hence of `H`, and for absolute value `1` its residue is that of a combination with coefficients in `H`, an element of `H''` (`Singularity.Monomialization.exists_absVal_eq_of_mem_span` and `Singularity.Monomialization.exists_absVal_sub_lt_one_of_mem_span`). Thus `H''(a)` is immediate over `H''`, and `a ∈ H''`. Finally `a ∈ D` is a combination of elements of `S` with coefficients in `H`, so `a ∈ H` (`Singularity.Monomialization.mem_of_mem_span_of_trivial`).

## Main results

* `hasFreeValues_of_linearIndependent_order`: elements of `Ω` with `ℤ`-independent orders have free values.
* `mulArchimedean_absVal`: the value group of `Ω` is archimedean.
* `mem_henselizationIn_gaussTower`: Theorem 13.4.3 in the case of Corollary 13.4.4, the henselization of `κ₀(x₁, …, x_r)` has no proper finite immediate extension in `Ω`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Elements `y_1, …, y_r` of `Ω` whose orders are linearly independent over `ℤ` have free values: a Laurent monomial `y^a` of absolute value `1` has order `∑ a_i ord(y_i) = 0`, so `a = 0`. -/
theorem hasFreeValues_of_linearIndependent_order {r : ℕ} {y : Fin r → HahnSeries ℝ κ}
    (hy : LinearIndependent ℤ fun i => (y i).order) :
    T1DescentAssembly.HasFreeValues
      (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring y := by
  have hy0 (i : Fin r) : y i ≠ 0 := fun h => hy.ne_zero i (by simp [h])
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  have hord (s : Finset (Fin r)) (a : Fin r → ℤ) :
      (∏ i ∈ s, y i ^ a i).order = ∑ i ∈ s, a i • (y i).order := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, HahnSeries.order_mul
        (zpow_ne_zero _ (hy0 i)) (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hy0 j)),
        order_zpow (hy0 i), ih]
  intro a ha
  rw [← hW.eq_one_iff_eq_one] at ha
  have h0 := order_eq_zero_of_absVal_eq_one ha
  rw [laurentMonomial, hord] at h0
  funext i
  exact Fintype.linearIndependent_iff.1 hy a h0 i

/-- The value group of `Ω` is archimedean, since the absolute values are real numbers. -/
theorem mulArchimedean_absVal :
    MulArchimedean (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring.ValueGroupˣ := by
  set W := (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  have harch (e z : HahnSeries ℝ κ) (he : W.valuation e < 1) (hz : z ≠ 0) :
      ∃ n : ℕ, W.valuation e ^ n < W.valuation z := by
    rw [← map_one W.valuation, ← hW.lt_iff_lt, map_one] at he
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz)) he
    refine ⟨n, ?_⟩
    rw [← map_pow, ← hW.lt_iff_lt, map_pow]
    exact hn
  have : MulArchimedean W.ValueGroup := by
    refine ⟨fun γ g hg => ?_⟩
    obtain ⟨a, rfl⟩ := W.valuation_surjective γ
    obtain ⟨b, rfl⟩ := W.valuation_surjective g
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp⟩
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hg
    have hb' : W.valuation b⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hg
    obtain ⟨n, hn⟩ := harch _ _ hb' (inv_ne_zero ha)
    refine ⟨n, ?_⟩
    rw [map_inv₀, map_inv₀, inv_pow] at hn
    have ha0 : 0 < W.valuation a := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha)
    have hbn : 0 < W.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
    exact ((inv_lt_inv₀ hbn ha0).1 hn).le
  infer_instance

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Theorem 13.4.3**, the special case used in Corollary 13.4.4. Let `κ₀` be a trivially valued subfield of `Ω`, let the orders of `x₁, …, x_r` be linearly independent over `ℤ`, and let `H` be the henselization of `K₀ = κ₀(x₁, …, x_r)`. If `a` is algebraic over `H` and `H(a)` has the value group and the residue field of `H`, then `a ∈ H`. So `H` has no proper finite immediate extension in `Ω`, which is the case `e = f = 1` of the defect formula `[L : H] = e f`. -/
theorem mem_henselizationIn_gaussTower {κ₀ : IntermediateField k (HahnSeries ℝ κ)}
    (hF : ∀ c ∈ κ₀, c ≠ 0 → absVal c = 1) {x : ℕ → HahnSeries ℝ κ} {r : ℕ}
    (hx : LinearIndependent ℤ fun i : Fin r => (x i).order) {a : HahnSeries ℝ κ}
    (halg : IsAlgebraic (henselizationIn (gaussTower κ₀ x r)) a)
    (hval : valueGroup ((IntermediateField.adjoin (henselizationIn (gaussTower κ₀ x r))
      {a}).restrictScalars k) ≤ valueGroup (henselizationIn (gaussTower κ₀ x r)))
    (hres : residueField ((IntermediateField.adjoin (henselizationIn (gaussTower κ₀ x r))
      {a}).restrictScalars k) ≤ residueField (henselizationIn (gaussTower κ₀ x r))) :
    a ∈ henselizationIn (gaussTower κ₀ x r) := by
  classical
  set K₀ := gaussTower κ₀ x r
  set H := henselizationIn K₀
  set D := (IntermediateField.adjoin H {a}).restrictScalars k
  set W := (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  have hHD : H ≤ D := fun c hc => (IntermediateField.mem_restrictScalars k).2
    ((IntermediateField.adjoin H {a}).algebraMap_mem ⟨c, hc⟩)
  have haD : a ∈ D := (IntermediateField.mem_restrictScalars k).2
    (IntermediateField.mem_adjoin_simple_self H a)
  have hκ₀H : κ₀ ≤ H := (le_gaussTower r).trans (le_henselizationIn K₀)
  -- The algebraic closure `S` of `κ₀` in `Ω` is trivially valued.
  set k' := algebraicClosure κ₀ (HahnSeries ℝ κ)
  set S : Subfield (HahnSeries ℝ κ) := k'.toSubfield
  have hSalg (β : HahnSeries ℝ κ) (hβ : β ∈ S) : IsAlgebraic κ₀ β :=
    mem_algebraicClosure_iff.1 hβ
  have hS (c : HahnSeries ℝ κ) (hc : c ∈ S) (hc0 : c ≠ 0) : absVal c = 1 :=
    absVal_eq_one_of_isAlgebraic_of_trivial hF hc0 (hSalg c hc)
  have hFS (c : HahnSeries ℝ κ) (hc : c ∈ κ₀) : c ∈ S := k'.algebraMap_mem ⟨c, hc⟩
  have halgS (E : IntermediateField k (HahnSeries ℝ κ)) (hE : κ₀ ≤ E) (β : HahnSeries ℝ κ)
      (hβ : β ∈ S) : IsAlgebraic E β :=
    isAlgebraic_of_algebraMap_mem (fun c => hE c.2) (hSalg β hβ)
  -- The residues of `D` lie in the residue field of `κ₀`, and its values are those of `H`.
  have hDH : residueSet D ⊆ residueSet H := fun z hz => hres hz
  have hDF : residueSet D ⊆ residueField κ₀ := by
    intro z hz
    have hzH : z ∈ residueField H := hres hz
    rw [residueField_henselizationIn] at hzH
    obtain ⟨f, ⟨hf, hf1⟩, rfl⟩ := mem_residueField_iff.1 hzH
    exact IntermediateField.adjoin_le_iff.2 (fun _ h => h)
      (residue_mem_gaussTower hF hx le_rfl hf hf1)
  have hDval (y : HahnSeries ℝ κ) (hy : y ∈ D) (hy0 : y ≠ 0) : ∃ c ∈ H, absVal y = absVal c := by
    obtain ⟨c, hc, hc0, hco⟩ := mem_valueGroup.1 (hval (mem_valueGroup.2 ⟨y, hy, hy0, rfl⟩))
    exact ⟨c, hc, by rw [absVal_of_ne_zero hy0, absVal_of_ne_zero hc0, hco]⟩
  -- The henselization `H''` of `S(x)` is algebraically maximal.
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed κ₀
  have hk' (c : k') (hc0 : c ≠ 0) : W.valuation (algebraMap k' (HahnSeries ℝ κ) c) = 1 :=
    hW.eq_one_iff_eq_one.1 (hS c c.2 fun h => hc0 (Subtype.ext h))
  set H'' := Singularity.henselization W.valuation
    (IntermediateField.adjoin k' (Set.range fun i : Fin r => x i))
  have hH'' := isHenselizationIn_henselization W.valuation
    (IntermediateField.adjoin k' (Set.range fun i : Fin r => x i))
  have hmax : IsAlgebraicallyMaximalIn H'' W.valuation := by
    obtain ⟨p, hp⟩ := CharP.exists (HahnSeries ℝ κ)
    rcases CharP.char_is_prime_or_zero (HahnSeries ℝ κ) p with hpp | rfl
    · have : Fact p.Prime := ⟨hpp⟩
      have : CharP k' p :=
        (algebraMap k' (HahnSeries ℝ κ)).charP (algebraMap k' (HahnSeries ℝ κ)).injective p
      have : MulArchimedean W.ValueGroupˣ := mulArchimedean_absVal
      exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk'
        (algebraicIndependent_of_linearIndependent_order
          (fun c hc => hW.eq_one_iff_eq_one.2 (hk' c hc))
          (fun i => ne_zero_of_linearIndependent_order hx i.2) hx)
        (hasFreeValues_of_linearIndependent_order (y := fun i : Fin r => x i) hx)
    · have : CharZero (HahnSeries ℝ κ) := CharP.charP_to_charZero _
      exact isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero W hH''.isHenselianIn
        fun n hn => hW.eq_one_iff_eq_one.1 (hF _ (natCast_mem κ₀ n) (Nat.cast_ne_zero.2 hn))
  -- `H ⊆ H''`, since `H''` is henselian and contains `K₀`.
  have hSH'' (c : HahnSeries ℝ κ) (hc : c ∈ S) : c ∈ H'' := H''.algebraMap_mem ⟨c, hc⟩
  set H''k : IntermediateField k (HahnSeries ℝ κ) := H''.toSubfield.toIntermediateField
    fun c => hSH'' _ (hFS _ (κ₀.algebraMap_mem c))
  have hH''k : IsHenselianIn absVal H''k := by
    have h := hH''.isHenselianIn
    unfold IsHenselianIn at h ⊢
    rw [ValuationSubring.valuationSubring_valuation] at h
    exact h
  have hHH'' : H ≤ H''k := henselizationIn_le_of_isHenselianIn hH''k
    (gaussTower_le (fun c hc => hSH'' _ (hFS c hc)) fun i hi =>
      hH''.le (IntermediateField.subset_adjoin k' _ ⟨⟨i, hi⟩, rfl⟩))
  -- `H'' ⊆ H S`, since `H S` is henselian and contains `S(x)`.
  set M := (IntermediateField.adjoin H (S : Set (HahnSeries ℝ κ))).restrictScalars k
  have hHM : H ≤ M := fun c hc => (IntermediateField.mem_restrictScalars k).2
    ((IntermediateField.adjoin H (S : Set (HahnSeries ℝ κ))).algebraMap_mem ⟨c, hc⟩)
  have hSM (c : HahnSeries ℝ κ) (hc : c ∈ S) : c ∈ M :=
    (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin H _ hc)
  have hM : IsHenselianIn absVal M := by
    refine isHenselianIn_of_isAlgebraic (isHenselianIn_henselizationIn K₀) hHM fun z hz => ?_
    have : Algebra.IsAlgebraic H (IntermediateField.adjoin H (S : Set (HahnSeries ℝ κ))) :=
      IntermediateField.isAlgebraic_adjoin fun β hβ => (halgS H hκ₀H β hβ).isIntegral
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : IntermediateField.adjoin H _))
  set M' : IntermediateField k' (HahnSeries ℝ κ) := M.toSubfield.toIntermediateField
    fun c => hSM _ c.2
  have hM' : IsHenselianIn W.valuation M' := by
    have h := hM
    unfold IsHenselianIn at h ⊢
    rw [ValuationSubring.valuationSubring_valuation]
    exact h
  have hH''M : H'' ≤ M' := hH''.le_of_isHenselianIn M' hM'
    (IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      exact hHM (le_henselizationIn K₀ (mem_gaussTower i.2))))
  -- Every element of `H''(a)` is a combination of elements of `S` with coefficients in `D`.
  have hMN (z : HahnSeries ℝ κ) (hz : z ∈ IntermediateField.adjoin H (S : Set (HahnSeries ℝ κ))) :
      z ∈ IntermediateField.adjoin D (S : Set (HahnSeries ℝ κ)) := by
    have hle : (IntermediateField.adjoin H (S : Set (HahnSeries ℝ κ))).toSubfield ≤
        (IntermediateField.adjoin D (S : Set (HahnSeries ℝ κ))).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_mono (Set.union_subset_union_left _ ?_)
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hHD c.2⟩, rfl⟩
    exact hle hz
  have hspan (z : HahnSeries ℝ κ) (hz : z ∈ IntermediateField.adjoin H'' {a}) :
      z ∈ Submodule.span D (S : Set (HahnSeries ℝ κ)) := by
    refine mem_span_of_mem_adjoin (halgS D (hκ₀H.trans hHD)) ?_
    have hle : (IntermediateField.adjoin H'' {a}).toSubfield ≤
        (IntermediateField.adjoin D (S : Set (HahnSeries ℝ κ))).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact hMN _ (hH''M c.2)
      · intro z hz
        rw [Set.mem_singleton_iff.1 hz]
        exact (IntermediateField.adjoin D (S : Set (HahnSeries ℝ κ))).algebraMap_mem ⟨a, haD⟩
    exact hle hz
  -- So `H''(a)` is immediate over `H''`, and `a ∈ H''`.
  have himm : IsImmediateIn W.valuation (IntermediateField.adjoin H'' {a}) := by
    refine ⟨fun z hz hz0 => ?_, fun z hz hz1 => ?_⟩
    · obtain ⟨e, he, hze⟩ :=
        exists_absVal_eq_of_mem_span hS hFS (hκ₀H.trans hHD) hDF (hspan z hz) hz0
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [map_zero, Valuation.zero_iff] at hze
        exact hz0 hze
      obtain ⟨c, hc, hce⟩ := hDval e he he0
      exact ⟨⟨c, hHH'' hc⟩, hW.eq_iff.1 (hze.trans hce)⟩
    · obtain ⟨c, hc, hzc⟩ := exists_absVal_sub_lt_one_of_mem_span hS hFS (hκ₀H.trans hHD) hDF
        hDH (hspan z hz) (hW.eq_one_iff_eq_one.2 hz1)
      exact ⟨⟨c, mem_of_mem_span_subfield (T := H''.toSubfield) (fun c hc => hHH'' hc) hSH'' hc⟩,
        hW.lt_one_iff_lt_one.1 hzc⟩
  have halg'' : Algebra.IsAlgebraic H'' (IntermediateField.adjoin H'' {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple
      (isAlgebraic_of_algebraMap_mem (fun c => hHH'' c.2) halg).isIntegral
  have haH'' : a ∈ H'' := by
    have ha := hmax _ halg'' himm ▸ IntermediateField.mem_adjoin_simple_self H'' a
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ha
    rw [← hc]
    exact c.2
  -- Finally `a ∈ D` is a combination of elements of `S` with coefficients in `H`.
  exact mem_of_mem_span_of_trivial hS hFS hκ₀H hHD hDF haD
    (mem_span_of_mem_adjoin (halgS H hκ₀H) (hH''M haH''))

end Singularity.Monomialization
