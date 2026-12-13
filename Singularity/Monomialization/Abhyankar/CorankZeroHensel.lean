/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Henselization

/-!
# Henselizations of function fields of corank `0`

Two lemmas on the henselization `F^h` of a finitely generated subfield `F` of `Ω` of corank `0`, for the proof that such a field is defectless (Theorem 13.4.5 of Volume 10 of the handbook in the corank `0` case).

* Lemma A: for `k` perfect, `F^h` has no proper finite immediate extension in `Ω`. If `a ∈ Ω` is algebraic over `F^h` and `F^h(a)` has the value group and the residue field of `F^h`, then `a ∈ F^h` (`mem_henselizationIn_of_corank_eq_zero`). By Proposition 13.4.2 and Corollary 13.4.4, `F^h` is the henselization of `κ₀(x₁, …, x_r)` for a normal form of `F`, and that case is `mem_henselizationIn_gaussTower`.
* Lemma H, heredity: every finite extension `E` of `F^h` in `Ω` is the henselization `K^h` of a finitely generated subfield `K ⊇ F` of corank `0` (`exists_henselizationIn_eq_of_corank_eq_zero`). The field `K` is `F` with a basis of `E` over `F^h` adjoined. It is algebraic over `F`, so it has the transcendence degree of `F`, and Abhyankar's inequality for `K` with the monotonicity of the rational rank and the residue transcendence degree gives `corank K = 0`. The field `E` is henselian, being algebraic over `F^h`, and contains `K`, so `K^h ⊆ E`; and `E = F^h(b) ⊆ K^h`.

So every finite extension of `F^h` is again such a henselization, and none of them has a proper finite immediate extension in `Ω`.

## Main results

* `isAlgebraic_of_mem_of_relfinrank_ne_zero`: the elements of a finite extension of `F^h` are algebraic over `F`.
* `exists_henselizationIn_eq_of_corank_eq_zero`: Lemma H, a finite extension of `F^h` is the henselization of a finitely generated field of corank `0` containing `F`.
* `mem_henselizationIn_of_corank_eq_zero`: Lemma A, `F^h` has no proper finite immediate extension in `Ω`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The elements of a finite extension `E` of `F^h` in `Ω` are algebraic over `F`. -/
theorem isAlgebraic_of_mem_of_relfinrank_ne_zero {F E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : henselizationIn F ≤ E) (hfin : (henselizationIn F).relfinrank E ≠ 0)
    {y : HahnSeries ℝ κ} (hy : y ∈ E) : IsAlgebraic F y := by
  set H := henselizationIn F
  set L := IntermediateField.extendScalars hE
  rw [IntermediateField.relfinrank_eq_finrank_of_le hE] at hfin
  have : FiniteDimensional H L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  have hyH : IsAlgebraic H y :=
    (isAlgebraic_algHom_iff L.val Subtype.val_injective).2
      (Algebra.IsAlgebraic.isAlgebraic (⟨y, hy⟩ : L))
  let _ : Algebra F H := (IntermediateField.inclusion (le_henselizationIn F)).toAlgebra
  have : IsScalarTower F H (HahnSeries ℝ κ) := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F H := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F H (HahnSeries ℝ κ))
      Subtype.val_injective).1 (isAlgebraic_of_mem_henselizationIn z.2)⟩
  exact hyH.restrictScalars F

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Lemma H**, heredity: let `F` be a finitely generated subfield of `Ω` of corank `0`, and `E ⊇ F^h` finite over `F^h`. Then `E = K^h` for a finitely generated subfield `K ⊇ F` of corank `0`: `K` is `F` with a basis of `E` over `F^h` adjoined. -/
theorem exists_henselizationIn_eq_of_corank_eq_zero {F E : IntermediateField k (HahnSeries ℝ κ)}
    (hF : F.FG) (h0 : corank F = 0) (hE : henselizationIn F ≤ E)
    (hfin : (henselizationIn F).relfinrank E ≠ 0) :
    ∃ K : IntermediateField k (HahnSeries ℝ κ), F ≤ K ∧ K.FG ∧ corank K = 0 ∧
      henselizationIn K = E := by
  set H := henselizationIn F
  set L := IntermediateField.extendScalars hE
  have hfin' := hfin
  rw [IntermediateField.relfinrank_eq_finrank_of_le hE] at hfin'
  have : FiniteDimensional H L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin')
  have : Module.Free H L := Module.Free.of_divisionRing H L
  set b := Module.finBasis H L
  set K := F ⊔ IntermediateField.adjoin k (Set.range fun i => ((b i : L) : HahnSeries ℝ κ))
  have hFK : F ≤ K := le_sup_left
  have hbK (i) : ((b i : L) : HahnSeries ℝ κ) ∈ K :=
    le_sup_right (α := IntermediateField k (HahnSeries ℝ κ))
      (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hKE : K ≤ E := sup_le ((le_henselizationIn F).trans hE)
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2))
  have hKfg : K.FG := by
    obtain ⟨t, ht⟩ := hF
    refine IntermediateField.fg_sup ⟨t, ht⟩ ?_
    classical
    refine ⟨Finset.univ.image fun i => ((b i : L) : HahnSeries ℝ κ), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨K, hFK, hKfg, ?_, le_antisymm ?_ ?_⟩
  · -- `K` is algebraic over `F`, so `trdeg K = trdeg F = rr(F) + s(F) ≤ rr(K) + s(K) ≤ trdeg K`.
    obtain ⟨hrK, hsK, hle⟩ := ratRank_add_residueTrdeg_le hKfg
    have htr : Algebra.trdeg k K = Algebra.trdeg k F := trdeg_eq_of_isAlgebraic hFK
      fun y hy => isAlgebraic_of_mem_of_relfinrank_ne_zero hE hfin (hKE hy)
    have hr : (ratRank F).toNat ≤ (ratRank K).toNat :=
      Cardinal.toNat_le_toNat (ratRank_mono hFK) hrK
    have hs : (Charts.residueTrdeg F).toNat ≤ (Charts.residueTrdeg K).toNat :=
      Cardinal.toNat_le_toNat (residueTrdeg_mono hFK) hsK
    have ht : (Algebra.trdeg k K).toNat = (ratRank F).toNat + (Charts.residueTrdeg F).toNat := by
      rw [htr, trdeg_eq_of_corank_eq_zero hF h0, Cardinal.toNat_natCast]
    rw [corank, ht]
    omega
  · exact henselizationIn_le_of_isHenselianIn
      (isHenselianIn_of_isAlgebraic (isHenselianIn_henselizationIn F) hE fun y hy =>
        (isAlgebraic_algHom_iff L.val Subtype.val_injective).2
          (Algebra.IsAlgebraic.isAlgebraic (⟨y, hy⟩ : L))) hKE
  · intro y hy
    have hHK : H ≤ henselizationIn K := henselizationIn_mono hFK
    have h := congrArg (fun z : L => (z : HahnSeries ℝ κ)) (b.sum_repr ⟨y, hy⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    rw [← h]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact (henselizationIn K).mul_mem (hHK (b.repr ⟨y, hy⟩ i).2)
      (le_henselizationIn K (hbK i))

/-- **Lemma A**: let `k` be perfect, `K` a finitely generated subfield of `Ω` of corank `0`, and `a ∈ Ω` algebraic over `K^h` with `K^h(a)` immediate over `K^h`: its value group and residue field are those of `K^h`. Then `a ∈ K^h`. This is `mem_henselizationIn_gaussTower` for a normal form of `K`, since `K^h` is the henselization of `κ₀(x₁, …, x_r)` (Corollary 13.4.4). -/
theorem mem_henselizationIn_of_corank_eq_zero [PerfectField k]
    {K : IntermediateField k (HahnSeries ℝ κ)} (hK : K.FG) (h0 : corank K = 0)
    {a : HahnSeries ℝ κ} (halg : IsAlgebraic (henselizationIn K) a)
    (hval : valueGroup ((IntermediateField.adjoin (henselizationIn K) {a}).restrictScalars k) ≤
      valueGroup (henselizationIn K))
    (hres : residueField ((IntermediateField.adjoin (henselizationIn K) {a}).restrictScalars k) ≤
      residueField (henselizationIn K)) :
    a ∈ henselizationIn K := by
  obtain ⟨κ₀, x, h⟩ := exists_isNormalForm hK h0
  have he := h.henselizationIn_gaussTower_eq hK h0
  rw [← he] at halg hval hres ⊢
  exact mem_henselizationIn_gaussTower h.absVal_eq_one h.linearIndependent halg hval hres

end Singularity.Monomialization
