/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.FFiniteCurve

/-!
# Divisorial valuations over an F-finite field

This file proves Proposition 18.4.5 of Volume 10 in the form of the book. Let `k` be an F-finite field of characteristic `p`, `K / k` a function field of transcendence degree `n ≥ 1`, and `v : K → ℝ≥0` a nontrivial valuation, trivial on `k`, whose residue field has transcendence degree `s(v) = n - 1` over `k`. Then `v` is discrete, and it is absolutely thick (`Singularity.Monomialization.Divisorial.isAbsolutelyThick_of_residueTrdeg_add_one_eq`).

`Singularity/Flows/Divisorial.lean` proves the proposition for a subfield of the big field `Ω` over a perfect field. As there, the valuation is real valued, so it has rank one; the book also allows a general value group and gets the rank from Abhyankar's inequality. That `v` is trivial on `k` is stated as `[Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]`, the constants lie in the valuation ring, as for `Singularity.frobeniusDefect`; it makes the residue field a `k`-algebra.

## The proof

The book reads the completion off Cohen's structure theorem. The proof here reduces to Proposition 17.6.2(b), the case `n = 1` (`Singularity.Monomialization.Curve.isAbsolutelyThick_of_trdeg_eq_one`). Choose `y_1, ..., y_{n-1}` in the valuation ring whose residues are algebraically independent over `k`, and let `E = k(y_1, ..., y_{n-1})`.

* A nonzero polynomial `f` over `k` has `|f(y)| = 1`, since `f(y)` lies in the valuation ring and its residue `f(ȳ)` is not `0` (`Singularity.Monomialization.Divisorial.valuation_aeval_eq_one`). So `y` is algebraically independent over `k`, and `v` is trivial on `E`.
* `E` is finitely generated over `k`, hence F-finite, and `K` is a function field over `E`.
* `trdeg_k E ≥ n - 1`, and `trdeg_E K ≥ 1` since an element with `|t| < 1` is transcendental over `E`. The two add up to `n`, so `trdeg_E K = 1`.

So `v` is a nontrivial valuation of the function field `K / E` of transcendence degree `1`, trivial on the F-finite field `E`. It is discrete by the fundamental inequality over `E(t)` (`Singularity.Monomialization.Curve.exists_uniformizer`), and absolutely thick by Proposition 17.6.2(b). Absolute thickness asks that every derivation of `K` be bounded, so it does not depend on the base field.

## Main results

* `Singularity.Monomialization.Divisorial.valuation_aeval_eq_one`: lifts of algebraically independent residues have `|f(y)| = 1` for every nonzero polynomial `f`.
* `Singularity.Monomialization.Divisorial.exists_trdeg_eq_one`: the reduction, a subfield `E ⊇ k` with `v` trivial on `E`, `E` F-finite and `trdeg_E K = 1`.
* `Singularity.Monomialization.Divisorial.exists_uniformizer_of_residueTrdeg_add_one_eq`: Proposition 18.4.5, `v` is discrete.
* `Singularity.Monomialization.Divisorial.isAbsolutelyThick_of_residueTrdeg_add_one_eq`: Proposition 18.4.5, `v` is absolutely thick.
-/

universe u

open NNReal IsLocalRing Cardinal

namespace Singularity.Monomialization.Divisorial

open Curve

section Residue

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]

/-- Let `y` be elements of the valuation ring whose residues are algebraically independent over `k`. Then `|f(y)| = 1` for every nonzero polynomial `f` over `k`: `f(y)` lies in the valuation ring, and its residue `f(ȳ)` is not `0`. -/
theorem valuation_aeval_eq_one {ι : Type*} {y : ι → v.valuationSubring}
    (hy : AlgebraicIndependent k fun i => residue v.valuationSubring (y i))
    {f : MvPolynomial ι k} (hf : f ≠ 0) : v (MvPolynomial.aeval (fun i => (y i : K)) f) = 1 := by
  have ha : ((MvPolynomial.aeval y f : v.valuationSubring) : K) =
      MvPolynomial.aeval (fun i => (y i : K)) f :=
    MvPolynomial.comp_aeval_apply (f := y) (IsScalarTower.toAlgHom k v.valuationSubring K) f
  have hres : residue v.valuationSubring (MvPolynomial.aeval y f) =
      MvPolynomial.aeval (fun i => residue v.valuationSubring (y i)) f :=
    MvPolynomial.comp_aeval_apply (f := y)
      (IsScalarTower.toAlgHom k v.valuationSubring (ResidueField v.valuationSubring)) f
  have hne : residue v.valuationSubring (MvPolynomial.aeval y f) ≠ 0 := fun h0 =>
    hf (algebraicIndependent_iff.1 hy f (by rw [← hres]; exact h0))
  rw [← ha]
  refine le_antisymm ((v.mem_valuationSubring_iff _).1 (MvPolynomial.aeval y f).2)
    (not_lt.1 fun hlt => hne ?_)
  exact (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 hlt)

/-- Lifts of algebraically independent residues are algebraically independent. -/
theorem algebraicIndependent_of_residue {ι : Type*} {y : ι → v.valuationSubring}
    (hy : AlgebraicIndependent k fun i => residue v.valuationSubring (y i)) :
    AlgebraicIndependent k fun i => (y i : K) :=
  algebraicIndependent_iff.2 fun f hf => by
    by_contra h
    have h1 := valuation_aeval_eq_one v hy h
    rw [hf, map_zero] at h1
    exact zero_ne_one h1

/-- `v` is trivial on the field `k(y)` generated by lifts `y` of algebraically independent residues. -/
theorem isTrivialOn_adjoin {ι : Type*} {y : ι → v.valuationSubring}
    (hy : AlgebraicIndependent k fun i => residue v.valuationSubring (y i)) :
    v.IsTrivialOn (IntermediateField.adjoin k (Set.range fun i => (y i : K))) := by
  refine ⟨fun c hc => ?_⟩
  have hc' : (c : K) ≠ 0 := by simpa using hc
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k _ _).1 c.2
  have hr : r ≠ 0 := fun h => hc' (by rw [hrs, h, map_zero, zero_div])
  have hs : s ≠ 0 := fun h => hc' (by rw [hrs, h, map_zero, div_zero])
  change v (c : K) = 1
  rw [hrs, map_div₀, valuation_aeval_eq_one v hy hr, valuation_aeval_eq_one v hy hs, div_one]

end Residue

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
  [CharP K p] (v : Valuation K ℝ≥0) [v.IsNontrivial]
  [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]

/-- The reduction of Proposition 18.4.5 to Proposition 17.6.2(b). If `s(v) + 1 = trdeg_k K`, there is a subfield `E ⊇ k` of `K` such that `v` is trivial on `E`, `E` is F-finite, `K` is a function field over `E` and `trdeg_E K = 1`. -/
theorem exists_trdeg_eq_one (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    ∃ (E : IntermediateField k K) (_ : v.IsTrivialOn E) (_ : CharP E p),
      IsFFiniteField E p ∧ IsFunctionField E K ∧ Algebra.trdeg E K = 1 := by
  classical
  obtain ⟨m, hm_def⟩ : ∃ m, (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat = m :=
    ⟨_, rfl⟩
  have hs' : m + 1 = (Algebra.trdeg k K).toNat := by rw [← hm_def]; exact hs
  -- `m` algebraically independent residues and their lifts `y`
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (ResidueField v.valuationSubring)
  have hm : (m : Cardinal) ≤ #b := by
    rw [hb.cardinalMk_eq_trdeg, ← hm_def]
    exact natCast_toNat_le _
  obtain ⟨e⟩ : Nonempty (Fin m ↪ b) := lift_mk_le'.1 (by simpa using hm)
  choose ℓ hℓ using fun z : ResidueField v.valuationSubring =>
    residue_surjective (R := v.valuationSubring) z
  set y : Fin m → v.valuationSubring := fun i => ℓ (e i)
  have hy : AlgebraicIndependent k fun i => residue v.valuationSubring (y i) := by
    simp only [y, hℓ]
    exact hb.1.comp _ e.injective
  have hyK := algebraicIndependent_of_residue v hy
  set E := IntermediateField.adjoin k (Set.range fun i => (y i : K))
  have hE := isTrivialOn_adjoin v hy
  have hpE : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have hEf : IsFFiniteField E p := pDegree_lt_top_iff.1 (by
    rw [pDegree_eq_trdeg_add hk]
    exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.2 hk⟩)
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have hKE : IsFunctionField E K := IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_comp k E K)
  refine ⟨E, hE, hpE, hEf, hKE, ?_⟩
  -- the transcendence degrees
  have hsum := trdeg_add_eq (R := k) (S := E) (A := K)
  have hlow : (m : Cardinal) ≤ Algebra.trdeg k E := by
    have h := (AlgebraicIndependent.of_comp E.val
      (x := fun i => (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : E)) hyK).lift_cardinalMk_le_trdeg
    simpa using h
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  have ht : Transcendental E t := Valuation.transcendental_of_ne_one E t ht0 ht1.ne
  have hone : (1 : Cardinal) ≤ Algebra.trdeg E K := by
    have h := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => t)).2 ht).lift_cardinalMk_le_trdeg
    simpa using h
  have hfin := trdeg_lt_aleph0 k K
  rw [← cast_toNat_of_lt_aleph0 hfin, ← hs'] at hsum
  have hlt : Algebra.trdeg k E + Algebra.trdeg E K < ℵ₀ := by
    rw [hsum]
    exact natCast_lt_aleph0
  obtain ⟨a, ha⟩ := lt_aleph0.1 (le_self_add.trans_lt hlt)
  obtain ⟨c, hc⟩ := lt_aleph0.1 (le_add_self.trans_lt hlt)
  rw [ha, hc] at hsum
  rw [ha] at hlow
  rw [hc] at hone ⊢
  norm_cast at hsum hlow hone ⊢
  omega

/-- **Proposition 18.4.5**, the discreteness. Let `k` be an F-finite field, `K / k` a function field and `v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) + 1 = trdeg_k K`. Then `v` is discrete: its values are the powers of `|π|` for some `0 < |π| < 1`. -/
theorem exists_uniformizer_of_residueTrdeg_add_one_eq (hk : IsFFiniteField k p)
    (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    ∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n := by
  obtain ⟨E, hE, -, -, hKE, htr⟩ := exists_trdeg_eq_one v hk hK hs
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  have hvt0 : 0 < v t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ht0)
  have : FiniteDimensional (IntermediateField.adjoin E {t}) K :=
    finiteDimensional_adjoin hKE htr (Valuation.transcendental_of_ne_one E t ht0 ht1.ne)
  exact exists_uniformizer v (E := IntermediateField.adjoin E {t}) hvt0 ht1
    fun c hc => exists_valuation_eq_zpow v ht0 ht1 c.2 (by simpa using hc)

/-- **Proposition 18.4.5**, the thickness. Let `k` be an F-finite field, `K / k` a function field and `v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) + 1 = trdeg_k K`. Then `v` is absolutely thick: every derivation of `K` is bounded. -/
theorem isAbsolutelyThick_of_residueTrdeg_add_one_eq (hk : IsFFiniteField k p)
    (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    IsAbsolutelyThick v := by
  obtain ⟨E, hE, hp, hEf, hKE, htr⟩ := exists_trdeg_eq_one v hk hK hs
  exact isAbsolutelyThick_of_trdeg_eq_one hEf hKE htr v

end Singularity.Monomialization.Divisorial
