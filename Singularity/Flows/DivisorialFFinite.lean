/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.SmallDim
import Singularity.Monomialization.Main.FFiniteCurve

/-!
# Divisorial valuations over an F-finite field

This file proves Proposition 18.4.5 of Volume 10 in the form of the book. Let `k` be an F-finite field of characteristic `p`, `K / k` a function field of transcendence degree `n ≥ 1`, and `v : K → ℝ≥0` a nontrivial valuation, trivial on `k`, whose residue field has transcendence degree `s(v) = n - 1` over `k`. Then `v` is discrete, and it is absolutely thick (`Singularity.Monomialization.Divisorial.isAbsolutelyThick_of_residueTrdeg_add_one_eq`).

`Singularity/Flows/Divisorial.lean` proves the proposition for a subfield of the big field `Ω` over a perfect field. The first part of this file takes `v` real valued, as there. The book allows any value group and gets the rank from Abhyankar's inequality, Theorem 4.3.2; the last section does the same (`Singularity.Monomialization.Divisorial.discrete_rankOne_thick_of_residueTrdeg_add_one_eq`). That `v` is trivial on `k` is stated as `[Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]`, the constants lie in the valuation ring, as for `Singularity.frobeniusDefect`; it makes the residue field a `k`-algebra.

## The proof

The book reads the completion off Cohen's structure theorem. The proof here reduces to Proposition 17.6.2(b), the case `n = 1` (`Singularity.Monomialization.Curve.isAbsolutelyThick_of_trdeg_eq_one`). Choose `y_1, ..., y_{n-1}` in the valuation ring whose residues are algebraically independent over `k`, and let `E = k(y_1, ..., y_{n-1})`.

* A nonzero polynomial `f` over `k` has `|f(y)| = 1`, since `f(y)` lies in the valuation ring and its residue `f(ȳ)` is not `0` (`Singularity.Monomialization.Divisorial.valuation_aeval_eq_one`). So `y` is algebraically independent over `k`, and `v` is trivial on `E`.
* `E` is finitely generated over `k`, hence F-finite, and `K` is a function field over `E`.
* `trdeg_k E ≥ n - 1`, and `trdeg_E K ≥ 1` since an element with `|t| < 1` is transcendental over `E`. The two add up to `n`, so `trdeg_E K = 1`.

So `v` is a nontrivial valuation of the function field `K / E` of transcendence degree `1`, trivial on the F-finite field `E`. It is discrete by the fundamental inequality over `E(t)` (`Singularity.Monomialization.Curve.exists_uniformizer`), and absolutely thick by Proposition 17.6.2(b). Absolute thickness asks that every derivation of `K` be bounded, so it does not depend on the base field.

For a valuation with any value group `Γ`, Abhyankar's inequality `rat.rank Γ + s(v) ≤ n` (`Singularity.abhyankar_inequality`) and `rat.rank Γ ≥ 1` give `rat.rank Γ = 1`, and `v` is an Abhyankar valuation. Then `Γ` is finitely generated and torsion free (`Singularity.IsAbhyankarValuation.exists_basis_valueGroup`), so `Γ ≅ ℤ`. The values of `v` are the powers of one value `|π| < 1`, and `x ↦ 2^{-n}` for `|x| = |π|^n` is an equivalent valuation with values in `ℝ≥0`. It has the same valuation ring, so it satisfies the hypotheses of the real valued case and is absolutely thick.

## Main results

* `Singularity.Monomialization.Divisorial.valuation_aeval_eq_one`: lifts of algebraically independent residues have `|f(y)| = 1` for every nonzero polynomial `f`.
* `Singularity.Monomialization.Divisorial.exists_trdeg_eq_one`: the reduction, a subfield `E ⊇ k` with `v` trivial on `E`, `E` F-finite and `trdeg_E K = 1`.
* `Singularity.Monomialization.Divisorial.exists_uniformizer_of_residueTrdeg_add_one_eq`: Proposition 18.4.5, `v` is discrete.
* `Singularity.Monomialization.Divisorial.isAbsolutelyThick_of_residueTrdeg_add_one_eq`: Proposition 18.4.5, `v` is absolutely thick.
* `Singularity.Monomialization.Divisorial.ratRank_eq_one_and_isAbhyankarValuation`: for any value group, the rational rank is `1` and the valuation is Abhyankar.
* `Singularity.Monomialization.Divisorial.nonempty_valueGroup_addEquiv_int`: the value group is `ℤ`.
* `Singularity.Monomialization.Divisorial.exists_zpow_of_residueTrdeg_add_one_eq`: for any value group, `v` is discrete.
* `Singularity.Monomialization.Divisorial.exists_isEquiv_nnreal_of_residueTrdeg_add_one_eq`: for any value group, `v` is equivalent to a valuation with values in `ℝ≥0`.
* `Singularity.Monomialization.Divisorial.isAbsolutelyThick_of_isEquiv`: for any value group, every real valuation equivalent to `v` is absolutely thick.
* `Singularity.Monomialization.Divisorial.discrete_rankOne_thick_of_residueTrdeg_add_one_eq`: Proposition 18.4.5 for any value group.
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

section RealValued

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

end RealValued

section AnyValueGroup

open TensorProduct

/-! ### Any value group

The book allows a valuation `v` with any value group. Abhyankar's inequality (Theorem 4.3.2) and
`rr(v) ≥ 1` give `rr(v) = 1`, so `v` is an Abhyankar valuation, and the case of equality gives
`Γ_v ≅ ℤ`. So `v` is discrete of rank one: it is equivalent to a valuation with values in `ℝ≥0`,
and each such valuation is absolutely thick by the real valued case above. -/

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Proposition 18.4.5**, the rational rank. Let `K / k` be a function field and `V ≠ K` a valuation
ring of `K` containing `k`, with `s(V) + 1 = trdeg_k K`. Then `rr(V) = 1` and `V` is an Abhyankar
valuation: `rr(V) + s(V) = trdeg_k K`. This is Abhyankar's inequality (Theorem 4.3.2) and
`rr(V) ≥ 1`. -/
theorem ratRank_eq_one_and_isAbhyankarValuation (hK : IsFunctionField k K) {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K] (hV : V ≠ ⊤)
    (hs : (Algebra.trdeg k (ResidueField V)).toNat + 1 = (Algebra.trdeg k K).toNat) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = 1 ∧ Singularity.IsAbhyankarValuation k V := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
    by_contra! h
    exact hV (top_unique fun x _ => h x)
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 fun h => hx (h ▸ V.zero_mem)
  have hx1 : V.valuation x ≠ 1 := fun h => hx ((V.valuation_le_one_iff x).1 h.le)
  have hr0 := rank_valueGroup_ne_zero_of_valuation hx0 hx1
  have hle := abhyankar_inequality (k := k) V
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have hfin := trdeg_lt_aleph0 k K
  obtain ⟨r, hr⟩ := lt_aleph0.1 ((le_self_add.trans hle).trans_lt hfin)
  obtain ⟨s, hs'⟩ := lt_aleph0.1 ((le_add_self.trans hle).trans_lt hfin)
  obtain ⟨t, ht⟩ := lt_aleph0.1 hfin
  rw [hs', ht, toNat_natCast, toNat_natCast] at hs
  rw [hr] at hr0
  rw [hr, hs', ht] at hle
  have hr0 : r ≠ 0 := by exact_mod_cast hr0
  have hle : r + s ≤ t := by exact_mod_cast hle
  have hr1 : r = 1 := by omega
  refine ⟨by rw [hr, hr1, Nat.cast_one], ?_⟩
  rw [Singularity.IsAbhyankarValuation, hr, hs', ht]
  norm_cast
  omega

/-- **Proposition 18.4.5**, the value group. Under the hypotheses of
`ratRank_eq_one_and_isAbhyankarValuation`, the value group of `V` is isomorphic to `ℤ`, by the case
of equality of Abhyankar's inequality (Theorem 4.3.2). -/
theorem nonempty_valueGroup_addEquiv_int (hK : IsFunctionField k K) {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K] (hV : V ≠ ⊤)
    (hs : (Algebra.trdeg k (ResidueField V)).toNat + 1 = (Algebra.trdeg k K).toNat) :
    Nonempty (Additive V.ValueGroupˣ ≃+ ℤ) := by
  obtain ⟨hr, hA⟩ := ratRank_eq_one_and_isAbhyankarValuation hK hV hs
  obtain ⟨b⟩ := hA.exists_basis_valueGroup hK (r := 1) (by rw [hr, Nat.cast_one])
  exact ⟨(b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a nontrivial valuation of a field is not the whole field. -/
theorem valuationSubring_ne_top (v : Valuation K Γ₀) [v.IsNontrivial] : v.valuationSubring ≠ ⊤ := by
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  intro h
  have hmem : t⁻¹ ∈ v.valuationSubring := h ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ht0))] at hmem
  exact not_le.2 ht1 hmem

/-- A valuation whose values are the integer powers of one value `0 < |π| < 1` is equivalent to a
valuation with values in `ℝ≥0`: send `|π|^n` to `2^{-n}`. So it has rank one. -/
theorem exists_isEquiv_nnreal_of_zpow (v : Valuation K Γ₀) {π : K} (hπ0 : 0 < v π)
    (hπ1 : v π < 1) (hgen : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n) :
    ∃ w : Valuation K ℝ≥0, w.IsEquiv v := by
  classical
  choose! n hn using hgen
  have h2 : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have h2' : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have hinj := (zpow_right_strictAnti₀ hπ0 hπ1).injective
  let f : K → ℝ≥0 := fun x => if x = 0 then 0 else (2⁻¹ : ℝ≥0) ^ n x
  have hf0 : f 0 = 0 := by simp [f]
  have hf : ∀ x, x ≠ 0 → f x = (2⁻¹ : ℝ≥0) ^ n x := fun x hx => by simp [f, hx]
  have key : ∀ x y : K, f x ≤ f y ↔ v x ≤ v y := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · rw [hy, map_zero, hf x hx, hf0]
      exact iff_of_false (not_le.2 (zpow_pos h2 _))
        (not_le.2 (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hx)))
    rw [hf x hx, hf y hy, hn x hx, hn y hy, zpow_le_zpow_iff_right_of_lt_one₀ h2 h2',
      zpow_le_zpow_iff_right_of_lt_one₀ hπ0 hπ1]
  have hmul : ∀ x y : K, f (x * y) = f x * f y := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hn' : n (x * y) = n x + n y := hinj (by
      change v π ^ n (x * y) = v π ^ (n x + n y)
      rw [← hn _ hxy, map_mul, hn x hx, hn y hy, zpow_add₀ hπ0.ne'])
    rw [hf _ hxy, hf x hx, hf y hy, hn', zpow_add₀ h2.ne']
  let w : Valuation K ℝ≥0 :=
    { toFun := f
      map_zero' := hf0
      map_one' := by
        have h1 : n 1 = 0 := hinj (by
          change v π ^ n 1 = v π ^ (0 : ℤ)
          rw [← hn 1 one_ne_zero, map_one, zpow_zero])
        rw [hf 1 one_ne_zero, h1, zpow_zero]
      map_mul' := hmul
      map_add_le_max' := fun x y => by
        rcases le_total (v x) (v y) with h | h
        · exact ((key _ _).2 ((v.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
        · exact ((key _ _).2 ((v.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _) }
  exact ⟨w, key⟩

variable (v : Valuation K Γ₀) [v.IsNontrivial] [Algebra k v.valuationSubring]
  [IsScalarTower k v.valuationSubring K]

/-- **Proposition 18.4.5**, the discreteness, for any value group. Let `K / k` be a function field and
`v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) + 1 = trdeg_k K`. Then `v` is discrete:
its values are the powers of `|π|` for some `0 < |π| < 1`. The field `k` need not be F-finite. -/
theorem exists_zpow_of_residueTrdeg_add_one_eq (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    ∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n := by
  obtain ⟨e⟩ := nonempty_valueGroup_addEquiv_int hK (valuationSubring_ne_top v) hs
  set g : v.valuationSubring.ValueGroupˣ := Additive.toMul (e.symm 1)
  obtain ⟨π, hπ⟩ := v.valuationSubring.valuation_surjective (g : v.valuationSubring.ValueGroup)
  have hpow : ∀ m : ℤ, (Additive.toMul (e.symm m) : v.valuationSubring.ValueGroupˣ) = g ^ m := by
    intro m
    rw [← toMul_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  have hgen : ∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = v π ^ m := by
    intro x hx
    have hx0 : v.valuationSubring.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    refine ⟨e (Additive.ofMul (Units.mk0 _ hx0)), ?_⟩
    rw [← map_zpow₀, Valuation.IsEquiv.val_eq v.isEquiv_valuation_valuationSubring, map_zpow₀,
      hπ, ← Units.val_zpow_eq_zpow_val, ← hpow, AddEquiv.symm_apply_apply, toMul_ofMul,
      Units.val_mk0]
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact g.ne_zero (by rw [← hπ, map_zero])
  have hvπ0 : v π ≠ 0 := (Valuation.ne_zero_iff v).2 hπ0
  have hπ1 : v π ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := hgen t ht0
    rw [h1, one_zpow] at hm
    exact ht1.ne hm
  rcases lt_or_gt_of_ne hπ1 with h | h
  · exact ⟨π, zero_lt_iff.2 hvπ0, h, hgen⟩
  · refine ⟨π⁻¹, by rw [map_inv₀]; exact inv_pos.2 (zero_lt_iff.2 hvπ0),
      by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := hgen x hx
    exact ⟨-m, by rw [hm, map_inv₀, inv_zpow', neg_neg]⟩

/-- **Proposition 18.4.5**, the rank, for any value group. Under the hypotheses of
`exists_zpow_of_residueTrdeg_add_one_eq`, `v` has rank one: it is equivalent to a valuation with
values in `ℝ≥0`. -/
theorem exists_isEquiv_nnreal_of_residueTrdeg_add_one_eq (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    ∃ w : Valuation K ℝ≥0, w.IsEquiv v := by
  obtain ⟨π, h0, h1, hgen⟩ := exists_zpow_of_residueTrdeg_add_one_eq v hK hs
  exact exists_isEquiv_nnreal_of_zpow v h0 h1 hgen

/-- A valuation with values in `ℝ≥0` whose valuation ring is `V` is absolutely thick, if `k` is
F-finite, `K / k` is a function field, `V ≠ K` contains `k` and `s(V) + 1 = trdeg_k K`. This is the
real valued case of Proposition 18.4.5. -/
theorem isAbsolutelyThick_of_valuationSubring_eq {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
    (hk : IsFFiniteField k p) (hK : IsFunctionField k K) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hV : V ≠ ⊤)
    (hs : (Algebra.trdeg k (ResidueField V)).toNat + 1 = (Algebra.trdeg k K).toNat)
    (w : Valuation K ℝ≥0) (hw : w.valuationSubring = V) : IsAbsolutelyThick w := by
  subst hw
  have : w.IsNontrivial := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ w.valuationSubring := by
      by_contra! h
      exact hV (top_unique fun x _ => h x)
    rw [Valuation.mem_valuationSubring_iff, not_le] at hx
    exact ⟨⟨x, (zero_lt_one.trans hx).ne', hx.ne'⟩⟩
  exact isAbsolutelyThick_of_residueTrdeg_add_one_eq w hk hK hs

/-- **Proposition 18.4.5**, the thickness, for any value group. Let `k` be an F-finite field, `K / k`
a function field and `v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) + 1 = trdeg_k K`.
Then every valuation `w : K → ℝ≥0` equivalent to `v` is absolutely thick. -/
theorem isAbsolutelyThick_of_isEquiv {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
    (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat)
    {w : Valuation K ℝ≥0} (hw : w.IsEquiv v) : IsAbsolutelyThick w :=
  isAbsolutelyThick_of_valuationSubring_eq hk hK (valuationSubring_ne_top v) hs w
    ((Valuation.isEquiv_iff_valuationSubring w v).1 hw)

/-- **Proposition 18.4.5 for any value group.** Let `k` be an F-finite field, `K / k` a function
field and `v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) + 1 = trdeg_k K`. Then `v`
is discrete of rank one, and it is thick: its values are the powers of `|π|` for some
`0 < |π| < 1`, and `v` is equivalent to an absolutely thick valuation `w : K → ℝ≥0`. -/
theorem discrete_rankOne_thick_of_residueTrdeg_add_one_eq {p : ℕ} [Fact p.Prime] [CharP k p]
    [CharP K p] (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (hs : (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat + 1 =
      (Algebra.trdeg k K).toNat) :
    (∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n) ∧
      ∃ w : Valuation K ℝ≥0, w.IsEquiv v ∧ IsAbsolutelyThick w := by
  obtain ⟨w, hw⟩ := exists_isEquiv_nnreal_of_residueTrdeg_add_one_eq v hK hs
  exact ⟨exists_zpow_of_residueTrdeg_add_one_eq v hK hs, w, hw,
    isAbsolutelyThick_of_isEquiv v hk hK hs hw⟩

end AnyValueGroup

end Singularity.Monomialization.Divisorial
