/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ClassClosure
import Singularity.Valuation.Extension.RamificationResidueBound
import Singularity.Algebra.T6DimensionFormula
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T6CompleteCase

/-!
# The class of Target T7 under finite extensions and subfields of finite index

This file is part of the Lean work on Target T7 (milestone S14, issue #685). It proves the box B1 of Level 1 of the milestone: the class `C(n, k)` is closed under finite extensions and under subfields of finite index (Volume 9, Lemma 2.8.2 and Proposition 2.8.4 of the handbook, Section 11.2 of the textbook: Lemmas 11.2.1 to 11.2.4, Propositions 11.2.5, 11.2.6 and 11.2.9, part 2).

The file `Singularity/Valuation/T7ClassClosure.lean` proves the closure for the extensions `L/K` with `L ^ (p ^ e) ⊆ K`. This file treats a general finite extension and a general subfield of finite index.

## The class

Let `k` be a field. A pair `(K, V)` of a field `K` over `k` and a valuation subring `V` of `K` over `k` is in the class `C(n, k)` (`Singularity.IsInT7Class k n V`) if `K/k` is a function field of transcendence degree `n`, `V` has rank 1 and the residue field of `V` is `k`. Target T7 also asks that `k` is algebraically closed of characteristic `p`. The theorems below assume this where they need it.

## Main definitions

* `Singularity.IsInT7Class k n V`: the pair `(K, V)` is in the class `C(n, k)`.
* `Singularity.T7ClassGeneral.valueSubgroup K W`: the values of the nonzero elements of `K` in the value group of a valuation subring `W` of `L ⊇ K`.
* `Singularity.T7ClassGeneral.valueGroupEquiv K W`: the value group of `W ∩ K` is isomorphic to this subgroup.
* `Singularity.T7ClassGeneral.frobeniusField k L p e`: the field `L ^ q` of the `q`-th powers, `q = p ^ e`, as a field over a perfect field `k`.

## Main results

Let `L/K` be a finite extension, let `W` be a valuation subring of `L` and let `V = W ∩ K`.

* `Singularity.T7ClassGeneral.card_quotient_valueSubgroup_le_finrank`: the index bound `(Γ_L : Γ_K) ≤ [L : K]` (B1.2).
* `Singularity.T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional`: `V` and `W` have the same rational rank (B1.2).
* `Singularity.T7ClassGeneral.module_finite_valueGroup_comap_iff`: the value group of `V` is finitely generated if and only if the value group of `W` is finitely generated (B1.2).
* `Singularity.T7ClassGeneral.ringKrullDim_eq_one_of_finiteDimensional` and `Singularity.T7ClassGeneral.ringKrullDim_comap_eq_one_of_finiteDimensional`: `V` has rank 1 if and only if `W` has rank 1 (B1.1).
* `Singularity.T7ClassGeneral.surjective_algebraMap_residueField_of_finiteDimensional`: if `k` is algebraically closed and the residue field of `V` is `k`, then the residue field of `W` is `k` (B1.1).
* `Singularity.T7ClassGeneral.surjective_algebraMap_residueField_comap`: if the residue field of `W` is `k`, then the residue field of `V` is `k`, for each subfield `K` (B1.1).
* `Singularity.T7ClassGeneral.isFunctionField_of_isScalarTower`: a subfield of a function field that contains `k` is a function field.
* `Singularity.IsInT7Class.of_finiteDimensional`: **Proposition 11.2.6.** The class goes up to a finite extension.
* `Singularity.IsInT7Class.comap_of_finiteDimensional`: **Proposition 11.2.5, part 1.** The class goes down to a subfield of finite index.
* `Singularity.T7ClassGeneral.surjective_algebraMap_residueField_of_forall_mem` and `Singularity.T7ClassGeneral.ringKrullDim_eq_of_forall_mem`: **Proposition 11.2.5, part 4 (B1.3).** Let `R ⊆ V` be a local domain essentially of finite type over `k` with fraction field `K`. If the residue field of `V` is `k`, then the residue field of `R` is `k`, and `dim R = trdeg_k K`.
* `Singularity.IsInT7Class.frobenius`: **Proposition 11.2.9, part 2 (B1.4).** If `(L, W)` is in the class and `k` is perfect, then `(L ^ q, W ∩ L ^ q)` is in the class.
* `Singularity.T7ClassGeneral.valueSubgroup_frobeniusField`: the values of `L ^ q` are the `q`-th powers of the values of `L`, that is `Γ_{L ^ q} = q Γ_L`.

## The proof

The values of `K` form a subgroup `H` of the value group `Γ_L` of `W`, and `H` is isomorphic to the value group of `V`. The inequality `e f ≤ n` (`Singularity.card_quotient_mul_finrank_residueField_le_finrank`, with the residue field of `W` in place of the residue field of `V`) gives the index bound `e ≤ n`. Let `e` be the index. Then `γ ^ e ∈ H` for each `γ ∈ Γ_L`, and `γ ↦ γ ^ e` is injective, because an ordered group has no torsion. So each of `H` and `Γ_L` is isomorphic to a subgroup of the other one. This gives the rational rank and the finite generation.

A valuation ring has rank 1 if and only if its value group is archimedean and not trivial (`Singularity.T4RationalField.ringKrullDim_eq_one_of_mulArchimedean` and `Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`). A subgroup of an archimedean group is archimedean. If `H` is archimedean, then `Γ_L` is archimedean: compare `γ ^ e` and `δ ^ e` in `H`.

The residue field of `W` is finite over `k`, by the same inequality with `k` in place of the residue field of `V`. So it is `k`, if `k` is algebraically closed. The residue field of `V` embeds in the residue field of `W`, so it is `k` if the residue field of `W` is `k`.

For a local domain `R ⊆ V`, let `r ∈ R`. The residue of `r` in `V` is the residue of some `c ∈ k`, so `v(r - c) < 1`. Then `r - c` is not a unit of `R`, because the image of a unit of `R` is a unit of `V`. So the residue field of `R` is `k`. The dimension formula D1 (`Singularity.Algebra.ringKrullDim_add_trdeg_residueField`) gives `dim R = trdeg_k K`. This also shows that `R` is dominated by `V`: no hypothesis of domination is needed.

For the Frobenius map, `L ^ q` is a field between `k` and `L`, because `k` is perfect. Each `y ∈ L` has `y ^ q ∈ L ^ q`, so the results of `Singularity.T7ClassClosure` for `L ^ (p ^ e) ⊆ K` apply. The extension `L / L ^ q` is purely inseparable, so it is algebraic, and the transcendence degree does not change. The finiteness of `[L : L ^ q]` is not needed.

## What is not proved

* The `p`-rank `dim_{F_p} Γ / p Γ` (Lemma 11.2.3, parts 3 and 4) and the cells of Corollary 11.2.7 are not in this file.
* Part 3 of Proposition 11.2.9 (each step of the tower has `e_i = 1` or `e_i = p`) is not in this file.

## References

* The handbook, Volume 9, Section 2.8 (Lemma 2.8.2 and Proposition 2.8.4).
* The textbook, Section 11.2.
* The handbook, Volume 3, Corollary 2.1.3 (the inequality `e f ≤ n`) and Volume 9, Lemma 3.43.2 (the dimension formula).
-/

open IsLocalRing

universe u v

namespace Singularity

section Class

/-- **The class `C(n, k)` of Target T7** (Volume 9, Section 2.8 of the handbook, Definition 11.1.1 of the textbook). Let `V` be a valuation subring of a field `K` over `k`. The pair `(K, V)` is in the class if `K/k` is a function field of transcendence degree `n`, `V` has rank 1 and the residue field of `V` is `k`. The class of the handbook also asks that `k` is algebraically closed of characteristic `p`. The theorems that use the class assume this when they need it. -/
structure IsInT7Class (k : Type*) [Field k] (n : ℕ) {K : Type*} [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] : Prop where
  /-- The field `K` is finitely generated over `k`. -/
  isFunctionField : IsFunctionField k K
  /-- The transcendence degree of `K` over `k` is `n`. -/
  trdeg_eq : Algebra.trdeg k K = n
  /-- The valuation has rank 1. -/
  ringKrullDim_eq : ringKrullDim V = 1
  /-- The residue field is `k`. -/
  surjective_algebraMap_residueField : Function.Surjective (algebraMap k (ResidueField V))

end Class

namespace T7ClassGeneral

section ValueGroup

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)

/-- The map `Kˣ → Γ_W`, `c ↦ w(c)`, for a valuation subring `W` of `L ⊇ K`. -/
noncomputable def valueHom : Kˣ →* W.ValueGroupˣ :=
  Units.map (W.valuation.toMonoidWithZeroHom.toMonoidHom.comp (algebraMap K L).toMonoidHom)

/-- The map `valueHom` sends `c` to `w(c)`. -/
theorem coe_valueHom (c : Kˣ) :
    (valueHom K W c : W.ValueGroup) = W.valuation (algebraMap K L c) :=
  rfl

/-- **The values of `K`.** The subgroup of the value group of `W` of the values of the nonzero elements of `K`. -/
noncomputable def valueSubgroup : Subgroup W.ValueGroupˣ :=
  (valueHom K W).range

variable {K W} in
/-- A value `w(c)` with `c ∈ K` lies in `valueSubgroup K W`. -/
theorem mem_valueSubgroup_of_eq {u : W.ValueGroupˣ} {c : K}
    (h : (u : W.ValueGroup) = W.valuation (algebraMap K L c)) : u ∈ valueSubgroup K W := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at h
    exact u.ne_zero h
  exact ⟨Units.mk0 c hc, Units.ext h.symm⟩

/-- **The value group of `W ∩ K` is the group of the values of `K`.** The two groups are quotients of `Kˣ` by the same kernel, the units of `W ∩ K`. -/
noncomputable def valueGroupEquiv :
    (W.comap (algebraMap K L)).ValueGroupˣ ≃* valueSubgroup K W := by
  set W' := W.comap (algebraMap K L)
  let a : Kˣ →* W'.ValueGroupˣ := Units.map W'.valuation.toMonoidWithZeroHom.toMonoidHom
  have ha : Function.Surjective a := by
    intro γ
    obtain ⟨x, hx⟩ := W'.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hx, map_zero])
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hker : a.ker = (valueHom K W).ker := by
    ext x
    have e1 : a x = 1 ↔ W'.valuation (x : K) = 1 := Units.ext_iff
    have e2 : valueHom K W x = 1 ↔ W.valuation (algebraMap K L x) = 1 := Units.ext_iff
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, e1, e2]
    exact valuation_comap_eq_one_iff W (algebraMap K L) x
  exact ((QuotientGroup.quotientKerEquivOfSurjective a ha).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)).trans (QuotientGroup.quotientKerEquivRange _)

/-- **The index of the values of `K` is finite**, for a finite extension `L/K`. -/
theorem finite_quotient_valueSubgroup [FiniteDimensional K L] :
    Finite (W.ValueGroupˣ ⧸ valueSubgroup K W) :=
  finite_quotient_valueGroup_of_finiteDimensional W _ fun _ _ h => mem_valueSubgroup_of_eq h

/-- **The index bound `(Γ_L : Γ_K) ≤ [L : K]`** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.5, part 1, and Proposition 11.2.6, part 1, of the textbook, box B1.2). Let `L/K` be finite. The index of the values of `K` in the value group of `W` is at most `[L : K]`. This is the inequality `e f ≤ n` (`Singularity.card_quotient_mul_finrank_residueField_le_finrank`) with the residue field of `W` in place of the residue field of `K`, so that `f = 1`. -/
theorem card_quotient_valueSubgroup_le_finrank [FiniteDimensional K L] :
    Nat.card (W.ValueGroupˣ ⧸ valueSubgroup K W) ≤ Module.finrank K L := by
  have h := card_quotient_mul_finrank_residueField_le_finrank W (valueSubgroup K W)
    (fun _ _ h => mem_valueSubgroup_of_eq h) (F := ResidueField W)
    (fun c hc => ⟨residue W ⟨algebraMap K L c, hc⟩, rfl⟩)
  rwa [Module.finrank_self, mul_one] at h

/-- **A power of each value is a value of `K`.** Let `L/K` be finite, and let `e` be the index of the values of `K`. Then `e > 0` and `γ ^ e` is a value of `K` for each `γ` in the value group of `W`. -/
theorem exists_pow_mem_valueSubgroup [FiniteDimensional K L] :
    ∃ e : ℕ, 0 < e ∧ ∀ g : W.ValueGroupˣ, g ^ e ∈ valueSubgroup K W := by
  have := finite_quotient_valueSubgroup K W
  refine ⟨Nat.card (W.ValueGroupˣ ⧸ valueSubgroup K W), Nat.card_pos, fun g => ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

/-- **The value group of `W` embeds in the value group of `W ∩ K`**, for a finite extension `L/K`. The map is `γ ↦ γ ^ e`, followed by `valueGroupEquiv`. It is injective, because an ordered group has no torsion. -/
theorem exists_injective_valueGroup_of_finiteDimensional [FiniteDimensional K L] :
    ∃ ψ : W.ValueGroupˣ →* (W.comap (algebraMap K L)).ValueGroupˣ, Function.Injective ψ := by
  obtain ⟨e, he, hmem⟩ := exists_pow_mem_valueSubgroup K W
  let φ : W.ValueGroupˣ →* valueSubgroup K W := (powMonoidHom e).codRestrict _ hmem
  refine ⟨(valueGroupEquiv K W).symm.toMonoidHom.comp φ,
    (valueGroupEquiv K W).symm.injective.comp fun g h hgh => ?_⟩
  exact pow_left_injective he.ne' (congrArg Subtype.val hgh)

/-- **The rational rank of a subfield of finite index** (Volume 9, Lemma 2.8.2 of the handbook, Propositions 11.2.5 and 11.2.6 of the textbook, box B1.2). Let `L/K` be finite. Then `W ∩ K` and `W` have the same rational rank. Each value group embeds in the other one. -/
theorem rationalRank_comap_eq_of_finiteDimensional {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (W : ValuationSubring L) :
    rationalRank (W.comap (algebraMap K L)) = rationalRank W := by
  refine le_antisymm (rationalRank_comap_le _ W) ?_
  obtain ⟨ψ, hψ⟩ := exists_injective_valueGroup_of_finiteDimensional K W
  rw [rationalRank_eq_rank_int, rationalRank_eq_rank_int]
  exact LinearMap.rank_le_of_injective (MonoidHom.toAdditive ψ).toIntLinearMap hψ

/-- **A finitely generated value group passes both ways** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.5, part 2, and Proposition 11.2.6, part 2, of the textbook, box B1.2). Let `L/K` be finite. The value group of `W ∩ K` is finitely generated if and only if the value group of `W` is finitely generated. Each value group is a subgroup of the other one. -/
theorem module_finite_valueGroup_comap_iff [FiniteDimensional K L] :
    Module.Finite ℤ (Additive (W.comap (algebraMap K L)).ValueGroupˣ) ↔
      Module.Finite ℤ (Additive W.ValueGroupˣ) := by
  refine ⟨fun h => ?_, T7ClassClosure.module_finite_valueGroup_comap _ W⟩
  obtain ⟨ψ, hψ⟩ := exists_injective_valueGroup_of_finiteDimensional K W
  exact Module.Finite.of_injective (MonoidHom.toAdditive ψ).toIntLinearMap hψ

end ValueGroup

section RankOne

variable {K L : Type*} [Field K] [Field L]

/-- **A valuation ring of rank 1 has a value group that is not trivial.** Otherwise the ring is a field, of dimension 0. -/
theorem nontrivial_valueGroup_of_ringKrullDim_eq_one (V : ValuationSubring K)
    (hV : ringKrullDim V = 1) : Nontrivial V.ValueGroupˣ := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 := ringKrullDim_eq_zero_of_isField (isField_of_subsingleton_units_valueGroup V h)
  rw [hV] at h0
  exact one_ne_zero h0

/-- **An archimedean value group goes down to each subfield.** Let `f : K → L` be a map of fields and let `W` be a valuation subring of `L` of rank 1. Then the value group of `W ∩ K` is archimedean. Its values are values of `W` (`Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`). -/
theorem mulArchimedean_valueGroup_comap (W : ValuationSubring L) (f : K →+* L)
    (hW : ringKrullDim W = 1) : MulArchimedean (W.comap f).ValueGroupˣ := by
  set W' := W.comap f
  refine ⟨fun g h hh => ?_⟩
  obtain ⟨a, ha⟩ := W'.valuation_surjective (g : W'.ValueGroup)
  obtain ⟨b, hb⟩ := W'.valuation_surjective (h : W'.ValueGroup)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact Units.ne_zero _ ha.symm
  have hb1 : W'.valuation b⁻¹ < W'.valuation 1 := by
    rw [map_inv₀, hb, map_one, ← Units.val_inv_eq_inv_val, ← Units.val_one, Units.val_lt_val]
    exact inv_lt_one'.2 hh
  rw [T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl, map_one, map_one] at hb1
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one W hW hb1
    (b := f a⁻¹) ((map_ne_zero f).2 (inv_ne_zero ha0))
  rw [← map_pow, ← map_pow, ← T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl,
    map_pow, map_inv₀, map_inv₀, ha, hb, ← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val,
    ← Units.val_pow_eq_pow_val, Units.val_lt_val, inv_pow, inv_lt_inv_iff] at hn
  exact ⟨n, hn.le⟩

variable [Algebra K L]

/-- **An archimedean value group goes up to a finite extension.** Let `L/K` be finite, and let `W ∩ K` have rank 1. Then the value group of `W` is archimedean. Let `e` be the index of the values of `K`. For `γ` and `δ > 1` in the value group of `W`, the elements `γ ^ e` and `δ ^ e` are values of `K`. So `γ ^ e ≤ δ ^ (e n)` for some `n`, and then `γ ≤ δ ^ n`. -/
theorem mulArchimedean_valueGroup_of_finiteDimensional [FiniteDimensional K L]
    (W : ValuationSubring L) (hV : ringKrullDim (W.comap (algebraMap K L)) = 1) :
    MulArchimedean W.ValueGroupˣ := by
  set W' := W.comap (algebraMap K L)
  obtain ⟨e, he, hmem⟩ := exists_pow_mem_valueSubgroup K W
  refine ⟨fun g h hh => ?_⟩
  obtain ⟨a, ha⟩ := hmem g
  obtain ⟨b, hb⟩ := hmem h
  have hav : W.valuation (algebraMap K L (a : K)) = ((g ^ e : W.ValueGroupˣ) : W.ValueGroup) :=
    congrArg Units.val ha
  have hbv : W.valuation (algebraMap K L (b : K)) = ((h ^ e : W.ValueGroupˣ) : W.ValueGroup) :=
    congrArg Units.val hb
  have hb1 : W'.valuation (b : K)⁻¹ < W'.valuation 1 := by
    rw [T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl, map_inv₀, map_inv₀, hbv,
      map_one, map_one, ← Units.val_inv_eq_inv_val, ← Units.val_one, Units.val_lt_val]
    exact inv_lt_one'.2 (one_lt_pow' hh he.ne')
  rw [map_one] at hb1
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one W' hV hb1
    (b := (a : K)⁻¹) (inv_ne_zero a.ne_zero)
  rw [← map_pow, T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl] at hn
  simp only [map_pow, map_inv₀, hav, hbv] at hn
  rw [← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val, ← Units.val_pow_eq_pow_val,
    Units.val_lt_val, inv_pow, inv_lt_inv_iff, ← pow_mul, mul_comm, pow_mul] at hn
  exact ⟨n, (pow_le_pow_iff_left he.ne').1 hn.le⟩

/-- **The rank 1 goes up to a finite extension** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.6, part 1, of the textbook, box B1.1). Let `L/K` be finite. If `W ∩ K` has rank 1, then `W` has rank 1. Its value group is archimedean (`mulArchimedean_valueGroup_of_finiteDimensional`), and it contains the value group of `W ∩ K`, which is not trivial. -/
theorem ringKrullDim_eq_one_of_finiteDimensional [FiniteDimensional K L] (W : ValuationSubring L)
    (hV : ringKrullDim (W.comap (algebraMap K L)) = 1) : ringKrullDim W = 1 := by
  have := mulArchimedean_valueGroup_of_finiteDimensional W hV
  have := nontrivial_valueGroup_of_ringKrullDim_eq_one _ hV
  obtain ⟨ψ, hψ⟩ := T7ClassClosure.exists_injective_valueGroup_comap (algebraMap K L) W
  have : Nontrivial W.ValueGroupˣ := hψ.nontrivial
  exact T4RationalField.ringKrullDim_eq_one_of_mulArchimedean W

/-- **The rank 1 goes down to a subfield of finite index** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.5, part 1, of the textbook, box B1.1). Let `L/K` be finite. If `W` has rank 1, then `W ∩ K` has rank 1. Its value group is archimedean (`mulArchimedean_valueGroup_comap`), and the value group of `W` embeds in it (`exists_injective_valueGroup_of_finiteDimensional`), so it is not trivial. -/
theorem ringKrullDim_comap_eq_one_of_finiteDimensional [FiniteDimensional K L]
    (W : ValuationSubring L) (hW : ringKrullDim W = 1) :
    ringKrullDim (W.comap (algebraMap K L)) = 1 := by
  have := mulArchimedean_valueGroup_comap W (algebraMap K L) hW
  have := nontrivial_valueGroup_of_ringKrullDim_eq_one W hW
  obtain ⟨ψ, hψ⟩ := exists_injective_valueGroup_of_finiteDimensional K W
  have : Nontrivial (W.comap (algebraMap K L)).ValueGroupˣ := hψ.nontrivial
  exact T4RationalField.ringKrullDim_eq_one_of_mulArchimedean _

end RankOne

section Residue

variable {k : Type*} [Field k]

/-- The residue of `y` is the residue of `c ∈ k` if and only if `w(y - c) < 1`. -/
theorem residue_eq_algebraMap_iff {L : Type*} [Field L] [Algebra k L] (W : ValuationSubring L)
    [Algebra k W] [IsScalarTower k W L] (y : W) (c : k) :
    residue W y = algebraMap k (ResidueField W) c ↔ W.valuation ((y : L) - algebraMap k L c) < 1 := by
  rw [IsScalarTower.algebraMap_apply k W (ResidueField W), ResidueField.algebraMap_eq,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
  have hc : ((algebraMap k W c : W) : L) = algebraMap k L c :=
    (IsScalarTower.algebraMap_apply k W L c).symm
  have hsub : ((y - algebraMap k W c : W) : L) = (y : L) - algebraMap k L c := by
    rw [← hc]
    rfl
  rw [hsub]

variable {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] (W : ValuationSubring L) [Algebra k W] [IsScalarTower k W L]
  [Algebra k (W.comap (algebraMap K L))] [IsScalarTower k (W.comap (algebraMap K L)) K]

/-- **The residue field `k` goes down to each subfield** (Volume 9, Lemma 2.8.2 of the handbook, Lemma 11.2.4, part 1, of the textbook, box B1.1). Let `k ⊆ K ⊆ L`. If the residue field of `W` is `k`, then the residue field of `W ∩ K` is `k`. Let `y ∈ W ∩ K`. Its residue in `W` is the residue of some `c ∈ k`, so `w(y - c) < 1`, and `y - c ∈ K`. -/
theorem surjective_algebraMap_residueField_comap
    (h : Function.Surjective (algebraMap k (ResidueField W))) :
    Function.Surjective (algebraMap k (ResidueField (W.comap (algebraMap K L)))) := by
  intro t
  obtain ⟨y, rfl⟩ := residue_surjective t
  obtain ⟨c, hc⟩ := h (residue W ⟨algebraMap K L y, y.2⟩)
  refine ⟨c, ((residue_eq_algebraMap_iff _ y c).2 ?_).symm⟩
  have h1 := (residue_eq_algebraMap_iff W _ c).1 hc.symm
  rw [IsScalarTower.algebraMap_apply k K L, ← map_sub] at h1
  rw [← map_one (W.comap (algebraMap K L)).valuation,
    T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl, map_one, map_one]
  exact h1

/-- **The residue field `k` goes up to a finite extension** (Volume 9, Lemma 2.8.2 of the handbook, Lemma 11.2.4, part 2, of the textbook, box B1.1). Let `k` be algebraically closed and let `L/K` be finite. If the residue field of `W ∩ K` is `k`, then the residue field of `W` is `k`. The residue field of `W` is finite over `k` by the inequality `e f ≤ n` (`Singularity.finiteDimensional_residueField_of_finiteDimensional`), so it is algebraic over `k`. -/
theorem surjective_algebraMap_residueField_of_finiteDimensional [IsAlgClosed k]
    [FiniteDimensional K L]
    (h : Function.Surjective (algebraMap k (ResidueField (W.comap (algebraMap K L))))) :
    Function.Surjective (algebraMap k (ResidueField W)) := by
  have hF : ∀ (c : K) (hc : algebraMap K L c ∈ W),
      ∃ f : k, algebraMap k (ResidueField W) f = residue W ⟨algebraMap K L c, hc⟩ := by
    intro c hc
    obtain ⟨f, hf⟩ := h (residue (W.comap (algebraMap K L)) ⟨c, hc⟩)
    refine ⟨f, ((residue_eq_algebraMap_iff W _ f).2 ?_).symm⟩
    have h1 := (residue_eq_algebraMap_iff _ ⟨c, hc⟩ f).1 hf.symm
    rw [← map_one (W.comap (algebraMap K L)).valuation,
      T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) rfl, map_one, map_one, map_sub,
      ← IsScalarTower.algebraMap_apply] at h1
    exact h1
  have := finiteDimensional_residueField_of_finiteDimensional W hF
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2

end Residue

section FunctionField

variable {k M F : Type*} [Field k] [Field M] [Field F] [Algebra k M] [Algebra k F] [Algebra M F]
  [IsScalarTower k M F]

/-- **A subfield of a function field is a function field** (Volume 9, Lemma 2.8.2 of the handbook, Lemma 11.2.1, part 1, and Exercise 4 of Section 11.2 of the textbook). Let `k ⊆ M ⊆ F`, where `F/k` is a function field. Then `M/k` is a function field. The image of `M` is an intermediate field of `F/k` (`Singularity.T6CompleteCase.isFunctionField_of_isFunctionField`). -/
theorem isFunctionField_of_isScalarTower (hF : IsFunctionField k F) : IsFunctionField k M := by
  set f := IsScalarTower.toAlgHom k M F
  have hE := T6CompleteCase.isFunctionField_of_isFunctionField hF f.fieldRange
  rw [IsFunctionField, IntermediateField.fg_top_iff] at hE ⊢
  let g : M ≃ₐ[k] f.fieldRange := (AlgEquiv.ofInjectiveField f).trans
    (Subalgebra.equivOfEq _ _ (AlgHom.fieldRange_toSubalgebra f).symm)
  exact Algebra.EssFiniteType.of_surjective g.symm.toAlgHom g.symm.surjective

end FunctionField

end T7ClassGeneral

open T7ClassGeneral

namespace IsInT7Class

variable {k : Type*} [Field k] {n : ℕ} {K L : Type u} [Field K] [Field L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
  {V : ValuationSubring K} {W : ValuationSubring L} [Algebra k V] [IsScalarTower k V K]
  [Algebra k W] [IsScalarTower k W L]

/-- **The class goes up to a finite extension** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.6, part 1, of the textbook, boxes B1.1 and B1.2). Let `k` be algebraically closed, let `L/K` be finite, and let `W` be a valuation subring of `L` with `W ∩ K = V`. If `(K, V)` is in the class `C(n, k)`, then `(L, W)` is in the class `C(n, k)`. -/
theorem of_finiteDimensional [IsAlgClosed k] (hW : W.comap (algebraMap K L) = V)
    (h : IsInT7Class k n V) : IsInT7Class k n W := by
  subst hW
  exact
    { isFunctionField := T7ClassClosure.isFunctionField_of_finiteDimensional h.isFunctionField
      trdeg_eq := (trdeg_eq_of_finiteDimensional (K := K)).trans h.trdeg_eq
      ringKrullDim_eq := ringKrullDim_eq_one_of_finiteDimensional W h.ringKrullDim_eq
      surjective_algebraMap_residueField :=
        surjective_algebraMap_residueField_of_finiteDimensional W
          h.surjective_algebraMap_residueField }

/-- **The class goes down to a subfield of finite index** (Volume 9, Lemma 2.8.2 of the handbook, Proposition 11.2.5, part 1, of the textbook, boxes B1.1 and B1.2). Let `L/K` be finite, and let `W` be a valuation subring of `L` with `W ∩ K = V`. If `(L, W)` is in the class `C(n, k)`, then `(K, V)` is in the class `C(n, k)`. -/
theorem comap_of_finiteDimensional (hW : W.comap (algebraMap K L) = V) (h : IsInT7Class k n W) :
    IsInT7Class k n V := by
  subst hW
  exact
    { isFunctionField := isFunctionField_of_isScalarTower h.isFunctionField
      trdeg_eq := (trdeg_eq_of_finiteDimensional (K := K) (M := L)).symm.trans h.trdeg_eq
      ringKrullDim_eq := ringKrullDim_comap_eq_one_of_finiteDimensional W h.ringKrullDim_eq
      surjective_algebraMap_residueField :=
        surjective_algebraMap_residueField_comap W h.surjective_algebraMap_residueField }

/-- **The rational rank and the finite generation in the class** (Volume 9, Lemma 2.8.2 of the handbook, Propositions 11.2.5 and 11.2.6 of the textbook, box B1.2). Let `L/K` be finite and `W ∩ K = V`. Then `V` and `W` have the same rational rank, the index of the values of `K` is at most `[L : K]`, and the value group of `V` is finitely generated if and only if the value group of `W` is finitely generated. -/
theorem rationalRank_eq_and_index_le (hW : W.comap (algebraMap K L) = V) :
    rationalRank V = rationalRank W ∧
      Nat.card (W.ValueGroupˣ ⧸ valueSubgroup K W) ≤ Module.finrank K L ∧
      (Module.Finite ℤ (Additive V.ValueGroupˣ) ↔ Module.Finite ℤ (Additive W.ValueGroupˣ)) := by
  subst hW
  exact ⟨rationalRank_comap_eq_of_finiteDimensional W, card_quotient_valueSubgroup_le_finrank K W,
    module_finite_valueGroup_comap_iff K W⟩

end IsInT7Class

namespace T7ClassGeneral

section LocalDomain

variable {k M : Type*} [Field k] [Field M] [Algebra k M] (V : ValuationSubring M) [Algebra k V]
  [IsScalarTower k V M] {R : Type*} [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra R M]
  [IsScalarTower k R M]

/-- **The residue field of a local ring below `V`** (Volume 9, Lemma 2.8.2, part 3, of the handbook, Proposition 11.2.5, part 4, of the textbook, box B1.3). Let `R` be a local ring over `k` with a map to `M` whose image lies in `V`. If the residue field of `V` is `k`, then the residue field of `R` is `k`. Let `r ∈ R`. Its residue in `V` is the residue of some `c ∈ k`, so `v(r - c) < 1`. The image of a unit of `R` is a unit of `V`, of value 1. So `r - c` is not a unit, and `r` has the residue of `c`. -/
theorem surjective_algebraMap_residueField_of_forall_mem (hRV : ∀ r : R, algebraMap R M r ∈ V)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) :
    Function.Surjective (algebraMap k (ResidueField R)) := by
  intro t
  obtain ⟨r, rfl⟩ := residue_surjective t
  obtain ⟨c, hc⟩ := hres (residue V ⟨_, hRV r⟩)
  have h1 := (residue_eq_algebraMap_iff V _ c).1 hc.symm
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k R (ResidueField R), ResidueField.algebraMap_eq, eq_comm,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have ha : V.valuation (algebraMap R M u) < 1 := by
    rw [hu, map_sub, ← IsScalarTower.algebraMap_apply]
    exact h1
  have hb : V.valuation (algebraMap R M (u⁻¹ : Rˣ)) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (hRV _)
  have h1' : V.valuation (algebraMap R M u * algebraMap R M (u⁻¹ : Rˣ)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one, map_one]
  rw [map_mul] at h1'
  have hlt : (1 : V.ValueGroup) < 1 :=
    calc (1 : V.ValueGroup) = _ := h1'.symm
      _ ≤ V.valuation (algebraMap R M u) := mul_le_of_le_one_right' hb
      _ < 1 := ha
  exact lt_irrefl _ hlt

/-- **The dimension of a local domain below `V`** (Volume 9, Lemma 2.8.2, part 3, of the handbook, Proposition 11.2.5, part 4, of the textbook, box B1.3). Let `R` be a local domain essentially of finite type over `k`, with fraction field `M`, and with image in `V`. If the residue field of `V` is `k` and `trdeg_k M = n`, then `dim R = n`. The residue field of `R` is `k` (`surjective_algebraMap_residueField_of_forall_mem`), and the dimension formula D1 (`Singularity.Algebra.ringKrullDim_add_trdeg_residueField`) gives `dim R + 0 = n`. -/
theorem ringKrullDim_eq_of_forall_mem [IsDomain R] [Algebra.EssFiniteType k R] [IsFractionRing R M]
    (hRV : ∀ r : R, algebraMap R M r ∈ V)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) {n : ℕ}
    (hn : Algebra.trdeg k M = n) : ringKrullDim R = n := by
  have hsurj := surjective_algebraMap_residueField_of_forall_mem V hRV hres
  have : Algebra.IsAlgebraic k (ResidueField R) := ⟨fun x => by
    obtain ⟨c, rfl⟩ := hsurj x
    exact isAlgebraic_algebraMap c⟩
  have h := Algebra.ringKrullDim_add_trdeg_residueField k (R := R) M
  rw [trdeg_eq_zero, hn] at h
  simpa using h

end LocalDomain

end T7ClassGeneral

namespace IsInT7Class

/-- **A local domain of the class** (Volume 9, Lemma 2.8.2, part 3, of the handbook, Proposition 11.2.5, part 4, of the textbook, box B1.3). Let `(M, V)` be in the class `C(n, k)`, and let `R` be a local domain essentially of finite type over `k`, with fraction field `M` and with image in `V`. Then the residue field of `R` is `k`, and `dim R = n`. The hypothesis that `V` dominates `R` is not needed: it follows. -/
theorem localDomain {k M : Type*} [Field k] [Field M] [Algebra k M] {n : ℕ}
    {V : ValuationSubring M} [Algebra k V] [IsScalarTower k V M] (h : IsInT7Class k n V)
    {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [Algebra k R]
    [Algebra.EssFiniteType k R] [Algebra R M] [IsFractionRing R M] [IsScalarTower k R M]
    (hRV : ∀ r : R, algebraMap R M r ∈ V) :
    Function.Surjective (algebraMap k (ResidueField R)) ∧ ringKrullDim R = n :=
  ⟨surjective_algebraMap_residueField_of_forall_mem V hRV h.surjective_algebraMap_residueField,
    ringKrullDim_eq_of_forall_mem V hRV h.surjective_algebraMap_residueField h.trdeg_eq⟩

end IsInT7Class

namespace T7ClassGeneral

section Frobenius

variable (k L : Type*) [Field k] [Field L] [Algebra k L] (p e : ℕ) [ExpChar k p] [ExpChar L p]
  [PerfectRing k p]

/-- **The field `L ^ q`** for `q = p ^ e`, as an intermediate field of `L/k`. It is the image of the map `y ↦ y ^ q`. It contains `k`, because `k` is perfect: each `c ∈ k` is `d ^ q` with `d ∈ k`. -/
def frobeniusField : IntermediateField k L :=
  (iterateFrobenius L p e).fieldRange.toIntermediateField fun c => by
    refine ⟨algebraMap k L ((iterateFrobeniusEquiv k p e).symm c), ?_⟩
    have h := (iterateFrobeniusEquiv k p e).apply_symm_apply c
    rw [iterateFrobeniusEquiv_def] at h
    rw [iterateFrobenius_def, ← map_pow, h]

variable {k L p e} in
/-- The elements of `L ^ q` are the `q`-th powers. -/
theorem mem_frobeniusField {y : L} : y ∈ frobeniusField k L p e ↔ ∃ x : L, x ^ p ^ e = y := by
  change y ∈ (iterateFrobenius L p e).fieldRange ↔ _
  simp only [RingHom.mem_fieldRange, iterateFrobenius_def]

/-- Each `y ∈ L` has `y ^ q ∈ L ^ q`. This is the hypothesis of the results of `Singularity.T7ClassClosure`. -/
theorem pow_mem_fieldRange_frobeniusField (y : L) :
    y ^ p ^ e ∈ (algebraMap (frobeniusField k L p e) L).fieldRange :=
  RingHom.mem_fieldRange.2 ⟨⟨y ^ p ^ e, mem_frobeniusField.2 ⟨y, rfl⟩⟩, rfl⟩

/-- **The values of `L ^ q`** (Volume 9, Proposition 2.8.4, part 2, of the handbook, Proposition 11.2.9, part 2, of the textbook, box B1.4). In the value group of a valuation subring `W` of `L`, the values of `L ^ q` are the `q`-th powers of the values of `L`. That is, `Γ_{L ^ q} = q Γ_L`. -/
theorem valueSubgroup_frobeniusField (W : ValuationSubring L) :
    valueSubgroup (frobeniusField k L p e) W =
      (powMonoidHom (p ^ e) : W.ValueGroupˣ →* W.ValueGroupˣ).range := by
  ext u
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨y, hy⟩ := mem_frobeniusField.1 (c : frobeniusField k L p e).2
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ (expChar_pos L p).ne')] at hy
      exact c.ne_zero (Subtype.ext hy.symm)
    refine ⟨Units.mk0 (W.valuation y) ((Valuation.ne_zero_iff _).2 hy0), Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hy, coe_valueHom]
    rfl
  · rintro ⟨g, rfl⟩
    obtain ⟨y, hy⟩ := W.valuation_surjective (g : W.ValueGroup)
    refine mem_valueSubgroup_of_eq (c := ⟨y ^ p ^ e, mem_frobeniusField.2 ⟨y, rfl⟩⟩) ?_
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, ← hy, ← map_pow]
    rfl

end Frobenius

end T7ClassGeneral

namespace IsInT7Class

variable {k : Type*} [Field k] {L : Type u} [Field L] [Algebra k L] {p e : ℕ} [ExpChar k p]
  [ExpChar L p] [PerfectRing k p] {n : ℕ} {W : ValuationSubring L} [Algebra k W]
  [IsScalarTower k W L]

/-- **The Frobenius map keeps the class** (Volume 9, Proposition 2.8.4, part 2, of the handbook, Proposition 11.2.9, part 2, of the textbook, box B1.4). Let `k` be perfect of exponential characteristic `p`, let `q = p ^ e`, and let `(L, W)` be in the class `C(n, k)`. Then the field `L ^ q` with the restriction of `W` is in the class `C(n, k)`. The extension `L / L ^ q` is purely inseparable, so `Singularity.T7ClassClosure` gives the rank 1, and it is algebraic, so the transcendence degree does not change. -/
theorem frobenius [Algebra k (W.comap (algebraMap (frobeniusField k L p e) L))]
    [IsScalarTower k (W.comap (algebraMap (frobeniusField k L p e) L))
      (frobeniusField k L p e)]
    (h : IsInT7Class k n W) :
    IsInT7Class k n (W.comap (algebraMap (frobeniusField k L p e) L)) := by
  have : ExpChar (frobeniusField k L p e) p :=
    expChar_of_injective_algebraMap (algebraMap k (frobeniusField k L p e)).injective p
  have hq := pow_mem_fieldRange_frobeniusField k L p e
  have : IsPurelyInseparable (frobeniusField k L p e) L :=
    T7ClassClosure.isPurelyInseparable_of_pow_mem hq
  have h1 : IsFunctionField k (frobeniusField k L p e) :=
    T6CompleteCase.isFunctionField_of_isFunctionField h.isFunctionField _
  have h2 : Algebra.trdeg k (frobeniusField k L p e) = n := by
    rw [← h.trdeg_eq, ← trdeg_add_eq k (frobeniusField k L p e) (A := L),
      trdeg_eq_zero (R := frobeniusField k L p e) (A := L), add_zero]
  have h3 : ringKrullDim (W.comap (algebraMap (frobeniusField k L p e) L)) = 1 :=
    (T7ClassClosure.ringKrullDim_eq_of_pow_mem hq rfl).symm.trans h.ringKrullDim_eq
  have h4 := surjective_algebraMap_residueField_comap (K := frobeniusField k L p e) W
    h.surjective_algebraMap_residueField
  exact ⟨h1, h2, h3, h4⟩

omit [Algebra k W] [IsScalarTower k W L] in
/-- **The Frobenius map keeps the value group** (Volume 9, Proposition 2.8.4, part 2, of the handbook, Proposition 11.2.9, part 2, of the textbook, box B1.4). The restriction of `W` to `L ^ q` has the rational rank of `W`, and its value group is finitely generated if and only if the value group of `W` is finitely generated. -/
theorem rationalRank_frobeniusField :
    rationalRank (W.comap (algebraMap (frobeniusField k L p e) L)) =
        rationalRank W ∧
      (Module.Finite ℤ
          (Additive (W.comap (algebraMap (frobeniusField k L p e) L)).ValueGroupˣ) ↔
        Module.Finite ℤ (Additive W.ValueGroupˣ)) := by
  have : ExpChar (frobeniusField k L p e) p :=
    expChar_of_injective_algebraMap (algebraMap k (frobeniusField k L p e)).injective p
  have hq := pow_mem_fieldRange_frobeniusField k L p e
  exact ⟨(T7ClassClosure.rationalRank_eq_of_pow_mem hq rfl).symm,
    ⟨T7ClassClosure.module_finite_valueGroup_of_pow_mem hq rfl,
      T7ClassClosure.module_finite_valueGroup_comap _ W⟩⟩

end IsInT7Class

end Singularity
