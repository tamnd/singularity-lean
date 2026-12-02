/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1HenselExtension
import Singularity.Valuation.T1ResidueField
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2DistanceKernel
import Singularity.Valuation.T2UnionLevels

/-!
# The union base of Target T2 is algebraically maximal

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580). It proves the main part of kernel K1 of issue #580: in the setting of Target T2, the union base `B = h(k(φ(G)))` of `Singularity.T2Assembly.unionBase` is algebraically maximal in `Ω`. This is Theorem 5.11.3, part 1, of Volume 9 of the handbook. With the theorem of Kaplansky it gives the best approximation of each element of `Ω` that is algebraic over `B`. This is the hypothesis `hbest` of `Singularity.Valuation.T2DistanceKernel` (#588). Target T2 is open, and this file does not prove it.

## The setting

The setting is `Singularity.T2Assembly.IsT2Setting r k K Ω V W` with the monomial data `Singularity.T2Assembly.IsMonomialData p V g x` and a monomial map `Singularity.T2Assembly.IsMonomialMap k K V W g x φ`. The field `k` is algebraically closed of characteristic `p`, the field `Ω` is algebraically closed and algebraic over `K`, and `W ∩ K = V`. The value group `G` of `V` is written additively. The monomial of `a ∈ G` is `x^a = φ(a)`.

## Main definitions

* `Singularity.T2UnionMaximal.level k W φ H`: the level `B_H = h(K_H)` of the union base, the henselization in `Ω` of the level field `K_H = k(x^H)` of Lemma 5.2.4.

## Main results

* `Singularity.T2UnionMaximal.henselianLocalRing_of_directed`: a directed union of henselian subfields of `Ω` is henselian.
* `Singularity.T2UnionMaximal.exists_mem_level_of_mem_unionBase`: the union base is the directed union of the levels `B_H` over the finitely generated `H ⊇ Λ` (Section 5.11, the setting, with Lemma 5.2.4, part 3).
* `Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_level` (Lemma 5.11.1, part 3): each level is algebraically maximal.
* `Singularity.T2UnionMaximal.residueOver_level`: the residue field `k` does not grow over a level.
* `Singularity.T2UnionMaximal.valueGroup_inf_le_level` (Lemma 5.11.2, part 2, with Lemma 3.55.10, part 3): the step "the monomials" for a finite extension of a level.
* `Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase` (Theorem 5.11.3, part 1): the union base is algebraically maximal in `Ω`.
* `Singularity.T2UnionMaximal.exists_bestApprox_unionBase`: each element of `Ω` algebraic over the union base has a best approximation in it. This is the hypothesis `hbest` of `Singularity.Valuation.T2DistanceKernel`.
* `Singularity.T2UnionMaximal.exists_valuation_sub_lt_of_isAlgebraic_unionBase` (Proposition 4.2.41, kernel K2): K2 over the union base, with no hypothesis on best approximation.

## The proof

The levels are the subgroups `H` of `G` with `Λ ⊆ H` and `H` finitely generated (`Singularity.UnionLevels.IsLevel`). They form a directed family with union `G`. The levels `B_H` form a directed family of henselian fields. Their union is henselian and contains `K_G`, so it contains `B = h(K_G)`. Each `B_H` lies in `B`. So `B` is the directed union of the `B_H`.

The passage `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed` has three hypotheses.

1. **The levels.** The group `H` is free with a basis `b_1, ..., b_n`. So `K_H = k(y)` with `y_j = φ(b_j)`. A monomial of value `1` is `φ(0) = 1`, because `w(φ(u)) = u`. So the values of the Laurent monomials in `y` are free, and the `y_j` are algebraically independent over `k` by the dominant monomial. The value group of `W` is archimedean. Fact (M1), `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`, gives that `B_H = h(k(y))` is algebraically maximal.
2. **The residue field.** The residue field of `V` is `k`, and `Ω/K` is algebraic. So each `y ∈ Ω` with `w(y) ≤ 1` has `e ∈ k` with `w(y - e) < 1`, and `k` lies in each level.
3. **The monomials.** Let `L'` be a finite extension of a level `B_H`, and let `a ∈ Γ_{L'} ∩ Γ_B`. The union base lies in `K^h`, because the monomials lie in `K^h`. By the density of `K` in `K^h` (Lemma 4.5.1), `a = w(φ(u))` for some `u ∈ G`. Since `(g, G)` is a union base pair (Lemma 5.1.2), some `N` prime to `p` has `N u ∈ Λ ⊆ H`. So `φ(u) ^ N ∈ B_H ⊆ L'`. The field `L'` is henselian, as an algebraic extension of the henselian field `B_H`, and its residue field is `k`. By Lemma 3.55.10, part 3 (`Singularity.UnionLevels.hasPrimeToPRoots_of_henselian`), `φ(u) ∈ L'`. So `a` is a value of `L' ∩ B`.

The best approximation is `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn` (Kaplansky, Theorem 3; Lemma 6.23.3 of Volume 9 of the handbook).

## What is not proved

* Theorem 5.11.3, part 2, of the handbook (each pseudo Cauchy sequence in the union base with no limit in it is of transcendental type) is not formalized here.
* The defectlessness of the levels and of the union base (Lemma 5.2.5 and Theorem 5.2.6, part 1, or Theorem 5.11.8 through Proposition 5.11.6 and Lemma 5.11.7) is not formalized. The predicate is `Singularity.UnionLevels.IsDefectlessIn`, and the passage `Singularity.UnionLevels.isDefectlessIn_of_directed` still needs it at each level.
* The bound `|G / nG| ≤ n^m` of Lemma 5.2.2, part 7, is not formalized.
* The other kernels of issue #580 and Target T2 are open. This file does not prove them.

## References

* Volume 9, Lemma 3.55.10, Lemma 4.5.1, Proposition 4.2.41, Lemma 5.1.2, Lemmas 5.2.2 and 5.2.4, Section 5.4 (the setting) and Section 5.11 (Lemmas 5.11.1 and 5.11.2 and Theorem 5.11.3) of the singularity handbook.
* Volume 5, Corollary 4.5.6 of the singularity handbook (fact (M1)).
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 3.
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

namespace T2UnionMaximal

open T1DescentAssembly T2Assembly UnionLevels

/-! ### A directed union of henselian subfields -/

section Union

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω) {ι : Type*} [Nonempty ι]
  {Bs : ι → Subfield Ω}

/-- **A directed union of henselian subfields is henselian.** Let `B` be the directed union of the subfields `B_i` of `Ω`, and let each `W ∩ B_i` be a henselian local ring. Then `W ∩ B` is a henselian local ring. The minimal polynomial over `B` of a separable element `x` has its finitely many coefficients in one `B_i`, and it is the minimal polynomial of `x` over `B_i`. So the conjugates of `x` over `B` are conjugates over `B_i`, and they have the same distance to the elements of `B_i`. -/
theorem henselianLocalRing_of_directed (hdir : Directed (· ≤ ·) Bs) {B : Subfield Ω}
    (hle : ∀ i, Bs i ≤ B) (hcov : ∀ x ∈ B, ∃ i, x ∈ Bs i)
    (hB : ∀ i, HenselianLocalRing (W.comap (algebraMap (Bs i) Ω))) :
    HenselianLocalRing (W.comap (algebraMap B Ω)) := by
  classical
  refine henselianLocalRing_of_valuation_lt_one W fun x x' hx h c hc => ?_
  have hxi : IsIntegral B x := hx.isIntegral
  set P := (minpoly B x).map (algebraMap B Ω) with hP
  let T : Finset Ω := insert (c : Ω) P.coeffs
  have hTB : ∀ t ∈ T, ∃ i, t ∈ Bs i := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hcov _ c.2
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp ht
      apply hcov
      rw [hP, Polynomial.coeff_map]
      exact ((minpoly B x).coeff n).2
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed hdir T hTB
  have hlift : P ∈ Polynomial.lifts (algebraMap (Bs i) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : P.coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    · exact ⟨⟨_, hi _ (Finset.mem_insert_of_mem (Polynomial.coeff_mem_coeffs hn))⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift
    ((minpoly.monic hxi).map _)
  set f : Bs i →+* B := Subfield.inclusion (hle i) with hf
  have hQB : Q.map f = minpoly B x := by
    apply Polynomial.map_injective (algebraMap B Ω) (algebraMap B Ω).injective
    rw [Polynomial.map_map]
    exact hQ
  have hirr : Irreducible Q :=
    Monic.irreducible_of_irreducible_map f Q hQm (by rw [hQB]; exact minpoly.irreducible hxi)
  have hroot : ∀ z : Ω, aeval z (minpoly B x) = 0 → aeval z Q = 0 := by
    intro z hz
    rw [← Polynomial.eval_map_algebraMap, hQ, hP, Polynomial.eval_map_algebraMap]
    exact hz
  have hmx : Q = minpoly (Bs i) x :=
    minpoly.eq_of_irreducible_of_monic hirr (hroot x (minpoly.aeval B x)) hQm
  have hx'0 : aeval x' (minpoly B x) = 0 := by
    rw [show minpoly B x = minpoly B x' from h]
    exact minpoly.aeval B x'
  have hmx' : Q = minpoly (Bs i) x' :=
    minpoly.eq_of_irreducible_of_monic hirr (hroot x' hx'0) hQm
  have hconj : IsConjRoot (Bs i) x x' := hmx.symm.trans hmx'
  have hxi' : IsIntegral (Bs i) x := ⟨Q, hQm, by rw [← aeval_def]; exact hroot x (minpoly.aeval B x)⟩
  set c' : Bs i := ⟨c, hi _ (Finset.mem_insert_self _ _)⟩ with hc'
  have hcc : algebraMap B Ω c = algebraMap (Bs i) Ω c' := rfl
  have := hB i
  have hint : IsIntegral (Bs i) (x - algebraMap (Bs i) Ω c') := hxi'.sub isIntegral_algebraMap
  have heq := valuation_eq_of_isConjRoot_of_henselian W hint (hconj.sub_algebraMap c')
  rw [hcc, heq, ← hcc]
  exact hc

end Union

/-! ### The setting of Target T2 -/

section Setting

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- In the setting of Target T2, the nonzero constants have value `1` for `W`. -/
theorem valuation_algebraMap_eq_one_of_isT2Setting (hS : IsT2Setting r k K Ω V W) {c : k}
    (hc : c ≠ 0) : W.valuation (algebraMap k Ω c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k K Ω, ← valuation_eq_one_iff_of_comap_eq hS.comap_eq]
  exact MonomialValuation.valuation_algebraMap_eq_one (V := V) hc

omit [Algebra k Ω] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- In the setting of Target T2, the value group of `W` is archimedean. The valuation ring `V` has dimension `1`, and `Ω/K` is algebraic. -/
theorem mulArchimedean_of_isT2Setting [Algebra.IsAlgebraic K Ω] (hS : IsT2Setting r k K Ω V W) :
    MulArchimedean W.ValueGroupˣ :=
  have := mulArchimedean_of_ringKrullDim_eq_one V hS.data.rationalRank_eq hS.data.ringKrullDim_eq
  mulArchimedean_of_comap_eq V hS.comap_eq

/-- **The residue field of `Ω` is `k`** (Volume 9, Section 5.4 of the handbook, the setting). In the setting of Target T2, each `y ∈ Ω` with `w(y) ≤ 1` has `e ∈ k` with `w(y - e) < 1`. The residue field of `V` is `k`, and this goes up to the algebraic extension `Ω` (`Singularity.ResidueSurjective.exists_sub_lt_one_of_isAlgebraic`). -/
theorem exists_valuation_sub_lt_one_of_isT2Setting [IsAlgClosed k] [Algebra.IsAlgebraic K Ω]
    (hS : IsT2Setting r k K Ω V W) {y : Ω} (hy : W.valuation y ≤ 1) :
    ∃ e : k, W.valuation (y - algebraMap k Ω e) < 1 := by
  have hv : ∀ a : K, W.valuation (algebraMap K Ω a) =
      (W.valuation.comap (algebraMap K Ω)) a := fun a => rfl
  have hι : ∀ e : k, e ≠ 0 → (W.valuation.comap (algebraMap K Ω)) (algebraMap k K e) = 1 :=
    fun e he => by
      rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
      exact valuation_algebraMap_eq_one_of_isT2Setting hS he
  have hres : ResidueSurjective (W.valuation.comap (algebraMap K Ω)) (algebraMap k K) := by
    intro a ha
    rw [Valuation.comap_apply] at ha
    rcases ha.lt_or_eq with hlt | heq
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, Valuation.comap_apply]
      exact hlt
    · have hV : V.valuation a = 1 := (valuation_eq_one_iff_of_comap_eq hS.comap_eq a).2 heq
      obtain ⟨e, he⟩ := T1LocalUniformization.exists_valuation_sub_lt_one
        hS.data.residue_surjective hV
      refine ⟨e, ?_⟩
      have h := (valuation_lt_iff_of_comap_eq hS.comap_eq (a - algebraMap k K e) 1).1
        (by rwa [map_one])
      rw [map_one, map_one] at h
      rw [Valuation.comap_apply]
      exact h
  obtain ⟨e, he⟩ := hres.exists_sub_lt_one_of_isAlgebraic hv hι
    (Algebra.IsAlgebraic.isAlgebraic y) hy
  refine ⟨e, ?_⟩
  rw [IsScalarTower.algebraMap_apply k K Ω]
  exact he

end Setting

/-! ### The residue field of a subfield -/

section Residue

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {k : Type*} [Field k] [Algebra k Ω]

/-- **The residue field of a subfield is `k`.** Let the subfield `L` of `Ω` contain `k`, let the constants lie in `W`, and let each `y ∈ L` with `w(y) ≤ 1` have `e ∈ k` with `w(y - e) < 1`. Then `k` is isomorphic to the residue field of `W ∩ L`. -/
theorem nonempty_ringEquiv_residueField (L : Subfield Ω) (hkL : ∀ e : k, algebraMap k Ω e ∈ L)
    (hk : ∀ e : k, W.valuation (algebraMap k Ω e) ≤ 1)
    (hres : ∀ y ∈ L, W.valuation y ≤ 1 → ∃ e : k, W.valuation (y - algebraMap k Ω e) < 1) :
    Nonempty (k ≃+* ResidueField (W.comap L.subtype)) := by
  set A := W.comap L.subtype with hA
  let ι : k →+* L := (algebraMap k Ω).codRestrict L hkL
  have hιA : ∀ e, ι e ∈ A := fun e => by
    rw [ValuationSubring.mem_comap, ← W.valuation_le_one_iff]
    exact hk e
  let ιA : k →+* A := ι.codRestrict A hιA
  let ψ : k →+* ResidueField A := (residue A).comp ιA
  have hsurj : Function.Surjective ψ := by
    intro t
    obtain ⟨y, rfl⟩ := residue_surjective t
    have hy : W.valuation ((y : L) : Ω) ≤ 1 := (W.valuation_le_one_iff _).mpr y.2
    obtain ⟨e, he⟩ := hres _ (y : L).2 hy
    refine ⟨e, ?_⟩
    change residue A (ιA e) = residue A y
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
      valuation_comap_lt_one_iff]
    change W.valuation (algebraMap k Ω e - ((y : L) : Ω)) < 1
    rw [Valuation.map_sub_swap]
    exact he
  exact ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩⟩

end Residue

/-! ### The levels of the union base -/

section Levels

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {K : Type*} [Field K]
  {V : ValuationSubring K}

/-- The monomial `x^a = φ(a)` of an element `a` of the value group of `V`, written additively. -/
def monomial (φ : V.ValueGroupˣ →* Ωˣ) (a : Additive V.ValueGroupˣ) : Ω :=
  (φ (Additive.toMul a) : Ω)

theorem monomial_add (φ : V.ValueGroupˣ →* Ωˣ) (a b : Additive V.ValueGroupˣ) :
    monomial φ (a + b) = monomial φ a * monomial φ b := by
  simp [monomial]

theorem monomial_nsmul (φ : V.ValueGroupˣ →* Ωˣ) (N : ℕ) (a : Additive V.ValueGroupˣ) :
    monomial φ (N • a) = monomial φ a ^ N := by
  simp [monomial]

variable (k) in
/-- **The level** `B_H = h(K_H)` of the union base (Volume 9, Section 5.11 of the handbook, the setting): the henselization in `Ω` of the level field `K_H = k(x^H)`. -/
noncomputable def level (W : ValuationSubring Ω) (φ : V.ValueGroupˣ →* Ωˣ)
    (H : AddSubgroup (Additive V.ValueGroupˣ)) : IntermediateField k Ω :=
  henselization W.valuation (monomialField k (monomial φ) H)

/-- The level field of the whole group is the field `K_G = k(φ(G))` of the union base. -/
theorem monomialField_top (φ : V.ValueGroupˣ →* Ωˣ) :
    monomialField k (monomial φ) ⊤ = adjoin k (Set.range fun u => (φ u : Ω)) := by
  rw [monomialField]
  congr 1
  ext z
  simp only [AddSubgroup.coe_top, Set.image_univ, Set.mem_range, monomial]
  exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨u, hu⟩ => ⟨Additive.ofMul u, hu⟩⟩

variable [IsAlgClosed Ω] {W : ValuationSubring Ω}

theorem level_mono (φ : V.ValueGroupˣ →* Ωˣ) {H H' : AddSubgroup (Additive V.ValueGroupˣ)}
    (h : H ≤ H') : level k W φ H ≤ level k W φ H' :=
  (isHenselizationIn_henselization _ _).mono (monomialField_mono _ h)
    (isHenselizationIn_henselization _ _)

theorem level_le_unionBase (φ : V.ValueGroupˣ →* Ωˣ) (H : AddSubgroup (Additive V.ValueGroupˣ)) :
    level k W φ H ≤ unionBase k W φ := by
  refine (isHenselizationIn_henselization _ _).mono ?_ (isHenselizationIn_henselization _ _)
  rw [← monomialField_top]
  exact monomialField_mono _ le_top

theorem monomial_mem_level (φ : V.ValueGroupˣ →* Ωˣ) {H : AddSubgroup (Additive V.ValueGroupˣ)}
    {a : Additive V.ValueGroupˣ} (ha : a ∈ H) : monomial φ a ∈ level k W φ H :=
  (isHenselizationIn_henselization _ _).le (monomial_mem_monomialField _ ha)

omit [IsAlgClosed Ω] in
theorem henselianLocalRing_toSubfield {F : Type*} [Field F] [Algebra F Ω]
    {E : IntermediateField F Ω} (hE : IsHenselianIn W.valuation E) :
    HenselianLocalRing (W.comap (algebraMap E.toSubfield Ω)) := by
  unfold IsHenselianIn at hE
  rw [ValuationSubring.valuationSubring_valuation] at hE
  exact hE

omit [IsAlgClosed Ω] in
theorem isHenselianIn_of_toSubfield {F : Type*} [Field F] [Algebra F Ω]
    {E : IntermediateField F Ω} (hE : HenselianLocalRing (W.comap (algebraMap E.toSubfield Ω))) :
    IsHenselianIn W.valuation E := by
  unfold IsHenselianIn
  rw [ValuationSubring.valuationSubring_valuation]
  exact hE

theorem henselianLocalRing_level (φ : V.ValueGroupˣ →* Ωˣ)
    (H : AddSubgroup (Additive V.ValueGroupˣ)) :
    HenselianLocalRing (W.comap (algebraMap (level k W φ H).toSubfield Ω)) :=
  henselianLocalRing_toSubfield (isHenselizationIn_henselization _ _).isHenselianIn

variable {r : ℕ} (g : Fin r → Additive V.ValueGroupˣ)

instance nonempty_isLevel : Nonempty {H // IsLevel g ⊤ H} :=
  ⟨⟨_, isLevel_lattice le_top⟩⟩

theorem directed_level (φ : V.ValueGroupˣ →* Ωˣ) :
    Directed (· ≤ ·) fun H : {H // IsLevel g ⊤ H} => level k W φ H.1 :=
  fun H H' => ⟨⟨_, H.2.sup H'.2⟩, level_mono φ le_sup_left, level_mono φ le_sup_right⟩

theorem directed_level_toSubfield (φ : V.ValueGroupˣ →* Ωˣ) :
    Directed (· ≤ ·) fun H : {H // IsLevel g ⊤ H} => (level k W φ H.1).toSubfield :=
  fun H H' => ⟨⟨_, H.2.sup H'.2⟩, fun _ hz => level_mono φ le_sup_left hz,
    fun _ hz => level_mono φ le_sup_right hz⟩

/-- **The union base is the union of the levels** (Volume 9, Section 5.11 of the handbook, the setting, with Lemma 5.2.4, part 3): `B = h(K_G)` is the directed union of the levels `B_H = h(K_H)`. The union of the levels is henselian (`henselianLocalRing_of_directed`) and contains `K_G`. So it contains `h(K_G)`. -/
theorem exists_mem_level_of_mem_unionBase (φ : V.ValueGroupˣ →* Ωˣ) {z : Ω}
    (hz : z ∈ unionBase k W φ) : ∃ H : {H // IsLevel g ⊤ H}, z ∈ level k W φ H.1 := by
  set U := ⨆ H : {H // IsLevel g ⊤ H}, level k W φ H.1 with hU
  have hmem : ∀ y, y ∈ U ↔ ∃ H : {H // IsLevel g ⊤ H}, y ∈ level k W φ H.1 := fun y => by
    rw [hU, ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed (directed_level g φ),
      Set.mem_iUnion]
    rfl
  have hUh : IsHenselianIn W.valuation U := by
    refine isHenselianIn_of_toSubfield ?_
    exact henselianLocalRing_of_directed W (directed_level_toSubfield g φ)
      (B := U.toSubfield) (fun H _ hy => (hmem _).2 ⟨H, hy⟩) (fun y hy => (hmem y).1 hy)
      (fun H => henselianLocalRing_level φ H.1)
  have hle : adjoin k (Set.range fun u => (φ u : Ω)) ≤ U := by
    rw [adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    obtain ⟨H, hH, hu⟩ := exists_isLevel_mem (γ := g) (G := ⊤) le_top
      (AddSubgroup.mem_top (Additive.ofMul u))
    exact (hmem _).2 ⟨⟨H, hH⟩, monomial_mem_level φ hu⟩
  exact (hmem z).1 ((isHenselizationIn_henselization _ _).le_of_isHenselianIn U hUh hle hz)

end Levels

/-! ### The union base is algebraically maximal -/

section Main

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ : V.ValueGroupˣ →* Ωˣ}

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
  [IsScalarTower k V K] in
/-- A monomial has value `1` only if it is the monomial of `1`. -/
theorem eq_one_of_valuation_eq_one (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {u : V.ValueGroupˣ} (hu : W.valuation (φ u : Ω) = 1) :
    u = 1 := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (u : V.ValueGroup)
  rw [hφ.valuation_eq u a ha, ← valuation_eq_one_iff_of_comap_eq hS.comap_eq, ha] at hu
  exact Units.val_eq_one.mp hu

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic K Ω] [Algebra k V] [IsScalarTower k V K] in
/-- The union base lies in the henselization `K^h`, because the monomials lie in `K^h`. -/
theorem unionBase_le_henselization (hφ : IsMonomialMap k K V W g x φ) :
    unionBase k W φ ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange :=
  (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
    (isHenselizationIn_henselization _ _).isHenselianIn
    (adjoin_le_iff.mpr (by rintro _ ⟨u, rfl⟩; exact hφ.mem u))

omit [IsAlgClosed k] [CharP k p] [IsScalarTower k V K] in
/-- **Each value of `K^h` is the value of a monomial.** Let `b ≠ 0` lie in `K^h`. Then `w(b) = w(φ(u))` for some `u` in the value group of `V`. By the density of `K` in `K^h` (Lemma 4.5.1), `b` has the value of an element `a ∈ K`, and `u = v(a)`. -/
theorem exists_valuation_monomial_eq (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {b : Ω}
    (hb : b ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (hb0 : b ≠ 0) :
    ∃ u : V.ValueGroupˣ, W.valuation (φ u : Ω) = W.valuation b := by
  obtain ⟨c, hc, hcb⟩ := exists_valuation_sub_lt hS _ hb hb0
  obtain ⟨a, rfl⟩ := hc
  have h1 : W.valuation ((IsScalarTower.toAlgHom k K Ω) a - b) < W.valuation b := by
    rwa [Valuation.map_sub_swap]
  have hval := W.valuation.map_eq_of_sub_lt h1
  rw [IsScalarTower.coe_toAlgHom'] at hval
  have ha0 : V.valuation a ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    rintro rfl
    rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hval
    exact hb0 hval
  exact ⟨Units.mk0 _ ha0, (hφ.valuation_eq _ a rfl).trans hval⟩

omit [CharP k p] [IsAlgClosed Ω] in
/-- **The residue field does not grow over a level** (the hypothesis `hres` of `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed`). The residue field of `Ω` is `k`, and `k` lies in each level. -/
theorem residueOver_level (hS : IsT2Setting r k K Ω V W) (H : AddSubgroup (Additive V.ValueGroupˣ))
    (L' : Subfield Ω) : ResidueOver W (level k W φ H).toSubfield L' := by
  intro y _ hy
  obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hy.le
  exact ⟨_, (level k W φ H).algebraMap_mem e, he⟩

omit [CharP k p] [IsAlgClosed Ω] in
/-- The finite extensions of a level have the residue field `k`. -/
theorem nonempty_ringEquiv_residueField_of_level_le (hS : IsT2Setting r k K Ω V W)
    (H : AddSubgroup (Additive V.ValueGroupˣ)) {L' : Subfield Ω}
    (hiL : (level k W φ H).toSubfield ≤ L') :
    Nonempty (k ≃+* ResidueField (W.comap L'.subtype)) := by
  refine nonempty_ringEquiv_residueField L' (fun e => hiL ((level k W φ H).algebraMap_mem e))
    (fun e => ?_) (fun y _ hy => exists_valuation_sub_lt_one_of_isT2Setting hS hy)
  by_cases he : e = 0
  · rw [he, map_zero, map_zero]
    exact zero_le_one
  · exact (valuation_algebraMap_eq_one_of_isT2Setting hS he).le

/-- **The step "the monomials" for the union base** (Volume 9, Lemma 5.11.2, part 2, of the handbook, with Lemma 3.55.10, part 3; the hypothesis `hmon` of `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed`). Let `L'` be a finite extension of a level `B_H` in `Ω`. Then `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}`. A value `a ∈ Γ_B` is the value of a monomial `φ(u)`, some `φ(u) ^ N` with `N` prime to `p` lies in `B_H`, and `L'` is henselian with residue field `k`. So `φ(u) ∈ L'`. -/
theorem valueGroup_inf_le_level (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} (hH : IsLevel g ⊤ H) (L' : Subfield Ω)
    (hiL : (level k W φ H).toSubfield ≤ L') (hfin : (level k W φ H).toSubfield.relfinrank L' ≠ 0) :
    valueGroup W L' ⊓ valueGroup W (unionBase k W φ).toSubfield ≤
      valueGroup W (L' ⊓ (unionBase k W φ).toSubfield) := by
  rintro a ⟨⟨z, hz, hza⟩, ⟨b, hb, hba⟩⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hba
    exact Units.ne_zero _ hba.symm
  obtain ⟨u, hu⟩ := exists_valuation_monomial_eq hS hφ (unionBase_le_henselization hφ hb) hb0
  -- A power of the monomial lies in the level.
  obtain ⟨N, hN, hNu⟩ := (UnionBase.isUnionBasePair_of_valueGroup V hp hS.data.rationalRank_eq
    hd.independent).primeToP (Additive.ofMul u) (AddSubgroup.mem_top _)
  have hpow : (φ u : Ω) ^ N ∈ L' := by
    have h1 := monomial_mem_level (k := k) (W := W) φ (hH.1 hNu)
    rw [monomial_nsmul] at h1
    exact hiL h1
  -- The extension `L'` is henselian with residue field `k`.
  set Bi := (level k W φ H).toSubfield with hBi
  have hfd := (relfinrank_ne_zero_iff hiL).mp hfin
  have : HenselianLocalRing (W.comap (algebraMap Bi Ω)) := henselianLocalRing_level φ H
  set L'' : IntermediateField Bi Ω := Subfield.extendScalars hiL with hL''
  have : FiniteDimensional Bi L'' := hfd
  have : Algebra.IsAlgebraic Bi L'' := Algebra.IsAlgebraic.of_finite _ _
  have hL : HenselianLocalRing (W.comap (algebraMap L'' Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := Bi) W
  have : HenselianLocalRing (W.comap L'.subtype) := hL
  obtain ⟨e⟩ := nonempty_ringEquiv_residueField_of_level_le hS H hiL
  have : IsAlgClosed (ResidueField (W.comap L'.subtype)) := by
    refine IsAlgClosed.of_exists_root (k := ResidueField (W.comap L'.subtype)) fun P _ hP => ?_
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (P.map e.symm.toRingHom)
      (by rw [degree_map]; exact (degree_pos_of_irreducible hP).ne')
    have h := congrArg e.toRingHom ht.eq_zero
    rw [eval_map, hom_eval₂, map_zero] at h
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ by ext; simp, eval₂_id] at h
    exact ⟨_, h⟩
  have : CharP (ResidueField (W.comap L'.subtype)) p :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  have hroot : HasPrimeToPRoots W p L' := hasPrimeToPRoots_of_henselian hp.ne_one L'
  have hu' : (φ u : Ω) ∈ L' := hroot N hN _ hpow ⟨z, hz, by rw [hu, hba, hza]⟩
  exact ⟨_, ⟨hu', mem_unionBase φ u⟩, by rw [hu, hba]⟩

/-- **A level is algebraically maximal** (Volume 9, Lemma 5.11.1, part 3, of the handbook). Let `H` be a finitely generated subgroup of the value group of `V`. Then the level `B_H = h(k(x^H))` is algebraically maximal in `Ω`. The group `H` has a basis `b_1, ..., b_n` over `ℤ`, so `k(x^H) = k(y)` with `y_j = φ(b_j)`. The values of the `y_j` are free, because a monomial of value `1` is `1`. By the dominant monomial the `y_j` are algebraically independent over `k`, and fact (M1) (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`) applies. -/
theorem isAlgebraicallyMaximalIn_level (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {H : AddSubgroup (Additive V.ValueGroupˣ)} (hH : H.FG) :
    IsAlgebraicallyMaximalIn (level k W φ H) W.valuation := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Module.Finite ℤ H :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg H).mpr hH)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := H)
  set y : Fin n → Ω := fun j => monomial φ (b j : Additive V.ValueGroupˣ) with hy
  have hy0 : ∀ j, y j ≠ 0 := fun j => Units.ne_zero _
  have hsum : ∀ c : Fin n → ℤ,
      monomial φ (∑ j, c j • (b j : Additive V.ValueGroupˣ)) = laurentMonomial y c := by
    intro c
    simp [monomial, laurentMonomial, hy, toMul_sum, toMul_zsmul, map_prod, map_zpow]
  have hfield : monomialField k (monomial φ) H = adjoin k (Set.range y) := by
    apply le_antisymm
    · rw [monomialField, adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      have ha' : a = ∑ j, (b.repr ⟨a, ha⟩ j) • (b j : Additive V.ValueGroupˣ) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨a, ha⟩)
        rw [AddSubgroup.val_finsetSum] at h
        simpa using h.symm
      rw [ha', hsum, laurentMonomial]
      exact prod_mem fun j _ => zpow_mem (subset_adjoin k (Set.range y) ⟨j, rfl⟩) _
    · rw [adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact monomial_mem_monomialField _ (b j).2
  have hind : HasFreeValues W y := by
    intro c hc
    rw [← hsum] at hc
    have h0 := eq_one_of_valuation_eq_one hS hφ hc
    have h0' : ∑ j, c j • b j = 0 := by
      apply Subtype.ext
      rw [AddSubgroup.val_finsetSum]
      have h1 : Additive.toMul (∑ j, c j • (b j : Additive V.ValueGroupˣ)) = Additive.toMul 0 := by
        simpa using h0
      simpa using Additive.toMul.injective h1
    funext j
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h0' j
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun _ hc =>
    valuation_algebraMap_eq_one_of_isT2Setting hS hc
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) y) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hy0 hk hind hf0
    rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
    exact laurentMonomial_ne_zero hy0 _ hd
  have hindy : AlgebraicIndependent k y := algebraicIndependent_iff_injective_aeval.2 hinj
  have := mulArchimedean_of_isT2Setting hS
  rw [level, hfield]
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hindy hind

/-- **The union base is algebraically maximal** (Volume 9, Theorem 5.11.3, part 1, of the handbook; kernel K1 of issue #580). In the setting of Target T2, let `x` and `φ` be monomial data and a monomial map. Then the union base `B = h(k(φ(G)))` is algebraically maximal in `Ω`. The union base is the directed union of the levels `B_H` (`exists_mem_level_of_mem_unionBase`). Each level is algebraically maximal (`isAlgebraicallyMaximalIn_level`, Lemma 5.11.1, part 3), the residue field does not grow (`residueOver_level`), and the step "the monomials" holds (`valueGroup_inf_le_level`, Lemma 5.11.2, part 2). The passage to the union is `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed`. -/
theorem isAlgebraicallyMaximalIn_unionBase (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) :
    IsAlgebraicallyMaximalIn (unionBase k W φ) W.valuation := by
  have h := isAlgebraicallyMaximalIn_of_directed (V := W)
    (Bs := fun H : {H // IsLevel g ⊤ H} => (level k W φ H.1).toSubfield)
    (directed_level_toSubfield g φ) (B := (unionBase k W φ).toSubfield)
    (fun H _ hz => level_le_unionBase φ H.1 hz)
    (fun z hz => exists_mem_level_of_mem_unionBase g φ hz)
    (fun H L' _ _ => residueOver_level hS H.1 L')
    (fun H L' hiL hfin => valueGroup_inf_le_level hp hS hd hφ H.2 L' hiL hfin)
    (fun H => isAlgebraicallyMaximalIn_level hp hS hφ H.2.2.2)
  exact h

/-- **Best approximation in the union base** (Kaplansky, Theorem 3, with Theorem 5.11.3, part 1, of Volume 9 of the handbook). Each `α ∈ Ω` that is algebraic over the union base `B` has a best approximation `b ∈ B`. This is the hypothesis `hbest` of `Singularity.ImmediateOver.exists_valuation_sub_lt_iff_taylorMax` and of the other theorems of `Singularity.Valuation.T2DistanceKernel` for `K = B` and `u = w`. -/
theorem exists_bestApprox_unionBase (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) :
    ∀ α : Ω, IsAlgebraic (unionBase k W φ) α → ∃ b : unionBase k W φ, ∀ a : unionBase k W φ,
      W.valuation (α - algebraMap (unionBase k W φ) Ω b) ≤
        W.valuation (α - algebraMap (unionBase k W φ) Ω a) :=
  fun _ hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation
    (isAlgebraicallyMaximalIn_unionBase hp hS hd hφ) hα

/-- **K2 over the union base** (Volume 9, Proposition 4.2.41 of the handbook, with Theorem 5.11.3, part 1). Let the distance of `t ∈ Ω` from the union base `B` be not attained. Then each `α ∈ Ω` algebraic over `B` has `b ∈ B` with `w(t - b) < w(t - α)`. In additive notation, `v(t - α) < dist(t, B)`. -/
theorem exists_valuation_sub_lt_of_isAlgebraic_unionBase (hp : p.Prime)
    (hS : IsT2Setting r k K Ω V W) (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ)
    {t : Ω} (hnot : ∀ b : unionBase k W φ, ∃ b' : unionBase k W φ,
      W.valuation (t - algebraMap (unionBase k W φ) Ω b') <
        W.valuation (t - algebraMap (unionBase k W φ) Ω b))
    {α : Ω} (hα : IsAlgebraic (unionBase k W φ) α) :
    ∃ b : unionBase k W φ, W.valuation (t - algebraMap (unionBase k W φ) Ω b) <
      W.valuation (t - α) :=
  exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox W.valuation hnot
    (exists_bestApprox_unionBase hp hS hd hφ) hα

end Main

end T2UnionMaximal

end Singularity
