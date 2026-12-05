/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Singularity.Valuation.PrimeToPLattice
import Singularity.Valuation.TameCorankOne

/-!
# The group lemmas of the union base of Target T2

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580, milestone HR2.1). It proves stage T2.1 of the research notes: the group identities of the union base for each power of `p`. These are Lemma 5.1.2, Lemma 5.2.2, parts 1 to 6, and Lemma 5.2.3 of Volume 9 of the handbook (Section 5.1, the choice of the monomials, and Section 5.2, the union base). Target T2 is open, and this file does not prove it.

## The setting

Let `M` be an additive commutative group, let `ι` be a finite type, and let `γ : ι → M`. The lattice of `γ` is the subgroup `Λ = ∑ ℤ γ_i` (`Singularity.UnionBase.lattice`). A union base pair `(γ, G)` (`Singularity.IsUnionBasePair`) is a subgroup `G` of `M` with these properties.

1. The family `γ` is linearly independent over `ℤ`, and each `γ_i` is in `G`.
2. For each `a ∈ G` there is `N` prime to `p` with `N • a ∈ Λ` (`Singularity.PrimeToPDenominators`). So each element of `G/Λ` has a finite order prime to `p`.

This is Definition 5.2.1 of the handbook, except that the handbook asks in addition that `M = ℝ` and that the `γ_i` are positive. The positivity is not used in the group lemmas.

## Main definitions

* `Singularity.UnionBase.lattice`: the subgroup `Λ = ∑ ℤ γ_i`.
* `Singularity.IsUnionBasePair`: the union base pairs of Definition 5.2.1.

## Main results

The choice of the monomials (Lemma 5.1.2 of the handbook, and Lemma 3.55.6, parts 1 and 2). Let `G` be a group with no torsion whose rank over `ℤ` (the rational rank) is at most the number of elements of `ι`, and let `p` be a prime.

* `Singularity.UnionBase.linearIndependent_of_isIndependentModP`: if the classes of the `γ_i` in `G/pG` are linearly independent over `F_p`, then the `γ_i` are linearly independent over `ℤ`.
* `Singularity.UnionBase.mem_lattice_of_nsmul_mem`: then `p • a ∈ Λ` gives `a ∈ Λ`.
* `Singularity.UnionBase.primeToPDenominators_of_isIndependentModP`: then each element of `G/Λ` has an order prime to `p`.
* `Singularity.UnionBase.isUnionBasePair_top_iff`: the classes of the `γ_i` are independent in `G/pG` if and only if `(γ, G)` is a union base pair. This is Lemma 5.1.2.
* `Singularity.UnionBase.isUnionBasePair_of_valueGroup`: the hypothesis of Target T2 (`Singularity.LocalUniformizationTameCorankOne`) on the value group gives a union base pair.

The group lemma (Lemma 5.2.2 of the handbook). Let `(γ, G)` be a union base pair and let `q = p ^ E`.

* `Singularity.IsUnionBasePair.eq_sup_pow` and `Singularity.IsUnionBasePair.inf_pow_eq` (part 1): `G = Λ + p^E G` and `Λ ∩ p^E G = p^E Λ`.
* `Singularity.IsUnionBasePair.bijective_quotientPowNsmulMap` and `Singularity.IsUnionBasePair.card_quotient_pow` (part 2): the map `Λ/p^E Λ → G/p^E G` is bijective, and `G/p^E G` has `p ^ (E m)` elements, where `m` is the number of elements of `ι`.
* `Singularity.IsUnionBasePair.comap_pow_eq_sup` and `Singularity.IsUnionBasePair.comap_pow_inf_eq` (part 3): `p^{-E} G = p^{-E} Λ + G` and `p^{-E} Λ ∩ G = Λ`. Here `p^{-E} H` is the set of `x ∈ M` with `p^E • x ∈ H`.
* `Singularity.IsUnionBasePair.eq_zero_of_forall_mem_pow` (part 4): `⋂_n p^n G = 0`.
* `Singularity.IsUnionBasePair.exists_eq_pow_nsmul` and `Singularity.IsUnionBasePair.eq_of_pow_nsmul_eq` (part 5): each `ε ≠ 0` in `G` is `p^n δ` with `δ ∈ G \ pG`, and `n` and `δ` are unique.
* `Singularity.IsUnionBasePair.inf_pow_eq_of_le` (part 6, the saturation of a level): for each group `G₁` with `Λ ⊆ G₁ ⊆ G`, `G₁ ∩ p^E G = p^E G₁`.

The pairs of the chapter (Lemma 5.2.3 of the handbook).

* `Singularity.IsUnionBasePair.of_le` (part 1): `(γ, G₁)` is a union base pair for each `G₁` with `Λ ⊆ G₁ ⊆ G`.
* `Singularity.IsUnionBasePair.sup_zmultiples` (part 2): `(γ, G + ℤ λ)` is a union base pair when `d • λ ∈ G` for some `d` prime to `p`.
* `Singularity.IsUnionBasePair.comap_nsmul` (part 3): in a vector space over `ℚ`, `(γ / n, n^{-1} G)` is a union base pair for each `n ≥ 1`.

## The proof

The proofs follow the handbook and the research notes, stage T2.1, Lemmas 4.1 to 4.3 and A2 to A9. The key step is the saturation (4.1) of the notes: if `p • a = ∑ c_i γ_i`, then the independence modulo `p` gives `p ∣ c_i`, and `p • (a - ∑ (c_i / p) γ_i) = 0`, so `a ∈ Λ` because `G` has no torsion. The same argument with `a = 0` and an induction on `n` gives `p^n ∣ c_i` for each relation `∑ c_i γ_i = 0`, so `c_i = 0`. For `a ∈ G` the family `a, γ_1, …, γ_m` has `m + 1` elements, so it is not independent, and a relation gives `n • a ∈ Λ` with `n ≠ 0`. Write `n = p^e N` with `p ∤ N`. The saturation `e` times gives `N • a ∈ Λ`. The other statements come from the lemma of Bezout in `Singularity.Valuation.PrimeToPLattice`. For part 4, let `N • ε ∈ Λ` with `N` prime to `p`. Then `N • ε ∈ Λ ∩ p^n G = p^n Λ` for each `n`, so each coordinate of `N • ε` is divisible by each `p^n`, and `N • ε = 0`.

## What is not proved

* Lemma 5.2.2, part 6, the existence of a chain of finitely generated levels with the union `G`, is not proved. Only the saturation of a level is proved.
* Lemma 5.2.2, part 7 (the bound `n^m` on the order of `G/nG`) is not proved.
* The positivity of the `γ_i` (Definition 5.2.1, part 1) is not formalized.
* This file does not prove Target T2 or Target T3 of the milestone HR2. They are proved in Lean in `Singularity/Valuation/T2Proof.lean` and `Singularity/Valuation/T3Main.lean`.

## References

* Volume 9, Lemma 3.55.6, Lemma 5.1.2, Definition 5.2.1, Lemma 5.2.2 and Lemma 5.2.3 of the singularity handbook.
* The research notes on T2 and T3 (v2), stage T2.1, and the audit of the foundation, Part I, item 3.
-/

open Submodule

namespace Singularity

namespace UnionBase

variable {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι]

/-- The lattice `Λ = ∑ ℤ γ_i` of a family `γ`, as an additive subgroup. -/
def lattice (γ : ι → M) : AddSubgroup M :=
  (span ℤ (Set.range γ)).toAddSubgroup

theorem mem_lattice_iff {γ : ι → M} {a : M} :
    a ∈ lattice γ ↔ ∃ c : ι → ℤ, ∑ i, c i • γ i = a := by
  rw [lattice, Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun]

omit [Fintype ι] in
theorem mem_lattice (γ : ι → M) (i : ι) : γ i ∈ lattice γ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- A subgroup that contains each `γ_i` contains the lattice of `γ`. -/
theorem lattice_le {γ : ι → M} {H : AddSubgroup M} (h : ∀ i, γ i ∈ H) : lattice γ ≤ H := by
  intro a ha
  obtain ⟨c, rfl⟩ := mem_lattice_iff.mp ha
  exact sum_mem fun i _ => H.zsmul_mem (h i) _

section Independent

variable [HasUniqueDiv M] {p : ℕ} {γ : ι → M}

/-- **The saturation of the lattice** (the research notes, stage T2.1, (4.1), and Lemma 3.55.6, part 2, of the handbook). Let the classes of the `γ_i` be independent modulo `p`, with `p ≠ 0`. If `p • a ∈ Λ`, then `a ∈ Λ`. -/
theorem mem_lattice_of_nsmul_mem (hp : p ≠ 0) (hγ : IsIndependentModP p γ) {a : M}
    (ha : p • a ∈ lattice γ) : a ∈ lattice γ := by
  obtain ⟨c, hc⟩ := mem_lattice_iff.mp ha
  have hdvd := hγ c a hc
  choose e he using hdvd
  have h1 : p • ∑ i, e i • γ i = p • a := by
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, mul_zsmul, natCast_zsmul, smul_comm]
  rw [← nsmul_right_injective hp h1]
  exact mem_lattice_iff.mpr ⟨e, rfl⟩

/-- The saturation for a power of `p`: if `p ^ e • a ∈ Λ`, then `a ∈ Λ`. -/
theorem mem_lattice_of_pow_nsmul_mem (hp : p ≠ 0) (hγ : IsIndependentModP p γ) (e : ℕ)
    {a : M} (ha : p ^ e • a ∈ lattice γ) : a ∈ lattice γ := by
  induction e generalizing a with
  | zero => simpa using ha
  | succ e ih =>
    apply ih
    apply mem_lattice_of_nsmul_mem hp hγ
    rwa [← mul_nsmul, ← pow_succ]

/-- Each relation `∑ c_i γ_i = 0` has `p ^ n ∣ c_i` for each `n`. -/
theorem pow_dvd_of_sum_eq_zero (hp : p ≠ 0) (hγ : IsIndependentModP p γ) (n : ℕ) :
    ∀ c : ι → ℤ, ∑ i, c i • γ i = 0 → ∀ i, (p : ℤ) ^ n ∣ c i := by
  induction n with
  | zero => intro c _ i; simp
  | succ n ih =>
    intro c hc i
    have hdvd := hγ c 0 (by rw [hc, smul_zero])
    choose e he using hdvd
    have h1 : ∑ i, e i • γ i = 0 := by
      apply nsmul_right_injective hp
      dsimp only
      rw [smul_zero, ← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, mul_zsmul, natCast_zsmul, smul_comm]
    rw [he i, pow_succ']
    exact mul_dvd_mul_left _ (ih e h1 i)

/-- **Independence modulo `p` gives independence over `ℤ`** (Lemma 3.55.6, part 1, of the handbook, and the research notes, stage T2.1, Lemma 4.1). Let `p` be at least `2` and let `M` have no torsion. If the classes of the `γ_i` in `M/pM` are linearly independent over `F_p`, then the `γ_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_of_isIndependentModP (hp : 2 ≤ p) (hγ : IsIndependentModP p γ) :
    LinearIndependent ℤ γ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := pow_dvd_of_sum_eq_zero (by omega) hγ (c i).natAbs c hc i
  by_contra hne
  have hlt : (c i).natAbs < ((p : ℤ) ^ (c i).natAbs).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.lt_pow_self hp
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hlt)

omit [HasUniqueDiv M] in
/-- If `M` has rank over `ℤ` at most the number of elements of `ι` and `γ` is linearly independent, then for each `a` there is `n ≠ 0` with `n • a ∈ Λ`. -/
theorem exists_nsmul_mem_lattice (hli : LinearIndependent ℤ γ)
    (hrank : Module.rank ℤ M ≤ Fintype.card ι) (a : M) :
    ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ lattice γ := by
  classical
  let f : Option ι → M := fun o => o.elim a γ
  have hf : ¬ LinearIndependent ℤ f := by
    intro h
    have h2 := h.cardinal_lift_le_rank.trans (Cardinal.lift_le.mpr hrank)
    simp only [Cardinal.mk_fintype, Fintype.card_option, Cardinal.lift_natCast,
      Nat.cast_le] at h2
    omega
  rw [Fintype.not_linearIndependent_iff] at hf
  obtain ⟨c, hc, i, hi⟩ := hf
  rw [Fintype.sum_option] at hc
  change c none • a + ∑ i, c (some i) • γ i = 0 at hc
  have hnone : c none ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hc
    have h3 := Fintype.linearIndependent_iff.mp hli (fun j => c (some j)) hc
    cases i with
    | none => exact hi h0
    | some j => exact hi (h3 j)
  have hmem : c none • a ∈ lattice γ := by
    rw [eq_neg_of_add_eq_zero_left hc]
    refine neg_mem (mem_lattice_iff.mpr ⟨fun j => c (some j), rfl⟩)
  refine ⟨(c none).natAbs, Int.natAbs_ne_zero.mpr hnone, ?_⟩
  rcases Int.natAbs_eq (c none) with h | h
  · rw [h, natCast_zsmul] at hmem
    exact hmem
  · rw [h, neg_smul, neg_mem_iff, natCast_zsmul] at hmem
    exact hmem

/-- **The orders in `G/Λ` are prime to `p`** (Lemma 3.55.6, part 2, of the handbook, and the research notes, stage T2.1, Lemma 4.3). Let `p` be a prime, let `M` have no torsion and rank over `ℤ` at most the number of elements of `ι`, and let the classes of the `γ_i` be independent modulo `p`. Then for each `a ∈ M` there is `N` prime to `p` with `N • a ∈ Λ`. -/
theorem primeToPDenominators_of_isIndependentModP (hp : p.Prime) (hγ : IsIndependentModP p γ)
    (hrank : Module.rank ℤ M ≤ Fintype.card ι) :
    PrimeToPDenominators p (lattice γ) ⊤ := by
  intro a _
  obtain ⟨n, hn, hna⟩ :=
    exists_nsmul_mem_lattice (linearIndependent_of_isIndependentModP hp.two_le hγ) hrank a
  obtain ⟨e, N, hpN, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
  refine ⟨N, (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)), ?_⟩
  apply mem_lattice_of_pow_nsmul_mem hp.ne_zero hγ e
  rwa [← mul_nsmul']

end Independent

/-- The converse of Lemma 5.1.2: if `γ` is linearly independent over `ℤ` and each element of `M/Λ` has an order prime to `p`, then the classes of the `γ_i` in `M/pM` are independent. The number `p` need not be a prime. -/
theorem isIndependentModP_of_primeToPDenominators {p : ℕ} {γ : ι → M}
    (hli : LinearIndependent ℤ γ) (hH : PrimeToPDenominators p (lattice γ) ⊤) :
    IsIndependentModP p γ := by
  intro c h hc i
  obtain ⟨N, hNp, hN⟩ := hH h (AddSubgroup.mem_top h)
  obtain ⟨b, hb⟩ := mem_lattice_iff.mp hN
  have h1 : ∑ j, ((N : ℤ) * c j) • γ j = ∑ j, ((p : ℤ) * b j) • γ j := by
    simp only [mul_zsmul, ← Finset.smul_sum, hc, hb, natCast_zsmul]
    rw [smul_comm]
  have h2 : ∀ j, (N : ℤ) * c j = (p : ℤ) * b j := by
    intro j
    have := Fintype.linearIndependent_iff.mp hli (fun j => (N : ℤ) * c j - (p : ℤ) * b j)
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) j
    exact sub_eq_zero.mp this
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp hNp)
  exact hcop.dvd_of_dvd_mul_left ⟨b i, by rw [← h2 i, mul_comm]⟩

end UnionBase

open UnionBase

/-- **A union base pair** (Definition 5.2.1 of the handbook, without the positivity of the `γ_i`). The family `γ` is linearly independent over `ℤ`, each `γ_i` is in `G`, and for each `a ∈ G` there is `N` prime to `p` with `N • a` in the lattice `Λ = ∑ ℤ γ_i`. -/
structure IsUnionBasePair {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι] (p : ℕ)
    (γ : ι → M) (G : AddSubgroup M) : Prop where
  linearIndependent : LinearIndependent ℤ γ
  mem : ∀ i, γ i ∈ G
  primeToP : PrimeToPDenominators p (lattice γ) G

namespace UnionBase

variable {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι]

/-- **The choice of the monomials** (Lemma 5.1.2 of the handbook). Let `p` be a prime and let `M` have no torsion and rank over `ℤ` at most the number of elements of `ι`. Then the classes of the `γ_i` in `M/pM` are linearly independent over `F_p` if and only if `(γ, M)` is a union base pair: the `γ_i` are linearly independent over `ℤ`, and each element of `M/Λ` has an order prime to `p`. -/
theorem isUnionBasePair_top_iff [HasUniqueDiv M] {p : ℕ} (hp : p.Prime) {γ : ι → M}
    (hrank : Module.rank ℤ M ≤ Fintype.card ι) :
    IsUnionBasePair p γ ⊤ ↔ IsIndependentModP p γ :=
  ⟨fun h => isIndependentModP_of_primeToPDenominators h.linearIndependent h.primeToP,
    fun h => ⟨linearIndependent_of_isIndependentModP hp.two_le h, fun _ => AddSubgroup.mem_top _,
      primeToPDenominators_of_isIndependentModP hp h hrank⟩⟩

/-- **The hypothesis of Target T2 gives a union base pair.** Let `V` be a valuation subring with rational rank `r` (`Singularity.rationalRank`), and let `g : Fin r → Γ` be independent modulo the prime `p` in the value group `Γ`, as in `Singularity.LocalUniformizationTameCorankOne`. Then `(g, Γ)` is a union base pair. -/
theorem isUnionBasePair_of_valueGroup {K : Type*} [Field K] (V : ValuationSubring K) {p r : ℕ}
    (hp : p.Prime) (hr : rationalRank V = r) {g : Fin r → Additive V.ValueGroupˣ}
    (hg : IsIndependentModP p g) : IsUnionBasePair p g ⊤ := by
  refine (isUnionBasePair_top_iff hp ?_).mpr hg
  rw [← rationalRank_eq_rank_int, hr, Fintype.card_fin]

/-- A group `L ≅ ℤ^ι` has `L/qL` with `q ^ m` elements, where `m` is the number of elements of `ι` and `q ≠ 0`. -/
theorem nat_card_quotient_nsmul_of_addEquiv {L : Type*} [AddCommGroup L] (e : L ≃+ (ι → ℤ))
    {q : ℕ} (hq : q ≠ 0) :
    Nat.card (L ⧸ (nsmulAddMonoidHom (α := L) q).range) = q ^ Fintype.card ι := by
  have : NeZero q := ⟨hq⟩
  let π : L →+ (ι → ZMod q) := (AddMonoidHom.pi fun i =>
    (Int.castAddHom (ZMod q)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)).comp e.toAddMonoidHom
  have hπ : ∀ x i, π x i = ((e x i : ℤ) : ZMod q) := fun _ _ => rfl
  have hsurj : Function.Surjective π := by
    intro f
    refine ⟨e.symm (fun i => ((f i).val : ℤ)), ?_⟩
    funext i
    rw [hπ, e.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : π.ker = (nsmulAddMonoidHom (α := L) q).range := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hx
      have hd : ∀ i, (q : ℤ) ∣ e x i := fun i => by
        have := congrFun hx i
        rw [hπ, Pi.zero_apply] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
      choose y hy using hd
      refine ⟨e.symm y, e.injective ?_⟩
      rw [nsmulAddMonoidHom_apply, map_nsmul, e.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, hy i, nsmul_eq_mul]
    · rintro ⟨y, rfl⟩
      funext i
      rw [hπ, nsmulAddMonoidHom_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

end UnionBase

namespace IsUnionBasePair

variable {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι] {p : ℕ} {γ : ι → M}
  {G : AddSubgroup M}

/-- The lattice of a union base pair is in `G`. -/
theorem lattice_le (h : IsUnionBasePair p γ G) : lattice γ ≤ G :=
  UnionBase.lattice_le h.mem

/-- **Lemma 5.2.2, part 1, the first claim**: `G = Λ + p^E G`. -/
theorem eq_sup_pow (h : IsUnionBasePair p γ G) (E : ℕ) :
    G = lattice γ ⊔ G.map (nsmulAddMonoidHom (p ^ E)) :=
  h.primeToP.eq_sup_map_pow_nsmul h.lattice_le E

/-- **Lemma 5.2.2, part 1, the second claim**: `Λ ∩ p^E G = p^E Λ`. -/
theorem inf_pow_eq (h : IsUnionBasePair p γ G) (E : ℕ) :
    lattice γ ⊓ G.map (nsmulAddMonoidHom (p ^ E)) = (lattice γ).map (nsmulAddMonoidHom (p ^ E)) :=
  h.primeToP.inf_map_pow_nsmul h.lattice_le E

/-- **Lemma 5.2.2, part 2, the isomorphism**: the inclusion gives a bijection `Λ/p^E Λ → G/p^E G`. -/
theorem bijective_quotientPowNsmulMap (h : IsUnionBasePair p γ G) (E : ℕ) :
    Function.Bijective (quotientPowNsmulMap p E h.lattice_le) :=
  h.primeToP.bijective_quotientPowNsmulMap h.lattice_le E

/-- **Lemma 5.2.2, part 2, the order**: `G/p^E G ≅ (ℤ/p^E)^m` has `p ^ (E m)` elements, where `m` is the number of elements of `ι`. -/
theorem card_quotient_pow (h : IsUnionBasePair p γ G) (hp : p ≠ 0) (E : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (p ^ E)).range) = p ^ (E * Fintype.card ι) := by
  rw [← Nat.card_eq_of_bijective _ (h.bijective_quotientPowNsmulMap E),
    UnionBase.nat_card_quotient_nsmul_of_addEquiv (L := lattice γ)
      (Module.Basis.span h.linearIndependent).equivFun.toAddEquiv (pow_ne_zero E hp), ← pow_mul]

/-- **Lemma 5.2.3, part 1**: for each group `G₁` with `Λ ⊆ G₁ ⊆ G`, `(γ, G₁)` is a union base pair. -/
theorem of_le (h : IsUnionBasePair p γ G) {G₁ : AddSubgroup M} (hΛ : lattice γ ≤ G₁)
    (hG : G₁ ≤ G) : IsUnionBasePair p γ G₁ :=
  ⟨h.linearIndependent, fun i => hΛ (UnionBase.mem_lattice γ i), fun a ha => h.primeToP a (hG ha)⟩

/-- A group `G₁` with `Λ ⊆ G₁` has the denominators of `G` prime to `p`: for each `a ∈ G` there is `N` prime to `p` with `N • a ∈ G₁`. -/
theorem primeToP_of_le (h : IsUnionBasePair p γ G) {G₁ : AddSubgroup M} (hΛ : lattice γ ≤ G₁) :
    PrimeToPDenominators p G₁ G := fun a ha => by
  obtain ⟨N, hN, hNa⟩ := h.primeToP a ha
  exact ⟨N, hN, hΛ hNa⟩

/-- **Lemma 5.2.2, part 6, the saturation of a level**: for each group `G₁` with `Λ ⊆ G₁ ⊆ G`, `G₁ ∩ p^E G = p^E G₁`. The handbook proves it for `E = 1`. -/
theorem inf_pow_eq_of_le (h : IsUnionBasePair p γ G) {G₁ : AddSubgroup M}
    (hΛ : lattice γ ≤ G₁) (hG : G₁ ≤ G) (E : ℕ) :
    G₁ ⊓ G.map (nsmulAddMonoidHom (p ^ E)) = G₁.map (nsmulAddMonoidHom (p ^ E)) :=
  (h.primeToP_of_le hΛ).inf_map_pow_nsmul hG E

/-- **Lemma 5.2.2, part 3, the first claim**: `p^{-E} G = p^{-E} Λ + G`, where `p^{-E} H` is the set of `x ∈ M` with `p^E • x ∈ H`. -/
theorem comap_pow_eq_sup (h : IsUnionBasePair p γ G) (E : ℕ) :
    G.comap (nsmulAddMonoidHom (p ^ E)) = (lattice γ).comap (nsmulAddMonoidHom (p ^ E)) ⊔ G := by
  refine le_antisymm (fun x hx => ?_) (sup_le (AddSubgroup.comap_mono h.lattice_le) ?_)
  · obtain ⟨b, hb, c, hc, e⟩ := h.primeToP.exists_eq_add_pow_nsmul E hx
    have hxc : x = (x - c) + c := by abel
    rw [hxc]
    refine AddSubgroup.add_mem_sup ?_ hc
    change p ^ E • (x - c) ∈ lattice γ
    have e' : p ^ E • x = b + p ^ E • c := e
    have : p ^ E • (x - c) = b := by
      rw [smul_sub, e']
      abel
    rw [this]
    exact hb
  · intro x hx
    exact G.nsmul_mem hx _

/-- **Lemma 5.2.2, part 3, the second claim**: `p^{-E} Λ ∩ G = Λ`. -/
theorem comap_pow_inf_eq (h : IsUnionBasePair p γ G) (E : ℕ) :
    (lattice γ).comap (nsmulAddMonoidHom (p ^ E)) ⊓ G = lattice γ := by
  refine le_antisymm (fun x ⟨hx, hxG⟩ => h.primeToP.mem_of_pow_nsmul_mem E hxG hx)
    (le_inf (fun x hx => (lattice γ).nsmul_mem hx _) h.lattice_le)

/-- An element of the lattice in each `p^n Λ` is `0`. -/
theorem eq_zero_of_forall_mem_pow_lattice (h : IsUnionBasePair p γ G) (hp : 2 ≤ p) {x : M}
    (hx : ∀ n : ℕ, x ∈ (lattice γ).map (nsmulAddMonoidHom (p ^ n))) : x = 0 := by
  obtain ⟨c, rfl⟩ := mem_lattice_iff.mp (by simpa using hx 0)
  have hc : ∀ n i, (p : ℤ) ^ n ∣ c i := by
    intro n i
    obtain ⟨y, hy, hyx⟩ := hx n
    obtain ⟨b, rfl⟩ := mem_lattice_iff.mp hy
    have h1 : ∑ j, ((p : ℤ) ^ n * b j) • γ j = ∑ j, c j • γ j := by
      rw [← hyx, nsmulAddMonoidHom_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
    have := Fintype.linearIndependent_iff.mp h.linearIndependent
      (fun j => (p : ℤ) ^ n * b j - c j)
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) i
    exact ⟨b i, (sub_eq_zero.mp this).symm⟩
  have hc0 : ∀ i, c i = 0 := by
    intro i
    by_contra hne
    have hlt : (c i).natAbs < ((p : ℤ) ^ (c i).natAbs).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.lt_pow_self hp
    exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hc _ i) hlt)
  simp [hc0]

/-- **Lemma 5.2.2, part 4**: `⋂_n p^n G = 0`. If `x ∈ p^n G` for each `n`, then `x = 0`. -/
theorem eq_zero_of_forall_mem_pow [HasUniqueDiv M] (h : IsUnionBasePair p γ G)
    (hp : p.Prime) {x : M} (hx : ∀ n : ℕ, x ∈ G.map (nsmulAddMonoidHom (p ^ n))) : x = 0 := by
  have hxG : x ∈ G := by simpa using hx 0
  obtain ⟨N, hNp, hN⟩ := h.primeToP x hxG
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.coprime_zero_left p |>.mp hNp)
  have h1 : N • x = 0 := by
    refine h.eq_zero_of_forall_mem_pow_lattice hp.two_le fun n => ?_
    rw [← h.inf_pow_eq n]
    refine ⟨hN, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx n
    exact ⟨N • y, G.nsmul_mem hy _, by simp [smul_comm N]⟩
  exact (nsmul_eq_zero_iff_right hN0).mp h1

/-- **Lemma 5.2.2, part 5, the existence**: each `ε ≠ 0` in `G` is `p^n • δ` with `δ ∈ G` and `δ ∉ pG`. -/
theorem exists_eq_pow_nsmul [HasUniqueDiv M] (h : IsUnionBasePair p γ G) (hp : p.Prime)
    {ε : M} (hε : ε ∈ G) (hε0 : ε ≠ 0) :
    ∃ n : ℕ, ∃ δ ∈ G, δ ∉ G.map (nsmulAddMonoidHom p) ∧ ε = p ^ n • δ := by
  classical
  have hex : ∃ n : ℕ, ε ∉ G.map (nsmulAddMonoidHom (p ^ (n + 1))) := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    refine hε0 (h.eq_zero_of_forall_mem_pow hp fun n => ?_)
    cases n with
    | zero => simpa using hε
    | succ n => exact hne n
  obtain ⟨n, hn, hmin⟩ : ∃ n, ε ∉ G.map (nsmulAddMonoidHom (p ^ (n + 1))) ∧
      ∀ m < n, ε ∈ G.map (nsmulAddMonoidHom (p ^ (m + 1))) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hmem : ε ∈ G.map (nsmulAddMonoidHom (p ^ n)) := by
    rcases n with _ | m
    · simpa using hε
    · exact hmin m (Nat.lt_succ_self m)
  obtain ⟨δ, hδ, rfl⟩ := hmem
  refine ⟨n, δ, hδ, ?_, rfl⟩
  rintro ⟨η, hη, rfl⟩
  refine hn ⟨η, hη, ?_⟩
  show p ^ (n + 1) • η = p ^ n • p • η
  rw [pow_succ, mul_nsmul']

/-- **Lemma 5.2.2, part 5, the uniqueness**: if `p^n • δ = p^{n'} • δ'` with `δ, δ' ∈ G \ pG`, then `n = n'` and `δ = δ'`. -/
theorem eq_of_pow_nsmul_eq [HasUniqueDiv M] (hp : p.Prime) {n n' : ℕ} {δ δ' : M}
    (hδ : δ ∈ G) (hδ' : δ' ∈ G) (hδp : δ ∉ G.map (nsmulAddMonoidHom p))
    (hδp' : δ' ∉ G.map (nsmulAddMonoidHom p)) (he : p ^ n • δ = p ^ n' • δ') :
    n = n' ∧ δ = δ' := by
  have key : ∀ {a b : ℕ} {x y : M}, y ∈ G → x ∉ G.map (nsmulAddMonoidHom p) →
      p ^ a • x = p ^ b • y → a < b → False := by
    intro a b x y hy hx hxy hab
    apply hx
    refine ⟨p ^ (b - a - 1) • y, G.nsmul_mem hy _, ?_⟩
    apply nsmul_right_injective (pow_ne_zero a hp.ne_zero)
    simp only [nsmulAddMonoidHom_apply]
    rw [hxy, ← mul_nsmul', ← mul_nsmul', ← pow_succ, ← pow_add,
      show a + 1 + (b - a - 1) = b by omega]
  have hnn : n = n' := by
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · exact (key hδ' hδp he hlt).elim
    · exact heq
    · exact (key hδ hδp' he.symm hgt).elim
  subst hnn
  exact ⟨rfl, nsmul_right_injective (pow_ne_zero n hp.ne_zero) he⟩

/-- **Lemma 5.2.3, part 2**: let `λ ∈ M` with `d • λ ∈ G` for some `d` prime to `p`. Then `(γ, G + ℤ λ)` is a union base pair. -/
theorem sup_zmultiples (h : IsUnionBasePair p γ G) {lam : M} {d : ℕ} (hd : d.Coprime p)
    (hdl : d • lam ∈ G) : IsUnionBasePair p γ (G ⊔ AddSubgroup.zmultiples lam) := by
  refine ⟨h.linearIndependent, fun i => AddSubgroup.mem_sup_left (h.mem i), fun a ha => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp ha
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  have h1 : d • (y + j • lam) ∈ G := by
    rw [smul_add, smul_comm]
    exact G.add_mem (G.nsmul_mem hy _) (G.zsmul_mem hdl _)
  obtain ⟨N, hN, hNa⟩ := h.primeToP _ h1
  exact ⟨N * d, Nat.Coprime.mul_left hN hd, by rwa [mul_nsmul']⟩

/-- **Lemma 5.2.3, part 3**: let `M` be a vector space over `ℚ` and let `n ≠ 0`. Then `(γ / n, n^{-1} G)` is a union base pair. Here `n^{-1} G` is the set of `x` with `n • x ∈ G`. -/
theorem comap_nsmul {M : Type*} [AddCommGroup M] [Module ℚ M] {G : AddSubgroup M} {γ : ι → M}
    (h : IsUnionBasePair p γ G) {n : ℕ} (hn : n ≠ 0) :
    IsUnionBasePair p (fun i => (n : ℚ)⁻¹ • γ i) (G.comap (nsmulAddMonoidHom n)) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∀ y : M, n • ((n : ℚ)⁻¹ • y) = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have h2 : ∀ y : M, (n : ℚ)⁻¹ • (n • y) = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hsum : ∀ c : ι → ℤ, ∑ i, c i • γ i = n • ∑ i, c i • ((n : ℚ)⁻¹ • γ i) := fun c => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm n (c i), h1]
  refine ⟨?_, fun i => ?_, fun x hx => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp h.linearIndependent c
    rw [hsum, hc, smul_zero]
  · change n • ((n : ℚ)⁻¹ • γ i) ∈ G
    rw [h1]
    exact h.mem i
  · obtain ⟨N, hN, hNx⟩ := h.primeToP _ (AddSubgroup.mem_comap.mp hx)
    obtain ⟨c, hc⟩ := mem_lattice_iff.mp hNx
    refine ⟨N, hN, mem_lattice_iff.mpr ⟨c, ?_⟩⟩
    rw [← h2 (∑ i, c i • ((n : ℚ)⁻¹ • γ i)), ← hsum, hc, nsmulAddMonoidHom_apply,
      smul_comm N n x, h2]

end IsUnionBasePair

end Singularity
