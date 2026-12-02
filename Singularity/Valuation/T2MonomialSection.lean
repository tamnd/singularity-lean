/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2CoherentMonomials

/-!
# The monomials of Target T2 in the henselization

This file is a step to Target T2 of the milestone HR2 (issue #580). It proves the hypothesis `Singularity.T2Assembly.MonomialSection p r` of `Singularity.T2Assembly.T2Hypotheses`. This is Lemma 3.55.11 of Volume 9 of the handbook (the monomials) in the setting of Section 5.4. Target T2 is not proved here: the other hypotheses of `Singularity.T2Assembly.T2Hypotheses` stay open.

## The statement

Let `(k, K, V)` be the data of Target T2, let `Ω` be an algebraic closure of `K`, and let `W` be a valuation subring of `Ω` with `W ∩ K = V`. Let `x_1, ..., x_r ∈ K` have values `g_1, ..., g_r` that are independent modulo `p`. Then there is a homomorphism `φ` from the value group `G` of `V` to `Ωˣ` with `v(φ(g)) = g`, `φ(g_i) = x_i` and `φ(g) ∈ K^h`.

## The proof

1. **The map of value groups.** The map `a ↦ w(a)` on `Kˣ` has the same kernel as `a ↦ v(a)`, because `W ∩ K = V`. So it gives an injective homomorphism `ι` from `G` to the value group of `W` (`exists_valueGroup_monoidHom`).
2. **The lattice.** The values `g_i` are linearly independent over `ℤ`, and for each `a ∈ G` there is `N` with `N • a` in the lattice `Λ = ∑ ℤ g_i` and `N ≠ 0` in `k` (`linearIndependent_of_charP`, `exists_nsmul_mem_lattice_of_charP`). If `p` is a prime, `N` is prime to `p` (Lemma 3.55.6 of the handbook). If `p = 0`, each `N > 0` is a unit in `k`.
3. **The roots in `K^h`.** The valuation ring of `K^h` is henselian (`Singularity.isHenselizationIn_henselization`). By the density of `K` in `K^h` (Lemma 4.5.1), each element `u` of `K^h` of value `1` is near an element `e` of `k`. So `u` has a `d`-th root in `K^h` for each `d ≠ 0` in `k`, by the henselian property for `X ^ d - u` at a `d`-th root of `e` (`exists_pow_eq_of_mem_henselization`).
4. **The monomials.** The monomials `∏ x_i ^ n_i` form a coherent system on `ι(Λ)` (`Singularity.CoherentMonomials.exists_isMonomialSection_lattice`). The roots of step 3 extend it to `ι(G)` (`Singularity.CoherentMonomials.exists_isMonomialSection_of_forall_nsmul_mem`). The composite with `ι` is `φ`.

The handbook proves Lemma 3.55.11 with a decomposition `χ = χ₁ χ₂` of a unit valued character. The proof here needs only the `d`-th roots of the units of value `1`. The proof does not use that the value group is finitely generated, and it holds for `p = 0` as well.

## Main results

* `exists_valueGroup_monoidHom`: the injective map of value groups for `W ∩ K = V`.
* `exists_pow_eq_of_mem_henselization`: the `d`-th roots of the elements of value `1` of `K^h`.
* `exists_isMonomialMap`: Lemma 3.55.11 in the setting of Target T2.
* `monomialSection_holds`: the hypothesis `Singularity.T2Assembly.MonomialSection p r` holds.

## What is not proved

* The other thirteen hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Lemma 3.55.6, Lemma 3.55.10, Lemma 3.55.11, Lemma 4.5.1 and Section 5.4.
* The research notes on T2 and T3 (v2), stage T2.2.
-/

open IsLocalRing IntermediateField

namespace Singularity

namespace T2MonomialSection

universe u

open T1DescentAssembly T2Assembly CoherentMonomials UnionBase

section ValueGroup

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring K}
  {W : ValuationSubring Ω}

/-- **The map of value groups.** Let `W ∩ K = V`. Then there is an injective homomorphism `ι` from the value group of `V` to the value group of `W` with `ι(v(a)) = w(a)` for each `a ∈ K`. The map `a ↦ w(a)` on `Kˣ` has the kernel `Vˣ`, which is the kernel of `a ↦ v(a)`. -/
theorem exists_valueGroup_monoidHom (hW : W.comap (algebraMap K Ω) = V) :
    ∃ ι : V.ValueGroupˣ →* W.ValueGroupˣ, Function.Injective ι ∧
      ∀ (u : V.ValueGroupˣ) (a : K), V.valuation a = u →
        W.valuation (algebraMap K Ω a) = ι u := by
  let α : Kˣ →* V.ValueGroupˣ := Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom
  let β : Kˣ →* W.ValueGroupˣ :=
    Units.map (W.valuation.toMonoidWithZeroHom.toMonoidHom.comp (algebraMap K Ω).toMonoidHom)
  have hα : Function.Surjective α := by
    intro u
    obtain ⟨a, ha⟩ := V.valuation_surjective u
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [← ha, map_zero])
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩
  have hαβ : ∀ y : Kˣ, α y = 1 ↔ β y = 1 := by
    intro y
    have e1 : α y = 1 ↔ V.valuation (y : K) = 1 := Units.ext_iff
    have e2 : β y = 1 ↔ W.valuation (algebraMap K Ω y) = 1 := Units.ext_iff
    rw [e1, e2]
    exact valuation_eq_one_iff_of_comap_eq hW _
  let ι : V.ValueGroupˣ →* W.ValueGroupˣ :=
    (QuotientGroup.lift α.ker β fun y hy => (hαβ y).1 hy).comp
      (QuotientGroup.quotientKerEquivOfSurjective α hα).symm.toMonoidHom
  have hι : ∀ y : Kˣ, ι (α y) = β y := by
    intro y
    have h : (QuotientGroup.quotientKerEquivOfSurjective α hα).symm (α y) = (y : Kˣ ⧸ α.ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    simp only [ι, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
    rfl
  refine ⟨ι, (injective_iff_map_eq_one ι).2 fun u hu => ?_, fun u a ha => ?_⟩
  · obtain ⟨y, rfl⟩ := hα u
    rw [hι] at hu
    exact (hαβ y).2 hu
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [← ha, map_zero])
    have h1 : α (Units.mk0 a ha0) = u := Units.ext ha
    rw [← h1, hι]
    rfl

end ValueGroup

section Lattice

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {n : Type*} [Fintype n]

/-- A homomorphism maps the lattice of `γ` into the lattice of the images. -/
theorem map_mem_lattice (f : M →+ M') {γ : n → M} {a : M} (ha : a ∈ lattice γ) :
    f a ∈ lattice (fun i => f (γ i)) := by
  obtain ⟨c, rfl⟩ := mem_lattice_iff.mp ha
  exact mem_lattice_iff.mpr ⟨c, by simp only [map_sum, map_zsmul]⟩

variable (k : Type*) [Field k] {K : Type*} [Field K] {V : ValuationSubring K} {p r : ℕ}
  [CharP k p]

include k in
/-- **The values are independent over `ℤ`** (Lemma 3.55.6, part 1, of the handbook). Let `p` be the characteristic of a field `k`. If `g` is independent modulo `p` in the value group, then `g` is linearly independent over `ℤ`. For `p = 0` this is the definition. -/
theorem linearIndependent_of_charP {g : Fin r → Additive V.ValueGroupˣ}
    (hg : IsIndependentModP p g) : LinearIndependent ℤ g := by
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · exact linearIndependent_of_isIndependentModP hp.two_le hg
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa using hg c 0 (by rw [hc, smul_zero]) i

/-- **The orders modulo the lattice** (Lemma 3.55.6, part 2, of the handbook). Let `p` be the characteristic of a field `k`, let `V` have rational rank `r`, and let `g : Fin r → G` be independent modulo `p`. Then for each `a ∈ G` there is `N` with `N ≠ 0` in `k` and `N • a` in the lattice `∑ ℤ g_i`. -/
theorem exists_nsmul_mem_lattice_of_charP (hr : rationalRank V = r)
    {g : Fin r → Additive V.ValueGroupˣ} (hg : IsIndependentModP p g) (a : Additive V.ValueGroupˣ) :
    ∃ N : ℕ, (N : k) ≠ 0 ∧ N • a ∈ lattice g := by
  have hrank : Module.rank ℤ (Additive V.ValueGroupˣ) ≤ Fintype.card (Fin r) := by
    rw [← rationalRank_eq_rank_int, hr, Fintype.card_fin]
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · obtain ⟨N, hNp, hN⟩ := primeToPDenominators_of_isIndependentModP hp hg hrank a
      (AddSubgroup.mem_top a)
    refine ⟨N, fun h => ?_, hN⟩
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hp.one_lt.ne' ((Nat.coprime_self p).mp (Nat.Coprime.coprime_dvd_left h hNp))
  · have := CharP.charP_to_charZero k
    obtain ⟨N, hN, hNa⟩ := exists_nsmul_mem_lattice (linearIndependent_of_charP k hg) hrank a
    exact ⟨N, Nat.cast_ne_zero.mpr hN, hNa⟩

end Lattice

section Setting

variable {r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω]
  [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The nonzero elements of `k` have the value `1`. -/
theorem valuation_algebraMap_eq_one (hS : IsT2Setting r k K Ω V W) {e : k} (he : e ≠ 0) :
    W.valuation (algebraMap k Ω e) = 1 := by
  have h1 : V.valuation (algebraMap k K e) = 1 := by
    rw [IsScalarTower.algebraMap_apply k V K]
    exact (V.valuation_eq_one_iff _).1 ((IsUnit.mk0 e he).map (algebraMap k V))
  rw [IsScalarTower.algebraMap_apply k K Ω]
  exact (valuation_eq_one_iff_of_comap_eq hS.comap_eq _).1 h1

omit [IsAlgClosed k] in
/-- **The residue field of `K^h` is `k`.** Each element `u` of `K^h` of value `1` has `e ∈ k` with `w(u - e) < 1`. The density of `K` in `K^h` (Lemma 4.5.1) gives `c ∈ K` with `w(u - c) < 1`, and the residue field of `V` is `k`. -/
theorem exists_valuation_sub_algebraMap_lt (hS : IsT2Setting r k K Ω V W) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hu1 : W.valuation u = 1) : ∃ e : k, W.valuation (u - algebraMap k Ω e) < 1 := by
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt hS _ hu one_ne_zero
  rw [map_one] at hlt
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  rw [IsScalarTower.coe_toAlgHom'] at hlt
  have hca : W.valuation (algebraMap K Ω a) = 1 := by
    rw [← hu1]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hu1])
  have hVa : V.valuation a = 1 := (valuation_eq_one_iff_of_comap_eq hS.comap_eq a).2 hca
  have haV : a ∈ V := (V.valuation_le_one_iff a).mp hVa.le
  obtain ⟨e, he⟩ := hS.data.residue_surjective (residue V ⟨a, haV⟩)
  rw [IsScalarTower.algebraMap_apply k V (ResidueField V), ResidueField.algebraMap_eq] at he
  have h0 : residue V (⟨a, haV⟩ - algebraMap k V e) = 0 := by
    rw [map_sub, he, sub_self]
  have hm := (V.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp h0)
  have hm' : V.valuation (a - algebraMap k K e) < 1 := by
    rw [IsScalarTower.algebraMap_apply k V K]
    exact hm
  have h1 := (valuation_lt_iff_of_comap_eq hS.comap_eq (a - algebraMap k K e) 1).1
    (by rwa [map_one])
  rw [map_one, map_one, map_sub, ← IsScalarTower.algebraMap_apply k K Ω] at h1
  refine ⟨e, ?_⟩
  have e1 : u - algebraMap k Ω e = (u - algebraMap K Ω a) + (algebraMap K Ω a - algebraMap k Ω e) :=
    by ring
  rw [e1]
  exact Valuation.map_add_lt _ hlt h1

/-- **The roots in `K^h`** (Lemma 3.55.10 of the handbook, in the setting of Target T2). Let `d ≠ 0` in `k`. Then each element `u` of `K^h` of value `1` has a `d`-th root in `K^h`. The element `u` is near some `e ∈ k`, and a `d`-th root of `e` in `k` lifts to a `d`-th root of `u` by the henselian property of `K^h`. -/
theorem exists_pow_eq_of_mem_henselization (hS : IsT2Setting r k K Ω V W) {d : ℕ}
    (hd : (d : k) ≠ 0) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hu1 : W.valuation u = 1) :
    ∃ c ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange, c ^ d = u := by
  set L := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hL
  have hH : HenselianLocalRing (W.comap (algebraMap L Ω)) := by
    have h := (isHenselizationIn_henselization W.valuation
      (IsScalarTower.toAlgHom k K Ω).fieldRange).isHenselianIn
    unfold IsHenselianIn at h
    rwa [ValuationSubring.valuationSubring_valuation] at h
  set A := W.comap (algebraMap L Ω) with hA
  have hval1 : ∀ z : A, IsUnit z ↔ W.valuation ((z : L) : Ω) = 1 := fun z =>
    (A.valuation_eq_one_iff z).trans (valuation_eq_one_iff_of_comap_eq hA.symm (z : L))
  have hmemA : ∀ z : L, W.valuation (z : Ω) ≤ 1 → z ∈ A := fun z hz => by
    rw [hA, ValuationSubring.mem_comap]
    exact (W.valuation_le_one_iff _).mp hz
  obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt hS hu hu1
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu1] at he
    exact lt_irrefl _ he
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hd Nat.cast_zero)
  obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e hd0
  have he'0 : e' ≠ 0 := by
    rintro rfl
    exact he0 (by rw [← he', zero_pow hd0.ne'])
  have hv' := valuation_algebraMap_eq_one hS he'0
  let U : A := ⟨⟨u, hu⟩, hmemA _ hu1.le⟩
  let E : A := ⟨algebraMap k L e', hmemA _ hv'.le⟩
  have hE : IsUnit E := (hval1 E).2 hv'
  have hdA : IsUnit (d : A) := by
    rw [hval1]
    have h := valuation_algebraMap_eq_one hS hd
    rwa [map_natCast] at h
  have hsub : E ^ d - U ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff, ← map_one A.valuation,
      valuation_lt_iff_of_comap_eq hA.symm, map_one]
    have h : algebraMap L Ω ((E ^ d - U : A) : L) = algebraMap k Ω e' ^ d - u := rfl
    rw [h, ← map_pow, he', Valuation.map_sub_swap]
    exact he
  obtain ⟨b, hb, -⟩ := exists_pow_eq_of_pow_sub_mem hdA hE hsub
  refine ⟨((b : L) : Ω), (b : L).2, ?_⟩
  have h := congrArg (fun z : A => ((z : L) : Ω)) hb
  exact h

/-- **The monomials** (Volume 9, Lemma 3.55.11 of the handbook, in the setting of Target T2). Let `k` have the characteristic `p`, and let the values `g_i` of `x_i` be independent modulo `p`. Then there is a homomorphism `φ` from the value group of `V` to `Ωˣ` with `v(φ(g)) = g`, `φ(g_i) = x_i` and `φ(g) ∈ K^h`. -/
theorem exists_isMonomialMap (hS : IsT2Setting r k K Ω V W) {p : ℕ} [CharP k p]
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} (hM : IsMonomialData p V g x) :
    ∃ φ : V.ValueGroupˣ →* Ωˣ, IsMonomialMap k K V W g x φ := by
  set L := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hL
  obtain ⟨ι, hιinj, hι⟩ := exists_valueGroup_monoidHom hS.comap_eq
  have hKL : ∀ a : K, algebraMap K Ω a ∈ L := fun a =>
    (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
  let v : Valuation L W.ValueGroup := W.valuation.comap (algebraMap L Ω)
  let ι' : Additive V.ValueGroupˣ →+ Additive W.ValueGroupˣ := MonoidHom.toAdditive ι
  let γ : Fin r → Additive W.ValueGroupˣ := fun i => ι' (g i)
  let x' : Fin r → L := fun i => ⟨algebraMap K Ω (x i), hKL (x i)⟩
  have hli : LinearIndependent ℤ γ :=
    (linearIndependent_of_charP k hM.independent).map' ι'.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hιinj)
  have hx' : ∀ i, v (x' i) = ((Additive.toMul (γ i) : W.ValueGroupˣ) : W.ValueGroup) :=
    fun i => hι _ _ (hM.valuation_eq i)
  obtain ⟨f₀, hf₀, hf₀γ⟩ := exists_isMonomialSection_lattice hli hx'
  have hval : ∀ a ∈ ι'.range, ∃ z : L,
      v z = ((Additive.toMul a : W.ValueGroupˣ) : W.ValueGroup) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := V.valuation_surjective (Additive.toMul b : V.ValueGroupˣ)
    exact ⟨⟨_, hKL a⟩, hι _ a ha⟩
  have hH : ∀ a ∈ ι'.range, ∃ N : ℕ, 0 < N ∧ N • a ∈ lattice γ ∧
      ∀ d, d ∣ N → ∀ u : L, v u = 1 → ∃ c : L, c ^ d = u := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨N, hN, hNb⟩ :=
      exists_nsmul_mem_lattice_of_charP k hS.data.rationalRank_eq hM.independent b
    refine ⟨N, Nat.pos_of_ne_zero (by rintro rfl; exact hN Nat.cast_zero), ?_,
      fun d hdN u hu => ?_⟩
    · rw [← map_nsmul]
      exact map_mem_lattice ι' hNb
    · have hd : (d : k) ≠ 0 := fun h => hN (by
        obtain ⟨m, rfl⟩ := hdN
        rw [Nat.cast_mul, h, zero_mul])
      obtain ⟨c, hc, hcd⟩ := exists_pow_eq_of_mem_henselization hS hd u.2 hu
      exact ⟨⟨c, hc⟩, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hcd)⟩
  obtain ⟨f, hf, hff₀⟩ := exists_isMonomialSection_of_forall_nsmul_mem
    (lattice_le (H := ι'.range) fun i => AddMonoidHom.mem_range.2 ⟨g i, rfl⟩) hH hf₀ hval
  let φL : V.ValueGroupˣ →* Lˣ :=
    { toFun := fun u => Units.mk0 (f (ι' (Additive.ofMul u)))
        (hf.ne_zero (AddMonoidHom.mem_range.2 ⟨_, rfl⟩))
      map_one' := Units.ext (by
        simpa only [ofMul_one, map_zero, Units.val_mk0, Units.val_one] using hf.map_zero)
      map_mul' := fun a b => Units.ext (by
        simpa only [ofMul_mul, map_add, Units.val_mk0, Units.val_mul] using
          hf.map_add _ (AddMonoidHom.mem_range.2 ⟨Additive.ofMul a, rfl⟩) _
            (AddMonoidHom.mem_range.2 ⟨Additive.ofMul b, rfl⟩)) }
  refine ⟨(Units.map (algebraMap L Ω : L →* Ω)).comp φL, ⟨fun u a ha => ?_, fun i => ?_,
    fun u => ?_⟩⟩
  · exact (hf.valuation_eq _ (AddMonoidHom.mem_range.2 ⟨_, rfl⟩)).trans (hι u a ha).symm
  · exact congrArg Subtype.val ((hff₀ _ (mem_lattice γ i)).trans (hf₀γ i))
  · exact (f (ι' (Additive.ofMul u))).2

end Setting

/-- **The hypothesis `MonomialSection` holds** (Volume 9, Lemma 3.55.11 of the handbook). In the setting of Target T2, the values `g_i` of `x_i` are independent modulo `p`, and `exists_isMonomialMap` gives the homomorphism `φ` with values in `K^h`. -/
theorem monomialSection_holds (p r : ℕ) : MonomialSection.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x hM
  exact exists_isMonomialMap hS hM

end T2MonomialSection

end Singularity
