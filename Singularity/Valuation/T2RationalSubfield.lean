/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2UnionBase
import Singularity.Valuation.HenselianUnitRoots

/-!
# The rational subfield with the full value group

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580). It proves the hypothesis `Singularity.T2Assembly.RationalSubfield` of `Singularity.Valuation.T2Assembly` in full. It reduces the hypothesis `Singularity.T2Assembly.MonomialChange` to one named hypothesis, `SupportFiniteIndex`. The handbook statements are Lemma 5.5.2, parts 1 and 3, and Theorem 5.5.3, steps 2 and 4 of the proof, in Volume 9, Section 5.5 (the rational subfield with the full value group). Target T2 is open, and this file does not prove it.

## The setting

The setting is that of Section 5.4 of the handbook, in the form of `Singularity.Valuation.T2Assembly`. The field `k` is algebraically closed of characteristic `p`, the values `g_i` of `x_1, ..., x_r ∈ K` are independent modulo `p`, `φ` is the homomorphism of Lemma 3.55.11 with `x^u = φ(u)`, and `B = h(k(x^G))` is the union base. A coordinate `θ` of `K^h` over `B` has a support `(a, c)` with `v(θ - ∑_{i < n} c_i x^{a_i}) = a_n`.

## Main results

* `mem_of_valuation_sub_lt`: let `E` be henselian, `z ∈ E`, `y ^ d ∈ E` with `d` a unit, and `v(z - y) > v(y)`. Then `y ∈ E`. This is step (a) of the proof of Lemma 5.5.2.
* `monomial_mem_of_isSupport`: a henselian field that contains `x` and `θ` contains each monomial `x^{a_n}` of the support of `θ`. This is step (a) of the proof of Lemma 5.5.2.
* `monomial_mem_of_closure_eq_top`: if the support generates `G` with the values of `x`, the field contains each monomial `x^u`. This is step (b) of the proof of Lemma 5.5.2.
* `algebraicIndependent_of_isCoordinateOver`: `x, w` are algebraically independent over `k` for a coordinate `w ∈ K`. This is a part of step (e) of the proof of Lemma 5.5.2.
* `rationalSubfield_holds`: the hypothesis `RationalSubfield p r` holds for each `p` and `r`. This is step 4 of the proof of Theorem 5.5.3.
* `isCoordinateOver_add`, `isSupport_add`, `exists_isSupport_mem_closure`: the change of a coordinate by monomials below its support. This is step 2 of the proof of Theorem 5.5.3.
* `monomialChange_of_supportFiniteIndex`: the hypothesis `SupportFiniteIndex p r` gives the hypothesis `MonomialChange p r`.

## The choices

* Step 4 of the proof of Theorem 5.5.3 uses Lemma 5.5.2, parts 1 and 2. The proof here uses only part 1. The field `E = h(k(x, w))` contains `B` by part 1, and it contains `w`, so it contains `K^h = h(B(w))`. Part 2 (the value group of `k(x, w)`) is not needed for the hypothesis `RationalSubfield`, so the algebraic maximality of the union base is not needed.
* The handbook adds the monomials `x^{g'_j}` with `g'_j = g_j - N_j v(x_1)` for representatives `g_j` of `G / G_V`, and it computes the new support with the Hahn embedding. Here the monomials are added one at a time. Each new monomial is smaller than the first point of the support, in additive notation, so the new support is the old support with one point in front. For a representative `h` with `h ≥ a_0`, the new point is `3a_0 - a_1 - h`, and `h` lies in the group that it generates with `a_0` and `a_1`.
* The new coordinate is `s + b` with `b ∈ k[x^G]`. It is an element of `Ω`. Step 3 of the proof of Theorem 5.5.3 moves it back into `K`, and `Singularity.T2Assembly` does this step.

## What is not proved

* This file does not prove the hypothesis `SupportFiniteIndex` (Lemma 5.5.2, part 3). The file `Singularity.Valuation.T2SupportFiniteIndex` proves it for `p` prime (`Singularity.T2SupportFiniteIndex.supportFiniteIndex_holds`), and so it proves the hypothesis `MonomialChange` for `p` prime.
* Lemma 5.5.2, part 2 (the value group and the residue field of `k(x, w)`), is not proved.
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

namespace T2RationalSubfield

universe u

open T2Assembly T1DescentAssembly UnionBase

/-! ### A root in a henselian field -/

section Root

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- A root of unity of `Ω` lies in the algebraically closed field `k`. -/
theorem mem_range_of_pow_eq_one {d : ℕ} (hd : d ≠ 0) {ζ : Ω} (h : ζ ^ d = 1) :
    ζ ∈ (algebraMap k Ω).range := by
  have hint : IsIntegral k ζ :=
    ⟨X ^ d - C 1, monic_X_pow_sub_C 1 hd, by simp [h]⟩
  exact minpoly.mem_range_of_degree_eq_one k ζ
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))

/-- **A root near an element of a henselian field** (Volume 9, Lemma 5.5.2, step (a) of the proof). Let `E` be henselian, let `d` have value `1`, let `z ∈ E`, `y ^ d ∈ E` and `v(z - y) > v(y)`, in additive notation. Then `y ∈ E`. The quotient `u = z / y` is a `1`-unit, and `u ^ d ∈ E`. The henselian property gives a `d`-th root `t ∈ E` of `u ^ d`. Then `u / t` is a root of unity, so it lies in `k`, and `y = z / u ∈ E`. -/
theorem mem_of_valuation_sub_lt {E : IntermediateField k Ω} (hE : IsHenselianIn W.valuation E)
    {d : ℕ} (hd : W.valuation (d : Ω) = 1) {y z : Ω} (hz : z ∈ E) (hyd : y ^ d ∈ E)
    (hzy : W.valuation (z - y) < W.valuation y) : y ∈ E := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzy
    exact not_lt_zero hzy
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at hd
    exact zero_ne_one hd
  have hvy : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  set u := z / y with hu_def
  have hu1 : W.valuation (u - 1) < 1 := by
    have : u - 1 = (z - y) / y := by rw [hu_def, sub_div, div_self hy0]
    rw [this, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvy)]
    exact hzy
  have hu : W.valuation u = 1 := by
    have : u = (u - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have hUE : u ^ d ∈ E := by
    rw [hu_def, div_pow]
    exact div_mem (pow_mem hz d) hyd
  have hU1 : W.valuation (u ^ d - 1) < 1 := by
    rw [← geom_sum_mul, map_mul, mul_comm]
    refine mul_lt_one_of_lt_of_le hu1 ?_
    refine (Valuation.map_sum_le _ fun i _ => ?_)
    rw [map_pow, hu, one_pow]
  -- The valuation ring `R` of `E`.
  set w : Valuation E W.ValueGroup := W.valuation.comap (algebraMap E Ω) with hw
  set R := w.valuationSubring with hR
  have : HenselianLocalRing R := hE
  have hmem : ∀ a : E, W.valuation (a : Ω) ≤ 1 → a ∈ R := fun a ha => by
    rw [hR, Valuation.mem_valuationSubring_iff, hw, Valuation.comap_apply]
    exact ha
  have hdR : IsUnit (d : R) := by
    have h1 : w ((d : R) : E) = 1 := by
      rw [hw, Valuation.comap_apply]
      simpa using hd
    exact (ValuationSubring.valuation_eq_one_iff _ _).2
      ((Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h1)
  set U : R := ⟨⟨u ^ d, hUE⟩, hmem _ (by rw [map_pow, hu, one_pow])⟩ with hU
  have hU1R : U - 1 ∈ maximalIdeal R := by
    rw [ValuationSubring.valuation_lt_one_iff]
    refine (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.1 ?_
    rw [hw, Valuation.comap_apply]
    simpa [hU] using hU1
  obtain ⟨t, ht, -⟩ := exists_pow_eq_of_sub_one_mem hdR hU1R
  set τ : Ω := ((t : E) : Ω) with hτ
  have hτE : τ ∈ E := (t : E).2
  have hτd : τ ^ d = u ^ d := by
    have := congrArg (fun a : R => ((a : E) : Ω)) ht
    simpa [hU, hτ] using this
  have hτ0 : τ ≠ 0 := by
    intro h
    rw [h, zero_pow hd0, eq_comm] at hτd
    exact hu0 (pow_eq_zero_iff hd0 |>.1 hτd)
  obtain ⟨c, hc⟩ := mem_range_of_pow_eq_one (k := k) hd0
    (show (u / τ) ^ d = 1 by rw [div_pow, hτd, div_self (pow_ne_zero d hu0)])
  have huE : u ∈ E := by
    have : u = algebraMap k Ω c * τ := by rw [hc, div_mul_cancel₀ _ hτ0]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem E c) hτE
  have hz0 : z ≠ 0 := fun h => hu0 (by rw [hu_def, h, zero_div])
  rw [show y = z / u by rw [hu_def, div_div_cancel₀ hz0]]
  exact div_mem hz huE

end Root

/-! ### The monomials in the henselization of `k(x, w)` -/

section Setting

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] in
/-- In the setting of Target T2, the nonzero constants have value `1`. -/
theorem valuation_algebraMap_eq_one (hS : IsT2Setting r k K Ω V W) {c : k} (hc : c ≠ 0) :
    W.valuation (algebraMap k Ω c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k K Ω, ← valuation_eq_one_iff_of_comap_eq hS.comap_eq]
  exact MonomialValuation.valuation_algebraMap_eq_one (V := V) hc

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- **The order of a value modulo `Γ`** (Volume 9, Lemma 3.55.6, part 2, of the handbook). In the setting of Target T2, for each `a ∈ G` there is `d` with `d • a ∈ Γ` and `d ≠ 0` in `k`. For `p` prime this is `Singularity.UnionBase.primeToPDenominators_of_isIndependentModP`. For `p = 0` the values `g_i` are independent over `ℤ`, and `G` has rank `r`. -/
theorem exists_nsmul_mem_lattice_of_isMonomialData (hS : IsT2Setting r k K Ω V W)
    (hM : IsMonomialData p V g x) (a : Additive V.ValueGroupˣ) :
    ∃ d : ℕ, (d : k) ≠ 0 ∧ d • a ∈ lattice g := by
  have hrank : Module.rank ℤ (Additive V.ValueGroupˣ) ≤ Fintype.card (Fin r) := by
    rw [← rationalRank_eq_rank_int, hS.data.rationalRank_eq, Fintype.card_fin]
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · obtain ⟨N, hN, hNa⟩ := primeToPDenominators_of_isIndependentModP hp hM.independent hrank a
      (AddSubgroup.mem_top a)
    refine ⟨N, fun h0 => hp.one_lt.ne' ?_, hNa⟩
    exact Nat.Coprime.eq_one_of_dvd hN.symm ((CharP.cast_eq_zero_iff k p N).1 h0)
  · have hli : LinearIndependent ℤ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      simpa using hM.independent c 0 (by simp [hc]) i
    obtain ⟨n, hn, hna⟩ := exists_nsmul_mem_lattice hli hrank a
    refine ⟨n, fun h0 => hn ?_, hna⟩
    simpa using (CharP.cast_eq_zero_iff k 0 n).1 h0

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra k V] [IsScalarTower k V K] in
/-- The monomial `x^a` of an element `a` of the lattice `Γ` lies in each field that contains `x_1, ..., x_r`. -/
theorem monomial_mem_of_mem_lattice (hφ : IsMonomialMap k K V W g x φ)
    {E : IntermediateField k Ω} (hx : ∀ i, algebraMap K Ω (x i) ∈ E)
    {a : Additive V.ValueGroupˣ} (ha : a ∈ lattice g) : (φ (Additive.toMul a) : Ω) ∈ E := by
  obtain ⟨c, rfl⟩ := mem_lattice_iff.1 ha
  rw [toMul_sum, map_prod, Units.coe_prod]
  refine prod_mem fun i _ => ?_
  rw [toMul_zsmul, map_zpow, Units.val_zpow_eq_zpow_val, hφ.apply_eq]
  exact zpow_mem (hx i) _

omit [IsAlgClosed Ω] in
/-- **The monomials of the support** (Volume 9, Lemma 5.5.2, step (a) of the proof). In the setting of Section 5.4, let `θ` have the support `(a, c)`, and let `E` be a henselian field that contains `x_1, ..., x_r` and `θ`. Then `x^{a_n} ∈ E` for each `n`. The proof is an induction on `n`. The element `z = θ - ∑_{i < n} c_i x^{a_i}` lies in `E`, and `v(z - c_n x^{a_n}) = a_{n + 1} > a_n`. There is `d` prime to the characteristic with `d a_n ∈ Γ`, so `(c_n x^{a_n})^d ∈ E`. Then `mem_of_valuation_sub_lt` gives `c_n x^{a_n} ∈ E`. -/
theorem monomial_mem_of_isSupport (hS : IsT2Setting r k K Ω V W) (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ) {E : IntermediateField k Ω}
    (hE : IsHenselianIn W.valuation E) (hx : ∀ i, algebraMap K Ω (x i) ∈ E) {θ : Ω}
    (hθ : θ ∈ E) {a : ℕ → V.ValueGroupˣ} {c : ℕ → k} (hs : IsSupport k W φ θ a c) (n : ℕ) :
    (φ (a n) : Ω) ∈ E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set z := θ - ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * (φ (a i) : Ω) with hz
  set y := algebraMap k Ω (c n) * (φ (a n) : Ω) with hy
  have hzE : z ∈ E := sub_mem hθ (sum_mem fun i hi =>
    mul_mem (IntermediateField.algebraMap_mem E _) (ih i (Finset.mem_range.1 hi)))
  have hcn : W.valuation (algebraMap k Ω (c n)) = 1 := valuation_algebraMap_eq_one hS (hs.ne_zero n)
  have hzy : W.valuation (z - y) < W.valuation y := by
    have : z - y = θ - ∑ i ∈ Finset.range (n + 1), algebraMap k Ω (c i) * (φ (a i) : Ω) := by
      rw [Finset.sum_range_succ, hz, hy]
      ring
    rw [this, hs.valuation_sub (n + 1), hy, map_mul, hcn, one_mul]
    exact hs.strictAnti (Nat.lt_succ_self n)
  obtain ⟨d, hd, hda⟩ := exists_nsmul_mem_lattice_of_isMonomialData hS hM (Additive.ofMul (a n))
  have hyd : y ^ d ∈ E := by
    rw [hy, mul_pow]
    refine mul_mem (pow_mem (IntermediateField.algebraMap_mem E _) d) ?_
    have := monomial_mem_of_mem_lattice hφ hx hda
    rwa [toMul_nsmul, toMul_ofMul, map_pow, Units.val_pow_eq_pow_val] at this
  have hdv : W.valuation (d : Ω) = 1 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact valuation_algebraMap_eq_one hS hd
  have hyE := mem_of_valuation_sub_lt hE hdv hzE hyd hzy
  have hc0 : algebraMap k Ω (c n) ≠ 0 := (_root_.map_ne_zero _).2 (hs.ne_zero n)
  have : (φ (a n) : Ω) = (algebraMap k Ω (c n))⁻¹ * y := by rw [hy, inv_mul_cancel_left₀ hc0]
  rw [this]
  exact mul_mem (inv_mem (IntermediateField.algebraMap_mem E _)) hyE

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra k V] [IsScalarTower k V K] in
/-- **The field contains `K_G`** (Volume 9, Lemma 5.5.2, step (b) of the proof, for `G_W = G`). Let `E` contain `x_1, ..., x_r` and each `x^{a_n}`, and let the `a_n` generate the value group with the values of `x`. Then `x^u ∈ E` for each `u` in the value group. -/
theorem monomial_mem_of_closure_eq_top (hφ : IsMonomialMap k K V W g x φ)
    {E : IntermediateField k Ω} (hx : ∀ i, algebraMap K Ω (x i) ∈ E) {a : ℕ → V.ValueGroupˣ}
    (ha : ∀ n, (φ (a n) : Ω) ∈ E)
    (htop : Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤)
    (u : V.ValueGroupˣ) : (φ u : Ω) ∈ E := by
  let S : Subgroup V.ValueGroupˣ :=
    { carrier := {u | (φ u : Ω) ∈ E}
      mul_mem' := fun {u v} hu hv => by
        simpa only [Set.mem_ofPred_eq, map_mul, Units.val_mul] using mul_mem hu hv
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Units.val_one]
        exact one_mem E
      inv_mem' := fun {u} hu => by
        simpa only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val] using inv_mem hu }
  have hle : Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨n, rfl⟩)
    · change (φ (Additive.toMul (g i)) : Ω) ∈ E
      rw [hφ.apply_eq]
      exact hx i
    · exact ha n
  exact hle (htop ▸ Subgroup.mem_top u)

omit [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] in
/-- The elements `x_1, ..., x_r` are algebraically independent over `k`: their values `g_i` are linearly independent over `ℤ`. -/
theorem algebraicIndependent_of_isMonomialData (hM : IsMonomialData p V g x)
    (hli : LinearIndependent ℤ g) : AlgebraicIndependent k x := by
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hM.valuation_eq i
    rw [h, map_zero] at this
    exact (Additive.toMul (g i)).ne_zero this.symm
  have h := algebraicIndependent_sumElim_of_valuationSubring (k := k) V
    (fun i => Units.mk0 (x i) (hx0 i)) (by
      convert hli using 1
      funext i
      apply Additive.toMul.injective
      ext
      simp [hM.valuation_eq i]) (Empty.elim : Empty → V) algebraicIndependent_empty_type
  exact h.comp Sum.inl Sum.inl_injective

omit [IsAlgClosed k] in
/-- **The algebraic independence** (Volume 9, Lemma 5.5.2, part 3, and the proof of Lemma 5.5.2, step (e), of the handbook). In the setting of Section 5.4, let `w ∈ K` be a coordinate of a field over the union base `B`. Then `x_1, ..., x_r, w` are algebraically independent over `k`. The values of `x` are linearly independent over `ℤ`, and `w` is transcendental over `B ⊇ k(x)`. -/
theorem algebraicIndependent_of_isCoordinateOver (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ) {L : IntermediateField k Ω} {w : K}
    (hC : IsCoordinateOver W (unionBase k W φ) L (algebraMap K Ω w)) :
    AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  have hli : LinearIndependent ℤ g := by
    rcases CharP.char_is_prime_or_zero k p with hp | rfl
    · exact linearIndependent_of_isIndependentModP hp.two_le hM.independent
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      simpa using hM.independent c 0 (by simp [hc]) i
  have hx := algebraicIndependent_of_isMonomialData (k := k) hM hli
  refine AlgebraicIndependent.of_comp ι ?_
  have hcomp : (ι ∘ fun o : Option (Fin r) => o.elim w x) = fun o => o.elim (ι w) (ι ∘ x) := by
    funext o
    cases o <;> rfl
  rw [hcomp, AlgebraicIndependent.option_iff]
  refine ⟨hx.map' ι.injective, ?_⟩
  have hle : Algebra.adjoin k (Set.range (ι ∘ x)) ≤ (unionBase k W φ).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have := mem_unionBase (k := k) (W := W) φ (Additive.toMul (g i))
    rwa [hφ.apply_eq] at this
  exact Transcendental.of_tower_top_of_subalgebra_le hle hC.transcendental

end Setting

/-! ### The hypothesis `RationalSubfield` -/

/-- **The rational subfield with the full value group** (Volume 9, Lemma 5.5.2, parts 1 and 2, and Theorem 5.5.3, step 4 of the proof, of the handbook). The hypothesis `Singularity.T2Assembly.RationalSubfield p r` holds. Let `w ∈ K` be a coordinate of `K^h` over the union base `B` whose support generates the value group with the values of `x`. Then `x, w` are algebraically independent over `k` (`algebraicIndependent_of_isCoordinateOver`). Let `E = h(k(x, w))`. Each `x^{a_n}` lies in `E` (`monomial_mem_of_isSupport`), so each monomial `x^u` lies in `E` (`monomial_mem_of_closure_eq_top`). So `E` contains `K_G`, and it contains `B = h(K_G)` because `E` is henselian. It contains `w`, so it contains `K^h = h(B(w))`, and so `K`. -/
theorem rationalSubfield_holds (p r : ℕ) : RationalSubfield.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ w a c hM hφ hC hs htop
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set E := henselization W.valuation ((adjoin k (insert w (Set.range x))).map ι) with hE_def
  have hE := isHenselizationIn_henselization W.valuation ((adjoin k (insert w (Set.range x))).map ι)
  have hmem : ∀ y ∈ insert w (Set.range x), algebraMap K Ω y ∈ E := fun y hy =>
    hE.le ((IntermediateField.mem_map _).2 ⟨y, subset_adjoin k _ hy, rfl⟩)
  have hxE : ∀ i, algebraMap K Ω (x i) ∈ E := fun i => hmem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hwE : algebraMap K Ω w ∈ E := hmem _ (Set.mem_insert w _)
  refine ⟨algebraicIndependent_of_isCoordinateOver hM hφ hC, ?_⟩
  have hφE := monomial_mem_of_closure_eq_top hφ hxE
    (monomial_mem_of_isSupport hS hM hφ hE.isHenselianIn hxE hwE hs) htop
  have hB : unionBase k W φ ≤ E :=
    (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE.isHenselianIn
      (adjoin_le_iff.2 (by
        rintro _ ⟨u, rfl⟩
        exact hφE u))
  have hL : henselization W.valuation ι.fieldRange ≤ E := by
    rw [← hC.henselization_eq]
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE.isHenselianIn
      (sup_le hB (adjoin_le_iff.2 ?_))
    rintro _ rfl
    exact hwE
  exact (isHenselizationIn_henselization W.valuation _).le.trans hL

/-! ### The change by monomials -/

/-- The sequence `x, f 0, f 1, ...`. -/
def seqCons {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | n + 1 => f n

@[simp]
theorem seqCons_zero {α : Type*} (x : α) (f : ℕ → α) : seqCons x f 0 = x := rfl

@[simp]
theorem seqCons_succ {α : Type*} (x : α) (f : ℕ → α) (n : ℕ) : seqCons x f (n + 1) = f n := rfl

section Change

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {G : Type*} [CommGroup G] {φ : G →* Ωˣ}

omit [IsAlgClosed Ω] in
/-- **A coordinate plus an element of the base** (Volume 9, Theorem 5.5.3, step 2 of the proof, with Lemma 4.2.15, part 4, of the handbook). Let `θ` be a coordinate of `L` over `B`, and let `b ∈ B`. Then `θ + b` is a coordinate of `L` over `B`. The fields `B(θ)` and `B(θ + b)` are equal, and `v(θ + b - b') = v(θ - (b' - b))` for each `b' ∈ B`. -/
theorem isCoordinateOver_add {B L : IntermediateField k Ω} {θ b : Ω}
    (hC : IsCoordinateOver W B L θ) (hb : b ∈ B) : IsCoordinateOver W B L (θ + b) where
  transcendental h := hC.transcendental (by
    simpa using h.sub (isAlgebraic_algebraMap (⟨b, hb⟩ : B)))
  henselization_eq := by
    rw [← hC.henselization_eq]
    congr 1
    refine le_antisymm (sup_le le_sup_left (adjoin_le_iff.2 ?_))
      (sup_le le_sup_left (adjoin_le_iff.2 ?_))
    · rintro _ rfl
      exact add_mem ((le_sup_right : adjoin k {θ} ≤ B ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ))
        ((le_sup_left : B ≤ B ⊔ adjoin k {θ}) hb)
    · intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      have h := sub_mem
        ((le_sup_right : adjoin k {θ + b} ≤ B ⊔ adjoin k {θ + b}) (mem_adjoin_simple_self k (θ + b)))
        ((le_sup_left : B ≤ B ⊔ adjoin k {θ + b}) hb)
      rwa [add_sub_cancel_right] at h
  value := hC.value
  residue := hC.residue
  distance := by
    obtain ⟨y, hy, hle⟩ := hC.distance
    refine ⟨y, hy, fun b' hb' => ?_⟩
    rw [show θ + b - b' = θ - (b' - b) by ring]
    exact hle _ (sub_mem hb' hb)

/-- **One monomial below the support** (Volume 9, Theorem 5.5.3, step 2 of the proof, of the handbook). Let `θ` have the support `(a, c)`, and let `h` be smaller than `a_0` in additive notation. Then `θ + x^h` has the support `h, a_0, a_1, ...` with the coefficients `1, c_0, c_1, ...`. -/
theorem isSupport_add {θ : Ω} {a : ℕ → G} {c : ℕ → k} (hs : IsSupport k W φ θ a c) {h : G}
    (hh : W.valuation (φ (a 0) : Ω) < W.valuation (φ h : Ω)) :
    IsSupport k W φ (θ + φ h) (seqCons h a) (seqCons 1 c) where
  ne_zero i := by
    cases i with
    | zero => exact one_ne_zero
    | succ i => exact hs.ne_zero i
  strictAnti := strictAnti_nat_of_succ_lt fun n => by
    cases n with
    | zero => simpa using hh
    | succ n => exact hs.strictAnti (Nat.lt_succ_self n)
  valuation_sub n := by
    cases n with
    | zero =>
      have h0 := hs.valuation_sub 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0 ⊢
      rw [seqCons_zero, Valuation.map_add_eq_of_lt_right _ (h0 ▸ hh)]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [seqCons_succ, seqCons_zero, map_one, one_mul, add_sub_add_right_eq_sub]
      exact hs.valuation_sub n
  lt_dist b hb := by
    obtain ⟨n, hn⟩ := hs.lt_dist (b - φ h) (sub_mem hb (mem_unionBase (k := k) (W := W) φ h))
    refine ⟨n + 1, ?_⟩
    rw [show θ + (φ h : Ω) - b = θ - (b - φ h) by ring]
    exact hn

omit [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] in
/-- The group generated by `T` and the support grows when a point is added to the support. -/
theorem closure_le_closure_seqCons (T : Set G) (a : ℕ → G) (h : G) :
    Subgroup.closure (T ∪ Set.range a) ≤ Subgroup.closure (T ∪ Set.range (seqCons h a)) :=
  Subgroup.closure_mono (Set.union_subset_union_right T (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩))

omit [IsAlgClosed Ω] in
/-- **The choice of a monomial** (Volume 9, Theorem 5.5.3, step 2 of the proof, of the handbook). Let `θ` have the support `(a, c)`, let `T ⊆ G` and let `h ∈ G`. There is `h'` smaller than `a_0` in additive notation such that `h` lies in the group generated by `T`, `h'` and the `a_n`. If `h < a_0`, take `h' = h`. Otherwise take `h' = 3a_0 - a_1 - h`. The handbook takes `h' = h - N v(x_1)`. -/
theorem exists_lt_mem_closure {θ : Ω} {a : ℕ → G} {c : ℕ → k} (hs : IsSupport k W φ θ a c)
    (T : Set G) (h : G) : ∃ h' : G, W.valuation (φ (a 0) : Ω) < W.valuation (φ h' : Ω) ∧
      h ∈ Subgroup.closure (T ∪ Set.range (seqCons h' a)) := by
  by_cases hlt : W.valuation (φ (a 0) : Ω) < W.valuation (φ h : Ω)
  · exact ⟨h, hlt, Subgroup.subset_closure (Or.inr ⟨0, rfl⟩)⟩
  rw [not_lt] at hlt
  have hpos : ∀ u : G, 0 < W.valuation (φ u : Ω) := fun u =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (φ u).ne_zero)
  have h01 : W.valuation (φ (a 1) : Ω) < W.valuation (φ (a 0) : Ω) := hs.strictAnti zero_lt_one
  refine ⟨a 0 * a 0 * a 0 * (a 1)⁻¹ * h⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀]
    rw [lt_mul_inv_iff₀ (hpos h), lt_mul_inv_iff₀ (hpos (a 1)), mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (hpos (a 0))
    calc W.valuation (φ h : Ω) * W.valuation (φ (a 1) : Ω)
        < W.valuation (φ h : Ω) * W.valuation (φ (a 0) : Ω) := mul_lt_mul_of_pos_left h01 (hpos h)
      _ ≤ W.valuation (φ (a 0) : Ω) * W.valuation (φ (a 0) : Ω) :=
        mul_le_mul_of_nonneg_right hlt zero_le
  · set A := a 0 * a 0 * a 0 * (a 1)⁻¹ with hA
    set C := Subgroup.closure (T ∪ Set.range (seqCons (A * h⁻¹) a)) with hC
    have h0 : a 0 ∈ C := Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)
    have h1 : a 1 ∈ C := Subgroup.subset_closure (Or.inr ⟨2, rfl⟩)
    have hA : A ∈ C := mul_mem (mul_mem (mul_mem h0 h0) h0) (inv_mem h1)
    have hm := mul_mem hA (inv_mem (Subgroup.subset_closure (Or.inr ⟨0, rfl⟩) : A * h⁻¹ ∈ C))
    rwa [mul_inv, inv_inv, mul_inv_cancel_left] at hm

/-- **The change by finitely many monomials** (Volume 9, Theorem 5.5.3, step 2 of the proof, of the handbook). Let `θ` be a coordinate of `L` over the union base `B` with the support `(a, c)`, let `T ⊆ G`, and let `l` be a finite list in `G`. Then there is a coordinate `θ' = θ + b` of `L` over `B`, with `b` a sum of monomials, whose support `a'` has these properties: the group generated by `T` and `a'` contains the group generated by `T` and `a`, and it contains each element of `l`. The proof is an induction on `l`. Each step adds one monomial below the support (`exists_lt_mem_closure`). -/
theorem exists_isSupport_mem_closure (T : Set G) (l : List G) {L : IntermediateField k Ω} {θ : Ω}
    {a : ℕ → G} {c : ℕ → k} (hC : IsCoordinateOver W (unionBase k W φ) L θ)
    (hs : IsSupport k W φ θ a c) : ∃ (θ' : Ω) (a' : ℕ → G) (c' : ℕ → k),
      IsCoordinateOver W (unionBase k W φ) L θ' ∧ IsSupport k W φ θ' a' c' ∧
      Subgroup.closure (T ∪ Set.range a) ≤ Subgroup.closure (T ∪ Set.range a') ∧
      ∀ h ∈ l, h ∈ Subgroup.closure (T ∪ Set.range a') := by
  induction l generalizing θ a c with
  | nil => exact ⟨θ, a, c, hC, hs, le_rfl, by simp⟩
  | cons h l ih =>
    obtain ⟨h', hh', hmem⟩ := exists_lt_mem_closure hs T h
    obtain ⟨θ', a', c', hC', hs', hle, hl⟩ :=
      ih (isCoordinateOver_add hC (mem_unionBase (k := k) (W := W) φ h')) (isSupport_add hs hh')
    refine ⟨θ', a', c', hC', hs', (closure_le_closure_seqCons T a h').trans hle, fun h₀ hh₀ => ?_⟩
    rcases List.mem_cons.1 hh₀ with rfl | hh₀
    · exact hle hmem
    · exact hl h₀ hh₀

end Change

/-! ### The hypothesis `MonomialChange` -/

/-- **The finite index of the group of the support** (Volume 9, Lemma 5.5.2, part 3, of the handbook). In the setting of Section 5.4, let `s ∈ K` be a coordinate of `K^h` over the union base `B` with the support `(a, c)`. Then the group `G_s` generated by the values of `x` and the `a_n` has finite index in the value group `G`. The handbook proves `(G : G_s) ≤ [K : k(x, s)]` from part 2 of the lemma (the value group of `k(x, s)` is `G_s`) and the fundamental inequality. Part 2 uses the algebraic maximality of the union base of `G_s` and Kaplansky's theorem. This file does not prove the hypothesis. The file `Singularity.Valuation.T2SupportFiniteIndex` proves it for `p` prime with the best approximation over the full union base. -/
def SupportFiniteIndex (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (s : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      IsCoordinateOver W (unionBase k W φ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (algebraMap K Ω s) →
      IsSupport k W φ (algebraMap K Ω s) a c →
        (Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a)).FiniteIndex

/-- **The change by monomials** (Volume 9, Theorem 5.5.3, step 2 of the proof, of the handbook). The hypothesis `SupportFiniteIndex p r` (Lemma 5.5.2, part 3) gives the hypothesis `Singularity.T2Assembly.MonomialChange p r`. Let `H` be the group generated by the values of `x` and the support of `s`. It has finite index, so a finite list `l` of representatives of `G / H` exists. The change by the monomials of `l` (`exists_isSupport_mem_closure`) gives a coordinate whose support generates a group that contains `H` and `l`, so it is `G`. -/
theorem monomialChange_of_supportFiniteIndex {p r : ℕ} (hF : SupportFiniteIndex.{u} p r) :
    MonomialChange.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ s a c hM hφ hC hs
  set T := Set.range (fun i => Additive.toMul (g i)) with hT
  set H := Subgroup.closure (T ∪ Set.range a) with hH
  have : H.FiniteIndex := hF k K Ω V W hS g x φ s a c hM hφ hC hs
  obtain ⟨F, hFin⟩ := (Set.finite_range (fun q : V.ValueGroupˣ ⧸ H => q.out)).exists_finset_coe
  obtain ⟨w₁, a', c', hC', hs', hle, hl⟩ := exists_isSupport_mem_closure T F.toList hC hs
  refine ⟨w₁, a', c', hC', hs', eq_top_iff.2 fun u _ => ?_⟩
  obtain ⟨⟨h₀, hh₀⟩, hu⟩ := QuotientGroup.mk_out_eq_mul H u
  have hout : (u : V.ValueGroupˣ ⧸ H).out ∈ Subgroup.closure (T ∪ Set.range a') :=
    hl _ (Finset.mem_toList.2 (by
      rw [← Finset.mem_coe, hFin]
      exact ⟨_, rfl⟩))
  rw [hu] at hout
  simpa using mul_mem hout (inv_mem (hle hh₀))

end T2RationalSubfield

end Singularity
