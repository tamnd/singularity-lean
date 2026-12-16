/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallChart

/-!
# Graded saturation in `D_y`

This file proves the graded half of (DS.3d) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item
PC.5c.2 of issue #1432), the residue directions. The paper proof is comment 7614508604.

As in `Singularity.Frames.WallQuotient`, `D` is a subring of `F[t, t⁻¹]`, `y` is a prime of `D`,
and `κ t^d` is a homogeneous fraction when it is a fraction of `D` with a homogeneous denominator
outside `y`. The group `H_y` (`unitDegrees`) is the group of weights of homogeneous units.

Fix an ideal `I` of `D_y`. A homogeneous fraction `κ t^d` is *good* (`IsGoodFrac`) when it lies in
`I` or its weight lies in `H_y`. The good fractions are closed under products. An element of
`D_y` is *good* when it is a sum of good homogeneous fractions, which we test in the fraction field
of `F[t, t⁻¹]` (`toField`): the good elements form a subring (`goodSubring`).

**Graded saturation** (`frac_mem_of_mul_eq`). Let `κ t^d` be a homogeneous fraction with
`d ∉ H_y`, and let `σ, b` be good with `σ` a unit and `κ t^d σ = b`. Some homogeneous component
`σ_m` of `σ` is a unit, so `m ∈ H_y`. Comparing the components of weight `d + m` gives
`κ t^d σ_m = b_{d + m}`. Since `d + m ∉ H_y`, the component `b_{d + m}` lies in `I`, and so does
`κ t^d = b_{d + m} σ_m⁻¹`.

**Homogeneous primes** (`maximalIdeal_le_sup`). If `D` is graded and `y` is homogeneous, the
maximal ideal of `D_y` is spanned by the homogeneous fractions it contains. So if every such
fraction of weight outside `H_y` lies in `J`, then `𝔪 = J + (κ t^d ∈ 𝔪 : d ∈ H_y)`.

## Main results

* `Singularity.WallQuotient.toField_injective`: `D_y` embeds into the fraction field of
  `F[t, t⁻¹]`, with `κ t^d ↦ κ t^d` (`toField_frac`).
* `Singularity.WallQuotient.goodSubring`: the subring of sums of good homogeneous fractions.
* `Singularity.WallQuotient.frac_mem_of_mul_eq`: the graded saturation.
* `Singularity.WallQuotient.maximalIdeal_le_sup`: the maximal ideal at a homogeneous prime.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

variable {F : Type*} [Field F]

section ToField

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

omit [y.IsPrime] in
theorem coe_ne_zero_of_notMem {s : D} (hs : s ∉ y) : (s : F[T;T⁻¹]) ≠ 0 := fun h0 =>
  hs (by rw [show s = 0 from Subtype.ext h0]; exact y.zero_mem)

variable (D y) in
/-- The map `D_y → F(t)` into the fraction field of `F[t, t⁻¹]`. -/
noncomputable def toField : Localization.AtPrime y →+* FractionRing F[T;T⁻¹] :=
  IsLocalization.lift (M := y.primeCompl) (S := Localization.AtPrime y)
    (g := (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹])).comp D.subtype) fun s =>
      IsUnit.mk0 _ fun h0 => coe_ne_zero_of_notMem s.2 (IsFractionRing.to_map_eq_zero_iff.1 h0)

theorem toField_algebraMap (x : D) :
    toField D y (algebraMap D _ x) = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) x :=
  IsLocalization.lift_eq _ x

/-- `κ t^d ↦ κ t^d`. -/
theorem toField_frac {κ : F} {d : ℤ} (h : IsFrac D y κ d) :
    toField D y (frac D y κ d) = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C κ * T d) := by
  obtain ⟨p, c, e, hpc, hpn⟩ := isFrac_iff_exists_fracRep.mp h
  rw [frac_eq ⟨c, e, hpc, hpn⟩, toField, IsLocalization.lift_mk'_spec]
  change algebraMap _ _ (p.1 : F[T;T⁻¹]) = algebraMap _ _ ((p.2 : D) : F[T;T⁻¹]) * _
  rw [hpn, hpc, ← map_mul, C_mul_T_mul_C_mul_T]

/-- **`D_y` embeds into `F(t)`.** -/
theorem toField_injective : Function.Injective (toField D y) := by
  refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
  rw [(IsLocalization.injective (Localization.AtPrime y) y.primeCompl_le_nonZeroDivisors).eq_iff,
    RingHom.comp_apply, RingHom.comp_apply, (IsFractionRing.injective F[T;T⁻¹] _).eq_iff]
  exact Subtype.val_injective.eq_iff.symm

/-- An element whose image in `F(t)` is a Laurent polynomial `p` with homogeneous fractions as
components is the sum of those fractions. -/
theorem eq_sum_frac {x : Localization.AtPrime y} {p : F[T;T⁻¹]}
    (hx : toField D y x = algebraMap _ _ p) (hp : ∀ n, IsFrac D y (p.coeff n) n) :
    x = ∑ n ∈ p.coeff.support, frac D y (p.coeff n) n := by
  refine toField_injective ?_
  rw [hx, map_sum]
  conv_lhs => rw [← sum_components p, map_sum]
  exact Finset.sum_congr rfl fun n _ => (toField_frac (hp n)).symm

end ToField

section Good

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] (I : Ideal (Localization.AtPrime y))

theorem frac_neg {κ : F} {d : ℤ} (h : IsFrac D y κ d) : frac D y (-κ) d = -frac D y κ d :=
  eq_neg_of_add_eq_zero_left (by rw [frac_add h.neg h, neg_add_cancel, frac_zero])

/-- The homogeneous fraction `κ t^d` is good for `I`: it lies in `I`, or `d ∈ H_y`. -/
def IsGoodFrac (κ : F) (d : ℤ) : Prop :=
  IsFrac D y κ d ∧ (frac D y κ d ∈ I ∨ d ∈ unitDegrees D y)

variable {I}

theorem isGoodFrac_zero (d : ℤ) : IsGoodFrac I 0 d :=
  ⟨isFrac_zero d, Or.inl (by rw [frac_zero]; exact I.zero_mem)⟩

theorem IsGoodFrac.add {κ κ' : F} {d : ℤ} (h : IsGoodFrac I κ d) (h' : IsGoodFrac I κ' d) :
    IsGoodFrac I (κ + κ') d := by
  refine ⟨h.1.add h'.1, (em (d ∈ unitDegrees D y)).elim Or.inr fun hd => Or.inl ?_⟩
  rw [← frac_add h.1 h'.1]
  exact I.add_mem (h.2.resolve_right hd) (h'.2.resolve_right hd)

theorem IsGoodFrac.neg {κ : F} {d : ℤ} (h : IsGoodFrac I κ d) : IsGoodFrac I (-κ) d :=
  ⟨h.1.neg, h.2.imp (fun h2 => by rw [frac_neg h.1]; exact I.neg_mem h2) id⟩

theorem IsGoodFrac.mul {κ κ' : F} {d d' : ℤ} (h : IsGoodFrac I κ d) (h' : IsGoodFrac I κ' d') :
    IsGoodFrac I (κ * κ') (d + d') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  rw [← frac_mul h.1 h'.1]
  rcases h.2 with h2 | h2
  · exact Or.inl (I.mul_mem_right _ h2)
  rcases h'.2 with h2' | h2'
  · exact Or.inl (I.mul_mem_left _ h2')
  · exact Or.inr (add_mem h2 h2')

variable (I) in
/-- The good elements: their image in `F(t)` is a Laurent polynomial whose homogeneous components
are good fractions. -/
def goodSet : Set (Localization.AtPrime y) :=
  {x | ∃ p : F[T;T⁻¹], toField D y x = algebraMap _ _ p ∧ ∀ n, IsGoodFrac I (p.coeff n) n}

theorem frac_mem_goodSet {κ : F} {d : ℤ} (h : IsGoodFrac I κ d) : frac D y κ d ∈ goodSet I := by
  refine ⟨C κ * T d, toField_frac h.1, fun n => ?_⟩
  rw [coeff_C_mul_T]
  split_ifs with hn
  · exact hn ▸ h
  · exact isGoodFrac_zero n

theorem zero_mem_goodSet : (0 : Localization.AtPrime y) ∈ goodSet I :=
  ⟨0, by rw [map_zero, map_zero], fun n => by
    rw [← coeffHom_apply, map_zero]
    exact isGoodFrac_zero n⟩

theorem add_mem_goodSet {x x' : Localization.AtPrime y} (hx : x ∈ goodSet I)
    (hx' : x' ∈ goodSet I) : x + x' ∈ goodSet I := by
  obtain ⟨p, hp, hg⟩ := hx
  obtain ⟨p', hp', hg'⟩ := hx'
  refine ⟨p + p', by rw [map_add, map_add, hp, hp'], fun n => ?_⟩
  rw [← coeffHom_apply, map_add, coeffHom_apply, coeffHom_apply]
  exact (hg n).add (hg' n)

theorem neg_mem_goodSet {x : Localization.AtPrime y} (hx : x ∈ goodSet I) : -x ∈ goodSet I := by
  obtain ⟨p, hp, hg⟩ := hx
  refine ⟨-p, by rw [map_neg, map_neg, hp], fun n => ?_⟩
  rw [← coeffHom_apply, map_neg, coeffHom_apply]
  exact (hg n).neg

theorem mul_frac_mem_goodSet {x : Localization.AtPrime y} (hx : x ∈ goodSet I) {κ : F} {d : ℤ}
    (h : IsGoodFrac I κ d) : x * frac D y κ d ∈ goodSet I := by
  obtain ⟨p, hp, hg⟩ := hx
  refine ⟨p * (C κ * T d), by rw [map_mul, map_mul, hp, toField_frac h.1], fun n => ?_⟩
  rw [coeff_mul_C_mul_T]
  have := (hg (n - d)).mul h
  rwa [sub_add_cancel] at this

theorem sum_mem_goodSet {ι : Type*} (S : Finset ι) {x : ι → Localization.AtPrime y}
    (hx : ∀ i ∈ S, x i ∈ goodSet I) : ∑ i ∈ S, x i ∈ goodSet I :=
  Finset.sum_induction _ (· ∈ goodSet I) (fun _ _ => add_mem_goodSet) zero_mem_goodSet hx

theorem mul_mem_goodSet {x x' : Localization.AtPrime y} (hx : x ∈ goodSet I)
    (hx' : x' ∈ goodSet I) : x * x' ∈ goodSet I := by
  obtain ⟨p', hp', hg'⟩ := hx'
  rw [eq_sum_frac hp' fun n => (hg' n).1, Finset.mul_sum]
  exact sum_mem_goodSet _ fun n _ => mul_frac_mem_goodSet hx (hg' n)

variable (I) in
/-- The subring of good elements of `D_y`: sums of homogeneous fractions that lie in `I` or have
weight in `H_y`. -/
def goodSubring : Subring (Localization.AtPrime y) where
  carrier := goodSet I
  mul_mem' := mul_mem_goodSet
  one_mem' := frac_one (D := D) (y := y) ▸
    frac_mem_goodSet ⟨isFrac_of_mem (by simp [T_zero]), Or.inr (zero_mem _)⟩
  add_mem' := add_mem_goodSet
  zero_mem' := zero_mem_goodSet
  neg_mem' := neg_mem_goodSet

theorem mem_goodSubring {x : Localization.AtPrime y} :
    x ∈ goodSubring I ↔
      ∃ p : F[T;T⁻¹], toField D y x = algebraMap _ _ p ∧ ∀ n, IsGoodFrac I (p.coeff n) n :=
  Iff.rfl

theorem frac_mem_goodSubring {κ : F} {d : ℤ} (h : IsGoodFrac I κ d) :
    frac D y κ d ∈ goodSubring I :=
  frac_mem_goodSet h

/-- **Graded saturation.** Let `κ t^d` be a homogeneous fraction with `d ∉ H_y`, and let `σ` and
`b` be good, with `σ` a unit and `κ t^d σ = b`. Then `κ t^d ∈ I`. -/
theorem frac_mem_of_mul_eq {κ : F} {d : ℤ} (hκ : IsFrac D y κ d) (hd : d ∉ unitDegrees D y)
    {σ b : Localization.AtPrime y} (hσ : σ ∈ goodSubring I)
    (hσm : σ ∉ maximalIdeal (Localization.AtPrime y)) (hb : b ∈ goodSubring I)
    (h : frac D y κ d * σ = b) : frac D y κ d ∈ I := by
  obtain ⟨p, hp, hg⟩ := hσ
  obtain ⟨p', hp', hg'⟩ := hb
  -- A homogeneous component `σ_m` of `σ` is a unit.
  obtain ⟨m, -, hm⟩ : ∃ m ∈ p.coeff.support, frac D y (p.coeff m) m ∉ maximalIdeal _ := by
    by_contra! hall
    exact hσm ((eq_sum_frac hp fun n => (hg n).1) ▸ Ideal.sum_mem _ hall)
  obtain ⟨hm0, hminv⟩ := (hg m).1.inv_of_notMem hm
  have hmH : m ∈ unitDegrees D y := mem_unitDegrees.2 ⟨_, hm0, (hg m).1, hminv⟩
  -- Compare the components of weight `d + m`.
  have hpp : C κ * T d * p = p' := IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (by
    rw [map_mul, ← toField_frac hκ, ← hp, ← map_mul, h, hp'])
  have hc : p'.coeff (d + m) = κ * p.coeff m := by
    rw [← hpp, coeff_C_mul_T_mul, add_sub_cancel_left]
  have hI : frac D y κ d * frac D y (p.coeff m) m ∈ I := by
    rw [frac_mul hκ (hg m).1, ← hc]
    exact (hg' (d + m)).2.resolve_right fun h' => hd (by simpa using sub_mem h' hmH)
  have hu : IsUnit (frac D y (p.coeff m) m) := by
    by_contra hu
    exact hm ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu))
  exact (Ideal.mul_unit_mem_iff_mem I hu).1 hI

end Good

section Homogeneous

variable (D : Subring F[T;T⁻¹]) (y : Ideal D)

/-- The ideal `y` of `D` is homogeneous: the homogeneous components of its elements that lie in
`D` lie in `y`. -/
def IsHomogeneousPrime : Prop :=
  ∀ x ∈ y, ∀ n, ∀ hn : C ((x : F[T;T⁻¹]).coeff n) * T n ∈ D, (⟨_, hn⟩ : D) ∈ y

variable [y.IsPrime]

/-- The homogeneous fractions in the maximal ideal of `D_y` with weight in `H_y`. -/
def residueSet : Set (F × ℤ) :=
  {s | IsFrac D y s.1 s.2 ∧ s.2 ∈ unitDegrees D y ∧
    frac D y s.1 s.2 ∈ maximalIdeal (Localization.AtPrime y)}

variable {D y}

/-- **The maximal ideal at a homogeneous prime.** Let `D` be graded and `y` homogeneous. If every
homogeneous fraction in the maximal ideal of `D_y` with weight outside `H_y` lies in `J`, then
`𝔪 ⊆ J + (κ t^d ∈ 𝔪 : d ∈ H_y)`. -/
theorem maximalIdeal_le_sup (hD : IsGraded D) (hy : IsHomogeneousPrime D y)
    {J : Ideal (Localization.AtPrime y)}
    (hJ : ∀ κ d, IsFrac D y κ d → d ∉ unitDegrees D y →
      frac D y κ d ∈ maximalIdeal (Localization.AtPrime y) → frac D y κ d ∈ J) :
    maximalIdeal (Localization.AtPrime y) ≤
      J ⊔ Ideal.span ((fun s : F × ℤ => frac D y s.1 s.2) '' residueSet D y) := by
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl x
  change IsLocalization.mk' (Localization.AtPrime y) a s ∈ _ at hx
  change IsLocalization.mk' (Localization.AtPrime y) a s ∈ _
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime y) y] at hx
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  refine Ideal.mul_mem_right _ _ ?_
  have ha : a = ∑ n ∈ (a : F[T;T⁻¹]).coeff.support, (⟨_, hD a a.2 n⟩ : D) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
  rw [ha, map_sum]
  refine Ideal.sum_mem _ fun n _ => ?_
  have hf : IsFrac D y ((a : F[T;T⁻¹]).coeff n) n := isFrac_of_mem (hD a a.2 n)
  have hm : frac D y ((a : F[T;T⁻¹]).coeff n) n ∈ maximalIdeal (Localization.AtPrime y) := by
    rw [frac_of_mem (hD a a.2 n)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).2 (hy a hx n _)
  rw [← frac_of_mem (hD a a.2 n)]
  by_cases hn : n ∈ unitDegrees D y
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨(_, n), ⟨hf, hn, hm⟩, rfl⟩)
  · exact Ideal.mem_sup_left (hJ _ _ hf hn hm)

end Homogeneous

end Singularity.WallQuotient
