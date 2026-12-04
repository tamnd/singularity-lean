/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# The ring `S = R ∩ F` of Theorem 6.7.4, Case 1, Step 4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D2 of the plan for (UP_m) when the value group is not finitely generated (box C2 of the blueprint L2). It proves Step 4 of Case 1 of Theorem 6.7.4 of the handbook: the ring `S = R ∩ F` is a local ring, essentially of finite type over `k`, with the residue field `k`, the fraction field `F` and the dimension of `R`.

## The setting

The field `k` is perfect of characteristic `p`, and `K` is a field that contains `k`. The ring `R` is a local `k`-subalgebra of `K`, essentially of finite type over `k`. The field `F` is an intermediate field of `K / k` with `K^p ⊆ F`. In the handbook `K = F'`, `R` is a good ring of `F'` and `F` is the kernel of the derivation `D`, so `F'^p ⊆ F`. The ring `S` is `kerRing R F = R ⊓ F`.

## Main results

* `inv_mem_kerRing`, `isUnit_kerRing_iff`: an element of `S` that is a unit of `R` is a unit of `S`.
* `kerRing.isLocalRing`, `mem_maximalIdeal_kerRing_iff`: `S` is local, with the maximal ideal `S ∩ 𝔪_R`.
* `surjective_algebraMap_residueField_kerRing`: if the residue field of `R` is `k`, then the residue field of `S` is `k`.
* `dominates_kerRing`: if a valuation `ν` dominates `R`, then it dominates `S`.
* `powSubalgebra`, `frobeniusEquiv`: the ring `R^p = {f^p : f ∈ R}` and the isomorphism `R ≅ R^p`.
* `exists_finset_adjoin_eq`: `R` is generated as an algebra over `R^p` by a finite set of integral elements, so `R` is a finite `R^p`-module.
* `fg_kerSubmodule`: `S` is a finitely generated `R^p`-module.
* `essFiniteType_kerRing`, `isNoetherianRing_kerRing`: `S` is essentially of finite type over `k`, so it is noetherian.
* `exists_eq_div_kerRing`: if `K` is the fraction field of `R`, then each element of `F` is a quotient of two elements of `S`, so `F` is the fraction field of `S`.
* `primeSpectrumOrderIso`, `ringKrullDim_eq_of_pow`: if `B ⊆ A` and `a^p ∈ B` for each `a ∈ A`, then the prime ideals of `A` and `B` correspond, and `dim A = dim B`.
* `ringKrullDim_kerRing`: `dim S = dim R`.
* `caseOne_step_four`: the results above together.

## The proof

The first claims follow the handbook. If `s ∈ S` is a unit of `R`, then `s^(-1) ∈ R ∩ F = S`. For the finiteness, the handbook writes `R = B_𝔮` with `B = k[b_1, ..., b_r]`. The file takes the finite set `σ` of `Algebra.EssFiniteType`. Each `b ∈ σ` is a root of `X^p - b^p` with `b^p ∈ R^p`, so `R^p[σ]` is a finite `R^p`-module (`fg_adjoin_of_finite`). Each `f ∈ R` is `f = g / t` with `g, t ∈ k[σ]` and `t` a unit of `R`, so `f = (t^(-1))^p (g t^(p-1))` is in `R^p[σ]`, because `k = k^p`. The ring `R^p` is isomorphic to `R` by the Frobenius map, so it is noetherian, and `S` is a finitely generated `R^p`-submodule of `R`, spanned by a finite set `U`. Then each `s ∈ S` has a `t ∈ k[σ]` that is a unit of `R` with `t^p s ∈ k[σ^p, U]`. Since `t^p` is a unit of `S`, the ring `S` is essentially of finite type over `k` with the finite set `σ^p ∪ U`. This replaces the ring `C_(𝔮')` of the handbook by the same finite set.

For the dimension the handbook uses (D1) of Lemma 3.43.2, `dim S = trdeg_k F = m + 1`. The file proves `dim S = dim R` instead. The map `𝔓 ↦ 𝔓 ∩ S` is a bijection of prime ideals, with the inverse `𝔔 ↦ {a ∈ R : a^p ∈ 𝔔}`, and both maps keep the order. For a good ring `R`, `dim R = m + 1`, so the two forms agree.

## The scope of the result

* The fraction field claim is stated element by element: each `a ∈ F` is `b / c` with `b, c ∈ S` and `c ≠ 0`.
* Step 5 of Case 1 (the parameters `ξ'` and `t^p` generate `𝔪_S`, so `S` is regular) is not in this file.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Theorem 6.7.4, Case 1, Step 4. Chapter 7 has no restatement of Section 6.7.
* The handbook, Volume 9, Section 3.43: Lemma 3.43.2, (D1), and Section 3.50: Definition 3.50.1 (good ring).
* The research notes on Target T3: A11 (link L9, part (a)), the referee report VA10e (Case 1, Step 4) and the blueprint L2, box C2.
-/

namespace Singularity

namespace T3StepKernelRing

open IsLocalRing

/-! ### Prime ideals of a ring that contains all `p`-th powers -/

section PrimeSpectrum

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
  (f : B →+* A) (hf : Function.Injective f) (h : ∀ a : A, ∃ b, f b = a ^ p)

/-- The ideal `{a ∈ A : a^p ∈ f(Q)}` of `A` for an ideal `Q` of `B`. -/
def powIdeal (Q : Ideal B) : Ideal A where
  carrier := {a | ∃ b ∈ Q, f b = a ^ p}
  add_mem' := by
    rintro a c ⟨b, hb, hab⟩ ⟨d, hd, hcd⟩
    exact ⟨b + d, Q.add_mem hb hd, by rw [map_add, hab, hcd, add_pow_char]⟩
  zero_mem' := ⟨0, Q.zero_mem, by rw [map_zero, zero_pow hp.out.ne_zero]⟩
  smul_mem' := by
    rintro r a ⟨b, hb, hab⟩
    obtain ⟨c, hc⟩ := h r
    exact ⟨c * b, Q.mul_mem_left c hb, by rw [map_mul, hc, hab, smul_eq_mul, mul_pow]⟩

theorem mem_powIdeal {Q : Ideal B} {a : A} :
    a ∈ powIdeal f h Q ↔ ∃ b ∈ Q, f b = a ^ p :=
  Iff.rfl

include hf in
/-- The ideal `{a ∈ A : a^p ∈ f(Q)}` is prime when `Q` is prime. -/
theorem powIdeal_isPrime (Q : Ideal B) [hQ : Q.IsPrime] : (powIdeal f h Q).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    rintro ⟨b, hb, hb1⟩
    rw [one_pow, ← map_one f] at hb1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (hf hb1 ▸ hb))
  · rintro a c ⟨b, hb, hab⟩
    obtain ⟨b₁, h₁⟩ := h a
    obtain ⟨b₂, h₂⟩ := h c
    have hb' : b = b₁ * b₂ := hf (by rw [hab, map_mul, h₁, h₂, mul_pow])
    rcases hQ.mem_or_mem (hb' ▸ hb) with h' | h'
    · exact Or.inl ⟨b₁, h', h₁⟩
    · exact Or.inr ⟨b₂, h', h₂⟩

include hf in
theorem comap_powIdeal (Q : Ideal B) [hQ : Q.IsPrime] : (powIdeal f h Q).comap f = Q := by
  ext b
  rw [Ideal.mem_comap, mem_powIdeal]
  constructor
  · rintro ⟨c, hc, hcb⟩
    rw [← map_pow] at hcb
    rw [hf hcb] at hc
    exact (hQ.pow_mem_iff_mem p hp.out.pos).1 hc
  · intro hb
    exact ⟨b ^ p, Q.pow_mem_of_mem hb p hp.out.pos, map_pow f b p⟩

theorem powIdeal_comap (P : Ideal A) [hP : P.IsPrime] : powIdeal f h (P.comap f) = P := by
  ext a
  rw [mem_powIdeal]
  constructor
  · rintro ⟨b, hb, hab⟩
    rw [Ideal.mem_comap, hab] at hb
    exact (hP.pow_mem_iff_mem p hp.out.pos).1 hb
  · intro ha
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, by rw [Ideal.mem_comap, hb]; exact P.pow_mem_of_mem ha p hp.out.pos, hb⟩

/-- **The prime ideals of `A` and `B` correspond.** If `f : B → A` is injective and each `a^p` is in the image of `f`, then `𝔓 ↦ f^(-1)(𝔓)` is an order isomorphism of the prime spectra, with the inverse `𝔔 ↦ {a : a^p ∈ f(𝔔)}`. -/
noncomputable def primeSpectrumOrderIso : PrimeSpectrum A ≃o PrimeSpectrum B where
  toFun P := ⟨P.asIdeal.comap f, inferInstance⟩
  invFun Q := ⟨powIdeal f h Q.asIdeal, powIdeal_isPrime f hf h Q.asIdeal⟩
  left_inv P := PrimeSpectrum.ext (powIdeal_comap f h P.asIdeal)
  right_inv Q := PrimeSpectrum.ext (comap_powIdeal f hf h Q.asIdeal)
  map_rel_iff' {P P'} := by
    change P.asIdeal.comap f ≤ P'.asIdeal.comap f ↔ P.asIdeal ≤ P'.asIdeal
    refine ⟨fun hle => ?_, fun hle => Ideal.comap_mono hle⟩
    rw [← powIdeal_comap f h P.asIdeal, ← powIdeal_comap f h P'.asIdeal]
    rintro a ⟨b, hb, hab⟩
    exact ⟨b, hle hb, hab⟩

include f hf h in
/-- **The dimension does not change.** If `f : B → A` is injective and each `a^p` is in the image of `f`, then `dim B = dim A`. -/
theorem ringKrullDim_eq_of_pow : ringKrullDim B = ringKrullDim A :=
  (Order.krullDim_eq_of_orderIso (primeSpectrumOrderIso f hf h)).symm

end PrimeSpectrum

/-! ### Units of a subalgebra of a field -/

section Units

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem inv_mem_of_isUnit {A : Subalgebra k K} {x : A} (hx : IsUnit x) : (x : K)⁻¹ ∈ A := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : ((u : A) : K) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Subalgebra.coe_mul, u.mul_inv, Subalgebra.coe_one]
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Aˣ) : A).2

theorem isUnit_of_inv_mem {A : Subalgebra k K} {x : A} (h0 : (x : K) ≠ 0)
    (h : (x : K)⁻¹ ∈ A) : IsUnit x :=
  isUnit_iff_exists_inv.2 ⟨⟨_, h⟩, Subtype.ext (by simp [h0])⟩

theorem ne_zero_of_isUnit {A : Subalgebra k K} {x : A} (hx : IsUnit x) : (x : K) ≠ 0 := by
  intro h0
  have := inv_mem_of_isUnit hx
  obtain ⟨u, rfl⟩ := hx
  have h1 : ((u : A) : K) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Subalgebra.coe_mul, u.mul_inv, Subalgebra.coe_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Membership in `k[s]` inside a subalgebra `A` is membership in `k[s]` inside `K`. -/
theorem mem_adjoin_iff_val {A : Subalgebra k K} {s : Set A} {x : A} :
    x ∈ Algebra.adjoin k s ↔ (x : K) ∈ Algebra.adjoin k (Subtype.val '' s) := by
  have hmap := AlgHom.map_adjoin A.val s
  rw [Subalgebra.coe_val] at hmap
  rw [← hmap]
  constructor
  · intro hx
    exact Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hx
    rwa [Subtype.val_injective hyx] at hy

end Units

/-! ### The ring `S = R ∩ F`: local, residue field, domination -/

section Local

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The ring `S = R ∩ F` of Step 4.** -/
def kerRing (R : Subalgebra k K) (F : IntermediateField k K) : Subalgebra k K :=
  R ⊓ F.toSubalgebra

variable (R : Subalgebra k K) (F : IntermediateField k K)

theorem mem_kerRing {x : K} : x ∈ kerRing R F ↔ x ∈ R ∧ x ∈ F :=
  Iff.rfl

theorem kerRing_le : kerRing R F ≤ R :=
  inf_le_left

/-- **Step 4.** If `s ∈ S` and `s` is a unit of `R`, then `s^(-1) ∈ S`. -/
theorem inv_mem_kerRing {x : kerRing R F} (hx : IsUnit (Subalgebra.inclusion (kerRing_le R F) x)) :
    (x : K)⁻¹ ∈ kerRing R F :=
  (mem_kerRing R F).2 ⟨inv_mem_of_isUnit hx, F.inv_mem ((mem_kerRing R F).1 x.2).2⟩

theorem isUnit_kerRing_iff (x : kerRing R F) :
    IsUnit x ↔ IsUnit (Subalgebra.inclusion (kerRing_le R F) x) := by
  refine ⟨fun hx => hx.map _, fun hx => isUnit_of_inv_mem ?_ (inv_mem_kerRing R F hx)⟩
  have h0 := ne_zero_of_isUnit hx
  exact h0

/-- **Step 4.** If `R` is local, then `S = R ∩ F` is local. -/
instance kerRing.isLocalRing [IsLocalRing R] : IsLocalRing (kerRing R F) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_kerRing_iff, isUnit_kerRing_iff, map_sub, map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

/-- **Step 4.** The maximal ideal of `S` is `S ∩ 𝔪_R`. -/
theorem mem_maximalIdeal_kerRing_iff [IsLocalRing R] (x : kerRing R F) :
    x ∈ maximalIdeal (kerRing R F) ↔
      Subalgebra.inclusion (kerRing_le R F) x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_kerRing_iff]

/-- **Step 4.** If the residue field of `R` is `k`, then the residue field of `S` is `k`. -/
theorem surjective_algebraMap_residueField_kerRing [IsLocalRing R]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    Function.Surjective (algebraMap k (ResidueField (kerRing R F))) := by
  intro y
  obtain ⟨s, rfl⟩ := residue_surjective y
  obtain ⟨c, hc⟩ := hres (residue R (Subalgebra.inclusion (kerRing_le R F) s))
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k R (ResidueField R)] at hc
  rw [IsScalarTower.algebraMap_apply k (kerRing R F) (ResidueField (kerRing R F))]
  have h1 : algebraMap k R c - Subalgebra.inclusion (kerRing_le R F) s ∈ maximalIdeal R :=
    Ideal.Quotient.eq.1 hc
  have h2 : algebraMap k (kerRing R F) c - s ∈ maximalIdeal (kerRing R F) := by
    rw [mem_maximalIdeal_kerRing_iff, map_sub, AlgHom.commutes]
    exact h1
  exact Ideal.Quotient.eq.2 h2

/-- **Step 4.** If a valuation `ν` dominates `R`, then it dominates `S`. -/
theorem dominates_kerRing [IsLocalRing R] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hR : ∀ x : R, v x ≤ 1)
    (hm : ∀ x : R, x ∈ maximalIdeal R → v x < 1) :
    (∀ x : kerRing R F, v x ≤ 1) ∧
      ∀ x : kerRing R F, x ∈ maximalIdeal (kerRing R F) → v x < 1 :=
  ⟨fun x => hR (Subalgebra.inclusion (kerRing_le R F) x), fun x hx =>
    hm (Subalgebra.inclusion (kerRing_le R F) x) ((mem_maximalIdeal_kerRing_iff R F x).1 hx)⟩

end Local

/-! ### The ring `R^p` and the finiteness of `S` -/

section Finite

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p] [PerfectRing k p] [CharP K p]

variable (p) in
/-- **The ring `R^p = {f^p : f ∈ R}`.** It is a `k`-subalgebra, because `k = k^p`. -/
def powSubalgebra (R : Subalgebra k K) : Subalgebra k K where
  carrier := {y | ∃ x ∈ R, x ^ p = y}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, R.mul_mem hx hy, mul_pow x y p⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, R.add_mem hx hy, add_pow_char x y p⟩
  algebraMap_mem' c := by
    obtain ⟨d, hd⟩ := surjective_frobenius k p c
    refine ⟨algebraMap k K d, R.algebraMap_mem d, ?_⟩
    rw [← map_pow, ← hd, frobenius_def]

variable (R : Subalgebra k K)

theorem mem_powSubalgebra {y : K} :
    y ∈ powSubalgebra p R ↔ ∃ x ∈ R, x ^ p = y :=
  Iff.rfl

theorem pow_mem_powSubalgebra {x : K} (hx : x ∈ R) : x ^ p ∈ powSubalgebra p R :=
  (mem_powSubalgebra R).2 ⟨x, hx, rfl⟩

theorem powSubalgebra_le : powSubalgebra p R ≤ R := by
  rintro _ ⟨x, hx, rfl⟩
  exact R.pow_mem hx p

/-- **The Frobenius isomorphism `R ≅ R^p`.** -/
noncomputable def frobeniusEquiv : R ≃+* powSubalgebra p R :=
  RingEquiv.ofBijective (R := R) (S := powSubalgebra p R)
    ({toFun := fun x => ⟨(x : K) ^ p, pow_mem_powSubalgebra R x.2⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun x y => Subtype.ext (mul_pow (x : K) y p)
      map_zero' := Subtype.ext (zero_pow hp.out.ne_zero)
      map_add' := fun x y => Subtype.ext (add_pow_char (x : K) y p) } : R →+* powSubalgebra p R)
    ⟨fun x y hxy => Subtype.ext (frobenius_inj K p (congrArg Subtype.val hxy)), by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- **`R^p` is noetherian**, since it is isomorphic to `R`. -/
theorem isNoetherianRing_powSubalgebra [IsNoetherianRing R] :
    IsNoetherianRing (powSubalgebra p R) :=
  isNoetherianRing_of_ringEquiv R (frobeniusEquiv R)

omit [CharP k p] [PerfectRing k p] in
/-- The `p`-th power of an element of `k[σ]` is in `k[σ^p]`. -/
theorem pow_mem_adjoin_pow {σ : Set K} {b : K} (hb : b ∈ Algebra.adjoin k σ) :
    b ^ p ∈ Algebra.adjoin k ((· ^ p) '' σ) := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap c => rw [← map_pow]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [add_pow_char]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [mul_pow]; exact mul_mem hx hy

/-- **`R` is essentially of finite type**, in terms of elements of `K`. There is a finite set `σ ⊆ R` such that each `f ∈ R` has some `t ∈ k[σ]`, `t ≠ 0`, with `t^(-1) ∈ R` and `f t ∈ k[σ]`. -/
theorem exists_finset_of_essFiniteType [Algebra.EssFiniteType k R] :
    ∃ σ : Finset K, (σ : Set K) ⊆ R ∧ ∀ x ∈ R, ∃ t ∈ Algebra.adjoin k (σ : Set K),
      t ≠ 0 ∧ t⁻¹ ∈ R ∧ x * t ∈ Algebra.adjoin k (σ : Set K) := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k R).1 ‹Algebra.EssFiniteType k R›
  refine ⟨σ.image Subtype.val, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro x hx
    obtain ⟨t, ht, hu, hxt⟩ := hσ ⟨x, hx⟩
    rw [Finset.coe_image]
    exact ⟨t, mem_adjoin_iff_val.1 ht, ne_zero_of_isUnit hu, inv_mem_of_isUnit hu,
      mem_adjoin_iff_val.1 hxt⟩

/-- **`R` is finite over `R^p`.** With the finite set `σ` of `exists_finset_of_essFiniteType`, the ring `R` is `R^p[σ]`, and `R^p[σ]` is a finitely generated `R^p`-module. -/
theorem exists_finset_adjoin_eq [Algebra.EssFiniteType k R] :
    ∃ σ : Finset K, (σ : Set K) ⊆ R ∧
      (∀ x ∈ R, ∃ t ∈ Algebra.adjoin k (σ : Set K),
        t ≠ 0 ∧ t⁻¹ ∈ R ∧ x * t ∈ Algebra.adjoin k (σ : Set K)) ∧
      (Algebra.adjoin (powSubalgebra p R) (σ : Set K)).toSubmodule.FG ∧
      ∀ x : K, x ∈ R ↔ x ∈ Algebra.adjoin (powSubalgebra p R) (σ : Set K) := by
  obtain ⟨σ, hσR, hσ⟩ := exists_finset_of_essFiniteType R
  refine ⟨σ, hσR, hσ, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine fg_adjoin_of_finite σ.finite_toSet fun x hx => ?_
    refine ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, pow_mem_powSubalgebra R (hσR hx)⟩,
      Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp [Polynomial.eval₂_sub]
  · obtain ⟨t, ht, ht0, htR, hxt⟩ := hσ x hx
    have hle : Algebra.adjoin k (σ : Set K) ≤
        (Algebra.adjoin (powSubalgebra p R) (σ : Set K)).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h1 : x * t * t ^ (p - 1) ∈ Algebra.adjoin (powSubalgebra p R) (σ : Set K) :=
      hle (mul_mem hxt (pow_mem ht _))
    have h2 : x = (t⁻¹) ^ p * (x * t * t ^ (p - 1)) := by
      have htp : t ^ p = t * t ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
      rw [mul_assoc, ← htp, inv_pow, ← mul_assoc, mul_comm _ x, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero p ht0), mul_one]
    rw [h2]
    exact Subalgebra.smul_mem _ h1 (⟨_, pow_mem_powSubalgebra R htR⟩ : powSubalgebra p R)
  · induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hσR hy
    | algebraMap c => exact powSubalgebra_le R c.2
    | add y z _ _ hy hz => exact R.add_mem hy hz
    | mul y z _ _ hy hz => exact R.mul_mem hy hz

variable (F : IntermediateField k K)

omit hp [CharP k p] [PerfectRing k p] [CharP K p] in
theorem pow_mem_kerRing (hF : ∀ x : K, x ^ p ∈ F) {x : K} (hx : x ∈ R) :
    x ^ p ∈ kerRing R F :=
  (mem_kerRing R F).2 ⟨R.pow_mem hx p, hF x⟩

theorem powSubalgebra_le_kerRing (hF : ∀ x : K, x ^ p ∈ F) : powSubalgebra p R ≤ kerRing R F := by
  rintro _ ⟨x, hx, rfl⟩
  exact pow_mem_kerRing R F hF hx

/-- The ring `S` as an `R^p`-submodule of `K`. -/
def kerSubmodule (hF : ∀ x : K, x ^ p ∈ F) : Submodule (powSubalgebra p R) K where
  carrier := kerRing R F
  add_mem' := (kerRing R F).add_mem
  zero_mem' := (kerRing R F).zero_mem
  smul_mem' c _ hx := (kerRing R F).mul_mem (powSubalgebra_le_kerRing R F hF c.2) hx

/-- **Step 4.** The ring `S` is a finitely generated `R^p`-module. -/
theorem fg_kerSubmodule [Algebra.EssFiniteType k R] (hF : ∀ x : K, x ^ p ∈ F) :
    (kerSubmodule R F hF).FG := by
  obtain ⟨σ, -, -, hfg, hR⟩ := exists_finset_adjoin_eq (p := p) R
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
  have : IsNoetherianRing (powSubalgebra p R) := isNoetherianRing_powSubalgebra R
  have hN := isNoetherian_of_fg_of_noetherian _ hfg
  refine isNoetherian_submodule.1 hN _ fun x hx => ?_
  exact (hR x).1 ((kerRing_le R F) hx)

/-- **Step 4.** The ring `S` is essentially of finite type over `k`. -/
theorem essFiniteType_kerRing [Algebra.EssFiniteType k R] (hF : ∀ x : K, x ^ p ∈ F) :
    Algebra.EssFiniteType k (kerRing R F) := by
  classical
  obtain ⟨σ, hσR, hσ, -, -⟩ := exists_finset_adjoin_eq (p := p) R
  obtain ⟨U, hU⟩ := fg_kerSubmodule R F hF
  set T : Finset K := σ.image (· ^ p) ∪ U with hT
  have hTS : ∀ x ∈ T, x ∈ kerRing R F := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact pow_mem_kerRing R F hF (hσR hy)
    · have : x ∈ kerSubmodule R F hF := hU ▸ Submodule.subset_span hx
      exact this
  have hpowT : Algebra.adjoin k ((· ^ p) '' (σ : Set K)) ≤ Algebra.adjoin k (T : Set K) := by
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
  -- Each `s ∈ S` has a denominator `t^p` with `t ∈ k[σ]` and `t^(-1) ∈ R`.
  have key : ∀ s ∈ kerRing R F, ∃ t ∈ Algebra.adjoin k (σ : Set K),
      t ≠ 0 ∧ t⁻¹ ∈ R ∧ t ^ p * s ∈ Algebra.adjoin k (T : Set K) := by
    intro s hs
    have hs' : s ∈ Submodule.span (powSubalgebra p R) (U : Set K) := by
      rw [hU]; exact hs
    clear hs
    induction hs' using Submodule.span_induction with
    | mem x hx =>
      refine ⟨1, one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem R, ?_⟩
      rw [one_pow, one_mul]
      exact Algebra.subset_adjoin (Finset.mem_union_right _ hx)
    | zero =>
      exact ⟨1, one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem R, by
        rw [mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨t₁, ht₁, h₁0, h₁R, h₁⟩ := hx
      obtain ⟨t₂, ht₂, h₂0, h₂R, h₂⟩ := hy
      refine ⟨t₁ * t₂, mul_mem ht₁ ht₂, mul_ne_zero h₁0 h₂0, by
        rw [mul_inv]; exact R.mul_mem h₁R h₂R, ?_⟩
      have e : (t₁ * t₂) ^ p * (x + y) = t₂ ^ p * (t₁ ^ p * x) + t₁ ^ p * (t₂ ^ p * y) := by ring
      rw [e]
      exact add_mem (mul_mem (hpowT (pow_mem_adjoin_pow ht₂)) h₁)
        (mul_mem (hpowT (pow_mem_adjoin_pow ht₁)) h₂)
    | smul c x _ hx =>
      obtain ⟨t₁, ht₁, h₁0, h₁R, h₁⟩ := hx
      obtain ⟨g, hg, hgc⟩ := (mem_powSubalgebra R).1 c.2
      obtain ⟨t₂, ht₂, h₂0, h₂R, h₂⟩ := hσ g hg
      refine ⟨t₂ * t₁, mul_mem ht₂ ht₁, mul_ne_zero h₂0 h₁0, by
        rw [mul_inv]; exact R.mul_mem h₂R h₁R, ?_⟩
      have e : (t₂ * t₁) ^ p * (c • x) = (g * t₂) ^ p * (t₁ ^ p * x) := by
        rw [Subalgebra.smul_def, ← hgc]; ring
      rw [e]
      exact mul_mem (hpowT (pow_mem_adjoin_pow h₂)) h₁
  -- The finite set of `S`.
  set σS : Finset (kerRing R F) := T.subtype (· ∈ kerRing R F) with hσS
  have himage : Subtype.val '' (σS : Set (kerRing R F)) = (T : Set K) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Finset.mem_subtype.1 hy
    · intro hx
      exact ⟨⟨x, hTS x hx⟩, Finset.mem_subtype.2 hx, rfl⟩
  refine (Algebra.essFiniteType_iff k (kerRing R F)).2 ⟨σS, fun s => ?_⟩
  obtain ⟨t, ht, ht0, htR, hts⟩ := key s s.2
  refine ⟨⟨t ^ p, pow_mem_kerRing R F hF (Algebra.adjoin_le hσR ht)⟩, ?_, ?_, ?_⟩
  · rw [mem_adjoin_iff_val, himage]
    exact hpowT (pow_mem_adjoin_pow ht)
  · refine isUnit_of_inv_mem (pow_ne_zero p ht0) ?_
    rw [← inv_pow]
    exact pow_mem_kerRing R F hF htR
  · rw [mem_adjoin_iff_val, himage, Subalgebra.coe_mul, mul_comm]
    exact hts

/-- **Step 4.** The ring `S` is noetherian. -/
theorem isNoetherianRing_kerRing [Algebra.EssFiniteType k R] (hF : ∀ x : K, x ^ p ∈ F) :
    IsNoetherianRing (kerRing R F) := by
  have := essFiniteType_kerRing (p := p) R F hF
  exact Algebra.EssFiniteType.isNoetherianRing k (kerRing R F)

omit [CharP k p] [PerfectRing k p] [CharP K p] in
/-- **Step 4, `Frac S = F`.** If `K` is the fraction field of `R`, then each `a ∈ F` is `b / c` with `b, c ∈ S` and `c ≠ 0`: take `c = d^p` and `b = a d^p` for `a = e / d`. -/
theorem exists_eq_div_kerRing [IsFractionRing R K]
    (hF : ∀ x : K, x ^ p ∈ F) {a : K} (ha : a ∈ F) :
    ∃ b ∈ kerRing R F, ∃ c ∈ kerRing R F, c ≠ 0 ∧ a = b / c := by
  obtain ⟨e, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have hd0 : (d : K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hd
    exact fun h => this (Subtype.ext h)
  have hdp : (d : K) ^ p ≠ 0 := pow_ne_zero p hd0
  have hb : (e : K) / d * (d : K) ^ p = e * (d : K) ^ (p - 1) := by
    have htp : (d : K) ^ p = d * (d : K) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [htp]; field_simp
  refine ⟨(e : K) / d * (d : K) ^ p, (mem_kerRing R F).2 ⟨?_, F.mul_mem ha (hF _)⟩,
    (d : K) ^ p, pow_mem_kerRing R F hF d.2, hdp, ?_⟩
  · rw [hb]; exact R.mul_mem e.2 (R.pow_mem d.2 _)
  · rw [mul_div_assoc, div_self hdp, mul_one]
    rfl

omit [CharP k p] [PerfectRing k p] in
/-- **Step 4, the dimension.** `dim S = dim R`. -/
theorem ringKrullDim_kerRing (hF : ∀ x : K, x ^ p ∈ F) :
    ringKrullDim (kerRing R F) = ringKrullDim R := by
  have : CharP R p := (R.val.toRingHom.charP_iff Subtype.val_injective p).2 inferInstance
  refine ringKrullDim_eq_of_pow (p := p) (Subalgebra.inclusion (kerRing_le R F)).toRingHom
    (Subalgebra.inclusion_injective _) fun a => ?_
  exact ⟨⟨(a : K) ^ p, pow_mem_kerRing R F hF a.2⟩, rfl⟩

/-- **Theorem 6.7.4, Case 1, Step 4.** Let `k` be perfect of characteristic `p`, let `R ⊆ K` be a local `k`-algebra, essentially of finite type, with the residue field `k` and the fraction field `K`, and let `F` be an intermediate field with `K^p ⊆ F`. Then `S = R ∩ F` is a local ring, essentially of finite type over `k` and so noetherian, with the residue field `k`, with the maximal ideal `S ∩ 𝔪_R`, with the fraction field `F`, and with `dim S = dim R`. -/
theorem caseOne_step_four [IsLocalRing R] [Algebra.EssFiniteType k R] [IsFractionRing R K]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (hF : ∀ x : K, x ^ p ∈ F) :
    IsLocalRing (kerRing R F) ∧ Algebra.EssFiniteType k (kerRing R F) ∧
      IsNoetherianRing (kerRing R F) ∧
      Function.Surjective (algebraMap k (ResidueField (kerRing R F))) ∧
      (∀ x : kerRing R F, x ∈ maximalIdeal (kerRing R F) ↔
        Subalgebra.inclusion (kerRing_le R F) x ∈ maximalIdeal R) ∧
      (∀ a ∈ F, ∃ b ∈ kerRing R F, ∃ c ∈ kerRing R F, c ≠ 0 ∧ a = b / c) ∧
      ringKrullDim (kerRing R F) = ringKrullDim R :=
  ⟨inferInstance, essFiniteType_kerRing R F hF, isNoetherianRing_kerRing R F hF,
    surjective_algebraMap_residueField_kerRing R F hres, mem_maximalIdeal_kerRing_iff R F,
    fun _ ha => exists_eq_div_kerRing R F hF ha, ringKrullDim_kerRing R F hF⟩

end Finite

end T3StepKernelRing

end Singularity
