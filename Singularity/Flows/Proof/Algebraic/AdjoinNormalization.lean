/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noether normalization inside a subalgebra

Three facts used to bound degrees in Noether normalization:

* a set in which no `n + 1` vectors are linearly independent contains an independent subset of
  at most `n` vectors whose span holds a nonzero multiple of every vector of the set; this is a
  maximal independent subset, which Mathlib provides;
* over a Noetherian ring `T`, if a non-zero-divisor `c` carries a set `B` into a finitely
  generated `T`-module, then finitely many elements of `B` span `B`;
* let `B` be a `k₀`-subalgebra of `κ[x₁, …, xₘ]` with no `m + 1` algebraically independent
  elements, and let `z` be a finite subset of `B` such that `κ[x]` is finite over `κ[z]`. Noether
  normalization of `k₀[z]` gives `y₁, …, yₘ ∈ k₀[z]`, algebraically independent over `k₀` and over
  `κ`, over which `z` is integral and `κ[x]` is finite.

## Main results

* `Singularity.AlgebraAux.exists_finset_indep_smul_mem_span`
* `Singularity.AlgebraAux.exists_finset_subset_span_of_mul_mem`
* `Singularity.AlgebraAux.exists_noether_basis_in_adjoin`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.AlgebraAux

open Submodule

section Independent

variable {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M] [Module R M]

/-- **A bounded maximal independent subset.** If no `n + 1` vectors of `s` are linearly
independent over `R`, then `s` contains an independent subset `t` of at most `n` vectors such that
every `y ∈ s` has a nonzero multiple in the span of `t`. -/
theorem exists_finset_indep_smul_mem_span {s : Set M} {n : ℕ}
    (hs : ∀ v : Fin (n + 1) → M, (∀ i, v i ∈ s) → ¬ LinearIndependent R v) :
    ∃ t : Finset M, ↑t ⊆ s ∧ t.card ≤ n ∧ LinearIndepOn R id (t : Set M) ∧
      ∀ y ∈ s, ∃ a : R, a ≠ 0 ∧ a • y ∈ span R (t : Set M) := by
  classical
  obtain ⟨I, hI, hmax⟩ := exists_maximal_linearIndepOn R (Subtype.val : s → M)
  set u : Set M := Subtype.val '' I with hu
  have hus : u ⊆ s := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hui : LinearIndepOn R id u := hI.id_image
  -- An independent set inside `s` has at most `n` elements.
  have hcard : ∀ w : Finset M, ↑w ⊆ u → w.card ≤ n := by
    intro w hwu
    by_contra hlt
    obtain ⟨w', hw'w, hw'⟩ := Finset.exists_subset_card_eq (s := w) (n := n + 1) (by omega)
    have hlin := (hui.mono ((Finset.coe_subset.mpr hw'w).trans hwu)).linearIndependent
    let e : Fin (n + 1) ≃ w' := (w'.equivFinOfCardEq hw').symm
    exact hs (fun i => (e i : M)) (fun i => hus (hwu (hw'w (e i).2))) (hlin.comp e e.injective)
  have hfin : u.Finite := by
    by_contra hinf
    obtain ⟨w, hwu, hw⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have hle := hcard w hwu
    omega
  refine ⟨hfin.toFinset, by simpa using hus, hcard _ (by simp), by simpa using hui, ?_⟩
  intro y hy
  rw [hfin.coe_toFinset]
  by_cases hyI : (⟨y, hy⟩ : s) ∈ I
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact subset_span ⟨⟨y, hy⟩, hyI, rfl⟩
  · exact hmax _ hyI

end Independent

section Cancel

variable {T A : Type*} [CommRing T] [IsNoetherianRing T] [CommRing A] [Algebra T A]

/-- **Cancelling a non-zero-divisor.** Over a Noetherian ring `T`, if multiplication by a
non-zero-divisor `c` carries `B ⊆ A` into the span of finitely many elements, then finitely many
elements of `B` span all of `B`. -/
theorem exists_finset_subset_span_of_mul_mem {B : Set A} {c : A}
    (hc : c ∈ nonZeroDivisors A) (F : Finset A) (hF : ∀ b ∈ B, c * b ∈ span T (F : Set A)) :
    ∃ G : Finset A, ↑G ⊆ B ∧ B ⊆ span T (G : Set A) := by
  classical
  let μ : A →ₗ[T] A := LinearMap.mulLeft T c
  have hle : span T (μ '' B) ≤ span T (F : Set A) := by
    rw [span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact hF b hb
  have hfg : (span T (μ '' B)).FG := FG.of_le (fg_span F.finite_toSet) hle
  obtain ⟨H, hHB, hspan⟩ := (fg_span_iff_fg_span_finset_subset _).mp hfg
  obtain ⟨G, hGB, rfl⟩ := Finset.subset_set_image_iff.mp hHB
  refine ⟨G, hGB, fun b hb => ?_⟩
  have hcb : μ b ∈ (span T (G : Set A)).map μ := by
    rw [map_span, ← Finset.coe_image, ← hspan]
    exact subset_span ⟨b, hb, rfl⟩
  obtain ⟨x, hx, hxb⟩ := mem_map.mp hcb
  have hinj : x = b := (mul_cancel_left_mem_nonZeroDivisors hc).mp hxb
  exact hinj ▸ hx

end Cancel

section Normalization

open MvPolynomial Algebra Cardinal

variable {k₀ κ : Type*} [Field k₀] [Field κ] [Algebra k₀ κ] {m : ℕ}

/-- **Noether normalization inside a subalgebra.** Let `B` be a `k₀`-subalgebra of `κ[x₁, …, xₘ]`
with no `m + 1` elements algebraically independent over `k₀`, and let `z ⊆ B` be finite with
`κ[x]` finite over `κ[z]`. Then `k₀[z]` contains `y₁, …, yₘ`, algebraically independent over `k₀`
and over `κ`, such that `z` is integral over `k₀[y]` and `κ[x]` is finite over `κ[y]`. -/
theorem exists_noether_basis_in_adjoin (B : Subalgebra k₀ (MvPolynomial (Fin m) κ))
    (hB : ∀ v : Fin (m + 1) → MvPolynomial (Fin m) κ, (∀ i, v i ∈ B) →
      ¬ AlgebraicIndependent k₀ v)
    (z : Finset (MvPolynomial (Fin m) κ)) (hzB : (z : Set (MvPolynomial (Fin m) κ)) ⊆ B)
    (hfin : Module.Finite (adjoin κ (z : Set (MvPolynomial (Fin m) κ)))
      (MvPolynomial (Fin m) κ)) :
    ∃ y : Fin m → MvPolynomial (Fin m) κ,
      (∀ i, y i ∈ adjoin k₀ (z : Set (MvPolynomial (Fin m) κ))) ∧
      AlgebraicIndependent k₀ y ∧ AlgebraicIndependent κ y ∧
      (∀ w ∈ z, IsIntegral (adjoin k₀ (Set.range y)) w) ∧
      Module.Finite (adjoin κ (Set.range y)) (MvPolynomial (Fin m) κ) := by
  classical
  -- Noether normalization of `A₀ = k₀[z]`.
  let A₀ : Subalgebra k₀ (MvPolynomial (Fin m) κ) := adjoin k₀ (z : Set _)
  have hA₀ : Algebra.FiniteType k₀ A₀ :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset z)
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k₀ A₀
  set y : Fin s → MvPolynomial (Fin m) κ := fun i => (g (X i) : _) with hy
  have hyA : ∀ i, y i ∈ A₀ := fun i => (g (X i)).2
  have hgy : A₀.val.comp g = aeval y := algHom_ext fun i => by rw [aeval_X]; rfl
  have hyk : AlgebraicIndependent k₀ y := by
    rw [algebraicIndependent_iff_injective_aeval, ← hgy]
    exact Subtype.val_injective.comp hginj
  -- At most `m` of them, as they lie in `B`.
  have hsm : s ≤ m := by
    by_contra hlt
    exact hB (y ∘ Fin.castLE (by omega)) (fun i => adjoin_le hzB (hyA _))
      (hyk.comp _ (Fin.castLE_injective _))
  -- `z` is integral over `k₀[y]`, the image of the polynomial ring.
  let Q₀ : Subalgebra k₀ (MvPolynomial (Fin m) κ) := adjoin k₀ (Set.range y)
  have hmemQ₀ : ∀ p : MvPolynomial (Fin s) k₀, aeval y p ∈ Q₀ := fun p => by
    show aeval y p ∈ adjoin k₀ (Set.range y)
    rw [← aeval_range]
    exact AlgHom.mem_range_self _ p
  let φ₀ : MvPolynomial (Fin s) k₀ →+* Q₀ := (aeval y).toRingHom.codRestrict Q₀ hmemQ₀
  have hcomp : (algebraMap Q₀ _).comp φ₀ = A₀.val.toRingHom.comp g.toRingHom :=
    RingHom.ext fun p => (AlgHom.congr_fun hgy p).symm
  have hzQ₀ : ∀ w ∈ z, IsIntegral Q₀ w := by
    intro w hw
    obtain ⟨p, hpm, hp⟩ := hgint ⟨w, subset_adjoin hw⟩
    refine ⟨p.map φ₀, hpm.map φ₀, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    have hval := congrArg A₀.val.toRingHom hp
    rwa [Polynomial.hom_eval₂, map_zero] at hval
  -- Hence `z` is integral over `Q = κ[y]`.
  let Q : Subalgebra κ (MvPolynomial (Fin m) κ) := adjoin κ (Set.range y)
  have hQ₀Q : Q₀ ≤ Q.restrictScalars k₀ := adjoin_le subset_adjoin
  let ι₀ : Q₀ →+* Q := Q₀.val.toRingHom.codRestrict Q fun q => hQ₀Q q.2
  have hzQ : ∀ w ∈ z, IsIntegral Q w := fun w hw =>
    IsIntegral.map_of_comp_eq ι₀ (RingHom.id _) (RingHom.ext fun _ => rfl) (hzQ₀ w hw)
  -- `κ[x]` is integral over `Q[z]`, which is finite over `Q`.
  let Z : Subalgebra Q (MvPolynomial (Fin m) κ) := Algebra.adjoin Q (z : Set _)
  have hZ : Module.Finite Q Z := Algebra.finite_adjoin_of_finite_of_isIntegral z.finite_toSet hzQ
  have hKZ : adjoin κ (z : Set (MvPolynomial (Fin m) κ)) ≤ Z.restrictScalars κ :=
    adjoin_le subset_adjoin
  let ι₁ : adjoin κ (z : Set (MvPolynomial (Fin m) κ)) →+* Z :=
    (adjoin κ (z : Set _)).val.toRingHom.codRestrict Z fun a => hKZ a.2
  have hint : ∀ r : MvPolynomial (Fin m) κ, IsIntegral Q r := by
    intro r
    have hrK : IsIntegral (adjoin κ (z : Set (MvPolynomial (Fin m) κ))) r := .of_finite _ r
    have hrZ : IsIntegral Z r :=
      IsIntegral.map_of_comp_eq ι₁ (RingHom.id _) (RingHom.ext fun _ => rfl) hrK
    exact isIntegral_trans r hrZ
  have hQint : Algebra.IsIntegral Q (MvPolynomial (Fin m) κ) := ⟨hint⟩
  have hQft : Algebra.FiniteType Q (MvPolynomial (Fin m) κ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType κ Q _
  have hPQ : Module.Finite Q (MvPolynomial (Fin m) κ) := Algebra.IsIntegral.finite
  -- Comparing transcendence degrees over `κ` gives `m ≤ s`.
  have hms : m ≤ s := by
    have htr := (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range y)).trans
      (mk_range_le_lift (f := y))
    simp only [MvPolynomial.trdeg_of_isDomain, mk_fin, lift_natCast] at htr
    exact_mod_cast htr
  obtain rfl : s = m := le_antisymm hsm hms
  have hbasis : IsTranscendenceBasis κ y :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite κ y (by simp)
  exact ⟨y, hyA, hyk, hbasis.1, hzQ₀, hPQ⟩

end Normalization

end Singularity.AlgebraAux
