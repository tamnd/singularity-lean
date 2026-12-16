/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Unramified.LocalStructure
import Singularity.Monomialization.Chart.Unramified

/-!
# A chart is the local ring of a simple root over the coordinates

Let `C = (R; x; y; W)` be a regular local chart of `L` with coordinates `z = (x, y, W)`, and let
`S = k[z]`. This file proves the main step of Lemma 13.3.3(c) of Volume 10 of the handbook: there
are `θ ∈ R` and a monic polynomial `f` over `S` with `f(θ) = 0` and `|f'(θ)| = 1` such that `R` is
the local ring at the centre of `k[z, θ]`.

The book reads this off from the local structure theorem for étale homomorphisms [EGA4, Théorème
18.4.6], [Stacks, Tag 00UE], applied to `P → R` after proving that `R` is étale over `P` by the
miracle flatness theorem. The Lean proof needs only that `R` is unramified over `S`, and uses the
local structure theorem for unramified algebras in Mathlib
(`Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn`). Let `t` generate the affine model
and `B = k[t, z] ⊆ R`, a finitely generated `S`-algebra with `R = B_Q` for `Q = m_R ∩ B`. Since `R`
is formally unramified over `S` (`formallyUnramified_of_forall_coord`), `B` is unramified at `Q`,
so some `B[1/f]` with `f ∉ Q` is the image of a standard étale algebra `S[X][1/g]/(f)` with `f`
monic. Let `θ ∈ R` be the image of `X`. Then `f(θ) = 0`, `f'(θ)` and `g(θ)` are units of `R`, and
every element of `B` is `p(θ)/g(θ)^n` for a polynomial `p` over `S`, so `R = B_Q` is the local
ring of `k[z, θ]`.

## Main results

* `IsRegularLocalChart.exists_standardEtalePair_algHom`: the map from a standard étale algebra.
* `IsRegularLocalChart.exists_monic_root`: the element `θ` and the polynomial `f`.
* `IsRegularLocalChart.exists_minpoly_root`: Lemma 13.3.3(c), with the minimal polynomial of `θ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts IsLocalRing Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  (hC : IsRegularLocalChart L C)
include hC

/-- The local structure theorem for unramified algebras, applied to a chart: there are a
standard étale pair `(f, g)` over `S = k[z]` and a map `S[X][1/g]/(f) → R` whose image contains the
affine model. Let `t` generate the model and `B = k[t, z]`, so that `R = B_Q` for `Q = m_R ∩ B`.
Since `R` is formally unramified over `S`, `B` is unramified over `S` at `Q`, so some `B[1/b]`
with `b ∉ Q` is a quotient of a standard étale algebra over `S`. -/
theorem exists_standardEtalePair_algHom :
    letI : Algebra (Algebra.adjoin k (Set.range C.coord)) C.ring :=
      (Subalgebra.inclusion (adjoin_coord_le hC)).toRingHom.toAlgebra
    ∃ (Pr : StandardEtalePair (Algebra.adjoin k (Set.range C.coord)))
      (ψ : Pr.Ring →ₐ[Algebra.adjoin k (Set.range C.coord)] C.ring),
      ∀ a ∈ C.model, ∃ e, (ψ e : HahnSeries ℝ κ) = a := by
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  have hR := isLocalRing hC
  have hA := hC.model.2.2.2
  obtain ⟨t, ht⟩ := hC.model.1
  -- the finitely generated algebra `B = k[t, z] ⊆ R`
  set B := Algebra.adjoin k ((t : Set (HahnSeries ℝ κ)) ∪ Set.range C.coord) with hB
  have hmB : C.model ≤ B := by
    rw [← ht]
    exact Algebra.adjoin_mono Set.subset_union_left
  have hBR : B ≤ C.ring := Algebra.adjoin_le (Set.union_subset
    (fun a ha => mem_localRing_of_mem (by rw [← ht]; exact Algebra.subset_adjoin ha))
    (by rintro _ ⟨m, rfl⟩; exact coord_mem hC m))
  have hSB : S ≤ B := Algebra.adjoin_mono Set.subset_union_right
  let : Algebra S B := (Subalgebra.inclusion hSB).toRingHom.toAlgebra
  let : Algebra B C.ring := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  let : Algebra S C.ring := (Subalgebra.inclusion (adjoin_coord_le hC)).toRingHom.toAlgebra
  have : IsScalarTower S B C.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k S C.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1
    (Subalgebra.fg_def.2 ⟨_, t.finite_toSet.union (Set.finite_range _), rfl⟩)
  have : Algebra.FiniteType S B := Algebra.FiniteType.of_restrictScalars_finiteType k S B
  -- `R` is the localization of `B` at `Q = m_R ∩ B`
  let Q : Ideal B := (maximalIdeal C.ring).comap (algebraMap B C.ring)
  have hm : ∀ g : C.ring, g ∈ maximalIdeal C.ring ↔ absVal (g : HahnSeries ℝ κ) < 1 :=
    fun g => mem_maximalIdeal_localRing hA (hR := hR)
  have hQ : ∀ b : B, b ∉ Q ↔ absVal (b : HahnSeries ℝ κ) = 1 := by
    intro b
    change algebraMap B C.ring b ∉ maximalIdeal C.ring ↔ _
    rw [hm]
    change ¬ absVal (b : HahnSeries ℝ κ) < 1 ↔ _
    have := absVal_le_one_of_mem_localRing hA (hBR b.2)
    exact ⟨fun h => le_antisymm this (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩
  have hloc : IsLocalization Q.primeCompl C.ring :=
    { map_units := fun s => (isUnit_localRing_iff hA).2 ((hQ s).1 s.2)
      surj := fun r => by
        obtain ⟨a, ha, s, hs, hs1, hr⟩ := r.2
        have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
        refine ⟨(⟨a, hmB ha⟩, ⟨⟨s, hmB hs⟩, (hQ _).2 hs1⟩), Subtype.ext ?_⟩
        show (r : HahnSeries ℝ κ) * s = a
        rw [hr, div_mul_cancel₀ a hs0]
      exists_of_eq := fun {x y} h => ⟨1, by
        rw [Submonoid.coe_one, one_mul, one_mul]
        exact Subtype.ext (congrArg (fun z : C.ring => (z : HahnSeries ℝ κ)) h)⟩ }
  -- `B` is unramified over `S` at `Q`
  let e : Localization.AtPrime Q ≃ₐ[S] C.ring :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) C.ring).restrictScalars S
  have : Algebra.FormallyUnramified S C.ring := formallyUnramified_of_forall_coord hC fun m =>
    ⟨⟨C.coord m, Algebra.subset_adjoin ⟨m, rfl⟩⟩, rfl⟩
  have : Algebra.IsUnramifiedAt S Q := Algebra.FormallyUnramified.of_equiv e.symm
  -- the local structure theorem
  obtain ⟨f, hfQ, Pr, φ, hφ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn
    (R := S) Q
  let ψ₀ : Localization.Away f →ₐ[S] C.ring :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f)
      (f := IsScalarTower.toAlgHom S B C.ring) (by
        rintro ⟨_, n, rfl⟩
        show IsUnit (algebraMap B C.ring (f ^ n))
        rw [map_pow]
        exact (IsLocalization.map_units C.ring (⟨f, hfQ⟩ : Q.primeCompl)).pow n)
  refine ⟨Pr, ψ₀.comp φ, fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := hφ (algebraMap B (Localization.Away f) ⟨a, hmB ha⟩)
  refine ⟨x, ?_⟩
  show ((ψ₀ (φ x) : C.ring) : HahnSeries ℝ κ) = a
  rw [hx, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- **Lemma 13.3.3(c), the local structure.** There are `θ ∈ R` and a monic polynomial `f` with
coefficients in `S = k[z]` such that `f(θ) = 0`, `|f'(θ)| = 1` and `R` is the local ring at the
centre of `k[z, θ]`. With `ψ : S[X][1/g]/(f) → R` from `exists_standardEtalePair_algHom`, let
`θ = ψ(X)`. Every element of `S[X][1/g]/(f)` is `p(X)/g(X)^n`, so the image of `ψ` lies in the
local ring of `k[z, θ]`, and it contains the affine model. -/
theorem exists_monic_root :
    ∃ θ ∈ C.ring, ∃ f : (Algebra.adjoin k (Set.range C.coord))[X], f.Monic ∧ aeval θ f = 0 ∧
      absVal (aeval θ (derivative f)) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := by
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  have hA := hC.model.2.2.2
  let : Algebra S C.ring := (Subalgebra.inclusion (adjoin_coord_le hC)).toRingHom.toAlgebra
  obtain ⟨Pr, ψ, hψ⟩ := exists_standardEtalePair_algHom hC
  set θ := ψ Pr.X
  have hmap : Pr.HasMap θ := Pr.hasMap_X.map ψ
  have hgθ : IsUnit (aeval θ Pr.g) := hmap.2
  -- the values of polynomials over `S` at `θ`
  have hcoe : ∀ p : S[X],
      ((aeval θ p : C.ring) : HahnSeries ℝ κ) = aeval (θ : HahnSeries ℝ κ) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
  set T := Algebra.adjoin k (insert (θ : HahnSeries ℝ κ) (Set.range C.coord))
  have hST : S ≤ T := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hθT : (θ : HahnSeries ℝ κ) ∈ T := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hTR : T ≤ C.ring := Algebra.adjoin_le (Set.insert_subset θ.2
    (by rintro _ ⟨m, rfl⟩; exact coord_mem hC m))
  have hpoly : ∀ p : S[X], ((aeval θ p : C.ring) : HahnSeries ℝ κ) ∈ T := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Subalgebra.coe_add]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
      exact mul_mem (hST a.2) (pow_mem hθT n)
  -- the values of `ψ` lie in the local ring of `k[z, θ]`
  let Pres : _root_.StandardEtalePresentation S Pr.Ring :=
    { P := Pr, x := Pr.X, hasMap := Pr.hasMap_X,
      lift_bijective := by rw [Pr.lift_X_left]; exact Function.bijective_id }
  have hψT : ∀ e, (ψ e : HahnSeries ℝ κ) ∈ localRing T := by
    intro e
    obtain ⟨p, n, hpn⟩ : ∃ (p : S[X]) (n : ℕ), e * aeval Pr.X Pr.g ^ n = aeval Pr.X p :=
      Pres.exists_mul_aeval_x_g_pow_eq_aeval_x e
    have h1 : ψ e * aeval θ Pr.g ^ n = aeval θ p := by
      have := congrArg ψ hpn
      rwa [map_mul, map_pow, ← aeval_algHom_apply, ← aeval_algHom_apply] at this
    have hu : absVal ((aeval θ Pr.g : C.ring) : HahnSeries ℝ κ) = 1 :=
      (isUnit_localRing_iff hA).1 hgθ
    have hg0 : ((aeval θ Pr.g : C.ring) : HahnSeries ℝ κ) ≠ 0 := fun h => by simp [h] at hu
    have he : (ψ e : HahnSeries ℝ κ) = ((aeval θ p : C.ring) : HahnSeries ℝ κ) /
        ((aeval θ Pr.g : C.ring) : HahnSeries ℝ κ) ^ n := by
      rw [eq_div_iff (pow_ne_zero _ hg0), ← h1, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [he]
    exact ⟨_, hpoly p, _, pow_mem (hpoly Pr.g) n, by rw [map_pow, hu, one_pow], rfl⟩
  refine ⟨θ, θ.2, Pr.f, Pr.monic_f, ?_, ?_, ?_⟩
  · rw [← hcoe, hmap.1, ZeroMemClass.coe_zero]
  · rw [← hcoe]
    exact (isUnit_localRing_iff hA).1 hmap.isUnit_derivative_f
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
      obtain ⟨e₁, he₁⟩ := hψ a ha
      obtain ⟨e₂, he₂⟩ := hψ s hs
      have ha' := hψT e₁
      have hs' := hψT e₂
      rw [he₁] at ha'
      rw [he₂] at hs'
      rw [div_eq_mul_inv]
      exact mul_mem ha' (inv_mem_localRing hs' hs1)
    · rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
      rw [div_eq_mul_inv]
      exact C.ring.mul_mem (hTR ha) (inv_mem_localRing (hTR hs) hs1)

/-- **Lemma 13.3.3(c).** There is `θ ∈ R` whose minimal polynomial `G` over `k(z)` has
coefficients in `S = k[z]`, with `|G'(θ)| = 1`, such that `R` is the local ring at the centre of
`k[z, θ]`. Take `θ` and `f` from `exists_monic_root`. Since `S` is a polynomial ring it is
integrally closed, so the minimal polynomial of `θ` over `k(z)` is that over `S`, which divides
`f`: `f = G q`. Then `f'(θ) = G'(θ) q(θ)`, and both factors have absolute value at most `1`. -/
theorem exists_minpoly_root :
    ∃ θ ∈ C.ring,
      (∀ i, ((minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).coeff i :
        HahnSeries ℝ κ) ∈ Algebra.adjoin k (Set.range C.coord)) ∧
      absVal (aeval θ (derivative
        (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ))) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := by
  set S := Algebra.adjoin k (Set.range C.coord)
  set F := IntermediateField.adjoin k (Set.range C.coord)
  obtain ⟨θ, hθ, f, hfm, hf0, hf1, hR⟩ := exists_monic_root hC
  have hA := hC.model.2.2.2
  have hSF : S ≤ F.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k _
  let : Algebra S F := (Subalgebra.inclusion hSF).toRingHom.toAlgebra
  have : IsScalarTower S F (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegrallyClosed S :=
    IsIntegrallyClosed.of_equiv (algebraicIndependent_coord hC).aevalEquiv.toRingEquiv
  have : FaithfulSMul S F :=
    (faithfulSMul_iff_algebraMap_injective S F).2 (Subalgebra.inclusion_injective hSF)
  have : IsFractionRing S F := IsFractionRing.of_field S F fun z => by
    obtain ⟨r, hr, s, hs, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  have hint : IsIntegral S θ := ⟨f, hfm, by rwa [← aeval_def]⟩
  have hG : minpoly F θ = (minpoly S θ).map (algebraMap S F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hf0
  -- the values at `θ` of polynomials over `S` lie in `R`
  have hval : ∀ p : S[X], absVal (aeval θ p) ≤ 1 := by
    intro p
    refine absVal_le_one_of_mem_localRing hA ?_
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact mul_mem (adjoin_coord_le hC a.2) (pow_mem hθ n)
  refine ⟨θ, hθ, fun i => ?_, ?_, hR⟩
  · rw [hG, coeff_map]
    exact ((minpoly S θ).coeff i).2
  · rw [hG, derivative_map, aeval_map_algebraMap]
    have h1 : aeval θ (derivative f) = aeval θ (derivative (minpoly S θ)) * aeval θ q := by
      rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    rw [h1, map_mul] at hf1
    refine le_antisymm (hval _) ?_
    calc (1 : NNReal) = _ := hf1.symm
      _ ≤ absVal (aeval θ (derivative (minpoly S θ))) * 1 :=
        mul_le_mul_of_nonneg_left (hval q) (by positivity)
      _ = _ := mul_one _

end IsRegularLocalChart

end Singularity.Monomialization
