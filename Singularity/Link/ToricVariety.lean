/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Gluing
import Singularity.Frames.Toric.ProjectiveFan
import Singularity.Link.ToricLink

/-!
# The toric variety of a regular fan

This file builds the toric variety `X_Σ` of a fan `Σ` of regular cones (Volume 10, Section 6.4), which Proposition 7.5.4(3) needs. Let `τ ⊆ σ` be cones. The inclusion `σ^∨ ∩ M ⊆ τ^∨ ∩ M` gives a map `k[σ^∨ ∩ M] → k[τ^∨ ∩ M]` (`Singularity.Toric.faceHom`). If `σ` is rational polyhedral and `τ = σ ∩ m^⊥` for a lattice point `m ∈ σ^∨ ∩ M`, this map is the localization at `χ^m` (`Singularity.Toric.isLocalization_faceHom`). So `U_τ = Spec k[τ^∨ ∩ M]` is the basic open set `D(χ^m)` of `U_σ` (`Singularity.Toric.isOpenImmersion_faceHom`). Every face of a rational polyhedral cone is cut out by a lattice point (`Singularity.Toric.IsFace.isLatticeFace`).

In a fan, a cone `τ` contained in a cone `σ` is a face `τ = τ ∩ σ` of `σ`. So for a regular fan the `U_σ`, `σ ∈ Σ`, with the maps `U_τ → U_σ` for `τ ⊆ σ`, form a diagram of open immersions (`Singularity.RegularFan.diagram`). It is locally directed: for faces `τ₁ = σ ∩ m₁^⊥` and `τ₂ = σ ∩ m₂^⊥`, `D(χ^{m₁}) ∩ D(χ^{m₂}) = D(χ^{m₁ + m₂})` is the image of `U_{τ₁ ∩ τ₂}` (`Singularity.Toric.exists_comap_inf`). Its colimit is `X_Σ` (`Singularity.RegularFan.toricVariety`), glued from the `U_σ` along these open subsets with Mathlib's gluing of locally directed diagrams.

## Main definitions

* `Singularity.Toric.faceHom`: the map `k[σ^∨ ∩ M] → k[τ^∨ ∩ M]` for `τ ⊆ σ`.
* `Singularity.Toric.IsLatticeFace τ σ`: `τ = σ ∩ m^⊥` for some `m ∈ σ^∨ ∩ M`.
* `Singularity.RegularFan`: a fan of regular cones.
* `Singularity.RegularFan.toricVariety`: the toric variety `X_Σ`.

## The proof

Let `σ = ⟨s⟩` and `τ = σ ∩ m^⊥`. The element `χ^m` maps to a unit, since `-m ∈ τ^∨`. For `x ∈ τ^∨ ∩ M` and `N = ∑_{v ∈ s} |⟨x, v⟩|`, the point `x + N m` lies in `σ^∨`: at `v ∈ s` with `⟨m, v⟩ = 0` the vector `v` lies in `τ`, so `⟨x, v⟩ ≥ 0`, and otherwise `⟨m, v⟩ ≥ 1` (`Singularity.Toric.exists_add_nsmul_mem_monoid`). So `χ^x = χ^{x + N m} / (χ^m)^N`, and the map is injective. A face of a rational polyhedral cone is cut out by a rational form `q ∈ σ^∨` (`Singularity.Toric.exists_rat_face_functional`), so also by the lattice point `d q`, where `d` clears the denominators of `q`.
-/

open AlgebraicGeometry CategoryTheory Limits

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- If `τ ⊆ σ`, then `σ^∨ ∩ M ⊆ τ^∨ ∩ M`. -/
theorem monoid_anti {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) : monoid σ ≤ monoid τ :=
  fun _ hm u hu => hm u (h hu)

/-- `τ` is the face `σ ∩ m^⊥` of `σ` for a lattice point `m ∈ σ^∨ ∩ M`. -/
def IsLatticeFace (τ σ : PointedCone ℝ (Fin r → ℝ)) : Prop :=
  ∃ m ∈ monoid σ, ∀ u, u ∈ τ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0

theorem IsLatticeFace.le {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsLatticeFace τ σ) : τ ≤ σ := by
  obtain ⟨m, -, hm⟩ := h
  exact fun u hu => ((hm u).1 hu).1

/-- Clearing denominators: finitely many rationals become integers after multiplication by a common positive integer. -/
theorem exists_intCast_eq_nat_mul {α : Type*} (T : Finset α) (c : α → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : α → ℤ, ∀ i ∈ T, (z i : ℚ) = d * c i := by
  classical
  refine ⟨∏ i ∈ T, (c i).den, Finset.prod_pos fun i _ => (c i).den_pos,
    fun i => (c i).num * ∏ j ∈ T.erase i, ((c j).den : ℤ), fun i hi => ?_⟩
  have h1 := Finset.mul_prod_erase T (fun j => ((c j).den : ℚ)) hi
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
  rw [← h1, ← Rat.mul_den_eq_num]
  ring

/-- Every face of a rational polyhedral cone is cut out by a lattice point. A rational form `q ∈ σ^∨` cuts out the face (`Singularity.Toric.exists_rat_face_functional`), and so does the lattice point `d q` for a common denominator `d` of its coordinates. -/
theorem IsFace.isLatticeFace {τ σ : PointedCone ℝ (Fin r → ℝ)} (hτ : IsFace τ σ)
    (hσ : IsRationalPolyhedral σ) : IsLatticeFace τ σ := by
  obtain ⟨q, hq, hqτ⟩ := exists_rat_face_functional hσ hτ
  obtain ⟨d, hd, z, hz⟩ := exists_intCast_eq_nat_mul Finset.univ q
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have e : ∀ u, toReal z ⬝ᵥ u = d * (ratToReal q ⬝ᵥ u) := fun u => by
    have hzq : toReal z = (d : ℝ) • ratToReal q := funext fun i => by
      simp only [toReal, ratToReal, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast hz i (Finset.mem_univ i)
    rw [hzq, smul_dotProduct, smul_eq_mul]
  refine ⟨z, fun u hu => ?_, fun u => ?_⟩
  · rw [e]
    exact mul_nonneg hd'.le (mem_dual.mp hq u hu)
  · rw [hqτ, e, mul_eq_zero, or_iff_right hd'.ne']

/-- Let `τ = ⟨s⟩ ∩ m^⊥` with `m ∈ ⟨s⟩^∨ ∩ M`. For `x ∈ τ^∨ ∩ M`, some `x + N m` lies in `⟨s⟩^∨`. -/
theorem exists_add_nsmul_mem_monoid {s : Finset (Fin r → ℤ)} {τ : PointedCone ℝ (Fin r → ℝ)}
    {m : Fin r → ℤ} (hm : m ∈ monoid (cone s))
    (hτ : ∀ u, u ∈ τ ↔ u ∈ cone s ∧ toReal m ⬝ᵥ u = 0) {x : Fin r → ℤ} (hx : x ∈ monoid τ) :
    ∃ N : ℕ, x + N • m ∈ monoid (cone s) := by
  refine ⟨∑ v ∈ s, (x ⬝ᵥ v).natAbs, mem_monoid_cone_iff.2 fun v hv => ?_⟩
  set N := ∑ v ∈ s, (x ⬝ᵥ v).natAbs
  have hmv : 0 ≤ m ⬝ᵥ v := mem_monoid_cone_iff.1 hm v hv
  rw [add_dotProduct, smul_dotProduct, nsmul_eq_mul]
  rcases hmv.eq_or_lt with h0 | hpos
  · have hvτ : toReal v ∈ τ :=
      (hτ _).2 ⟨toReal_mem_cone hv, by rw [toReal_dotProduct, ← h0]; simp⟩
    have hxv : (0 : ℝ) ≤ ((x ⬝ᵥ v : ℤ) : ℝ) := by
      rw [← toReal_dotProduct]
      exact hx _ hvτ
    rw [← h0, mul_zero, add_zero]
    exact_mod_cast hxv
  · have hN : ((x ⬝ᵥ v).natAbs : ℤ) ≤ N := by
      exact_mod_cast Finset.single_le_sum (f := fun v => (x ⬝ᵥ v).natAbs)
        (fun _ _ => Nat.zero_le _) hv
    have habs : -(x ⬝ᵥ v) ≤ ((x ⬝ᵥ v).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs _
    have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
    nlinarith

variable (k : Type u) [Field k]

/-- The map `k[σ^∨ ∩ M] → k[τ^∨ ∩ M]` for `τ ⊆ σ`, induced by the inclusion `σ^∨ ∩ M ⊆ τ^∨ ∩ M`. On spectra it is the map `U_τ → U_σ`. -/
noncomputable def faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    toricRing k σ →ₐ[k] toricRing k τ :=
  AddMonoidAlgebra.mapDomainAlgHom k k (AddSubmonoid.inclusion (monoid_anti h))

variable {k}

theorem faceHom_single {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (m : monoid σ) (c : k) :
    faceHom k h (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (AddSubmonoid.inclusion (monoid_anti h) m) c := by
  simp [faceHom]

theorem faceHom_injective {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    Function.Injective (faceHom k h) :=
  AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective _)

theorem faceHom_refl (σ : PointedCone ℝ (Fin r → ℝ)) : faceHom k (le_refl σ) = AlgHom.id k _ :=
  AddMonoidAlgebra.algHom_ext (fun m => by rw [faceHom_single]; rfl) (Subsingleton.elim _ _)

theorem faceHom_comp {σ τ ρ : PointedCone ℝ (Fin r → ℝ)} (h₁ : ρ ≤ τ) (h₂ : τ ≤ σ) :
    (faceHom k h₁).comp (faceHom k h₂) = faceHom k (h₁.trans h₂) := by
  refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, faceHom_single, faceHom_single, faceHom_single]
  rfl

/-- A character `χ^m` with `m` and `-m` in `τ^∨ ∩ M` is a unit of `k[τ^∨ ∩ M]`. -/
theorem isUnit_single {τ : PointedCone ℝ (Fin r → ℝ)} (m : monoid τ)
    (hm : -(m : Fin r → ℤ) ∈ monoid τ) : IsUnit (AddMonoidAlgebra.single m (1 : k)) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single ⟨_, hm⟩ 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  exact Subtype.ext (by simp)

/-- Let `σ` be rational polyhedral and `τ = σ ∩ m^⊥` with `m ∈ σ^∨ ∩ M`. Then `k[τ^∨ ∩ M]` is the localization of `k[σ^∨ ∩ M]` at `χ^m`. -/
theorem isLocalization_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    {m : Fin r → ℤ} (hm : m ∈ monoid σ) (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0)
    (h : τ ≤ σ) :
    letI := (faceHom k h).toRingHom.toAlgebra
    IsLocalization.Away (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid σ) (1 : k)) (toricRing k τ) := by
  let _ := (faceHom k h).toRingHom.toAlgebra
  obtain ⟨s, rfl⟩ := hσ
  have hmτ : ∀ u ∈ τ, toReal m ⬝ᵥ u = 0 := fun u hu => ((hτ u).1 hu).2
  have hneg : -m ∈ monoid τ := fun u hu => by
    have e : toReal (-m) = -toReal m := by
      funext i
      simp [toReal]
    rw [e, neg_dotProduct, hmτ u hu, neg_zero]
  have halg : ∀ f, algebraMap (toricRing k (cone s)) (toricRing k τ) f = faceHom k h f :=
    fun _ => rfl
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, fun {x y} hxy => ⟨1, by rw [faceHom_injective h hxy]⟩⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [halg, faceHom_single]
    exact isUnit_single _ hneg
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨⟨0, 1⟩, by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨a, b⟩, hab⟩ := hf
      obtain ⟨⟨c, d⟩, hcd⟩ := hg
      refine ⟨⟨a * d + c * b, b * d⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_add, map_mul] at hab hcd ⊢
      rw [← hab, ← hcd]
      ring
    | single x c =>
      obtain ⟨N, hN⟩ := exists_add_nsmul_mem_monoid hm hτ x.2
      refine ⟨⟨AddMonoidAlgebra.single ⟨_, hN⟩ c, ⟨_, N, rfl⟩⟩, ?_⟩
      simp only [halg, faceHom_single, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1

/-- Let `σ` be rational polyhedral and `τ` a face of `σ` cut out by a lattice point. Then `U_τ → U_σ` is an open immersion. -/
theorem isOpenImmersion_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (hτ : IsLatticeFace τ σ) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (faceHom k hτ.le).toRingHom)) := by
  have hle := hτ.le
  obtain ⟨m, hm, hτ'⟩ := hτ
  let _ := (faceHom k hle).toRingHom.toAlgebra
  have := isLocalization_faceHom (k := k) hσ hm hτ' hle
  exact IsOpenImmersion.of_isLocalization (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid σ) (1 : k))

/-- Let `σ` be rational polyhedral and `τ = σ ∩ m^⊥` with `m ∈ σ^∨ ∩ M`. The image of `U_τ → U_σ` is the basic open set `D(χ^m)`. -/
theorem range_comap_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    {m : Fin r → ℤ} (hm : m ∈ monoid σ) (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0)
    (h : τ ≤ σ) :
    Set.range (PrimeSpectrum.comap (faceHom k h).toRingHom) =
      (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid σ) (1 : k)) :
        Set (PrimeSpectrum (toricRing k σ))) := by
  let _ := (faceHom k h).toRingHom.toAlgebra
  have := isLocalization_faceHom (k := k) hσ hm hτ h
  exact PrimeSpectrum.localization_away_comap_range _ _

/-- Let `σ` be rational polyhedral and `τ` a face of `σ` cut out by a lattice point. Then `U_τ → U_σ` is injective. -/
theorem comap_faceHom_injective {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (hτ : IsLatticeFace τ σ) :
    Function.Injective (PrimeSpectrum.comap (faceHom k hτ.le).toRingHom) := by
  have hle := hτ.le
  obtain ⟨m, hm, hτ'⟩ := hτ
  let _ := (faceHom k hle).toRingHom.toAlgebra
  have := isLocalization_faceHom (k := k) hσ hm hτ' hle
  exact PrimeSpectrum.localization_comap_injective _
    (Submonoid.powers (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid σ) (1 : k)))

/-- Let `σ` be rational polyhedral and `τ₁ = σ ∩ m₁^⊥`, `τ₂ = σ ∩ m₂^⊥` faces cut out by lattice points. A point of `U_σ` that lies in the images of `U_{τ₁}` and `U_{τ₂}` comes from `U_{τ₁ ∩ τ₂}`. This is `D(χ^{m₁}) ∩ D(χ^{m₂}) = D(χ^{m₁ + m₂})`. -/
theorem exists_comap_inf {σ τ₁ τ₂ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (h₁ : IsLatticeFace τ₁ σ) (h₂ : IsLatticeFace τ₂ σ) (x₁ : PrimeSpectrum (toricRing k τ₁))
    (x₂ : PrimeSpectrum (toricRing k τ₂))
    (hx : PrimeSpectrum.comap (faceHom k h₁.le).toRingHom x₁ =
      PrimeSpectrum.comap (faceHom k h₂.le).toRingHom x₂) :
    ∃ y : PrimeSpectrum (toricRing k (τ₁ ⊓ τ₂)),
      PrimeSpectrum.comap (faceHom k (inf_le_left : τ₁ ⊓ τ₂ ≤ τ₁)).toRingHom y = x₁ ∧
        PrimeSpectrum.comap (faceHom k (inf_le_right : τ₁ ⊓ τ₂ ≤ τ₂)).toRingHom y = x₂ := by
  have hle₁ := h₁.le
  have hle₂ := h₂.le
  have hle : τ₁ ⊓ τ₂ ≤ σ := inf_le_left.trans hle₁
  obtain ⟨m₁, hm₁, hτ₁⟩ := id h₁
  obtain ⟨m₂, hm₂, hτ₂⟩ := id h₂
  have hτ : ∀ u, u ∈ τ₁ ⊓ τ₂ ↔ u ∈ σ ∧ toReal (m₁ + m₂) ⬝ᵥ u = 0 := fun u => by
    have e : toReal (m₁ + m₂) = toReal m₁ + toReal m₂ := by
      funext i
      simp [toReal]
    rw [Submodule.mem_inf, hτ₁, hτ₂, e, add_dotProduct]
    constructor
    · rintro ⟨⟨hu, h₁⟩, -, h₂⟩
      exact ⟨hu, by rw [h₁, h₂, add_zero]⟩
    · rintro ⟨hu, h⟩
      have a₁ : 0 ≤ toReal m₁ ⬝ᵥ u := hm₁ u hu
      have a₂ : 0 ≤ toReal m₂ ⬝ᵥ u := hm₂ u hu
      exact ⟨⟨hu, by linarith⟩, hu, by linarith⟩
  have hmem : ∀ {τ : PointedCone ℝ (Fin r → ℝ)} (hle' : τ ≤ σ) {m : Fin r → ℤ} (hm : m ∈ monoid σ)
      (hτ' : ∀ u, u ∈ τ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0) (x : PrimeSpectrum (toricRing k τ)),
      PrimeSpectrum.comap (faceHom k hle').toRingHom x ∈
        PrimeSpectrum.basicOpen (AddMonoidAlgebra.single (⟨m, hm⟩ : monoid σ) (1 : k)) :=
    fun hle' _ hm hτ' x => by
      rw [← SetLike.mem_coe, ← range_comap_faceHom hσ hm hτ' hle']
      exact ⟨x, rfl⟩
  have e : AddMonoidAlgebra.single (⟨m₁ + m₂, add_mem hm₁ hm₂⟩ : monoid σ) (1 : k) =
      AddMonoidAlgebra.single ⟨m₁, hm₁⟩ 1 * AddMonoidAlgebra.single ⟨m₂, hm₂⟩ 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    rfl
  have hy : PrimeSpectrum.comap (faceHom k hle₁).toRingHom x₁ ∈
      Set.range (PrimeSpectrum.comap (faceHom k hle).toRingHom) := by
    rw [range_comap_faceHom hσ (add_mem hm₁ hm₂) hτ hle, SetLike.mem_coe, e,
      PrimeSpectrum.basicOpen_mul]
    exact ⟨hmem hle₁ hm₁ hτ₁ x₁, hx ▸ hmem hle₂ hm₂ hτ₂ x₂⟩
  obtain ⟨y, hy⟩ := hy
  have comp : ∀ {τ : PointedCone ℝ (Fin r → ℝ)} (hτσ : τ ≤ σ) (h' : τ₁ ⊓ τ₂ ≤ τ),
      PrimeSpectrum.comap (faceHom k hτσ).toRingHom
        (PrimeSpectrum.comap (faceHom k h').toRingHom y) =
          PrimeSpectrum.comap (faceHom k hle).toRingHom y := fun hτσ h' => by
    rw [← PrimeSpectrum.comap_comp_apply, ← faceHom_comp h' hτσ]
    rfl
  exact ⟨y, comap_faceHom_injective hσ h₁ (by rw [comp, hy]),
    comap_faceHom_injective hσ h₂ (by rw [comp, hy, hx])⟩

end Toric

open Toric

variable {r : ℕ}

/-- A fan all of whose cones are regular (Definitions 6.4.1(4) and 6.4.2). -/
structure RegularFan (r : ℕ) where
  /-- The cones of the fan. -/
  cones : Set (PointedCone ℝ (Fin r → ℝ))
  /-- The cones form a fan. -/
  isFan : IsFan cones
  /-- Every cone of the fan is regular. -/
  isRegular : IsRegularFan cones

namespace RegularFan

variable (F : RegularFan r)

/-- A cone of a fan is rational polyhedral. -/
theorem isRationalPolyhedral (σ : F.cones) : IsRationalPolyhedral (σ : PointedCone ℝ (Fin r → ℝ)) :=
  (F.isFan.2.1 σ σ.2).1

/-- In a fan, the intersection of two cones is a cone of the fan. -/
theorem inf_mem {τ σ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (hσ : σ ∈ F.cones) :
    τ ⊓ σ ∈ F.cones :=
  F.isFan.2.2.1 τ hτ _ (F.isFan.2.2.2 τ hτ σ hσ).1

/-- In a fan, a cone contained in another one is a face of it cut out by a lattice point. -/
theorem isLatticeFace {τ σ : F.cones} (h : τ ≤ σ) :
    IsLatticeFace (τ : PointedCone ℝ (Fin r → ℝ)) σ := by
  have hface := (F.isFan.2.2.2 τ τ.2 σ σ.2).2
  rw [inf_eq_left.2 (show (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ from h)] at hface
  exact hface.isLatticeFace (F.isRationalPolyhedral σ)

variable (k : Type u) [Field k]

/-- The diagram of affine toric varieties `U_σ`, `σ ∈ Σ`, with the open immersions `U_τ → U_σ` for `τ ⊆ σ`. -/
noncomputable def diagram : F.cones ⥤ Scheme.{u} where
  obj σ := toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))
  map {τ σ} h := Spec.map (CommRingCat.ofHom
    (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := τ) h.le).toRingHom)
  map_id σ := by
    rw [faceHom_refl]
    exact Spec.map_id _
  map_comp {ρ τ σ} h₁ h₂ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← faceHom_comp h₁.le h₂.le]
    rfl

/-- The maps `U_τ → U_σ` of the diagram are open immersions. -/
instance {τ σ : F.cones} (h : τ ⟶ σ) : IsOpenImmersion ((F.diagram k).map h) :=
  isOpenImmersion_faceHom (F.isRationalPolyhedral σ) (F.isLatticeFace h.le)

/-- The diagram is locally directed: a point of `U_σ` in the images of `U_{τ₁}` and `U_{τ₂}` comes from `U_{τ₁ ∩ τ₂}`. So the colimit glues the `U_σ` along open subsets. -/
instance : (F.diagram k ⋙ Scheme.forget).IsLocallyDirected where
  cond {τ₁ τ₂ σ} h₁ h₂ x₁ x₂ hx := by
    obtain ⟨y, hy₁, hy₂⟩ := exists_comap_inf (F.isRationalPolyhedral σ) (F.isLatticeFace h₁.le)
      (F.isLatticeFace h₂.le) x₁ x₂ hx
    let ρ : F.cones := ⟨_, F.inf_mem τ₁.2 τ₂.2⟩
    exact ⟨ρ, homOfLE (x := ρ) (y := τ₁) (inf_le_left : τ₁.1 ⊓ τ₂.1 ≤ τ₁.1),
      homOfLE (x := ρ) (y := τ₂) (inf_le_right : τ₁.1 ⊓ τ₂.1 ≤ τ₂.1), y, hy₁, hy₂⟩

/-- The toric variety `X_Σ` of a regular fan (Section 6.4), glued from the affine toric varieties `U_σ`, `σ ∈ Σ`, along the open subsets `U_τ ⊆ U_σ` for `τ ⊆ σ`. -/
noncomputable def toricVariety : Scheme.{u} :=
  colimit (F.diagram k)

end RegularFan

end Singularity
