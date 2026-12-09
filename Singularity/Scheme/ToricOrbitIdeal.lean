/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarFan
import Singularity.Link.ToricVariety

/-!
# The orbit ideals of an affine toric variety

This file proves Proposition 6.4.4(5) of Volume 10 on an affine toric variety `U_σ = Spec k[S_σ]`. For cones `τ` and `σ`, let

`I_{τ,σ} = (χ^s : s ∈ S_σ \ τ^⊥) ⊆ k[S_σ]` if `τ ⊆ σ`, and `I_{τ,σ} = k[S_σ]` otherwise (`Singularity.Toric.orbitIdeal`).

## Main results

* `Singularity.Toric.mem_orbitIdeal_iff`: for `τ ⊆ σ`, `f ∈ I_{τ,σ}` exactly when no exponent of `f` lies in `τ^⊥`.
* `Singularity.Toric.orbitQuotientEquiv`: for `τ ⊆ σ`, `k[S_σ]/I_{τ,σ} ≅ k[S_σ ∩ τ^⊥]`.
* `Singularity.Toric.map_faceHom_orbitIdeal`: for a face `σ₁ = σ ∩ m^⊥` with `m ∈ S_σ`, `I_{τ,σ} k[S_{σ₁}] = I_{τ,σ₁}`, so the ideals `I_{τ,σ}` glue.
* `Singularity.Toric.exists_orbitCone`: every point `x` of `U_σ` has a smallest face `τ_x` of `σ` with `x ∈ U_{τ_x}`, and `x ∈ V(I_{τ_x,σ})`. The point of `U_{τ_x}` over `x` lies in `V(I_{τ_x,τ_x})`.

## The proof

For `τ ⊆ σ` and `a, b ∈ S_σ`, both are `≥ 0` on `τ`, so `a + b ∈ τ^⊥` exactly when `a, b ∈ τ^⊥` (`Singularity.Toric.perp_add_iff`). So `χ^m ↦ χ^m` for `m ∈ τ^⊥` and `χ^m ↦ 0` otherwise is a ring map `k[S_σ] → k[S_σ ∩ τ^⊥]` (`Singularity.Toric.orbitHom`). It is onto, and its kernel is `I_{τ,σ}` because it keeps the coefficients at `τ^⊥`. For the gluing, if `τ ⊄ σ₁` but `τ ⊆ σ`, then `m(u) > 0` for some `u ∈ τ`, so `χ^m ∈ I_{τ,σ}` becomes a unit. If `τ ⊆ σ₁`, then `m ∈ τ^⊥`, and for `x ∈ S_{σ₁} \ τ^⊥` some `x + N m` lies in `S_σ \ τ^⊥`, so `χ^x = χ^{x + N m} χ^{-N m}`. For a point `x`, the `g ∈ S_σ` with `χ^g(x) ≠ 0` form a face of the monoid `S_σ`. Let `m₀` be the sum of the generators of `S_σ` in this face, and `τ_x = σ ∩ m₀^⊥`. Every `g` of the face is a sum of such generators, so `g = 0` on `τ_x`, and `χ^s(x) = 0` for `s ∈ S_σ \ τ_x^⊥`.

## Not proved here

The ideal sheaf `I_τ` on `X_Σ` glued from the `I_{τ,σ}`, the closed set `V(τ)`, and the cone `τ_x` of a point of `X_Σ`. They need the toric variety `X_Σ` of a fan whose cones are not regular (it is built only for regular fans, `Singularity.RegularFan.toricVariety`), and, on it, the gluing of ideals given on the charts `U_σ` to an ideal sheaf and the identification of `U_σ ∩ U_{σ'}` with `U_{σ ∩ σ'}` inside `X_Σ`.
-/

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- The monoid `S_σ ∩ τ^⊥`. -/
def perpMonoid (σ τ : PointedCone ℝ (Fin r → ℝ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {m | m ∈ monoid σ ∧ ∀ u ∈ τ, toReal m ⬝ᵥ u = 0}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun u hu => by
    rw [toReal_add, add_dotProduct, ha.2 u hu, hb.2 u hu, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun u _ => by rw [toReal_zero, zero_dotProduct]⟩

/-- For `τ ⊆ σ` and `a, b ∈ S_σ`, `a + b ∈ τ^⊥` exactly when `a, b ∈ τ^⊥`, since `a` and `b` are `≥ 0` on `τ`. -/
theorem perp_add_iff {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) {a b : Fin r → ℤ}
    (ha : a ∈ monoid σ) (hb : b ∈ monoid σ) :
    (∀ u ∈ τ, toReal (a + b) ⬝ᵥ u = 0) ↔
      (∀ u ∈ τ, toReal a ⬝ᵥ u = 0) ∧ ∀ u ∈ τ, toReal b ⬝ᵥ u = 0 := by
  refine ⟨fun hab => ?_, fun hab u hu => by
    rw [toReal_add, add_dotProduct, hab.1 u hu, hab.2 u hu, add_zero]⟩
  have key : ∀ u ∈ τ, toReal a ⬝ᵥ u = 0 ∧ toReal b ⬝ᵥ u = 0 := fun u hu => by
    have h₀ := hab u hu
    rw [toReal_add, add_dotProduct] at h₀
    have h₁ : 0 ≤ toReal a ⬝ᵥ u := ha u (h hu)
    have h₂ : 0 ≤ toReal b ⬝ᵥ u := hb u (h hu)
    constructor <;> linarith
  exact ⟨fun u hu => (key u hu).1, fun u hu => (key u hu).2⟩

variable (k : Type u) [Field k]

open Classical in
/-- The ideal `I_{τ,σ} = (χ^s : s ∈ S_σ \ τ^⊥)` of `k[S_σ]` if `τ ⊆ σ`, and the unit ideal otherwise (Proposition 6.4.4(5)). -/
noncomputable def orbitIdeal (σ τ : PointedCone ℝ (Fin r → ℝ)) : Ideal (toricRing k σ) :=
  if τ ≤ σ then
    Ideal.span ((fun m : monoid σ => AddMonoidAlgebra.single m (1 : k)) ''
      {m | ∃ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0})
  else ⊤

variable {k}

theorem orbitIdeal_of_le {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    orbitIdeal k σ τ = Ideal.span ((fun m : monoid σ => AddMonoidAlgebra.single m (1 : k)) ''
      {m | ∃ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0}) := by
  rw [orbitIdeal, ite_eq_left h]

theorem orbitIdeal_of_not_le {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : ¬τ ≤ σ) :
    orbitIdeal k σ τ = ⊤ := by
  rw [orbitIdeal, ite_eq_right h]

theorem single_mem_orbitIdeal {σ τ : PointedCone ℝ (Fin r → ℝ)} {m : monoid σ}
    (hm : ∃ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0) (c : k) :
    AddMonoidAlgebra.single m c ∈ orbitIdeal k σ τ := by
  by_cases h : τ ≤ σ
  · have e : AddMonoidAlgebra.single m c =
        AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m (1 : k) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [e, orbitIdeal_of_le h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hm, rfl⟩)
  · rw [orbitIdeal_of_not_le h]
    exact Submodule.mem_top

/-- For `τ ⊆ σ`, `f ∈ I_{τ,σ}` exactly when no exponent of `f` lies in `τ^⊥`. -/
theorem mem_orbitIdeal_iff {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) {f : toricRing k σ} :
    f ∈ orbitIdeal k σ τ ↔
      ∀ m ∈ f.coeff.support, ∃ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0 := by
  classical
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · rw [orbitIdeal_of_le h] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      intro m' hm'
      rw [AddMonoidAlgebra.coeff_single] at hm'
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm')]
      exact hm
    | zero => intro m hm; simp at hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [AddMonoidAlgebra.coeff_add] at hm
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with h' | h'
      exacts [hx m h', hy m h']
    | smul a x _ hx =>
      intro m hm
      rw [smul_eq_mul] at hm
      obtain ⟨y, -, z, hz, rfl⟩ :=
        Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a x hm)
      obtain ⟨u, hu, hzu⟩ := hx z hz
      refine ⟨u, hu, fun h₀ => hzu ?_⟩
      rw [AddSubmonoid.coe_add, toReal_add, add_dotProduct] at h₀
      have h₁ : 0 ≤ toReal (y : Fin r → ℤ) ⬝ᵥ u := y.2 u (h hu)
      have h₂ : 0 ≤ toReal (z : Fin r → ℤ) ⬝ᵥ u := z.2 u (h hu)
      linarith
  · rw [← AddMonoidAlgebra.sum_coeff_single f]
    exact Ideal.sum_mem _ fun m hm => single_mem_orbitIdeal (hf m hm) _

variable (k) in
open Classical in
/-- The image of `χ^m` under `k[S_σ] → k[S_σ ∩ τ^⊥]`: `χ^m` if `m ∈ τ^⊥`, and `0` otherwise. -/
noncomputable def perpChar {σ : PointedCone ℝ (Fin r → ℝ)} (τ : PointedCone ℝ (Fin r → ℝ))
    (m : monoid σ) : AddMonoidAlgebra k (perpMonoid σ τ) :=
  if hm : ∀ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u = 0 then
    AddMonoidAlgebra.single ⟨m, m.2, hm⟩ 1
  else 0

theorem perpChar_of_perp {σ τ : PointedCone ℝ (Fin r → ℝ)} {m : monoid σ}
    (hm : ∀ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u = 0) :
    perpChar k τ m = AddMonoidAlgebra.single ⟨m, m.2, hm⟩ 1 := by
  rw [perpChar, dite_eq_left hm]

theorem perpChar_of_not_perp {σ τ : PointedCone ℝ (Fin r → ℝ)} {m : monoid σ}
    (hm : ¬∀ u ∈ τ, toReal (m : Fin r → ℤ) ⬝ᵥ u = 0) : perpChar k τ m = 0 := by
  rw [perpChar, dite_eq_right hm]

variable (k) in
/-- The map `k[S_σ] → k[S_σ ∩ τ^⊥]` for `τ ⊆ σ`, sending `χ^m` to `χ^m` if `m ∈ τ^⊥` and to `0` otherwise. -/
noncomputable def orbitHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    toricRing k σ →ₐ[k] AddMonoidAlgebra k (perpMonoid σ τ) :=
  AddMonoidAlgebra.lift _ _ _
    { toFun := fun m => perpChar k τ (Multiplicative.toAdd m)
      map_one' := by
        have h₀ : ∀ u ∈ τ, toReal ((Multiplicative.toAdd (1 : Multiplicative (monoid σ)) :
            monoid σ) : Fin r → ℤ) ⬝ᵥ u = 0 := fun u _ => by
          rw [toAdd_one, ZeroMemClass.coe_zero, toReal_zero, zero_dotProduct]
        rw [perpChar_of_perp h₀, AddMonoidAlgebra.one_def]
        rfl
      map_mul' := fun a b => by
        have hab := perp_add_iff h (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2
        by_cases ha : ∀ u ∈ τ, toReal ((Multiplicative.toAdd a : monoid σ) : Fin r → ℤ) ⬝ᵥ u = 0
        · by_cases hb : ∀ u ∈ τ, toReal ((Multiplicative.toAdd b : monoid σ) : Fin r → ℤ) ⬝ᵥ u = 0
          · rw [perpChar_of_perp (σ := σ) (m := Multiplicative.toAdd (a * b)) (hab.2 ⟨ha, hb⟩),
              perpChar_of_perp ha, perpChar_of_perp hb, AddMonoidAlgebra.single_mul_single,
              mul_one]
            rfl
          · rw [perpChar_of_not_perp (σ := σ) (m := Multiplicative.toAdd (a * b))
              (fun h' => hb (hab.1 h').2), perpChar_of_not_perp hb, mul_zero]
        · rw [perpChar_of_not_perp (σ := σ) (m := Multiplicative.toAdd (a * b))
            (fun h' => ha (hab.1 h').1), perpChar_of_not_perp ha, zero_mul] }

theorem orbitHom_single {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (m : monoid σ) (c : k) :
    orbitHom k h (AddMonoidAlgebra.single m c) = c • perpChar k τ m := by
  rw [orbitHom, AddMonoidAlgebra.lift_single]
  rfl

/-- `k[S_σ] → k[S_σ ∩ τ^⊥]` keeps the coefficients at the exponents in `τ^⊥`. -/
theorem coeff_orbitHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (f : toricRing k σ)
    (m : perpMonoid σ τ) : (orbitHom k h f).coeff m = f.coeff ⟨m, m.2.1⟩ := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg]
  | single x c =>
    rw [orbitHom_single]
    by_cases hx : ∀ u ∈ τ, toReal (x : Fin r → ℤ) ⬝ᵥ u = 0
    · simp only [perpChar_of_perp hx, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
        Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp_all [Subtype.ext_iff]
    · rw [perpChar_of_not_perp hx, smul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro e
      subst e
      exact hx m.2.2

theorem orbitHom_surjective {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    Function.Surjective (orbitHom k h) := by
  classical
  intro g
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single m c =>
    refine ⟨AddMonoidAlgebra.single ⟨m, m.2.1⟩ c, ?_⟩
    ext n
    rw [coeff_orbitHom, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases e : m = n
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right]
      intro e'
      have e'' := congrArg Subtype.val e'
      exact e (Subtype.ext e'')

/-- The kernel of `k[S_σ] → k[S_σ ∩ τ^⊥]` is `I_{τ,σ}`. -/
theorem ker_orbitHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    RingHom.ker (orbitHom k h) = orbitIdeal k σ τ := by
  ext f
  rw [RingHom.mem_ker, mem_orbitIdeal_iff h]
  constructor
  · intro hf m hm
    by_contra hperp
    push Not at hperp
    have e := coeff_orbitHom h f ⟨m, m.2, hperp⟩
    rw [hf, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e
    exact Finsupp.mem_support_iff.1 hm e.symm
  · intro hf
    ext m
    rw [coeff_orbitHom, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    obtain ⟨u, hu, hne'⟩ := hf _ (Finsupp.mem_support_iff.2 hne)
    exact hne' (m.2.2 u hu)

variable (k) in
/-- **Proposition 6.4.4(5) of Volume 10**, the quotient: for `τ ⊆ σ`, `k[S_σ]/I_{τ,σ} = k[S_σ ∩ τ^⊥]`. -/
noncomputable def orbitQuotientEquiv {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    (toricRing k σ ⧸ orbitIdeal k σ τ) ≃ₐ[k] AddMonoidAlgebra k (perpMonoid σ τ) :=
  (Ideal.quotientEquivAlgOfEq k (ker_orbitHom h).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (orbitHom_surjective h))

/-- **Proposition 6.4.4(5) of Volume 10**, the gluing. Let `σ` be rational polyhedral and `σ₁ = σ ∩ m^⊥` with `m ∈ S_σ`. Then `I_{τ,σ} k[S_{σ₁}] = I_{τ,σ₁}`. -/
theorem map_faceHom_orbitIdeal {σ σ₁ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    {m : Fin r → ℤ} (hm : m ∈ monoid σ) (hσ₁ : ∀ u, u ∈ σ₁ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0)
    (h : σ₁ ≤ σ) : (orbitIdeal k σ τ).map (faceHom k h) = orbitIdeal k σ₁ τ := by
  have hneg : -m ∈ monoid σ₁ := fun u hu => by
    have e : toReal (-m) = -toReal m := by
      funext i
      simp [toReal]
    rw [e, neg_dotProduct, ((hσ₁ u).1 hu).2, neg_zero]
  by_cases hτ₁ : τ ≤ σ₁
  · refine le_antisymm (Ideal.map_le_iff_le_comap.2 ?_) ?_
    · rw [orbitIdeal_of_le (hτ₁.trans h)]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, faceHom_single]
      exact single_mem_orbitIdeal (k := k) (σ := σ₁) (m := AddSubmonoid.inclusion _ x) hx 1
    · rw [orbitIdeal_of_le hτ₁]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      obtain ⟨s, rfl⟩ := hσ
      obtain ⟨N, hN⟩ := exists_add_nsmul_mem_monoid hm hσ₁ x.2
      have hmu : toReal m ⬝ᵥ u = 0 := ((hσ₁ u).1 (hτ₁ hu)).2
      have hNu : toReal ((x : Fin r → ℤ) + N • m) ⬝ᵥ u ≠ 0 := by
        have e : toReal ((x : Fin r → ℤ) + N • m) = toReal x + (N : ℝ) • toReal m := by
          funext i
          simp [toReal]
        rwa [e, add_dotProduct, smul_dotProduct, hmu, smul_zero, add_zero]
      have hnegN : -(N • m) ∈ monoid σ₁ := by
        rw [← smul_neg]
        exact AddSubmonoid.nsmul_mem _ hneg N
      have e : AddMonoidAlgebra.single x (1 : k) =
          faceHom k h (AddMonoidAlgebra.single ⟨_, hN⟩ 1) *
            AddMonoidAlgebra.single ⟨_, hnegN⟩ 1 := by
        rw [faceHom_single, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
        exact Subtype.ext (by simp)
      rw [SetLike.mem_coe]
      beta_reduce
      rw [e]
      exact Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem _ (single_mem_orbitIdeal ⟨u, hu, hNu⟩ 1))
  · rw [orbitIdeal_of_not_le hτ₁]
    by_cases hτ : τ ≤ σ
    · obtain ⟨u, hu, hu₁⟩ := IsConcreteLE.not_le_iff_exists.1 hτ₁
      have hmu : toReal m ⬝ᵥ u ≠ 0 := fun h₀ => hu₁ ((hσ₁ u).2 ⟨hτ hu, h₀⟩)
      refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
        (single_mem_orbitIdeal (m := ⟨m, hm⟩) ⟨u, hu, hmu⟩ 1)) ?_
      rw [faceHom_single]
      exact isUnit_single _ hneg
    · rw [orbitIdeal_of_not_le hτ, Ideal.map_top]

/-- **Proposition 6.4.4(5) of Volume 10**, the cone of a point. Let `σ` be rational polyhedral. Every point `x` of `U_σ` has a smallest face `τ_x` of `σ`, cut out by a lattice point, with `x ∈ U_{τ_x}`. Moreover `x ∈ V(I_{τ_x,σ})`, and every point of `U_{τ_x}` over `x` lies in `V(I_{τ_x,τ_x})`. -/
theorem exists_orbitCone {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (x : PrimeSpectrum (toricRing k σ)) :
    ∃ (τ : PointedCone ℝ (Fin r → ℝ)) (hτ : IsLatticeFace τ σ),
      x ∈ Set.range (PrimeSpectrum.comap (faceHom k hτ.le).toRingHom) ∧
      orbitIdeal k σ τ ≤ x.asIdeal ∧
      (∀ y, PrimeSpectrum.comap (faceHom k hτ.le).toRingHom y = x →
        orbitIdeal k τ τ ≤ y.asIdeal) ∧
      ∀ (τ' : PointedCone ℝ (Fin r → ℝ)) (hτ' : IsLatticeFace τ' σ),
        x ∈ Set.range (PrimeSpectrum.comap (faceHom k hτ'.le).toRingHom) → τ ≤ τ' := by
  classical
  obtain ⟨s, rfl⟩ := id hσ
  obtain ⟨G, hG⟩ := AddMonoid.isAddFG_iff.1 (fg_monoid s)
  set G' := G.filter fun g => AddMonoidAlgebra.single g (1 : k) ∉ x.asIdeal
  set m₀ : monoid (cone s) := ∑ g ∈ G', g
  have hm₀ : AddMonoidAlgebra.single m₀ (1 : k) ∉ x.asIdeal := by
    have e : AddMonoidAlgebra.single m₀ (1 : k) = ∏ g ∈ G', AddMonoidAlgebra.single g (1 : k) := by
      rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    rw [e]
    intro hmem
    obtain ⟨g, hg, hgx⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact (Finset.mem_filter.1 hg).2 hgx
  -- every `g` with `χ^g(x) ≠ 0` vanishes on `σ ∩ m₀^⊥`
  have face : ∀ u ∈ cone s, toReal (m₀ : Fin r → ℤ) ⬝ᵥ u = 0 → ∀ g : monoid (cone s),
      AddMonoidAlgebra.single g (1 : k) ∉ x.asIdeal → toReal (g : Fin r → ℤ) ⬝ᵥ u = 0 := by
    intro u hu hm₀u g
    let φ : monoid (cone s) →+ ℝ :=
      { toFun := fun g => toReal (g : Fin r → ℤ) ⬝ᵥ u
        map_zero' := by rw [ZeroMemClass.coe_zero, toReal_zero, zero_dotProduct]
        map_add' := fun a b => by rw [AddSubmonoid.coe_add, toReal_add, add_dotProduct] }
    have hφ : ∀ g : monoid (cone s), 0 ≤ φ g := fun g => g.2 u hu
    have hsum : ∑ g ∈ G', φ g = 0 := by rw [← map_sum]; exact hm₀u
    have hG' : ∀ g ∈ G', φ g = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => hφ g).1 hsum
    have hg : g ∈ AddSubmonoid.closure (G : Set (monoid (cone s))) := hG ▸ AddSubmonoid.mem_top g
    induction hg using AddSubmonoid.closure_induction with
    | mem g hg =>
      intro hgx
      exact hG' g (Finset.mem_filter.2 ⟨hg, hgx⟩)
    | zero => intro _; exact φ.map_zero
    | add a b _ _ ha hb =>
      intro hab
      have e : AddMonoidAlgebra.single (a + b) (1 : k) =
          AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
      rw [e] at hab
      have ha' : φ a = 0 := ha fun h' => hab (Ideal.mul_mem_right _ _ h')
      have hb' : φ b = 0 := hb fun h' => hab (Ideal.mul_mem_left _ _ h')
      change φ (a + b) = 0
      rw [map_add, ha', hb', add_zero]
  have hτ : IsLatticeFace (faceOf (cone s) (toReal (m₀ : Fin r → ℤ))) (cone s) :=
    ⟨m₀, m₀.2, fun _ => mem_faceOf⟩
  have hrange : ∀ {τ' : PointedCone ℝ (Fin r → ℝ)} {m' : Fin r → ℤ} (hm' : m' ∈ monoid (cone s))
      (hτ' : ∀ u, u ∈ τ' ↔ u ∈ cone s ∧ toReal m' ⬝ᵥ u = 0) (h' : τ' ≤ cone s),
      x ∈ Set.range (PrimeSpectrum.comap (faceHom k h').toRingHom) ↔
        AddMonoidAlgebra.single (⟨m', hm'⟩ : monoid (cone s)) (1 : k) ∉ x.asIdeal :=
    fun hm' hτ' h' => by
      rw [range_comap_faceHom hσ hm' hτ' h']
      exact PrimeSpectrum.mem_basicOpen _ _
  have hle : orbitIdeal k (cone s) (faceOf (cone s) (toReal (m₀ : Fin r → ℤ))) ≤ x.asIdeal := by
    rw [orbitIdeal_of_le hτ.le]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, ⟨u, hu, hne⟩, rfl⟩
    by_contra hg
    exact hne (face u (mem_faceOf.1 hu).1 (mem_faceOf.1 hu).2 g hg)
  refine ⟨_, hτ, (hrange m₀.2 (fun _ => mem_faceOf) hτ.le).2 hm₀, hle, fun y hy => ?_,
    fun τ' hτ' hx => ?_⟩
  · rw [← map_faceHom_orbitIdeal hσ m₀.2 (fun _ => mem_faceOf) hτ.le]
    refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
    have h' := hle ha
    rw [← hy, PrimeSpectrum.comap_asIdeal] at h'
    exact h'
  · obtain ⟨m', hm', hiff⟩ := id hτ'
    have hx' := (hrange hm' hiff hτ'.le).1 hx
    intro u hu
    rw [mem_faceOf] at hu
    exact (hiff u).2 ⟨hu.1, face u hu.1 hu.2 ⟨m', hm'⟩ hx'⟩

end Toric

end Singularity
