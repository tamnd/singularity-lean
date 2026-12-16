/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Singularity.Flows.Proof.Frame.Wound

/-!
# Equations of the span of a set of polynomials

This file is the second part of item F32c of the plan for the proof of Statement F (issue #1434): the finite orbits of wound stabilisers. The argument evaluates the condition that a polynomial lies in the span of a set `J` of polynomials over `κ` at a generic point over a larger field. This file writes that condition as polynomial equations in the coefficients, valid over every `κ`-algebra.

Let `W` be a finitely generated subspace of the polynomials over a field `κ`. A normal basis of `W` (`Singularity.Wound.NormalBasis`) is a finite family `G` spanning `W` together with monomials `μ` such that the coefficient of `X^{μ a}` in `G b` is `1` if `a = b` and `0` otherwise. Every finitely generated `W` has one (`Singularity.Wound.exists_normalBasis`), by reduction of one generator at a time.

For a `κ`-algebra `R` and a monomial `ν`, the span equation `B.eqn R ν P` is the coefficient of `X^ν` in `P - ∑_a coeff_{μ a}(P) G_a`. A polynomial `P` over `R` lies in the `R`-span of the image of `W` exactly when every span equation vanishes (`Singularity.Wound.NormalBasis.mem_span_iff`). The equations commute with every map of `κ`-algebras applied to coefficients (`Singularity.Wound.NormalBasis.eqn_map`), and with every `κ`-linear functional `ℓ : R → κ` applied to coefficients (`Singularity.Wound.NormalBasis.eqn_sliceMap`). So a polynomial in the span over `R` has every slice `ℓ ∘ P` in `W` (`Singularity.Wound.sliceMap_mem`).

## Main results

* `Singularity.Wound.exists_normalBasis`: a finitely generated subspace has a normal basis.
* `Singularity.Wound.NormalBasis.mem_span_iff`, `Singularity.Wound.NormalBasis.mem_spanMap_iff`: membership in the span over a `κ`-algebra is given by the span equations.
* `Singularity.Wound.NormalBasis.eqn_map`: the span equations commute with maps of `κ`-algebras.
* `Singularity.Wound.sliceMap_mem`: slices of a polynomial in the span lie in `W`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

variable {κ : Type*} [Field κ] {m : ℕ}

/-- A **normal basis** of a subspace `W` of the polynomials over `κ`: a finite family `G` in `W`
spanning `W`, with monomials `μ` such that the coefficient of `X^{μ a}` in `G b` is `1` if `a = b`
and `0` otherwise. -/
structure NormalBasis (W : Submodule κ (MvPolynomial (Fin m) κ)) where
  /-- The number of members. -/
  d : ℕ
  /-- The members. -/
  G : Fin d → MvPolynomial (Fin m) κ
  /-- The pivot monomials. -/
  μ : Fin d → Fin m →₀ ℕ
  mem : ∀ a, G a ∈ W
  le_span : W ≤ Submodule.span κ (Set.range G)
  coeff_eq : ∀ a b, (G b).coeff (μ a) = if a = b then 1 else 0

namespace NormalBasis

variable {W : Submodule κ (MvPolynomial (Fin m) κ)}

/-- Adding one generator to a subspace with a normal basis. -/
theorem exists_sup (B : NormalBasis W) (h : MvPolynomial (Fin m) κ) :
    Nonempty (NormalBasis (κ ∙ h ⊔ W)) := by
  classical
  set h' := h - ∑ a, h.coeff (B.μ a) • B.G a with hh'
  have hWle : W ≤ κ ∙ h ⊔ W := le_sup_right
  have hmemh : h ∈ κ ∙ h ⊔ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self h)
  have hsumW : ∑ a, h.coeff (B.μ a) • B.G a ∈ W :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (B.mem a)
  have hh'μ : ∀ a, h'.coeff (B.μ a) = 0 := by
    intro a
    simp [hh', B.coeff_eq]
  by_cases h0 : h' = 0
  · refine ⟨⟨B.d, B.G, B.μ, fun a => hWle (B.mem a), ?_, B.coeff_eq⟩⟩
    refine sup_le ?_ B.le_span
    rw [Submodule.span_singleton_le_iff_mem, sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨ν, hν⟩ := ne_zero_iff.1 h0
  set k := (h'.coeff ν)⁻¹ • h' with hk
  have hkν : k.coeff ν = 1 := by rw [hk, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hν]
  have hkμ : ∀ a, k.coeff (B.μ a) = 0 := fun a => by rw [hk, coeff_smul, hh'μ, smul_zero]
  have hkmem : k ∈ κ ∙ h ⊔ W := Submodule.smul_mem _ _ (sub_mem hmemh (hWle hsumW))
  let G' : Fin (B.d + 1) → MvPolynomial (Fin m) κ :=
    Fin.cons k fun a => B.G a - (B.G a).coeff ν • k
  let μ' : Fin (B.d + 1) → Fin m →₀ ℕ := Fin.cons ν B.μ
  have hG'0 : G' 0 = k := rfl
  have hG's : ∀ a, G' a.succ = B.G a - (B.G a).coeff ν • k := fun a => rfl
  have hGspan : ∀ a, B.G a ∈ Submodule.span κ (Set.range G') := by
    intro a
    have : B.G a = G' a.succ + (B.G a).coeff ν • G' 0 := by rw [hG's, hG'0, sub_add_cancel]
    rw [this]
    exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  refine ⟨⟨B.d + 1, G', μ', ?_, ?_, ?_⟩⟩
  · refine Fin.cases hkmem fun a => ?_
    rw [hG's]
    exact sub_mem (hWle (B.mem a)) (Submodule.smul_mem _ _ hkmem)
  · have hW' : W ≤ Submodule.span κ (Set.range G') :=
      B.le_span.trans (Submodule.span_le.2 (Set.range_subset_iff.2 hGspan))
    refine sup_le ?_ hW'
    rw [Submodule.span_singleton_le_iff_mem]
    have : h = h'.coeff ν • G' 0 + ∑ a, h.coeff (B.μ a) • B.G a := by
      rw [hG'0, hk, smul_smul, mul_inv_cancel₀ hν, one_smul, hh', sub_add_cancel]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hGspan a))
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp only [μ', Fin.cons_zero, hG'0, hkν, ↓reduceIte]
    · simp only [μ', Fin.cons_zero, hG's, coeff_sub, coeff_smul, smul_eq_mul, hkν, mul_one,
        sub_self, (Fin.succ_ne_zero b).symm, ↓reduceIte]
    · simp only [μ', Fin.cons_succ, hG'0, hkμ, Fin.succ_ne_zero, ↓reduceIte]
    · simp only [μ', Fin.cons_succ, hG's, coeff_sub, coeff_smul, smul_eq_mul, hkμ, mul_zero,
        sub_zero, B.coeff_eq, Fin.succ_inj]

end NormalBasis

/-- **Normal bases.** Every finitely generated subspace of the polynomials over a field has a
normal basis. -/
theorem exists_normalBasis {W : Submodule κ (MvPolynomial (Fin m) κ)} (hW : W.FG) :
    Nonempty (NormalBasis W) := by
  classical
  obtain ⟨T, rfl⟩ := hW
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty]
    exact ⟨⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, bot_le, fun a => a.elim0⟩⟩
  | insert h T _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    obtain ⟨B⟩ := ih
    exact B.exists_sup h

namespace NormalBasis

variable {W : Submodule κ (MvPolynomial (Fin m) κ)} (B : NormalBasis W)

/-- The **span equation** at the monomial `ν` over a `κ`-algebra `R`: the coefficient of `X^ν` in
`P - ∑_a coeff_{μ a}(P) G_a`. -/
noncomputable def eqn (R : Type*) [CommRing R] [Algebra κ R] (ν : Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] R where
  toFun P := P.coeff ν - ∑ a, P.coeff (B.μ a) * algebraMap κ R ((B.G a).coeff ν)
  map_add' P Q := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r P := by
    simp only [coeff_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

variable {R R' : Type*} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']

theorem eqn_apply (ν : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    B.eqn R ν P = P.coeff ν - ∑ a, P.coeff (B.μ a) * algebraMap κ R ((B.G a).coeff ν) :=
  rfl

/-- The span equations commute with maps of `κ`-algebras applied to coefficients. -/
theorem eqn_map (f : R →ₐ[κ] R') (ν : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    B.eqn R' ν (MvPolynomial.map (f : R →+* R') P) = f (B.eqn R ν P) := by
  simp only [eqn_apply, coeff_map, map_sub, map_sum, map_mul, RingHom.coe_coe, AlgHom.commutes]

theorem eqn_G (ν : Fin m →₀ ℕ) (b : Fin B.d) : B.eqn κ ν (B.G b) = 0 := by
  classical
  simp [eqn_apply, B.coeff_eq]

/-- The members of `W` satisfy the span equations. -/
theorem eqn_of_mem {w : MvPolynomial (Fin m) κ} (hw : w ∈ W) (ν : Fin m →₀ ℕ) :
    B.eqn κ ν w = 0 :=
  LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker (B.eqn κ ν))).2
    (Set.range_subset_iff.2 fun b => LinearMap.mem_ker.2 (B.eqn_G ν b)) (B.le_span hw))

/-- A solution of the span equations is the combination of the members of the normal basis with
its pivot coefficients. -/
theorem eq_sum_of_eqn {P : MvPolynomial (Fin m) R} (h : ∀ ν, B.eqn R ν P = 0) :
    P = ∑ a, P.coeff (B.μ a) • MvPolynomial.map (algebraMap κ R) (B.G a) := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  have := h ν
  rw [eqn_apply, sub_eq_zero] at this
  rw [this, coeff_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_smul, coeff_map, smul_eq_mul]

/-- **The span equations.** A polynomial over a `κ`-algebra `R` lies in the `R`-span of the image
of `W` exactly when every span equation vanishes. -/
theorem mem_span_iff (P : MvPolynomial (Fin m) R) :
    P ∈ Submodule.span R (MvPolynomial.map (algebraMap κ R) '' (W : Set _)) ↔
      ∀ ν, B.eqn R ν P = 0 := by
  constructor
  · intro hP ν
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker (B.eqn R ν))).2 ?_ hP)
    rintro _ ⟨w, hw, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    have := B.eqn_map (Algebra.ofId κ R) ν w
    rw [B.eqn_of_mem hw, map_zero] at this
    exact this
  · intro h
    rw [B.eq_sum_of_eqn h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨B.G a, B.mem a, rfl⟩)

/-- Over `κ` itself, the span equations cut out `W`. -/
theorem mem_iff (w : MvPolynomial (Fin m) κ) : w ∈ W ↔ ∀ ν, B.eqn κ ν w = 0 := by
  refine ⟨fun hw ν => B.eqn_of_mem hw ν, fun h => ?_⟩
  rw [B.eq_sum_of_eqn h]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  rw [Algebra.algebraMap_self, map_id]
  exact B.mem a

/-- The span equations for the span of the image of a set `J` with `W = span J`. -/
theorem mem_spanMap_iff {J : Set (MvPolynomial (Fin m) κ)} (B : NormalBasis (Submodule.span κ J))
    (P : MvPolynomial (Fin m) R) :
    P ∈ spanMap (algebraMap κ R) J ↔ ∀ ν, B.eqn R ν P = 0 := by
  rw [← spanMap_span]
  exact B.mem_span_iff P

end NormalBasis

section Slice

variable {R : Type*} [CommRing R] [Algebra κ R]

/-- The **slice** of a polynomial over `R` along a `κ`-linear functional `ℓ : R → κ`: the
polynomial over `κ` whose coefficients are the images under `ℓ`. -/
noncomputable def sliceMap (ℓ : R →ₗ[κ] κ) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) κ :=
  ∑ ν ∈ P.support, monomial ν (ℓ (P.coeff ν))

theorem coeff_sliceMap (ℓ : R →ₗ[κ] κ) (P : MvPolynomial (Fin m) R) (ν : Fin m →₀ ℕ) :
    (sliceMap ℓ P).coeff ν = ℓ (P.coeff ν) := by
  classical
  rw [sliceMap, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem sliceMap_add (ℓ : R →ₗ[κ] κ) (P Q : MvPolynomial (Fin m) R) :
    sliceMap ℓ (P + Q) = sliceMap ℓ P + sliceMap ℓ Q := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  simp [coeff_sliceMap]

theorem sliceMap_sub (ℓ : R →ₗ[κ] κ) (P Q : MvPolynomial (Fin m) R) :
    sliceMap ℓ (P - Q) = sliceMap ℓ P - sliceMap ℓ Q := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  simp [coeff_sliceMap]

theorem sliceMap_sum {ι : Type*} (s : Finset ι) (ℓ : R →ₗ[κ] κ) (P : ι → MvPolynomial (Fin m) R) :
    sliceMap ℓ (∑ i ∈ s, P i) = ∑ i ∈ s, sliceMap ℓ (P i) := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  simp [coeff_sliceMap]

/-- The slice of `C x * Q` for a polynomial `Q` over `κ` is `ℓ x • Q`. -/
theorem sliceMap_C_mul_map (ℓ : R →ₗ[κ] κ) (x : R) (Q : MvPolynomial (Fin m) κ) :
    sliceMap ℓ (C x * MvPolynomial.map (algebraMap κ R) Q) = ℓ x • Q := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_sliceMap, coeff_C_mul, coeff_map, coeff_smul, smul_eq_mul, mul_comm x,
    ← Algebra.smul_def, ℓ.map_smul, smul_eq_mul, mul_comm]

namespace NormalBasis

variable {W : Submodule κ (MvPolynomial (Fin m) κ)} (B : NormalBasis W)

/-- The span equations commute with slices. -/
theorem eqn_sliceMap (ℓ : R →ₗ[κ] κ) (ν : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    B.eqn κ ν (sliceMap ℓ P) = ℓ (B.eqn R ν P) := by
  simp only [eqn_apply, coeff_sliceMap, map_sub, map_sum, Algebra.algebraMap_self,
    RingHom.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (P.coeff (B.μ a)), ← Algebra.smul_def, ℓ.map_smul, smul_eq_mul, mul_comm]

end NormalBasis

/-- **Slices.** If `P` lies in the `R`-span of the image of a finitely generated `W`, every slice
of `P` along a `κ`-linear functional `R → κ` lies in `W`. -/
theorem sliceMap_mem {W : Submodule κ (MvPolynomial (Fin m) κ)} (hW : W.FG) (ℓ : R →ₗ[κ] κ)
    {P : MvPolynomial (Fin m) R}
    (hP : P ∈ Submodule.span R (MvPolynomial.map (algebraMap κ R) '' (W : Set _))) :
    sliceMap ℓ P ∈ W := by
  obtain ⟨B⟩ := exists_normalBasis hW
  rw [B.mem_iff]
  intro ν
  rw [B.eqn_sliceMap, (B.mem_span_iff P).1 hP ν, map_zero]

end Slice

end Wound

end Singularity
