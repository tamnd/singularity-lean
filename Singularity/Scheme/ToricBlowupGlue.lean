/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricNormalizedChart
import Singularity.Link.ToricMorphism
import Singularity.Surface.Blowup.Proj
import Singularity.Frames.Toric.StarSubdivision

/-!
# The blowup of an affine toric variety along a monomial ideal

Step 3 of the proof of Proposition 6.4.6(2) of Volume 10 of the handbook. Let `k` be a commutative ring, the ring `A` of the book, `σ = ⟨s⟩` a toric cone, `R = k[S_σ]` and `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ R` a monomial ideal (`Singularity.Toric.monomialIdeal`), with the cones `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` (`Singularity.Toric.normalCone`) and the fan `Σ_I` of their faces (`Singularity.Toric.monomialIdealFan`). If every power of `I` is integrally closed, then the blowup `Proj ⊕ I^n t^n` of `U_σ` along `I` is the toric variety `X_{Σ_I}` (`Singularity.Toric.blowupMonomialIdealIso`), over `U_σ` (`Singularity.Toric.blowupMonomialIdealIso_hom_toricMorphism`), and the chart `Spec R[I/χ^{a_j}]` of the blowup is the chart `U_{τ_j}` of `X_{Σ_I}`, by the ring isomorphism `R[I/χ^{a_j}] ≅ k[S_{τ_j}]` of Step 2 (`Singularity.Toric.blowupSchemeChartι_blowupMonomialIdealIso_hom`).

## The proof

The blowup is covered by the charts `D₊(χ^{a_j} t) = Spec S_(χ^{a_j} t)`, where `S` is the Rees algebra. By Step 2, `S_(χ^{a_j} t) ≅ R[I/χ^{a_j}] ≅ k[S_{τ_j}]` (`Singularity.Toric.blowupChartEquiv`). All these rings embed into the Laurent ring `k[M]`: the map `S → k[M]` that sends `b t^n` to `b` (`Singularity.Toric.reesLaurent`) sends `χ^{a_j} t` to a unit, so it extends to `S_(f) → k[M]` for each `f` that goes to a unit (`Singularity.Toric.awayReesLaurent`). These maps are compatible with the maps `S_(f) → S_(f g)` (`Singularity.Toric.awayReesLaurent_awayMap`).

On the overlap, `S_(χ^{a_i} t χ^{a_j} t)` is the localization of `S_(χ^{a_i} t)` at `χ^{a_j}/χ^{a_i}`, and `k[S_{τ_i ∩ τ_j}]` is the localization of `k[S_{τ_i}]` at `χ^{a_j - a_i}`, since `τ_i ∩ τ_j` is the face of `τ_i` cut out by `a_j - a_i`. The isomorphism of Step 2 matches the two elements, so it extends to an isomorphism `S_(χ^{a_i} t χ^{a_j} t) ≅ k[S_{τ_i ∩ τ_j}]` (`Singularity.Toric.blowupOverlapEquiv`). Comparing in `k[M]`, it is also compatible with the chart of `τ_j`. So the maps `D₊(χ^{a_j} t) ≅ U_{τ_j} → X_{Σ_I}` glue to a morphism from the blowup to `X_{Σ_I}`. Conversely, a cone `ρ` of `Σ_I` is a face of some `τ_c`, and the maps `U_ρ → U_{τ_c} ≅ D₊(χ^{a_c} t)` into the blowup do not depend on the choice of `c` and are compatible with the faces, so they give a morphism from the colimit `X_{Σ_I}` to the blowup. The two morphisms are inverse on the charts.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped Matrix

namespace Singularity

namespace Toric

open _root_.Singularity.Algebra

variable {r q : ℕ} {s : Finset (Fin r → ℤ)}

section Laurent

variable (A : Type u) [CommRing A] (a : Fin q → monoid (cone s))

/-- The generator `χ^{a_j}` of a monomial ideal lies in it. -/
theorem single_mem_monomialIdeal (j : Fin q) :
    AddMonoidAlgebra.single (a j) (1 : A) ∈ monomialIdeal A a :=
  Ideal.subset_span ⟨j, rfl⟩

/-- The map `S → A[M]` from the Rees algebra `S = ⊕ I^n t^n` of a monomial ideal `I ⊆ A[S_σ]` that sends `b t^n` to `b`. -/
noncomputable def reesLaurent :
    reesAlgebra (monomialIdeal A a) →+* AddMonoidAlgebra A (Fin r → ℤ) :=
  (Polynomial.eval₂RingHom (monoidIncl A (cone s)) 1).comp
    (reesAlgebra (monomialIdeal A a)).val.toRingHom

variable {A a} in
theorem reesLaurent_of_eq {n : ℕ} {b : AddMonoidAlgebra A (monoid (cone s))}
    {z : reesAlgebra (monomialIdeal A a)}
    (h : Polynomial.monomial n b = (z : Polynomial (AddMonoidAlgebra A (monoid (cone s))))) :
    reesLaurent A a z = monoidIncl A (cone s) b := by
  change Polynomial.eval₂ (monoidIncl A (cone s)) 1
    (z : Polynomial (AddMonoidAlgebra A (monoid (cone s)))) = _
  rw [← h, Polynomial.eval₂_monomial, one_pow, mul_one]

theorem reesLaurent_reesDegOne (j : Fin q) :
    reesLaurent A a (reesDegOne (single_mem_monomialIdeal A a j)) =
      monoidIncl A (cone s) (AddMonoidAlgebra.single (a j) 1) :=
  reesLaurent_of_eq (coe_reesDegOne _).symm

theorem isUnit_reesLaurent_reesDegOne (j : Fin q) :
    IsUnit (reesLaurent A a (reesDegOne (single_mem_monomialIdeal A a j))) := by
  rw [reesLaurent_reesDegOne]
  exact isUnit_monoidIncl_single A a j

theorem isUnit_reesLaurent_mul (i j : Fin q) :
    IsUnit (reesLaurent A a (reesDegOne (single_mem_monomialIdeal A a i) *
      reesDegOne (single_mem_monomialIdeal A a j))) := by
  rw [map_mul]
  exact (isUnit_reesLaurent_reesDegOne A a i).mul (isUnit_reesLaurent_reesDegOne A a j)

/-- The map `S_(f) → A[M]` from the degree 0 part of the localization of the Rees algebra at an element `f` that goes to a unit of `A[M]`. It sends `b/f^n` to `b/f^n`. -/
noncomputable def awayReesLaurent {f : reesAlgebra (monomialIdeal A a)}
    (hu : IsUnit (reesLaurent A a f)) :
    Away (reesGrade (monomialIdeal A a)) f →+* AddMonoidAlgebra A (Fin r → ℤ) :=
  (Localization.awayLift (reesLaurent A a) f hu).comp
    (algebraMap (Away (reesGrade (monomialIdeal A a)) f) (Localization.Away f))

theorem awayReesLaurent_mk {f : reesAlgebra (monomialIdeal A a)}
    (hu : IsUnit (reesLaurent A a f)) {d : ℕ} (hf : f ∈ reesGrade (monomialIdeal A a) d) (n : ℕ)
    (b : reesAlgebra (monomialIdeal A a)) (hb : b ∈ reesGrade (monomialIdeal A a) (n • d)) :
    awayReesLaurent A a hu (Away.mk (reesGrade (monomialIdeal A a)) hf n b hb) *
      reesLaurent A a f ^ n = reesLaurent A a b := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := Localization.awayLift_mk (reesLaurent A a) f b v hv n
  change Localization.awayLift (reesLaurent A a) f hu (Localization.mk b ⟨f ^ n, n, rfl⟩) * _ = _
  rw [h, mul_assoc, ← mul_pow, mul_comm v, hv, one_pow, mul_one]

/-- The maps `S_(f) → A[M]` are compatible with the maps `S_(f) → S_(f g)`. -/
theorem awayReesLaurent_awayMap {d e : ℕ} {f g x : reesAlgebra (monomialIdeal A a)}
    (hf : f ∈ reesGrade (monomialIdeal A a) d) (hg : g ∈ reesGrade (monomialIdeal A a) e)
    (hx : x = f * g) (hux : IsUnit (reesLaurent A a x)) (huf : IsUnit (reesLaurent A a f))
    (z : Away (reesGrade (monomialIdeal A a)) f) :
    awayReesLaurent A a hux (awayMap (reesGrade (monomialIdeal A a)) hg hx z) =
      awayReesLaurent A a huf z := by
  subst hx
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective (reesGrade (monomialIdeal A a)) hf z
  refine (hux.pow n).mul_right_cancel ?_
  rw [awayMap_mk, awayReesLaurent_mk, map_mul (reesLaurent A a) f g, mul_pow, ← mul_assoc,
    awayReesLaurent_mk, map_mul, map_pow]

theorem single_neg_nsmul_mul_pow (j : Fin q) (N n : ℕ) (h : N = n) :
    AddMonoidAlgebra.single (-(N • (a j : Fin r → ℤ))) (1 : A) *
      monoidIncl A (cone s) (AddMonoidAlgebra.single (a j) 1) ^ n = 1 := by
  subst h
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one,
    AddMonoidAlgebra.one_def]
  simp

/-- On the chart `S_(χ^{a_j} t) ≅ A[S_σ][I/χ^{a_j}]`, the map to `A[M]` is the map of the chart. -/
theorem awayReesLaurent_reesDegOne (j : Fin q)
    (z : Away (reesGrade (monomialIdeal A a)) (reesDegOne (single_mem_monomialIdeal A a j))) :
    awayReesLaurent A a (isUnit_reesLaurent_reesDegOne A a j) z =
      awayLaurent A a j (reesAwayEquivIdealChart (single_mem_monomialIdeal A a j) z :
        Localization.Away (AddMonoidAlgebra.single (a j) (1 : A))) := by
  obtain ⟨n, b', hb', rfl⟩ := Away.mk_surjective (reesGrade (monomialIdeal A a))
    (reesDegOne_mem (single_mem_monomialIdeal A a j)) z
  obtain ⟨b, hb⟩ := mem_reesGrade.mp hb'
  refine ((isUnit_reesLaurent_reesDegOne A a j).pow n).mul_right_cancel ?_
  rw [awayReesLaurent_mk, reesLaurent_of_eq hb,
    reesAwayEquivIdealChart_mk_of_eq _ n b' hb' b hb, awayLaurent_fraction,
    reesLaurent_reesDegOne, mul_assoc, single_neg_nsmul_mul_pow A a j _ n ?_, mul_one]
  simp

end Laurent

section NormalCone

variable (a : Fin q → monoid (cone s))

/-- The cone `τ_i ∩ τ_j` is the face of `τ_i` cut out by `a_j - a_i`. -/
theorem mem_normalCone_inf_iff (i j : Fin q) (u : Fin r → ℝ) :
    u ∈ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ↔
      u ∈ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ∧
        toReal ((a j : Fin r → ℤ) - (a i : Fin r → ℤ)) ⬝ᵥ u = 0 := by
  rw [Submodule.mem_inf, toReal_sub', sub_dotProduct, sub_eq_zero, mem_normalCone, mem_normalCone]
  constructor
  · rintro ⟨⟨hu, hi⟩, -, hj⟩
    exact ⟨⟨hu, hi⟩, le_antisymm (hj i) (hi j)⟩
  · rintro ⟨⟨hu, hi⟩, h⟩
    exact ⟨⟨hu, hi⟩, hu, fun l => h ▸ hi l⟩

end NormalCone

section Chart

variable (k : Type u) [CommRing k]

/-- The map `k[S_σ] → k[S_τ]` for `τ ⊆ σ` commutes with the embeddings in `k[M]`. -/
theorem monoidIncl_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (z : toricRing k σ) :
    monoidIncl k τ (faceHom k h z) = monoidIncl k σ z := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single m c =>
    rw [faceHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single]
    rfl

variable (a : Fin q → monoid (cone s))
  (hI : ∀ n, Algebra.integralClosurePow (monomialIdeal k a) n = monomialIdeal k a ^ n)

/-- **Proposition 6.4.6(2)**, the charts as charts of the blowup: if every power of the monomial ideal `I` is integrally closed, then the degree 0 part `S_(χ^{a_j} t)` of the localization of the Rees algebra is `k[S_{τ_j}]`. -/
noncomputable def blowupChartEquiv (j : Fin q) :
    Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j)) ≃+*
      toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :=
  (reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)).trans (idealChartEquivMonoidAlgebra k a j hI)

theorem monoidIncl_blowupChartEquiv (j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j))) :
    monoidIncl k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
        (blowupChartEquiv k a hI j z) =
      awayReesLaurent k a (isUnit_reesLaurent_reesDegOne k a j) z := by
  rw [blowupChartEquiv, RingEquiv.trans_apply, monoidIncl_idealChartEquivMonoidAlgebra]
  exact (awayReesLaurent_reesDegOne k a j z).symm

/-- The isomorphism of `Singularity.Toric.blowupChartEquiv` sends `χ^{a_j}/χ^{a_i}` to `χ^{a_j - a_i}`. -/
theorem blowupChartEquiv_isLocalizationElem (i j : Fin q) :
    blowupChartEquiv k a hI i (Away.isLocalizationElem
        (reesDegOne_mem (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j))) =
      AddMonoidAlgebra.single ⟨_, sub_mem_monoid_normalCone a i j⟩ 1 := by
  apply monoidIncl_injective (A := k) (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
  rw [monoidIncl_blowupChartEquiv]
  refine ((isUnit_reesLaurent_reesDegOne k a i).pow 1).mul_right_cancel ?_
  rw [awayReesLaurent_mk]
  simp only [pow_one, reesLaurent_reesDegOne, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
    AddSubmonoid.coe_subtype, sub_add_cancel]

/-- On the overlap of the charts of `χ^{a_i} t` and `χ^{a_j} t`: the ring `S_(χ^{a_i} t χ^{a_j} t)` is `k[S_{τ_i ∩ τ_j}]`. -/
noncomputable def blowupOverlapEquiv (i j : Fin q) :
    Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j)) ≃+*
      toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) := by
  letI : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (f := reesDegOne (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  letI : Algebra (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i))
      (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)) :=
    (faceHom k (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)).toRingHom.toAlgebra
  haveI : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  haveI : IsLocalization
      (Submonoid.powers (AddMonoidAlgebra.single
        (⟨_, sub_mem_monoid_normalCone a i j⟩ : monoid (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)) (1 : k)))
      (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)) :=
    isLocalization_faceHom (k := k) (IsRationalPolyhedral.normalCone (σ := cone s) ⟨s, rfl⟩ _ i)
      (sub_mem_monoid_normalCone a i j) (mem_normalCone_inf_iff a i j) inf_le_left
  exact IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
    (T := Submonoid.powers (AddMonoidAlgebra.single
        (⟨_, sub_mem_monoid_normalCone a i j⟩ : monoid (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)) (1 : k)))
    (Away (reesGrade (monomialIdeal k a))
      (reesDegOne (single_mem_monomialIdeal k a i) * reesDegOne (single_mem_monomialIdeal k a j)))
    (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j))
    (blowupChartEquiv k a hI i) (by
      rw [Submonoid.map_powers]
      exact congrArg _ (blowupChartEquiv_isLocalizationElem k a hI i j))

theorem blowupOverlapEquiv_awayMap_left (i j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i))) :
    blowupOverlapEquiv k a hI i j (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl z) =
      faceHom k (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)
        (blowupChartEquiv k a hI i z) := by
  let : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (f := reesDegOne (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  let : Algebra (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i))
      (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)) :=
    (faceHom k (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)).toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  have : IsLocalization
      (Submonoid.powers (AddMonoidAlgebra.single
        (⟨_, sub_mem_monoid_normalCone a i j⟩ : monoid (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)) (1 : k)))
      (toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)) :=
    isLocalization_faceHom (k := k) (IsRationalPolyhedral.normalCone (σ := cone s) ⟨s, rfl⟩ _ i)
      (sub_mem_monoid_normalCone a i j) (mem_normalCone_inf_iff a i j) inf_le_left
  exact IsLocalization.ringEquivOfRingEquiv_eq _ z

theorem monoidIncl_blowupOverlapEquiv (i j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a))
      (reesDegOne (single_mem_monomialIdeal k a i) *
        reesDegOne (single_mem_monomialIdeal k a j))) :
    monoidIncl k _ (blowupOverlapEquiv k a hI i j z) =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) z := by
  let : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (f := reesDegOne (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  have : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  have key : (monoidIncl k _).comp (blowupOverlapEquiv k a hI i j).toRingHom =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)))) (RingHom.ext fun w => ?_)
    change monoidIncl k _ (blowupOverlapEquiv k a hI i j (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl w)) =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl w)
    rw [blowupOverlapEquiv_awayMap_left, monoidIncl_faceHom, monoidIncl_blowupChartEquiv,
      awayReesLaurent_awayMap k a (reesDegOne_mem (single_mem_monomialIdeal k a i)) _ rfl _
        (isUnit_reesLaurent_reesDegOne k a i)]
  exact RingHom.congr_fun key z

theorem blowupOverlapEquiv_awayMap_right (i j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j))) :
    blowupOverlapEquiv k a hI i j (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a j))
        (reesDegOne_mem (single_mem_monomialIdeal k a i)) (mul_comm _ _) z) =
      faceHom k (inf_le_right : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)
        (blowupChartEquiv k a hI j z) := by
  apply monoidIncl_injective (A := k) (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
    normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
  rw [monoidIncl_blowupOverlapEquiv, monoidIncl_faceHom, monoidIncl_blowupChartEquiv,
    awayReesLaurent_awayMap k a (reesDegOne_mem (single_mem_monomialIdeal k a j)) _ _ _
      (isUnit_reesLaurent_reesDegOne k a j)]

end Chart

section Scheme

variable (k : Type u) [CommRing k] (hσ : IsToricCone (cone s)) (a : Fin q → monoid (cone s))
  (hI : ∀ n, Algebra.integralClosurePow (monomialIdeal k a) n = monomialIdeal k a ^ n)

/-- The fan `Σ_I` of a monomial ideal `I = (χ^{a_1}, ..., χ^{a_q})` of `k[S_σ]`: the faces of the cones `τ_j`. -/
def monomialIdealFan : Fan r :=
  ⟨normalFan (cone s) (fun l => (a l : Fin r → ℤ)), isFan_normalFan hσ _⟩

theorem normalCone_mem_monomialIdealFan (j : Fin q) :
    normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ∈ (monomialIdealFan hσ a).cones :=
  show ∃ l, IsFace (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
    (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) l) from ⟨j, isFace_refl _⟩

/-- The cones of `Σ_I` lie in `σ`. -/
theorem monomialIdealFan_le :
    ∀ τ ∈ (monomialIdealFan hσ a).cones, τ ≤ cone s := fun τ hτ => by
  obtain ⟨j, hj⟩ := (show ∃ j, IsFace τ (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) from hτ)
  exact hj.le.trans (normalCone_le j)

/-- For a cone `ρ` of `Σ_I`, an index `c` such that `ρ` is a face of `τ_c`. -/
noncomputable def monomialIdealFanIndex (ρ : (monomialIdealFan hσ a).cones) : Fin q :=
  (show ∃ j, IsFace (ρ : PointedCone ℝ (Fin r → ℝ))
    (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) from ρ.2).choose

theorem le_normalCone_monomialIdealFanIndex (ρ : (monomialIdealFan hσ a).cones) :
    (ρ : PointedCone ℝ (Fin r → ℝ)) ≤
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) (monomialIdealFanIndex hσ a ρ) :=
  (show ∃ j, IsFace (ρ : PointedCone ℝ (Fin r → ℝ))
    (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) from ρ.2).choose_spec.le

/-- The open cover of the blowup of `U_σ` along `I = (χ^{a_1}, ..., χ^{a_q})` by the charts `Spec S_(χ^{a_j} t)`. -/
noncomputable def blowupMonomialCover : (blowupScheme (monomialIdeal k a)).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (reesGrade (monomialIdeal k a))
    (fun j => reesDegOne (single_mem_monomialIdeal k a j))
    (fun j => reesDegOne_mem (single_mem_monomialIdeal k a j)) (fun _ => Nat.one_pos)
    (irrelevant_reesGrade_le_span_reesGen
      (fun j => AddMonoidAlgebra.single (a j) (1 : k)))).openCover

private theorem spec_map_comp_ofHom {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp]
  rfl

private theorem faceHom_toRingHom_comp {R : Type u} [CommRing R]
    {σ τ ρ : PointedCone ℝ (Fin r → ℝ)} (h₁ : ρ ≤ τ) (h₂ : τ ≤ σ) (f : R →+* toricRing k σ) :
    (faceHom k h₁).toRingHom.comp ((faceHom k h₂).toRingHom.comp f) =
      (faceHom k (h₁.trans h₂)).toRingHom.comp f := by
  refine RingHom.ext fun z => ?_
  change faceHom k h₁ (faceHom k h₂ (f z)) = faceHom k (h₁.trans h₂) (f z)
  rw [← AlgHom.comp_apply, faceHom_comp]

private theorem faceHom_refl_toRingHom_comp {R : Type u} [CommRing R]
    {σ : PointedCone ℝ (Fin r → ℝ)} (h : σ ≤ σ) (f : R →+* toricRing k σ) :
    (faceHom k h).toRingHom.comp f = f := by
  refine RingHom.ext fun z => ?_
  change faceHom k h (f z) = f z
  rw [faceHom_refl, AlgHom.id_apply]

/-- The map `D₊(χ^{a_j} t) = Spec S_(χ^{a_j} t) ≅ U_{τ_j} → X_{Σ_I}`. -/
noncomputable def blowupToToricChart (j : Fin q) :
    Spec (CommRingCat.of (Away (reesGrade (monomialIdeal k a))
      (reesDegOne (single_mem_monomialIdeal k a j)))) ⟶ (monomialIdealFan hσ a).toricVariety k :=
  Spec.map (CommRingCat.ofHom (blowupChartEquiv k a hI j).symm.toRingHom) ≫
    (monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩

theorem awayMap_comp_blowupChartEquiv_symm_left (i j : Fin q) :
    (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).comp
        (blowupChartEquiv k a hI i).symm.toRingHom =
      (blowupOverlapEquiv k a hI i j).symm.toRingHom.comp
        (faceHom k (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
          normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)).toRingHom := by
  refine RingHom.ext fun w => ?_
  obtain ⟨z, rfl⟩ := (blowupChartEquiv k a hI i).surjective w
  change awayMap (reesGrade (monomialIdeal k a))
      (f := reesDegOne (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl
      ((blowupChartEquiv k a hI i).symm (blowupChartEquiv k a hI i z)) =
    (blowupOverlapEquiv k a hI i j).symm (faceHom k (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)
        (blowupChartEquiv k a hI i z))
  rw [RingEquiv.symm_apply_apply, RingEquiv.eq_symm_apply, blowupOverlapEquiv_awayMap_left]

theorem awayMap_comp_blowupChartEquiv_symm_right (i j : Fin q) :
    (awayMap (reesGrade (monomialIdeal k a))
        (f := reesDegOne (single_mem_monomialIdeal k a j))
        (reesDegOne_mem (single_mem_monomialIdeal k a i))
        (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j) = _)).comp
        (blowupChartEquiv k a hI j).symm.toRingHom =
      (blowupOverlapEquiv k a hI i j).symm.toRingHom.comp
        (faceHom k (inf_le_right : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
          normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)).toRingHom := by
  refine RingHom.ext fun w => ?_
  obtain ⟨z, rfl⟩ := (blowupChartEquiv k a hI j).surjective w
  change awayMap (reesGrade (monomialIdeal k a))
      (f := reesDegOne (single_mem_monomialIdeal k a j))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) (mul_comm _ _)
      ((blowupChartEquiv k a hI j).symm (blowupChartEquiv k a hI j z)) =
    (blowupOverlapEquiv k a hI i j).symm (faceHom k (inf_le_right : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)
        (blowupChartEquiv k a hI j z))
  rw [RingEquiv.symm_apply_apply, RingEquiv.eq_symm_apply, blowupOverlapEquiv_awayMap_right]

/-- The maps `D₊(χ^{a_j} t) → X_{Σ_I}` agree on the overlaps. -/
theorem blowupToToricChart_glue (i j : Fin q) :
    pullback.fst (Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos)
        (Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos) ≫
        blowupToToricChart k hσ a hI i =
      pullback.snd _ _ ≫ blowupToToricChart k hσ a hI j := by
  refine (cancel_epi (Proj.pullbackAwayιIso (reesGrade (monomialIdeal k a))
    (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos
    (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos rfl).inv).mp ?_
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  unfold blowupToToricChart
  rw [← Category.assoc, ← Category.assoc, spec_map_comp_ofHom, spec_map_comp_ofHom,
    awayMap_comp_blowupChartEquiv_symm_left k a hI i j,
    awayMap_comp_blowupChartEquiv_symm_right k a hI i j]
  simp only [← spec_map_comp_ofHom, Category.assoc]
  rw [(monomialIdealFan hσ a).faceHom_comp_ι_eq k (normalCone_mem_monomialIdealFan hσ a i)
    (normalCone_mem_monomialIdealFan hσ a j)
    (inf_le_left : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)
    (inf_le_right : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ _)]

/-- The morphism from the blowup of `U_σ` along `I` to `X_{Σ_I}`, glued from the maps `D₊(χ^{a_j} t) ≅ U_{τ_j} → X_{Σ_I}`. -/
noncomputable def blowupToToric :
    blowupScheme (monomialIdeal k a) ⟶ (monomialIdealFan hσ a).toricVariety k :=
  (blowupMonomialCover k a).glueMorphisms (fun j => blowupToToricChart k hσ a hI j)
    (fun i j => blowupToToricChart_glue k hσ a hI i j)

@[reassoc]
theorem awayι_blowupToToric (j : Fin q) :
    Proj.awayι (reesGrade (monomialIdeal k a)) _
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫
      blowupToToric k hσ a hI = blowupToToricChart k hσ a hI j :=
  (blowupMonomialCover k a).ι_glueMorphisms _ _ j

theorem comp_awayι_blowupToToric {Z : Scheme.{u}} (j : Fin q)
    (g : Z ⟶ Spec (CommRingCat.of (Away (reesGrade (monomialIdeal k a))
      (reesDegOne (single_mem_monomialIdeal k a j))))) :
    g ≫ Proj.awayι (reesGrade (monomialIdeal k a)) _
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫
      blowupToToric k hσ a hI = g ≫ blowupToToricChart k hσ a hI j :=
  congrArg (g ≫ ·) (awayι_blowupToToric k hσ a hI j)

private theorem comp_toRingHom_eq_aux {A B C D E : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing E] [Algebra k C] [Algebra k D] [Algebra k E]
    (ψ : A ≃+* C) (ω : B ≃+* D) (α : A →+* B) (F₁ : C →ₐ[k] E) (F₂ : D →ₐ[k] E)
    (F₃ : C →ₐ[k] D) (hω : ∀ z, ω (α z) = F₃ (ψ z)) (hF : F₂.comp F₃ = F₁) :
    F₁.toRingHom.comp ψ.toRingHom = (F₂.toRingHom.comp ω.toRingHom).comp α := by
  refine RingHom.ext fun z => ?_
  change F₁ (ψ z) = F₂ (ω (α z))
  rw [hω, ← hF, AlgHom.comp_apply]

private theorem faceHom_blowupChartEquiv_left {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hρ : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    (faceHom k hi).toRingHom.comp (blowupChartEquiv k a hI i).toRingHom =
      ((faceHom k hρ).toRingHom.comp (blowupOverlapEquiv k a hI i j).toRingHom).comp
        (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a i))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl) :=
  comp_toRingHom_eq_aux k _ _ _ _ _ _ (blowupOverlapEquiv_awayMap_left k a hI i j)
    (faceHom_comp hρ _)

private theorem faceHom_blowupChartEquiv_right {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
    (hρ : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    (faceHom k hj).toRingHom.comp (blowupChartEquiv k a hI j).toRingHom =
      ((faceHom k hρ).toRingHom.comp (blowupOverlapEquiv k a hI i j).toRingHom).comp
        (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a j))
          (reesDegOne_mem (single_mem_monomialIdeal k a i))
          (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
            reesDegOne (single_mem_monomialIdeal k a j) = _)) :=
  comp_toRingHom_eq_aux k _ _ _ _ _ _ (blowupOverlapEquiv_awayMap_right k a hI i j)
    (faceHom_comp hρ _)

private theorem awayMap_awayι_comm (i j : Fin q) :
    Spec.map (CommRingCat.ofHom (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a i))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos =
      Spec.map (CommRingCat.ofHom (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a j))
          (reesDegOne_mem (single_mem_monomialIdeal k a i))
          (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
            reesDegOne (single_mem_monomialIdeal k a j) = _))) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos := by
  rw [← Proj.pullbackAwayιIso_inv_fst (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos rfl,
    ← Proj.pullbackAwayιIso_inv_snd (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos rfl,
    Category.assoc, Category.assoc, Limits.pullback.condition]

/-- For a cone `ρ ⊆ τ_i ∩ τ_j`, the maps `U_ρ → U_{τ_i} ≅ D₊(χ^{a_i} t)` and `U_ρ → U_{τ_j} ≅ D₊(χ^{a_j} t)` into the blowup agree. -/
theorem faceHom_blowupChartEquiv_awayι {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    Spec.map (CommRingCat.ofHom
        ((faceHom k hi).toRingHom.comp (blowupChartEquiv k a hI i).toRingHom)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos =
      Spec.map (CommRingCat.ofHom
        ((faceHom k hj).toRingHom.comp (blowupChartEquiv k a hI j).toRingHom)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos := by
  have hρ : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i ⊓
      normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j := fun x hx =>
    Submodule.mem_inf.2 ⟨hi hx, hj hx⟩
  rw [faceHom_blowupChartEquiv_left k a hI i j hi hρ,
    faceHom_blowupChartEquiv_right k a hI i j hj hρ]
  rw [← spec_map_comp_ofHom ((faceHom k hρ).toRingHom.comp
        (blowupOverlapEquiv k a hI i j).toRingHom)
      (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a i))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl),
    ← spec_map_comp_ofHom ((faceHom k hρ).toRingHom.comp
        (blowupOverlapEquiv k a hI i j).toRingHom)
      (awayMap (reesGrade (monomialIdeal k a))
          (f := reesDegOne (single_mem_monomialIdeal k a j))
          (reesDegOne_mem (single_mem_monomialIdeal k a i))
          (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
            reesDegOne (single_mem_monomialIdeal k a j) = _)),
    Category.assoc, Category.assoc, awayMap_awayι_comm k a i j]

/-- The morphism from `X_{Σ_I}` to the blowup of `U_σ` along `I`. On the chart `U_ρ`, with `ρ` a face of `τ_c`, it is `U_ρ → U_{τ_c} ≅ D₊(χ^{a_c} t)`. -/
noncomputable def toricToBlowup :
    (monomialIdealFan hσ a).toricVariety k ⟶ blowupScheme (monomialIdeal k a) :=
  colimit.desc ((monomialIdealFan hσ a).diagram k)
    { pt := blowupScheme (monomialIdeal k a)
      ι :=
        { app ρ := Spec.map (CommRingCat.ofHom
              ((faceHom k (le_normalCone_monomialIdealFanIndex hσ a ρ)).toRingHom.comp
                (blowupChartEquiv k a hI (monomialIdealFanIndex hσ a ρ)).toRingHom)) ≫
            Proj.awayι (reesGrade (monomialIdeal k a)) _
              (reesDegOne_mem (single_mem_monomialIdeal k a (monomialIdealFanIndex hσ a ρ)))
              Nat.one_pos
          naturality {ρ ρ'} h := by
            change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫ _ = _ ≫ 𝟙 _
            rw [← Category.assoc, spec_map_comp_ofHom, faceHom_toRingHom_comp]
            exact (faceHom_blowupChartEquiv_awayι k a hI _ _ _ _).trans (Category.comp_id _).symm } }

@[reassoc]
theorem ι_toricToBlowup (ρ : (monomialIdealFan hσ a).cones) :
    (monomialIdealFan hσ a).ι k ρ ≫ toricToBlowup k hσ a hI =
      Spec.map (CommRingCat.ofHom
        ((faceHom k (le_normalCone_monomialIdealFanIndex hσ a ρ)).toRingHom.comp
          (blowupChartEquiv k a hI (monomialIdealFanIndex hσ a ρ)).toRingHom)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a (monomialIdealFanIndex hσ a ρ)))
          Nat.one_pos :=
  colimit.ι_desc _ _

theorem toricToBlowup_blowupToToric :
    toricToBlowup k hσ a hI ≫ blowupToToric k hσ a hI = 𝟙 _ := by
  refine ((monomialIdealFan hσ a).openCover k).hom_ext _ _ fun ρ => ?_
  rw [(monomialIdealFan hσ a).openCover_f k ρ]
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (ι_toricToBlowup_assoc k hσ a hI ρ _).trans ?_
  refine (comp_awayι_blowupToToric k hσ a hI _ _).trans ?_
  rw [blowupToToricChart, ← Category.assoc, spec_map_comp_ofHom, RingHom.comp_assoc,
    RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id]
  exact (monomialIdealFan hσ a).faceHom_comp_ι k (τ := ρ)
    (σ := ⟨_, normalCone_mem_monomialIdealFan hσ a _⟩)
    (le_normalCone_monomialIdealFanIndex hσ a ρ)

theorem blowupToToric_toricToBlowup :
    blowupToToric k hσ a hI ≫ toricToBlowup k hσ a hI = 𝟙 _ := by
  refine (blowupMonomialCover k a).hom_ext _ _ fun j => ?_
  change Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫
      blowupToToric k hσ a hI ≫ toricToBlowup k hσ a hI =
    Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫ 𝟙 _
  rw [Category.comp_id]
  erw [awayι_blowupToToric_assoc]
  unfold blowupToToricChart
  rw [Category.assoc, ι_toricToBlowup,
    faceHom_blowupChartEquiv_awayι k a hI _ j _ (le_refl _), faceHom_refl_toRingHom_comp,
    ← Category.assoc, spec_map_comp_ofHom,
    RingEquiv.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- **Proposition 6.4.6(2)**, Step 3. Let `I = (χ^{a_1}, ..., χ^{a_q})` be a monomial ideal of `k[S_σ]` such that every power of `I` is integrally closed. Then the blowup of `U_σ` along `I` is the toric variety `X_{Σ_I}`. -/
noncomputable def blowupMonomialIdealIso :
    blowupScheme (monomialIdeal k a) ≅ (monomialIdealFan hσ a).toricVariety k where
  hom := blowupToToric k hσ a hI
  inv := toricToBlowup k hσ a hI
  hom_inv_id := blowupToToric_toricToBlowup k hσ a hI
  inv_hom_id := toricToBlowup_blowupToToric k hσ a hI

/-- Under the isomorphism `Singularity.Toric.blowupMonomialIdealIso`, the chart `Spec k[S_σ][I/χ^{a_j}]` of the blowup is the chart `U_{τ_j}` of `X_{Σ_I}`, by the isomorphism `k[S_σ][I/χ^{a_j}] ≅ k[S_{τ_j}]` of Step 2. -/
theorem blowupSchemeChartι_blowupMonomialIdealIso_hom (j : Fin q) :
    blowupSchemeChartι (single_mem_monomialIdeal k a j) ≫ (blowupMonomialIdealIso k hσ a hI).hom =
      Spec.map (CommRingCat.ofHom (idealChartEquivMonoidAlgebra k a j hI).symm.toRingHom) ≫
        (monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩ := by
  change Spec.map (CommRingCat.ofHom
      (reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)).toRingHom) ≫
      Proj.awayι (reesGrade (monomialIdeal k a)) _
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫
      blowupToToric k hσ a hI = _
  refine (comp_awayι_blowupToToric k hσ a hI j _).trans ?_
  rw [blowupToToricChart, ← Category.assoc, spec_map_comp_ofHom]
  refine congrArg (fun f : toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) →+*
      idealChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k)) =>
    Spec.map (CommRingCat.ofHom f) ≫
      (monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩)
    (RingHom.ext fun z => ?_)
  change reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)
    (((reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)).trans
      (idealChartEquivMonoidAlgebra k a j hI)).symm z) =
    (idealChartEquivMonoidAlgebra k a j hI).symm z
  rw [RingEquiv.symm_trans_apply, RingEquiv.apply_symm_apply]

theorem ι_blowupMonomialIdealIso_inv (j : Fin q) :
    (monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩ ≫
        (blowupMonomialIdealIso k hσ a hI).inv =
      Spec.map (CommRingCat.ofHom (idealChartEquivMonoidAlgebra k a j hI).toRingHom) ≫
        blowupSchemeChartι (single_mem_monomialIdeal k a j) := by
  rw [Iso.comp_inv_eq, Category.assoc, blowupSchemeChartι_blowupMonomialIdealIso_hom,
    ← Category.assoc, spec_map_comp_ofHom, RingEquiv.toRingHom_comp_symm_toRingHom,
    CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- The map `S_(χ^{a_j} t) ≅ k[S_{τ_j}]` is compatible with the maps from `k[S_σ]`. -/
theorem blowupChartEquiv_symm_comp_faceHom (j : Fin q)
    (h : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ cone s) :
    (blowupChartEquiv k a hI j).symm.toRingHom.comp (faceHom k h).toRingHom =
      (fromZeroRingHom (reesGrade (monomialIdeal k a))
        (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))).comp
        (algebraMap (AddMonoidAlgebra k (monoid (cone s))) (reesGrade (monomialIdeal k a) 0)) := by
  refine RingHom.ext fun g => ?_
  change (blowupChartEquiv k a hI j).symm (faceHom k h g) =
    fromZeroRingHom (reesGrade (monomialIdeal k a))
      (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))
      ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) g, algebraMap_mem_reesGrade_zero g⟩
  rw [RingEquiv.symm_apply_eq, blowupChartEquiv, RingEquiv.trans_apply,
    reesAwayEquivIdealChart_fromZeroRingHom, idealChartEquivMonoidAlgebra_algebraMap]
  rfl

/-- **Proposition 6.4.6(2)**, Step 3, over `U_σ`: under the isomorphism `Singularity.Toric.blowupMonomialIdealIso`, the structure map of the blowup is the toric morphism `X_{Σ_I} → U_σ`. -/
theorem blowupMonomialIdealIso_hom_toricMorphism :
    (blowupMonomialIdealIso k hσ a hI).hom ≫
        (monomialIdealFan hσ a).toricMorphism k (cone s) (monomialIdealFan_le hσ a) =
      blowupSchemeToSpec (monomialIdeal k a) := by
  refine (blowupMonomialCover k a).hom_ext _ _ fun j => ?_
  change Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫
      blowupToToric k hσ a hI ≫ _ =
    Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos ≫ _
  erw [awayι_blowupToToric_assoc]
  unfold blowupToToricChart
  rw [Category.assoc, Fan.ι_toricMorphism, spec_map_comp_ofHom, blowupSchemeToSpec,
    Proj.awayι_toSpecZero_assoc, spec_map_comp_ofHom]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (blowupChartEquiv_symm_comp_faceHom k a hI j _)

theorem blowupMonomialIdealIso_inv_blowupSchemeToSpec :
    (blowupMonomialIdealIso k hσ a hI).inv ≫ blowupSchemeToSpec (monomialIdeal k a) =
      (monomialIdealFan hσ a).toricMorphism k (cone s) (monomialIdealFan_le hσ a) := by
  rw [Iso.inv_comp_eq, blowupMonomialIdealIso_hom_toricMorphism]

end Scheme

end Toric

end Singularity
