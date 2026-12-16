/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassIdeal

/-!
# Homogeneous parameters of a log chart

This file proves (DS.3a) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), the first step towards the homogeneous chart of the class blowup.

Let `R` be a Noetherian local ring with a log chart `C`: a toric monoid `Q`, monomials `e^a` and
parameters `y_1, …, y_c` with `𝔪 = I_Q + (y_1, …, y_c)` and `dim R / I_Q = c`. If a set `S` also
satisfies `𝔪 = I_Q + (S)`, then the parameters can be taken in `S`
(`LogChart.exists_param_mem`). The images of `S` span the cotangent space of `R / I_Q`, so they
contain a basis of it. That basis has `c` elements, since `R / I_Q` is regular of dimension `c`,
and its lifts generate the maximal ideal of `R / I_Q` by Nakayama's lemma.

In the setting of `WallQuotient`, a log chart of `D_y` whose monomials are homogeneous fractions
`κ_a t^{deg a}` becomes a homogeneous chart (`WallQuotient.HomChart`) as soon as the maximal ideal
of `D_y` is `I_Q` plus a span of homogeneous fractions, and the free parameters can be taken among
any such fractions (`WallQuotient.exists_homChart`). This is how (DS.3) controls the weights of
the free parameters.

## Main results

* `Singularity.LogChart.exists_param_mem`: the parameters of a log chart can be taken in any set
  that generates the maximal ideal together with the monomials.
* `Singularity.WallQuotient.exists_homChart`: a log chart of `D_y` with homogeneous monomials is
  a homogeneous chart with free parameters taken among given homogeneous fractions.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing

namespace Singularity

section Param

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}

omit [IsNoetherianRing R] in
/-- The maximal ideal of `R / J` is the image of the maximal ideal of `R`, for `J ≤ 𝔪`. -/
theorem maximalIdeal_quotient_eq_map {J : Ideal R} (hJ : J ≤ maximalIdeal R) [IsLocalRing (R ⧸ J)] :
    maximalIdeal (R ⧸ J) = (maximalIdeal R).map (Ideal.Quotient.mk J) := by
  have h : ((maximalIdeal R).map (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact hJ)
  exact ((IsLocalRing.isMaximal_iff _).1 h).symm

/-- **The parameters of a log chart can be taken in a generating set.** If `𝔪 = I_Q + (S)`, then
there are `y_1, …, y_c ∈ S` with `𝔪 = I_Q + (y_1, …, y_c)`, where `c` is the number of
parameters of the chart. -/
theorem LogChart.exists_param_mem (C : LogChart R P) {S : Set R}
    (hS : maximalIdeal R =
      Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) ⊔ Ideal.span S) :
    ∃ z : Fin C.dim → R, (∀ k, z k ∈ S) ∧ maximalIdeal R =
      Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) ⊔
        Ideal.span (Set.range z) := by
  classical
  set I := Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) with hI
  have hIm : I ≤ maximalIdeal R := hS ▸ le_sup_left
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm)
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  set q := Ideal.Quotient.mk I
  set m := maximalIdeal (R ⧸ I)
  have hmax : m = (maximalIdeal R).map q := maximalIdeal_quotient_eq_map hIm
  have hS' : m = Ideal.span (q '' S) := by
    rw [hmax, hS, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span]
  have hC : m = Ideal.span (Set.range (q ∘ C.param)) := by
    rw [hmax, C.maximalIdeal_eq, Ideal.map_sup, ← hI, Ideal.map_quotient_self, bot_sup_eq,
      Ideal.map_span, ← Set.range_comp]
  -- the cotangent space of `R / I_Q` has dimension `c`
  have hdim : Module.finrank (ResidueField (R ⧸ I)) (CotangentSpace (R ⧸ I)) = C.dim := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    refine le_antisymm ?_ ?_
    · have hC' : maximalIdeal (R ⧸ I) = _ := hC
      rw [hC']
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)
      rw [C.ringKrullDim_quotient] at h1
      exact_mod_cast h1
  -- the elements of `m` coming from `S`
  set s : Set m := {x | (x : R ⧸ I) ∈ q '' S}
  have hqS : q '' S ⊆ m := fun x hx => hS' ▸ Ideal.subset_span hx
  have hspan : Submodule.span (R ⧸ I) s = ⊤ := by
    refine Submodule.map_injective_of_injective m.subtype_injective ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have e : m.subtype '' s = q '' S := by
      ext x
      exact ⟨fun ⟨x', hx', hx⟩ => hx ▸ hx', fun hx => ⟨⟨x, hqS hx⟩, hx, rfl⟩⟩
    rw [e, hS']
  have htop := (CotangentSpace.span_image_eq_top_iff (R := R ⧸ I)).2 hspan
  obtain ⟨b, hbs, hbspan, hbli⟩ :=
    exists_linearIndependent (ResidueField (R ⧸ I)) (m.toCotangent '' s)
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, htop])
  have : Finite b := Module.Finite.finite_basis B
  have hcard : Nat.card b = C.dim := by rw [← Module.finrank_eq_nat_card_basis B, hdim]
  have hlift : ∀ x : b, ∃ r ∈ S, ∃ h : q r ∈ m, m.toCotangent ⟨q r, h⟩ = x := by
    intro x
    obtain ⟨⟨x', hx'm⟩, ⟨r, hr, hrx⟩, hx'⟩ := hbs x.2
    exact ⟨r, hr, hrx ▸ hx'm, by simp only [hrx]; exact hx'⟩
  choose r hrS hrm hr using hlift
  let e : b ≃ Fin C.dim := (Finite.equivFin b).trans (finCongr hcard)
  refine ⟨fun k => r (e.symm k), fun k => hrS _, ?_⟩
  -- the lifts generate the maximal ideal of `R / I_Q`
  set T : Set m := Set.range fun x : b => (⟨q (r x), hrm x⟩ : m)
  have hT : Submodule.span (R ⧸ I) T = ⊤ := by
    refine (CotangentSpace.span_image_eq_top_iff (R := R ⧸ I)).1 ?_
    have e' : m.toCotangent '' T = b := by
      rw [← Set.range_comp]
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        simp only [Function.comp_apply, hr]
        exact x.2
      · exact fun hv => ⟨⟨v, hv⟩, hr _⟩
    rw [e', hbspan, htop]
  have hmT : m = Ideal.span (Set.range fun k => q (r (e.symm k))) := by
    have h2 := congrArg (Submodule.map m.subtype) hT
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    refine h2.symm.trans (congrArg Ideal.span ?_)
    rw [← Set.range_comp]
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e.symm k, rfl⟩
  have hcomap : m.comap q = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have h1 := congrArg (Ideal.comap q) hmT
  rw [hcomap] at h1
  rw [h1, show (Set.range fun k => q (r (e.symm k))) = q '' Set.range (fun k => r (e.symm k)) from
    Set.range_comp q _, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_comm]

/-- The log chart `C` with the parameters `z`, when `𝔪 = I_Q + (z_1, …, z_c)`. -/
def LogChart.withParam (C : LogChart R P) (z : Fin C.dim → R)
    (hz : maximalIdeal R = Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) ⊔
      Ideal.span (Set.range z)) : LogChart R P :=
  { C with param := z, maximalIdeal_eq := hz }

end Param

namespace WallQuotient

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- **A log chart with homogeneous monomials is a homogeneous chart.** Let `C` be a log chart of
`D_y` whose monomials are fractions `e^a = κ_a t^{deg a}` for an additive weight `deg`. Let `S` be
a set of pairs `(ζ, d)` with fractions `ζ t^d` such that `𝔪 = I_Q + (ζ t^d : (ζ, d) ∈ S)`. Then
`D_y` has a homogeneous chart with the same monomials whose free parameters are fractions
`ζ_k t^{d_k}` with `(ζ_k, d_k) ∈ S`. -/
theorem exists_homChart [IsNoetherianRing D] {π : Ideal (Localization.AtPrime y)}
    (C : LogChart (Localization.AtPrime y) π) (deg : (Fin C.rank → ℤ) →+ ℤ) (coef : C.monoid → F)
    (isFrac_coef : ∀ a, IsFrac D y (coef a) (deg a))
    (mono_eq : ∀ a, C.mono a = frac D y (coef a) (deg a)) {S : Set (F × ℤ)}
    (hS : ∀ s ∈ S, IsFrac D y s.1 s.2)
    (hspan : maximalIdeal (Localization.AtPrime y) =
      Ideal.span (Set.range fun a : {a : C.monoid // a ≠ 0} => C.mono a) ⊔
        Ideal.span ((fun s : F × ℤ => frac D y s.1 s.2) '' S)) :
    ∃ Ch : HomChart D y π, ∀ k, (Ch.freeCoef k, Ch.dz k) ∈ S := by
  obtain ⟨z, hzS, hz⟩ := C.exists_param_mem hspan
  choose s hs hsz using hzS
  exact ⟨{ chart := C.withParam z hz
           deg := deg
           coef := coef
           isFrac_coef := isFrac_coef
           mono_eq := mono_eq
           freeCoef := fun k => (s k).1
           dz := fun k => (s k).2
           isFrac_free := fun k => hS _ (hs k)
           param_eq := fun k => (hsz k).symm }, fun k => hs k⟩

end WallQuotient

end Singularity
