/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Singularity.Algebra.IntegralClosureValuation
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupProduct
import Singularity.Scheme.ValuationPullback

/-!
# Normalized blowups along ideals with the same valuations

This file proves Corollary 6.2.7 of Volume 10 of the handbook. Let `I` and `J` be ideal sheaves
on a scheme `X`. If `v(I_x) = v(J_x)` for every point `x` and every valuation `v` that dominates
`𝒪_{X,x}`, then `I` and `J` have the same integral closure, and the normalized blowups of `X`
along `I` and along `J` are isomorphic over `X`.

The comparison of valuations is the criterion of Theorem 6.2.6
(`isIntegralOverIdeal_iff_forall_valuationSubring` and `isIntegralOverIdeal_iff_forall_valuation`).
The comparison of normalized blowups uses Definition 6.2.1(g): in an integrally closed domain a
principal ideal `h R` is integrally closed (`Singularity.Algebra.integralClosurePow_span_singleton`,
read through `Singularity.Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow`). So on a normal
scheme the inverse image of `I` is invertible exactly when the inverse image of `J` is.

## Main results

* `map_eq_span_singleton_of_isIntegralOverIdeal`: the local step, `I R = J R = h R`.
* `isIntegralOverIdeal_stalkIdeal_of_hasSameValuations`: Corollary 6.2.7, first claim.
* `IsNormalizedBlowup.exists_iso_of_isIntegralOverIdeal`: Corollary 6.2.7, second claim.
* `isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR`: Corollary 6.2.7, first claim, with
  discrete valuation rings as in the book.
* `isIntegralOverIdeal_stalkIdeal_pow_iff_of_dominatingDVR`: Corollary 6.2.7, the last clause:
  if `a v(I) = b v(J)` for the dominating discrete valuations, then `I^a` and `J^b` have the same
  integral closure.
* `IsNormalizedBlowup.exists_iso_of_hasSameValuations` and
  `IsNormalizedBlowup.exists_iso_of_dominatingDVR`: Corollary 6.2.7 in valuation form.
* `hasSameValuations_of_pullbackIdealAt_eq` and
  `IsNormalizedBlowup.exists_iso_of_pullbackIdealAt_eq`: the hypothesis of Corollary 6.2.7 from equal inverse images along a modification, as used in
  Proposition 6.2.10(4).
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

open scoped WithZero

namespace Singularity

section Algebra

variable {A B : Type*} [CommRing A] [CommRing B]

/-- An element of an ideal is integral over it (Definition 6.2.1 of Volume 10). -/
theorem isIntegralOverIdeal_of_mem {I : Ideal A} {f : A} (hf : f ∈ I) : IsIntegralOverIdeal I f :=
  Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.2
    (Algebra.le_integralClosurePow_one I hf)

/-- Integral dependence on an ideal is kept by ring maps (Definition 6.2.1(e) of Volume 10): if
`f` is integral over `I`, then `φ f` is integral over `I B`. -/
theorem IsIntegralOverIdeal.map {I : Ideal A} {f : A} (hf : IsIntegralOverIdeal I f)
    (φ : A →+* B) : IsIntegralOverIdeal (I.map φ) (φ f) :=
  Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.2
    (Algebra.map_mem_integralClosurePow φ
      (Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hf))

/-- Let `v` be a valuation that is at most `1` on `B`. Each element `x` of `I B` has some `g ∈ I`
with `v x ≤ v (φ g)`. -/
theorem exists_valuation_le_of_mem_map {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ψ : B →+* K)
    (hψ : ∀ b, v (ψ b) ≤ 1) (φ : A →+* B) {I : Ideal A} {x : B} (hx : x ∈ I.map φ) :
    ∃ g ∈ I, v (ψ x) ≤ v (ψ (φ g)) := by
  have hx' : x ∈ Submodule.span B (φ '' I) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨g, hg, le_rfl⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨g, hg, hyg⟩ := hy
    obtain ⟨g', hg', hzg⟩ := hz
    have hle : v (ψ (y + z)) ≤ max (v (ψ y)) (v (ψ z)) := by
      rw [map_add]
      exact v.map_add _ _
    rcases le_total (v (ψ (φ g))) (v (ψ (φ g'))) with h | h
    · exact ⟨g', hg', hle.trans (max_le (hyg.trans h) hzg)⟩
    · exact ⟨g, hg, hle.trans (max_le hyg (hzg.trans h))⟩
  | smul b y _ hy =>
    obtain ⟨g, hg, hyg⟩ := hy
    refine ⟨g, hg, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' (hψ b)).trans hyg

/-- The local step of **Corollary 6.2.7** of Volume 10. Let `φ : A → B` be a ring map to an
integrally closed local domain, and let `I` and `J` be ideals of `A`, each integral over the other.
If `J B = a B` with `a ≠ 0`, then `I B = a B`.

By Definition 6.2.1(g) the ideal `I B` lies in the integral closure of `a B`, which is `a B`. If
`I B = a 𝔟` with `𝔟` proper, a valuation ring dominating `B` gives `v(a) ≤ v(I B) < v(a)`, using
`a ∈ J B` and property (f) of `J`. -/
theorem map_eq_span_singleton_of_isIntegralOverIdeal [IsDomain B] [IsIntegrallyClosed B]
    [IsLocalRing B] (φ : A →+* B) {I J : Ideal A}
    (hIJ : ∀ f ∈ I, IsIntegralOverIdeal J f) (hJI : ∀ f ∈ J, IsIntegralOverIdeal I f) {a : B}
    (ha : a ≠ 0) (hJ : J.map φ = Ideal.span {a}) : I.map φ = Ideal.span {a} := by
  have hle : I.map φ ≤ Ideal.span {a} := Ideal.map_le_iff_le_comap.2 fun f hf => by
    have := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 (hJ ▸ (hIJ f hf).map φ)
    rwa [Algebra.integralClosurePow_span_singleton ha, pow_one] at this
  refine le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  by_contra haI
  obtain ⟨O, hO, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap B (FractionRing B))
  have h1 : ∀ b, O.valuation (algebraMap B (FractionRing B) b) ≤ 1 := fun b =>
    O.valuation_le_one ⟨_, hO b⟩
  have hm : ∀ c ∈ maximalIdeal B, O.valuation (algebraMap B (FractionRing B) c) < 1 := by
    intro c hc
    refine (h1 c).lt_of_ne fun h => mem_nonunits_iff.1 ((mem_maximalIdeal c).1 hc) ?_
    exact hloc.map_nonunit c ((O.valuation_eq_one_iff _).2 h)
  obtain ⟨g, hg, hag⟩ := exists_valuation_le_of_mem_map O.valuation
    (algebraMap B (FractionRing B)) h1 φ (hJ ▸ Ideal.mem_span_singleton_self a)
  obtain ⟨y, hy, hgy⟩ :=
    ((hJI g hg).map φ).exists_valuation_le O.valuation (algebraMap B (FractionRing B))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hle hy)
  have hc : c ∈ maximalIdeal B := (mem_maximalIdeal c).2 (mem_nonunits_iff.2 fun hu =>
    haI ((Ideal.unit_mul_mem_iff_mem _ hu).1 hy))
  have hA : algebraMap B (FractionRing B) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 ha
  have hlt : O.valuation (algebraMap B (FractionRing B) (c * a)) <
      O.valuation (algebraMap B (FractionRing B) a) := by
    rw [← valuation_mul_inv_lt_one_iff _ hA, map_mul (algebraMap B (FractionRing B)) c a,
      mul_inv_cancel_right₀ hA]
    exact hm c hc
  exact (hag.trans hgy).not_gt hlt

end Algebra

section Scheme

variable {X Y Y' : Scheme.{u}}

/-- The ideal sheaves `I` and `J` on an integral scheme `X` have the same values on the
valuations that dominate the local rings of `X`, as in **Corollary 6.2.7** of Volume 10. For each
point `x` and each valuation ring `O` of the function field that dominates `𝒪_{X,x}`, the ideals
`I_x O` and `J_x O` are equal. When `I_x` is finitely generated, `I_x O` is generated by an element
of least value `v(I_x)`, so this says `v(I_x) = v(J_x)` for the valuation `v` of `O`. -/
def HasSameValuations [IsIntegral X] (I J : X.IdealSheafData) : Prop :=
  ∀ (x : X) (O : ValuationSubring X.functionField)
    (hO : ∀ r, algebraMap (X.presheaf.stalk x) X.functionField r ∈ O),
    IsLocalHom ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO) →
    (stalkIdeal I x).map
        ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO) =
      (stalkIdeal J x).map
        ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO)

/-- **Corollary 6.2.7** of Volume 10, first claim, for valuation rings. If `I` and `J` have the
same values on the valuations that dominate the local rings of the integral scheme `X`, then an
element of `𝒪_{X,x}` integral over `I_x` is integral over `J_x`. So `I` and `J` have the same
integral closure. This uses Theorem 6.2.6 for valuation rings
(`isIntegralOverIdeal_iff_forall_valuationSubring`). -/
theorem isIntegralOverIdeal_stalkIdeal_of_hasSameValuations [IsIntegral X]
    {I J : X.IdealSheafData} (hv : HasSameValuations I J) (x : X) {f : X.presheaf.stalk x}
    (hf : IsIntegralOverIdeal (stalkIdeal I x) f) : IsIntegralOverIdeal (stalkIdeal J x) f := by
  rw [isIntegralOverIdeal_iff_forall_valuationSubring (K := X.functionField)] at hf ⊢
  intro O hO hloc
  obtain ⟨g, hg, hfg⟩ := hf O hO hloc
  have hmem : (algebraMap _ X.functionField).codRestrict O.toSubring hO g ∈
      (stalkIdeal J x).map ((algebraMap _ X.functionField).codRestrict O.toSubring hO) :=
    hv x O hO hloc ▸ Ideal.mem_map_of_mem _ hg
  obtain ⟨h, hh, hgh⟩ := exists_valuation_le_of_mem_map O.valuation O.subtype
    (fun b => O.valuation_le_one b) _ hmem
  exact ⟨h, hh, hfg.trans hgh⟩

/-- **Corollary 6.2.7** of Volume 10, invertibility. Let `g : T ⟶ X` be a morphism from a scheme
whose local rings are integrally closed domains, and let `I` and `J` be ideal sheaves on `X`
whose stalks are each integral over the other. If the inverse image of `J` is invertible, so is
the inverse image of `I` (`map_eq_span_singleton_of_isIntegralOverIdeal`). -/
theorem IsInvertibleInverseImage.of_isIntegralOverIdeal {T : Scheme.{u}} {g : T ⟶ X}
    {I J : X.IdealSheafData}
    (hN : ∀ t : T, IsDomain (T.presheaf.stalk t) ∧ IsIntegrallyClosed (T.presheaf.stalk t))
    (hIJ : ∀ x, ∀ f ∈ stalkIdeal I x, IsIntegralOverIdeal (stalkIdeal J x) f)
    (hJI : ∀ x, ∀ f ∈ stalkIdeal J x, IsIntegralOverIdeal (stalkIdeal I x) f)
    (hJ : IsInvertibleInverseImage g J) : IsInvertibleInverseImage g I := by
  intro t
  obtain ⟨a, ha, hJa⟩ := hJ t
  have := (hN t).1
  have := (hN t).2
  exact ⟨a, ha, map_eq_span_singleton_of_isIntegralOverIdeal _ (hIJ (g t)) (hJI (g t))
    (nonZeroDivisors.ne_zero ha) hJa⟩

/-- **Corollary 6.2.7** of Volume 10, second claim. Let `X` be locally Noetherian and let `I` and
`J` be ideal sheaves with nowhere dense supports whose stalks are each integral over the other.
Then the normalized blowups of `X` along `I` and along `J` are isomorphic over `X`.

On the normalized blowup along `I` the inverse image of `J` is invertible, and the other way
around, so Proposition 6.2.5(2) gives maps both ways over `X`, which are inverse by uniqueness. -/
theorem IsNormalizedBlowup.exists_iso_of_isIntegralOverIdeal [IsLocallyNoetherian X]
    {I J : X.IdealSheafData} (hI : IsNowhereDense (I.support : Set X))
    (hJ : IsNowhereDense (J.support : Set X))
    (hIJ : ∀ x, ∀ f ∈ stalkIdeal I x, IsIntegralOverIdeal (stalkIdeal J x) f)
    (hJI : ∀ x, ∀ f ∈ stalkIdeal J x, IsIntegralOverIdeal (stalkIdeal I x) f)
    {p : Y ⟶ X} {q : Y' ⟶ X} (hp : IsNormalizedBlowup p I) (hq : IsNormalizedBlowup q J) :
    ∃ e : Y ≅ Y', e.hom ≫ q = p := by
  have := hp.isLocallyNoetherian
  have := hq.isLocallyNoetherian
  have hNp := hp.isDomain_isIntegrallyClosed
  have hNq := hq.isDomain_isIntegrallyClosed
  have : IsReduced Y := isReduced_of_isDomain_stalk fun w => (hNp w).1
  have : IsReduced Y' := isReduced_of_isDomain_stalk fun w => (hNq w).1
  have hgp := hp.preservesGenericPoints
  have hgq := hq.preservesGenericPoints
  have hIp := hp.isInvertibleInverseImage hI
  have hJq := hq.isInvertibleInverseImage hJ
  obtain ⟨α, hα⟩ := hq.exists_lift hJ (fun w => (hNp w).1) (fun w => (hNp w).2) hgp
    (hIp.of_isIntegralOverIdeal hNp hJI hIJ)
  obtain ⟨β, hβ⟩ := hp.exists_lift hI (fun w => (hNq w).1) (fun w => (hNq w).2) hgq
    (hJq.of_isIntegralOverIdeal hNq hIJ hJI)
  have e₁ : α ≫ β = 𝟙 Y :=
    hp.hom_ext hI hgp hIp (h := p) (by rw [Category.assoc, hβ, hα]) (Category.id_comp p)
  have e₂ : β ≫ α = 𝟙 Y' :=
    hq.hom_ext hJ hgq hJq (h := q) (by rw [Category.assoc, hα, hβ]) (Category.id_comp q)
  exact ⟨⟨α, β, e₁, e₂⟩, hα⟩

/-- **Corollary 6.2.7** of Volume 10 for valuation rings. Let `X` be an integral locally
Noetherian scheme and `I`, `J` ideal sheaves with nowhere dense supports and the same values on
the valuations that dominate the local rings of `X`. Then the normalized blowups of `X` along `I`
and along `J` are isomorphic over `X`. -/
theorem IsNormalizedBlowup.exists_iso_of_hasSameValuations [IsIntegral X] [IsLocallyNoetherian X]
    {I J : X.IdealSheafData} (hI : IsNowhereDense (I.support : Set X))
    (hJ : IsNowhereDense (J.support : Set X)) (hv : HasSameValuations I J) {p : Y ⟶ X}
    {q : Y' ⟶ X} (hp : IsNormalizedBlowup p I) (hq : IsNormalizedBlowup q J) :
    ∃ e : Y ≅ Y', e.hom ≫ q = p :=
  hp.exists_iso_of_isIntegralOverIdeal hI hJ
    (fun x _ hf => isIntegralOverIdeal_stalkIdeal_of_hasSameValuations hv x
      (isIntegralOverIdeal_of_mem hf))
    (fun x _ hf => isIntegralOverIdeal_stalkIdeal_of_hasSameValuations
      (fun x O hO hloc => (hv x O hO hloc).symm) x (isIntegralOverIdeal_of_mem hf)) hq

/-- The hypothesis of **Corollary 6.2.7** of Volume 10 from a modification, as in Proposition
6.2.10(4). Let `p : Z ⟶ X` be universally closed and an isomorphism over a nonempty open set of the
integral scheme `X`. If `I` and `J` have the same inverse image at every point of `Z`, then they
have the same values on the valuations that dominate the local rings of `X`
(`map_stalkIdeal_eq_of_pullbackIdealAt_eq`). -/
theorem hasSameValuations_of_pullbackIdealAt_eq [IsIntegral X] {Z : Scheme.{u}} (p : Z ⟶ X)
    [UniversallyClosed p] {U : X.Opens} [IsIso (p ∣_ U)] (hU : (U : Set X).Nonempty)
    {I J : X.IdealSheafData} (h : ∀ z, pullbackIdealAt p I z = pullbackIdealAt p J z) :
    HasSameValuations I J :=
  fun x O hO hloc => map_stalkIdeal_eq_of_pullbackIdealAt_eq p hU h x O hO hloc

/-- **Corollary 6.2.7** of Volume 10 for ideal sheaves with the same inverse image along a
modification `p : Z ⟶ X`, as used in Proposition 6.2.10(4). The normalized blowups of the
integral locally Noetherian scheme `X` along `I` and along `J` are isomorphic over `X`. -/
theorem IsNormalizedBlowup.exists_iso_of_pullbackIdealAt_eq [IsIntegral X]
    [IsLocallyNoetherian X] {Z : Scheme.{u}} (r : Z ⟶ X) [UniversallyClosed r] {U : X.Opens} [IsIso (r ∣_ U)]
    (hU : (U : Set X).Nonempty) {I J : X.IdealSheafData}
    (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set X))
    (h : ∀ z, pullbackIdealAt r I z = pullbackIdealAt r J z) {p : Y ⟶ X} {q : Y' ⟶ X}
    (hp : IsNormalizedBlowup p I) (hq : IsNormalizedBlowup q J) :
    ∃ e : Y ≅ Y', e.hom ≫ q = p :=
  hp.exists_iso_of_hasSameValuations hI hJ (hasSameValuations_of_pullbackIdealAt_eq r hU h) hq

/-- **Corollary 6.2.7** of Volume 10, first claim, as stated in the book with discrete valuation
rings. Let `X` be an integral locally Noetherian scheme and `I`, `J` ideal sheaves with nonzero
stalks. Suppose that `v(I_x) = v(J_x)` for every point `x` and every discrete valuation `v` of the
function field that dominates `𝒪_{X,x}`: each element of `I_x` has value at least that of some
element of `J_x`, and the other way around. Then `I` and `J` have the same integral closure: an
element of `𝒪_{X,x}` is integral over `I_x` exactly when it is integral over `J_x`.

This uses Theorem 6.2.6 (`isIntegralOverIdeal_iff_forall_valuation`), which takes the dominating
discrete valuation ring of Appendix A.1.16 (`DominatingDVR`) as a named input. -/
theorem isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR (hD : DominatingDVR.{u})
    [IsIntegral X] [IsLocallyNoetherian X] {I J : X.IdealSheafData}
    (hI0 : ∀ x, stalkIdeal I x ≠ ⊥) (hJ0 : ∀ x, stalkIdeal J x ≠ ⊥)
    (hv : ∀ (x : X) (v : Valuation X.functionField ℤᵐ⁰),
      (∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1) →
      (∀ r ∈ maximalIdeal (X.presheaf.stalk x),
        v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1) →
      (∀ f ∈ stalkIdeal I x, ∃ g ∈ stalkIdeal J x,
        v (algebraMap _ X.functionField f) ≤ v (algebraMap _ X.functionField g)) ∧
      (∀ g ∈ stalkIdeal J x, ∃ f ∈ stalkIdeal I x,
        v (algebraMap _ X.functionField g) ≤ v (algebraMap _ X.functionField f)))
    (x : X) (f : X.presheaf.stalk x) :
    IsIntegralOverIdeal (stalkIdeal I x) f ↔ IsIntegralOverIdeal (stalkIdeal J x) f := by
  rw [isIntegralOverIdeal_iff_forall_valuation hD (K := X.functionField) (hI0 x),
    isIntegralOverIdeal_iff_forall_valuation hD (K := X.functionField) (hJ0 x)]
  constructor
  · intro H v h1 hm
    obtain ⟨g, hg, hfg⟩ := H v h1 hm
    obtain ⟨g', hg', hgg'⟩ := (hv x v h1 hm).1 g hg
    exact ⟨g', hg', hfg.trans hgg'⟩
  · intro H v h1 hm
    obtain ⟨g, hg, hfg⟩ := H v h1 hm
    obtain ⟨g', hg', hgg'⟩ := (hv x v h1 hm).2 g hg
    exact ⟨g', hg', hfg.trans hgg'⟩

/-- Values on a power of an ideal, the induction behind the last clause of Corollary 6.2.7 of
Volume 10. Let `v` be a valuation of `K` with `v ≤ 1` on `R`, and suppose that for every `f ∈ I`
there is `g ∈ J` with `v(f)^a ≤ v(g)^b`. Then for every `f ∈ I^n` there is `g ∈ J` with
`v(f)^a ≤ (v(g)^b)^n`. A product of an element of `I` and one of `I^n` is bounded by the larger
of the two elements of `J`, and so is a sum, since `v(x + y) ≤ max(v(x), v(y))`. -/
theorem exists_valuation_pow_le_of_mem_pow {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : Valuation K ℤᵐ⁰) (h1 : ∀ r, v (algebraMap R K r) ≤ 1) {I J : Ideal R} {a b : ℕ}
    (h : ∀ f ∈ I, ∃ g ∈ J, v (algebraMap R K f) ^ a ≤ v (algebraMap R K g) ^ b) (n : ℕ) {f : R}
    (hf : f ∈ I ^ n) : ∃ g ∈ J, v (algebraMap R K f) ^ a ≤ (v (algebraMap R K g) ^ b) ^ n := by
  induction n generalizing f with
  | zero => exact ⟨0, J.zero_mem, by rw [pow_zero]; exact pow_le_one' (h1 f) a⟩
  | succ n ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨g₁, hg₁, e₁⟩ := h x hx
      obtain ⟨g₂, hg₂, e₂⟩ := ih hy
      have he : v (algebraMap R K (x * y)) ^ a ≤
          v (algebraMap R K g₁) ^ b * (v (algebraMap R K g₂) ^ b) ^ n := by
        rw [map_mul, map_mul, mul_pow]
        exact mul_le_mul' e₁ e₂
      rcases le_total (v (algebraMap R K g₁)) (v (algebraMap R K g₂)) with hle | hle
      · refine ⟨g₂, hg₂, he.trans ?_⟩
        rw [pow_succ']
        exact mul_le_mul' (pow_le_pow_left₀ zero_le' hle b) le_rfl
      · refine ⟨g₁, hg₁, he.trans ?_⟩
        rw [pow_succ']
        exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' (pow_le_pow_left₀ zero_le' hle b) n)
    · obtain ⟨g₁, hg₁, e₁⟩ := hx
      obtain ⟨g₂, hg₂, e₂⟩ := hy
      rw [map_add]
      rcases le_total (v (algebraMap R K x)) (v (algebraMap R K y)) with hle | hle
      · exact ⟨g₂, hg₂, (pow_le_pow_left₀ zero_le' (v.map_add_le hle le_rfl) a).trans e₂⟩
      · exact ⟨g₁, hg₁, (pow_le_pow_left₀ zero_le' (v.map_add_le le_rfl hle) a).trans e₁⟩

/-- Let `v` be a valuation of `K` with `v ≤ 1` on `R`, and `a ≠ 0`. If for every `f ∈ I` there is
`g ∈ J` with `v(f)^a ≤ v(g)^b`, which is `a v(I) ≥ b v(J)` in additive notation, then every
element of `I^a` has value at most that of some element of `J^b`. -/
theorem exists_mem_pow_valuation_le {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : Valuation K ℤᵐ⁰) (h1 : ∀ r, v (algebraMap R K r) ≤ 1) {I J : Ideal R} {a b : ℕ}
    (ha : a ≠ 0) (h : ∀ f ∈ I, ∃ g ∈ J, v (algebraMap R K f) ^ a ≤ v (algebraMap R K g) ^ b)
    {f : R} (hf : f ∈ I ^ a) : ∃ g ∈ J ^ b, v (algebraMap R K f) ≤ v (algebraMap R K g) := by
  obtain ⟨g, hg, e⟩ := exists_valuation_pow_le_of_mem_pow v h1 h a hf
  refine ⟨g ^ b, Ideal.pow_mem_pow hg b, ?_⟩
  rw [map_pow, map_pow]
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' ha).1 e

/-- **Corollary 6.2.7** of Volume 10, the last clause, with discrete valuation rings as in the
book. Let `X` be an integral locally Noetherian scheme, `I`, `J` ideal sheaves with nonzero stalks
and `a`, `b` positive integers. Suppose that `a v(I_x) = b v(J_x)` for every point `x` and every
discrete valuation `v` of the function field that dominates `𝒪_{X,x}`. In multiplicative notation:
for each element `f` of `I_x` there is an element `g` of `J_x` with `v(f)^a ≤ v(g)^b`, and the other
way around. Then `I^a` and `J^b` have the same integral closure. Since `v(I^a) = a v(I)`, this is
`isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR` for `I^a` and `J^b`
(`exists_mem_pow_valuation_le`).

This uses Theorem 6.2.6 (`isIntegralOverIdeal_iff_forall_valuation`), which takes the dominating
discrete valuation ring of Appendix A.1.16 (`DominatingDVR`) as a named input. -/
theorem isIntegralOverIdeal_stalkIdeal_pow_iff_of_dominatingDVR (hD : DominatingDVR.{u})
    [IsIntegral X] [IsLocallyNoetherian X] {I J : X.IdealSheafData}
    (hI0 : ∀ x, stalkIdeal I x ≠ ⊥) (hJ0 : ∀ x, stalkIdeal J x ≠ ⊥) {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hv : ∀ (x : X) (v : Valuation X.functionField ℤᵐ⁰),
      (∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1) →
      (∀ r ∈ maximalIdeal (X.presheaf.stalk x),
        v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1) →
      (∀ f ∈ stalkIdeal I x, ∃ g ∈ stalkIdeal J x,
        v (algebraMap _ X.functionField f) ^ a ≤ v (algebraMap _ X.functionField g) ^ b) ∧
      (∀ g ∈ stalkIdeal J x, ∃ f ∈ stalkIdeal I x,
        v (algebraMap _ X.functionField g) ^ b ≤ v (algebraMap _ X.functionField f) ^ a))
    (x : X) (f : X.presheaf.stalk x) :
    IsIntegralOverIdeal (stalkIdeal (I ^ a) x) f ↔ IsIntegralOverIdeal (stalkIdeal (J ^ b) x) f := by
  refine isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR hD (fun y => ?_) (fun y => ?_)
    (fun y v h1 hm => ?_) x f
  · rw [stalkIdeal_pow, ← Ideal.zero_eq_bot]
    exact pow_ne_zero a (by rw [Ideal.zero_eq_bot]; exact hI0 y)
  · rw [stalkIdeal_pow, ← Ideal.zero_eq_bot]
    exact pow_ne_zero b (by rw [Ideal.zero_eq_bot]; exact hJ0 y)
  · rw [stalkIdeal_pow, stalkIdeal_pow]
    exact ⟨fun f hf => exists_mem_pow_valuation_le v h1 ha (hv y v h1 hm).1 hf,
      fun g hg => exists_mem_pow_valuation_le v h1 hb (hv y v h1 hm).2 hg⟩

/-- **Corollary 6.2.7** of Volume 10 as stated in the book, with discrete valuation rings. Let `X`
be an integral locally Noetherian scheme and `I`, `J` ideal sheaves with nowhere dense supports and
nonzero stalks. Suppose that `v(I_x) = v(J_x)` for every point `x` and every discrete valuation
`v` of the function field that dominates `𝒪_{X,x}`, as in
`isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR`. Then the normalized blowups along `I` and
along `J` are isomorphic over `X`.

This uses Theorem 6.2.6 (`isIntegralOverIdeal_iff_forall_valuation`), which takes the dominating
discrete valuation ring of Appendix A.1.16 (`DominatingDVR`) as a named input. -/
theorem IsNormalizedBlowup.exists_iso_of_dominatingDVR (hD : DominatingDVR.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] {I J : X.IdealSheafData} (hI : IsNowhereDense (I.support : Set X))
    (hJ : IsNowhereDense (J.support : Set X)) (hI0 : ∀ x, stalkIdeal I x ≠ ⊥)
    (hJ0 : ∀ x, stalkIdeal J x ≠ ⊥)
    (hv : ∀ (x : X) (v : Valuation X.functionField ℤᵐ⁰),
      (∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1) →
      (∀ r ∈ maximalIdeal (X.presheaf.stalk x),
        v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1) →
      (∀ f ∈ stalkIdeal I x, ∃ g ∈ stalkIdeal J x,
        v (algebraMap _ X.functionField f) ≤ v (algebraMap _ X.functionField g)) ∧
      (∀ g ∈ stalkIdeal J x, ∃ f ∈ stalkIdeal I x,
        v (algebraMap _ X.functionField g) ≤ v (algebraMap _ X.functionField f)))
    {p : Y ⟶ X} {q : Y' ⟶ X} (hp : IsNormalizedBlowup p I) (hq : IsNormalizedBlowup q J) :
    ∃ e : Y ≅ Y', e.hom ≫ q = p :=
  hp.exists_iso_of_isIntegralOverIdeal hI hJ
    (fun x f hf => (isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR hD hI0 hJ0 hv x f).1
      (isIntegralOverIdeal_of_mem hf))
    (fun x g hg => (isIntegralOverIdeal_stalkIdeal_iff_of_dominatingDVR hD hI0 hJ0 hv x g).2
      (isIntegralOverIdeal_of_mem hg)) hq

/-- **Corollary 6.2.7** of Volume 10 over an integral Noetherian scheme locally of finite type over
a field `k`, where normalized blowups exist by Theorem 6.2.4. If the stalks of `I` and `J` are each
integral over the other and both supports are nowhere dense, then a normalized blowup along `I` is
a normalized blowup along `J`. -/
theorem IsNormalizedBlowup.of_isIntegralOverIdeal {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {I J : X.IdealSheafData}
    (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set X))
    (hIJ : ∀ x, ∀ f ∈ stalkIdeal I x, IsIntegralOverIdeal (stalkIdeal J x) f)
    (hJI : ∀ x, ∀ f ∈ stalkIdeal J x, IsIntegralOverIdeal (stalkIdeal I x) f) {p : Y ⟶ X}
    (hp : IsNormalizedBlowup p I) : IsNormalizedBlowup p J := by
  obtain ⟨Y', q, hq⟩ := exists_isNormalizedBlowup X s J hJ
  obtain ⟨e, he⟩ := hp.exists_iso_of_isIntegralOverIdeal hI hJ hIJ hJI hq
  rw [← he]
  exact hq.iso_hom_comp e

end Scheme

end Singularity
