/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryGauss
import Singularity.Charts.ModelLarge

/-!
# The flow at the boundary of the radius

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7). Let `(t, θ, P)` be a polynomial model of a formal flow `α` of `L` with `trdeg_k L ≤ ℵ₀`, `w` a finite Gauss tuple of positive radii `r` over `L`, and `u = w^μ` with `μ ≠ 0` a Gauss element of radius `c < 1` at most the radius of `α`. Then there is an isometric automorphism `g` of `Ω` that fixes `k`, agrees with the push at the boundary `Q_u` on `L` (`Charts.FormalFlow.IsPolynomialModel.boundaryPush`), fixes `w`, and maps the henselization of `L(w)` onto itself (`Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow`).

**The proof.** The tuple `w` stays Gauss of radii `r` over `Q_u(L)` (`Charts.FormalFlow.IsPolynomialModel.absVal_eval₂_boundaryPush`), so Proposition 20.2.4(c) (`Charts.exists_isIsometric_of_isGaussTuple`) gives an isometric `g` with `g = Q_u` on `L` and `g(w) = w`. Then `g(L(w)) = Q_u(L)(w)`, so `g(L(w)^h) = Q_u(L)(w)^h` (`Charts.image_henselization`). The Hensel push (`Charts.FormalFlow.le_henselizationField_push`, `Charts.FormalFlow.fieldRange_le_henselizationField`) puts `L` into `Q_u(L)(u)^h` and `Q_u(L)` into `L(u)^h`; since `u` lies in `L(w)` and in `Q_u(L)(w)`, the henselizations of `L(w)` and `Q_u(L)(w)` agree. The perfect ground field of the dictionary construction is not needed.

For a class `G` of automorphisms that holds the identity and is closed under composing with isometric automorphisms that fix `k`, `g` is a generic flow over `(L(x), a)` when `w = (x, a)` (`Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow_isGenericFlow`).

## Main results

* `Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow`: the isometric automorphism extending the push at the boundary.
* `Charts.FormalFlow.IsPolynomialModel.exists_boundaryFlow_isGenericFlow`: it is a generic flow over `(L(x), a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

/-- A monomial `w^μ` lies in every `M(w)`. -/
theorem aeval_monomial_mem_adjoinTuple {ι : Type*} (M : IntermediateField k Ω) (w : ι → Ω)
    (μ : ι →₀ ℕ) : MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) ∈ adjoinTuple M w := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (mem_adjoinTuple M w i) _

/-- An automorphism of `Ω` that agrees with a `k`-embedding `Q` on `L` and fixes `w` maps `L(w)`
onto `Q(L)(w)`. -/
theorem image_adjoinTuple_eq {ι : Type*} {g : Ω ≃+* Ω} {Q : L →ₐ[k] Ω}
    (hgL : ∀ f : L, g f = Q f) {w : ι → Ω} (hw : ∀ i, g (w i) = w i) :
    g '' (adjoinTuple L w : Set Ω) = adjoinTuple Q.fieldRange w := by
  have hk : ∀ c : k, g (algebraMap k Ω c) = algebraMap k Ω c := fun c => by
    have h := hgL (algebraMap k L c)
    rwa [AlgHom.commutes, IntermediateField.coe_algebraMap_apply] at h
  set e : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := g) hk
  have hLe : L.map (e : Ω →ₐ[k] Ω) = Q.fieldRange := by
    ext y
    rw [IntermediateField.mem_map, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hgL ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, hgL x⟩
  have h := congrArg (fun F : IntermediateField k Ω => (F : Set Ω))
    (show (adjoinTuple L w).map (e : Ω →ₐ[k] Ω) = adjoinTuple Q.fieldRange w by
      rw [adjoinTuple, adjoinTuple, IntermediateField.adjoin_map, Set.image_union,
        ← IntermediateField.coe_map, hLe, ← Set.range_comp]
      exact congrArg (fun x => IntermediateField.adjoin k ((Q.fieldRange : Set Ω) ∪ Set.range x))
        (funext hw))
  rwa [IntermediateField.coe_map] at h

namespace FormalFlow.IsPolynomialModel

variable {F : FormalFlow L} {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)} {c : ℝ≥0} {u : HahnSeries ℝ κ}
  {ι : Type*} {w : ι → HahnSeries ℝ κ} {r : ι → ℝ≥0}

/-- The push at the boundary keeps the henselization of `L(w)` when `u = w^μ`:
`L(w)^h = Q_u(L)(w)^h`. -/
theorem henselization_adjoinTuple_boundaryPush (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) {μ : ι →₀ ℕ}
    (huw : MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) = u) :
    henselization (Charts.adjoinTuple L w) =
      henselization (Charts.adjoinTuple (hF.boundaryPush hc hu).fieldRange w) := by
  have hQ := hF.boundaryPush_spec hc hu
  have hle : ∀ M : IntermediateField k Ω,
      Charts.adjoinTuple M (fun _ : Fin 1 => u) ≤ Charts.adjoinTuple M w := fun M =>
    adjoinTuple_le_of (le_adjoinTuple M w) fun _ => huw ▸ aeval_monomial_mem_adjoinTuple M w μ
  exact henselization_adjoinTuple_eq_of_le
    ((le_henselizationField_push hF hc hu hQ).trans (henselizationField_mono (hle _)))
    ((fieldRange_le_henselizationField hF hc hQ).trans (henselizationField_mono (hle _)))

/-- **The flow at the boundary.** Let `k` have characteristic `p` and `κ ⊇ k` be algebraically
closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `(t, θ, P)` be a
polynomial model of the formal flow `α` of `L`, `trdeg_k L ≤ ℵ₀`, `w` a finite Gauss tuple of
positive radii `r` over `L`, and `u = w^μ` with `μ ≠ 0` a Gauss element of radius `c < 1` at most
the radius of `α`. Then some isometric automorphism `g` of `Ω` fixes `k`, agrees with the push at
the boundary `Q_u` on `L`, fixes `w` and maps `L(w)^h` onto itself. -/
theorem exists_boundaryFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius) [Finite ι]
    (hw : IsGaussTuple L w r) (hr : ∀ i, 0 < r i) {μ : ι →₀ ℕ} (hμ : μ ≠ 0)
    (huw : MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) = u) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧ FixesGround k g ∧ (∀ f : L, g f = hF.boundaryPush hc hu f) ∧
      (∀ i, g (w i) = w i) ∧
      g '' henselization (Charts.adjoinTuple L w) = henselization (Charts.adjoinTuple L w) := by
  obtain ⟨g, hg, hgL, hgw⟩ := exists_isIsometric_of_isGaussTuple h0 h1 hL hw hr
    (hF.absVal_eval₂_boundaryPush hc hu hcr hw hμ huw)
  have hgL' : ∀ f : L, g f = hF.boundaryPush hc hu f := hgL
  refine ⟨g, hg, fun a => ?_, hgL', hgw, ?_⟩
  · have h := hgL' (algebraMap k L a)
    rwa [AlgHom.commutes, IntermediateField.coe_algebraMap_apply] at h
  · rw [image_henselization hg (image_adjoinTuple_eq hgL' hgw),
      ← hF.henselization_adjoinTuple_boundaryPush hc hu huw]

/-- **The flow at the boundary is a generic flow.** With `w = (x, a)`, the flow at the boundary is
a generic flow over `(L(x), a)` for every class `G` of automorphisms of `Ω` that holds the
identity and is closed under composing with isometric automorphisms that fix `k`. -/
theorem exists_boundaryFlow_isGenericFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {G : (Ω ≃+* Ω) → Prop}
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius) [Finite ι]
    {x : ι → Ω} {N : ℕ} {a : Fin N → Ω} {r : ι ⊕ Fin N → ℝ≥0}
    (hw : IsGaussTuple L (Sum.elim x a) r) (hr : ∀ i, 0 < r i) {μ : ι ⊕ Fin N →₀ ℕ}
    (hμ : μ ≠ 0) (huw : MvPolynomial.aeval (Sum.elim x a) (MvPolynomial.monomial μ (1 : L)) = u) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧ FixesGround k g ∧ IsGenericFlow G (Charts.adjoinTuple L x) a g ∧
      (∀ f : L, g f = hF.boundaryPush hc hu f) ∧ ∀ i, g (x i) = x i := by
  obtain ⟨g, hg, hgk, hgL, hgw, hH⟩ := hF.exists_boundaryFlow h0 h1 hL hc hu hcr hw hr hμ huw
  have hGg : G g := by
    have h := hG _ g hG1 hg hgk
    rwa [show g.trans (RingEquiv.refl Ω) = g from RingEquiv.ext fun _ => rfl] at h
  refine ⟨g, hg, hgk, ⟨hGg, fun i => hgw (Sum.inr i), ?_⟩, hgL, fun i => hgw (Sum.inl i)⟩
  rw [adjoinTuple_adjoinTuple]
  exact hH

end FormalFlow.IsPolynomialModel

end

end Singularity.Charts
