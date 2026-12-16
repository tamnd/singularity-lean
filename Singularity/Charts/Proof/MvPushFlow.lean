/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryFlow
import Singularity.Charts.Proof.MvPushGauss
import Singularity.Charts.Proof.MvPushHensel

/-!
# The flow of the push along a coordinate ball

The device A tuple of Statement P (item PC.9 of #1432; item T4 of the device A tuple) extends the
push `Q_X : L → Ω` of a coordinate ball `q` along a Gauss tuple `X` (`Charts.mvPush`) to an
automorphism of `Ω`. Let `(ξ, θ, P)` be an étale coordinate model of `L` with `k[ξ, θ] ⊆ R`,
let `q` satisfy `|coeff_e q(f)| r^e ≤ |f|`, and let `a` be a Gauss tuple of radius `1` over
`L(X)`. Then some isometric automorphism `g` of `Ω` fixing `k` agrees with `Q_X` on `L`, fixes
`X`, and is a generic flow over `(L(X), a)` (`Charts.IsCoordinateBall.exists_mvPushFlow`).

**The proof.** The tuple `w = (X, a)` is a Gauss tuple of radii `(r, 1)` over `L`, and it stays
Gauss over `Q_X(L)` (`Charts.absVal_eval₂_mvPush`). Proposition 20.2.4(c)
(`Charts.exists_isIsometric_of_isGaussTuple`) gives an isometric `g` with `g = Q_X` on `L` and
`g(w) = w`, so `g(L(w)) = Q_X(L)(w)` and `g(L(w)^h) = Q_X(L)(w)^h`. The push keeps the
henselization (`Charts.IsCoordinateBall.le_henselizationField_mvPush`,
`Charts.IsCoordinateBall.mvPush_fieldRange_le_henselizationField`), and `X` lies in `w`, so
`L(w)^h = Q_X(L)(w)^h`.

## Main results

* `Charts.IsCoordinateBall.henselization_adjoinTuple_mvPush_eq`: `L(X, a)^h = Q_X(L)(X, a)^h`.
* `Charts.IsCoordinateBall.exists_mvPushFlow`: the isometric automorphism extending the push.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {X : Fin d → HahnSeries ℝ κ}
  {R : Subalgebra k L} {m : ℝ≥0} {r : Fin d → ℝ≥0}
  {θ : HahnSeries ℝ κ} {P : Polynomial (MvPolynomial (Fin d) k)}

local notation "Ω" => HahnSeries ℝ κ

/-- The push keeps the henselization after adjoining a tuple `a`: `L(X, a)^h = Q_X(L)(X, a)^h`. -/
theorem IsCoordinateBall.henselization_adjoinTuple_mvPush_eq (hq : IsCoordinateBall ξ ε q)
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (q f) : L) : Ω) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (hξθP : IsEtaleCoordModel ξ θ P)
    (hAR : ∀ a : L, (a : Ω) ∈ Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : Ω))) → a ∈ R)
    {ι : Type*} (a : ι → Ω) :
    henselization (adjoinTuple L (Sum.elim X a)) =
      henselization (adjoinTuple (mvPush q hR hm hX hr).fieldRange (Sum.elim X a)) := by
  have hle : ∀ M : IntermediateField k Ω, adjoinTuple M X ≤ adjoinTuple M (Sum.elim X a) :=
    fun M => adjoinTuple_le_of (le_adjoinTuple M _) fun i => mem_adjoinTuple M _ (Sum.inl i)
  exact henselization_adjoinTuple_eq_of_le
    ((hq.le_henselizationField_mvPush hR hm hX hr hξθP hAR).trans
      (henselizationField_mono (hle _)))
    ((hq.mvPush_fieldRange_le_henselizationField hR hm hX hr hξθP hAR).trans
      (henselizationField_mono (hle _)))

/-- **The flow of the push.** Let `k` have characteristic `p` and `κ ⊇ k` be algebraically
closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`, with
`trdeg_k L ≤ ℵ₀`. Let `q` be a coordinate ball on an étale coordinate model `(ξ, θ, P)` of `L`
with `|coeff_e q(f)| r^e ≤ |f|`, `R ⊇ k[ξ, θ]` a subalgebra with fraction field `L` on which the
coefficients of `q` have size at most `1`, `X` a Gauss tuple of positive radii `r_i ≤ m < 1` over
`L`, and `a` a Gauss tuple of radius `1` over `L(X)`. Then some isometric automorphism `g` of `Ω`
fixing `k` is a generic flow over `(L(X), a)` for every class `G` holding the identity and closed
under composing with isometric automorphisms fixing `k`, agrees with the push `Q_X` on `L`, and
fixes every `X_i`. -/
theorem IsCoordinateBall.exists_mvPushFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {G : (Ω ≃+* Ω) → Prop}
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hq : IsCoordinateBall ξ ε q)
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (q f) : L) : Ω) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (hr0 : ∀ i, 0 < r i)
    (hnni : ∀ (f : L) (e : Fin d →₀ ℕ), absVal ((MvPowerSeries.coeff e (q f) : L) : Ω) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : Ω))
    (hξθP : IsEtaleCoordModel ξ θ P)
    (hAR : ∀ a : L, (a : Ω) ∈ Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : Ω))) → a ∈ R)
    {N : ℕ} {a : Fin N → Ω} (ha : IsGaussTuple (adjoinTuple L X) a fun _ => 1) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧ FixesGround k g ∧ IsGenericFlow G (adjoinTuple L X) a g ∧
      (∀ f : L, g f = mvPush q hR hm hX hr f) ∧ ∀ i, g (X i) = X i := by
  have hw := hX.sumElim ha
  have hc : ∀ i, 0 < Sum.elim r (fun _ : Fin N => (1 : ℝ≥0)) i := by
    rintro (i | i)
    exacts [hr0 i, one_pos]
  obtain ⟨g, hg, hgL, hgw⟩ := exists_isIsometric_of_isGaussTuple h0 h1 hL hw hc
    (absVal_eval₂_mvPush hR hm hX hr hq.constantCoeff_eq hnni hw (j := Sum.inl)
      (fun _ => rfl) fun _ => rfl)
  have hgL' : ∀ f : L, g f = mvPush q hR hm hX hr f := hgL
  have hgk : FixesGround k g := fun c => by
    have h := hgL' (algebraMap k L c)
    rwa [AlgHom.commutes, IntermediateField.coe_algebraMap_apply] at h
  have hGg : G g := by
    have h := hG _ g hG1 hg hgk
    rwa [show g.trans (RingEquiv.refl Ω) = g from RingEquiv.ext fun _ => rfl] at h
  refine ⟨g, hg, hgk, ⟨hGg, fun i => hgw (Sum.inr i), ?_⟩, hgL', fun i => hgw (Sum.inl i)⟩
  rw [adjoinTuple_adjoinTuple, image_henselization hg (image_adjoinTuple_eq hgL' hgw),
    ← hq.henselization_adjoinTuple_mvPush_eq hR hm hX hr hξθP hAR a]

end Singularity.Charts
