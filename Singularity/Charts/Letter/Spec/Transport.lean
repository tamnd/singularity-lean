/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.AwayEval

/-!
# Existence and uniqueness of the transport

Part D2b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435), second part. Let `B` be a transport base over `U`, with Gauss pair `(P₀, c₀)` and
point `W₀`, and let `(Q, c)` be admissible for `U`. Write `φ` and `ψ` for the evaluations on
`K[X][1/U]` at `(P₀, c₀)` and at `(Q, c)`. The numerators of `B` are the `a ∈ K` with `W₀ a` in
the closure of the image of `φ`; they form a subring with fraction field `K`. The extension by
continuity of `ψ ∘ φ⁻¹` (part D2a), applied to `W₀ a`, is an injective ring map on the
numerators, so it extends to a point `Q'` of `K`, and `Q'` is a transport of `W₀` to `(Q, c)`.
Two transports agree, since each value `Q' a` is the limit of the values `ψ(b)`.

## Main definitions

* `Singularity.Charts.Letter.TransportBase.numerators`: the `a` with `W₀ a` in the closure.

## Main results

* `Singularity.Charts.Letter.TransportBase.isFractionRing_numerators`: `K` is their fraction
  field.
* `Singularity.Charts.Letter.TransportBase.IsTransportTo.absVal_sub_le`: a transport `Q'` is
  within `|W₀ a - P₀ a|` of `Q` on numerators.
* `Singularity.Charts.Letter.TransportBase.exists_isTransportTo` and `transport_spec`: the
  transport exists, so `transport` is one.
* `Singularity.Charts.Letter.TransportBase.transport_unique`: two transports agree.
* `Singularity.Charts.Letter.TransportBase.transport_self`: the transport to `(P₀, c₀)` is `W₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

namespace TransportBase

variable {U : MvPolynomial (Fin N) K} (B : TransportBase K U)

/-- The numerators of `B`: the `a ∈ K` such that `W₀ a` is in the closure of the image of the
evaluation at the Gauss pair. -/
noncomputable def numerators : Subring K :=
  (Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range).comap
    (B.W₀ : K →+* Ω)

/-- `K` is the fraction field of the numerators of `B`. -/
theorem isFractionRing_numerators : IsFractionRing B.numerators K := by
  have : FaithfulSMul B.numerators K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (R := B.numerators) (K := K) fun z => ?_
  obtain ⟨a, b, -, rfl, ha, hb⟩ := B.frac z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {B} in
/-- A transport `Q'` is within `|W₀ a - P₀ a|` of `Q` on the numerators: take the constant
`b = a`. -/
theorem IsTransportTo.absVal_sub_le {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    {h : IsAdmissibleAt U Q c} {Q' : K →ₐ[k] Ω} (hQ' : B.IsTransportTo h Q') {a : K}
    (ha : a ∈ B.numerators) : absVal (Q' a - Q a) ≤ absVal (B.W₀ a - B.P₀ a) := by
  have e := hQ' a ha (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C a))
  rw [awayEval_algebraMap, awayEval_algebraMap, evalAt_apply, evalAt_apply, eval₂_C,
    eval₂_C] at e
  exact e

/-- Every admissible `(Q, c)` has a transport of `W₀`. -/
theorem exists_isTransportTo {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c) :
    ∃ Q', B.IsTransportTo h Q' := by
  have hd := awayEval_lipschitz B.adm B.gauss h
  let f : B.numerators →+* Ω := hd.closureEval.comp
    ((B.W₀ : K →+* Ω).restrict B.numerators _ fun _ ha => ha)
  -- The constant `b = a` puts `f a` within `|W₀ a - P₀ a| < |a| = |Q a|` of `Q a`.
  have hfQ : ∀ (a : K) (ha : a ∈ B.numerators),
      absVal (f ⟨a, ha⟩ - Q a) ≤ absVal (B.W₀ a - B.P₀ a) := fun a ha => by
    have e := hd.absVal_closureEval_sub_le ⟨B.W₀ a, ha⟩
      (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C a))
    rw [awayEval_algebraMap, awayEval_algebraMap, evalAt_apply, evalAt_apply, eval₂_C,
      eval₂_C] at e
    exact e
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ⟨a, ha⟩ h0 => ?_
    by_contra hne
    have ha0 : a ≠ 0 := fun e => hne (Subtype.ext e)
    have h1 := (hfQ a ha).trans_lt (B.sg a ha0)
    rw [h0, zero_sub, Valuation.map_neg] at h1
    have h2 : absVal ((B.P₀ : K →+* Ω) a) = absVal ((Q : K →+* Ω) a) :=
      (B.adm.isPt a).trans (h.isPt a).symm
    exact lt_irrefl _ (h1.trans_eq h2)
  have := B.isFractionRing_numerators
  let F : K →+* Ω := IsFractionRing.lift hinj
  have hF : ∀ (a : K) (ha : a ∈ B.numerators), F a = hd.closureEval ⟨B.W₀ a, ha⟩ :=
    fun a ha => IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩
  -- The constants: `W₀ r = φ(r)` is in the image, and the extension sends it to `ψ(r) = r`.
  have hk : ∀ r : k, B.W₀ (algebraMap k K r) =
      awayEval U B.P₀ B.c₀ B.adm.ne_zero (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U)
        (C (algebraMap k K r))) := fun r => by
    rw [awayEval_algebraMap, evalAt_apply, eval₂_C, B.W₀.commutes]
    exact (B.P₀.commutes r).symm
  refine ⟨{ F with commutes' := fun r => ?_ }, fun a ha b => ?_⟩
  · have hr : algebraMap k K r ∈ B.numerators := by
      refine Subring.mem_comap.2 ?_
      change B.W₀ (algebraMap k K r) ∈ _
      rw [hk]
      exact AbsDominates.apply_mem _ _
    change F (algebraMap k K r) = _
    rw [hF _ hr]
    have e : (⟨B.W₀ (algebraMap k K r), hr⟩ : Arc.valuedClosureSubring absVal
        (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range) =
        ⟨_, AbsDominates.apply_mem _ (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U)
          (C (algebraMap k K r)))⟩ := Subtype.ext (hk r)
    rw [e, hd.closureEval_apply, awayEval_algebraMap, evalAt_apply, eval₂_C]
    exact Q.commutes r
  · change absVal (F a - _) ≤ _
    rw [hF a ha]
    exact hd.absVal_closureEval_sub_le ⟨B.W₀ a, ha⟩ b

/-- The transport is a transport. -/
theorem transport_spec {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c) :
    B.IsTransportTo h (B.transport h) :=
  B.isTransportTo_transport (B.exists_isTransportTo h)

/-- Two transports of `W₀` to `(Q, c)` agree: they agree on the numerators, whose fraction field
is `K`. -/
theorem transport_unique {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    {Q₁ Q₂ : K →ₐ[k] Ω} (h₁ : B.IsTransportTo h Q₁) (h₂ : B.IsTransportTo h Q₂) : Q₁ = Q₂ := by
  have := B.isFractionRing_numerators
  have hd := awayEval_lipschitz B.adm B.gauss h
  refine AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (nonZeroDivisors B.numerators)
    (RingHom.ext fun ⟨a, ha⟩ => ?_))
  show Q₁ a = Q₂ a
  rw [← hd.closureEval_eq_of_forall_le ⟨B.W₀ a, ha⟩ (h₁ a ha),
    hd.closureEval_eq_of_forall_le ⟨B.W₀ a, ha⟩ (h₂ a ha)]

/-- The transport of `W₀` to the Gauss pair `(P₀, c₀)` is `W₀`. -/
theorem transport_self : B.transport B.adm = B.W₀ :=
  B.transport_unique B.adm (B.transport_spec B.adm) fun _ _ _ => le_rfl

end TransportBase

end Singularity.Charts.Letter
