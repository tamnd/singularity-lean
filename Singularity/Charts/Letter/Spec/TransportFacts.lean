/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Transport
import Singularity.Charts.Proof.CorankDrop

/-!
# Properties of the transport

Part D2b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435), third part. Let `B` be a transport base over `U` and let `T` be the transport of
`W₀` to an admissible `(Q, c)`. On a numerator `a` the value `T a` is within `|W₀ a - P₀ a|` of
`Q a`, and this is less than `|a|`, so `T` has the leading terms of `Q` on the numerators, hence on
their fractions, which make up `K`. In particular `T` is a point, and `U(T, c)` is a unit, since
each coefficient of `U` moves by less than `1`. Near admissible pairs have near transports, and an
isometric automorphism of `Ω` moves the transport along.

## Main results

* `Singularity.Charts.Letter.IsAdmissibleAt.comp`: an isometric automorphism keeps admissibility.
* `Singularity.Charts.Letter.TransportBase.sameGraded_transport`: the transport has the leading
  terms of `Q`.
* `Singularity.Charts.Letter.TransportBase.isAdmissible_transport`: `(T, c)` is admissible.
* `Singularity.Charts.Letter.TransportBase.transport_comp`: the transport to the image under `g`
  is the image of the transport.
* `Singularity.Charts.Letter.TransportBase.pointNear_transport`: near pairs give near transports,
  with the same `ϑ`.

## The choices

The nearness of the transports has no condition `ϑ < 1`: on a numerator `a` the three distances
`|T a - ψ(b)|`, `|ψ(b) - ψ'(b)|` and `|ψ'(b) - T' a|` are small for `b` close to `a`, and on a
fraction both transports keep the absolute value.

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

/-- An isometric automorphism `g` of `Ω` keeps admissibility: `(g ∘ Q, g ∘ c)` is admissible. -/
theorem IsAdmissibleAt.comp {U : MvPolynomial (Fin N) K} {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) (g : isometricAut k κ) :
    IsAdmissibleAt U (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i)) where
  isPt f := (g.2 (Q f)).trans (h.isPt f)
  abs_le i := (g.2 (c i)).trans_le (h.abs_le i)
  abs_eval := by
    have e : evalAt (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i)) U =
        (g : Ω ≃ₐ[k] Ω) (evalAt Q c U) :=
      (MvPolynomial.map_eval₂Hom (Q : K →+* Ω) c ((g : Ω ≃ₐ[k] Ω) : Ω →+* Ω) U).symm
    rw [e]
    exact (g.2 (evalAt Q c U)).trans h.abs_eval

private theorem awayEval_comp {U : MvPolynomial (Fin N) K} (g : isometricAut k κ)
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : evalAt Q c U ≠ 0)
    (h' : evalAt (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i)) U ≠ 0)
    (b : Localization.Away U) :
    awayEval U (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i)) h' b =
      (g : Ω ≃ₐ[k] Ω) (awayEval U Q c h b) := by
  obtain ⟨p, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers U) b
  have e : ∀ p, evalAt (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i)) p =
      (g : Ω ≃ₐ[k] Ω) (evalAt Q c p) := fun p =>
    (MvPolynomial.map_eval₂Hom (Q : K →+* Ω) c ((g : Ω ≃ₐ[k] Ω) : Ω →+* Ω) p).symm
  rw [awayEval_mk', awayEval_mk', map_div₀, map_pow, e, e]

namespace TransportBase

variable {U : MvPolynomial (Fin N) K} (B : TransportBase K U)

private theorem absVal_transport_sub_lt {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) {a : K} (ha : a ∈ B.numerators) (ha0 : a ≠ 0) :
    absVal (B.transport h a - Q a) < absVal (Q a) :=
  ((B.transport_spec h).absVal_sub_le ha).trans_lt
    ((B.sg a ha0).trans_eq ((B.adm.isPt a).trans (h.isPt a).symm))

/-- The transport has the leading terms of `Q`: first on the numerators, then on fractions. -/
theorem sameGraded_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c) :
    SameGraded Q (B.transport h) := by
  intro z hz
  obtain ⟨a, b, hb, rfl, ha, hb'⟩ := B.frac z
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hz (zero_div b)
  show absVal (B.transport h (a / b) - Q (a / b)) < absVal (Q (a / b))
  rw [map_div₀, map_div₀]
  exact Charts.absVal_div_sub_lt (B.absVal_transport_sub_lt h ha ha0)
    (B.absVal_transport_sub_lt h hb' hb)

/-- The transport is admissible with the same parameters: each coefficient of `U` moves by less
than `1`, so `U(T, c)` stays a unit. -/
theorem isAdmissible_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c) :
    IsAdmissibleAt U (B.transport h) c where
  isPt f := (HasSameLeadingTerms.absVal_eq (B.sameGraded_transport h) f).trans (h.isPt f)
  abs_le := h.abs_le
  abs_eval := by
    have hU : absVal (evalAt (B.transport h) c U - evalAt Q c U) < 1 := by
      rw [evalAt_apply, evalAt_apply, eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt _ one_ne_zero fun d hd => ?_
      rw [← sub_mul, map_mul]
      have hd0 : U.coeff d ≠ 0 := mem_support_iff.1 hd
      refine (mul_le_of_le_one_right zero_le ?_).trans_lt ?_
      · rw [map_prod]
        exact Finset.prod_le_one fun i _ => by
          rw [map_pow]
          exact pow_le_one₀ zero_le (h.abs_le i)
      · refine ((B.sameGraded_transport h _ hd0).trans_eq (h.isPt _)).trans_le ?_
        rw [← B.adm.abs_eval]
        exact absVal_coeff_le_evalAt B.adm.isPt B.gauss U d
    exact (Valuation.map_eq_of_sub_lt _ (hU.trans_eq h.abs_eval.symm)).trans h.abs_eval

/-- The transport to the image `(g ∘ Q, g ∘ c)` under an isometric automorphism `g` is the image
`g ∘ T` of the transport, for any proof `h'` of admissibility of the image. A coefficientwise
`κ`-automorphism is such a `g`; a plain `k`-automorphism of `Ω` need not be. -/
theorem transport_comp {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (g : isometricAut k κ)
    (h' : IsAdmissibleAt U (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q)
      (fun i => (g : Ω ≃ₐ[k] Ω) (c i))) :
    B.transport h' = ((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (B.transport h) :=
  B.transport_unique h' (B.transport_spec h') fun a ha b => by
    rw [AlgHom.comp_apply, awayEval_comp g h.ne_zero h'.ne_zero]
    show absVal ((g : Ω ≃ₐ[k] Ω) (B.transport h a) -
      (g : Ω ≃ₐ[k] Ω) (awayEval U Q c h.ne_zero b)) ≤ _
    rw [← map_sub]
    exact (g.2 (B.transport h a - awayEval U Q c h.ne_zero b)).trans_le
      (B.transport_spec h a ha b)

/-- Near admissible pairs have near transports, with the same `ϑ`. On a numerator `a`, take `b`
with `φ(b)` close to `W₀ a`; on a fraction, both transports keep the absolute value. -/
theorem pointNear_transport {Q Q' : K →ₐ[k] Ω} {c c' : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U Q' c') {ϑ : ℝ≥0} (hQ : PointNear K ϑ (Q : K →+* Ω) Q')
    (hc : ∀ i, absVal (c' i - c i) ≤ ϑ) :
    PointNear K ϑ (B.transport h : K →+* Ω) (B.transport h') := by
  have hT : ∀ x, absVal (B.transport h x) = absVal (x : Ω) := fun x =>
    (HasSameLeadingTerms.absVal_eq (B.sameGraded_transport h) x).trans (h.isPt x)
  have hT' : ∀ x, absVal (B.transport h' x) = absVal (x : Ω) := fun x =>
    (HasSameLeadingTerms.absVal_eq (B.sameGraded_transport h') x).trans (h'.isPt x)
  have hnum : ∀ a ∈ B.numerators,
      absVal (B.transport h' a - B.transport h a) ≤ ϑ * absVal (B.transport h a) := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    refine not_lt.1 fun hlt => ?_
    have hW : absVal (B.W₀ a) = absVal (B.transport h a) :=
      ((Valuation.map_eq_of_sub_lt _ (B.sg a ha0)).trans (B.adm.isPt a)).trans (hT a).symm
    have hε : 0 < min (absVal (B.transport h' a - B.transport h a)) (absVal (B.W₀ a)) :=
      lt_min (zero_le.trans_lt hlt) ((Valuation.pos_iff _).2 ((map_ne_zero B.W₀).2 ha0))
    have ha' : B.W₀ a ∈
        Polydisc.valuedClosure absVal ((awayEval U B.P₀ B.c₀ B.adm.ne_zero).range : Set Ω) := ha
    obtain ⟨y, hy, hxy⟩ := ha' _ hε
    obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
    have hφ : absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero b) = absVal (B.transport h a) := by
      rw [← hW]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap]
      exact hxy.trans_le (min_le_right _ _)
    have hD := hxy.trans_le (min_le_left _ _)
    have h1 := (B.transport_spec h a ha b).trans_lt hD
    have h2 := (B.transport_spec h' a ha b).trans_lt hD
    have hφD : ϑ * absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero b) <
        absVal (B.transport h' a - B.transport h a) := by
      rwa [hφ]
    have h3 := (awayEval_sub_le_of_pointNear B.adm B.gauss h h' hQ hc b).trans_lt hφD
    have e : B.transport h' a - B.transport h a =
        (B.transport h' a - awayEval U Q' c' h'.ne_zero b) +
          (awayEval U Q' c' h'.ne_zero b - awayEval U Q c h.ne_zero b) -
          (B.transport h a - awayEval U Q c h.ne_zero b) := by ring
    have := (Valuation.map_sub _ _ _).trans_lt
      (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt h2 h3)) h1)
    rw [← e] at this
    exact lt_irrefl _ this
  intro z
  obtain ⟨a, b, hb, rfl, ha, hb'⟩ := B.frac z
  show absVal (B.transport h' (a / b) - B.transport h (a / b)) ≤
    ϑ * absVal (B.transport h (a / b))
  rw [map_div₀, map_div₀]
  exact absVal_div_sub_div_le ((map_ne_zero _).2 hb) (hnum a ha) (hnum b hb')
    ((hT' b).trans (hT b).symm)

end TransportBase

end Singularity.Charts.Letter
