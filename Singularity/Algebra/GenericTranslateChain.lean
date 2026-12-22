/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericTranslatePrincipal
import Singularity.Frames.ChartDescentAxisChain
import Singularity.Scheme.IdealIntegralClosure

/-!
# Principality descends along the chain of axis translates

For Statement P (node SG0V10110G), item P7, on issue #1432. Let `z` be an F-finite Noetherian local subring of a field `L` of characteristic `p`, kept by flows `ψ_0, …, ψ_{d-1}` in one variable, and let `J` be an ideal of `z` invariant under every `ψ_i`. If `J` is principal in the generic translate of `z`, then `J` is principal. This runs the principal descent of Lemma 4.11(b) of Volume 10 of the handbook one axis at a time, along the chain of one-axis translates of `z`. With it comes the reduction step of the control of a family at a generic translate (Theorem 7.8(3)(i) there): an ideal `J` of a local domain with `J ≤ (g)` and `g` integral over `J` is `(g)`.

## Main results

* `Singularity.Algebra.IsFlowInvariant.map g hg hI : IsFlowInvariant Θ' (I.map g)` for a ring map `g` that carries the flow `Θ` to the flow `Θ'`.
* `Singularity.Algebra.eq_span_of_isIntegralOverIdeal hJ hg : J = span {g}` in a local domain, for `J ≤ (g)` with `g` integral over `J`.
* `Singularity.Charts.ValuedField.axisFlow_inclusion`: the one-axis flow commutes with the inclusion of subrings.
* `Singularity.Charts.ValuedField.isPrincipal_of_axisTranslate`: principality descends along one axis.
* `Singularity.Charts.ValuedField.isPrincipal_of_isPrincipal_map_axisChain`: principality descends along the chain.
* `Singularity.Charts.ValuedField.isPrincipal_of_genericTranslate_axes`: principality descends from the generic translate.

## The proof

The extension of an invariant ideal along a map of flows is invariant: the elements whose coefficients all lie in the extension form an ideal, since the coefficients of a product are sums of products of coefficients, and it contains the image of `I`. So `J` extends to an invariant ideal at every step of the chain, and the principal descent of `Singularity.Algebra.IsFlowInvariant.isPrincipal_of_isPrincipal_map` applies at each step, since each step is the localization at the generic translate prime, and Noetherian and F-finite pass along the chain. For the reduction step, if `g ∉ J`, every element of `J ≤ (g)` is `g c` with `c` a non-unit, so `J^i ≤ g^i 𝔪`, and an equation of integral dependence of `g` over `J` reads `g^N (1 + c) = 0` with `c ∈ 𝔪`, so `1 + c = 0` since `g ≠ 0`, which is absurd.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries IsLocalRing

universe u

namespace Singularity.Algebra

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {Θ : R →+* PowerSeries R}
  {Θ' : S →+* PowerSeries S}

/-- **Invariant ideals extend along a map of flows.** If `g : R → S` carries the flow `Θ` to the
flow `Θ'`, the extension of a `Θ`-invariant ideal is `Θ'`-invariant. -/
theorem IsFlowInvariant.map (g : R →+* S) (hg : ∀ f, Θ' (g f) = PowerSeries.map g (Θ f))
    {I : Ideal R} (hI : IsFlowInvariant Θ I) : IsFlowInvariant Θ' (I.map g) := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => ∀ n, coeff n (Θ' f) ∈ I.map g) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, ha, rfl⟩ n
    rw [hg, coeff_map]
    exact Ideal.mem_map_of_mem g (hI a ha n)
  · intro n
    rw [map_zero, map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy n
    rw [map_add, map_add]
    exact add_mem (hx n) (hy n)
  · intro c x _ hx n
    rw [smul_eq_mul, map_mul, coeff_mul]
    exact sum_mem fun q _ => Ideal.mul_mem_left _ _ (hx q.2)

end Map

/-- **An ideal with a principal integral closure is principal.** In a local domain, an ideal `J`
with `J ≤ (g)` and `g` integral over `J` is `(g)`. -/
theorem eq_span_of_isIntegralOverIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    {J : Ideal R} {g : R} (hJ : J ≤ Ideal.span {g}) (hg : IsIntegralOverIdeal J g) :
    J = Ideal.span {g} := by
  refine le_antisymm hJ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  by_contra hgJ
  have hg0 : g ≠ 0 := fun h => hgJ (h ▸ J.zero_mem)
  have hle : J ≤ Ideal.span {g} * maximalIdeal R := fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hJ hx)
    refine Ideal.mem_span_singleton_mul.2 ⟨c, (mem_maximalIdeal c).2 (mem_nonunits_iff.2
      fun hc => hgJ ?_), mul_comm g c⟩
    obtain ⟨u, rfl⟩ := hc
    have := J.mul_mem_left (↑u⁻¹ : R) hx
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  obtain ⟨N, -, a, ha, heq⟩ := hg
  have hpow : ∀ i, J ^ (i + 1) ≤ Ideal.span {g ^ (i + 1)} * maximalIdeal R := fun i =>
    calc J ^ (i + 1) ≤ (Ideal.span {g} * maximalIdeal R) ^ (i + 1) := Ideal.pow_right_mono hle _
      _ = Ideal.span {g ^ (i + 1)} * maximalIdeal R ^ (i + 1) := by
        rw [mul_pow, Ideal.span_singleton_pow]
      _ ≤ Ideal.span {g ^ (i + 1)} * maximalIdeal R :=
        Ideal.mul_mono_right (Ideal.pow_le_self i.succ_ne_zero)
  choose c hcm hca using fun i => Ideal.mem_span_singleton_mul.1 (hpow i (ha (i + 1)))
  have hsum : ∑ i ∈ Finset.range N, a (i + 1) * g ^ (N - (i + 1)) =
      g ^ N * ∑ i ∈ Finset.range N, c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hca, mul_right_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.1 hi : i + 1 ≤ N)]
  have h1 : 1 + ∑ i ∈ Finset.range N, c i = 0 := by
    have : g ^ N * (1 + ∑ i ∈ Finset.range N, c i) = 0 := by rw [mul_add, mul_one, ← hsum, heq]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero N hg0)
  have hm := neg_mem (Ideal.sum_mem _ fun i _ => hcm i : ∑ i ∈ Finset.range N, c i ∈ _)
  rw [← eq_neg_of_add_eq_zero_left h1] at hm
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hm)

end Singularity.Algebra

namespace Singularity.Charts.ValuedField

open Singularity.Hartogs

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The one-axis flow on a subring `B ⊇ A` restricts to the one-axis flow on `A`. -/
theorem axisFlow_inclusion {ψ : L →ₐ[k] PowerSeries L} {A B : Subring L} (hAB : A ≤ B)
    (hψA : ∀ f ∈ A, ∀ n, coeff n (ψ f) ∈ A) (hψB : ∀ f ∈ B, ∀ n, coeff n (ψ f) ∈ B) (f : A) :
    axisFlow ψ hψB (Subring.inclusion hAB f) =
      PowerSeries.map (Subring.inclusion hAB) (axisFlow ψ hψA f) := by
  ext n
  rw [coeff_map]
  exact (coeff_axisFlow hψB _ n).trans (coeff_axisFlow hψA f n).symm

section OneAxis

variable {ψ : L →ₐ[k] PowerSeries L} {W : LocalSubring L}
  {hψW : ∀ f ∈ W.toSubring, ∀ n, coeff n (ψ f) ∈ W.toSubring}

/-- **Principality descends along one axis.** Let `W` be an F-finite Noetherian local subring of a
field of characteristic `p` and `ψ` a flow in one variable that keeps `W`. An ideal of `W`
invariant under `ψ` and principal in the one-axis translate of `W` is principal. -/
theorem isPrincipal_of_axisTranslate [IsNoetherianRing W.toSubring] {p : ℕ} [Fact p.Prime]
    [CharP W.toSubring p] (hF : IsFFinite W.toSubring p) (hψ0 : ∀ f, constantCoeff (ψ f) = f)
    {I : Ideal W.toSubring} (hI : Algebra.IsFlowInvariant (axisFlow ψ hψW) I)
    (h : (I.map (Subring.inclusion (le_axisTranslate (hψW := hψW)))).IsPrincipal) :
    I.IsPrincipal := by
  have hΘ : ∀ f, constantCoeff (axisFlow ψ hψW f) = f := fun f => Subtype.ext (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_axisFlow, coeff_zero_eq_constantCoeff_apply,
      hψ0])
  refine hI.isPrincipal_of_isPrincipal_map hF hΘ ?_
  set T := Algebra.translatePrime (axisFlow ψ hψW)
  set e := LocalSubring.ofPrimeEquiv W.toSubring T
  have he : (e.symm : (axisTranslate ψ W hψW).toSubring →+* Localization.AtPrime T).comp
      (Subring.inclusion le_axisTranslate) = algebraMap W.toSubring (Localization.AtPrime T) :=
    RingHom.ext fun a => e.symm.commutes a
  rw [← he, ← Ideal.map_map]
  exact h.map_ringHom _

end OneAxis

variable {d : ℕ} {ψ : Fin d → (L →ₐ[k] PowerSeries L)} {z : LocalSubring L}
  (hψ0 : ∀ i f, constantCoeff (ψ i f) = f)
  (hz : ∀ i, ∀ f ∈ z.toSubring, ∀ n, coeff n (ψ i f) ∈ z.toSubring)

/-- **Invariant ideals extend along the chain.** An ideal of `z` invariant under every `ψ_i`
extends to an ideal of the chain along `l` invariant under every `ψ_i`. -/
theorem isFlowInvariant_map_axisChain {J : Ideal z.toSubring}
    (hJ : ∀ i, Algebra.IsFlowInvariant (axisFlow (ψ i) (hz i)) J) (l : List (Fin d)) (i : Fin d) :
    Algebra.IsFlowInvariant (axisFlow (ψ i) ((axisChain hψ0 hz l).2 i))
      (J.map (Subring.inclusion (le_axisChain hψ0 hz l))) :=
  (hJ i).map _ (axisFlow_inclusion _ (hz i) _)

/-- **Principality descends along the chain.** Let `z` be F-finite and Noetherian. An ideal of `z`
invariant under every `ψ_i` and principal in the chain along `l` is principal. -/
theorem isPrincipal_of_isPrincipal_map_axisChain [IsNoetherianRing z.toSubring] {p : ℕ}
    [Fact p.Prime] [CharP L p] (hF : IsFFinite z.toSubring p) {J : Ideal z.toSubring}
    (hJ : ∀ i, Algebra.IsFlowInvariant (axisFlow (ψ i) (hz i)) J) :
    ∀ l, (J.map (Subring.inclusion (le_axisChain hψ0 hz l))).IsPrincipal → J.IsPrincipal
  | [] => fun h => by
    have hf : Function.Bijective (Subring.inclusion (le_axisChain hψ0 hz [])) :=
      ⟨Subring.inclusion_injective _, fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩
    have h' := h.map_ringHom (RingEquiv.ofBijective _ hf).symm
    rw [Ideal.map_symm] at h'
    convert h'
    exact (Ideal.comap_map_of_bijective (hf := hf)).symm
  | i :: l => fun h => by
    obtain ⟨hN, hFl⟩ := isNoetherianRing_and_isFFinite_axisChain hψ0 hz hF l
    refine isPrincipal_of_isPrincipal_map_axisChain hF hJ l ?_
    refine isPrincipal_of_axisTranslate hFl (hψ0 i)
      (isFlowInvariant_map_axisChain hψ0 hz hJ l i) ?_
    have hc : (Subring.inclusion (le_axisTranslate (ψ := ψ i) (W := (axisChain hψ0 hz l).1)
        (hψW := (axisChain hψ0 hz l).2 i))).comp (Subring.inclusion (le_axisChain hψ0 hz l)) =
        Subring.inclusion (le_axisChain hψ0 hz (i :: l)) := RingHom.ext fun _ => rfl
    rw [Ideal.map_map, hc]
    exact h

include hψ0 in
/-- **Principality descends from the generic translate along the axes** (Lemma 4.11(b) of
Volume 10 of the handbook, one axis at a time). Let `z` be an F-finite Noetherian local subring of
a field of characteristic `p`, kept by flows `ψ_i` in one variable, and let `φ` be a flow whose
coefficients are the nested coefficients of the `ψ_i`. An ideal of `z` invariant under every `ψ_i`
and principal in the generic `φ`-translate of `z` is principal. -/
theorem isPrincipal_of_genericTranslate_axes (φ : L →ₐ[k] MvPowerSeries (Fin d) L)
    (hfac : ∀ f e, MvPowerSeries.coeff e (φ f) = nestCoeff ψ e f)
    (hφz : PreservesSubring φ z.toSubring) [IsNoetherianRing z.toSubring] {p : ℕ} [Fact p.Prime]
    [CharP L p] (hF : IsFFinite z.toSubring p) {J : Ideal z.toSubring}
    (hJ : ∀ i, Algebra.IsFlowInvariant (axisFlow (ψ i) (hz i)) J)
    (h : (J.map (Subring.inclusion
      (le_genericTranslate (φ := φ) (z := z) (hφ := hφz)))).IsPrincipal) :
    J.IsPrincipal := by
  have key : ∀ W : LocalSubring L, (axisChain hψ0 hz (List.finRange d)).1 = W →
      ∀ hzW : z.toSubring ≤ W.toSubring, (J.map (Subring.inclusion hzW)).IsPrincipal →
        J.IsPrincipal := by
    rintro W rfl hzW
    exact isPrincipal_of_isPrincipal_map_axisChain hψ0 hz hF hJ _
  exact key _ (axisChain_finRange_eq hψ0 hz φ hfac hφz) le_genericTranslate h

end Singularity.Charts.ValuedField
