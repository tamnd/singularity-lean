/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8BlowupModelScale
import Singularity.Valuation.T8TraceIdealFactorial

/-!
# Lemma 12.7.6 for models

This file is a part of the Lean work on Target T8. It proves step B3 of the plan for the projective bridge `Singularity.T8KernelsQP.WeakPrincipalizationProjBridge` of box S5b of milestone S16 (#686).

Lemma 12.7.6 of Volume 9 of the handbook says this. Let `X` be a regular quasi-projective variety, and let `X' → X` be projective and birational, and an isomorphism outside a closed set `G` of codimension at least 2. Then `X'` is the blowup of an ideal `J ⊆ 𝒪_X` with `V(J) ⊆ G`. The proof writes `X'` as the blowup of a fractional ideal `J₀`, and twists `J₀` by an invertible sheaf. The local rings of `X` are factorial, so the twist makes `J₀` an ideal of `𝒪_X` that is the unit ideal outside `G`. A twist does not change the blowup.

In the language of models, the blowup of `U` along a finite set `T ⊆ K` is the model `extendModel U T`. The ideal `J` is the trace ideal sheaf of `T`: on a chart `C` of `U`, it is the trace ideal `T · (C : T)` of `T` over `C` (`Singularity.T8TraceIdeal.traceIdeal`), with a finite set of generators `traceGens C T ⊆ C`. Let the local ring `C_P` at the center of a valuation be factorial. Then `T` has a greatest common divisor `g` over `C_P`, and the trace ideal over `C_P` is the ideal that `T / g` generates (`Singularity.T8TraceIdealFactorial.exists_map_traceIdeal_eq_span`). So the ideal that `T` generates at the center is `g` times the ideal of `J`, and step B2 (`Singularity.T8BlowupModelScale`) shows that the blowups along `J` and along `T` have the same local rings. Where `T` is principal, the trace ideal is the unit ideal (`Singularity.T8TraceIdeal.traceIdeal_eq_top_of_isPrincipalIn`), so `V(J)` is in the non-principal locus `N` of `T`. The codimension hypothesis of the handbook is not necessary in this form, because the trace ideal is the unit ideal exactly where `T` is principal.

The local rings of a regular model are factorial by the theorem of Auslander and Buchsbaum [Mat, Theorem 20.3]. This theorem is not in Mathlib. The file states it as the proposition `RegularLocalUFD k K`, as the plan asks. The file `Singularity.Valuation.T8RegularLocalUFD` proves it (`Singularity.T8RegularLocalUFD.regularLocalUFD`), from `Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing`. That file imports this file, so this file keeps `RegularLocalUFD k K` as a hypothesis.

## Main definitions

* `traceGens C T`: a finite set of generators in `K` of the trace ideal of `T` over the chart `C`.
* `RegularLocalUFD k K`: each regular local ring of an affine model of `K/k` is factorial.

## Main results

* `mul_mem_spanAt_of_mem_span`: an element of an ideal of the local ring `C_P` at the center is in `spanAt` of each set that contains the generators.
* `exists_spanAt_eq_smul_of_span_eq`: the local step. Over a factorial `C_P`, the ideal of `T` at the center is `g` times the ideal of the generators of the trace ideal.
* `traceGens_spec`, `exists_ne_zero_traceGens`, `isIdealSheaf_traceGens`: the sets `traceGens C T` form an ideal sheaf on a model, and they are in the charts.
* `one_mem_spanAt_traceGens`: where `T` is principal at the center, `J` is the unit ideal. So `V(J) ⊆ N`.
* `isScaledAtCenters_traceGens`: over factorial local rings, `T` is `J` up to a nonzero factor at each center.
* `lemmaSix_model`: Lemma 12.7.6 for models, with factorial local rings as a hypothesis.
* `lemmaSix_model_of_regularLocalUFD`: the same for a regular model, from `RegularLocalUFD k K`.

## The statement of the plan

The plan states the result as "`blowupModel U J = W_U` and `V(J) ⊆ N`". Here `W_U` is the blowup `extendModel U T = blowupModel U (fun _ => T)`, and the equality is the equality of the local rings: `HasLocalRingsIn` in both directions. `V(J) ⊆ N` is the statement that `1` is in the ideal of `J` at each center where `T` is principal. The plan asks that the local rings of `U` are factorial. The main theorem `lemmaSix_model` has this hypothesis, and `lemmaSix_model_of_regularLocalUFD` gets it from `RegularLocalUFD` for a regular model. `Singularity.T8RegularLocalUFD.lemmaSix_model_of_isRegularModel` is the same result without the hypothesis `RegularLocalUFD`. The statement needed no other fix.

## References

* The handbook, Volume 9, Lemma 12.7.6 and Lemma 12.14.6.
* [Har77] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Math. 52, Springer, 1977, Chapter II, Lemma 7.9 and Theorem 7.17.
* [Mat] H. Matsumura, *Commutative ring theory*, Cambridge University Press, 1986, Theorem 20.3.
-/

open scoped Pointwise

universe u

namespace Singularity.T8LemmaSixModel

open T8Statements T8Models T8Reductions T8Compactness T8CompactnessIdeal T8Nagata
  T8BlowupModelScale T8TraceIdeal T8TraceIdealFactorial T8ModelGlue

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Ideals of the local ring at the center -/

section Local

variable {V : ValuationSubring K} {C : Subalgebra k K}

/-- If the fraction field of `C` is `K`, then the fraction field of each local ring `C_P` in `K` is `K`. -/
theorem isFractionRing_localSubalgebra [IsFractionRing C K] (P : PrimeSpectrum C) :
    IsFractionRing (localSubalgebra C P) K :=
  IsFractionRing.of_field _ K fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C) z
    exact ⟨⟨a, le_localSubalgebra C P a.2⟩, ⟨b, le_localSubalgebra C P b.2⟩, rfl⟩

/-- Let `x` be in the ideal of the local ring `C_P` at the center of `V` that a set `s` generates. Let `w ∈ K`, and let `w y` be in the ideal that `S` generates at the center for each `y ∈ s`. Then `w x` is in this ideal. -/
theorem mul_mem_spanAt_of_mem_span (h : ∀ c : C, (c : K) ∈ V) {S : Finset K} {w : K}
    {s : Set (localSubalgebra C (centerPoint V C h))} {x : localSubalgebra C (centerPoint V C h)}
    (hx : x ∈ Ideal.span s) (hs : ∀ y ∈ s, w * (y : K) ∈ spanAt V C S) :
    w * (x : K) ∈ spanAt V C S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => simpa using zero_mem_spanAt (V := V) (C := C) S
  | add y z _ _ hy hz =>
    rw [Subalgebra.coe_add, mul_add]
    exact add_mem_spanAt hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
    refine mul_mem_spanAt ?_ hy
    rw [centerLocalRing_eq V C h]
    exact a.2

/-- **The local step of Lemma 12.7.6.** Let `C ⊆ V` be a chart with fraction field `K`, and let the local ring `C_P` at the center of `V` be factorial. Let `T ⊆ K` be finite with a nonzero element, and let `G ⊆ C` be a finite set that generates the trace ideal of `T` over `C`. Then there is `g ≠ 0` such that the ideal that `T` generates at the center is `g` times the ideal that `G` generates.

Take for `g` a greatest common divisor of `T` over `C_P`. Then `t / g ∈ C_P` for `t ∈ T`, and the trace ideal over `C_P` is the ideal of the `t / g`. It is also the ideal that `G` generates, because the trace ideal commutes with localization. -/
theorem exists_spanAt_eq_smul_of_span_eq (h : ∀ c : C, (c : K) ∈ V) [IsFractionRing C K]
    [UniqueFactorizationMonoid (localSubalgebra C (centerPoint V C h))] {T G : Finset K}
    {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0) (hGC : ∀ x ∈ G, x ∈ C)
    (hG : Ideal.span {c : C | (c : K) ∈ G} = traceIdeal C.val.toRingHom T) :
    ∃ g : K, g ≠ 0 ∧ spanAt V C T = g • spanAt V C G := by
  have := isLocalization_localSubalgebra C (centerPoint V C h)
  have := isFractionRing_localSubalgebra (C := C) (centerPoint V C h)
  obtain ⟨g, hg0, hT, hmap⟩ := exists_map_traceIdeal_eq_span
    (B := localSubalgebra C (centerPoint V C h)) (centerPoint V C h).asIdeal.primeCompl
    C.val.toRingHom (RingHom.ext fun _ => rfl) ht₀ ht0
  rw [← hG, Ideal.map_span] at hmap
  have hgen : ∀ y ∈ algebraMap C (localSubalgebra C (centerPoint V C h)) ''
      {c : C | (c : K) ∈ G}, 1 * (y : K) ∈ spanAt V C G := by
    rintro _ ⟨c, hc, rfl⟩
    rw [one_mul]
    exact mem_spanAt_of_mem hc
  refine ⟨g, hg0, (spanAt_eq_smul_iff hg0).mpr ⟨fun t ht => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨y, hy⟩ := hT t ht
    have hymem : y ∈ Ideal.span {y : localSubalgebra C (centerPoint V C h) |
        algebraMap (localSubalgebra C (centerPoint V C h)) K y * g ∈ T} := by
      refine Ideal.subset_span ?_
      change algebraMap _ K y * g ∈ T
      rw [hy, div_mul_cancel₀ t hg0]
      exact ht
    rw [← hmap] at hymem
    have hy' := mul_mem_spanAt_of_mem_span h hymem hgen
    rw [one_mul] at hy'
    rw [inv_mul_eq_div, ← hy]
    exact hy'
  · have hc : (⟨j, hGC j hj⟩ : C) ∈ Ideal.span {c : C | (c : K) ∈ G} := Ideal.subset_span hj
    have hmem := Ideal.mem_map_of_mem (algebraMap C (localSubalgebra C (centerPoint V C h))) hc
    rw [Ideal.map_span, hmap] at hmem
    have hj' := mul_mem_spanAt_of_mem_span (w := g) h hmem fun y hy => by
      rw [mul_comm]
      exact mem_spanAt_of_mem hy
    exact hj'

/-- **The trace ideal is the unit ideal where `T` is principal.** Let `C ⊆ V`, and let `G ⊆ C` generate the trace ideal of `T` over `C`. If `T` is principal at the center of `V` on `C`, then `1` is in the ideal that `G` generates at the center. No factoriality is needed. -/
theorem one_mem_spanAt_of_span_eq (h : ∀ c : C, (c : K) ∈ V) {T G : Finset K}
    (hG : Ideal.span {c : C | (c : K) ∈ G} = traceIdeal C.val.toRingHom T)
    (hT : IsPrincipalAtCenter V C T) : (1 : K) ∈ spanAt V C G := by
  have := isLocalization_localSubalgebra C (centerPoint V C h)
  have hmap := map_traceIdeal_of_isLocalization (centerPoint V C h).asIdeal.primeCompl
    C.val.toRingHom (localSubalgebra C (centerPoint V C h)).val.toRingHom
    (RingHom.ext fun _ => rfl) Subtype.val_injective T
  have htop : traceIdeal (localSubalgebra C (centerPoint V C h)).val.toRingHom T = ⊤ := by
    refine traceIdeal_eq_top_of_isPrincipalIn _ ((isPrincipalIn_val_iff _ T).mpr ?_)
    obtain ⟨f, hf, hf0, hdiv⟩ := hT
    refine ⟨f, hf, hf0, fun t ht => ?_⟩
    have hmem := hdiv t ht
    rw [centerLocalRing_eq V C h] at hmem
    exact hmem
  have h1 : (1 : localSubalgebra C (centerPoint V C h)) ∈
      Ideal.span (algebraMap C (localSubalgebra C (centerPoint V C h)) ''
        {c : C | (c : K) ∈ G}) := by
    rw [← Ideal.map_span, hG, hmap, htop]
    exact Submodule.mem_top
  have hone := mul_mem_spanAt_of_mem_span (w := 1) h h1 fun y hy => by
    obtain ⟨c, hc, rfl⟩ := hy
    rw [one_mul]
    exact mem_spanAt_of_mem hc
  simpa using hone

end Local

/-! ### The generators of the trace ideal -/

section Generators

open Classical in
/-- Finitely many generators in `K` of the trace ideal of `T` over the chart `C`. If the trace ideal is not finitely generated, this is `{1}`. This case does not occur for an affine model, because an affine model is a Noetherian ring. -/
noncomputable def traceGens (C : Subalgebra k K) (T : Finset K) : Finset K :=
  if h : (traceIdeal C.val.toRingHom T).FG then h.choose.image fun c : C => (c : K) else {1}

/-- On an affine model `C`, the elements of `traceGens C T` are in `C`, and they generate the trace ideal of `T` over `C`. -/
theorem traceGens_spec {C : Subalgebra k K} (hC : IsAffineModel C) (T : Finset K) :
    (∀ x ∈ traceGens C T, x ∈ C) ∧
      Ideal.span {c : C | (c : K) ∈ traceGens C T} = traceIdeal C.val.toRingHom T := by
  have : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).mp hC.1
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hfg : (traceIdeal C.val.toRingHom T).FG := IsNoetherian.noetherian _
  classical
  rw [traceGens, dite_eq_left hfg]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    exact c.2
  · have hset : {c : C | (c : K) ∈ hfg.choose.image fun c : C => (c : K)} =
        (hfg.choose : Set C) := by
      ext c
      simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_coe]
      refine ⟨?_, fun hc => ⟨c, hc, rfl⟩⟩
      rintro ⟨c', hc', he⟩
      rwa [← Subtype.ext he]
    rw [hset]
    exact hfg.choose_spec

/-- On an affine model `C`, if `T` has a nonzero element, then `traceGens C T` has a nonzero element: the trace ideal is not zero. -/
theorem exists_ne_zero_traceGens {C : Subalgebra k K} (hC : IsAffineModel C) {T : Finset K}
    {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0) : ∃ x ∈ traceGens C T, x ≠ 0 := by
  have := hC.2
  obtain ⟨-, hspan⟩ := traceGens_spec hC T
  by_contra hcon
  push Not at hcon
  refine traceIdeal_ne_bot C.val.toRingHom
    (fun z => exists_fraction_of_isFractionRing (A := C) z) ht₀ ht0 ?_
  rw [← hspan, Ideal.span_eq_bot]
  intro c hc
  exact Subtype.ext (hcon _ hc)

/-- If two subalgebras are equal, then an element of the trace ideal over the first is an element of the trace ideal over the second, with the same value in `K`. -/
theorem exists_mem_traceIdeal_of_eq {L L' : Subalgebra k K} (hLL : L = L') {T : Finset K}
    {y : L} (hy : y ∈ traceIdeal L.val.toRingHom T) :
    ∃ y' : L', (y' : K) = y ∧ y' ∈ traceIdeal L'.val.toRingHom T := by
  subst hLL
  exact ⟨y, rfl, hy⟩

/-- **The trace ideal sheaf.** On a model `U`, the sets `traceGens C T` form an ideal sheaf, if `T` has a nonzero element. Let `V` contain two charts `C` and `C'`. Their local rings at the center of `V` are the same ring `L`. The trace ideal commutes with localization, so the trace ideal of `T` over `L` is generated by `traceGens C T` and also by `traceGens C' T`. -/
theorem isIdealSheaf_traceGens {U : Set (Subalgebra k K)} (hU : IsModel k U) {T : Finset K}
    {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0) : IsIdealSheaf U fun C => traceGens C T := by
  refine ⟨fun C hC => exists_ne_zero_traceGens (hU.2.2.1 C hC) ht₀ ht0, ?_⟩
  intro V C hC C' hC' h h' j hj
  obtain ⟨hGC, hG⟩ := traceGens_spec (hU.2.2.1 C hC) T
  obtain ⟨-, hG'⟩ := traceGens_spec (hU.2.2.1 C' hC') T
  have := isLocalization_localSubalgebra C' (centerPoint V C' h')
  have hLL : localSubalgebra C (centerPoint V C h) = localSubalgebra C' (centerPoint V C' h') := by
    apply SetLike.coe_injective
    rw [← centerLocalRing_eq V C h, ← centerLocalRing_eq V C' h']
    exact centerLocalRing_eq_of_isModel hU hC hC' h h'
  have hc : (⟨j, hGC j hj⟩ : C) ∈ traceIdeal C.val.toRingHom T := by
    rw [← hG]
    exact Ideal.subset_span hj
  have hy := map_traceIdeal_le C.val.toRingHom
    (localSubalgebra C (centerPoint V C h)).val.toRingHom
    (algebraMap C (localSubalgebra C (centerPoint V C h))) (RingHom.ext fun _ => rfl) T
    (Ideal.mem_map_of_mem _ hc)
  obtain ⟨y', hy'j, hy'⟩ := exists_mem_traceIdeal_of_eq hLL hy
  rw [← map_traceIdeal_of_isLocalization (centerPoint V C' h').asIdeal.primeCompl
    C'.val.toRingHom (localSubalgebra C' (centerPoint V C' h')).val.toRingHom
    (RingHom.ext fun _ => rfl) Subtype.val_injective T, ← hG', Ideal.map_span] at hy'
  have hmem := mul_mem_spanAt_of_mem_span (w := 1) h' hy' fun y hy => by
    obtain ⟨c, hc, rfl⟩ := hy
    rw [one_mul]
    exact mem_spanAt_of_mem hc
  rw [one_mul, hy'j] at hmem
  exact hmem

/-- **`V(J)` is in the non-principal locus.** Let `C ⊆ V` be an affine model. If `T` is principal at the center of `V` on `C`, then `1` is in the ideal that `traceGens C T` generates at the center: the trace ideal sheaf is the unit ideal there. -/
theorem one_mem_spanAt_traceGens {V : ValuationSubring K} {C : Subalgebra k K}
    (hC : IsAffineModel C) (h : ∀ c : C, (c : K) ∈ V) {T : Finset K}
    (hT : IsPrincipalAtCenter V C T) : (1 : K) ∈ spanAt V C (traceGens C T) :=
  one_mem_spanAt_of_span_eq h (traceGens_spec hC T).2 hT

end Generators

/-! ### Lemma 12.7.6 -/

section LemmaSix

/-- **Over factorial local rings, `T` is `J` up to a factor.** Let the charts of `U` be affine models, and let their local rings at the centers be factorial. Let `T ⊆ K` be finite with a nonzero element. Then the constant ideal sheaf `T` is the trace ideal sheaf `C ↦ traceGens C T` up to a nonzero factor at each center. -/
theorem isScaledAtCenters_traceGens {U : Set (Subalgebra k K)} (hU : ∀ C ∈ U, IsAffineModel C)
    {T : Finset K} {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0)
    (hUFD : ∀ V : ValuationSubring K, ∀ C ∈ U, ∀ h : (∀ c : C, (c : K) ∈ V),
      UniqueFactorizationMonoid (localSubalgebra C (centerPoint V C h))) :
    IsScaledAtCenters U (fun C => traceGens C T) fun _ => T := by
  intro V C hC h
  have := (hU C hC).2
  have := hUFD V C hC h
  obtain ⟨hGC, hG⟩ := traceGens_spec (hU C hC) T
  exact exists_spanAt_eq_smul_of_span_eq h ht₀ ht0 hGC hG

/-- **Lemma 12.7.6 for models (step B3).** Let `U` be a model whose local rings at the centers are factorial, and let `T ⊆ K` be finite with a nonzero element. Let `J` be the trace ideal sheaf `C ↦ traceGens C T` of `T` on `U`. Then:
1. `J` is an ideal sheaf on `U`, and `J C ⊆ C` for each chart `C`;
2. the blowup of `U` along `J` and the blowup `extendModel U T` of `U` along `T` have the same local rings;
3. `V(J)` is in the non-principal locus of `T`: where `T` is principal at the center of `V` on `C`, the ideal of `J` is the unit ideal. -/
theorem lemmaSix_model {U : Set (Subalgebra k K)} (hU : IsModel k U) {T : Finset K} {t₀ : K}
    (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0)
    (hUFD : ∀ V : ValuationSubring K, ∀ C ∈ U, ∀ h : (∀ c : C, (c : K) ∈ V),
      UniqueFactorizationMonoid (localSubalgebra C (centerPoint V C h))) :
    (IsIdealSheaf U (fun C => traceGens C T) ∧ ∀ C ∈ U, ∀ x ∈ traceGens C T, x ∈ C) ∧
      (HasLocalRingsIn (blowupModel U fun C => traceGens C T) (extendModel U T) ∧
        HasLocalRingsIn (extendModel U T) (blowupModel U fun C => traceGens C T)) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ U, (∀ c : C, (c : K) ∈ V) →
        IsPrincipalAtCenter V C T → (1 : K) ∈ spanAt V C (traceGens C T) := by
  have hJ := isIdealSheaf_traceGens hU ht₀ ht0
  refine ⟨⟨hJ, fun C hC => (traceGens_spec (hU.2.2.1 C hC) T).1⟩, ?_,
    fun V C hC h hT => one_mem_spanAt_traceGens (hU.2.2.1 C hC) h hT⟩
  rw [extendModel_eq_blowupModel]
  exact hasLocalRingsIn_blowupModel_and hJ.1 (fun _ _ => ⟨t₀, ht₀, ht0⟩)
    (isScaledAtCenters_traceGens hU.2.2.1 ht₀ ht0 hUFD)

variable (k K) in
/-- **The theorem of Auslander and Buchsbaum, for the charts of models.** For each affine model `A` of `K/k` and each prime `P` of `A`, if the local ring `A_P` is regular, then it is factorial [Mat, Theorem 20.3]. This is known mathematics, but it is not in Mathlib. `Singularity.T8RegularLocalUFD.regularLocalUFD` proves it (Volume 1, Section 1.3 of the handbook, node SG00000023). -/
def RegularLocalUFD : Prop :=
  ∀ A : Subalgebra k K, IsAffineModel A → ∀ P : PrimeSpectrum A,
    IsRegularLocalRing (Localization.AtPrime P.asIdeal) →
      UniqueFactorizationMonoid (Localization.AtPrime P.asIdeal)

/-- Under `RegularLocalUFD`, the local rings of a regular model at the centers are factorial. The local ring `C_P` in `K` is a localization of `C` at `P`, so it is isomorphic to `Localization.AtPrime P`. -/
theorem uniqueFactorizationMonoid_localSubalgebra (hR : RegularLocalUFD k K)
    {U : Set (Subalgebra k K)} (hU : IsModel k U) (hreg : IsRegularModel U)
    (V : ValuationSubring K) {C : Subalgebra k K} (hC : C ∈ U) (h : ∀ c : C, (c : K) ∈ V) :
    UniqueFactorizationMonoid (localSubalgebra C (centerPoint V C h)) := by
  have := isLocalization_localSubalgebra C (centerPoint V C h)
  exact (IsLocalization.algEquiv (centerPoint V C h).asIdeal.primeCompl
    (Localization.AtPrime (centerPoint V C h).asIdeal)
    (localSubalgebra C (centerPoint V C h))).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    (hR C (hU.2.2.1 C hC) _ (hreg C hC _))

/-- **Lemma 12.7.6 for regular models.** Under `RegularLocalUFD k K`, the conclusions of `lemmaSix_model` hold for each regular model `U` and each finite `T ⊆ K` with a nonzero element. -/
theorem lemmaSix_model_of_regularLocalUFD (hR : RegularLocalUFD k K)
    {U : Set (Subalgebra k K)} (hU : IsModel k U) (hreg : IsRegularModel U) {T : Finset K}
    {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0) :
    (IsIdealSheaf U (fun C => traceGens C T) ∧ ∀ C ∈ U, ∀ x ∈ traceGens C T, x ∈ C) ∧
      (HasLocalRingsIn (blowupModel U fun C => traceGens C T) (extendModel U T) ∧
        HasLocalRingsIn (extendModel U T) (blowupModel U fun C => traceGens C T)) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ U, (∀ c : C, (c : K) ∈ V) →
        IsPrincipalAtCenter V C T → (1 : K) ∈ spanAt V C (traceGens C T) :=
  lemmaSix_model hU ht₀ ht0 fun V _ hC h =>
    uniqueFactorizationMonoid_localSubalgebra hR hU hreg V hC h

end LemmaSix

end Singularity.T8LemmaSixModel
