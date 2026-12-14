/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ConductorNormalLocus
import Singularity.Frames.NormalModel
import Singularity.Scheme.BlowupStalkChart
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.ReesValuations

/-!
# Theorem 6.2.8(2): no Rees valuation can be omitted

Let `X = Spec A` be affine, integral and Noetherian, `I` an ideal sheaf with nowhere dense support
and `ρ : Y ⟶ X` the normalized blowup along `I`, the composite of the blowup `b : B ⟶ X` and the
normalization `ν : Y ⟶ B`. Theorem 6.2.8(2) of Volume 10 says that no proper subset of the Rees
valuations detects integral closure over the powers of `I`. The book cites it from [HS, Chapter 10].
We prove it here from the charts of the blowup.

Fix a Rees point `η₀`. Take a chart `V_i` of `B` containing `ν(η₀)`, on which `I 𝒪_B` is generated
by `g = g_i ∈ I`, and let `W = ν⁻¹(V_i)`, an affine open set of `Y`. We find:

* an element `h` of `Γ(Y, W)` that is a unit at `η₀` and lies in the maximal ideal at every other
  Rees point in `W`, since `η₀` is not in the closure of the other Rees points;
* a nonzero element `d` of the conductor of `Γ(B, V_i) → Γ(Y, W)`, since the generic point of `B`
  is a normal point, so it is not in the support of the conductor (Lemma 12.2.1);
* an exponent `t` with `d ∉ (I 𝒪_{Y,η₀})^t`, by Krull's intersection theorem;
* an exponent `K` such that `𝔪_η^K ⊆ (I 𝒪_{Y,η})^t` at every Rees point `η`, as `𝒪_{Y,η}` is a
  discrete valuation ring and there are finitely many Rees points.

Then `d h^K` is the image of some `c ∈ Γ(B, V_i)`, and `g^N c` is the image of some `a ∈ I^N`. Let
`f = a g^K` and `n = N + t + K`. At `η₀` the image of `f` is `g^{N + K} d` times a unit, which is
not in `(g^n) = (I 𝒪_{Y,η₀})^n`. At a Rees point `η ≠ η₀` in `W` the image is `g^N (d h^K) g^K`, in
`I^N 𝔪^K I^K ⊆ I^n`. At a Rees point `η` outside `W`, in a chart `V_l`, the chart data give
`g = g_l u` with `u` not a unit at `ν(η)`, so the image is in `I^N I^K 𝔪^K ⊆ I^n` again. So `f`
passes the test at every Rees point other than `η₀`, but it is not integral over `I^n` by part (1).

## Main results

* `Singularity.reesValuationsMinimal`: Theorem 6.2.8(2), the statement `ReesValuationsMinimal`.
* `Singularity.IsNormalizedBlowup.reesValuations`: Theorem 6.2.8 in the form of the book, for
  `X = Spec A`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace IsLocalRing

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- In a discrete valuation ring a nonzero ideal contains a power of the maximal ideal: it is
`(ϖ^k) = 𝔪^k` for a uniformizer `ϖ`. -/
theorem exists_maximalIdeal_pow_le_of_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {L : Ideal R} (hL : L ≠ ⊥) : ∃ k : ℕ, maximalIdeal R ^ k ≤ L := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hL hϖ
  refine ⟨k, ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow, hk]

/-- Cancellation at the distinguished Rees point: if `x^{N + t + K}` divides `x^N (D H^K) x^K` in
a domain, with `x ≠ 0` and `H` a unit, then `x^t` divides `D`. -/
theorem pow_dvd_of_pow_add_dvd {R : Type*} [CommRing R] [IsDomain R] {x D H : R} (hx : x ≠ 0)
    (hH : IsUnit H) {N t K : ℕ} (h : x ^ (N + t + K) ∣ x ^ N * (D * H ^ K) * x ^ K) :
    x ^ t ∣ D := by
  have e1 : x ^ (N + t + K) = x ^ (N + K) * x ^ t := by ring
  have e2 : x ^ N * (D * H ^ K) * x ^ K = x ^ (N + K) * (D * H ^ K) := by ring
  rwa [e1, e2, mul_dvd_mul_iff_left (pow_ne_zero _ hx), (hH.pow K).dvd_mul_right] at h

/-- The image of a section of `I(U)^N` in the local ring at `η` lies in `(I 𝒪_{Y,η})^N`. -/
theorem stalkMap_germ_mem_pullbackIdealAt_pow (ρ : Y ⟶ X) (I : X.IdealSheafData)
    (U : X.affineOpens) {η : Y} (hη : ρ η ∈ U.1) {N : ℕ} {a : Γ(X, U)}
    (ha : a ∈ I.ideal U ^ N) :
    (ρ.stalkMap η).hom ((X.presheaf.germ U.1 (ρ η) hη).hom a) ∈ pullbackIdealAt ρ I η ^ N := by
  rw [pullbackIdealAt, ← Ideal.map_pow, stalkIdeal_eq_map_germ I U hη, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)

/-- On a chart `V_l` of `b` containing `ν(η)`, the image in `𝒪_{Y,η}` of a section `x` on `U` under
`ν ≫ b` is the image under `ν` of the germ at `ν(η)` of its pull back to `V_l`. -/
theorem BlowupChartData.stalkMap_comp_germ {B : Scheme.{u}} {b : B ⟶ X} {I : X.IdealSheafData}
    {U : X.affineOpens} (C : BlowupChartData b I U) (ν : Y ⟶ B) (l : C.ι) {η : Y}
    (hl : ν η ∈ (C.V l).1) (hU : (ν ≫ b) η ∈ U.1) (x : Γ(X, U)) :
    ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ U.1 ((ν ≫ b) η) hU).hom x) =
      (ν.stalkMap η).hom ((B.presheaf.germ (C.V l).1 (ν η) hl).hom
        ((b.appLE U (C.V l) (C.le_preimage l)).hom x)) := by
  rw [Scheme.Hom.stalkMap_comp]
  exact congrArg (ν.stalkMap η).hom (C.germ_appLE l hl hU x).symm

/-- **Theorem 6.2.8(2)** of Volume 10 (Rees; [HS, Chapter 10]): no proper subset of the Rees
valuations detects integral closure. For a Rees point `η₀` of the normalized blowup of an affine
integral Noetherian scheme along `I`, there are `n` and `f ∈ A` such that the image of `f` lies in
`(I 𝒪_{Y,η})^n` at every Rees point `η ≠ η₀`, but `f` is not integral over `I^n`. The proof is
explained in the module docstring. -/
theorem reesValuationsMinimal : ReesValuationsMinimal.{u} := by
  intro X Y _ _ _ ρ I hI hρ η₀ hη₀
  have : IsNoetherian X := {}
  have hfin := hρ.finite_setOf_isReesPoint
  have hρ' := hρ
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ'
  have := hb.locallyNoetherian
  have : IsIntegral B := hb.isIntegral hI
  have : IsIntegral Y := hν.isIntegral
  have := hν.isFinite
  obtain ⟨C⟩ := hb.nonempty_blowupChartData ⟨⊤, isAffineOpen_top X⟩
  obtain ⟨i, hi⟩ := C.cover (ν η₀) trivial
  have hW : IsAffineOpen (ν ⁻¹ᵁ (C.V i).1) := (C.V i).2.preimage ν
  -- The images of `g_l ∈ I` and of sections of `I^N` lie in `I 𝒪_{Y,η}` and its powers.
  have hmemN : ∀ (η : Y) {N : ℕ} {a : Γ(X, ⊤)}, a ∈ I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ N →
      ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom a) ∈
        pullbackIdealAt (ν ≫ b) I η ^ N := fun η _ _ ha =>
    stalkMap_germ_mem_pullbackIdealAt_pow (ν ≫ b) I ⟨⊤, isAffineOpen_top X⟩ trivial ha
  have hgJ : ∀ (η : Y) (l : C.ι),
      ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom (C.g l)) ∈
        pullbackIdealAt (ν ≫ b) I η := fun η l => by
    have h1 := hmemN η (N := 1) (a := C.g l) (by rw [pow_one]; exact C.g_mem l)
    rwa [pow_one] at h1
  -- The element `h`, a unit at `η₀` and not a unit at the other Rees points of `W`.
  set Z : Set Y := ⋃ η ∈ {η | IsReesPoint (ν ≫ b) I η} \ {η₀}, closure {η}
  have hZ : IsClosed Z :=
    (hfin.subset Set.sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure
  have hη₀Z : η₀ ∉ Z := fun h => by
    obtain ⟨η, ⟨hη, hne⟩, hc⟩ := Set.mem_iUnion₂.1 h
    exact hne (hη₀.2 η (specializes_iff_mem_closure.2 hc) hη.1)
  obtain ⟨h, hhle, hhη₀⟩ := hW.exists_basicOpen_le
    (V := ν ⁻¹ᵁ (C.V i).1 ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩) ⟨η₀, Opens.mem_inf.2 ⟨hi, hη₀Z⟩⟩ hi
  have hhunit : IsUnit ((Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η₀ hi).hom h) :=
    (Y.mem_basicOpen h η₀ hi).1 hhη₀
  have hhnon : ∀ η, IsReesPoint (ν ≫ b) I η → η ≠ η₀ → ∀ hηW : ν η ∈ (C.V i).1,
      (Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η hηW).hom h ∈ maximalIdeal (Y.presheaf.stalk η) := by
    intro η hη hne hηW
    refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
    exact (Opens.mem_inf.1 (hhle ((Y.mem_basicOpen h η hηW).2 hu))).2
      (Set.mem_iUnion₂.2 ⟨η, ⟨hη, hne⟩, subset_closure (Set.mem_singleton η)⟩)
  -- A nonzero element `d` of the conductor of `Γ(B, V_i) → Γ(Y, W)`.
  obtain ⟨d, hdmem, hd0⟩ : ∃ d ∈ (OneBlowup.conductorSheaf ν).ideal (C.V i), d ≠ 0 := by
    by_contra! hcon
    have hgen : genericPoint B ∈ (C.V i).1 :=
      ((genericPoint_spec B).mem_open_set_iff (C.V i).1.isOpen).2 ⟨ν η₀, trivial, hi⟩
    have hns : genericPoint B ∉ (OneBlowup.conductorSheaf ν).support := by
      rw [OneBlowup.mem_support_conductorSheaf_iff hν, not_not]
      exact ⟨inferInstanceAs (IsDomain B.functionField),
        inferInstanceAs (IsIntegrallyClosed B.functionField)⟩
    apply hns
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hgen, Scheme.mem_zeroLocus_iff]
    intro f hf
    rw [hcon f hf, Scheme.basicOpen_zero]
    simp
  have hcond : ∀ s : Γ(Y, ν ⁻¹ᵁ (C.V i).1), ∃ c : Γ(B, (C.V i).1),
      (ν.app (C.V i).1).hom c = (ν.app (C.V i).1).hom d * s := by
    let _ := (ν.app (C.V i).1).hom.toAlgebra
    have hd' : d ∈ OneBlowup.conductor Γ(B, (C.V i).1) Γ(Y, ν ⁻¹ᵁ (C.V i).1) := by
      have e := OneBlowup.ideal_conductorSheaf ν (C.V i)
      rw [e] at hdmem
      exact hdmem
    intro s
    obtain ⟨c, hc⟩ := OneBlowup.mem_conductor_iff.1 hd' s
    exact ⟨c, hc⟩
  have hd0' : (Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η₀ hi).hom ((ν.app (C.V i).1).hom d) ≠ 0 := by
    intro h0
    apply hd0
    apply hν.injective_app (C.V i).1
    rw [map_zero]
    apply germ_injective_of_isIntegral Y (U := ν ⁻¹ᵁ (C.V i).1) η₀ hi
    rw [map_zero]
    exact h0
  -- The exponent `t`, from Krull's intersection theorem at `η₀`.
  obtain ⟨_, _⟩ := hη₀.isDiscreteValuationRing hI hρ
  have hJ₀le := mem_support_iff_pullbackIdealAt_le.1 hη₀.1
  have hJ₀top : pullbackIdealAt (ν ≫ b) I η₀ ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at hJ₀le
    exact (maximalIdeal.isMaximal _).ne_top hJ₀le
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η₀ hi).hom
      ((ν.app (C.V i).1).hom d) ∉ pullbackIdealAt (ν ≫ b) I η₀ ^ t := by
    by_contra! hall
    apply hd0'
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hJ₀top, Submodule.mem_iInf]
    exact hall
  -- The exponent `K`, with `𝔪_η^K ⊆ (I 𝒪_{Y,η})^t` at every Rees point `η`.
  have hK : ∀ η : Y, ∃ k : ℕ, IsReesPoint (ν ≫ b) I η →
      maximalIdeal (Y.presheaf.stalk η) ^ k ≤ pullbackIdealAt (ν ≫ b) I η ^ t := by
    intro η
    by_cases hη : IsReesPoint (ν ≫ b) I η
    · obtain ⟨_, _⟩ := hη.isDiscreteValuationRing hI hρ
      obtain ⟨a, ha, he⟩ := hρ.isInvertibleInverseImage hI η
      have he' : pullbackIdealAt (ν ≫ b) I η = Ideal.span {a} := he
      obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_le_of_ne_bot
        (L := pullbackIdealAt (ν ≫ b) I η ^ t) (by
          rw [he', Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
          exact pow_ne_zero _ (nonZeroDivisors.ne_zero ha))
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hη⟩
  choose K₀ hK₀ using hK
  obtain ⟨K, hKle⟩ : ∃ K, ∀ η, IsReesPoint (ν ≫ b) I η → K₀ η ≤ K :=
    ⟨∑ η ∈ hfin.toFinset, K₀ η, fun η hη =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.2 hη)⟩
  -- The element `f = a g^K`.
  obtain ⟨c, hc⟩ := hcond (h ^ K)
  obtain ⟨N, a, ha, hac⟩ := C.exists_pow_mul_eq i c
  have e1 : ∀ (η : Y) (hηW : ν η ∈ (C.V i).1),
      ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom a) =
        ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom (C.g i)) ^ N *
          ((Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η hηW).hom ((ν.app (C.V i).1).hom d) *
            (Y.presheaf.germ (ν ⁻¹ᵁ (C.V i).1) η hηW).hom h ^ K) := by
    intro η hηW
    rw [C.stalkMap_comp_germ ν i hηW trivial a, C.stalkMap_comp_germ ν i hηW trivial (C.g i),
      ← hac]
    simp only [map_mul, map_pow]
    rw [ν.germ_stalkMap_apply (C.V i).1 η hηW c, hc]
    simp only [map_mul, map_pow]
  refine ⟨N + t + K, a * C.g i ^ K, fun η hη hne => ?_, fun hint => ?_⟩
  · have hm : maximalIdeal (Y.presheaf.stalk η) ^ K ≤ pullbackIdealAt (ν ≫ b) I η ^ t :=
      (Ideal.pow_le_pow_right (hKle η hη)).trans (hK₀ η hη)
    simp only [map_mul, map_pow]
    by_cases hηW : ν η ∈ (C.V i).1
    · refine (show pullbackIdealAt (ν ≫ b) I η ^ N * maximalIdeal (Y.presheaf.stalk η) ^ K *
          pullbackIdealAt (ν ≫ b) I η ^ K ≤ pullbackIdealAt (ν ≫ b) I η ^ (N + t + K) by
        rw [pow_add, pow_add]
        exact Ideal.mul_mono (Ideal.mul_mono le_rfl hm) le_rfl) ?_
      rw [e1 η hηW]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow (hgJ η i) N)
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hhnon η hη hne hηW) K)))
        (Ideal.pow_mem_pow (hgJ η i) K)
    · refine (show pullbackIdealAt (ν ≫ b) I η ^ N * (pullbackIdealAt (ν ≫ b) I η ^ K *
          maximalIdeal (Y.presheaf.stalk η) ^ K) ≤ pullbackIdealAt (ν ≫ b) I η ^ (N + t + K) by
        rw [pow_add, pow_add, mul_assoc]
        refine Ideal.mul_mono le_rfl ?_
        rw [mul_comm]
        exact Ideal.mul_mono hm le_rfl) ?_
      obtain ⟨l, hl⟩ := C.cover (ν η) trivial
      obtain ⟨u, hu, hule⟩ := C.overlap i l
      have hun : (ν.stalkMap η).hom ((B.presheaf.germ (C.V l).1 (ν η) hl).hom u) ∈
          maximalIdeal (Y.presheaf.stalk η) := by
        refine (IsLocalRing.mem_maximalIdeal _).2 fun hu' => ?_
        exact hηW (hule ((B.mem_basicOpen u (ν η) hl).2
          (isUnit_of_map_unit (ν.stalkMap η).hom _ hu')))
      have e2 : ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom (C.g i)) =
          ((ν ≫ b).stalkMap η).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η) trivial).hom (C.g l)) *
            (ν.stalkMap η).hom ((B.presheaf.germ (C.V l).1 (ν η) hl).hom u) := by
        rw [C.stalkMap_comp_germ ν l hl trivial (C.g i),
          C.stalkMap_comp_germ ν l hl trivial (C.g l), ← hu]
        simp only [map_mul]
      rw [e2, mul_pow]
      exact Ideal.mul_mem_mul (hmemN η ha)
        (Ideal.mul_mem_mul (Ideal.pow_mem_pow (hgJ η l) K) (Ideal.pow_mem_pow hun K))
  · have hmem := (hρ.isIntegralOverIdeal_ideal_pow_iff hI ⟨⊤, isAffineOpen_top X⟩ (N + t + K)
      (a * C.g i ^ K)).1 hint η₀ hη₀ trivial
    have hgen : pullbackIdealAt (ν ≫ b) I η₀ = Ideal.span
        {((ν ≫ b).stalkMap η₀).hom ((X.presheaf.germ ⊤ ((ν ≫ b) η₀) trivial).hom (C.g i))} := by
      have e : ((ν ≫ b).stalkMap η₀).hom.comp (X.presheaf.germ ⊤ ((ν ≫ b) η₀) trivial).hom =
          ((ν.stalkMap η₀).hom.comp (B.presheaf.germ (C.V i).1 (ν η₀) hi).hom).comp
            (b.appLE _ _ (C.le_preimage i)).hom :=
        RingHom.ext fun x => C.stalkMap_comp_germ ν i hi trivial x
      rw [pullbackIdealAt, stalkIdeal_eq_map_germ I ⟨⊤, isAffineOpen_top X⟩
        (show (ν ≫ b) η₀ ∈ (⊤ : X.Opens) from trivial), Ideal.map_map, e, ← Ideal.map_map,
        C.map_eq_span, Ideal.map_span, Set.image_singleton, RingHom.comp_apply,
        C.stalkMap_comp_germ ν i hi trivial (C.g i)]
    have hFg0 : ((ν ≫ b).stalkMap η₀).hom
        ((X.presheaf.germ ⊤ ((ν ≫ b) η₀) trivial).hom (C.g i)) ≠ 0 := by
      intro h0
      obtain ⟨a₀, ha₀, he₀⟩ := hρ.isInvertibleInverseImage hI η₀
      have he₀' : pullbackIdealAt (ν ≫ b) I η₀ = Ideal.span {a₀} := he₀
      rw [hgen, h0] at he₀'
      exact nonZeroDivisors.ne_zero ha₀
        (Ideal.span_singleton_eq_bot.1 (he₀'.symm.trans (Ideal.span_singleton_eq_bot.2 rfl)))
    simp only [map_mul, map_pow] at hmem
    rw [e1 η₀ hi, hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    refine ht ?_
    rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_dvd_of_pow_add_dvd hFg0 hhunit hmem

/-- **Theorem 6.2.8** of Volume 10 in the form of the book. Let `X = Spec A` be affine, integral
and Noetherian, `I` an ideal sheaf with nowhere dense support and `ρ : Y ⟶ X` the normalized blowup
along `I`. Then `I` has finitely many Rees points `η_1, …, η_s`, the points of its Rees valuations
`v_j` (`IsNormalizedBlowup.finite_setOf_isReesPoint`), and:

1. for `f ∈ A` and `n ≥ 0`, `f` is integral over `I^n` if and only if `v_j(f) ≥ n v_j(I)` for every
   `j`, that is the image of `f` in `𝒪_{Y,η_j}` lies in `(I 𝒪_{Y,η_j})^n`
   (`IsNormalizedBlowup.isIntegralOverIdeal_ideal_pow_iff` with `U = X`);
2. no proper subset `S` of the Rees points has the property in part 1: there are `n` and `f ∈ A`
   with `v_η(f) ≥ n v_η(I)` for every `η ∈ S` and `f` not integral over `I^n`. Take a Rees point
   `η₀` outside `S` and apply `reesValuationsMinimal` at `η₀`. -/
theorem IsNormalizedBlowup.reesValuations {ρ : Y ⟶ X} {I : X.IdealSheafData} [IsAffine X]
    [IsIntegral X] [IsLocallyNoetherian X] (hI : IsNowhereDense (I.support : Set X))
    (hρ : IsNormalizedBlowup ρ I) :
    {η | IsReesPoint ρ I η}.Finite ∧
    (∀ (n : ℕ) (f : Γ(X, ⊤)), IsIntegralOverIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ n) f ↔
      ∀ η : Y, IsReesPoint ρ I η →
        (ρ.stalkMap η).hom ((X.presheaf.germ ⊤ (ρ η) trivial).hom f) ∈
          pullbackIdealAt ρ I η ^ n) ∧
    ∀ S : Set Y, S ⊆ {η | IsReesPoint ρ I η} → S ≠ {η | IsReesPoint ρ I η} →
      ∃ (n : ℕ) (f : Γ(X, ⊤)), (∀ η ∈ S,
        (ρ.stalkMap η).hom ((X.presheaf.germ ⊤ (ρ η) trivial).hom f) ∈
          pullbackIdealAt ρ I η ^ n) ∧
        ¬IsIntegralOverIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ n) f := by
  have : IsNoetherian X := {}
  refine ⟨hρ.finite_setOf_isReesPoint, fun n f => ?_, fun S hS hne => ?_⟩
  · rw [hρ.isIntegralOverIdeal_ideal_pow_iff hI ⟨⊤, isAffineOpen_top X⟩ n f]
    exact forall_congr' fun η => forall_congr' fun _ => ⟨fun h => h trivial, fun h _ => h⟩
  · obtain ⟨η₀, hη₀, hη₀S⟩ : ∃ η₀, IsReesPoint ρ I η₀ ∧ η₀ ∉ S := by
      by_contra! h
      exact hne (Set.Subset.antisymm hS fun η hη => h η hη)
    obtain ⟨n, f, hf, hnot⟩ := reesValuationsMinimal X Y ρ I hI hρ η₀ hη₀
    exact ⟨n, f, fun η hη => hf η (hS hη) fun h => hη₀S (h ▸ hη), hnot⟩

end Singularity
