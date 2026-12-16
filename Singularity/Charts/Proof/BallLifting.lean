/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ModelLarge
import Singularity.Charts.Proof.Configuration
import Singularity.Charts.Proof.Push
import Singularity.Monomialization.Chart.Transfer
import Singularity.Monomialization.Induction.Relative

/-!
# Ball lifting and the transport of conclusions

This file is item SC14 of the proof of Statement C (Volume 10, Section 21.3, #1435, comment 7606954102, part B1). In the descent, the conclusion `S'` of the push `X'` has variables `u''` that are Gauss over `K'(a)`, while a conclusion of `X` needs them Gauss over `K(a)(u)`. Ball lifting moves them there by an isometric automorphism `j` of `Ω` that fixes `K'(a)^h`, and the transport carries `S'` along `j` to a conclusion of `X'` with the new variables.

**Fixing the henselization.** An isometric automorphism `j` of `Ω` that fixes a subfield `M` fixes `M^h` (`Charts.apply_eq_of_mem_henselization`): for `x ∈ M^h` and `m ∈ M`, `|j x - x| ≤ max(|j (x - m)|, |m - x|) = |x - m|`, and `|x - m|` is as small as we like.

**Ball lifting.** Let `Ω` be large over `k`, `M ≤ M'` subfields with `trdeg_k M' ≤ ℵ₀`, and `u` a finite Gauss tuple over `M` with positive radii `c`. Then there is an isometric automorphism `j` of `Ω` that fixes `M^h` with `j(u)` a Gauss tuple of radii `c` over `M'` (`Charts.exists_isometric_gaussLift`). Largeness gives a Gauss tuple `u'''` of radii `c` over `M'`, which is also Gauss over `M`, and Proposition 20.4.3(c) (`Charts.IsLarge.exists_isIsometric_of_isGaussTuple`) gives `j` isometric, the identity on `M`, with `j(u) = u'''`.

**Transport.** Let `j` be an isometric automorphism of `Ω` that fixes `K`. It fixes `k ⊆ K`, so it restricts to an isometric `k`-isomorphism `σ : K(u) ≃ K(j u)` (`Charts.Configuration.Conclusion.fieldEquiv`). The conclusion `S` maps to `j S` (`Charts.Configuration.Conclusion.map`): the variables `j(u)` with the same radii, the chart `σ(C)` (`Monomialization.transferChart`, Proposition 13.1.10(b)), the flows `j g' j⁻¹` and `j θ j⁻¹`, and the extensions `σ ∘ α' ∘ σ⁻¹`. If `S` is a conclusion of a configuration `X`, `j` fixes `K(a)^h` and the class `G` is stable under conjugation by `j`, then `j S` is again a conclusion of `X` (`Charts.Configuration.Conclusion.IsConclusion.map`).

## Main results

* `Charts.apply_eq_of_mem_henselization`: an isometric automorphism that fixes `M` fixes `M^h`.
* `Charts.exists_isometric_gaussLift`: ball lifting.
* `Charts.Configuration.Conclusion.map`, `Charts.Configuration.Conclusion.IsConclusion.map`: the transport of a conclusion along an isometric automorphism that fixes `K(a)^h`.

## The choices

The plan states ball lifting with `M'` finitely generated. The proof uses only `trdeg_k M' ≤ ℵ₀`, positive radii and largeness, so these are the hypotheses. The transport asks that `X` is a configuration: the flows `g_t` of `X` map `K` into `K(a)^h`, which `j` fixes, so `j g'_t j⁻¹ = g_t` on `K`, and the elements of `Ψ` lie in `K`, so `j` fixes them. Without these two facts `j` may move `g_t(f)` and `ψ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Ball lifting -/

/-- An isometric automorphism `j` of `Ω` that fixes the subfield `M` fixes its henselization `M^h`: for `m ∈ M`, `|j x - x| ≤ max(|j (x - m)|, |m - x|) = |x - m|`. -/
theorem apply_eq_of_mem_henselization {M : IntermediateField k (HahnSeries ℝ κ)}
    {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hj : IsIsometric j) (hM : ∀ x ∈ M, j x = x)
    {x : HahnSeries ℝ κ} (hx : x ∈ henselization M) : j x = x := by
  have hlt : ∀ ε : ℝ≥0, 0 < ε → absVal (j x - x) < ε := by
    intro ε hε
    obtain ⟨m, hm, hxm⟩ := hx.2 ε hε
    have e : j x - x = j (x - m) + (m - x) := by
      rw [map_sub, hM m hm]
      ring
    rw [e]
    refine absVal.map_add_lt ?_ ?_
    · rw [hj]
      exact hxm
    · rw [← neg_sub, Valuation.map_neg]
      exact hxm
  by_contra h
  have h0 : absVal (j x - x) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact sub_ne_zero.2 h
  exact lt_irrefl _ (hlt _ (pos_iff_ne_zero.2 h0))

/-- **Ball lifting** (#1435, comment 7606954102, B1). Let `Ω` be large over `k`, `M ≤ M'` subfields of `Ω` with `trdeg_k M' ≤ ℵ₀`, and `u` a finite Gauss tuple of positive radii `c` over `M`. Then an isometric automorphism `j` of `Ω` that fixes `M^h` makes `j(u)` a Gauss tuple of radii `c` over `M'`. -/
theorem exists_isometric_gaussLift (hk : IsLarge k κ) {M M' : IntermediateField k (HahnSeries ℝ κ)}
    (hMM' : M ≤ M') (hM' : Algebra.trdeg k M' ≤ Cardinal.aleph0) {d : ℕ}
    {u : Fin d → HahnSeries ℝ κ} {c : Fin d → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hu : IsGaussTuple M u c) :
    ∃ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j ∧
      (∀ x ∈ henselization M, j x = x) ∧ IsGaussTuple M' (j ∘ u) c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨RingEquiv.refl _, fun _ => rfl, fun _ _ => rfl, ?_⟩
    have h := isGaussTuple_single M' (Fin.elim0 : Fin 0 → κ) algebraicIndependent_empty_type c hc
    convert h using 1
  · obtain ⟨u', hu'⟩ := (hk M' hM').2 d hd c hc
    obtain ⟨j, hj, hjM, hju⟩ := hk.exists_isIsometric_of_isGaussTuple
      ((Monomialization.trdeg_le_of_le hMM').trans hM') (σ := algebraMap M (HahnSeries ℝ κ))
      hu hc fun P => by
        rw [← MvPolynomial.aeval_def]
        exact hu'.mono hMM' P
    refine ⟨j, hj, fun x hx => apply_eq_of_mem_henselization hj (fun y hy => hjM ⟨y, hy⟩) hx, ?_⟩
    rw [show j ∘ u = u' from funext hju]
    exact hu'

/-! ### Transport along an automorphism -/

section Transport

/-- The ring automorphism `j` of `Ω` as a `k`-algebra automorphism, when it fixes a subfield `M`. -/
noncomputable def algEquivOfFixes (M : IntermediateField k (HahnSeries ℝ κ))
    (j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (hM : ∀ x ∈ M, j x = x) :
    HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ :=
  AlgEquiv.ofRingEquiv (f := j) fun c => hM _ (M.algebraMap_mem c)

theorem algEquivOfFixes_apply {M : IntermediateField k (HahnSeries ℝ κ)}
    {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hM : ∀ x ∈ M, j x = x) (x : HahnSeries ℝ κ) :
    algEquivOfFixes M j hM x = j x :=
  rfl

/-- A `k`-algebra automorphism `e` of `Ω` maps `L(x)` onto `e(L)(e x)`. -/
theorem map_adjoinTuple (e : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ)
    (L : IntermediateField k (HahnSeries ℝ κ)) {ι : Type*} (x : ι → HahnSeries ℝ κ) :
    (adjoinTuple L x).map (e : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) =
      adjoinTuple (L.map (e : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ)) fun i => e (x i) := by
  rw [adjoinTuple, adjoinTuple, IntermediateField.adjoin_map, Set.image_union,
    ← IntermediateField.coe_map, ← Set.range_comp]
  rfl

/-- A `k`-algebra automorphism that fixes `L` maps `L` onto itself. -/
theorem map_eq_self_of_fixes (e : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ)
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : ∀ x ∈ L, e x = x) :
    L.map (e : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) = L := by
  ext y
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [AlgEquiv.coe_toAlgHom, hL x hx]
    exact hx
  · intro hy
    exact ⟨y, hy, hL y hy⟩

/-- An isometric automorphism `j` of `Ω` that fixes `a` maps `H(C, a)` onto `H(C', a)` when it maps the ring of `C` onto the ring of `C'`. -/
theorem chartHensel_eq_image {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hj : IsIsometric j)
    {C C' : Chart k κ} (hC : (C'.ring : Set (HahnSeries ℝ κ)) = j '' C.ring) {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} (ha : ∀ i, j (a i) = a i) :
    chartHensel C' a = j '' chartHensel C a := by
  have hra : (j : HahnSeries ℝ κ →+* HahnSeries ℝ κ) '' Set.range a = Set.range a := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext ha)
  have e := map_hensClosure hj (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  rw [RingHom.map_closure, Set.image_union, hra] at e
  unfold chartHensel
  rw [hC]
  exact (congrArg SetLike.coe e).symm

/-- The conjugate `j g j⁻¹` of a generic flow `g` over `(L, a)` by an isometric automorphism `j` that fixes `a` and maps `L(a)` onto `L'(a)` is a generic flow over `(L', a)`, when `G` is stable under the conjugation. -/
theorem IsGenericFlow.conj {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {L L' : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hj : IsIsometric j)
    (hG : ∀ g, G g → G (j.symm.trans (g.trans j))) (ha : ∀ i, j (a i) = a i)
    (hL : j '' (adjoinTuple L a : Set (HahnSeries ℝ κ)) = adjoinTuple L' a)
    (h : IsGenericFlow G L a g) : IsGenericFlow G L' a (j.symm.trans (g.trans j)) := by
  have hH := image_henselization hj hL
  refine ⟨hG g h.1, fun i => ?_, ?_⟩
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, (RingEquiv.symm_apply_eq j).2 (ha i).symm,
      h.2.1 i, ha i]
  · rw [← hH, Set.image_image]
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    rw [← Set.image_image (f := g) (g := j), h.2.2]

/-- The conjugate `j g j⁻¹` of a flow `g` stable at `C` by an isometric automorphism `j` that fixes `a` is stable at `C'`, when `j` maps the ring of `C` onto the ring of `C'` and the monomial coordinates of `C` to those of `C'`. -/
theorem IsStableAt.conj {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hj : IsIsometric j) {C C' : Chart k κ}
    (hC : (C'.ring : Set (HahnSeries ℝ κ)) = j '' C.ring) (hz : ∀ i, ∃ i', C'.z i = j (C.z i'))
    (ha : ∀ i, j (a i) = a i)
    (h : IsStableAt C a g) : IsStableAt C' a (j.symm.trans (g.trans j)) := by
  rw [IsStableAt, chartHensel_eq_image hj hC ha]
  refine ⟨?_, fun i => ?_⟩
  · rw [Set.image_image]
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    rw [← Set.image_image (f := g) (g := j), h.1]
  · obtain ⟨i', hi'⟩ := hz i
    rw [hi', RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, ← map_div₀]
    exact ⟨_, h.2 i', rfl⟩

end Transport

namespace Configuration.Conclusion

variable {X : Configuration k κ}

/-- The field `K(u)` maps onto `K(j u)` under an automorphism `j` that fixes `K`. -/
theorem map_field (S : X.Conclusion) {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hK : ∀ x ∈ X.field, j x = x) :
    S.field.map (algEquivOfFixes X.field j hK : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) =
      adjoinTuple X.field fun b => j (S.u b) := by
  rw [field, map_adjoinTuple, map_eq_self_of_fixes _ hK]
  rfl

/-- The restriction `σ : K(u) ≃ K(j u)` of an automorphism `j` of `Ω` that fixes `K`. -/
noncomputable def fieldEquiv (S : X.Conclusion) (j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hK : ∀ x ∈ X.field, j x = x) :
    S.field ≃ₐ[k] adjoinTuple X.field fun b => j (S.u b) :=
  (S.field.equivMap (algEquivOfFixes X.field j hK : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ)).trans
    (IntermediateField.equivOfEq (S.map_field hK))

/-- The transport `j S` of a candidate conclusion `S` along an automorphism `j` of `Ω` that fixes `K`: the variables `j(u)` with the same radii, the chart `σ(C)`, the flows `j g' j⁻¹` and `j θ j⁻¹`, and the extensions `σ ∘ α' ∘ σ⁻¹`, for the restriction `σ : K(u) ≃ K(j u)` of `j`. -/
noncomputable def map (S : X.Conclusion) (j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hK : ∀ x ∈ X.field, j x = x) : X.Conclusion where
  d := S.d
  u b := j (S.u b)
  c := S.c
  ℓ := S.ℓ
  C := Monomialization.transferChart (S.fieldEquiv j hK) S.C
  g' t := j.symm.trans ((S.g' t).trans j)
  θ b := j.symm.trans ((S.θ b).trans j)
  α' l := (PowerSeries.map (S.fieldEquiv j hK).toAlgHom.toRingHom).comp
    ((S.α' l).comp (S.fieldEquiv j hK).symm.toAlgHom.toRingHom)

variable {S : X.Conclusion} {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {hK : ∀ x ∈ X.field, j x = x}

theorem map_u (b : Fin S.d) : (S.map j hK).u b = j (S.u b) :=
  rfl

theorem map_α'_apply (l : Fin X.m) (y : adjoinTuple X.field fun b => j (S.u b)) :
    (S.map j hK).α' l y = PowerSeries.map (S.fieldEquiv j hK).toAlgHom.toRingHom
      (S.α' l ((S.fieldEquiv j hK).symm y)) :=
  rfl

theorem coe_fieldEquiv (x : S.field) : ((S.fieldEquiv j hK x : _) : HahnSeries ℝ κ) = j x :=
  rfl

theorem coe_fieldEquiv_symm (y : adjoinTuple X.field fun b => j (S.u b)) :
    ((S.fieldEquiv j hK).symm y : HahnSeries ℝ κ) = j.symm y := by
  rw [RingEquiv.eq_symm_apply, ← coe_fieldEquiv (hK := hK), AlgEquiv.apply_symm_apply]

theorem fieldEquiv_ofAmbient {x : HahnSeries ℝ κ} (hx : x ∈ S.field) :
    S.fieldEquiv j hK (ofAmbient S.field x) = ofAmbient (S.map j hK).field (j x) := by
  rw [ofAmbient_of_mem hx, ofAmbient_of_mem (show j x ∈ (S.map j hK).field from
    (S.fieldEquiv j hK ⟨x, hx⟩).2)]
  rfl

theorem transferFun_fieldEquiv {x : HahnSeries ℝ κ} (hx : x ∈ S.field) :
    Monomialization.transferFun (S.fieldEquiv j hK) x = j x := by
  exact Monomialization.transferFun_val (S.fieldEquiv j hK) ⟨x, hx⟩

theorem isIsometricEquiv_fieldEquiv (hj : IsIsometric j) :
    Monomialization.IsIsometricEquiv (S.fieldEquiv j hK) :=
  fun x => hj x

theorem map_C_z (hC : IsRegularLocalChart S.field S.C) (i : Fin S.C.r) :
    (S.map j hK).C.z i = j (S.C.z i) :=
  transferFun_fieldEquiv (hC.model.localRing_subset (hC.z_mem i))

theorem apply_mem_map_ring_iff (hj : IsIsometric j) (hC : IsRegularLocalChart S.field S.C)
    {f : HahnSeries ℝ κ} (hf : f ∈ S.field) : j f ∈ (S.map j hK).C.ring ↔ f ∈ S.C.ring := by
  rw [← transferFun_fieldEquiv hf]
  exact Monomialization.transferFun_mem_ring_iff (isIsometricEquiv_fieldEquiv hj) hC hf

theorem coe_map_ring (hj : IsIsometric j) (hC : IsRegularLocalChart S.field S.C) :
    ((S.map j hK).C.ring : Set (HahnSeries ℝ κ)) = j '' S.C.ring := by
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf, rfl⟩ :=
      Monomialization.exists_of_mem_transferChart_ring (isIsometricEquiv_fieldEquiv hj) hC hy
    exact ⟨f, hf, (transferFun_fieldEquiv (hC.model.localRing_subset hf)).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact (apply_mem_map_ring_iff hj hC (hC.model.localRing_subset hf)).2 hf

theorem image_adjoinTuple_map_field (hK : ∀ x ∈ X.field, j x = x) {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} (ha : ∀ i, j (a i) = a i) :
    j '' (adjoinTuple S.field a : Set (HahnSeries ℝ κ)) = adjoinTuple (S.map j hK).field a := by
  have e := map_adjoinTuple (algEquivOfFixes X.field j hK) S.field a
  rw [S.map_field hK] at e
  calc j '' (adjoinTuple S.field a : Set (HahnSeries ℝ κ))
      = ((adjoinTuple S.field a).map (algEquivOfFixes X.field j hK :
          HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) : Set (HahnSeries ℝ κ)) :=
        rfl
    _ = _ := by
      rw [e]
      exact congrArg (fun x => ((adjoinTuple (S.map j hK).field x :
        IntermediateField k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ))) (funext ha)

theorem seriesCoeff_map (l : Fin X.m) (e : ℕ) {x : HahnSeries ℝ κ} (hx : x ∈ S.field) :
    seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e (j x) =
      j (seriesCoeff S.field (S.α' l) e x) := by
  simp only [seriesCoeff]
  rw [← fieldEquiv_ofAmbient hx, map_α'_apply, AlgEquiv.symm_apply_apply]
  rfl

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- An automorphism of `Ω` that fixes `K(a)^h` fixes `K`. -/
theorem apply_eq_of_mem_field (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    ∀ x ∈ X.field, j x = x :=
  fun x hx => hfix x (subset_henselization _ (le_adjoinTuple X.field X.a hx))

/-- An automorphism of `Ω` that fixes `K(a)^h` fixes `a`. -/
theorem apply_a_eq (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x)
    (i : Fin X.N) : j (X.a i) = X.a i :=
  hfix _ (subset_henselization _ (mem_adjoinTuple X.field X.a i))

/-- The variables `j(u)` of `j S` are Gauss of radii `c` over `K(a)`. -/
theorem map_gauss (hS : S.IsConclusion G) (hj : IsIsometric j)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    IsGaussTuple (adjoinTuple X.field X.a) (S.map j hK).u S.c := by
  refine IsGaussTuple.of_comp (E := adjoinTuple X.field X.a) (g := j.symm) hj.symm (fun f hf => ?_) ?_
  · rw [(RingEquiv.symm_apply_eq j).2 (hfix f (subset_henselization _ hf)).symm]
    exact hf
  · show IsGaussTuple _ (fun b => j.symm (j (S.u b))) S.c
    simpa only [RingEquiv.symm_apply_apply] using hS.gauss

/-- The chart of `j S` has monomial denominators over `A[j u]`. -/
theorem map_denominators {n : ℕ} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G)
    (hj : IsIsometric j) :
    HasMonomialDenominators (S.map j hK).C
      (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range (S.map j hK).u)) := by
  have hC := hS.chart.toIsRegularLocalChart
  have hR : (S.C.ring : Set (HahnSeries ℝ κ)) ⊆ S.field := hC.model.localRing_subset
  have hring := coe_map_ring (hK := hK) hj hC
  have hσ : Monomialization.IsIsometricEquiv (S.fieldEquiv j hK) := isIsometricEquiv_fieldEquiv hj
  obtain ⟨h1, h2⟩ := hS.denominators
  have hA : ∀ x ∈ (X.A : Set (HahnSeries ℝ κ)), algEquivOfFixes X.field j hK x = x :=
    fun x hx => hK x (hX.model.2.1 hx)
  have e := AlgHom.map_adjoin (algEquivOfFixes X.field j hK : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ)
    ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u)
  rw [Set.image_union, ← Set.range_comp, AlgEquiv.coe_toAlgHom, Set.image_congr hA,
    Set.image_id'] at e
  have eB : ((Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range (S.map j hK).u) :
      Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)) =
      j '' (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u)) :=
    (congrArg SetLike.coe e).symm
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eB]
    rintro _ ⟨b, hb, rfl⟩
    exact (apply_mem_map_ring_iff hj hC (hR (h1 hb))).2 (h1 hb)
  · rw [← SetLike.mem_coe, hring] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    obtain ⟨b, hb, hbm, hfb⟩ := h2 f₀ hf₀
    have hbL : b ∈ S.field := hR (h1 hb)
    refine ⟨j b, by rw [eB]; exact ⟨b, hb, rfl⟩, ?_, by rw [eB, ← map_mul]; exact ⟨_, hfb, rfl⟩⟩
    have hm := Monomialization.isMonomial_transferChart hσ hC hbm
    rwa [transferFun_fieldEquiv hbL] at hm

/-- The elements of `Ψ` are adapted monomials of the chart of `j S`. -/
theorem map_adapted_Ψ {n : ℕ} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G)
    (hj : IsIsometric j) : ∀ ψ ∈ X.Ψ, IsAdapted (S.map j hK).C ψ := by
  intro ψ hψ
  have hC := hS.chart.toIsRegularLocalChart
  have hψK := (hX.Ψ_mem ψ hψ).1
  have hψL : ψ ∈ S.field := le_adjoinTuple X.field S.u hψK
  have h := Monomialization.isAdapted_transferChart (isIsometricEquiv_fieldEquiv (hK := hK) hj) hC
    hψL (hS.adapted_Ψ ψ hψ)
  rwa [transferFun_fieldEquiv hψL, hK ψ hψK] at h

/-- The variables `j(u)` are adapted monomials of the chart of `j S`. -/
theorem map_adapted_u (hS : S.IsConclusion G) (hj : IsIsometric j) :
    ∀ b, IsAdapted (S.map j hK).C ((S.map j hK).u b) := by
  intro b
  have hC := hS.chart.toIsRegularLocalChart
  have h := Monomialization.isAdapted_transferChart (isIsometricEquiv_fieldEquiv (hK := hK) hj) hC
    (mem_adjoinTuple X.field S.u b) (hS.adapted_u b)
  rwa [transferFun_fieldEquiv (S := S) (mem_adjoinTuple X.field S.u b)] at h

theorem map_g' (t : Fin X.q) : (S.map j hK).g' t = j.symm.trans ((S.g' t).trans j) :=
  rfl

theorem map_θ (b : Fin (S.map j hK).d) : (S.map j hK).θ b = j.symm.trans ((S.θ b).trans j) :=
  rfl

/-- The flows `j g'_t j⁻¹` of `j S` are generic flows over `(K(j u), a)`. -/
theorem map_flow (hS : S.IsConclusion G) (hj : IsIsometric j)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x)
    (hG : ∀ g, G g → G (j.symm.trans (g.trans j))) :
    ∀ t, IsGenericFlow G (S.map j hK).field X.a ((S.map j hK).g' t) := by
  intro t
  rw [map_g']
  exact IsGenericFlow.conj hj hG (apply_a_eq hfix)
    (S.image_adjoinTuple_map_field hK (apply_a_eq hfix)) (hS.flow t)

/-- The flows of `j S` are stable at its chart. -/
theorem map_flow_stable (hS : S.IsConclusion G) (hj : IsIsometric j)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    ∀ t, IsStableAt (S.map j hK).C X.a ((S.map j hK).g' t) := by
  intro t
  have hC := hS.chart.toIsRegularLocalChart
  rw [map_g']
  exact IsStableAt.conj hj (coe_map_ring (hK := hK) hj hC) (fun i => ⟨i, map_C_z hC i⟩)
    (apply_a_eq hfix) (hS.flow_stable t)

/-- The torus flows `j θ_b j⁻¹` of `j S` are generic flows over `(K(j u), a)`. -/
theorem map_torus (hS : S.IsConclusion G) (hj : IsIsometric j)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x)
    (hG : ∀ g, G g → G (j.symm.trans (g.trans j))) :
    ∀ b, IsGenericFlow G (S.map j hK).field X.a ((S.map j hK).θ b) := by
  intro b
  rw [map_θ]
  exact IsGenericFlow.conj hj hG (apply_a_eq hfix)
    (S.image_adjoinTuple_map_field hK (apply_a_eq hfix)) (hS.torus b)

/-- The torus flows of `j S` are stable at its chart. -/
theorem map_torus_stable (hS : S.IsConclusion G) (hj : IsIsometric j)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    ∀ b, IsStableAt (S.map j hK).C X.a ((S.map j hK).θ b) := by
  intro b
  have hC := hS.chart.toIsRegularLocalChart
  rw [map_θ]
  exact IsStableAt.conj hj (coe_map_ring (hK := hK) hj hC) (fun i => ⟨i, map_C_z hC i⟩)
    (apply_a_eq hfix) (hS.torus_stable b)

/-- The flows `j g'_t j⁻¹` of `j S` extend the flows `g_t` of a configuration. -/
theorem map_flow_eq {n : ℕ} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    ∀ t, ∀ f ∈ X.field, (S.map j hK).g' t f = X.g t f := by
  intro t f hf
  change j (S.g' t (j.symm f)) = X.g t f
  rw [(RingEquiv.symm_apply_eq j).2 (hK f hf).symm, hS.flow_eq t f hf]
  refine hfix _ ?_
  rw [← (hX.flow t).2.2]
  exact ⟨f, subset_henselization _ (le_adjoinTuple X.field X.a hf), rfl⟩

/-- The flows of `j S` fix the variables `j(u)`. -/
theorem map_flow_fix (hS : S.IsConclusion G) :
    ∀ t b, (S.map j hK).g' t ((S.map j hK).u b) = (S.map j hK).u b := by
  intro t b
  change j (S.g' t (j.symm (j (S.u b)))) = j (S.u b)
  rw [RingEquiv.symm_apply_apply]
  exact congrArg j (hS.flow_fix t b)

/-- The torus flows `j θ_b j⁻¹` of `j S` are torus flows of `j(u)` over `K`. -/
theorem map_torus_isTorusFlow (hS : S.IsConclusion G)
    (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x) :
    ∀ b, IsTorusFlow X.field (S.map j hK).u b X.a ((S.map j hK).θ b) := by
  intro b
  obtain ⟨h1, ⟨l, hl⟩, h3⟩ := hS.torus_isTorusFlow b
  refine ⟨fun f hf => ?_, ⟨l, ?_⟩, fun i hi => ?_⟩
  · change j (S.θ b (j.symm f)) = f
    rw [(RingEquiv.symm_apply_eq j).2 (hK f hf).symm, h1 f hf, hK f hf]
  · change j (S.θ b (j.symm (j (S.u b)))) = j (S.u b) * (1 + X.a l)
    rw [RingEquiv.symm_apply_apply, hl, map_mul, map_add, map_one, apply_a_eq hfix l]
  · change j (S.θ b (j.symm (j (S.u i)))) = j (S.u i)
    rw [RingEquiv.symm_apply_apply]
    exact congrArg j (h3 i hi)

/-- The extensions of `j S` extend the formal flows of `X`. -/
theorem map_extension (hS : S.IsConclusion G) :
    ∀ l, ∀ f ∈ X.field, ∀ e, seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e f =
      seriesCoeff X.field (X.α l).toAlgHom e f := by
  intro l f hf e
  have h := seriesCoeff_map (S := S) (j := j) (hK := hK) l e (le_adjoinTuple X.field S.u hf)
  rw [hK f hf] at h
  rw [h, hS.extension l f hf e]
  exact hK _ (SetLike.coe_mem _)

/-- The extensions of `j S` fix the variables `j(u)`. -/
theorem map_extension_fix (hS : S.IsConclusion G) :
    ∀ l b, (S.map j hK).α' l (ofAmbient (S.map j hK).field ((S.map j hK).u b)) =
      PowerSeries.C (ofAmbient (S.map j hK).field ((S.map j hK).u b)) := by
  intro l b
  have h1 := fieldEquiv_ofAmbient (S := S) (j := j) (hK := hK) (mem_adjoinTuple X.field S.u b)
  have hx := ((S.fieldEquiv j hK).symm_apply_eq).2 h1.symm
  exact (congrArg (fun z => PowerSeries.map (S.fieldEquiv j hK).toAlgHom.toRingHom (S.α' l z)) hx).trans
    ((congrArg (PowerSeries.map (S.fieldEquiv j hK).toAlgHom.toRingHom) (hS.extension_fix l b)).trans
      ((PowerSeries.map_C _ _).trans (congrArg PowerSeries.C h1)))

/-- The rescaled extensions of `j S` map the ring of its chart into the ring of power series. -/
theorem map_integral (hS : S.IsConclusion G) (hj : IsIsometric j) :
    ∀ l, ∀ f ∈ (S.map j hK).C.ring, ∀ e, (S.map j hK).u ((S.map j hK).ℓ l) ^ e *
      seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e f ∈ (S.map j hK).C.ring := by
  intro l f hf e
  have hC := hS.chart.toIsRegularLocalChart
  have hR : (S.C.ring : Set (HahnSeries ℝ κ)) ⊆ S.field := hC.model.localRing_subset
  rw [← SetLike.mem_coe, coe_map_ring (hK := hK) hj hC] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  change j (S.u (S.ℓ l)) ^ e * seriesCoeff _ _ e (j f₀) ∈ _
  rw [seriesCoeff_map l e (hR hf₀), ← map_pow j, ← map_mul j]
  exact (apply_mem_map_ring_iff hj hC (mul_mem (pow_mem (mem_adjoinTuple X.field S.u _) e)
    (SetLike.coe_mem _))).2 (hS.integral l f₀ hf₀ e)

/-- The rescaled extensions of `j S` satisfy the integrality condition at the monomial coordinates. -/
theorem map_integral_z (hS : S.IsConclusion G) (hj : IsIsometric j) :
    ∀ l i e, (S.map j hK).u ((S.map j hK).ℓ l) ^ e *
      seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e ((S.map j hK).C.z i) /
        (S.map j hK).C.z i ∈ (S.map j hK).C.ring := by
  intro l i e
  have hC := hS.chart.toIsRegularLocalChart
  have hR : (S.C.ring : Set (HahnSeries ℝ κ)) ⊆ S.field := hC.model.localRing_subset
  rw [map_C_z hC i]
  change j (S.u (S.ℓ l)) ^ e * seriesCoeff _ _ e (j (S.C.z i)) / j (S.C.z i) ∈ _
  rw [seriesCoeff_map l e (hR (hC.z_mem i)), ← map_pow j, ← map_mul j, ← map_div₀]
  exact (apply_mem_map_ring_iff hj hC (div_mem (mul_mem (pow_mem (mem_adjoinTuple X.field S.u _)
    e) (SetLike.coe_mem _)) (hR (hC.z_mem i)))).2 (hS.integral_z l i e)

/-- The rescaled extensions of `j S` are visible. -/
theorem map_visible (hS : S.IsConclusion G) (hj : IsIsometric j) :
    ∀ l, (S.map j hK).c ((S.map j hK).ℓ l) < (X.α l).cap → ∃ e, 1 ≤ e ∧
      ((∃ f ∈ (S.map j hK).C.ring, absVal ((S.map j hK).u ((S.map j hK).ℓ l) ^ e *
        seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e f) = 1) ∨
      ∃ i, absVal ((S.map j hK).u ((S.map j hK).ℓ l) ^ e *
        seriesCoeff (S.map j hK).field ((S.map j hK).α' l) e ((S.map j hK).C.z i) /
          (S.map j hK).C.z i) = 1) := by
  intro l hcap
  have hC := hS.chart.toIsRegularLocalChart
  have hR : (S.C.ring : Set (HahnSeries ℝ κ)) ⊆ S.field := hC.model.localRing_subset
  obtain ⟨e, he, h⟩ := hS.visible l hcap
  refine ⟨e, he, ?_⟩
  rcases h with ⟨f, hf, h1⟩ | ⟨i, h1⟩
  · refine Or.inl ⟨j f, (apply_mem_map_ring_iff hj hC (hR hf)).2 hf, ?_⟩
    change absVal (j (S.u (S.ℓ l)) ^ e * seriesCoeff _ _ e (j f)) = 1
    rw [seriesCoeff_map l e (hR hf), ← map_pow j, ← map_mul j, hj]
    exact h1
  · refine Or.inr ⟨i, ?_⟩
    rw [map_C_z hC i]
    change absVal (j (S.u (S.ℓ l)) ^ e * seriesCoeff _ _ e (j (S.C.z i)) / j (S.C.z i)) = 1
    rw [seriesCoeff_map l e (hR (hC.z_mem i)), ← map_pow j, ← map_mul j, ← map_div₀, hj]
    exact h1

/-- **Transport of a conclusion** (#1435, comment 7606954102, B1). Let `S` be a conclusion of a configuration `X`, and `j` an isometric automorphism of `Ω` that fixes `K(a)^h`, such that the class `G` is stable under `g ↦ j g j⁻¹`. Then the transport `j S` is again a conclusion of `X`. -/
theorem IsConclusion.map {n : ℕ} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G)
    (hj : IsIsometric j) (hfix : ∀ x ∈ henselization (adjoinTuple X.field X.a), j x = x)
    (hG : ∀ g, G g → G (j.symm.trans (g.trans j))) :
    (S.map j hK).IsConclusion G := by
  exact
    { radius_pos := hS.radius_pos
      radius_lt_one := hS.radius_lt_one
      gauss := map_gauss hS hj hfix
      chart := Monomialization.isMonomialChart_transferChart (isIsometricEquiv_fieldEquiv hj)
        hS.chart
      denominators := map_denominators hX hS hj
      adapted_Ψ := map_adapted_Ψ hX hS hj
      adapted_u := map_adapted_u hS hj
      flow := map_flow hS hj hfix hG
      flow_eq := map_flow_eq hX hS hfix
      flow_fix := map_flow_fix hS
      flow_stable := map_flow_stable hS hj hfix
      torus := map_torus hS hj hfix hG
      torus_isTorusFlow := map_torus_isTorusFlow hS hfix
      torus_stable := map_torus_stable hS hj hfix
      extension := map_extension hS
      extension_fix := map_extension_fix hS
      cap := hS.cap
      radius := hS.radius
      integral := map_integral hS hj
      integral_z := map_integral_z hS hj
      visible := map_visible hS hj }

end Configuration.Conclusion

end Singularity.Charts
