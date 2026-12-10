/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.Quotient
import Singularity.Control.LogChartFace
import Singularity.Control.LogChartFlat

/-!
# The log chart of a stratum

Let `C = (Q, e)` be a log chart of a Noetherian local ring `R` that contains a field `𝕜` (the prime field `𝔽_p` or `ℚ`), `𝔭` a prime of `R`, `F = {a ∈ Q : e^a ∉ 𝔭}` its face and `I = I_{Q \ F}` the ideal of the stratum of `𝔭` (`LogChart.stratumIdeal`). The stratum ring `S = R / I` has a log chart of its own, with monoid `F` in the coordinates of its lattice (`Face.monoid F`) and monomials the images of the `e^a`, `a ∈ F` (`LogChart.stratumChart`). This is a step of the proof of Appendix A.3.2 (`KatoChartNear`) of Volume 10 of the handbook for schemes of finite type over a field: the regularity of `S` at the points of the open stratum follows from that of `𝕜[F]` (Kato [Kat94, (7.1)]).

* For a face `F` of `Q` and a ring `k`, `k[Q] / J_F ≅ k[F]`, where `J_F` is spanned by the monomials `t^a` with `a ∉ F` (`Face.algQuotEquiv`). The map `k[Q] → k[F]` sends `t^a` to `t^a` for `a ∈ F` and to `0` otherwise; it is a ring map because `a + b ∈ F` exactly when `a, b ∈ F`.
* `R` is flat over `𝕜[Q]` (`LogChart.flat_monoMap`) and `J_F R = I`, so `S = R ⊗ 𝕜[Q] / J_F` is flat over `𝕜[F]` (`LogChart.flat_stratumMap`).
* `S / I_F = R / I_Q` is regular, and `LogChart.ofFlat` gives the chart.
* A finitely generated monoid, in particular a toric monoid, has an interior element, the sum of its generators (`exists_isInteriorElement_of_fg`, `IsToricMonoid.exists_isInteriorElement`).

## Main definitions

* `Face.monoIdeal k Q F`: the ideal `J_F` of `k[Q]` spanned by the `t^a`, `a ∉ F`.
* `Face.algProj hF k`, `Face.algSect hF k`: the maps `k[Q] → k[F]` and `k[F] → k[Q]`.
* `Face.algQuotEquiv hF k`: `k[Q] / J_F ≅ k[F]`.
* `LogChart.stratumMap C 𝕜 𝔭`: the map `𝕜[F] → R / I`, `t^a ↦ e^a`.
* `LogChart.stratumChart C 𝕜 𝔭`: the log chart of `R / I` with monoid `F`.

## Main results

* `LogChart.flat_stratumMap`: `R / I` is flat over `𝕜[F]`.
* `LogChart.flatBoundaryIdeal_stratumMap`: the boundary ideal of `R / I` is the image of `I_Q`.
-/

namespace Singularity

universe u

open IsLocalRing AddMonoidAlgebra

variable {r : ℕ}

/-- **A finitely generated monoid has an interior element**: the sum `a₀` of a finite set of generators. Every element `b` is a sum of generators, and if each generator occurs at most `n` times, then `n a₀ - b ∈ Q`. -/
theorem exists_isInteriorElement_of_fg {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) :
    ∃ a, IsInteriorElement Q a := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.1 hQ
  have hsum : ∀ t ⊆ s, ∑ x ∈ t, x ∈ Q := fun t ht => by
    rw [← hs]
    exact sum_mem fun x hx => AddSubmonoid.subset_closure (ht hx)
  refine ⟨∑ x ∈ s, x, hsum s le_rfl, fun b hb => ?_⟩
  rw [← hs] at hb
  induction hb using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [one_smul, ← Finset.add_sum_erase s (fun y => y) hx, add_sub_cancel_left]
    exact hsum _ (Finset.erase_subset _ _)
  | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    convert add_mem hm hn using 1
    rw [add_smul]
    abel

/-- **A toric monoid has an interior element**, the sum of a finite set of generators. -/
theorem IsToricMonoid.exists_isInteriorElement {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : IsToricMonoid Q) : ∃ a, IsInteriorElement Q a :=
  exists_isInteriorElement_of_fg hQ.fg

namespace Face

variable {F Q : AddSubmonoid (Fin r → ℤ)}

/-- The coordinates in `ℤ^d` of an element of `F`, as an element of `Face.monoid F`. -/
noncomputable def coord {c : Fin r → ℤ} (hc : c ∈ F) : monoid F :=
  ⟨(exists_mem_monoid hc).choose, (exists_mem_monoid hc).choose_spec.1⟩

theorem emb_coord {c : Fin r → ℤ} (hc : c ∈ F) : emb F (coord hc : Fin (rank F) → ℤ) = c :=
  (exists_mem_monoid hc).choose_spec.2

theorem coord_emb (x : monoid F) : coord (mem_monoid.1 x.2) = x :=
  Subtype.ext (emb_injective F (emb_coord _))

theorem coord_add {c d : Fin r → ℤ} (hc : c ∈ F) (hd : d ∈ F) :
    coord (add_mem hc hd) = coord hc + coord hd :=
  Subtype.ext (emb_injective F (by
    rw [emb_coord, AddSubmonoid.coe_add, map_add, emb_coord, emb_coord]))

theorem coord_zero : coord (zero_mem F) = 0 :=
  Subtype.ext (emb_injective F (by rw [emb_coord, ZeroMemClass.coe_zero, map_zero]))

/-- The inclusion `F → Q` in the coordinates `Face.monoid F` of `F`. -/
noncomputable def inclHom (hF : IsFaceOf F Q) : monoid F →+ Q where
  toFun x := ⟨emb F x, hF.le (mem_monoid.1 x.2)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coe_inclHom (hF : IsFaceOf F Q) (x : monoid F) :
    ((inclHom hF x : Q) : Fin r → ℤ) = emb F x :=
  rfl

theorem inclHom_coord (hF : IsFaceOf F Q) {a : Q} (ha : (a : Fin r → ℤ) ∈ F) :
    inclHom hF (coord ha) = a :=
  Subtype.ext (emb_coord ha)

variable (k : Type*) [CommRing k]

/-- The ideal `J_F` of `k[Q]` spanned by the monomials `t^a` with `a ∉ F`. -/
noncomputable def monoIdeal (Q F : AddSubmonoid (Fin r → ℤ)) : Ideal (AddMonoidAlgebra k Q) :=
  Ideal.span (Set.range fun a : {a : Q // (a : Fin r → ℤ) ∉ F} => single (a : Q) (1 : k))

variable {k} (hF : IsFaceOf F Q)

open Classical in
/-- `t^a ↦ t^a` for `a ∈ F` and `t^a ↦ 0` otherwise, as a monoid map. -/
noncomputable def projMonoidHom : Multiplicative Q →* AddMonoidAlgebra k (monoid F) where
  toFun a := if h : ((a.toAdd : Q) : Fin r → ℤ) ∈ F then single (coord h) 1 else 0
  map_one' := by
    have h0 : ((Multiplicative.toAdd (1 : Multiplicative Q) : Q) : Fin r → ℤ) ∈ F := zero_mem F
    rw [dite_eq_left_of_eq_true (eq_true h0), one_def]
    congr 1
    exact Subtype.ext (emb_injective F (by rw [emb_coord, ZeroMemClass.coe_zero, map_zero]; rfl))
  map_mul' a b := by
    simp only [toAdd_mul, AddSubmonoid.coe_add]
    by_cases ha : ((a.toAdd : Q) : Fin r → ℤ) ∈ F
    · by_cases hb : ((b.toAdd : Q) : Fin r → ℤ) ∈ F
      · rw [dite_eq_left_of_eq_true (eq_true (add_mem ha hb)), dite_eq_left_of_eq_true (eq_true ha),
          dite_eq_left_of_eq_true (eq_true hb), single_mul_single, mul_one, ← coord_add ha hb]
      · rw [dite_eq_right_of_eq_false (eq_false fun h => hb (hF.mem_of_add_mem_right a.toAdd.2 b.toAdd.2 h)),
          dite_eq_right_of_eq_false (eq_false hb), mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false fun h => ha (hF.mem_of_add_mem _ a.toAdd.2 _ b.toAdd.2 h)),
        dite_eq_right_of_eq_false (eq_false ha), zero_mul]

/-- The ring map `k[Q] → k[F]`, `t^a ↦ t^a` for `a ∈ F` and `t^a ↦ 0` otherwise. -/
noncomputable def algProj : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k (monoid F) :=
  (AddMonoidAlgebra.lift k (AddMonoidAlgebra k (monoid F)) Q (projMonoidHom hF)).toRingHom

theorem algProj_single_of_mem {a : Q} (ha : (a : Fin r → ℤ) ∈ F) (c : k) :
    algProj hF (single a c) = single (coord ha) c := by
  simp only [algProj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_single, projMonoidHom,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [dite_eq_left_of_eq_true (eq_true ha), smul_single, smul_eq_mul, mul_one]

theorem algProj_single_of_not_mem {a : Q} (ha : (a : Fin r → ℤ) ∉ F) (c : k) :
    algProj hF (single a c) = 0 := by
  simp only [algProj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_single, projMonoidHom,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [dite_eq_right_of_eq_false (eq_false ha), smul_zero]

/-- The ring map `k[F] → k[Q]` induced by the inclusion `F ⊆ Q`. -/
noncomputable def algSect : AddMonoidAlgebra k (monoid F) →+* AddMonoidAlgebra k Q :=
  AddMonoidAlgebra.mapDomainRingHom k (inclHom hF)

theorem algSect_single (x : monoid F) (c : k) :
    algSect hF (single x c) = single (inclHom hF x) c := by
  simp [algSect, mapDomain_single]

theorem algProj_algSect (x : AddMonoidAlgebra k (monoid F)) : algProj hF (algSect hF x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x c =>
    rw [algSect_single, algProj_single_of_mem hF (mem_monoid.1 x.2)]
    congr 1
    exact coord_emb x

theorem sub_algSect_algProj_mem (x : AddMonoidAlgebra k Q) :
    x - algSect hF (algProj hF x) ∈ monoIdeal k Q F := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, sub_zero]; exact zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | single a c =>
    by_cases ha : (a : Fin r → ℤ) ∈ F
    · rw [algProj_single_of_mem hF ha, algSect_single, inclHom_coord hF ha, sub_self]
      exact zero_mem _
    · rw [algProj_single_of_not_mem hF ha, map_zero, sub_zero,
        show single a c = single 0 c * single a (1 : k) by
          rw [single_mul_single, zero_add, mul_one]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)

theorem monoIdeal_le_ker : monoIdeal k Q F ≤ RingHom.ker (algProj hF) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  exact algProj_single_of_not_mem hF ha 1

/-- **`k[Q] / J_F ≅ k[F]`** for a face `F` of `Q`, where `J_F` is spanned by the `t^a`, `a ∉ F`. -/
noncomputable def algQuotEquiv :
    (AddMonoidAlgebra k Q ⧸ monoIdeal k Q F) ≃+* AddMonoidAlgebra k (monoid F) :=
  RingEquiv.ofRingHom (Ideal.Quotient.lift _ (algProj hF) (monoIdeal_le_ker hF))
    ((Ideal.Quotient.mk _).comp (algSect hF))
    (RingHom.ext fun x => by
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      exact algProj_algSect hF x)
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => by
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      exact (Ideal.Quotient.eq.2 (sub_algSect_algProj_mem hF x)).symm))

theorem algQuotEquiv_symm_apply (x : AddMonoidAlgebra k (monoid F)) :
    (algQuotEquiv hF).symm x = Ideal.Quotient.mk _ (algSect hF x) :=
  rfl

end Face

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)
  (𝔭 : Ideal R) [𝔭.IsPrime]

/-- The ring `R / I_{Q \ F}` of the stratum of `𝔭` is a local ring. -/
instance isLocalRing_stratum : IsLocalRing (R ⧸ C.stratumIdeal 𝔭) :=
  have : Nontrivial (R ⧸ C.stratumIdeal 𝔭) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (C.stratumIdeal_le 𝔭))
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

theorem stratumIdeal_le_boundaryIdeal : C.stratumIdeal 𝔭 ≤ C.boundaryIdeal := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  refine Ideal.subset_span ⟨⟨a, fun h => ha ?_⟩, rfl⟩
  rw [h, ZeroMemClass.coe_zero]
  exact zero_mem _

theorem isToricMonoid_face :
    IsToricMonoid (Face.monoid (C.face 𝔭)) :=
  Face.isToricMonoid_monoid C.isToric (C.isFaceOf_face 𝔭)

variable (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]

/-- `J_F R = I_{Q \ F}`. -/
theorem map_monoIdeal_face :
    (Face.monoIdeal 𝕜 C.monoid (C.face 𝔭)).map (C.monoMap 𝕜) = C.stratumIdeal 𝔭 := by
  rw [Face.monoIdeal, Ideal.map_span, ← Set.range_comp]
  exact congrArg Ideal.span
    (congrArg Set.range (funext fun a => monoMap_single_one (C := C) 𝕜 _))

/-- The map `𝕜[F] → R / I_{Q \ F}`, `t^a ↦ e^a`. -/
noncomputable def stratumMap :
    AddMonoidAlgebra 𝕜 (Face.monoid (C.face 𝔭)) →+* R ⧸ C.stratumIdeal 𝔭 :=
  (Ideal.Quotient.mk _).comp ((C.monoMap 𝕜).comp (Face.algSect (C.isFaceOf_face 𝔭)))

theorem stratumMap_single_one (x : Face.monoid (C.face 𝔭)) :
    C.stratumMap 𝕜 𝔭 (single x 1) =
      Ideal.Quotient.mk _ (C.mono (Face.inclHom (C.isFaceOf_face 𝔭) x)) := by
  simp only [stratumMap, RingHom.coe_comp, Function.comp_apply, Face.algSect_single,
    monoMap_single_one]

/-- **`R / I_{Q \ F}` is flat over `𝕜[F]`**: it is `R ⊗ 𝕜[Q] / J_F`, with `R` flat over `𝕜[Q]` and `𝕜[Q] / J_F ≅ 𝕜[F]`. -/
theorem flat_stratumMap [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] : (C.stratumMap 𝕜 𝔭).Flat := by
  let A := AddMonoidAlgebra 𝕜 C.monoid
  let J := Face.monoIdeal 𝕜 C.monoid (C.face 𝔭)
  let _ : Algebra A R := (C.monoMap 𝕜).toAlgebra
  have : Module.Flat A R := RingHom.flat_algebraMap_iff.mp (C.flat_monoMap 𝕜)
  have : Module.Flat (A ⧸ J) (R ⧸ J.map (algebraMap A R)) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R J).toLinearEquiv
  have h1 : (algebraMap (A ⧸ J) (R ⧸ J.map (algebraMap A R))).Flat :=
    RingHom.flat_algebraMap_iff.mpr this
  have h2 : (Ideal.quotEquivOfEq (C.map_monoIdeal_face 𝕜 𝔭)).toRingHom.Flat :=
    RingHom.Flat.of_bijective (Ideal.quotEquivOfEq _).bijective
  have h3 : (Face.algQuotEquiv (k := 𝕜) (C.isFaceOf_face 𝔭)).symm.toRingHom.Flat :=
    RingHom.Flat.of_bijective (Face.algQuotEquiv _).symm.bijective
  have e : C.stratumMap 𝕜 𝔭 = (Ideal.quotEquivOfEq (C.map_monoIdeal_face 𝕜 𝔭)).toRingHom.comp
      ((algebraMap (A ⧸ J) (R ⧸ J.map (algebraMap A R))).comp
        (Face.algQuotEquiv (k := 𝕜) (C.isFaceOf_face 𝔭)).symm.toRingHom) := by
    refine RingHom.ext fun x => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, Face.algQuotEquiv_symm_apply, stratumMap]
    rfl
  rw [e]
  exact RingHom.Flat.comp (RingHom.Flat.comp h3 h1) h2

/-- The images of the `e^a`, `a ∈ F ∖ 0`, lie in the maximal ideal of `R / I_{Q \ F}`. -/
theorem stratumMap_single_mem_maximalIdeal (x : Face.monoid (C.face 𝔭)) (hx : x ≠ 0) :
    C.stratumMap 𝕜 𝔭 (single x 1) ∈ maximalIdeal (R ⧸ C.stratumIdeal 𝔭) := by
  rw [stratumMap_single_one, ← IsLocalRing.map_maximalIdeal_of_surjective _
    Ideal.Quotient.mk_surjective]
  refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 (C.not_isUnit _ fun h => hx ?_))
  exact Subtype.ext (Face.emb_injective _ (by
    rw [← Face.coe_inclHom (C.isFaceOf_face 𝔭), h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      map_zero]))

/-- The boundary ideal of `R / I_{Q \ F}` for the monoid `F` is the image of `I_Q`. -/
theorem flatBoundaryIdeal_stratumMap :
    flatBoundaryIdeal (C.stratumMap 𝕜 𝔭) = C.boundaryIdeal.map (Ideal.Quotient.mk _) := by
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    show C.stratumMap 𝕜 𝔭 (single x 1) ∈ _
    rw [stratumMap_single_one]
    refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨_, fun h => hx ?_⟩, rfl⟩)
    exact Subtype.ext (Face.emb_injective _ (by
      rw [← Face.coe_inclHom (C.isFaceOf_face 𝔭), h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
        map_zero]))
  · rw [boundaryIdeal, Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    show Ideal.Quotient.mk _ (C.mono a) ∈ _
    by_cases hF : (a : Fin C.rank → ℤ) ∈ C.face 𝔭
    · have hc : Face.coord hF ≠ 0 := fun h => ha (by
        rw [← Face.inclHom_coord (C.isFaceOf_face 𝔭) hF, h, map_zero])
      refine Ideal.subset_span ⟨⟨_, hc⟩, ?_⟩
      show C.stratumMap 𝕜 𝔭 (single (Face.coord hF) 1) = _
      rw [stratumMap_single_one, Face.inclHom_coord]
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 ((mono_mem_stratumIdeal_iff a).2 hF)]
      exact zero_mem _

/-- `(R / I_{Q \ F}) / I_F = R / I_Q` is a regular local ring. -/
theorem isRegularLocalRing_quotient_flatBoundaryIdeal_stratumMap [IsNoetherianRing R] :
    IsRegularLocalRing ((R ⧸ C.stratumIdeal 𝔭) ⧸ flatBoundaryIdeal (C.stratumMap 𝕜 𝔭)) := by
  have := C.isRegularLocalRing_quotient_boundaryIdeal
  have e := (DoubleQuot.quotQuotEquivQuotSup (C.stratumIdeal 𝔭) C.boundaryIdeal).trans
    (Ideal.quotEquivOfEq (sup_eq_right.2 (C.stratumIdeal_le_boundaryIdeal 𝔭)))
  rw [← flatBoundaryIdeal_stratumMap] at e
  exact IsRegularLocalRing.of_ringEquiv e.symm

/-- An interior element `a₀` of the face `F`, chosen by `IsToricMonoid.exists_isInteriorElement`. -/
noncomputable def stratumInterior : Face.monoid (C.face 𝔭) :=
  ⟨_, (C.isToricMonoid_face 𝔭).exists_isInteriorElement.choose_spec.1⟩

/-- The boundary ideal `(e^{a₀})` of the chart of the stratum. -/
noncomputable def stratumBoundary : Ideal (R ⧸ C.stratumIdeal 𝔭) :=
  Ideal.span {C.stratumMap 𝕜 𝔭 (single (C.stratumInterior 𝔭) 1)}

/-- **The log chart of a stratum.** For a log chart `C = (Q, e)` of a Noetherian local ring `R` that contains a field `𝕜` and a prime `𝔭` with face `F`, the ring `R / I_{Q \ F}` of the stratum of `𝔭` has the log chart with monoid `F` (in the coordinates of its lattice) and monomials the images of the `e^a`, `a ∈ F`. -/
noncomputable def stratumChart [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] :
    LogChart (R ⧸ C.stratumIdeal 𝔭) (C.stratumBoundary 𝕜 𝔭) :=
  ofFlat (ψ := C.stratumMap 𝕜 𝔭) (C.stratumMap_single_mem_maximalIdeal 𝕜 𝔭)
    (C.isToricMonoid_face 𝔭) (C.flat_stratumMap 𝕜 𝔭)
    (C.isRegularLocalRing_quotient_flatBoundaryIdeal_stratumMap 𝕜 𝔭) _
    ⟨_, (C.isToricMonoid_face 𝔭).exists_isInteriorElement.choose_spec, rfl⟩

theorem stratumChart_monoid [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] :
    (C.stratumChart 𝕜 𝔭).monoid = Face.monoid (C.face 𝔭) :=
  rfl

theorem stratumChart_mono [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R] (x : Face.monoid (C.face 𝔭)) :
    (C.stratumChart 𝕜 𝔭).mono x =
      Ideal.Quotient.mk _ (C.mono (Face.inclHom (C.isFaceOf_face 𝔭) x)) :=
  C.stratumMap_single_one 𝕜 𝔭 x

end LogChart

end Singularity
