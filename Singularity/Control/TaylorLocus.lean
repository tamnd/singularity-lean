/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.IdealSheafGlue
import Singularity.Control.LogPBasisStalk
import Singularity.Control.LogRegular
import Singularity.Control.PBasisSpread
import Singularity.Control.Refinement
import Singularity.Control.TaylorSheaf
import Singularity.Control.TaylorCoeffDegree
import Singularity.Control.Transfer
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Scheme.StalkFiniteType

/-!
# The Taylor ideal on the log regular locus

This file proves Proposition 9.3.5(1) of Volume 10 of the handbook. Let `W` be a Noetherian normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf on `W` and `U` the log regular locus of `W` for `π`. For every ideal sheaf `J` there is an ideal sheaf `𝔗` on `U` whose stalk at every point `z ∈ U` is the Taylor coefficient ideal `Tc_{𝒪_{W,z}}(J)`, for every log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map.

The proof is the book's. Let `z ∈ U`, with a log chart `(Q, e)` and lifts `b` of an absolute `p`-basis of the residue field. The charts spread out (`KatoChartNear`): the `e^a` are sections on a neighbourhood `V₀` of `z`, and near `z` every boundary section of a local ring is a unit times some `e^a`. The `y_l` and `b_m` are germs of sections on an affine neighbourhood `W₁`, and the `e^a`, `y_l` and `b_m` form a `p`-basis of the local ring at `z` (Step 2 of Theorem 9.1.4, `LogChart.isLogPBasis_stalk`). The bijectivity of the relative Frobenius spreads to a basic open `W₂ = D(f)` of `W₁` (`TaylorData.exists_isPBasis_away`), so the ring `B = Γ(W, W₂)` has a Taylor map `τ_B` for these data. At a point `v` of `W₂` the germ map `B → 𝒪_{W,v}` satisfies the hypotheses of Lemma 9.3.6 in both directions: `π_v ⊆ √(e^a)` near `z`, and every `e'^(a')` of a log chart at `v` is a unit times the germ of some `e^a`. So `Tc_τ(J) = Tc_{τ_B}(J(W₂)) 𝒪_{W,v}`. These ideals glue to an ideal sheaf (`exists_stalkIdeal_eq`).

## Main results

* `TaylorData.taylorCoeffIdeal_map_le`: Lemma 9.3.6 for Taylor data on the source, `Tc_{R'}(φ(J) R') ⊆ φ(Tc_τ(J)) R'`.
* `TaylorData.map_taylorCoeffIdeal_le`: the reverse inclusion along a localization `B → R'` whose monomials divide those of a log chart of `R'` up to units.
* `exists_open_le_radical`: `π_z ⊆ √(s)` at a point spreads to a neighbourhood, on a locally Noetherian scheme.
* `exists_isAbsolutePBasis_lift`: the local rings of a scheme of finite type over an F-finite field have lifts of an absolute `p`-basis of the residue field.
* `exists_affineOpen_taylorCoeffIdeal`: the Taylor coefficient ideals near a log regular point come from one ideal of sections on an affine neighbourhood.
* `exists_taylorIdeal_of_forall_isLogRegularAt`: Proposition 9.3.5(1) for a scheme that is log regular everywhere.
* `exists_taylorIdeal_logRegularLocus`: Proposition 9.3.5(1), the Taylor ideal sheaf on the log regular locus.
* `exists_affineOpen_taylorCoeffIdealLE`, `exists_taylorIdealLE_of_forall_isLogRegularAt`, `exists_taylorIdealLE_logRegularLocus`: the same in degree at most `N`, for `Tc^{≤N}`. The comparisons of Lemma 9.3.6 keep the degree filtration, since the substitutions they use send every variable to a series without constant term.
* `taylorIdealSheaf_of_finiteType`: Proposition 9.3.5(1) with the extension of 9.3.5(2) for a Noetherian scheme of finite type over an F-finite field.
* `exists_isStepAt_of_finiteType`: Proposition 9.3.5(1) and (2), the step, for an integral normal Noetherian scheme of finite type over an F-finite field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section PBasis

/-- Let `W` be a scheme locally of finite type over an F-finite field `k` of characteristic `p`. The residue field of every local ring of `W` is finitely generated over `k`, so it is F-finite (Theorem 3.2.4(c)) and has a finite absolute `p`-basis, which lifts to the local ring. -/
theorem exists_isAbsolutePBasis_lift {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {W : Scheme.{u}} (h : W ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    (x : W) : ∃ (n : ℕ) (b : Fin n → W.presheaf.stalk x),
      ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m)) := by
  let φ : k →+* ResidueField (W.presheaf.stalk x) := (residue _).comp
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫ W.presheaf.germ ⊤ x trivial).hom
  have hφ : φ.EssFiniteType := (essFiniteType_stalk k h x).comp
    (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
  let := φ.toAlgebra
  have : Algebra.EssFiniteType k (ResidueField (W.presheaf.stalk x)) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hφ
  have : CharP (ResidueField (W.presheaf.stalk x)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hK : IsFFiniteField (ResidueField (W.presheaf.stalk x)) p :=
    isFFiniteField_of_essFiniteType hk
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hK
  have hB' := ((isAbsolutePBasis_iff_isPBasis p B).mpr hB).comp_equiv B.equivFin.symm
  refine ⟨B.card, fun m => (residue_surjective ((B.equivFin.symm m : B) :
    ResidueField (W.presheaf.stalk x))).choose, inferInstance, ?_⟩
  convert hB' using 1
  funext m
  exact (residue_surjective _).choose_spec

end PBasis

namespace TaylorData

variable {p : ℕ} {R' : Type u} [CommRing R'] [IsLocalRing R'] {P' : Ideal R'}
  {C' : LogChart R' P'} {s' : ℕ} {b' : Fin s' → R'}
  {τ' : R' →+* MvPowerSeries (Fin C'.rank ⊕ Fin C'.dim ⊕ Fin s') R'}

/-- Lemma 9.3.6 for Taylor data on the source, in degree at most `N`. Let `B` have the lifting property for the data `D` with Taylor map `τ`, and let `φ : B → R'` be a ring map to a Noetherian local ring with a log chart `C'` for `P'`, lifts `b'` and a log Taylor map `τ'`, such that `P' ⊆ √(φ(e^a) R')` for every `a`. Then `Tc^{≤N}_{R'}(φ(J) R') ⊆ φ(Tc^{≤N}_τ(J)) R'`. -/
theorem taylorCoeffIdealLE_map_le [Fact p.Prime] [IsNoetherianRing R']
    {B : Type u} [CommRing B] {D : TaylorData B} {τ : B →+* MvPowerSeries D.Vars B}
    (hL : D.HasLifting p) (hp : (p : B) = 0) (hτ : D.IsTaylorMap τ)
    (hτ' : IsLogTaylorMap C' b' τ') (φ : B →+* R')
    (hφ : ∀ a : D.monoid, P' ≤ (Ideal.span {φ (D.mono a)}).radical) (J : Ideal B) (N : ℕ) :
    taylorCoeffIdealLE τ' (J.map φ) N ≤ (taylorCoeffIdealLE τ J N).map φ := by
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_oneUnits_of_eq_unit_mul τ' hτ'.constantCoeff_eq
    (fun a => φ (D.mono a)) (by simp only [D.mono_zero, map_one])
    (fun a a' => by simp only [D.mono_add, map_mul]) fun a => by
      obtain ⟨v, c, hvc⟩ :=
        C'.exists_eq_unit_mul_mono (by rw [← map_natCast φ, hp, map_zero]) (hφ a)
      exact ⟨v, C'.mono c, C'.mono_mem c, hvc,
        ⟨monoUnit Sum.inl (c : Fin C'.rank → ℤ), monoUnit_mem_oneUnits _ _⟩, hτ'.map_mono_eq c⟩
  rw [Ideal.map, taylorCoeffIdealLE_eq_span_generators, Ideal.span_le]
  rintro _ ⟨_, ⟨f, hf, rfl⟩, d, hd, rfl⟩
  exact coeff_mem_map_taylorCoeffIdealLE hL hp hτ φ (τ'.comp φ)
    (fun x => hτ'.constantCoeff_eq _) W hW hW0 hWadd hf hd

/-- Lemma 9.3.6 for Taylor data on the source: `Tc_{R'}(φ(J) R') ⊆ φ(Tc_τ(J)) R'`, the union over `N` of `taylorCoeffIdealLE_map_le`. -/
theorem taylorCoeffIdeal_map_le [Fact p.Prime] [IsNoetherianRing R']
    {B : Type u} [CommRing B] {D : TaylorData B} {τ : B →+* MvPowerSeries D.Vars B}
    (hL : D.HasLifting p) (hp : (p : B) = 0) (hτ : D.IsTaylorMap τ)
    (hτ' : IsLogTaylorMap C' b' τ') (φ : B →+* R')
    (hφ : ∀ a : D.monoid, P' ≤ (Ideal.span {φ (D.mono a)}).radical) (J : Ideal B) :
    taylorCoeffIdeal τ' (J.map φ) ≤ (taylorCoeffIdeal τ J).map φ := by
  rw [← iSup_taylorCoeffIdealLE τ' (J.map φ), ← iSup_taylorCoeffIdealLE τ J, Ideal.map_iSup]
  exact iSup_mono (taylorCoeffIdealLE_map_le hL hp hτ hτ' φ hφ J)

/-- The reverse inclusion of Lemma 9.3.6 along a localization, in degree at most `N`. Let `B` have a Taylor map `τ` for the data `D` and let `R'` be a localization of `B` with a log chart `C'`, lifts `b'`, the lifting property and a log Taylor map `τ'`. If every `e'^(a')` is a unit times the image of some `e^a`, then `Tc^{≤N}_τ(J) R' ⊆ Tc^{≤N}_{R'}(J R')`. The map `τ` followed by `B → R'` on coefficients extends to `ψ : R' → R'[[X, Y, Z]]`, which sends every `e'^(a')` to `e'^(a')` times a multiplicative unit, so the coefficients of degree at most `N` of `ψ(f)` lie in `Tc^{≤N}_{R'}(J R')`. -/
theorem map_taylorCoeffIdealLE_le {B : Type u} [CommRing B] {D : TaylorData B}
    {τ : B →+* MvPowerSeries D.Vars B} (hτ : D.IsTaylorMap τ) [Algebra B R'] (S : Submonoid B)
    [IsLocalization S R'] (hL' : C'.HasLogLifting p b') (hp : (p : R') = 0)
    (hτ' : IsLogTaylorMap C' b' τ')
    (hm : ∀ a' : C'.monoid, ∃ (u : R'ˣ) (a : D.monoid),
      C'.mono a' = u * algebraMap B R' (D.mono a)) (J : Ideal B) (N : ℕ) :
    (taylorCoeffIdealLE τ J N).map (algebraMap B R') ≤
      taylorCoeffIdealLE τ' (J.map (algebraMap B R')) N := by
  have hunit : ∀ s : S, IsUnit ((MvPowerSeries.map (algebraMap B R')).comp τ s) := fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.comp_apply, constantCoeff_map,
      hτ.constantCoeff_eq]
    exact IsLocalization.map_units R' s
  let ψ : R' →+* MvPowerSeries D.Vars R' := IsLocalization.lift hunit
  have hψB : ∀ x, ψ (algebraMap B R' x) = MvPowerSeries.map (algebraMap B R') (τ x) := fun x =>
    IsLocalization.lift_eq hunit x
  have hψ : ∀ x, constantCoeff (ψ x) = x := by
    have : (constantCoeff (σ := D.Vars) (R := R')).comp ψ = RingHom.id R' :=
      IsLocalization.ringHom_ext S (RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingHom.id_apply, hψB, constantCoeff_map,
          hτ.constantCoeff_eq])
    exact fun x => RingHom.congr_fun this x
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_oneUnits_of_eq_unit_mul ψ hψ C'.mono C'.mono_zero
    C'.mono_add fun a' => by
      obtain ⟨u, a, hua⟩ := hm a'
      refine ⟨u, _, (mul_mem_nonZeroDivisors.mp (hua ▸ C'.mono_mem a')).2, hua,
        ⟨monoUnit Sum.inl (a : Fin D.rank → ℤ), monoUnit_mem_oneUnits _ _⟩, ?_⟩
      rw [hψB, hτ.map_mono, map_mul, map_C, map_monoUnit]
  refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨f, hf, d, hd, rfl⟩
  have h := coeff_mem_map_taylorCoeffIdealLE (D := C'.toTaylorData b') hL' hp hτ'.isTaylorMap
    (RingHom.id R') ψ hψ W hW hW0 hWadd (Ideal.mem_map_of_mem (algebraMap B R') hf) hd
  rw [Ideal.map_id, hψB, coeff_map] at h
  exact h

/-- The reverse inclusion of Lemma 9.3.6 along a localization, `Tc_τ(J) R' ⊆ Tc_{R'}(J R')`: the union over `N` of `map_taylorCoeffIdealLE_le`. -/
theorem map_taylorCoeffIdeal_le {B : Type u} [CommRing B] {D : TaylorData B}
    {τ : B →+* MvPowerSeries D.Vars B} (hτ : D.IsTaylorMap τ) [Algebra B R'] (S : Submonoid B)
    [IsLocalization S R'] (hL' : C'.HasLogLifting p b') (hp : (p : R') = 0)
    (hτ' : IsLogTaylorMap C' b' τ')
    (hm : ∀ a' : C'.monoid, ∃ (u : R'ˣ) (a : D.monoid),
      C'.mono a' = u * algebraMap B R' (D.mono a)) (J : Ideal B) :
    (taylorCoeffIdeal τ J).map (algebraMap B R') ≤
      taylorCoeffIdeal τ' (J.map (algebraMap B R')) := by
  rw [← iSup_taylorCoeffIdealLE τ' (J.map _), ← iSup_taylorCoeffIdealLE τ J, Ideal.map_iSup]
  exact iSup_mono (map_taylorCoeffIdealLE_le hτ S hL' hp hτ' hm J)

end TaylorData

/-- `√(m(a₀))` lies in `√(m(a))` for a multiplicative map `m` on a monoid `Q`, an interior element `a₀` and any `a ∈ Q`. -/
theorem radical_span_le_of_isInteriorElement {R : Type*} [CommRing R] {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} (m : Q → R) (h0 : m 0 = 1)
    (hadd : ∀ a b, m (a + b) = m a * m b) {a₀ : Fin r → ℤ} (h₀ : IsInteriorElement Q a₀)
    (a : Q) : (Ideal.span {m ⟨a₀, h₀.1⟩}).radical ≤ (Ideal.span {m a}).radical := by
  have hn : ∀ (n : ℕ) (b : Q), m (n • b) = m b ^ n := fun n b => by
    induction n with
    | zero => rw [zero_smul, pow_zero, h0]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
  obtain ⟨n, hna⟩ := h₀.2 a a.2
  refine ⟨n, Ideal.mem_span_singleton.mpr ⟨m ⟨_, hna⟩, ?_⟩⟩
  rw [← hn, ← hadd]
  exact congrArg m (Subtype.ext (by simp))

variable {W : Scheme.{u}}

/-- Let `W` be locally Noetherian, `s` a section on `U` and `z ∈ U` with `π_z ⊆ √(s)`. Then `π_v ⊆ √(s)` for every `v` in a neighbourhood of `z`. The ideal of `π` on an affine neighbourhood is finitely generated, and for each generator `g` an equation `g^N = s t` between germs at `z` holds on a neighbourhood of `z`. -/
theorem exists_open_le_radical [IsLocallyNoetherian W] (π : W.IdealSheafData) {U : W.Opens}
    (s : Γ(W, U)) {z : W} (hz : z ∈ U)
    (h : stalkIdeal π z ≤ (Ideal.span {(W.presheaf.germ U z hz).hom s}).radical) :
    ∃ O : W.Opens, z ∈ O ∧ ∃ hO : O ≤ U, ∀ (v : W) (hv : v ∈ O),
      stalkIdeal π v ≤ (Ideal.span {(W.presheaf.germ U v (hO hv)).hom s}).radical := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hz U.isOpen
  have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨G, hG⟩ : (π.ideal ⟨V, hV⟩).FG := IsNoetherian.noetherian _
  have hG' : Ideal.span (G : Set Γ(W, V)) = π.ideal ⟨V, hV⟩ := hG
  have hGI : ∀ g ∈ G, g ∈ π.ideal ⟨V, hV⟩ := fun g hg => hG' ▸ Ideal.subset_span hg
  have key : ∀ g ∈ π.ideal ⟨V, hV⟩, ∃ O : W.Opens, z ∈ O ∧ ∀ (v : W) (_ : v ∈ O)
      (hvV : v ∈ V) (hvU : v ∈ U), (W.presheaf.germ V v hvV).hom g ∈
        (Ideal.span {(W.presheaf.germ U v hvU).hom s}).radical := by
    intro g hg
    obtain ⟨N, hN⟩ := h (show (W.presheaf.germ V z hzV).hom g ∈ stalkIdeal π z by
      rw [stalkIdeal_eq_map_germ π ⟨V, hV⟩ hzV]
      exact Ideal.mem_map_of_mem _ hg)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hN
    obtain ⟨Uc, hzc, t, rfl⟩ := W.presheaf.exists_germ_eq c
    have hzUc : z ∈ U ⊓ Uc := ⟨hz, hzc⟩
    let r : Γ(W, U ⊓ Uc) := (W.presheaf.map (homOfLE inf_le_right).op).hom t *
      (W.presheaf.map (homOfLE inf_le_left).op).hom s
    have hr : ∀ v (hv : v ∈ U ⊓ Uc), (W.presheaf.germ (U ⊓ Uc) v hv).hom r =
        (W.presheaf.germ Uc v hv.2).hom t * (W.presheaf.germ U v hv.1).hom s := fun v hv => by
      rw [map_mul]
      congr 1
      · exact TopCat.Presheaf.germ_res_apply W.presheaf _ v hv t
      · exact TopCat.Presheaf.germ_res_apply W.presheaf _ v hv s
    have h1 : (W.presheaf.germ V z hzV).hom (g ^ N) = (W.presheaf.germ (U ⊓ Uc) z hzUc).hom r := by
      rw [hr, map_pow]
      exact hc.symm
    obtain ⟨O, hzO, iV, iU, he⟩ := W.presheaf.germ_eq z hzV hzUc (g ^ N) r h1
    refine ⟨O, hzO, fun v hv hvV hvU => ⟨N, Ideal.mem_span_singleton'.mpr
      ⟨(W.presheaf.germ Uc v (iU.le hv).2).hom t, ?_⟩⟩⟩
    calc (W.presheaf.germ Uc v (iU.le hv).2).hom t * (W.presheaf.germ U v hvU).hom s
        = (W.presheaf.germ (U ⊓ Uc) v (iU.le hv)).hom r := (hr v (iU.le hv)).symm
      _ = (W.presheaf.germ O v hv).hom ((W.presheaf.map iU.op).hom r) :=
        (TopCat.Presheaf.germ_res_apply W.presheaf iU v hv r).symm
      _ = (W.presheaf.germ O v hv).hom ((W.presheaf.map iV.op).hom (g ^ N)) := by rw [he]
      _ = (W.presheaf.germ V v hvV).hom (g ^ N) :=
        TopCat.Presheaf.germ_res_apply W.presheaf iV v hv _
      _ = (W.presheaf.germ V v hvV).hom g ^ N := map_pow _ _ _
  choose! O hzO hO using key
  let O' : W.Opens := ⟨(V : Set W) ∩ ⋂ g ∈ G, (O g : Set W),
    V.isOpen.inter (isOpen_biInter_finset fun g _ => (O g).isOpen)⟩
  have hmem : ∀ v, v ∈ O' → v ∈ V ∧ ∀ g ∈ G, v ∈ O g := fun v hv =>
    ⟨hv.1, fun g hg => Set.mem_iInter₂.mp hv.2 g hg⟩
  refine ⟨O', ⟨hzV, Set.mem_iInter₂.mpr fun g hg => hzO g (hGI g hg)⟩,
    fun v hv => hVU (hmem v hv).1, fun v hv => ?_⟩
  rw [stalkIdeal_eq_map_germ π ⟨V, hV⟩ (hmem v hv).1, ← hG', Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  exact hO g (hGI g hg) v ((hmem v hv).2 g hg) _ _

/-- `p = 0` in the rings of sections of a scheme over a field of characteristic `p`. -/
theorem natCast_eq_zero_sections {p : ℕ} (k : Type u) [Field k] [CharP k p]
    (f : W ⟶ Spec (.of k)) (U : W.Opens) : (p : Γ(W, U)) = 0 := by
  let φ : k →+* Γ(W, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.map (homOfLE le_top).op).hom
  rw [← map_natCast φ, CharP.cast_eq_zero, map_zero]

/-- The ring of sections on a nonempty open of a scheme over a field of characteristic `p` has characteristic `p`. -/
theorem charP_sections {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (f : W ⟶ Spec (.of k)) {U : W.Opens} {z : W} (hz : z ∈ U) : CharP Γ(W, U) p := by
  have : Nontrivial Γ(W, U) := (W.presheaf.germ U z hz).hom.domain_nontrivial
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_sections k f U)

/-- The ring of sections on an affine open of a scheme locally of finite type over an F-finite field `k` is F-finite: it is of finite type over `k` (Proposition 3.4.2). -/
theorem finite_frobeniusPushforward_sections {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {V : W.Opens} (hV : IsAffineOpen V) [CharP Γ(W, V) p] :
    Module.Finite Γ(W, V) (Algebra.FrobeniusPushforward Γ(W, V) p) := by
  have hΓ : (Scheme.ΓSpecIso (.of k)).inv.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ fun y =>
      ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩).essFiniteType
  let φ : k →+* Γ(W, V) := (f.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.EssFiniteType :=
    hΓ.comp (f.finiteType_appLE (isAffineOpen_top _) hV _).essFiniteType
  let := φ.toAlgebra
  have : Algebra.EssFiniteType k Γ(W, V) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hφ
  exact Algebra.finite_frobeniusPushforward_of_isFFiniteField k hk

/-- The local form of Proposition 9.3.5(1) in every degree. Let `W` be a normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π ≠ 0` an ideal sheaf on `W` and `z` a log regular point. There are an affine neighbourhood `V` of `z` and ideals `I N` of `Γ(W, V)` such that at every `v ∈ V` the germs of `I N` generate the Taylor coefficient ideal of degree at most `N`, `Tc^{≤N}_τ(J_v)`, for every log chart at `v`, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. -/
theorem exists_affineOpen_taylorCoeffIdealLE {p : ℕ} [Fact p.Prime] (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData} (hπ : π ≠ ⊥)
    (J : W.IdealSheafData) {z : W} (hz : IsLogRegularAt π z) :
    ∃ V : W.affineOpens, z ∈ V.1 ∧ ∃ I : ℕ → Ideal Γ(W, V.1), ∀ (v : W) (hv : v ∈ V.1)
      (C : LogChart (W.presheaf.stalk v) (stalkIdeal π v)) (n : ℕ)
      (b : Fin n → W.presheaf.stalk v),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk v)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → ∀ N,
        (I N).map (W.presheaf.germ V.1 v hv).hom = taylorCoeffIdealLE τ (stalkIdeal J v) N := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨C⟩ : Nonempty (LogChart (W.presheaf.stalk z) (stalkIdeal π z)) := hz
  obtain ⟨s, b, hb⟩ := exists_isAbsolutePBasis_lift k hk f z
  have : CharP (W.presheaf.stalk z) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f z)
  have := hd z
  have hPz : C.IsLogPBasis p b := LogChart.isLogPBasis_stalk k hk f z C b hb
  obtain ⟨V₀, hz₀, e, he, he0, hadd, V, hzV, hVV₀, hV⟩ := hCN k hk W f hd hn π hπ z C
  obtain ⟨a₀, h₀, hra⟩ := C.radical_eq
  obtain ⟨O, hzO, hOV₀, hO⟩ := exists_open_le_radical π (e ⟨a₀, h₀.1⟩) hz₀ (by
    rw [he]
    exact Ideal.le_radical.trans hra.le)
  obtain ⟨W₁, hzW₁, hW₁, t, ht⟩ :=
    exists_affineOpen_germ_eq (O := O ⊓ V) ⟨hzO, hzV⟩ (Sum.elim C.param b)
  have hW₁V₀ : W₁.1 ≤ V₀ := fun y hy => hOV₀ (hW₁ hy).1
  -- the data on `W₁`
  let D₁ : TaylorData Γ(W, W₁.1) :=
    { rank := C.rank
      monoid := C.monoid
      closure_eq_top := C.isToric.closure_eq_top
      mono := fun a => (W.presheaf.map (homOfLE hW₁V₀).op).hom (e a)
      mono_zero := by simp only [he0, map_one]
      mono_add := fun a a' => by simp only [hadd, map_mul]
      dim := C.dim
      param := fun l => t (Sum.inl l)
      size := s
      pBasis := fun m => t (Sum.inr m) }
  have hgz : ∀ a, (W.presheaf.germ W₁.1 z hzW₁).hom
      ((W.presheaf.map (homOfLE hW₁V₀).op).hom (e a)) = C.mono a := fun a =>
    (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE hW₁V₀) z hzW₁ (e a)).trans (he a)
  have key : ∀ (m : C.monoid → W.presheaf.stalk z) (hm0 : m 0 = 1)
      (hmadd : ∀ a a', m (a + a') = m a * m a') (y : Fin C.dim → W.presheaf.stalk z)
      (c : Fin s → W.presheaf.stalk z), m = C.mono → y = C.param → c = b →
      (TaylorData.mk C.rank C.monoid C.isToric.closure_eq_top m hm0 hmadd C.dim y s c).IsPBasis
        p := by
    rintro m hm0 hmadd y c rfl rfl rfl
    exact hPz
  have hD₁z : (D₁.map (W.presheaf.germ W₁.1 z hzW₁).hom).IsPBasis p :=
    key (fun a => (W.presheaf.germ W₁.1 z hzW₁).hom (D₁.mono a))
      (D₁.map (W.presheaf.germ W₁.1 z hzW₁).hom).mono_zero
      (D₁.map (W.presheaf.germ W₁.1 z hzW₁).hom).mono_add
      (fun l => (W.presheaf.germ W₁.1 z hzW₁).hom (D₁.param l))
      (fun m => (W.presheaf.germ W₁.1 z hzW₁).hom (D₁.pBasis m)) (funext hgz)
      (funext fun l => ht (Sum.inl l)) (funext fun m => ht (Sum.inr m))
  -- the `p`-basis spreads to a basic open `W₂ = D(f₂)` of `W₁`
  have hW₁a : IsAffineOpen W₁.1 := W₁.2
  have : IsNoetherianRing Γ(W, W₁.1) := IsLocallyNoetherian.component_noetherian W₁
  have : CharP Γ(W, W₁.1) p := charP_sections k f hzW₁
  have : Module.Finite Γ(W, W₁.1) (Algebra.FrobeniusPushforward Γ(W, W₁.1) p) :=
    finite_frobeniusPushforward_sections k hk f hW₁a
  let := W.presheaf.algebra_section_stalk ⟨z, hzW₁⟩
  have := hW₁a.isLocalization_stalk ⟨z, hzW₁⟩
  obtain ⟨f₂, hf₂, hspread⟩ := TaylorData.exists_isPBasis_away (D := D₁) C.isToric.fg
    (hW₁a.primeIdealOf ⟨z, hzW₁⟩).asIdeal (Rp := W.presheaf.stalk z) hD₁z
  have hzW₂ : z ∈ W.basicOpen f₂ := (W.mem_basicOpen f₂ z hzW₁).mpr
    ((IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk z)
      (hW₁a.primeIdealOf ⟨z, hzW₁⟩).asIdeal f₂).mpr hf₂)
  have hW₂a : IsAffineOpen (W.basicOpen f₂) := hW₁a.basicOpen f₂
  have : CharP Γ(W, W.basicOpen f₂) p := charP_sections k f hzW₂
  have := hW₁a.isLocalization_basicOpen f₂
  have hD₂ := hspread Γ(W, W.basicOpen f₂)
  have hpB : (p : Γ(W, W.basicOpen f₂)) = 0 := natCast_eq_zero_sections k f _
  have hL₂ := TaylorData.hasLifting_of_isPBasis hD₂
  obtain ⟨τB, hτB, -⟩ := TaylorData.existsUnique_isTaylorMap hL₂ hpB
  refine ⟨⟨W.basicOpen f₂, hW₂a⟩, hzW₂,
    taylorCoeffIdealLE τB (J.ideal ⟨W.basicOpen f₂, hW₂a⟩), ?_⟩
  intro v hv C' n' b' hb' τ' hτ' N
  have hvW₁ : v ∈ W₁.1 := W.basicOpen_le f₂ hv
  have hvO : v ∈ O := (hW₁ hvW₁).1
  have hvV : v ∈ V := (hW₁ hvW₁).2
  have hvV₀ : v ∈ V₀ := hW₁V₀ hvW₁
  have hgerm : ∀ a, (W.presheaf.germ (W.basicOpen f₂) v hv).hom
      ((D₁.map (algebraMap Γ(W, W₁.1) Γ(W, W.basicOpen f₂))).mono a) =
        (W.presheaf.germ V₀ v hvV₀).hom (e a) := fun a =>
    (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE (W.basicOpen_le f₂)) v hv
      (D₁.mono a)).trans
      (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE hW₁V₀) v hvW₁ (e a))
  have hφ : ∀ a : C.monoid, stalkIdeal π v ≤ (Ideal.span (singleton
      ((W.presheaf.germ (W.basicOpen f₂) v hv).hom
        ((D₁.map (algebraMap Γ(W, W₁.1) Γ(W, W.basicOpen f₂))).mono a)))).radical := by
    intro a
    have hga : (W.presheaf.germ (W.basicOpen f₂) v hv).hom
        ((D₁.map (algebraMap Γ(W, W₁.1) Γ(W, W.basicOpen f₂))).mono a) =
          (W.presheaf.germ V₀ v hvV₀).hom (e a) := hgerm a
    rw [hga]
    exact (hO v hvO).trans (radical_span_le_of_isInteriorElement
      (fun a => (W.presheaf.germ V₀ v hvV₀).hom (e a)) (by simp only [he0, map_one])
      (fun a a' => by simp only [hadd, map_mul]) h₀ a)
  let := W.presheaf.algebra_section_stalk (U := W.basicOpen f₂) ⟨v, hv⟩
  have := hW₂a.isLocalization_stalk ⟨v, hv⟩
  have hm : ∀ a' : C'.monoid, ∃ (u : (W.presheaf.stalk v)ˣ) (a : C.monoid),
      C'.mono a' = u * algebraMap Γ(W, W.basicOpen f₂) (W.presheaf.stalk v)
        ((D₁.map (algebraMap Γ(W, W₁.1) Γ(W, W.basicOpen f₂))).mono a) := by
    intro a'
    obtain ⟨u, a, hua⟩ := (hV v hvV).2 (C'.mono a')
      (C'.ne_zero_of_le_radical (C'.le_radical_span_mono a')) (C'.le_radical_span_mono a')
    exact ⟨u, a, hua.trans (congrArg (fun x => (u : W.presheaf.stalk v) * x) (hgerm a).symm)⟩
  have := hd v
  have hLv : C'.HasLogLifting p b' := hasLogLifting_stalk k hk f v C' b' hb'
  rw [stalkIdeal_eq_map_germ J ⟨W.basicOpen f₂, hW₂a⟩ hv]
  exact le_antisymm
    (TaylorData.map_taylorCoeffIdealLE_le hτB (hW₂a.primeIdealOf ⟨v, hv⟩).asIdeal.primeCompl hLv
      (natCast_eq_zero_stalk k f v) hτ' hm _ N)
    (TaylorData.taylorCoeffIdealLE_map_le hL₂ hpB hτB hτ' _ hφ _ N)

/-- The local form of Proposition 9.3.5(1). Let `W` be a normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π ≠ 0` an ideal sheaf on `W` and `z` a log regular point. There are an affine neighbourhood `V` of `z` and an ideal `I` of `Γ(W, V)` such that at every `v ∈ V` the germs of `I` generate the Taylor coefficient ideal `Tc_τ(J_v)`, for every log chart at `v`, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. The ideal `I` is the union of the ideals of `exists_affineOpen_taylorCoeffIdealLE`. -/
theorem exists_affineOpen_taylorCoeffIdeal {p : ℕ} [Fact p.Prime] (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData} (hπ : π ≠ ⊥)
    (J : W.IdealSheafData) {z : W} (hz : IsLogRegularAt π z) :
    ∃ V : W.affineOpens, z ∈ V.1 ∧ ∃ I : Ideal Γ(W, V.1), ∀ (v : W) (hv : v ∈ V.1)
      (C : LogChart (W.presheaf.stalk v) (stalkIdeal π v)) (n : ℕ)
      (b : Fin n → W.presheaf.stalk v),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk v)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ →
        I.map (W.presheaf.germ V.1 v hv).hom = taylorCoeffIdeal τ (stalkIdeal J v) := by
  obtain ⟨V, hzV, I, hI⟩ := exists_affineOpen_taylorCoeffIdealLE hCN k hk f hd hn hπ J hz
  refine ⟨V, hzV, ⨆ N, I N, fun v hv C n b hb τ hτ => ?_⟩
  rw [Ideal.map_iSup, ← iSup_taylorCoeffIdealLE]
  exact iSup_congr (hI v hv C n b hb τ hτ)

/-- Proposition 9.3.5(1) for a scheme that is log regular everywhere. Let `W` be a Noetherian normal scheme of finite type over an F-finite field `k` of characteristic `p`, log regular for `π` at every point. For every ideal sheaf `J` there is an ideal sheaf on `W` whose stalk at every point is the Taylor coefficient ideal of `J`, for every log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. The local ideals of `exists_affineOpen_taylorCoeffIdeal` glue by `exists_stalkIdeal_eq`. -/
theorem exists_taylorIdeal_of_forall_isLogRegularAt {p : ℕ} [Fact p.Prime]
    (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) [IsNoetherian W]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (π J : W.IdealSheafData)
    (hreg : ∀ z, IsLogRegularAt π z) :
    ∃ T : W.IdealSheafData, ∀ (z : W) (C : LogChart (W.presheaf.stalk z) (stalkIdeal π z))
      (n : ℕ) (b : Fin n → W.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (stalkIdeal J z) := by
  by_cases hπ : π = ⊥
  · refine ⟨⊥, fun z C => (C.ne_zero_of_le_radical (g := 0) ?_ rfl).elim⟩
    rw [hπ, stalkIdeal_bot]
    exact bot_le
  have hex : ∀ z, ∃ (C : LogChart (W.presheaf.stalk z) (stalkIdeal π z)) (n : ℕ)
      (b : Fin n → W.presheaf.stalk z)
      (_ : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m)))
      (τ : W.presheaf.stalk z →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin n)
        (W.presheaf.stalk z)), IsLogTaylorMap C b τ := by
    intro z
    obtain ⟨C⟩ : Nonempty (LogChart (W.presheaf.stalk z) (stalkIdeal π z)) := hreg z
    obtain ⟨n, b, hb⟩ := exists_isAbsolutePBasis_lift k hk f z
    have := hd z
    obtain ⟨τ, hτ, -⟩ := existsUnique_isLogTaylorMap_stalk k hk f z C b hb
    exact ⟨C, n, b, hb, τ, hτ⟩
  choose V hzV I hI using fun z =>
    exists_affineOpen_taylorCoeffIdeal hCN k hk f hd hn hπ J (hreg z)
  obtain ⟨T, hT⟩ := exists_stalkIdeal_eq
    (fun z => (I z).map (W.presheaf.germ (V z).1 z (hzV z)).hom) fun z =>
      ⟨V z, hzV z, I z, fun v hv => by
        obtain ⟨C, n, b, hb, τ, hτ⟩ := hex v
        rw [hI z v hv C n b hb τ hτ, hI v v (hzV v) C n b hb τ hτ]⟩
  exact ⟨T, fun z C n b hb τ hτ => (hT z).trans (hI z z (hzV z) C n b hb τ hτ)⟩

/-- Proposition 9.3.5(1) in degree at most `N`, for a scheme that is log regular everywhere: there is an ideal sheaf on `W` whose stalk at every point is `Tc^{≤N}(J)`, for every log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. The local ideals of `exists_affineOpen_taylorCoeffIdealLE` glue by `exists_stalkIdeal_eq`. -/
theorem exists_taylorIdealLE_of_forall_isLogRegularAt {p : ℕ} [Fact p.Prime]
    (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) [IsNoetherian W]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (π J : W.IdealSheafData)
    (hreg : ∀ z, IsLogRegularAt π z) (N : ℕ) :
    ∃ T : W.IdealSheafData, ∀ (z : W) (C : LogChart (W.presheaf.stalk z) (stalkIdeal π z))
      (n : ℕ) (b : Fin n → W.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdealLE τ (stalkIdeal J z) N := by
  by_cases hπ : π = ⊥
  · refine ⟨⊥, fun z C => (C.ne_zero_of_le_radical (g := 0) ?_ rfl).elim⟩
    rw [hπ, stalkIdeal_bot]
    exact bot_le
  have hex : ∀ z, ∃ (C : LogChart (W.presheaf.stalk z) (stalkIdeal π z)) (n : ℕ)
      (b : Fin n → W.presheaf.stalk z)
      (_ : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m)))
      (τ : W.presheaf.stalk z →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin n)
        (W.presheaf.stalk z)), IsLogTaylorMap C b τ := by
    intro z
    obtain ⟨C⟩ : Nonempty (LogChart (W.presheaf.stalk z) (stalkIdeal π z)) := hreg z
    obtain ⟨n, b, hb⟩ := exists_isAbsolutePBasis_lift k hk f z
    have := hd z
    obtain ⟨τ, hτ, -⟩ := existsUnique_isLogTaylorMap_stalk k hk f z C b hb
    exact ⟨C, n, b, hb, τ, hτ⟩
  choose V hzV I hI using fun z =>
    exists_affineOpen_taylorCoeffIdealLE hCN k hk f hd hn hπ J (hreg z)
  obtain ⟨T, hT⟩ := exists_stalkIdeal_eq
    (fun z => (I z N).map (W.presheaf.germ (V z).1 z (hzV z)).hom) fun z =>
      ⟨V z, hzV z, I z N, fun v hv => by
        obtain ⟨C, n, b, hb, τ, hτ⟩ := hex v
        rw [hI z v hv C n b hb τ hτ N, hI v v (hzV v) C n b hb τ hτ N]⟩
  exact ⟨T, fun z C n b hb τ hτ => (hT z).trans (hI z z (hzV z) C n b hb τ hτ N)⟩

/-- The log regular locus `U` of a Noetherian normal scheme `Z` of finite type over an F-finite field, for an ideal sheaf `π`, as an open subscheme: it is Noetherian, its local rings are integrally closed domains, and it is log regular for the restriction of `π` at every point. When `π = 0` the locus is empty. -/
theorem exists_opens_logRegularLocus {p : ℕ} [Fact p.Prime] (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {Z : Scheme.{u}} [IsNoetherian Z] (f : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hd : ∀ x : Z, IsDomain (Z.presheaf.stalk x))
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) (π : Z.IdealSheafData) :
    ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π ∧ IsNoetherian U.toScheme ∧
      (∀ v : U.toScheme, IsDomain (U.toScheme.presheaf.stalk v)) ∧
      (∀ v : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk v)) ∧
      ∀ v : U.toScheme, IsLogRegularAt (π.comap U.ι) v := by
  obtain ⟨U, hU⟩ : ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π := by
    by_cases hπ : π = ⊥
    · refine ⟨⊥, ?_⟩
      subst hπ
      rw [TopologicalSpace.Opens.coe_bot, eq_comm, Set.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨C⟩ : Nonempty (LogChart (Z.presheaf.stalk z) (stalkIdeal ⊥ z)) := hz
      exact C.ne_zero_of_le_radical (g := 0) (by rw [stalkIdeal_bot]; exact bot_le) rfl
    · exact ⟨⟨logRegularLocus π, isOpen_logRegularLocus hCN k hk f hd hn hπ⟩, rfl⟩
  have hcU : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set Z))
  let e : ∀ v : U.toScheme, Z.presheaf.stalk (U.ι v) ≃+* U.toScheme.presheaf.stalk v := fun v =>
    (asIso (U.ι.stalkMap v)).commRingCatIsoToRingEquiv
  refine ⟨U, hU, { toIsLocallyNoetherian := inferInstance, toCompactSpace := hcU },
    fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have := hd (U.ι v)
    exact MulEquiv.isDomain _ (e v).symm.toMulEquiv
  · have := hn (U.ι v)
    exact IsIntegrallyClosed.of_equiv (e v)
  · have hv : U.ι v ∈ logRegularLocus π := by
      rw [← hU]
      exact v.2
    obtain ⟨C⟩ : Nonempty (LogChart (Z.presheaf.stalk (U.ι v)) (stalkIdeal π (U.ι v))) := hv
    exact ⟨C.mapEquiv (e v) (stalkIdeal_comap π U.ι v).symm⟩

/-- Proposition 9.3.5(1) of Volume 10 of the handbook. Let `Z` be a Noetherian normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf on `Z` and `U` the log regular locus of `Z` for `π`, which is open (Proposition 9.1.2(a)). For every ideal sheaf `J` there is an ideal sheaf `𝔗` on `U` with `𝔗_z = Tc_{𝒪_{Z,z}}(J)` for every `z ∈ U`, where the Taylor coefficient ideal is computed with any log chart, any lifts of an absolute `p`-basis of the residue field and any log Taylor map. The input is Appendix A.3.2 (`KatoChartNear`). Step 2 of the proof of Theorem 9.1.4 is `LogChart.isLogPBasis_stalk`, and Lemma 9.1.8 is proved in characteristic `p` (`LogChart.exists_eq_unit_mul_mono`). -/
theorem exists_taylorIdeal_logRegularLocus {p : ℕ} [Fact p.Prime] (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {Z : Scheme.{u}} [IsNoetherian Z] (f : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hd : ∀ x : Z, IsDomain (Z.presheaf.stalk x))
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) (π J : Z.IdealSheafData) :
    ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π ∧ ∃ T : U.toScheme.IdealSheafData,
      ∀ (z : U.toScheme) (C : LogChart (U.toScheme.presheaf.stalk z) (stalkIdeal (π.comap U.ι) z))
        (n : ℕ) (b : Fin n → U.toScheme.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (U.toScheme.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ →
          stalkIdeal T z = taylorCoeffIdeal τ (stalkIdeal (J.comap U.ι) z) := by
  obtain ⟨U, hU, _, hd', hn', hreg⟩ := exists_opens_logRegularLocus hCN k hk f hd hn π
  exact ⟨U, hU, exists_taylorIdeal_of_forall_isLogRegularAt hCN k hk (U.ι ≫ f) hd' hn' _ _ hreg⟩

/-- Proposition 9.3.5(1) in degree at most `N`. Let `Z` be a Noetherian normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf on `Z` and `U` the log regular locus of `Z` for `π`. For every ideal sheaf `J` there is an ideal sheaf on `U` whose stalk at every `z ∈ U` is `Tc^{≤N}_{𝒪_{Z,z}}(J)`, for every log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. -/
theorem exists_taylorIdealLE_logRegularLocus {p : ℕ} [Fact p.Prime] (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {Z : Scheme.{u}} [IsNoetherian Z] (f : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hd : ∀ x : Z, IsDomain (Z.presheaf.stalk x))
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) (π J : Z.IdealSheafData) (N : ℕ) :
    ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π ∧ ∃ T : U.toScheme.IdealSheafData,
      ∀ (z : U.toScheme) (C : LogChart (U.toScheme.presheaf.stalk z) (stalkIdeal (π.comap U.ι) z))
        (n : ℕ) (b : Fin n → U.toScheme.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (U.toScheme.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ →
          stalkIdeal T z = taylorCoeffIdealLE τ (stalkIdeal (J.comap U.ι) z) N := by
  obtain ⟨U, hU, _, hd', hn', hreg⟩ := exists_opens_logRegularLocus hCN k hk f hd hn π
  exact ⟨U, hU,
    exists_taylorIdealLE_of_forall_isLogRegularAt hCN k hk (U.ι ≫ f) hd' hn' _ _ hreg N⟩

/-- Proposition 9.3.5(1) of Volume 10 of the handbook with the extension `𝔗₀` from the proof of Proposition 9.3.5(2), for a Noetherian scheme `X` of finite type over an F-finite field `k` of characteristic `p`: on every normalized blowup `g : Z ⟶ X` along `s` there is an ideal sheaf `𝔗₀` that contains `J 𝒪_Z` and whose stalk at every log regular point is the Taylor coefficient ideal of `J`. A normalized blowup `g : Z ⟶ X` is proper, so `Z` is again Noetherian and of finite type over `k`, and its local rings are integrally closed domains. Proposition 9.3.5(1) on `Z` (`exists_taylorIdeal_logRegularLocus`) gives the Taylor ideal on the log regular locus, and `taylorIdealSheaf_of_locus` extends it. -/
theorem taylorIdealSheaf_of_finiteType {X : Scheme.{u}} [IsNoetherian X] {p : ℕ} [Fact p.Prime]
    (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] (π s J : X.IdealSheafData) :
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∃ T : Z.IdealSheafData,
      (∀ z : Z, pullbackIdealAt g J z ≤ stalkIdeal T z) ∧
      ∀ (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
        (b : Fin n → Z.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g J z) := by
  refine taylorIdealSheaf_of_locus fun Z g hg => ?_
  have := hg.isLocallyNoetherian
  have := hg.isProper
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Z := {}
  obtain ⟨U, hU, T, hT⟩ := exists_taylorIdeal_logRegularLocus hCN k hk (g ≫ h)
    (fun z => (hg.isNormal z).1) (fun z => (hg.isNormal z).2) (π.comap g) (J.comap g)
  have hq : ∀ (I : X.IdealSheafData) (z : U.toScheme),
      stalkIdeal ((I.comap g).comap U.ι) z = pullbackIdealAt (U.ι ≫ g) I z := fun I z =>
    (stalkIdeal_comap _ U.ι z).trans ((congrArg (Ideal.map (U.ι.stalkMap z).hom)
      (stalkIdeal_comap I g (U.ι z))).trans (pullbackIdealAt_comp U.ι g I z).symm)
  refine ⟨U, hU, T, fun z => ?_⟩
  rw [← hq π z, ← hq J z]
  exact hT z

/-- Proposition 9.3.5(1) and (2) of Volume 10 of the handbook, the step. Let `X` be an integral normal Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf whose support is nowhere dense, and `s` and `J` admissible ideals. There is an admissible ideal `s'`, the step `step(s, J)`, such that every normalized blowup along `s'` has the property `IsStepAt` at every point of the link. Proposition 9.3.5(1) is proved here from Appendix A.3.2 (`KatoChartNear`) and Lemma 9.1.8, which is proved in characteristic `p`, and Proposition 6.2.10(1) is `normalizedBlowupComposition`. When `s` has no normalized blowup the property holds for `s' = s`, since it quantifies over the normalized blowups along `s`. -/
theorem exists_isStepAt_of_finiteType {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} [Fact p.Prime] {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) (hJ : IsAdmissible π J) (hCN : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] :
    ∃ s' : X.IdealSheafData, IsAdmissible π s' ∧ ∀ (Y : Scheme.{u}) (f : Y ⟶ X),
      IsNormalizedBlowup f s' → ∀ w : LinkPoint X π, IsStepAt p f π s J w.toBethPoint := by
  by_cases hex : ∃ (Z₀ : Scheme.{u}) (g₀ : Z₀ ⟶ X), IsNormalizedBlowup g₀ s
  swap
  · exact ⟨s, hs, fun Y f _ w Z g hg => absurd ⟨Z, g, hg⟩ hex⟩
  obtain ⟨Z₀, g₀, hg₀⟩ := hex
  obtain ⟨T, hJT, hTτ⟩ := taylorIdealSheaf_of_finiteType hCN k hk h π s J Z₀ g₀ hg₀
  obtain ⟨t, -, -, -, hadm, hstep⟩ :=
    exists_step_of_isNormalizedBlowup hnormal hπ hs hJ k h hg₀ hJT hTτ
  exact ⟨s * t, hadm, hstep⟩

end Singularity
