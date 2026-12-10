/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.CenterBlowups
import Singularity.MainTheorem.SmallDimTwoChart
import Singularity.MainTheorem.SmallDimTwoRatRank

/-!
# Local monomialization in transcendence degree two: the valuation ring

This file proves Steps 3 to 6 and the bookkeeping of Step 8 of the proof of Proposition 22.3.4 of Volume 10, for a valuation ring `V ≠ K` of `K` of rational rank one. Let `A₀ ⊆ V` be an affine model of `K/k` with `trdeg_k K = 2` and `Spec A₀` regular, and let `Ψ ⊆ Kˣ` be finite. Then there are an affine model `B ⊇ A₀` in `V` and a member `z` of a regular system of parameters of the local ring `R` of `B` at the center of `V` such that each `ψ ∈ Ψ` is a unit of `R` times an integer power of `z`, and each element of `B` has a denominator in `A₀` that is a unit of `R` times an integer power of `z`.

## Main results

* `exists_isRegularScheme_affineModel`: Step 2 of the proof of Proposition 22.3.4, an affine model in `V` with regular spectrum, from the resolution of surfaces [Lip78]. The file `Singularity.MainTheorem.SmallDimTwoChart` proves Step 2 from local uniformization instead.
* `localUniformizationTrdegTwo_of_lipmanSurfaceResolution`, `localUniformizationTrdegTwoHard_of_lipmanSurfaceResolution`: the resolution of surfaces [Lip78] gives the hypotheses `LocalUniformizationTrdegTwo` and `LocalUniformizationTrdegTwoHard`.
* `HasDenominatorsIn.mono_of_mem`: denominators from `P` are denominators from `Q` if the elements of `E` in `P` lie in `Q`.
* `exists_unitsMulZPowers_of_isRegularScheme`: Steps 3 to 6 and the bookkeeping of Step 8 of the proof of Proposition 22.3.4.

## The proof

Choose `t ∈ A₀` with `0 < v(t) < 1` and let `h = t g`, where `g` is a common multiple of the numerators and denominators of `Ψ`. Embedded resolution of curves [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`) gives a composite `X_N ⟶ Spec A₀` of blowups of closed points with `X_N` regular, on which the preimage of `V(h)` is an snc divisor (Step 3). Let `P_N` be the center of `V` on `X_N`. Step 4 (`IsBlowupSequence.exists_affineOpen_dvdPow`) gives an affine open set `Spec B ∋ P_N`, whose elements have denominators in `A₀` that divide powers of `h` in the local ring `R = 𝒪_{X_N, P_N}` of `B` at the center (`exists_stalk_equiv_centerLocalRing`). At `P_N` the snc divisor is the product of a subset `t'` of a regular system of parameters, and the divisors of powers of `h` in `R` are units times monomials in `t'` (Step 5). The set `t'` is not empty, since `v(h) < 1`. If it has one member `z`, the conclusion holds for `B`. If it has two, `z₁` and `z₂`, they form a regular system of parameters, `v(z₁)` and `v(z₂)` are multiplicatively dependent since `rr(V) = 1`, and the Euclidean algorithm `exists_monomial_of_valuation_pow_eq` gives the conclusion (Step 6).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- If the elements of `E` that lie in `P` lie in `Q`, then denominators in `E` from `P` are denominators from `Q`. -/
theorem HasDenominatorsIn.mono_of_mem {P Q : Submonoid K} {E E' : Subalgebra k K}
    (hPQ : ∀ m ∈ E, m ∈ P → m ∈ Q) (h : HasDenominatorsIn P E E') : HasDenominatorsIn Q E E' :=
  fun c hc => by
    obtain ⟨m, hmE, hmP, hm⟩ := h c hc
    exact ⟨m, hmE, hPQ m hmE hmP, hm⟩

/-- **Step 2 of the proof of Proposition 22.3.4.** Let `trdeg_k K = 2`, let `V` be a valuation ring of `K` and `A ⊆ V` an affine model. Then there is an affine model `A₀ ⊇ A` in `V` with `Spec A₀` regular. Lipman's theorem [Lip78] (`LipmanSurfaceResolution`) gives a resolution `X ⟶ Spec A`, the valuative criterion the center `P` of `V` on `X`, and `A₀` is the ring of an affine open set of `X` that contains `P`, as a subring of `K` (`exists_stalk_equiv_centerLocalRing`). -/
theorem exists_isRegularScheme_affineModel (hL : LipmanSurfaceResolution.{u})
    (htr : Algebra.trdeg k K = 2) {A : Subalgebra k K} (hA : IsAffineModel A)
    (hAV : ∀ a ∈ A, a ∈ V) :
    ∃ A₀ : Subalgebra k K, A ≤ A₀ ∧ IsAffineModel A₀ ∧ (∀ a ∈ A₀, a ∈ V) ∧
      IsRegularScheme (Spec (.of A₀)) := by
  have := hA.2
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IsVariety (Spec (.of A)) f :=
    ⟨inferInstance, HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hft),
      inferInstance, inferInstance⟩
  have hX : topologicalKrullDim (Spec (.of A)) ≤ 2 := by
    rw [show topologicalKrullDim (Spec (.of A)) = ringKrullDim A from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A, ringKrullDim_eq_toENat_trdeg k A,
      ← trdeg_eq_of_isFractionRing k A K, show Algebra.trdeg k K = (2 : ℕ) from htr,
      Cardinal.toENat_nat]
    rfl
  -- Lipman's theorem: a resolution `π : X ⟶ Spec A`, with `X` integral.
  obtain ⟨X, π, hπ⟩ := hL k _ f hX
  obtain ⟨U, hU, _⟩ := hπ.isIso_over
  have := hπ.proper
  have hUne : (U : Set (Spec (.of A))).Nonempty := by
    have h := interior_compl_regularLocus_of_isReduced (Spec (.of A))
    rw [interior_eq_empty_iff_dense_compl, compl_compl] at h
    exact hU ▸ h.nonempty
  have : IsIntegral X := isIntegral_of_isIso_over π U hUne (hU ▸ hπ.dense) hπ.regular
  -- The center of `V` on `X` and an affine open set that contains it.
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift_spec π hUne V fun a => hAV a a.2
  obtain ⟨⟨U', hU'⟩, hw⟩ := exists_affineOpens_mem (l (closedPoint V))
  obtain ⟨B, -, -, hAB, hB, hBV, -, hmemB, -⟩ :=
    exists_stalk_equiv_centerLocalRing hA hUne hl hU' hw
  -- `Spec B` is isomorphic to the affine open set `U'` of the regular scheme `X`.
  let φ : Γ(X, U') ≃+* B := RingEquiv.ofBijective
    ((sectionVal l hw).codRestrict B fun x => (hmemB _).2 ⟨x, rfl⟩)
    ⟨fun x y h => sectionVal_injective hUne hl hU' hw (Subtype.ext_iff.1 h :), fun b => by
      obtain ⟨x, hx⟩ := (hmemB b).1 b.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let j : Spec (.of B) ⟶ X :=
    Spec.map (CommRingCat.ofHom (φ : Γ(X, U') →+* B)) ≫ hU'.fromSpec
  have : IsIso (Spec.map (CommRingCat.ofHom (φ : Γ(X, U') →+* B))) :=
    (Scheme.Spec.mapIso φ.toCommRingCatIso.op).isIso_hom
  have : IsOpenImmersion hU'.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU'
  have : IsOpenImmersion j := IsOpenImmersion.comp _ _
  refine ⟨B, hAB, hB, hBV, fun x => ?_⟩
  have := hπ.regular (j x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv

/-- **Lipman's theorem gives local uniformization in transcendence degree two.** The resolution of surfaces [Lip78] (`LipmanSurfaceResolution`) gives `LocalUniformizationTrdegTwo` (Volume 5, Proposition 3.1.2). For a finite set `s ⊆ V`, take an affine model `A ⊆ V` that contains `s` (`exists_isAffineModel_subset_valuationSubring`) and the affine model `A₀ ⊇ A` in `V` with `Spec A₀` regular of Step 2 (`exists_isRegularScheme_affineModel`). Its local ring at the center of `V` is regular. So the theorems that take `LocalUniformizationTrdegTwo` or the weaker `LocalUniformizationTrdegTwoHard` also hold under `LipmanSurfaceResolution`. -/
theorem localUniformizationTrdegTwo_of_lipmanSurfaceResolution
    (hL : LipmanSurfaceResolution.{u}) : LocalUniformizationTrdegTwo.{u} := by
  intro k K _ _ _ hK htr V _ _ s hs
  obtain ⟨A, hAV, hA, hsA⟩ := exists_isAffineModel_subset_valuationSubring hK V s hs
  obtain ⟨A₀, hAA₀, hA₀, hA₀V, hreg⟩ :=
    exists_isRegularScheme_affineModel hL htr hA fun a ha => hAV ⟨a, ha⟩
  have hA₀V' : ∀ a : A₀, (a : K) ∈ V := fun a => hA₀V a a.2
  exact ⟨A₀, hA₀V', hA₀, fun x hx => hAA₀ (hsA hx),
    (T8ModelScheme.isRegularScheme_spec_iff_forall_valuation A₀).1 hreg V hA₀V'⟩

/-- **Lipman's theorem gives the hard rest in transcendence degree two.** `LipmanSurfaceResolution` gives `LocalUniformizationTrdegTwoHard`. -/
theorem localUniformizationTrdegTwoHard_of_lipmanSurfaceResolution
    (hL : LipmanSurfaceResolution.{u}) : LocalUniformizationTrdegTwoHard.{u} :=
  localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo
    (localUniformizationTrdegTwo_of_lipmanSurfaceResolution hL)

/-- **Steps 3 to 6 of the proof of Proposition 22.3.4**, with the bookkeeping of Step 8. Let `trdeg_k K = 2`, let `V ≠ K` be a valuation ring of `K` of rational rank one, in the form that any two values in `(0, 1)` have a common power (`exists_pow_eq_pow_of_rank_le_one`), let `A₀ ⊆ V` be an affine model with `Spec A₀` regular, and let `Ψ ⊆ Kˣ` be finite. Then there are an affine model `B ⊇ A₀` in `V` and a member `z` of a regular system of parameters of the local ring `R` of `B` at the center of `V` such that each `ψ ∈ Ψ` is a unit of `R` times an integer power of `z`, and each element of `B` has a denominator in `A₀` of the same form. The proof uses embedded resolution of curves [CJS20, Theorem 0.3] (`EmbeddedResolutionOfCurves`). -/
theorem exists_unitsMulZPowers_of_isRegularScheme (htr : Algebra.trdeg k K = 2) (hV : V ≠ ⊤)
    (hpow : ∀ x y : K, V.valuation x ≠ 0 → V.valuation x < 1 → V.valuation y ≠ 0 →
      V.valuation y < 1 → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ V.valuation x ^ b = V.valuation y ^ a)
    {A₀ : Subalgebra k K}
    (hA₀ : IsAffineModel A₀) (hA₀V : ∀ a ∈ A₀, a ∈ V) (hreg : IsRegularScheme (Spec (.of A₀)))
    (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (_ : IsFractionRing B K) (hBV : ∀ b : B, (b : K) ∈ V),
      A₀ ≤ B ∧ IsAffineModel B ∧ ∃ (s : Finset (centerRing V hBV)) (z : centerRing V hBV)
        (hz : (z : K) ≠ 0), IsRegularSystemOfParameters s ∧ z ∈ s ∧
        (∀ ψ ∈ Ψ, ψ ∈ unitsMulZPowers hBV hz) ∧
        HasDenominatorsIn (unitsMulZPowers hBV hz) A₀ B := by
  classical
  have := hA₀.2
  have hft : Algebra.FiniteType k A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hA₀.1
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing k A₀
  have hA₀V' : ∀ a : A₀, (a : K) ∈ V := fun a => hA₀V a a.2
  -- Step 3: `t ∈ A₀` with `0 < v(t) < 1`, and `h = t g` with `g` a common multiple of the
  -- numerators and denominators of `Ψ`.
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (valuationCenter_ne_bot hV hA₀V')
  have htv : V.valuation (t : K) < 1 := (V.valuation_lt_one_iff ⟨t, hA₀V' t⟩).1 ht
  obtain ⟨g, hg0, hΨg⟩ := exists_forall_eq_div_of_dvd (A := A₀) Ψ hΨ
  have hh0 : t * g ≠ 0 := mul_ne_zero ht0 hg0
  -- The variety `X₀ = Spec A₀` of dimension two, and the closed set `V(h) ≠ X₀`.
  let f : Spec (.of A₀) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A₀))
  have : IsVariety (Spec (.of A₀)) f :=
    ⟨inferInstance, HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hft),
      inferInstance, inferInstance⟩
  have hX : topologicalKrullDim (Spec (.of A₀)) = 2 := by
    rw [show topologicalKrullDim (Spec (.of A₀)) = ringKrullDim A₀ from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A₀, ringKrullDim_eq_toENat_trdeg k A₀,
      ← trdeg_eq_of_isFractionRing k A₀ K, show Algebra.trdeg k K = (2 : ℕ) from htr,
      Cardinal.toENat_nat]
    rfl
  obtain ⟨h', hh'⟩ : ∃ h', (Scheme.ΓSpecIso (.of A₀)).hom h' = t * g :=
    ⟨_, Iso.inv_hom_id_apply _ _⟩
  have hh'0 : h' ≠ 0 := fun h0 => hh0 (by rw [← hh', h0, map_zero])
  let I : (Spec (.of A₀)).IdealSheafData := .ofIdealTop (Ideal.span {h'})
  have hD : (I.support : Set (Spec (.of A₀))) ≠ Set.univ := fun hD => by
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
      ((basicOpen_eq_bot_iff h').not.2 hh'0)
    have hxD : x ∈ (I.support : Set (Spec (.of A₀))) := hD ▸ Set.mem_univ x
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton] at hxD
    exact hxD hx
  -- Embedded resolution: blowups `π : X_N ⟶ X₀` of closed points, with `X_N` regular and the
  -- preimage of `V(h)` an snc divisor.
  obtain ⟨X, π, _, _, hπ, hregX, _, ⟨U₀, hU₀, _, hd₀⟩, hsnc⟩ :=
    embeddedResolutionOfCurves k _ f hreg hX _ hD
  have : IsIntegral X := isIntegral_of_isIso_over π U₀ hU₀ hd₀ hregX
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift_spec π hU₀ V hA₀V'
  -- Step 4: an affine open set `U ∋ P_N` whose sections have denominators in `A₀` that divide
  -- powers of `h`.
  obtain ⟨U, hU, hden⟩ := (hπ.exists_affineOpen_dvdPow htv (dvd_mul_right t g)).2 l hl
  obtain ⟨B, R, e, hA₀B, hB, hBV, hR, hmemB, he⟩ :=
    exists_stalk_equiv_centerLocalRing hA₀ hU₀ hl U.2 hU
  have := hB.2
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB.1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hBV' : ∀ b : B, (b : K) ∈ V := fun b => hBV b b.2
  obtain rfl : R = (centerRing V hBV').toSubring :=
    SetLike.coe_injective (hR.trans (coe_centerRing V hBV').symm)
  have hden' : HasDenominatorsIn (dvdPowSubmonoid V (sectionVal l hU).range ((t * g : A₀) : K))
      A₀ B := fun c hc => by
    obtain ⟨x, rfl⟩ := (hmemB c).1 hc
    exact hden x
  -- Step 5: at `P_N` the preimage of `V(h)` is the product of a subset `t'` of a regular system
  -- of parameters `s`, and `h` divides a power of this product.
  let e' : X.presheaf.stalk (l (closedPoint V)) ≃+* centerRing V hBV' := e
  have := hregX (l (closedPoint V))
  have : IsRegularLocalRing (centerRing V hBV') := .of_ringEquiv e'
  obtain ⟨s, hs, t', hts, ht'⟩ := hsnc (l (closedPoint V))
  rw [← Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.vanishingIdeal_support] at ht'
  obtain ⟨N, hN⟩ := stalkIdeal_radical_le _ _ (ht' ▸ Ideal.mem_span_singleton_self (∏ x ∈ t', x))
  rw [stalkIdeal_comap, pullbackIdealAt_ofIdealTop_span] at hN
  let sR := s.map e'.toEquiv.toEmbedding
  let tR := t'.map e'.toEquiv.toEmbedding
  have hsR : IsRegularSystemOfParameters sR := hs.map_ringEquiv e'
  have htsR : tR ⊆ sR := Finset.map_subset_map.2 hts
  let ι : A₀ →+* centerRing V hBV' :=
    (algebraMap A₀ K).codRestrict (centerRing V hBV') fun a => mem_centerRing_of_mem (hA₀B a.2)
  have hhdvd : ι (t * g) ∣ (∏ x ∈ tR, x) ^ N := by
    have hι : e' (π.stalkMap _ ((Spec (.of A₀)).presheaf.germ ⊤ _ trivial h')) = ι (t * g) :=
      Subtype.ext ((he h').trans (by rw [hh']; rfl))
    have hprod : ∏ x ∈ tR, x = e' (∏ x ∈ t', x) := by
      rw [map_prod, Finset.prod_map]
      rfl
    have := map_dvd e' (Ideal.mem_span_singleton.1 hN)
    rwa [map_pow, ← hprod, hι] at this
  have hne0 : ∀ x ∈ sR, (x : K) ≠ 0 := fun x hx h0 =>
    hsR.notMem_sq hx (by rw [show x = 0 from Subtype.ext h0]; exact zero_mem _)
  have hlt1 : ∀ x ∈ sR, V.valuation (x : K) < 1 := fun x hx =>
    (mem_maximalIdeal_centerRing_iff x).1 (hsR.mem_maximalIdeal hx)
  -- The divisors of a power of the product of `t'` are units times monomials in `t'`.
  have hdivP : ∀ P : Submonoid K, (∀ u : (centerRing V hBV')ˣ, ((u : centerRing V hBV') : K) ∈ P) →
      (∀ x ∈ tR, (x : K) ∈ P) → ∀ d : centerRing V hBV', d ≠ 0 → ∀ M : ℕ,
        d ∣ (∏ x ∈ tR, x) ^ M → (d : K) ∈ P := fun P hu htP d hd M hdM => by
    obtain ⟨v, c, rfl⟩ := hsR.exists_eq_unit_mul_prod_pow htsR hd hdM
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
    exact mul_mem (hu v) (prod_mem fun x hx => by
      rw [SubmonoidClass.coe_pow]
      exact pow_mem (htP x hx) _)
  -- The set `t'` has one or two members, since `v(h) < 1` and `dim R ≤ 2`.
  have htne : tR.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => by
    rw [h0, Finset.prod_empty, one_pow] at hhdvd
    refine (mem_maximalIdeal _).1 ((mem_maximalIdeal_centerRing_iff _).2 ?_)
      (isUnit_of_dvd_one hhdvd)
    change V.valuation ((t * g : A₀) : K) < 1
    rw [MulMemClass.coe_mul, map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hA₀V' g))).trans_lt htv
  obtain ⟨d, d', hd, -, hK⟩ :=
    Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k K (R := centerRing V hBV')
  have hsd : sR.card = d := by exact_mod_cast hsR.2.trans hd
  have hd2 : d ≤ 2 := by
    have : ((d + d' : ℕ) : Cardinal) = 2 := hK ▸ htr
    norm_cast at this
    omega
  have hcard : tR.card ≤ 2 := (Finset.card_le_card htsR).trans (hsd ▸ hd2)
  -- Step 6: a model `B' ⊇ B` with a parameter `z` such that the members of `t'` are units times
  -- powers of `z`.
  obtain ⟨B', _, hB'V, hBB', hB', s', z, hz, hs', hzs, htP, hden₂⟩ :
      ∃ (B' : Subalgebra k K) (_ : IsFractionRing B' K) (hB'V : ∀ b : B', (b : K) ∈ V),
        B ≤ B' ∧ IsAffineModel B' ∧ ∃ (s' : Finset (centerRing V hB'V)) (z : centerRing V hB'V)
          (hz : (z : K) ≠ 0), IsRegularSystemOfParameters s' ∧ z ∈ s' ∧
          (∀ x ∈ tR, (x : K) ∈ unitsMulZPowers hB'V hz) ∧
          HasDenominatorsIn (unitsMulZPowers hB'V hz) B B' := by
    rcases (by have := htne.card_pos; omega : tR.card = 1 ∨ tR.card = 2) with h1 | h2
    · -- One member `z`: the conclusion holds for `B`.
      obtain ⟨z, hzt⟩ := Finset.card_eq_one.1 h1
      have hzs : z ∈ sR := htsR (hzt ▸ Finset.mem_singleton_self z)
      refine ⟨B, ‹_›, hBV', le_rfl, hB, sR, z, hne0 z hzs, hsR, hzs, fun x hx => ?_,
        hasDenominatorsIn_of_pow_mul_mem (one_mem _) (one_mem _) fun c hc => ⟨0, by simpa⟩⟩
      rw [hzt, Finset.mem_singleton] at hx
      rw [hx]
      exact self_mem_unitsMulZPowers hBV' (hne0 z hzs)
    · -- Two members `z₁, z₂`: they form a regular system of parameters, and the Euclidean
      -- algorithm applies.
      have hts' : tR = sR := Finset.eq_of_subset_of_card_le htsR (by omega)
      obtain ⟨z₁, z₂, -, hz12⟩ := Finset.card_eq_two.1 h2
      have hz₁ : z₁ ∈ sR := hts' ▸ hz12 ▸ Finset.mem_insert_self _ _
      have hz₂ : z₂ ∈ sR := hts' ▸ hz12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hdim : ringKrullDim (centerRing V hBV') = 2 := by
        rw [← hsR.2, ← hts', h2, Nat.cast_ofNat]
      have hv0 : ∀ x ∈ sR, V.valuation (x : K) ≠ 0 := fun x hx =>
        (Valuation.ne_zero_iff _).2 (hne0 x hx)
      obtain ⟨a, b, ha, hb, hab⟩ := hpow _ _ (hv0 z₁ hz₁) (hlt1 z₁ hz₁) (hv0 z₂ hz₂) (hlt1 z₂ hz₂)
      obtain ⟨B', _, hB'V, hBB', hB', s', z, hz, hs', hzs, h₁, h₂, hden₂⟩ :=
        exists_monomial_of_valuation_pow_eq htr.le (a + b) B hBV' hB hdim z₁ z₂ a b
          (by rw [← hsR.1, ← hts', hz12, Finset.coe_pair]) (hne0 z₁ hz₁) (hne0 z₂ hz₂) ha hb
          le_rfl hab
      refine ⟨B', ‹_›, hB'V, hBB', hB', s', z, hz, hs', hzs, fun x hx => ?_, hden₂⟩
      rw [hz12, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [h₁, h₂]
  -- The divisors of powers of `h` in `R` are units of `R'` times powers of `z`.
  have hdiv : ∀ d : centerRing V hBV', d ≠ 0 → ∀ M : ℕ, d ∣ ι (t * g) ^ M →
      (d : K) ∈ unitsMulZPowers hB'V hz := fun d hd M hdM =>
    hdivP _ (fun u => unitsMulZPowers_mono (hBV := hBV') hBB' ⟨u, 0, by simp⟩) htP d hd (N * M)
      (hdM.trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hhdvd M))
  have hdivA : ∀ a : A₀, a ∣ g → (a : K) ∈ unitsMulZPowers hB'V hz := fun a ha =>
    hdiv (ι a) (fun h0 => ne_zero_of_dvd_ne_zero hg0 ha (Subtype.ext (congrArg Subtype.val h0 :))) 1
      (by rw [pow_one]; exact map_dvd ι (ha.trans (dvd_mul_left g t)))
  refine ⟨B', ‹_›, hB'V, hA₀B.trans hBB', hB', s', z, hz, hs', hzs, fun ψ hψ => ?_,
    (hden'.mono_of_mem fun m hm hmP => ?_).trans hden₂⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := hΨg ψ hψ
    rw [div_eq_mul_inv]
    exact mul_mem (hdivA a ha) (inv_mem_unitsMulZPowers (hdivA b hb))
  · -- A denominator `m` with `s h ^ M = m r`, where `r, s ∈ B` and `v(s) = 1`, divides `h ^ M`
    -- in `R`.
    obtain ⟨M, _, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hy1, hxy⟩ := hmP
    have hx : sectionVal l hU x ∈ centerRing V hBV' := mem_centerRing_of_mem ((hmemB _).2 ⟨x, rfl⟩)
    have hy : sectionVal l hU y ∈ centerRing V hBV' := mem_centerRing_of_mem ((hmemB _).2 ⟨y, rfl⟩)
    have hm0 : (⟨m, hm⟩ : A₀) ≠ 0 := fun h0 => by
      have h0' : sectionVal l hU y * ((t * g : A₀) : K) ^ M = 0 := by
        rw [hxy, show m = 0 from congrArg Subtype.val h0, zero_mul]
      rcases mul_eq_zero.1 h0' with h0' | h0'
      · simp [h0'] at hy1
      · exact hh0 (Subtype.ext (pow_eq_zero_iff'.1 h0').1)
    refine hdiv (ι ⟨m, hm⟩) (fun h0 => hm0 (Subtype.ext (congrArg Subtype.val h0 :))) M
      (((isUnit_centerRing_iff ⟨_, hy⟩).2 hy1).dvd_mul_right.1 ⟨⟨_, hx⟩, Subtype.ext ?_⟩)
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, MulMemClass.coe_mul, mul_comm]
    exact hxy

end Singularity
