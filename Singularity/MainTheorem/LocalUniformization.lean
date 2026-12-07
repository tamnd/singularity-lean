/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupMain
import Singularity.MainTheorem.CenterChart
import Singularity.MainTheorem.Corollaries
import Singularity.Scheme.Dimension

/-!
# Local uniformization from the main theorem

This file proves Corollary 22.2.5 of Volume 10, local uniformization for valuations of every rank, under the hypotheses of Theorem 22.1.1. Let `A ⊆ V` be an affine model of `K/k`, with `V` a valuation ring of `K` of any rank, and let `Ψ ⊆ Kˣ` be finite. Write each `ψ ∈ Ψ` as `a_ψ / b_ψ` with `a_ψ, b_ψ ∈ A`, and let `h = ∏ a_ψ b_ψ`. Conclusion (3) of Theorem 22.1.1 for `X = Spec A` and the ideal `(h)` gives a regular blowup `σ : W ⟶ Spec A` on which `h` is a monomial in a regular system of parameters at each point (Step 3 of the book). The valuative criterion gives the center `w` of `V` on `W` (`Singularity.exists_valuationSubring_lift_spec`), and the stalk at `w` is the local ring `R` of an affine model `B` with `A ⊆ B ⊆ V` at the center of `V` (`Singularity.exists_stalk_equiv_centerLocalRing`, Step 4). The ring `R` is factorial, so each `a_ψ` and `b_ψ`, which divide `h`, is a unit times a monomial, and `ψ` is a unit times a Laurent monomial (Step 5).

## Main results

* `IsRegularSystemOfParameters.map_ringEquiv`: a ring isomorphism maps a regular system of parameters to one.
* `IsRegularSystemOfParameters.exists_eq_unit_mul_prod_pow`: a nonzero divisor of a monomial in a regular system of parameters is a unit times a monomial.
* `pullbackIdealAt_ofIdealTop_span`: the inverse image at a point of the ideal sheaf on `Spec R` of one global section.
* `ResolutionConclusionsOver.localUniformization`, `localUniformization_of_statements`: Corollary 22.2.5.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Algebra

variable {S T : Type*} [CommRing S] [CommRing T]

/-- A ring isomorphism of local rings maps a regular system of parameters to a regular system of parameters. -/
theorem IsRegularSystemOfParameters.map_ringEquiv [IsLocalRing S] [IsLocalRing T] (e : S ≃+* T)
    {s : Finset S} (hs : IsRegularSystemOfParameters s) :
    IsRegularSystemOfParameters (s.map e.toEquiv.toEmbedding) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_map, ← map_ringEquiv_maximalIdeal e, ← hs.1, Ideal.map_span]
    rfl
  · rw [Finset.card_map, ← ringKrullDim_eq_of_ringEquiv e, hs.2]

/-- **Divisors of a monomial.** In a regular local ring, let `g` generate the ideal of a monomial `∏ x ^ c(x)` in a subset `t` of a regular system of parameters `s`. Then every nonzero divisor `a` of `g` is a unit times a monomial `∏ x ^ f(x)` in `s`, because the ring is factorial and the members of `s` are prime. -/
theorem IsRegularSystemOfParameters.exists_eq_unit_mul_prod_pow [IsRegularLocalRing S]
    {s t : Finset S} (hs : IsRegularSystemOfParameters s) (hts : t ⊆ s) {c : S → ℕ} {g a : S}
    (hg : Ideal.span {g} = Ideal.span {∏ x ∈ t, x ^ c x}) (ha : a ≠ 0) (hag : a ∣ g) :
    ∃ (v : Sˣ) (f : S → ℕ), a = v * ∏ x ∈ s, x ^ f x := by
  have := Algebra.isDomain_of_isRegularLocalRing S
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing S
  have hdvd : a ∣ (∏ x ∈ s, x) ^ t.sup c := by
    refine hag.trans ((Ideal.span_singleton_eq_span_singleton.1 hg).dvd.trans ?_)
    rw [← Finset.prod_pow]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun x hx => pow_dvd_pow x (Finset.le_sup hx)).trans
      (Finset.prod_dvd_prod_of_subset t s (fun x => x ^ t.sup c) hts)
  obtain ⟨f, v, hv⟩ := OneBlowup.associated_prod_pow_of_dvd (fun x hx => hs.prime hx) ha hdvd
  exact ⟨v⁻¹, f, by rw [← hv, mul_left_comm, Units.inv_mul, mul_one]⟩

/-- **Quotients of monomials.** Let `e : S ≃+* R` identify `S` with a subring `R` of a field `K`, and let `s` be a finite set of nonzero elements of `S`. If `a` and `b` are units times monomials in `s`, then `e a / e b` is a unit of `R` times a Laurent monomial in `e(s)`. -/
theorem exists_div_eq_unit_mul_prod_zpow {K : Type*} [Field K] {R : Subring K} (e : S ≃+* R)
    {s : Finset S} (hs : ∀ x ∈ s, x ≠ 0) {a b : S} {v v' : Sˣ} {f f' : S → ℕ}
    (ha : a = v * ∏ x ∈ s, x ^ f x) (hb : b = v' * ∏ x ∈ s, x ^ f' x) :
    ∃ (w : Rˣ) (E : R → ℤ),
      ((e a : R) : K) / (e b : K) = ((w : R) : K) * ∏ y ∈ s.map e.toEquiv.toEmbedding, (y : K) ^ E y := by
  let φ : S →+* K := R.subtype.comp e.toRingHom
  have h0 : ∀ x ∈ s, φ x ≠ 0 := fun x hx => by simpa [φ] using hs x hx
  refine ⟨Units.map e.toMonoidHom (v * v'⁻¹), fun y => (f (e.symm y) : ℤ) - f' (e.symm y), ?_⟩
  rw [Finset.prod_map]
  change φ a / φ b = φ ↑(v * v'⁻¹) * ∏ x ∈ s, φ x ^ ((f (e.symm (e x)) : ℤ) - f' (e.symm (e x)))
  simp only [RingEquiv.symm_apply_apply]
  have hz : ∏ x ∈ s, φ x ^ ((f x : ℤ) - f' x) = (∏ x ∈ s, φ x ^ f x) / ∏ x ∈ s, φ x ^ f' x := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun x hx => by rw [zpow_sub₀ (h0 x hx), zpow_natCast, zpow_natCast]
  rw [hz, ha, hb, map_mul, map_mul, Units.val_mul, map_mul, map_units_inv, map_prod, map_prod]
  simp only [map_pow]
  ring

end Algebra

/-- The inverse image at `w` of the ideal sheaf on `Spec R` generated by one global section `g` is generated by the image of `g` in the stalk at `w`. -/
theorem pullbackIdealAt_ofIdealTop_span {W : Scheme.{u}} {R : CommRingCat.{u}} (σ : W ⟶ Spec R)
    (g : Γ(Spec R, ⊤)) (w : W) :
    pullbackIdealAt σ (.ofIdealTop (Ideal.span {g})) w =
      Ideal.span {σ.stalkMap w ((Spec R).presheaf.germ ⊤ (σ w) trivial g)} := by
  rw [pullbackIdealAt, stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map, Ideal.map_span,
    Set.image_singleton]
  exact congrArg (fun h : Γ(Spec R, ⊤) ⟶ _ => Ideal.span {(h ≫ σ.stalkMap w).hom g})
    ((Spec R).presheaf.germ_res (U := ⊤) (homOfLE le_top) (σ w) trivial)

namespace ResolutionConclusionsOver

variable {n : ℕ} {k : Type u} [Field k]

/-- Corollary 22.2.5 from the conclusions of Theorem 22.1.1 over `k`. Let `A ⊆ V` be an affine model of `K/k` with `trdeg_k K ≤ n`, where `V` is a valuation ring of `K` of any rank, and let `Ψ` be a finite set of nonzero elements of `K`. Then there are an affine model `B` with `A ⊆ B ⊆ V`, whose local ring `R` at the center of `V` is regular, and a regular system of parameters `s` of `R`, such that each `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in `s`. -/
theorem localUniformization (h : ResolutionConclusionsOver n k) {K : Type u} [Field K]
    [Algebra k K] (hK : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x := by
  have := hA.2
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  -- Step 2: the numerators and denominators of `Ψ`, and their product `g`.
  choose a b hb hab using fun ψ : K => IsFractionRing.div_surjective A ψ
  have ha0 : ∀ ψ ∈ Ψ, a ψ ≠ 0 := fun ψ hψ h0 =>
    hΨ ψ hψ (by rw [← hab ψ, h0, map_zero, zero_div])
  let g : A := ∏ ψ ∈ Ψ, a ψ * b ψ
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun ψ hψ =>
    mul_ne_zero (ha0 ψ hψ) (nonZeroDivisors.ne_zero (hb ψ))
  have hag : ∀ ψ ∈ Ψ, a ψ ∣ g ∧ b ψ ∣ g := fun ψ hψ =>
    ⟨(dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ hψ),
      (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ hψ)⟩
  -- Step 1: the variety `Spec A` and the ideal sheaf `I` of `g`.
  let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IsVariety (Spec (.of A)) f :=
    ⟨inferInstance, HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hft),
      inferInstance, inferInstance⟩
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have := Reduction.isNoetherian_of_isVariety f
  have hX : topologicalKrullDim (Spec (.of A)) ≤ n := by
    rw [show topologicalKrullDim (Spec (.of A)) = ringKrullDim A from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A, ringKrullDim_eq_toENat_trdeg k A,
      ← trdeg_eq_of_isFractionRing k A K]
    exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_natCast.mpr hK)
  let g' : Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv g
  have hg' : g' ≠ 0 := fun h0 => hg0 (by
    rw [← Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of A)) g]
    exact (congrArg _ h0).trans (map_zero _))
  let I : (Spec (.of A)).IdealSheafData := .ofIdealTop (Ideal.span {g'})
  have hI : interior (I.support : Set (Spec (.of A))) = ∅ := by
    have hne : ((Spec (.of A)).basicOpen g' : Set (Spec (.of A))).Nonempty :=
      (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 ((basicOpen_eq_bot_iff g').not.2 hg')
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton, interior_compl, ((Spec (.of A)).basicOpen g').isOpen.dense
        hne |>.closure_eq, Set.compl_univ]
  -- Step 3: the blowup, from conclusion (3) of Theorem 22.1.1 for the boundary `V(g) ∪ Sing X`.
  let Z : TopologicalSpace.Closeds (Spec (.of A)) :=
    ⟨(I.support : Set (Spec (.of A))) ∪ (regularLocus (Spec (.of A)))ᶜ,
      I.support.isClosed.union (regularLocus_isOpen_of_field _ f).isClosed_compl⟩
  have hZ : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set (Spec (.of A))) =
      (I.support : Set (Spec (.of A))) ∪ (regularLocus (Spec (.of A)))ᶜ := by
    simp [Z]
  have hint : interior ((I.support : Set (Spec (.of A))) ∪ (regularLocus (Spec (.of A)))ᶜ) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty I.support.isClosed
      (interior_compl_regularLocus_of_isReduced _), hI]
  obtain ⟨W, σ, J, hJ, -, D, -, -, hmono⟩ := h.monomial _ f hX _ (hZ ▸ Set.subset_union_right)
    (hZ ▸ hint) I (hZ ▸ Set.subset_union_left)
  have := hJ.isIntegral (hZ ▸ hint)
  have := hJ.isBlowup.isIso_restrict_supportCompl
  have := hJ.isBlowup.isProper
  -- Step 4: the center `w` of `V` on `W`, and its local ring.
  have hO := hJ.nonempty_supportCompl (hZ ▸ hint)
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift_spec σ hO V fun x => hAV x x.2
  obtain ⟨B, R, e, hAB, hB, hBV, hR, he⟩ := exists_stalk_equiv_centerLocalRing hA hO hl
  have hreg := hJ.regular (l (closedPoint V))
  have hRreg : IsRegularLocalRing R := .of_ringEquiv e
  -- Step 5: the monomials.
  obtain ⟨s, hs, t, hts, -, c, hc⟩ := hmono (l (closedPoint V))
  rw [pullbackIdealAt_ofIdealTop_span] at hc
  let ι : A →+* W.presheaf.stalk (l (closedPoint V)) := (σ.stalkMap _).hom.comp
    (((Spec (.of A)).presheaf.germ ⊤ _ trivial).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hι : ∀ x : A, ((e (ι x) : R) : K) = x := fun x =>
    (he _).trans (by rw [Iso.inv_hom_id_apply])
  have hι0 : ∀ x : A, x ≠ 0 → ι x ≠ 0 := fun x hx h0 =>
    hx (Subtype.ext (by rw [← hι x, h0, map_zero]; rfl))
  refine ⟨B, R, hAB, hB, hBV, hR, hRreg, s.map e.toEquiv.toEmbedding, hs.map_ringEquiv e,
    fun ψ hψ => ?_⟩
  obtain ⟨v, fa, hfa⟩ := hs.exists_eq_unit_mul_prod_pow hts hc (hι0 _ (ha0 ψ hψ))
    (map_dvd ι (hag ψ hψ).1)
  obtain ⟨v', fb, hfb⟩ := hs.exists_eq_unit_mul_prod_pow hts hc
    (hι0 _ (nonZeroDivisors.ne_zero (hb ψ))) (map_dvd ι (hag ψ hψ).2)
  obtain ⟨w, E, hE⟩ := exists_div_eq_unit_mul_prod_zpow e (fun x hx => (hs.prime hx).ne_zero)
    hfa hfb
  refine ⟨w, E, ?_⟩
  rw [← hE, hι, hι]
  exact (hab ψ).symm

end ResolutionConclusionsOver

/-- Corollary 22.2.5, local uniformization. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `K/k` be a function field with `trdeg_k K ≤ n`, let `V` be a valuation ring of `K` of any rank with `k ⊆ V`, and let `A ⊆ V` be a finitely generated `k`-subalgebra with fraction field `K`.

1. There is a finitely generated `A`-algebra `B ⊆ V` with fraction field `K` whose local ring `B_{𝔪_V ∩ B}` at the centre of `V` is regular.
2. For every finite set `Ψ ⊆ Kˣ`, the algebra `B` in (1) can be chosen so that, for some regular system of parameters `z_1, …, z_d` of `R = B_{𝔪_V ∩ B}`, every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in `z_1, …, z_d`.

The statement gives (2), and (1) is its case `Ψ = ∅`. The algebra `A` is an affine model (`IsAffineModel`), so `K` is a function field over `k`, and `k ⊆ A ⊆ V`; these hypotheses of the book are not repeated. The algebra `B` is an affine model of `K/k` with `A ⊆ B`, which is the same as a finitely generated `A`-algebra with fraction field `K`. The local ring `R` is a subring of `K`, as in `RankOneMonomializationOver`. The monomials are in the whole regular system of parameters, the weaker form of Statement M of Section 8.3, as the book remarks. As in `resolution_of_statements`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`) are a named hypothesis, and `k` may be any field. -/
theorem localUniformization_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k) {K : Type u} [Field K]
    [Algebra k K] (hK : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x :=
  (resolution_of_statements k h hin).localUniformization hK V A hA hAV Ψ hΨ

end Singularity
