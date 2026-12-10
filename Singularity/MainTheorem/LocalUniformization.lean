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

* `IsRegularSystemOfParameters.exists_eq_unit_mul_prod_pow`: a nonzero divisor of a monomial in part of a regular system of parameters is a unit times a monomial in that part.
* `exists_monomial_of_isIso_over`: the conclusion of Statement M from a regular model on which a common multiple of the numerators and denominators divides a monomial at each point, Steps 4 and 5 of the proof of Corollary 22.2.5.
* `pullbackIdealAt_ofIdealTop_span`: the inverse image at a point of the ideal sheaf on `Spec R` of one global section.
* `ResolutionConclusionsOver.localUniformization`, `localUniformization_of_statements`: Corollary 22.2.5.
* `localUniformization_of_statements_charP`: Corollary 22.2.5 in characteristic `p`, with no `hin`, from `OneBlowup.OneBlowupInputs.of_charP`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Algebra

variable {S T : Type*} [CommRing S] [CommRing T]

/-- If `g` generates the ideal of a monomial `∏ x ^ c(x)` in a subset `t` of `s`, then `g` divides a power of the product of `s`. -/
theorem dvd_prod_pow_of_span_eq {s t : Finset S} (hts : t ⊆ s) {c : S → ℕ} {g : S}
    (hg : Ideal.span {g} = Ideal.span {∏ x ∈ t, x ^ c x}) : g ∣ (∏ x ∈ s, x) ^ t.sup c := by
  refine (Ideal.mem_span_singleton.1
    (hg ▸ Ideal.mem_span_singleton_self (∏ x ∈ t, x ^ c x))).trans ?_
  rw [← Finset.prod_pow]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun x hx => pow_dvd_pow x (Finset.le_sup hx)).trans
    (Finset.prod_dvd_prod_of_subset t s (fun x => x ^ t.sup c) hts)

/-- **Divisors of a monomial.** In a regular local ring, every nonzero divisor `a` of a power of the product of a subset `t` of a regular system of parameters is a unit times a monomial `∏ x ^ f(x)` in `t`, because the ring is factorial and the members of `s` are prime. -/
theorem IsRegularSystemOfParameters.exists_eq_unit_mul_prod_pow [IsRegularLocalRing S]
    {s t : Finset S} (hs : IsRegularSystemOfParameters s) (hts : t ⊆ s) {a : S} (ha : a ≠ 0)
    {N : ℕ} (hdvd : a ∣ (∏ x ∈ t, x) ^ N) : ∃ (v : Sˣ) (f : S → ℕ), a = v * ∏ x ∈ t, x ^ f x := by
  have := Algebra.isDomain_of_isRegularLocalRing S
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing S
  obtain ⟨f, v, hv⟩ := OneBlowup.associated_prod_pow_of_dvd (fun x hx => hs.prime (hts hx)) ha
    hdvd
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

/-- **A common multiple of numerators and denominators.** Let `A` be a domain with fraction field `K`, and let `Ψ` be a finite set of nonzero elements of `K`. Then there is a nonzero `g ∈ A` such that each `ψ ∈ Ψ` is a quotient `a / b` of divisors `a` and `b` of `g`: take for `g` the product of the numerators and the denominators. -/
theorem exists_forall_eq_div_of_dvd {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ g : A, g ≠ 0 ∧ ∀ ψ ∈ Ψ, ∃ a b : A, a ∣ g ∧ b ∣ g ∧
      ψ = algebraMap A K a / algebraMap A K b := by
  choose a b hb hab using fun ψ : K => IsFractionRing.div_surjective A ψ
  have ha0 : ∀ ψ ∈ Ψ, a ψ ≠ 0 := fun ψ hψ h0 =>
    hΨ ψ hψ (by rw [← hab ψ, h0, map_zero, zero_div])
  refine ⟨∏ ψ ∈ Ψ, a ψ * b ψ, Finset.prod_ne_zero_iff.2 fun ψ hψ =>
    mul_ne_zero (ha0 ψ hψ) (nonZeroDivisors.ne_zero (hb ψ)), fun ψ hψ =>
    ⟨a ψ, b ψ, (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ hψ),
      (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ hψ), (hab ψ).symm⟩⟩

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

/-- **Statement M from a regular model.** Let `A ⊆ V` be an affine model of `K/k`, where `V` is a valuation ring of `K` of any rank, let `g ∈ A` be nonzero, and let `Ψ` be a finite set of quotients of divisors of `g`. Let `σ : W ⟶ Spec A` be a universally closed morphism of finite type from a regular integral scheme that is an isomorphism over a nonempty open set. Assume that at each point of `W` the image of `g` divides a power of the product of a regular system of parameters. Then the conclusion of Statement M holds for `A`, `V` and `Ψ`.

This is Steps 4 and 5 of the proof of Corollary 22.2.5 and Step 3 of the proof of Proposition 22.3.2. The center `w` of `V` on `W` exists by the valuative criterion (`exists_valuationSubring_lift_spec`), and the stalk at `w` is the local ring `R` of an affine model `B` with `A ⊆ B ⊆ V` at the center of `V` (`exists_stalk_equiv_centerLocalRing`). The ring `R` is factorial, so the divisors of `g` are units times monomials (`IsRegularSystemOfParameters.exists_eq_unit_mul_prod_pow`), and their quotients are units times Laurent monomials. -/
theorem exists_monomial_of_isIso_over {k K : Type u} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) {A : Subalgebra k K} (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V)
    {Ψ : Finset K} {g : A} (hg : g ≠ 0)
    (hΨ : ∀ ψ ∈ Ψ, ∃ a b : A, a ∣ g ∧ b ∣ g ∧ ψ = algebraMap A K a / algebraMap A K b)
    {W : Scheme.{u}} (σ : W ⟶ Spec (.of A)) [IsIntegral W] [LocallyOfFiniteType σ]
    [UniversallyClosed σ] {U : (Spec (.of A)).Opens} [IsIso (σ ∣_ U)]
    (hU : (U : Set (Spec (.of A))).Nonempty) (hreg : IsRegularScheme W)
    (hmono : ∀ w : W, ∃ (s : Finset (W.presheaf.stalk w)) (N : ℕ), IsRegularSystemOfParameters s ∧
      σ.stalkMap w ((Spec (.of A)).presheaf.germ ⊤ (σ w) trivial ((Scheme.ΓSpecIso (.of A)).inv g)) ∣
        (∏ x ∈ s, x) ^ N) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x := by
  have := hA.2
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift_spec σ hU V fun x => hAV x x.2
  obtain ⟨⟨U', hU'⟩, hw⟩ := exists_affineOpens_mem (l (closedPoint V))
  obtain ⟨B, R, e, hAB, hB, hBV, hR, -, he⟩ := exists_stalk_equiv_centerLocalRing hA hU hl hU' hw
  have := hreg (l (closedPoint V))
  obtain ⟨s, N, hs, hdvd⟩ := hmono (l (closedPoint V))
  let ι : A →+* W.presheaf.stalk (l (closedPoint V)) := (σ.stalkMap _).hom.comp
    (((Spec (.of A)).presheaf.germ ⊤ _ trivial).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hι : ∀ x : A, ((e (ι x) : R) : K) = x := fun x =>
    (he _).trans (by rw [Iso.inv_hom_id_apply])
  have hι0 : ∀ x : A, x ∣ g → ι x ≠ 0 := fun x hx h0 =>
    hg (zero_dvd_iff.1 ((show x = 0 from Subtype.ext (by rw [← hι x, h0, map_zero]; rfl)) ▸ hx))
  have hRreg : IsRegularLocalRing R := .of_ringEquiv e
  refine ⟨B, R, hAB, hB, hBV, hR, hRreg, s.map e.toEquiv.toEmbedding, hs.map_ringEquiv e,
    fun ψ hψ => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hΨ ψ hψ
  obtain ⟨v, fa, hfa⟩ := hs.exists_eq_unit_mul_prod_pow subset_rfl (hι0 a ha) ((map_dvd ι ha).trans hdvd)
  obtain ⟨v', fb, hfb⟩ := hs.exists_eq_unit_mul_prod_pow subset_rfl (hι0 b hb) ((map_dvd ι hb).trans hdvd)
  obtain ⟨w, E, hE⟩ := exists_div_eq_unit_mul_prod_zpow e (fun x hx => (hs.prime hx).ne_zero)
    hfa hfb
  refine ⟨w, E, ?_⟩
  rw [← hE, hι, hι]
  rfl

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
  -- Step 2: a common multiple `g` of the numerators and denominators of `Ψ`.
  obtain ⟨g, hg0, hΨg⟩ := exists_forall_eq_div_of_dvd (A := A) Ψ hΨ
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
  -- Steps 4 and 5: the center of `V` on `W`, and the monomials.
  refine exists_monomial_of_isIso_over V hA hAV hg0 hΨg σ (hJ.nonempty_supportCompl (hZ ▸ hint))
    hJ.regular fun w => ?_
  obtain ⟨s, hs, t, hts, -, c, hc⟩ := hmono w
  rw [pullbackIdealAt_ofIdealTop_span] at hc
  exact ⟨s, t.sup c, hs, dvd_prod_pow_of_span_eq hts hc⟩

end ResolutionConclusionsOver

/-- Corollary 22.2.5, local uniformization. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `K/k` be a function field with `trdeg_k K ≤ n`, let `V` be a valuation ring of `K` of any rank with `k ⊆ V`, and let `A ⊆ V` be a finitely generated `k`-subalgebra with fraction field `K`.

1. There is a finitely generated `A`-algebra `B ⊆ V` with fraction field `K` whose local ring `B_{𝔪_V ∩ B}` at the centre of `V` is regular.
2. For every finite set `Ψ ⊆ Kˣ`, the algebra `B` in (1) can be chosen so that, for some regular system of parameters `z_1, …, z_d` of `R = B_{𝔪_V ∩ B}`, every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in `z_1, …, z_d`.

The statement gives (2), and (1) is its case `Ψ = ∅`. The algebra `A` is an affine model (`IsAffineModel`), so `K` is a function field over `k`, and `k ⊆ A ⊆ V`; these hypotheses of the book are not repeated. The algebra `B` is an affine model of `K/k` with `A ⊆ B`, which is the same as a finitely generated `A`-algebra with fraction field `K`. The local ring `R` is a subring of `K`, as in `RankOneMonomializationOver`. The monomials are in the whole regular system of parameters, the weaker form of Statement M of Section 8.3, as the book remarks. As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis. -/
theorem localUniformization_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p) {K : Type u} [Field K] [Algebra k K]
    (hK : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x :=
  (resolution_of_statements k hk h hin).localUniformization hK V A hA hAV Ψ hΨ

/-- Corollary 22.2.5 in characteristic `p`: `localUniformization_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem localUniformization_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k)
    {K : Type u} [Field K] [Algebra k K]
    (hK : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x :=
  localUniformization_of_statements k hk h (.of_charP p) hK V A hA hAV Ψ hΨ

end Singularity
