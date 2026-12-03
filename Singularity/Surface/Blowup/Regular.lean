/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Exceptional
import Singularity.Surface.Blowup.Chart
import Singularity.Statements.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The blowup of a regular local ring at its maximal ideal

Handbook: Volume 4, Section 1.1 (Blowups).

This file proves Volume 4, Theorem 1.1.7, parts 1 and 2 of the handbook for the base `X = Spec R`, where `R` is a regular local ring. This is step B4.4 of the milestone tamnd/singularity#5. Let `𝔪` be the maximal ideal of `R`, let `κ = R/𝔪`, and let `X' = Proj S` be the blowup of `Spec R` along `𝔪` (`Singularity.Algebra.blowupScheme`), with `S = ⊕ 𝔪^n t^n`.

Part 1 says that `X'` is regular. Each point of `X'` lies in a chart `D₊(x t) ≅ Spec R[𝔪/x]` with `x ∈ 𝔪 \ 𝔪²`, because these elements generate `𝔪`. The ring `R[𝔪/x]` is regular by `Singularity.Algebra.isRegularRing_blowupChart`, and an open immersion keeps the local rings. The proof does not need `dim R = 2`.

Part 2 says that the exceptional divisor `E` is the projective line over `κ`. The ideal sheaf of `E` is `𝔪 O_X'` (`Singularity.Algebra.exceptionalIdealSheaf`). Thus `E` is `Proj` of the graded ring `S / 𝔪 S`, the homogeneous coordinate ring of `E`. We prove that `S / 𝔪 S` is the polynomial ring `κ[X_0, ..., X_d]` when `dim R = d + 1`, with `X_i` the class of `g_i t` for generators `g_0, ..., g_d` of `𝔪`. For `dim R = 2` this is `κ[X_0, X_1]`, the homogeneous coordinate ring of `ℙ¹_κ`. On the chart of `x`, the ring of `E` is `R[𝔪/x] / (x) ≅ κ[T_1, ..., T_d]`, the affine space over `κ`.

## Main results

* `Singularity.isRegularScheme_spec_of_isRegularRing`: the spectrum of a regular ring is a regular scheme.
* `Singularity.Algebra.exists_mem_blowupSchemeChartOpen`: if `I = (x_i)`, each point of the blowup lies in one of the open sets `D₊(x_i t)`.
* `Singularity.Algebra.isRegularScheme_blowupScheme_of_span`: if `I = (x_i)` and each chart `A[I/x_i]` is a regular ring, then the blowup is a regular scheme.
* `Singularity.Algebra.span_maximalIdeal_diff_sq`: in a Noetherian local ring, the elements of `𝔪 \ 𝔪²` generate `𝔪`.
* `Singularity.Algebra.isRegularScheme_blowupScheme_maximalIdeal`: the blowup of a regular local ring at its maximal ideal is a regular scheme (part 1, in each dimension).
* `Singularity.Algebra.reesExceptionalIdeal`: the ideal `𝔪 S` of the Rees algebra.
* `Singularity.Algebra.coeff_mem_pow_succ_of_mem_reesExceptionalIdeal`: the coefficient of `t^n` of an element of `I S` is in `I^(n+1)`.
* `Singularity.Algebra.coeff_aeval_monomial_one`: the coefficient of `t^n` of `F(g_0 t, ..., g_d t)` is `F_n(g)`, where `F_n` is the homogeneous part of degree `n` of `F`.
* `Singularity.Algebra.reesAeval_surjective`: if `I = (g_i)`, the elements `g_i t` generate `S` as an `A`-algebra.
* `Singularity.Algebra.reesExceptionalEquiv`: if `dim R = d + 1` and `g_0, ..., g_d` generate `𝔪`, then `S / 𝔪 S ≅ κ[X_0, ..., X_d]`.
* `Singularity.Algebra.reesExceptionalEquiv_mk_reesDegOne`: this isomorphism sends the class of `g_i t` to `X_i`, so it respects the grading.
* `Singularity.Algebra.idealChartMaximalQuotientEquiv`: on the chart of `x`, `R[𝔪/x] / (x) ≅ κ[T_1, ..., T_d]`.
* `Singularity.Algebra.blowupScheme_maximalIdeal_of_dim_two`: Theorem 1.1.7, parts 1 and 2, for a regular local ring of dimension 2: the blowup is regular, and `S / 𝔪 S ≅ κ[X_0, X_1]`.

## What is not proved

We do not prove that the closed subscheme `E` of `Proj S` is isomorphic to the scheme `Proj (S / 𝔪 S)`, and so we do not state `E ≅ ℙ¹_κ` as an isomorphism of schemes. Mathlib has `Proj` of a graded ring and the closed subscheme of an ideal sheaf, but it has no theorem that identifies the closed subscheme of `Proj S` cut out by a homogeneous ideal `J` with `Proj (S / J)`. Mathlib also has no grading on a quotient of a graded ring by a homogeneous ideal. So part 2 is proved in algebraic form: the homogeneous coordinate ring of `E` is `κ[X_0, X_1]`, and the ring of `E` on each chart is `κ[T]`. Part 3 of Theorem 1.1.7 (the conormal sheaf) is not in this file. We treat only the base `Spec R` of a local ring; the reduction of Step 0 of the handbook proof from a scheme to its local ring is not in Lean.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.7 and V.3.
* [Mat89] H. Matsumura, Commutative Ring Theory, Cambridge University Press, 1989, Theorem 14.4.
* [Stacks] The Stacks project, Tags 0AGQ and 0AGR.
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

namespace Singularity

/-- The spectrum of a regular ring is a regular scheme: its local rings are the localizations of the ring at its primes. -/
theorem isRegularScheme_spec_of_isRegularRing (R : CommRingCat.{u}) [IsRegularRing R] :
    IsRegularScheme (Spec R) := by
  intro x
  have : IsRegularLocalRing (Localization.AtPrime (show PrimeSpectrum R from x).asIdeal) :=
    inferInstance
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm

end Singularity

namespace Singularity.Algebra

/-! ### The blowup is regular if its charts are regular -/

section Cover

variable {A : Type u} [CommRing A]

/-- Let `I = (x_i)`. Each point of the blowup of `Spec A` along `I` lies in one of the open sets `D₊(x_i t)`. -/
theorem exists_mem_blowupSchemeChartOpen {ι : Type*} {I : Ideal A} (x : ι → A)
    (hI : Ideal.span (Set.range x) = I) (p : blowupScheme I) :
    ∃ i, ∃ hx : x i ∈ I, p ∈ blowupSchemeChartOpen hx := by
  subst hI
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_blowupSchemeChartOpen_eq_top x).ge (Set.mem_univ p))
  exact ⟨i, _, hi⟩

/-- Let `I = (x_i)`, and assume that each chart `A[I/x_i]` is a regular ring. Then the blowup of `Spec A` along `I` is a regular scheme. -/
theorem isRegularScheme_blowupScheme_of_span {ι : Type*} {I : Ideal A} (x : ι → A)
    (hI : Ideal.span (Set.range x) = I) (hreg : ∀ i, IsRegularRing (idealChart I (x i))) :
    IsRegularScheme (blowupScheme I) := by
  intro p
  obtain ⟨i, hx, hp⟩ := exists_mem_blowupSchemeChartOpen x hI p
  have hp' : p ∈ (blowupSchemeChartι hx).opensRange := by
    rw [opensRange_blowupSchemeChartι]
    exact hp
  obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp'
  have : IsRegularRing (CommRingCat.of (idealChart I (x i))) := hreg i
  have := isRegularScheme_spec_of_isRegularRing (CommRingCat.of (idealChart I (x i))) q
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((blowupSchemeChartι hx).stalkMap q)).commRingCatIsoToRingEquiv.symm

end Cover

/-! ### The blowup of a regular local ring is regular -/

section Local

variable {R : Type u} [CommRing R]

/-- In a Noetherian local ring, the elements of `𝔪 \ 𝔪²` generate `𝔪`. If `a ∈ 𝔪²` and `s ∈ 𝔪 \ 𝔪²`, then `a = (a + s) - s` with `a + s ∈ 𝔪 \ 𝔪²`. If `𝔪 \ 𝔪²` is empty, then `𝔪 = 𝔪²`, and `𝔪 = 0` by the lemma of Nakayama. -/
theorem span_maximalIdeal_diff_sq [IsLocalRing R] [IsNoetherianRing R] :
    Ideal.span {a : R | a ∈ maximalIdeal R ∧ a ∉ maximalIdeal R ^ 2} = maximalIdeal R := by
  apply le_antisymm
  · rw [Ideal.span_le]
    exact fun a ha => ha.1
  · intro a ha
    by_cases hs : ∃ s, s ∈ maximalIdeal R ∧ s ∉ maximalIdeal R ^ 2
    · obtain ⟨s, hs, hs2⟩ := hs
      by_cases ha2 : a ∈ maximalIdeal R ^ 2
      · have has : a + s ∉ maximalIdeal R ^ 2 := by
          intro h
          have h' := Ideal.sub_mem _ h ha2
          rw [add_sub_cancel_left] at h'
          exact hs2 h'
        have h1 : a + s ∈ Ideal.span {a : R | a ∈ maximalIdeal R ∧ a ∉ maximalIdeal R ^ 2} :=
          Ideal.subset_span ⟨Ideal.add_mem _ ha hs, has⟩
        have h2 : s ∈ Ideal.span {a : R | a ∈ maximalIdeal R ∧ a ∉ maximalIdeal R ^ 2} :=
          Ideal.subset_span ⟨hs, hs2⟩
        have h3 := Ideal.sub_mem _ h1 h2
        rwa [add_sub_cancel_right] at h3
      · exact Ideal.subset_span ⟨ha, ha2⟩
    · simp only [not_exists, not_and, not_not] at hs
      have hle : maximalIdeal R ≤ maximalIdeal R • maximalIdeal R := by
        rw [Ideal.smul_eq_mul, ← sq]
        exact fun b hb => hs b hb
      have hbot : maximalIdeal R = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
          (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson ⊥)
      rw [hbot] at ha
      rw [(Submodule.mem_bot R).mp ha]
      exact Ideal.zero_mem _

/-- The chart `R[𝔪/x]` of `Singularity.idealChart` is the chart `R[𝔪/x]` of `Singularity.Algebra.blowupChart`: both are the `R`-subalgebra of `R_x` generated by the fractions `a/x` with `a ∈ 𝔪`. -/
theorem idealChart_maximalIdeal_eq_blowupChart [IsLocalRing R] (x : R) :
    idealChart (maximalIdeal R) x = blowupChart R x :=
  rfl

/-- Let `R` be a regular local ring and let `x ∈ 𝔪 \ 𝔪²`. Then the chart `R[𝔪/x]` of the blowup is a regular ring. This is `Singularity.Algebra.isRegularRing_blowupChart` (step B1.1) for `Singularity.idealChart`. -/
theorem isRegularRing_idealChart_maximalIdeal [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    IsRegularRing (idealChart (maximalIdeal R) x) :=
  have := isRegularRing_blowupChart hx hx2
  IsRegularRing.of_ringEquiv
    (Subalgebra.equivOfEq _ _ (idealChart_maximalIdeal_eq_blowupChart x).symm).toRingEquiv

/-- Volume 4, Theorem 1.1.7, part 1 of the handbook, for the base `Spec R`. The blowup of a regular local ring `R` at its maximal ideal is a regular scheme. Each point lies in a chart `Spec R[𝔪/x]` with `x ∈ 𝔪 \ 𝔪²`, and this chart is regular. The statement holds in each dimension. -/
theorem isRegularScheme_blowupScheme_maximalIdeal [IsRegularLocalRing R] :
    IsRegularScheme (blowupScheme (maximalIdeal R)) :=
  isRegularScheme_blowupScheme_of_span
    (Subtype.val : {a : R // a ∈ maximalIdeal R ∧ a ∉ maximalIdeal R ^ 2} → R)
    (by rw [Subtype.range_coe_subtype]; exact span_maximalIdeal_diff_sq)
    (fun i => isRegularRing_idealChart_maximalIdeal i.2.1 i.2.2)

end Local

/-! ### The homogeneous coordinate ring of the exceptional divisor -/

section Rees

variable {A : Type u} [CommRing A]

/-- The ideal `I S` of the Rees algebra `S = ⊕ I^n t^n`. The quotient `S / I S` is the homogeneous coordinate ring of the exceptional divisor `E` of the blowup along `I`. -/
noncomputable abbrev reesExceptionalIdeal (I : Ideal A) : Ideal (reesAlgebra I) :=
  I.map (algebraMap A (reesAlgebra I))

/-- The coefficient of `t^n` of an element of `I S` is in `I^(n+1)`. -/
theorem coeff_mem_pow_succ_of_mem_reesExceptionalIdeal {I : Ideal A} {z : reesAlgebra I}
    (hz : z ∈ reesExceptionalIdeal I) : ∀ n, (z : Polynomial A).coeff n ∈ I ^ (n + 1) := by
  change z ∈ Ideal.span (algebraMap A (reesAlgebra I) '' (I : Set A)) at hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, ha, rfl⟩ := hw
    intro n
    rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, Polynomial.coeff_C]
    split_ifs with h
    · rw [h, zero_add, pow_one]
      exact ha
    · exact Ideal.zero_mem _
  | zero =>
    intro n
    rw [Subalgebra.coe_zero, Polynomial.coeff_zero]
    exact Ideal.zero_mem _
  | add w v _ _ hw hv =>
    intro n
    rw [Subalgebra.coe_add, Polynomial.coeff_add]
    exact Ideal.add_mem _ (hw n) (hv n)
  | smul r w _ hw =>
    intro n
    rw [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have h := Ideal.mul_mem_mul ((mem_reesAlgebra_iff I _).mp r.2 p.1) (hw p.2)
    rwa [← pow_add, ← add_assoc, Finset.mem_antidiagonal.mp hp] at h

variable {σ : Type*}

/-- The value of a monomial at the elements `g_i t` of `A[t]`. -/
theorem aeval_monomial_one_monomial (g : σ → A) (s : σ →₀ ℕ) (c : A) :
    aeval (fun i => Polynomial.monomial 1 (g i)) (monomial s c) =
      Polynomial.C (c * s.prod fun i e => g i ^ e) * Polynomial.X ^ s.degree := by
  have hg : (fun i => Polynomial.monomial 1 (g i)) = fun i => Polynomial.C (g i) * Polynomial.X :=
    funext fun i => Polynomial.C_mul_X_eq_monomial.symm
  rw [hg, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.degree_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul,
    map_prod, map_pow]
  ring

/-- The coefficient of `t^n` of `F(g_0 t, ..., g_d t)` is `F_n(g)`, where `F_n` is the homogeneous part of degree `n` of `F`. -/
theorem coeff_aeval_monomial_one (g : σ → A) (F : MvPolynomial σ A) (n : ℕ) :
    (aeval (fun i => Polynomial.monomial 1 (g i)) F).coeff n =
      aeval g (homogeneousComponent n F) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [F.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial_one_monomial, Polynomial.coeff_C_mul_X_pow, aeval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h : s.degree = n
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

variable {I : Ideal A} {g : σ → A}

/-- Let each `g_i` be in `I`. The map `A[X_i] → S` of `A`-algebras that sends `X_i` to `g_i t`. -/
noncomputable def reesAeval (hg : ∀ i, g i ∈ I) : MvPolynomial σ A →ₐ[A] reesAlgebra I :=
  aeval fun i => reesDegOne (hg i)

theorem coe_reesAeval (hg : ∀ i, g i ∈ I) (F : MvPolynomial σ A) :
    (reesAeval hg F : Polynomial A) = aeval (fun i => Polynomial.monomial 1 (g i)) F := by
  rw [← Subalgebra.val_apply, reesAeval, comp_aeval_apply]
  rfl

/-- Let `I = (g_i)`. The elements `g_i t` generate the Rees algebra `S` of `I` as an `A`-algebra. -/
theorem reesAeval_surjective (hI : I = Ideal.span (Set.range g)) (hg : ∀ i, g i ∈ I) :
    Function.Surjective (reesAeval hg) := by
  rintro ⟨z, hz⟩
  have hle : (reesAlgebra I : Set (Polynomial A)) ⊆
      Algebra.adjoin A (Set.range fun i => Polynomial.monomial 1 (g i)) := by
    rw [← adjoin_monomial_eq_reesAlgebra, hI, ← Ideal.submodule_span_eq, Submodule.map_span,
      Algebra.adjoin_span, ← Set.range_comp]
    exact fun _ h => h
  have hz' := hle hz
  rw [SetLike.mem_coe, Algebra.adjoin_range_eq_range_aeval] at hz'
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).mp hz'
  exact ⟨F, Subtype.ext ((coe_reesAeval hg F).trans hF)⟩

end Rees

section Exceptional

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ} {g : Fin (d + 1) → R}

/-- Let `R` be a regular local ring of dimension `d + 1`, and let `g_0, ..., g_d` generate `𝔪`. If `F(g_0 t, ..., g_d t) ∈ 𝔪 S`, then each coefficient of `F` is in `𝔪`. This is the theorem that the associated graded ring of `R` is a polynomial ring ([Mat89, Theorem 14.4]), in the form of `Singularity.Algebra.coeff_mem_maximalIdeal_of_aeval_mem_pow`. -/
theorem coeff_mem_maximalIdeal_of_reesAeval_mem (hd : ringKrullDim R = (d + 1 : ℕ))
    (hg : maximalIdeal R = Ideal.span (Set.range g)) (hgm : ∀ i, g i ∈ maximalIdeal R)
    {F : MvPolynomial (Fin (d + 1)) R} (hF : reesAeval hgm F ∈ reesExceptionalIdeal (maximalIdeal R))
    (s : Fin (d + 1) →₀ ℕ) : F.coeff s ∈ maximalIdeal R := by
  have h1 := coeff_mem_pow_succ_of_mem_reesExceptionalIdeal hF s.degree
  rw [coe_reesAeval, coeff_aeval_monomial_one] at h1
  have h2 := coeff_mem_maximalIdeal_of_aeval_mem_pow hd hg
    (homogeneousComponent_isHomogeneous s.degree F) h1 s
  rwa [coeff_homogeneousComponent, ite_eq_left rfl] at h2

/-- If `𝔪 = (g_0, ..., g_d)`, then each `g_i` is in `𝔪`. -/
theorem mem_maximalIdeal_of_span_eq (hg : maximalIdeal R = Ideal.span (Set.range g))
    (i : Fin (d + 1)) : g i ∈ maximalIdeal R :=
  hg ▸ Ideal.subset_span ⟨i, rfl⟩

/-- The map `R[X_0, ..., X_d] → S / 𝔪 S` that sends `X_i` to the class of `g_i t`. -/
noncomputable def reesExceptionalHom (hgm : ∀ i, g i ∈ maximalIdeal R) :
    MvPolynomial (Fin (d + 1)) R →+* reesAlgebra (maximalIdeal R) ⧸
      reesExceptionalIdeal (maximalIdeal R) :=
  (Ideal.Quotient.mk _).comp (reesAeval hgm).toRingHom

/-- The kernel of `R[X_0, ..., X_d] → S / 𝔪 S` is `𝔪 R[X_0, ..., X_d]`, the kernel of the reduction `R[X_0, ..., X_d] → κ[X_0, ..., X_d]`. -/
theorem ker_reesExceptionalHom (hd : ringKrullDim R = (d + 1 : ℕ))
    (hg : maximalIdeal R = Ideal.span (Set.range g)) (hgm : ∀ i, g i ∈ maximalIdeal R) :
    RingHom.ker (reesExceptionalHom hgm) = RingHom.ker (MvPolynomial.map (residue R)) := by
  ext F
  rw [ker_map, ker_residue, MvPolynomial.mem_map_C_iff, RingHom.mem_ker, reesExceptionalHom,
    RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h s => coeff_mem_maximalIdeal_of_reesAeval_mem hd hg hgm h s, fun h => ?_⟩
  change reesAeval hgm F ∈ _
  rw [F.as_sum, map_sum]
  refine Ideal.sum_mem _ fun s _ => ?_
  rw [reesAeval, aeval_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h s))

/-- If `𝔪 = (g_0, ..., g_d)`, the map `R[X_0, ..., X_d] → S / 𝔪 S` is surjective. -/
theorem reesExceptionalHom_surjective (hg : maximalIdeal R = Ideal.span (Set.range g)) :
    Function.Surjective (reesExceptionalHom (mem_maximalIdeal_of_span_eq hg)) :=
  Ideal.Quotient.mk_surjective.comp (reesAeval_surjective hg (mem_maximalIdeal_of_span_eq hg))

/-- Volume 4, Theorem 1.1.7, part 2 of the handbook, in algebraic form. Let `R` be a regular local ring of dimension `d + 1`, and let `g_0, ..., g_d` generate `𝔪`. The homogeneous coordinate ring `S / 𝔪 S` of the exceptional divisor is the polynomial ring `κ[X_0, ..., X_d]` over the residue field `κ`. -/
noncomputable def reesExceptionalEquiv (hd : ringKrullDim R = (d + 1 : ℕ))
    (hg : maximalIdeal R = Ideal.span (Set.range g)) :
    reesAlgebra (maximalIdeal R) ⧸ reesExceptionalIdeal (maximalIdeal R) ≃+*
      MvPolynomial (Fin (d + 1)) (ResidueField R) :=
  (RingHom.quotientKerEquivOfSurjective (reesExceptionalHom_surjective hg)).symm.trans
    ((Ideal.quotEquivOfEq (ker_reesExceptionalHom hd hg (mem_maximalIdeal_of_span_eq hg))).trans
      (RingHom.quotientKerEquivOfSurjective
        (MvPolynomial.map_surjective (residue R) residue_surjective)))

/-- The isomorphism `S / 𝔪 S ≅ κ[X_0, ..., X_d]` sends the class of `g_i t` to `X_i`. Both rings are generated by these elements of degree 1, so the isomorphism respects the grading. -/
theorem reesExceptionalEquiv_mk_reesDegOne (hd : ringKrullDim R = (d + 1 : ℕ))
    (hg : maximalIdeal R = Ideal.span (Set.range g)) (i : Fin (d + 1)) :
    reesExceptionalEquiv hd hg
      (Ideal.Quotient.mk _ (reesDegOne (mem_maximalIdeal_of_span_eq hg i))) = X i := by
  have hgm := mem_maximalIdeal_of_span_eq hg
  have h : Ideal.Quotient.mk (reesExceptionalIdeal (maximalIdeal R))
      (reesDegOne (hgm i)) = reesExceptionalHom hgm (X i) := by
    rw [reesExceptionalHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      reesAeval, aeval_X]
  rw [reesExceptionalEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply, h,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, MvPolynomial.map_X]

/-- Let `R` be a regular local ring of dimension `d`. Then `𝔪` is generated by `d` elements. -/
theorem exists_fin_span_eq_maximalIdeal {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ g : Fin d → R, maximalIdeal R = Ideal.span (Set.range g) := by
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have hsd : s.card = d := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd, ← hcard] at h
    exact_mod_cast h
  let e : s ≃ Fin d := s.equivFin.trans (finCongr hsd)
  refine ⟨fun i => (e.symm i : R), ?_⟩
  have hrange : Set.range (fun i => (e.symm i : R)) = (s : Set R) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro ha
      exact ⟨e ⟨a, ha⟩, by simp only [Equiv.symm_apply_apply]⟩
  rw [hrange]
  exact hspan.symm

/-- The chart `R[𝔪/x]` modulo `x` is the polynomial ring `κ[T_1, ..., T_d]`, when `x, y_1, ..., y_d` generate `𝔪` and `dim R = d + 1`. By `Singularity.Algebra.exceptionalIdealSheaf_comap_chartι`, this is the ring of the exceptional divisor on the chart `Spec R[𝔪/x]`. It is `Singularity.Algebra.blowupChartQuotientEquiv` (step B1.1) for `Singularity.idealChart`. -/
noncomputable def idealChartMaximalQuotientEquiv {d : ℕ} (hd : ringKrullDim R = (d + 1 : ℕ))
    {x : R} {y : Fin d → R}
    (hg : maximalIdeal R = Ideal.span (Set.range (Fin.cons x y : Fin (d + 1) → R))) :
    idealChart (maximalIdeal R) x ⧸
        Ideal.span {algebraMap R (idealChart (maximalIdeal R) x) x} ≃+*
      MvPolynomial (Fin d) (ResidueField R) :=
  blowupChartQuotientEquiv hd hg

/-- Volume 4, Theorem 1.1.7, parts 1 and 2 of the handbook, for the base `Spec R` of a regular local ring `R` of dimension 2. The blowup of `Spec R` at the closed point is a regular scheme, and the homogeneous coordinate ring `S / 𝔪 S` of the exceptional divisor is the polynomial ring `κ[X_0, X_1]`, the homogeneous coordinate ring of `ℙ¹_κ`. The identification of `E` with `Proj (S / 𝔪 S)` as schemes is not proved; see the module docstring. -/
theorem blowupScheme_maximalIdeal_of_dim_two (hd : ringKrullDim R = 2) :
    IsRegularScheme (blowupScheme (maximalIdeal R)) ∧
      Nonempty (reesAlgebra (maximalIdeal R) ⧸ reesExceptionalIdeal (maximalIdeal R) ≃+*
        MvPolynomial (Fin 2) (ResidueField R)) := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  obtain ⟨g, hg⟩ := exists_fin_span_eq_maximalIdeal hd'
  exact ⟨isRegularScheme_blowupScheme_maximalIdeal, ⟨reesExceptionalEquiv hd' hg⟩⟩

end Exceptional

end Singularity.Algebra
