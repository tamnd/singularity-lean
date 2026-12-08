/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularUFD
import Singularity.Frames.OneBlowupUnit
import Singularity.Frames.RegularParameters

/-!
# The one blowup theorem

This file proves Theorem 12.3.1 of Volume 10 for a general ideal `𝒥` with `V(𝒥) ⊆ B`, and with it the statement `StrongResolutionOfGlobalRFFiniteInDim`, from named inputs for the steps that the library cannot reach yet.

The proof in the book has seven steps. Steps 1 to 5 build a morphism `g : W ⟶ X̃` to the normalization of `X`: global property (R) gives a stable ideal `I` that controls the pullback `J` of `𝒥` at every point of the link, the step of Chapter 9 makes `J` principal (Lemma 12.3.2), the toric step makes the model regular, and Proposition 12.1.4 makes `g` a blowup of `X̃` along an ideal whose support lies in the support of `π`. These steps need log blowups, the step of Chapter 9, toric geometry, normalization and Proj, so their output enters as the hypothesis `OneBlowupInputsFFiniteInDim`, which also carries the scheme-level form of Lemma 12.2.2 used by Proposition 12.2.6. Lemma 12.2.4 is proved, since `X` is reduced and the normalization is surjective.

Step 6 is Proposition 12.2.6 (`strongResolution_of_resolution_X1`). Step 7 is Lemma 12.3.3, the monomial generator: in a factorial local ring, an element whose zero set lies in the zero set of a product of primes is a unit times a monomial in them. The proof uses that a regular local ring is factorial, the theorem of Auslander and Buchsbaum (`Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing`), and that the members of a regular system of parameters are prime, which is proved here from `Singularity/Frames/RegularParameters.lean`.

## Main definitions

* `Singularity.OneBlowup.OneBlowupInputsOver`: Steps 1 to 5 of the proof of Theorem 12.3.1 over one field, with the scheme-level form of Lemma 12.2.2.
* `Singularity.OneBlowup.OneBlowupInputsFFiniteInDim`: the same over every F-finite field of characteristic `p`.

## Main results

* `Singularity.IsRegularSystemOfParameters.prime`: a member of a regular system of parameters is a prime element.
* `Singularity.OneBlowup.exists_span_eq_prod_pow`: Lemma 12.3.3 in a factorial domain.
* `Singularity.OneBlowup.isMonomialIn_of_le_radical`: Lemma 12.3.3 at a point of a regular scheme.
* `Singularity.OneBlowup.stalkIdeal_le_radical_of_support_subset`: if `V(𝒥) ⊆ V(I)`, then `I ⊆ √𝒥` at every stalk.
* `Singularity.OneBlowup.strongResolution_of_hasGlobalR`: Theorem 12.3.1 from the output of Steps 1 to 5.
* `Singularity.OneBlowup.oneBlowupMonomialInDim_of_inputsOver`: Theorem 12.3.1 over one field from `OneBlowupInputsOver`.
* `Singularity.OneBlowup.strongResolutionOfGlobalR_of_inputs`: `StrongResolutionOfGlobalRFFiniteInDim` from `OneBlowupInputsFFiniteInDim`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Singularity

namespace IsRegularSystemOfParameters

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {s : Finset R}

/-- A member of a regular system of parameters of a regular local ring is a prime element: `x ∉ 𝔪²`, so `R / (x)` is a regular local ring, hence a domain. -/
theorem prime (hs : IsRegularSystemOfParameters s) {x : R} (hx : x ∈ s) : Prime x := by
  have nmem := hs.notMem_sq hx
  have mem : x ∈ maximalIdeal R := hs.mem_maximalIdeal hx
  have hx0 : x ≠ 0 := fun h => nmem (h ▸ zero_mem _)
  have := (Algebra.quotient_span_singleton mem nmem).1
  exact (Ideal.span_singleton_prime hx0).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (Algebra.isDomain_of_isRegularLocalRing _))

end IsRegularSystemOfParameters

namespace OneBlowup

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a factorial domain, a nonzero divisor of a power of a product of primes `x ∈ t` is associated to a monomial `∏ x ^ e(x)`. -/
theorem associated_prod_pow_of_dvd {t : Finset R} (ht : ∀ x ∈ t, Prime x) {N : ℕ} {g : R}
    (hg : g ≠ 0) (hdvd : g ∣ (∏ x ∈ t, x) ^ N) : ∃ e : R → ℕ, Associated g (∏ x ∈ t, x ^ e x) := by
  classical
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hg
  | h₂ u hu => exact ⟨fun _ => 0, by simpa using associated_one_iff_isUnit.mpr hu⟩
  | h₃ a q ha hq ih =>
    obtain ⟨e, he⟩ := ih ha (dvd_of_mul_left_dvd hdvd)
    obtain ⟨z, hz, hqz⟩ :=
      (hq.dvd_finsetProd_iff _).1 (hq.dvd_of_dvd_pow (dvd_of_mul_right_dvd hdvd))
    refine ⟨fun x => e x + if x = z then 1 else 0, ?_⟩
    have hprod : ∏ x ∈ t, x ^ (e x + if x = z then 1 else 0) = z * ∏ x ∈ t, x ^ e x := by
      simp only [pow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      simp [pow_ite, hz]
    rw [hprod]
    exact (hq.associated_of_dvd (ht z hz) hqz).mul_mul he

/-- Lemma 12.3.3 in a factorial domain. Let `t` be a finite set of primes and `g` a nonzero element such that the product of `t` lies in the radical of `(g)`. Then `(g)` is generated by a monomial `∏ x ^ e(x)` in the members of `t`. -/
theorem exists_span_eq_prod_pow {t : Finset R} (ht : ∀ x ∈ t, Prime x) {g : R} (hg : g ≠ 0)
    (hle : Ideal.span {∏ x ∈ t, x} ≤ (Ideal.span {g}).radical) :
    ∃ e : R → ℕ, Ideal.span {g} = Ideal.span {∏ x ∈ t, x ^ e x} := by
  obtain ⟨N, hN⟩ := hle (Ideal.mem_span_singleton_self _)
  obtain ⟨e, he⟩ := associated_prod_pow_of_dvd ht hg (Ideal.mem_span_singleton.1 hN)
  exact ⟨e, Ideal.span_singleton_eq_span_singleton.2 he⟩

end Algebra

/-- Lemma 12.3.3, the monomial generator. Let `R` be a regular local ring, `D` the ideal of an snc divisor and `𝔤` an ideal generated by a nonzerodivisor with `D ⊆ √𝔤`, so that `V(𝔤) ⊆ V(D)`. Then `𝔤` is generated by a monomial in the components of `D`. -/
theorem isMonomialIn_of_le_radical {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {D 𝔤 : Ideal R} (hD : IsSncAt D) (h𝔤 : IsPrincipalRegular 𝔤) (hle : D ≤ 𝔤.radical) :
    IsMonomialIn D 𝔤 := by
  have := Algebra.isDomain_of_isRegularLocalRing R
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing R
  obtain ⟨s, hs, t, hts, rfl⟩ := hD
  obtain ⟨a, ha, rfl⟩ := h𝔤
  obtain ⟨e, he⟩ := exists_span_eq_prod_pow (fun x hx => hs.prime (hts hx))
    (nonZeroDivisors.ne_zero ha) hle
  exact ⟨s, hs, t, hts, rfl, e, he⟩

/-- If the support of `J` lies in the support of `I`, then at every point the stalk of `I` lies in the radical of the stalk of `J`. -/
theorem stalkIdeal_le_radical_of_support_subset {Z : Scheme.{u}} {I J : Z.IdealSheafData}
    (h : (J.support : Set Z) ⊆ I.support) (z : Z) :
    stalkIdeal I z ≤ (stalkIdeal J z).radical := by
  have hle : I ≤ J.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl).trans
      (Scheme.IdealSheafData.vanishingIdeal_antimono h)
  refine iSup₂_le fun U hU => Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  obtain ⟨m, hm⟩ : a ∈ (J.ideal U).radical := hle U ha
  refine ⟨m, ?_⟩
  rw [← map_pow]
  exact map_ideal_le_stalkIdeal J U hU (Ideal.mem_map_of_mem _ hm)

/-- If `I ⊆ √J` at every stalk, then the same holds for the inverse images under any morphism. -/
theorem radical_pullbackIdealAt_le {X Y : Scheme.{u}} (f : Y ⟶ X) {I J : X.IdealSheafData}
    (h : ∀ x, stalkIdeal I x ≤ (stalkIdeal J x).radical) (y : Y) :
    (pullbackIdealAt f I y).radical ≤ (pullbackIdealAt f J y).radical :=
  (Ideal.radical_mono ((Ideal.map_mono (h (f y))).trans (Ideal.map_radical_le _))).trans
    (Ideal.radical_idem _).le

/-- Theorem 12.3.1, one blowup from global property (R). Let `X` be reduced, let `ν : X̃ ⟶ X` be proper and surjective, `π` an ideal sheaf on `X̃` with support `ν⁻¹(B)`, and `𝒥` an ideal sheaf on `X` with `V(𝒥) ⊆ B`. Let `g : W ⟶ X̃` be the output of Steps 1 to 5 of the proof: `g` is proper, `W` is regular, `g` is the blowup along an ideal `J` whose support lies in the support of `π`, the inverse images of `π` and `𝒥` on `W` are invertible, and `E` is an snc divisor on `W` with support the preimage of the support of `π` and with `E ⊆ √(B 𝒪_W)` at every point. Let `Q`, `𝔟` and `hQe` be as in Proposition 12.2.6. Then `g ≫ ν` is the blowup of `X` along an ideal sheaf `𝔞` with the support of `B`, it is proper, the preimage of the support of `B` is the support of `E`, and `𝒥 𝒪_W` is a monomial in the components of `E` at every point (Lemma 12.3.3). This is the conclusion of `OneBlowupMonomialInDim`. -/
theorem strongResolution_of_hasGlobalR {X X' W : Scheme.{u}} {ν : X' ⟶ X} {g : W ⟶ X'}
    [IsReduced X] [IsProper ν] [IsAffineHom ν] [IsProper g]
    (hν : Function.Surjective ν.base) {B : X.IdealSheafData} {π Q J 𝔟 : X'.IdealSheafData}
    (hπ : (π.support : Set X') = ν.base ⁻¹' B.support) {s : ℕ} (hs : 1 ≤ s)
    (hQ : ∀ x, stalkIdeal Q x = stalkIdeal π x ^ s)
    (h𝔟 : ∀ x, stalkIdeal 𝔟 x = stalkIdeal Q x * stalkIdeal J x)
    (hQe : Q ≤ (conductorSheaf ν).comap ν)
    (hJ : (J.support : Set X') ⊆ π.support) (hg : IsBlowup g J)
    (hgπ : IsInvertibleInverseImage g π) (hW : IsRegularScheme W) {E : W.IdealSheafData}
    (hE : (E.support : Set W) = g.base ⁻¹' π.support) (hsnc : IsSncDivisor E)
    (hEB : ∀ y, stalkIdeal E y ≤ (pullbackIdealAt (g ≫ ν) B y).radical)
    {𝒥 : X.IdealSheafData} (h𝒥B : (𝒥.support : Set X) ⊆ B.support)
    (h𝒥 : IsInvertibleInverseImage (g ≫ ν) 𝒥) :
    ∃ 𝔞 : X.IdealSheafData, (𝔞.support : Set X) = B.support ∧ IsBlowup (g ≫ ν) 𝔞 ∧
      IsRegularScheme W ∧ IsProper (g ≫ ν) ∧
        ∃ E : W.IdealSheafData, (E.support : Set W) = (g ≫ ν).base ⁻¹' B.support ∧
          IsSncDivisor E ∧ ∀ y, IsMonomialIn (stalkIdeal E y) (pullbackIdealAt (g ≫ ν) 𝒥 y) := by
  obtain ⟨𝔞, h𝔞, hbl, hpre⟩ :=
    strongResolution_of_resolution_X1 hν hπ hs hQ h𝔟 hQe hJ hg hgπ
  refine ⟨𝔞, h𝔞, hbl, hW, inferInstance, E, by rw [hpre, hE], hsnc, fun y => ?_⟩
  have := hW y
  exact isMonomialIn_of_le_radical (hsnc y) (h𝒥 y) ((hEB y).trans
    (radical_pullbackIdealAt_le _ (stalkIdeal_le_radical_of_support_subset h𝒥B) y))

/-- Steps 1 to 5 of the proof of Theorem 12.3.1, with the scheme-level form of Lemma 12.2.2, over the field `k` in dimension at most `n`. Let every trivial link frame over `k` of dimension at most `n` have global property (R), let `X` be a variety over `k` of dimension at most `n`, `B` a boundary that contains the singular locus and `𝒥` an ideal sheaf with `V(𝒥) ⊆ B`. Then there are a proper, affine and surjective `ν : X̃ ⟶ X` (the normalization), an ideal sheaf `π` on `X̃` with support `ν⁻¹(B)`, and a proper `g : W ⟶ X̃` with `W` regular such that:

* `g` is the blowup along an ideal `J` whose support lies in the support of `π` (Proposition 12.1.4 and Lemma 12.2.2);
* the inverse images of `π` and `𝒥` on `W` are invertible (Steps 3 and 4);
* the preimage of the support of `π` is the support of an snc divisor `E` that lies in the radical of `B 𝒪_W` (Step 4);
* for `Q = π ^ s` with `s ≥ 1` and `𝔟 = Q J`, `Q` lies in `𝔢 𝒪_X̃` for the conductor ideal sheaf `𝔢` of `ν` (Lemma 12.2.1). The lifts of Lemma 12.2.4 need no input: `X` is reduced and `ν` is surjective (`exists_lift_of_le_comap_conductorSheaf`). -/
def OneBlowupInputsOver (p n : ℕ) (k : Type u) [Field k] : Prop :=
  GlobalRTrivialInDim p n k →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f], topologicalKrullDim X ≤ n →
      ∀ B : X.IdealSheafData, (regularLocus X)ᶜ ⊆ (B.support : Set X) →
        interior (B.support : Set X) = ∅ →
        ∀ 𝒥 : X.IdealSheafData, (𝒥.support : Set X) ⊆ B.support →
          ∃ (X' W : Scheme.{u}) (ν : X' ⟶ X) (g : W ⟶ X') (_ : IsProper ν) (_ : IsAffineHom ν)
            (_ : IsProper g)
            (π Q J 𝔟 : X'.IdealSheafData) (s : ℕ) (E : W.IdealSheafData),
            Function.Surjective ν.base ∧ (π.support : Set X') = ν.base ⁻¹' B.support ∧
            1 ≤ s ∧ (∀ x, stalkIdeal Q x = stalkIdeal π x ^ s) ∧
            (∀ x, stalkIdeal 𝔟 x = stalkIdeal Q x * stalkIdeal J x) ∧
            Q ≤ (conductorSheaf ν).comap ν ∧ (J.support : Set X') ⊆ π.support ∧
            IsBlowup g J ∧ IsInvertibleInverseImage g π ∧
            IsRegularScheme W ∧ (E.support : Set W) = g.base ⁻¹' π.support ∧
            IsSncDivisor E ∧ (∀ y, stalkIdeal E y ≤ (pullbackIdealAt (g ≫ ν) B y).radical) ∧
            IsInvertibleInverseImage (g ≫ ν) 𝒥

/-- Steps 1 to 5 of the proof of Theorem 12.3.1 over every F-finite field of characteristic `p` (`OneBlowupInputsOver`). -/
def OneBlowupInputsFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → OneBlowupInputsOver p n k

/-- Theorem 12.3.1 over the field `k`, from Steps 1 to 5 of its proof (`OneBlowupInputsOver`). -/
theorem oneBlowupMonomialInDim_of_inputsOver {p n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupInputsOver p n k) (hR : GlobalRTrivialInDim p n k) :
    OneBlowupMonomialInDim.{u} n k := by
  intro X f hXv hX B hB hint 𝒥 h𝒥B
  have := hXv.reduced
  obtain ⟨X', W, ν, g, _, _, _, π, Q, J, 𝔟, s, E, hν, hπ, hs, hQ, h𝔟, hQe, hJ, hg, hgπ, hW,
    hE, hsnc, hEB, h𝒥⟩ := h hR X f hX B hB hint 𝒥 h𝒥B
  exact ⟨W, g ≫ ν, strongResolution_of_hasGlobalR hν hπ hs hQ h𝔟 hQe hJ hg hgπ hW hE
    hsnc hEB h𝒥B h𝒥⟩

/-- Theorem 12.3.1 over F-finite fields, from Steps 1 to 5 of its proof (`OneBlowupInputsFFiniteInDim`). -/
theorem strongResolutionOfGlobalR_of_inputs {p n : ℕ} [Fact p.Prime]
    (h : OneBlowupInputsFFiniteInDim.{u} p n) :
    StrongResolutionOfGlobalRFFiniteInDim.{u} p n :=
  fun k _ _ hk hR => oneBlowupMonomialInDim_of_inputsOver (h k hk) hR

end OneBlowup

end Singularity
