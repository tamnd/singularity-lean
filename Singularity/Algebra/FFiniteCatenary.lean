/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayCatenary
import Singularity.Algebra.CotangentHeight
import Singularity.Algebra.FFiniteNagata
import Singularity.Algebra.GRingQuotient
import Singularity.Algebra.Regular
import Singularity.Algebra.RelativeFrobenius
import Singularity.AllFields.RegularMap
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Monomialization.PBasis.Taylor
import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# F-finite rings are catenary

This file proves the main step of the universally catenary half of Theorem 3.4.5 of Volume 10 of the handbook, the theorem of Kunz [Kunz76, Proposition 2.3] that an F-finite Noetherian ring of characteristic `p` is universally catenary. The key step is this. Let `A` be an F-finite Noetherian ring of characteristic `p`, and let `P ⊂ Q` be primes of `A` with no prime strictly between them. Then `pdeg κ(P) = pdeg κ(Q) + 1`.

## Main results

* `Singularity.Algebra.pDegree_eq_pDegree_residueField_add_of_isRegularLocalRing`: for an F-finite regular local ring `R` of dimension `N`, with residue field `κ` and field of fractions `K`, `pdeg K = pdeg κ + N`.
* `Singularity.Algebra.pDegree_eq_pDegree_residueField_add_one`: the same for an F-finite Noetherian local domain of dimension `1`, regular or not: `pdeg K = pdeg κ + 1`.
* `Singularity.Algebra.pDegree_residueField_eq_add_one_of_covBy`: if `Q` covers `P` in `Spec A`, then `pdeg κ(P) = pdeg κ(Q) + 1`.
* `Singularity.Algebra.isCatenary_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is catenary.

## The proof

For a regular local ring `R` with a regular system of parameters `u_1, ..., u_N`, lift a finite `p`-basis of the residue field `κ` (it is F-finite, as a quotient of `R`) to `b̃_1, ..., b̃_ε`. By Theorem 3.4.4 (`Singularity.isRingPBasis_sumElim_of_isFFinite`) the `u_i` and the `b̃_j` form a `p`-basis of `R`, so their images are a `p`-basis of `K` (`Singularity.IsRingPBasis.isAbsolutePBasis_algebraMap`). Thus `pdeg K = N + ε = N + pdeg κ`.

Let `R` be an F-finite Noetherian local domain of dimension `1`. Its normalization `R'` in `K` is finite over `R` (`Singularity.Algebra.finite_integralClosure_of_isFFinite`), so it is Noetherian, integrally closed and of dimension at most `1`. Let `𝔫` be a maximal ideal of `R'`. It lies over the maximal ideal of `R`, and it is not `0`, since `R` is not a field. So `V = R'_𝔫` is a discrete valuation ring with field of fractions `K`, hence a regular local ring of dimension `1`. It is F-finite, as a localization of the finite `R`-algebra `R'`. The residue field `κ(𝔫)` is a finite extension of `κ`, so `pdeg κ(𝔫) = pdeg κ` (Theorem 3.2.4, `Singularity.pDegree_eq_of_finite`). The regular case for `V` gives `pdeg K = pdeg κ(𝔫) + 1 = pdeg κ + 1`.

For a covering `P ⋖ Q` of primes of `A`, put `D = A ⧸ P` and let `Q'` be the image of `Q` in `D`. The local ring `D_{Q'}` is an F-finite Noetherian local domain. Its only primes are `0` and `Q' D_{Q'}`, since a prime of `D` strictly between them would give a prime of `A` strictly between `P` and `Q`. So it has dimension `1`. Its field of fractions is that of `D`, which is `κ(P)`, and its residue field is `κ(Q') = κ(Q)` (`Singularity.Algebra.residueFieldQuotientEquiv`).

The residue fields of `A` are F-finite, so their `p`-degrees are finite. Along a saturated chain of primes from `P` to `Q` the `p`-degree drops by one at each step, so the length of the chain is `pdeg κ(P) - pdeg κ(Q)`, which does not depend on the chain. So `A` is catenary. A finitely generated `A`-algebra is again F-finite and Noetherian (`Singularity.IsFFinite.of_finiteType`), so it is catenary too, and so `A` is universally catenary; that last step is made where Theorem 3.4.5 is assembled.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).
-/

universe u

open IsLocalRing

namespace Singularity.Algebra

variable {p : ℕ} [Fact p.Prime]

/-! ### Invariance of the `p`-degree -/

/-- Isomorphic fields of characteristic `p` have the same `p`-degree. -/
theorem pDegree_congr_ringEquiv {K L : Type u} [Field K] [Field L] [CharP K p] [CharP L p]
    (e : K ≃+* L) : pDegree L p = pDegree K p := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : Module.Finite K L :=
    Module.Finite.of_surjective (_root_.Algebra.linearMap K L) e.surjective
  exact pDegree_eq_of_finite

omit [Fact p.Prime] in
/-- Equal primes have residue fields of the same `p`-degree. -/
theorem pDegree_residueField_congr {A : Type*} [CommRing A] {I J : Ideal A} [I.IsPrime] [J.IsPrime]
    (h : I = J) : pDegree I.ResidueField p = pDegree J.ResidueField p := by
  subst h
  rfl

/-! ### Local domains of dimension one -/

/-- **Theorem 3.4.4, the `p`-degree of the fraction field.** Let `R` be an F-finite regular local ring of characteristic `p` and of dimension `N`, with residue field `κ` and field of fractions `K`. Then `pdeg K = pdeg κ + N`. -/
theorem pDegree_eq_pDegree_residueField_add_of_isRegularLocalRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [CharP R p] [CharP (ResidueField R) p] (hR : IsFFinite R p) {N : ℕ}
    (hd : ringKrullDim R = N) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP K p] : pDegree K p = pDegree (ResidueField R) p + N := by
  classical
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨m, x, s, -, -, hxs, hN⟩ := exists_regularSystem_cotangentImage (⊥ : Ideal R)
  -- A `p`-basis of the residue field, lifted to `R`.
  have hκ : IsFFinite (ResidueField R) p := hR.of_surjective (residue R) residue_surjective
  obtain ⟨B, hB⟩ := (isFFiniteField_iff_hasPBasis (K := ResidueField R) (p := p)).mp hκ
  have hRB := (IsPBasis.isRingPBasis hB).comp_equiv B.equivFin.symm
  choose b hb using fun j : Fin B.card =>
    residue_surjective (R := R) (B.equivFin.symm j : ResidueField R)
  have hb' : IsRingPBasis p fun j => residue R (b j) := by
    convert hRB using 1
    funext j
    exact hb j
  have hP := isRingPBasis_sumElim_of_isFFinite hR (Fin.append x s) b hxs hN hb'
  rw [pDegree_eq_of_isAbsolutePBasis (hP.isAbsolutePBasis_algebraMap K), IsPBasis.pDegree_eq hB,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [hd] at hN
  have e : N = Module.finrank (ResidueField R) (cotangentImage (⊥ : Ideal R)) + m := by
    exact_mod_cast hN
  rw [e]
  push_cast
  ring

/-- **The `p`-degree in dimension one.** Let `R` be an F-finite Noetherian local domain of characteristic `p` and of dimension `1`, with residue field `κ` and field of fractions `K`. Then `pdeg K = pdeg κ + 1`. The normalization `R'` of `R` is finite over `R`, and its localization `V` at a maximal ideal is a discrete valuation ring with field of fractions `K` and with residue field finite over `κ`. -/
theorem pDegree_eq_pDegree_residueField_add_one (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [CharP R p] (hR : IsFFinite R p)
    (hd : ringKrullDim R = 1) (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP K p] [CharP (ResidueField R) p] :
    pDegree K p = pDegree (ResidueField R) p + 1 := by
  -- The normalization `R'` of `R`.
  let R' := integralClosure R K
  have : Module.Finite R R' := finite_integralClosure_of_isFFinite hR
  have : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing R R'
  have : IsFractionRing R' K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed R' := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : Ring.DimensionLEOne R :=
    ⟨fun {P} hP _ => (eq_maximalIdeal_of_isPrime_of_ne_bot hd hP) ▸ inferInstance⟩
  have : CharP R' p := charP_of_algebra (p := p) (A := R) R'
  have hinj : Function.Injective (algebraMap R R') := fun a b hab => IsFractionRing.injective R K
    (by rw [IsScalarTower.algebraMap_apply R R' K, hab, ← IsScalarTower.algebraMap_apply])
  -- A maximal ideal `𝔫` of `R'`; it lies over the maximal ideal of `R`, so it is not `0`.
  obtain ⟨n, hn⟩ := Ideal.exists_maximal R'
  have hnc : n.comap (algebraMap R R') = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R R')
      (fun x => _root_.Algebra.IsIntegral.isIntegral x) n)
  have hn0 : n ≠ ⊥ := by
    rintro rfl
    apply not_isField_of_ringKrullDim_eq_one hd
    rw [isField_iff_maximalIdeal_eq, ← hnc, Ideal.comap_bot_of_injective _ hinj]
  -- The localization `V = R'_𝔫` is a discrete valuation ring.
  let V := Localization.AtPrime n
  have : IsDomain V := IsLocalization.isDomain_localization n.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing V := IsLocalization.isNoetherianRing n.primeCompl V inferInstance
  have : Ring.DimensionLEOne V :=
    Ring.DimensionLEOne.localization V n.primeCompl_le_nonZeroDivisors
  have hVF : ¬IsField V := IsLocalization.AtPrime.not_isField R' hn0 V
  have hcl : IsIntegrallyClosed V ∧ ∃! P : Ideal V, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨isIntegrallyClosed_of_isLocalization (R := R') (S := V) (M := n.primeCompl)
      (hM := n.primeCompl_le_nonZeroDivisors),
      ⟨maximalIdeal V, ⟨fun h => hVF (isField_iff_maximalIdeal_eq.mpr h), inferInstance⟩,
        fun P ⟨hP, hPp⟩ => eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hP hPp)⟩⟩
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hVF).out 1 4).mpr hcl
  have hV1 : ringKrullDim V = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one V
  have : IsRegularLocalRing V := (isRegularLocalRing_iff_isDiscreteValuationRing hV1).mpr ‹_›
  have : CharP V p := charP_of_algebra (p := p) (A := R') V
  have : CharP (ResidueField V) p := charP_of_algebra (p := p) (A := V) (ResidueField V)
  have hVf : IsFFinite V p := (hR.of_finite (B := R')).localization n.primeCompl V
  -- The field of fractions of `V` is `K`.
  let _ : Algebra V K := IsLocalization.localizationAlgebraOfSubmonoidLe V K n.primeCompl
    (nonZeroDivisors R') n.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R' V K := IsLocalization.localization_isScalarTower_of_submonoid_le V K
    n.primeCompl (nonZeroDivisors R') n.primeCompl_le_nonZeroDivisors
  have : IsFractionRing V K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization n.primeCompl V K
  rw [pDegree_eq_pDegree_residueField_add_of_isRegularLocalRing hVf (N := 1) (by rw [hV1]; rfl) K,
    Nat.cast_one]
  -- The residue field `κ(𝔫)` of `V` is finite over `κ`.
  have : Module.Finite R n.ResidueField := Module.Finite.trans R' n.ResidueField
  have : _root_.Algebra.IsIntegral R n.ResidueField := _root_.Algebra.IsIntegral.of_finite R _
  let _ : _root_.Algebra (ResidueField R) n.ResidueField :=
    IsLocalRing.ResidueField.algebraOfIsIntegral
  let _ : Module (ResidueField R) n.ResidueField := _root_.Algebra.toModule
  have : FiniteDimensional (ResidueField R) n.ResidueField := inferInstance
  have e : pDegree n.ResidueField p = pDegree (ResidueField R) p :=
    pDegree_eq_of_finite (M := ResidueField R) (L := n.ResidueField)
  exact congrArg (· + 1) e

/-! ### Coverings of primes -/

/-- **The `p`-degree along a covering.** Let `A` be an F-finite Noetherian ring of characteristic `p`, and let the prime `Q` cover the prime `P`, so that no prime lies strictly between them. Then `pdeg κ(P) = pdeg κ(Q) + 1`. This applies `pDegree_eq_pDegree_residueField_add_one` to the localization of `A ⧸ P` at the image of `Q`. -/
theorem pDegree_residueField_eq_add_one_of_covBy {A : Type u} [CommRing A] [IsNoetherianRing A]
    [CharP A p] (hA : IsFFinite A p) {P Q : PrimeSpectrum A} (h : P ⋖ Q) :
    pDegree P.asIdeal.ResidueField p = pDegree Q.asIdeal.ResidueField p + 1 := by
  set I := P.asIdeal
  let D := A ⧸ I
  let π := Ideal.Quotient.mk I
  have hker : RingHom.ker π ≤ Q.asIdeal := by
    rw [Ideal.mk_ker]
    exact (PrimeSpectrum.asIdeal_le_asIdeal P Q).mpr h.le
  let Q' : Ideal D := Q.asIdeal.map π
  have : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQ' : Q'.comap π = Q.asIdeal := by
    rw [Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective]
    exact sup_eq_left.mpr hker
  -- The prime `Q'` of `D` has height `1`.
  have hht : Q'.height = 1 := by
    have hmono := strictMono_comap_of_surjective π Ideal.Quotient.mk_surjective
    have hQQ : PrimeSpectrum.comap π ⟨Q', inferInstance⟩ = Q := PrimeSpectrum.ext hQ'
    refine le_antisymm ?_ ?_
    · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
      intro q hq hqQ
      have hc : q.comap π = I := by
        by_contra hne
        have h1 : P < PrimeSpectrum.comap π ⟨q, hq⟩ := by
          refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp fun a ha => ?_) ?_
          · show π a ∈ q
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
            exact q.zero_mem
          · exact fun e => hne (congrArg PrimeSpectrum.asIdeal e).symm
        have h2 : PrimeSpectrum.comap π ⟨q, hq⟩ < Q :=
          hQQ ▸ hmono (show (⟨q, hq⟩ : PrimeSpectrum D) < ⟨Q', inferInstance⟩ from hqQ)
        exact h.2 h1 h2
      have hq0 : q = ⊥ := by
        rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q, hc,
          Ideal.map_quotient_self]
      rw [hq0, Ideal.height_eq_zero_iff_eq_bot.mpr rfl]
      exact zero_lt_one
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h0
      apply h.1.ne
      refine PrimeSpectrum.ext ?_
      rw [← hQ', h0, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  -- The local ring `R = D_{Q'}`.
  let R := Localization.AtPrime Q'
  have : IsDomain R := IsLocalization.isDomain_localization Q'.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing Q'.primeCompl R inferInstance
  have hd : ringKrullDim R = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q' R, hht]
    rfl
  have : CharP D p := charP_of_algebra (p := p) (A := A) D
  have : CharP R p := charP_of_algebra (p := p) (A := D) R
  have : CharP (ResidueField R) p := charP_of_algebra (p := p) (A := R) (ResidueField R)
  have : CharP (FractionRing D) p := charP_of_algebra (p := p) (A := D) (FractionRing D)
  have hc (S : Type u) [CommRing S] [Nontrivial S] [_root_.Algebra A S] : CharP S p :=
    charP_of_algebra (p := p) (A := A) S
  have := hc I.ResidueField
  have := hc Q.asIdeal.ResidueField
  have := hc (Q'.comap π).ResidueField
  have hR : IsFFinite R p := (hA.quotient I).localization Q'.primeCompl R
  have : IsFractionRing R (FractionRing D) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q'.primeCompl R (FractionRing D)
  have key := pDegree_eq_pDegree_residueField_add_one R hR hd (FractionRing D)
  rw [pDegree_congr_ringEquiv (IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D)
    I.ResidueField).toRingEquiv, key]
  have e : pDegree (ResidueField R) p = pDegree Q.asIdeal.ResidueField p :=
    (pDegree_congr_ringEquiv (residueFieldQuotientEquiv I Q')).trans
      (pDegree_residueField_congr hQ')
  rw [e]

/-! ### Catenary -/

/-- Let `h` be a function on a preorder that goes down by `1` along each covering relation. Then along a chain whose steps are covering relations, `h` goes down by the length of the chain. -/
theorem LTSeries.head_eq_last_add_of_covBy {α : Type*} [Preorder α] (h : α → ℕ∞)
    (hh : ∀ a b : α, a ⋖ b → h a = h b + 1) (s : LTSeries α)
    (hs : ∀ i : Fin s.length, s.toFun i.castSucc ⋖ s.toFun i.succ) :
    h s.head = h s.last + s.length := by
  have key : ∀ n : ℕ, ∀ hn : n < s.length + 1, h s.head = h (s.toFun ⟨n, hn⟩) + n := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [show (⟨0, hn⟩ : Fin (s.length + 1)) = 0 from Fin.ext (by simp)]
      simp [RelSeries.head]
    | succ n ih =>
      intro hn
      have hn' : n < s.length := by omega
      have hc := hh _ _ (hs ⟨n, hn'⟩)
      have e1 : (⟨n, hn'⟩ : Fin s.length).succ = ⟨n + 1, hn⟩ := rfl
      have e2 : (⟨n, hn'⟩ : Fin s.length).castSucc = ⟨n, by omega⟩ := rfl
      rw [e1, e2] at hc
      rw [ih (by omega), hc]
      push_cast
      ring
  exact key s.length (Nat.lt_succ_self _)

/-- An F-finite Noetherian ring of characteristic `p` is catenary (Theorem 3.4.5 of the handbook, [Kunz76, Proposition 2.3]). Along a saturated chain of primes the `p`-degree of the residue field drops by one at each step, and it is finite. -/
theorem isCatenary_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A] [CharP A p]
    (hA : IsFFinite A p) : IsCatenary A := by
  have hc (S : Type u) [CommRing S] [Nontrivial S] [_root_.Algebra A S] : CharP S p :=
    charP_of_algebra (p := p) (A := A) S
  let h : PrimeSpectrum A → ℕ∞ := fun P => pDegree P.asIdeal.ResidueField p
  have hh : ∀ P Q : PrimeSpectrum A, P ⋖ Q → h P = h Q + 1 := fun _ _ hPQ =>
    pDegree_residueField_eq_add_one_of_covBy hA hPQ
  have hfin : ∀ P : PrimeSpectrum A, h P ≠ ⊤ := by
    intro P
    have : CharP (Localization.AtPrime P.asIdeal) p := hc _
    have : CharP P.asIdeal.ResidueField p := hc _
    have hP := (hA.localization P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)).of_surjective
      (residue (Localization.AtPrime P.asIdeal)) residue_surjective
    exact (pDegree_lt_top_iff.2 ((isFFiniteField_iff_isFFinite _ p).2 hP)).ne
  intro s t hs ht hh' hl
  have e1 := LTSeries.head_eq_last_add_of_covBy h hh s hs
  have e2 := LTSeries.head_eq_last_add_of_covBy h hh t ht
  rw [hh', hl, e2] at e1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin t.last)
  rw [← hn] at e1
  have e3 : n + t.length = n + s.length := by exact_mod_cast e1
  omega

end Singularity.Algebra
