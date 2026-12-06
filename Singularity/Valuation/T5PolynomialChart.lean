/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PolynomialState

/-!
# The polynomial chart of a state, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves two parts of the proof of Theorem 7.1 (Target T*) of the note "tstar" (rational Krasner towers), with the repairs of its referee report.

* Lemma 9.85.12 of the handbook, in the form that the note uses. Let `E ⊆ L` be fields over `k`, let `W` be a valuation subring of `L`, and let `t ∈ L` be transcendental over `E` with `L = E(t)` and `w(t) < 1`. Let `(A, D)` be a state of `E` for `W ∩ E`. Then `T = A[t]_(𝔪, t)` gives a state `(T, D ∪ {t})` of `L` for `W`. Here we also show that a regular system of parameters `s` of `A` gives the regular system of parameters `s ∪ {t}` of `T`, so `dim T = dim A + 1`, and that `T` has residue field `k` if `A` has residue field `k`. In the note, `A = R_V`, `t = ω` and `T` is the ring `T = R_V[ω]_(𝔪, ω)` of Step 1.
* Proposition 8.1, part 2, of the note, as corrected by the repair R3 of the referee report. Let `O` be a valuation subring of `L` that contains `A`, dominates `A` and has residue field `k`. Then `O` has a center on `T` if and only if `O` dominates `T`, if and only if `O(t) < 1`. For the conjugate valuation of the note, with `τ(t) π = t₁ - β` and `v(t₁ - b) < v(b - β)`, the last condition reads `v(b - β) < v(π)`, that is `ν(π) < ν̄(b - β)` in additive notation. Theorem 7.1 does not use this result.

## Main definitions

* `IsPolynomialChart A t T`: the subring `T` of `L` is the localization of `A[t]` at the ideal `(𝔪_A, t)`. That is, `x ∈ T` if and only if `x q(t) = p(t)` for polynomials `p` and `q` over `A` with `q(0)` a unit of `A`.

## Main results

* `exists_polynomialChart`: **Lemma 9.85.12 of the handbook.** The chart `T` exists, it is a state of `L` for `W`, `s ∪ {t}` is a regular system of parameters of `T` for each regular system of parameters `s` of `A`, and `T` has residue field `k` if `A` has.
* `center_iff_dominates`: **Proposition 8.1, part 2, of the note, with the repair R3.** For a valuation subring `O` of `L` over `A` with residue field `k`: `T ⊆ O` if and only if `O(t) < 1`, and `O` dominates `T` if and only if `O(t) < 1`.
* `valuation_lt_one_iff_of_conj`: the condition `O(t) < 1` for the conjugate valuation.
* `center_iff_dominates_of_conj`: Proposition 8.1, part 2, with the repair R3, for the conjugate valuation.

## References

* The note "tstar" of the Target T5 research: Step 1 of the proof of Theorem 7.1 and Proposition 8.1, part 2, with the repair R3 of its referee report.
* The handbook, Volume 9, Lemma 9.85.12 and Lemma 3.45.17.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5PolynomialChart

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L]

/-- **The polynomial chart.** The subring `T` of `L` is the localization of `A[t]` at the ideal `(𝔪_A, t)`: an element `x` of `L` lies in `T` if and only if `x q(t) = p(t)` for polynomials `p` and `q` over `A` such that `q(0)` is a unit of `A`. -/
def IsPolynomialChart (A : Subalgebra k E) (t : L) (T : Subalgebra k L) : Prop :=
  ∀ x : L, x ∈ T ↔ ∃ p q : A[X], IsUnit (q.coeff 0) ∧
    x * aeval t (q.map (algebraMap A E)) = aeval t (p.map (algebraMap A E))

/-- **Lemma 9.85.12 of the handbook (the chart `T = A[t]_(𝔪, t)`).** Let `t ∈ L` be transcendental over `E`, such that each element of `L` is a quotient of two polynomials in `t` over `E`, and `w(t) < 1`. Let `(A, D)` be a state of `E` for `W ∩ E`. Then there are a subring `T` of `L` and a ring map `ι : A → T` over `L` with these properties.

* `T` is the polynomial chart of `A` and `t`, and `(T, ι(D) ∪ {t})` is a state of `L` for `W`.
* For each regular system of parameters `s` of `A`, the set `ι(s) ∪ {t}` is a regular system of parameters of `T`, and `dim T = |s| + 1`.
* If each element of `A` is congruent modulo `𝔪_A` to an element of `k`, then the same holds for `T`. -/
theorem exists_polynomialChart [DecidableEq L] {W : ValuationSubring L} {t : L}
    (ht : Transcendental E t)
    (hgen : ∀ z : L, ∃ p q : E[X], z = aeval t p / aeval t q) (htv : W.valuation t < 1)
    {A : Subalgebra k E} [IsLocalRing A] {D : Finset A}
    (hA : IsState (W.comap (algebraMap E L)) A D) :
    ∃ (T : Subalgebra k L) (_ : IsLocalRing T) (ι : A →+* T) (htT : t ∈ T),
      (∀ a : A, (ι a : L) = algebraMap E L a) ∧ IsPolynomialChart A t T ∧
      IsState W T (insert ⟨t, htT⟩ (D.image ι)) ∧
      (∀ s : Finset A, IsRegularSystemOfParameters s →
        IsRegularSystemOfParameters (insert ⟨t, htT⟩ (s.image ι)) ∧
          ((s.card + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim T) ∧
      ((∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A) →
        ∀ x : T, ∃ c : k, x - algebraMap k T c ∈ maximalIdeal T) := by
  obtain ⟨hreg, hfin, hfrac, hAV, hdom, hpart⟩ := hA
  let ι₀ : A →+* L := (algebraMap E L).comp (algebraMap A E)
  have hev : ∀ r : A[X], r.eval₂ ι₀ t = aeval t (r.map (algebraMap A E)) := by
    intro r
    rw [aeval_def, eval₂_map]
  let φ : A[X] →+* L := eval₂RingHom ι₀ t
  have hφ : ∀ r : A[X], φ r = r.eval₂ ι₀ t := fun r => rfl
  have hinj0 : Function.Injective (algebraMap A E) := Subtype.val_injective
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [hφ, hev] at hr
    by_contra hne
    exact ht ⟨r.map (algebraMap A E), by rwa [Ne, Polynomial.map_eq_zero_iff hinj0], hr⟩
  have htW : t ∈ W := (W.valuation_le_one_iff t).mp htv.le
  have hφV : ∀ r, φ r ∈ W := by
    intro r
    rw [hφ, eval₂_eq_sum_range]
    exact Subring.sum_mem W.toSubring fun i _ =>
      Subring.mul_mem _ (hAV (r.coeff i)) (Subring.pow_mem _ htW _)
  -- The center `Q` of `W` on `A[X]`. It lies over the maximal ideal of `A`, and `X ∈ Q`.
  set Q : Ideal A[X] := (maximalIdeal W).comap (φ.codRestrict W hφV) with hQ
  have hmemQ : ∀ r, r ∈ Q ↔ W.valuation (φ r) < 1 := fun r =>
    W.valuation_lt_one_iff ⟨φ r, hφV r⟩
  have hcomap : Q.comap C = maximalIdeal A := by
    ext a
    rw [Ideal.mem_comap, hmemQ, hφ, eval₂_C, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hab : ι₀ a * ι₀ b = 1 := by rw [← map_mul, hb, map_one]
      exact absurd (valuation_eq_one_of_mul_eq_one (V := W) (hAV a) (hAV b) hab) h.ne
    · intro hu
      exact (valuation_comap_lt_one_iff W (algebraMap E L) _).mp (hdom a hu)
  have hXQ : X ∈ Q := by
    rw [hmemQ, hφ, eval₂_X]
    exact htv
  have hdivX : ∀ r : A[X], r - C (r.coeff 0) = X * r.divX := fun r => by
    linear_combination -(X_mul_divX_add r)
  -- A polynomial lies in `Q` if and only if its constant term lies in `𝔪_A`.
  have hq : ∀ r : A[X], r ∈ Q ↔ r.coeff 0 ∈ maximalIdeal A := by
    intro r
    rw [← hcomap]
    constructor
    · intro h
      refine Ideal.mem_comap.mpr ?_
      rw [show C (r.coeff 0) = r - X * r.divX by linear_combination X_mul_divX_add r]
      exact sub_mem h (Q.mul_mem_right _ hXQ)
    · intro h
      have h' : C (r.coeff 0) ∈ Q := Ideal.mem_comap.mp h
      rw [← X_mul_divX_add r]
      exact add_mem (Q.mul_mem_right _ hXQ) h'
  have hnot : ∀ r : A[X], r ∈ Q.primeCompl ↔ IsUnit (r.coeff 0) := fun r => by
    rw [Ideal.mem_primeCompl_iff, hq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  -- The ring `T`: the localization of `A[t]` at the center of `W`.
  let R : Subalgebra k L :=
    { centerSubring W φ.range with
      algebraMap_mem' := fun c => le_centerSubring _ ⟨C (algebraMap k A c), by
        rw [hφ, eval₂_C]
        exact (IsScalarTower.algebraMap_apply k E L c).symm⟩ }
  have hmemR : ∀ x : L, x ∈ R ↔ x ∈ centerSubring W φ.range := fun x => Iff.rfl
  have hφR : ∀ r, φ r ∈ R := fun r => le_centerSubring _ ⟨r, rfl⟩
  -- `L` is the fraction field of `T`.
  have hkey : ∀ (r : E[X]) (r' : A[X]) (c : A), r'.map (algebraMap A E) = c • r →
      r'.eval₂ ι₀ t = ι₀ c * aeval t r := by
    intro r r' c h
    rw [hev, h, Subalgebra.smul_def, map_smul, Algebra.smul_def]
    rfl
  have hι₀ : ∀ c : A, c ∈ nonZeroDivisors A → ι₀ c ≠ 0 := fun c hc h0 =>
    nonZeroDivisors.ne_zero hc (Subtype.ext ((map_eq_zero_iff _ (algebraMap E L).injective).mp h0))
  have hfracR : IsFractionRing R L := by
    refine IsFractionRing.of_field R L fun z => ?_
    obtain ⟨p, q, rfl⟩ := hgen z
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
    obtain ⟨b', hbM', hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
    set p' := IsLocalization.integerNormalization (nonZeroDivisors A) p
    set q' := IsLocalization.integerNormalization (nonZeroDivisors A) q
    refine ⟨⟨φ (p' * C b'), hφR _⟩, ⟨φ (q' * C b), hφR _⟩, ?_⟩
    change aeval t p / aeval t q = φ (p' * C b') / φ (q' * C b)
    rw [map_mul, map_mul, hφ, hφ, hφ, hφ, hkey p p' b hb, hkey q q' b' hb', eval₂_C, eval₂_C]
    have e1 : ι₀ b * aeval t p * ι₀ b' = aeval t p * (ι₀ b * ι₀ b') := by ring
    have e2 : ι₀ b' * aeval t q * ι₀ b = aeval t q * (ι₀ b * ι₀ b') := by ring
    rw [e1, e2, mul_div_mul_right _ _ (mul_ne_zero (hι₀ b hbM) (hι₀ b' hbM'))]
  let j : A[X] →+* R := φ.codRestrict R hφR
  let _ : Algebra A[X] R := j.toAlgebra
  have hrangeV : φ.range ≤ W.toSubring := by
    rintro y ⟨y', rfl⟩
    exact hφV y'
  have hRV : ∀ x ∈ R, x ∈ W := fun x hx => centerSubring_le_toSubring hrangeV hx
  have hRinv : ∀ x ∈ R, W.valuation x = 1 → x⁻¹ ∈ R := fun x hx hx1 =>
    inv_mem_centerSubring hx hx1
  -- `T` is the localization of `A[X]` at `Q`.
  have hloc : IsLocalization Q.primeCompl R := by
    refine (isLocalization_iff Q.primeCompl R).mpr ⟨fun a => ?_, fun w => ?_,
      fun {a b} hab => ⟨1, ?_⟩⟩
    · have ha1 : W.valuation (φ a) = 1 := by
        have h2 := a.2
        rw [Ideal.mem_primeCompl_iff, hmemQ] at h2
        exact le_antisymm (W.valuation_le_one ⟨_, hφV a⟩) (not_lt.mp h2)
      have ha0 : φ a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at ha1
        exact zero_ne_one ha1
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv _ (hφR a) ha1⟩, Subtype.ext ?_⟩
      change φ a * (φ a)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc1, hz⟩ := mem_centerSubring.mp ((hmemR _).mp w.2)
      obtain ⟨b', rfl⟩ := RingHom.mem_range.mp hb
      obtain ⟨c', rfl⟩ := RingHom.mem_range.mp hc
      have hcq : c' ∈ Q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmemQ, hc1]
        exact lt_irrefl _
      exact ⟨(b', ⟨c', hcq⟩), Subtype.ext hz⟩
    · have hab' : φ a = φ b := congrArg (fun t : R => (t : L)) hab
      rw [hφinj hab']
  have hlocR : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R Q
  let e : Localization.AtPrime Q ≃ₐ[A[X]] R :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) R
  -- The map `ι : A → T` and the element `t` of `T`.
  let ι : A →+* R := j.comp C
  have hι : ∀ a : A, (ι a : L) = algebraMap E L a := by
    intro a
    change φ (C a) = _
    rw [hφ, eval₂_C]
    rfl
  have heι : ∀ a : A, e (algebraMap A[X] (Localization.AtPrime Q) (C a)) = ι a := by
    intro a
    rw [e.commutes]
    rfl
  have htR : t ∈ R := by
    have := hφR X
    rwa [hφ, eval₂_X] at this
  have hjX : algebraMap A[X] R X = ⟨t, htR⟩ := by
    refine Subtype.ext ?_
    change φ X = t
    rw [hφ, eval₂_X]
  have heX : e (algebraMap A[X] (Localization.AtPrime Q) X) = ⟨t, htR⟩ := by
    rw [e.commutes]
    exact hjX
  have hmaxR : maximalIdeal R = Q.map (algebraMap A[X] R) :=
    maximalIdeal_eq_map_of_isLocalization_atPrime (P := Q) (B := R)
  have hjQ : ∀ r ∈ Q, algebraMap A[X] R r ∈ maximalIdeal R := fun r hr => by
    rw [hmaxR]
    exact Ideal.mem_map_of_mem _ hr
  -- The parameters.
  obtain ⟨s, hds, hrs⟩ := hpart
  have hpartB := (isPart_polynomial_of_isRegularSystemOfParameters
    (B := Localization.AtPrime Q) hds hrs hcomap).2 hXQ
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hNR : IsNoetherianRing R := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hregB : IsRegularLocalRing (Localization.AtPrime Q) := by
    obtain ⟨s', -, hrs'⟩ := hpartB
    exact isRegularLocalRing_of_isRegularSystemOfParameters hrs'
  have hregR : IsRegularLocalRing R :=
    IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q) e.toRingEquiv
  have himg : (D.image (fun r => algebraMap A[X] (Localization.AtPrime Q) (C r)) ∪
      {algebraMap A[X] (Localization.AtPrime Q) X}).image e.toRingEquiv =
      insert ⟨t, htR⟩ (D.image ι) := by
    rw [Finset.image_union, Finset.image_singleton, Finset.image_image, Finset.union_comm,
      ← Finset.insert_eq]
    congr 1
    refine Finset.image_congr fun a _ => ?_
    exact heι a
  have hpartR : IsPartOfRegularSystemOfParameters (insert ⟨t, htR⟩ (D.image ι)) := by
    rw [← himg]
    convert hpartB.map e.toRingEquiv
  -- `T` is essentially of finite type over `k`.
  have hscalar : IsScalarTower k A[X] R := by
    refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
    change algebraMap k L c = φ (algebraMap k A[X] c)
    rw [Polynomial.algebraMap_apply, hφ, eval₂_C]
    exact IsScalarTower.algebraMap_apply k E L c
  have hfinR : Algebra.EssFiniteType k R := by
    have : Algebra.EssFiniteType k A[X] := Algebra.EssFiniteType.comp k A A[X]
    have : Algebra.EssFiniteType A[X] R := .of_isLocalization R Q.primeCompl
    exact Algebra.EssFiniteType.comp k A[X] R
  have hdomR : ∀ a : R, ¬IsUnit a → W.valuation (a : L) < 1 := by
    intro a ha
    refine lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr (hRV a a.2)) fun ha1 => ha ?_
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv a a.2 ha1⟩, Subtype.ext ?_⟩
    have ha0 : (a : L) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at ha1
      exact zero_ne_one ha1
    change (a : L) * (a : L)⁻¹ = 1
    exact mul_inv_cancel₀ ha0
  -- The chart property.
  have hchart : IsPolynomialChart A t R := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨p, ⟨q, hqQ⟩⟩, hxq⟩ := IsLocalization.surj Q.primeCompl (⟨x, hx⟩ : R)
      refine ⟨p, q, (hnot q).mp hqQ, ?_⟩
      have h := congrArg Subtype.val hxq
      change x * φ q = φ p at h
      rwa [hφ, hφ, hev, hev] at h
    · rintro ⟨p, q, hq0, hxpq⟩
      have hu : IsUnit (algebraMap A[X] R q) :=
        IsLocalization.map_units R (⟨q, (hnot q).mpr hq0⟩ : Q.primeCompl)
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv' : φ q * (v : L) = 1 := congrArg Subtype.val hv
      have h2 : x * φ q = φ p := by
        rw [hφ, hφ, hev, hev]
        exact hxpq
      have hx : x = φ p * v := by
        calc x = x * (φ q * v) := by rw [hv', mul_one]
          _ = φ p * v := by rw [← mul_assoc, h2]
      rw [hx]
      exact R.mul_mem (hφR p) v.2
  -- The regular systems of parameters and the dimension.
  have hrsop : ∀ s : Finset A, IsRegularSystemOfParameters s →
      IsRegularSystemOfParameters (insert ⟨t, htR⟩ (s.image ι)) ∧
        ((s.card + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    intro s hs
    have hspan : Ideal.span (((insert ⟨t, htR⟩ (s.image ι)) : Finset R) : Set R) =
        maximalIdeal R := by
      rw [hmaxR, eq_map_sup_span_X_of_X_mem hcomap hXQ, Ideal.map_sup, ← hs.1, Ideal.map_span,
        Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_singleton, ← Ideal.span_union,
        Finset.coe_insert, Finset.coe_image, hjX, Set.insert_eq,
        Set.union_comm]
      all_goals rfl
    have hmA : (maximalIdeal A).height = s.card := by
      have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      rw [← hs.2] at h1
      exact_mod_cast h1
    have : ((maximalIdeal A).map (C : A →+* A[X])).IsPrime :=
      inferInstance
    have hlt : (maximalIdeal A).map (C : A →+* A[X]) < Q :=
      lt_of_le_of_ne (Ideal.map_le_iff_le_comap.2 hcomap.ge)
        fun h => X_notMem_map_maximalIdeal (h ▸ hXQ)
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Polynomial.height_map_C, hmA] at h2
    have hD : ((s.card + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q R]
      exact_mod_cast h2
    have hcard : (insert (⟨t, htR⟩ : R) (s.image ι)).card + (∅ : Finset R).card ≤ s.card + 1 := by
      rw [Finset.card_empty, add_zero]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    obtain ⟨-, hrs', -, hdim⟩ := isRegularSystemOfParameters_union_of_card_le
      (t := insert ⟨t, htR⟩ (s.image ι)) (s := ∅) hD
      (by rw [@Finset.union_empty _ (fun a b => Classical.propDecidable (a = b))]; exact hspan) hcard
    rw [@Finset.union_empty _ (fun a b => Classical.propDecidable (a = b))] at hrs'
    exact ⟨hrs', hdim.symm⟩
  -- The residue field.
  have hιk : ∀ c : k, ι (algebraMap k A c) = algebraMap k R c := fun c => Subtype.ext (by
    rw [hι]
    exact (IsScalarTower.algebraMap_apply k E L c).symm)
  have hιm : ∀ a ∈ maximalIdeal A, ι a ∈ maximalIdeal R := fun a ha =>
    hjQ (C a) (by rw [← Ideal.mem_comap, hcomap]; exact ha)
  have hdiff : ∀ r : A[X], algebraMap A[X] R r - ι (r.coeff 0) ∈ maximalIdeal R := by
    intro r
    have h := hjQ _ (show r - C (r.coeff 0) ∈ Q by rw [hdivX]; exact Q.mul_mem_right _ hXQ)
    rw [map_sub] at h
    exact h
  have hres : (∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A) →
      ∀ x : R, ∃ c : k, x - algebraMap k R c ∈ maximalIdeal R := by
    intro hresA x
    obtain ⟨⟨p, ⟨q, hqQ⟩⟩, hxq⟩ := IsLocalization.surj Q.primeCompl x
    change x * algebraMap A[X] R q = algebraMap A[X] R p at hxq
    have hq0 := (hnot q).mp hqQ
    obtain ⟨cq, hcq⟩ := hresA (q.coeff 0)
    obtain ⟨cp, hcp⟩ := hresA (p.coeff 0)
    have hcq0 : cq ≠ 0 := by
      rintro rfl
      rw [(algebraMap k A).map_zero, sub_zero] at hcq
      exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hcq) hq0
    have hu : IsUnit (algebraMap k R cq) := (Ne.isUnit hcq0).map _
    refine ⟨cp / cq, ?_⟩
    have hc : algebraMap k R (cp / cq) * algebraMap k R cq = algebraMap k R cp := by
      rw [← map_mul, div_mul_cancel₀ _ hcq0]
    have key : (x - algebraMap k R (cp / cq)) * algebraMap k R cq =
        x * (algebraMap k R cq - ι (q.coeff 0)) +
          x * (ι (q.coeff 0) - algebraMap A[X] R q) + (x * algebraMap A[X] R q -
            algebraMap A[X] R p) + (algebraMap A[X] R p - ι (p.coeff 0)) +
          (ι (p.coeff 0) - algebraMap k R cp) := by
      rw [sub_mul, hc]
      ring
    refine (Ideal.mul_unit_mem_iff_mem _ hu).mp ?_
    rw [key]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) (hdiff p)) ?_
    · refine Ideal.mul_mem_left _ x ?_
      rw [← neg_sub, ← hιk, ← map_sub]
      exact neg_mem (hιm _ hcq)
    · refine Ideal.mul_mem_left _ x ?_
      rw [← neg_sub]
      exact neg_mem (hdiff q)
    · rw [hxq, sub_self]
      exact zero_mem _
    · rw [← hιk, ← map_sub]
      exact hιm _ hcp
  exact ⟨R, hlocR, ι, htR, hι, hchart,
    ⟨hregR, hfinR, hfracR, fun a => hRV a a.2, hdomR, hpartR⟩, hrsop, hres⟩

/-! ### Proposition 8.1, part 2, with the repair R3 -/

section Center

variable {A : Subalgebra k E} [IsLocalRing A] {t : L} {T : Subalgebra k L}

omit [IsLocalRing A] in
/-- **Proposition 8.1, part 2, of the note "tstar", with the repair R3 of its referee report.** Let `T` be the polynomial chart of `A` and `t`, with `t` transcendental over `E`. Let `O` be a valuation subring of `L` that contains `A`, such that each non-unit of `A` has value less than `1`, and such that the residue field of `O` is `k`. Then `O` contains `T` if and only if `O(t) < 1`, and `O` dominates `T` if and only if `O(t) < 1`. So `O` has a center on `T` if and only if it dominates `T`. -/
theorem center_iff_dominates (hT : IsPolynomialChart A t T) (ht : Transcendental E t)
    (O : ValuationSubring L) (hAO : ∀ a : A, algebraMap E L a ∈ O)
    (hAdom : ∀ a : A, ¬IsUnit a → O.valuation (algebraMap E L a) < 1)
    (hres : ∀ x ∈ O, ∃ c : k, O.valuation (x - algebraMap k L c) < 1) :
    ((∀ x ∈ T, x ∈ O) ↔ O.valuation t < 1) ∧
      (((∀ x ∈ T, x ∈ O) ∧ ∀ x : T, ¬IsUnit x → O.valuation (x : L) < 1) ↔
        O.valuation t < 1) := by
  let ι₀ : A →+* L := (algebraMap E L).comp (algebraMap A E)
  have hev : ∀ r : A[X], aeval t (r.map (algebraMap A E)) = r.eval₂ ι₀ t := fun r => by
    rw [aeval_def, eval₂_map]
  have hsplit : ∀ r : A[X], r.eval₂ ι₀ t = ι₀ (r.coeff 0) + t * r.divX.eval₂ ι₀ t := by
    intro r
    conv_lhs => rw [← X_mul_divX_add r]
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, add_comm]
  have hmemO : t ∈ O → ∀ r : A[X], r.eval₂ ι₀ t ∈ O := by
    intro htO r
    rw [eval₂_eq_sum_range]
    exact Subring.sum_mem O.toSubring fun i _ =>
      Subring.mul_mem _ (hAO (r.coeff i)) (Subring.pow_mem _ htO _)
  have hunit : ∀ a : A, IsUnit a → O.valuation (ι₀ a) = 1 := by
    intro a hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hab : ι₀ a * ι₀ b = 1 := by rw [← map_mul, hb, map_one]
    exact valuation_eq_one_of_mul_eq_one (V := O) (hAO a) (hAO b) hab
  -- If `O(t) < 1`, then `O(r(t)) = 1` for `r(0)` a unit and `O(r(t)) < 1` otherwise.
  have hval : O.valuation t < 1 → ∀ r : A[X],
      (IsUnit (r.coeff 0) → O.valuation (r.eval₂ ι₀ t) = 1) ∧
        (¬IsUnit (r.coeff 0) → O.valuation (r.eval₂ ι₀ t) < 1) := by
    intro htv r
    have htO : t ∈ O := (O.valuation_le_one_iff t).mp htv.le
    have hrest : O.valuation (t * r.divX.eval₂ ι₀ t) < 1 := by
      rw [map_mul]
      calc O.valuation t * O.valuation (r.divX.eval₂ ι₀ t) ≤ O.valuation t * 1 :=
            mul_le_mul_right ((O.valuation_le_one_iff _).mpr (hmemO htO _)) _
        _ < 1 := by rwa [mul_one]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [hsplit, O.valuation.map_add_eq_of_lt_left (by rw [hunit _ hu]; exact hrest), hunit _ hu]
    · rw [hsplit]
      exact O.valuation.map_add_lt (hAdom _ hu) hrest
  have htT : t ∈ T := (hT t).mpr ⟨X, 1, by simp, by simp⟩
  -- A center on `T` forces `O(t) < 1`.
  have hfwd : (∀ x ∈ T, x ∈ O) → O.valuation t < 1 := by
    intro hTO
    have htO := hTO t htT
    refine lt_of_le_of_ne ((O.valuation_le_one_iff t).mpr htO) fun h1 => ?_
    obtain ⟨c, hc⟩ := hres t htO
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, h1] at hc
      exact lt_irrefl _ hc
    have hevc : aeval t ((X - C (algebraMap k A c)).map (algebraMap A E)) =
        t - algebraMap k L c := by
      rw [Polynomial.map_sub, map_X, map_C, map_sub, aeval_X, aeval_C]
      congr 1
      exact (IsScalarTower.algebraMap_apply k E L c).symm
    have hne : t - algebraMap k L c ≠ 0 := fun h0 => ht ⟨X - C (algebraMap k E c),
      X_sub_C_ne_zero _, by
        rw [map_sub, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply k E L c]
        exact h0⟩
    have hmem : (t - algebraMap k L c)⁻¹ ∈ T := by
      refine (hT _).mpr ⟨1, X - C (algebraMap k A c), ?_, ?_⟩
      · rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, IsUnit.neg_iff]
        exact (Ne.isUnit hc0).map _
      · rw [hevc, Polynomial.map_one, map_one, inv_mul_cancel₀ hne]
    have hle := (O.valuation_le_one_iff _).mpr (hTO _ hmem)
    have h1' : O.valuation (t - algebraMap k L c)⁻¹ * O.valuation (t - algebraMap k L c) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have h2 : O.valuation (t - algebraMap k L c)⁻¹ * O.valuation (t - algebraMap k L c) < 1 :=
      calc _ ≤ 1 * O.valuation (t - algebraMap k L c) := mul_le_mul_left hle _
        _ < 1 := by rwa [one_mul]
    exact h2.ne h1'
  -- If `O(t) < 1`, then `T ⊆ O`.
  have hbwd : O.valuation t < 1 → ∀ x ∈ T, x ∈ O := by
    intro htv x hx
    obtain ⟨p, q, hq0, hxpq⟩ := (hT x).mp hx
    rw [hev, hev] at hxpq
    have htO : t ∈ O := (O.valuation_le_one_iff t).mp htv.le
    have hq1 := (hval htv q).1 hq0
    have h := congrArg O.valuation hxpq
    rw [map_mul, hq1, mul_one] at h
    rw [← O.valuation_le_one_iff, h]
    exact (O.valuation_le_one_iff _).mpr (hmemO htO p)
  refine ⟨⟨hfwd, hbwd⟩, ⟨fun h => hfwd h.1, fun htv => ⟨hbwd htv, fun x hx => ?_⟩⟩⟩
  -- If `O(t) < 1`, then `O` dominates `T`.
  have hxO : (x : L) ∈ O := hbwd htv x x.2
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hxO) fun hx1 => hx ?_
  obtain ⟨p, q, hq0, hxpq⟩ := (hT x).mp x.2
  rw [hev, hev] at hxpq
  have hx0 : (x : L) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hx1
    exact zero_ne_one hx1
  have hp1 : O.valuation (p.eval₂ ι₀ t) = 1 := by
    rw [← hxpq, map_mul, hx1, one_mul, (hval htv q).1 hq0]
  have hp0 : IsUnit (p.coeff 0) := by
    by_contra hp
    exact ((hval htv p).2 hp).ne hp1
  have hmem : (x : L)⁻¹ ∈ T := by
    refine (hT _).mpr ⟨q, p, hp0, ?_⟩
    rw [hev, hev, ← hxpq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change (x : L) * (x : L)⁻¹ = 1
  exact mul_inv_cancel₀ hx0

variable {Ω : Type*} [Field Ω]

/-- **The condition of the repair R3.** Let `τ : L → Ω` be a field map and let `W` be a valuation subring of `Ω`. Suppose that `τ(t) π = t₁ - β` with `π ≠ 0`, and that `v(t₁ - b) < v(b - β)`. Then `v(τ(t)) < 1` if and only if `v(b - β) < v(π)`. In the additive notation of the note this is `ν(π) < ν̄(b - β)`. -/
theorem valuation_lt_one_iff_of_conj (τ : L →+* Ω) (W : ValuationSubring Ω) {t₁ b β π : Ω}
    (hτ : τ t * π = t₁ - β) (hπ : π ≠ 0) (hclose : W.valuation (t₁ - b) < W.valuation (b - β)) :
    (W.comap τ).valuation t < 1 ↔ W.valuation (b - β) < W.valuation π := by
  rw [valuation_comap_lt_one_iff W τ t]
  have hsum : t₁ - β = (t₁ - b) + (b - β) := by ring
  have hval : W.valuation (t₁ - β) = W.valuation (b - β) := by
    rw [hsum, W.valuation.map_add_eq_of_lt_right hclose]
  have hτ' : τ t = (t₁ - β) / π := by rw [← hτ, mul_div_cancel_right₀ _ hπ]
  rw [hτ', map_div₀, hval, div_lt_one₀ ((Valuation.pos_iff _).mpr hπ)]

omit [IsLocalRing A] in
/-- **Proposition 8.1, part 2, of the note "tstar", with the repair R3, for the conjugate valuation.** Let `T` be the polynomial chart of `A` and `t`, let `τ : L → Ω` be a field map, and let `O = W ∘ τ` satisfy the hypotheses of `center_iff_dominates`. Suppose that `τ(t) π = t₁ - β` with `π ≠ 0` and `v(t₁ - b) < v(b - β)`. Then `O` has a center on `T` if and only if `v(b - β) < v(π)`, and `O` dominates `T` if and only if `v(b - β) < v(π)`. Theorem 7.1 of the note does not use this result. -/
theorem center_iff_dominates_of_conj (hT : IsPolynomialChart A t T) (ht : Transcendental E t)
    (τ : L →+* Ω) (W : ValuationSubring Ω) (hAO : ∀ a : A, algebraMap E L a ∈ W.comap τ)
    (hAdom : ∀ a : A, ¬IsUnit a → (W.comap τ).valuation (algebraMap E L a) < 1)
    (hres : ∀ x ∈ W.comap τ, ∃ c : k, (W.comap τ).valuation (x - algebraMap k L c) < 1)
    {t₁ b β π : Ω} (hτ : τ t * π = t₁ - β) (hπ : π ≠ 0)
    (hclose : W.valuation (t₁ - b) < W.valuation (b - β)) :
    ((∀ x ∈ T, x ∈ W.comap τ) ↔ W.valuation (b - β) < W.valuation π) ∧
      (((∀ x ∈ T, x ∈ W.comap τ) ∧
          ∀ x : T, ¬IsUnit x → (W.comap τ).valuation (x : L) < 1) ↔
        W.valuation (b - β) < W.valuation π) := by
  rw [← valuation_lt_one_iff_of_conj τ W hτ hπ hclose]
  exact center_iff_dominates hT ht (W.comap τ) hAO hAdom hres

end Center

end T5PolynomialChart

end Singularity
