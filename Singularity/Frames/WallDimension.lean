/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallChart
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Dimension of the degree `0` part at the centre of the wall descent

This file proves the dimension half of step 2 of the paper proof of (A') of the plan for P2
(`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue #1432): the degree `0` part `B₀` of the graded
local ring at the centre `y` has the same dimension as `D_y`, and so has each quotient `B₀ / I`
and `D_y / I D_y`. With `Singularity.WallQuotient.HomChart.maximalIdeal_eq` this is what makes
`B₀` log regular.

## Pure local maps

A local map `f : A → R` of local rings is pure with primary fibre (`IsPureLocal`) if every ideal
`J` of `A` is the contraction of `J R`, and the maximal ideal of `A` generates an ideal of `R`
whose radical is the maximal ideal of `R`. Then `A` is Noetherian when `R` is, and for Noetherian
`A` and `R`:

* `Singularity.WallQuotient.IsPureLocal.ringKrullDim_eq`: `dim A = dim R`.
* `Singularity.WallQuotient.IsPureLocal.ringKrullDim_quotient_eq`: `dim A / I = dim R / I R` for
  every ideal `I` of `A` other than `A`.

The bound `dim R ≤ dim A` comes from Krull's height theorem: a system of parameters of `A` maps to
elements of `R` that cut out the closed point, since the fibre is primary. The bound `dim A ≤ dim R`
is by induction on `dim R`. If `dim R = 0`, every element of the maximal ideal of `A` maps to a
nilpotent, so it is nilpotent by purity. Otherwise no minimal prime of `R` contracts to the maximal
ideal of `A`, so prime avoidance gives an `x` in the maximal ideal of `A` whose image is in no
minimal prime of `R`. Then `dim R / (x) < dim R`, the map `A / (x) → R / (x)` is again pure with
primary fibre, and `dim A ≤ dim A / (x) + 1`. No flatness is used.

## The wall descent

For a graded `D` (`IsGraded`), the map `locMap : B₀ → D_y` is pure by
`Singularity.WallQuotient.exists_expansion`: if `κ ∈ B₀` lies in `J D_y`, then `κ = ∑ κ_i μ_i`
with `κ_i ∈ J` and `μ_i ∈ B₀`. Its fibre is primary as soon as `D_y` has a homogeneous chart and
a homogeneous unit `υ t^e` with `e ≥ 1`: the `e`-th power of a monomial or a parameter `κ t^d` of
the chart is `κ^e υ^{-d} t^0` times the unit `υ^d t^{e d}`. This needs neither (W0) nor
`H_y = eℤ`.

* `Singularity.WallQuotient.comap_map_locMap`: `J D_y ∩ B₀ = J`.
* `Singularity.WallQuotient.isNoetherianRing_degZero`: `B₀` is Noetherian when `D` is.
* `Singularity.WallQuotient.HomChart.isPureLocal_locMap`.
* `Singularity.WallQuotient.HomChart.ringKrullDim_degZero`: `dim B₀ = dim D_y`.
* `Singularity.WallQuotient.HomChart.ringKrullDim_degZero_quotient`: `dim B₀ / I = dim D_y / I D_y`.
* `Singularity.WallQuotient.radical_comap_map_locMap`: `√(I D_y) ∩ B₀ = √I`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

section Pure

universe u v

/-- Quotients of a ring by ideals with the same radical have the same dimension. -/
theorem ringKrullDim_quotient_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.radical = J.radical) : ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ J) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical I, h,
    PrimeSpectrum.zeroLocus_radical]

/-- A surjective map of local rings sends the maximal ideal into the maximal ideal. -/
theorem map_mem_maximalIdeal_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] {g : A →+* B} (hg : Function.Surjective g) {x : A}
    (hx : x ∈ maximalIdeal A) : g x ∈ maximalIdeal B := by
  refine (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ ?_)
  obtain ⟨b, hb⟩ := hg (hu.unit⁻¹ : Bˣ)
  have h1 : g (x * b) = 1 := by rw [map_mul, hb, IsUnit.mul_val_inv]
  have h2 := (isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).mp (Ideal.mul_mem_right b _ hx))).map g
  rw [map_sub, map_one, h1, sub_self] at h2
  exact not_isUnit_zero h2

open scoped Pointwise in
/-- If `x` lies in no minimal prime of `R`, then `dim R / (x) + 1 ≤ dim R`. -/
theorem ringKrullDim_quotient_span_succ_le {R : Type*} [CommRing R] {x : R}
    (hx : ∀ Q ∈ minimalPrimes R, x ∉ Q) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim R := by
  have h : Ideal.span {x} = x • (⊤ : Ideal R) := by simp [← Submodule.ideal_span_singleton_smul]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R h).toRingEquiv,
    ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  refine Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes fun Q hQ ↦ hx Q ?_
  rwa [Module.annihilator_eq_bot.mpr inferInstance] at hQ

theorem le_of_add_one_le_add_one {d : WithBot ℕ∞} {n : ℕ} (h : d + 1 ≤ (n : WithBot ℕ∞) + 1) :
    d ≤ n := by
  induction d with
  | bot => exact bot_le
  | coe d =>
    norm_cast at h ⊢
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h

/-- If every ideal of `A` is the contraction of its extension along `f : A → R`, and `R` is
Noetherian, then `A` is Noetherian. -/
theorem isNoetherianRing_of_comap_map {A R : Type*} [CommRing A] [CommRing R] [IsNoetherianRing R]
    {f : A →+* R} (h : ∀ J : Ideal A, (J.map f).comap f = J) : IsNoetherianRing A := by
  have hmono : StrictMono fun J : Ideal A ↦ J.map f := fun J K hJK ↦
    lt_of_le_of_ne (Ideal.map_mono hJK.le) fun e ↦ hJK.ne (by
      rw [← h J, ← h K]
      exact congrArg (Ideal.comap f) e)
  exact isNoetherian_iff.mpr hmono.wellFoundedGT

variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]

/-- The local map `f : A → R` is pure with primary fibre: every ideal `J` of `A` is the contraction
of `J R`, and the maximal ideal of `A` generates an ideal of `R` whose radical is the maximal
ideal. -/
structure IsPureLocal (f : A →+* R) : Prop where
  comap_map : ∀ J : Ideal A, (J.map f).comap f = J
  maximalIdeal_le : maximalIdeal R ≤ ((maximalIdeal A).map f).radical

namespace IsPureLocal

variable {f : A →+* R}

theorem mem_maximalIdeal (hf : IsPureLocal f) {x : A} (hx : x ∈ maximalIdeal A) :
    f x ∈ maximalIdeal R := by
  refine (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦
    mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hx) ?_)
  have h : (Ideal.span {x}).map f = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_top.mpr hu
  have := hf.comap_map (Ideal.span {x})
  rw [h, Ideal.comap_top] at this
  exact Ideal.span_singleton_eq_top.mp this.symm

theorem map_maximalIdeal_le (hf : IsPureLocal f) : (maximalIdeal A).map f ≤ maximalIdeal R :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ hf.mem_maximalIdeal hx

/-- The source of a pure map to a Noetherian ring is Noetherian. -/
theorem isNoetherianRing (hf : IsPureLocal f) [IsNoetherianRing R] : IsNoetherianRing A :=
  isNoetherianRing_of_comap_map hf.comap_map

/-- A prime of `R` that contains the maximal ideal of `A` is the maximal ideal of `R`. -/
theorem eq_maximalIdeal (hf : IsPureLocal f) {Q : Ideal R} [Q.IsPrime]
    (hQ : maximalIdeal A ≤ Q.comap f) : Q = maximalIdeal R :=
  le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top') (hf.maximalIdeal_le.trans
    ((Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr hQ)).trans_eq ‹Q.IsPrime›.radical))

/-- The map `A / I → R / I R` is again pure with primary fibre. -/
theorem quotient (hf : IsPureLocal f) (I : Ideal A) [IsLocalRing (A ⧸ I)]
    [IsLocalRing (R ⧸ I.map f)] :
    IsPureLocal (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) where
  comap_map J := by
    refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨K, hIK, rfl⟩ : ∃ K : Ideal A, I ≤ K ∧ K.map (Ideal.Quotient.mk I) = J :=
      ⟨_, fun x hx ↦ Ideal.mem_comap.mpr (by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact J.zero_mem), Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J⟩
    have hmap : (K.map (Ideal.Quotient.mk I)).map
        (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) =
          (K.map f).map (Ideal.Quotient.mk (I.map f)) := by
      rw [Ideal.map_map, Ideal.quotientMap_comp_mk, Ideal.map_map]
    rw [Ideal.mem_comap, hmap, Ideal.quotientMap_mk,
      Ideal.mem_quotient_iff_mem (Ideal.map_mono hIK)] at ha
    rw [Ideal.mem_quotient_iff_mem hIK, ← hf.comap_map K]
    exact ha
  maximalIdeal_le x hx := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : x ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr
      (mem_nonunits_iff.mpr fun h ↦
        mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hx) (h.map _))
    obtain ⟨n, hn⟩ := hf.maximalIdeal_le hx'
    refine ⟨n, ?_⟩
    have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (I.map f)) hn
    rw [map_pow] at h
    rw [Ideal.map_map, ← Ideal.quotientMap_comp_mk Ideal.le_comap_map, ← Ideal.map_map] at h
    refine Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_) h
    exact map_mem_maximalIdeal_of_surjective Ideal.Quotient.mk_surjective ha

/-- If `dim R ≤ 0`, then `dim A ≤ 0`. -/
theorem krullDimLE_zero (hf : IsPureLocal f) [Ring.KrullDimLE 0 R] : Ring.KrullDimLE 0 A := by
  refine Ring.krullDimLE_zero_iff.mpr fun p hp ↦ ?_
  have hle : maximalIdeal A ≤ p := fun x hx ↦ by
    have hn : IsNilpotent (f x) := nilpotent_iff_mem_prime.mpr fun Q hQ ↦ by
      rw [IsLocalRing.eq_maximalIdeal (Ring.krullDimLE_zero_iff.mp inferInstance Q hQ)]
      exact hf.mem_maximalIdeal hx
    obtain ⟨n, hn⟩ := hn
    have h : x ^ n ∈ ((⊥ : Ideal A).map f).comap f := by
      rw [Ideal.mem_comap, map_pow, hn]
      exact Ideal.zero_mem _
    rw [hf.comap_map, Ideal.mem_bot] at h
    exact hp.mem_of_pow_mem n (h ▸ p.zero_mem)
  rw [le_antisymm (le_maximalIdeal hp.ne_top) hle]
  exact maximalIdeal.isMaximal A

/-- The bound `dim R ≤ dim A`: a system of parameters of `A` cuts out the closed point of `R`. -/
theorem ringKrullDim_le [IsNoetherianRing A] [IsNoetherianRing R] (hf : IsPureLocal f) :
    ringKrullDim R ≤ ringKrullDim A := by
  classical
  obtain ⟨s, hs, hcard⟩ := (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
  have hjac : ((s.image f : Finset R) : Set R) ⊆ Ring.jacobson R := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    rw [← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _ (hf.mem_maximalIdeal (hs.1.2 (Ideal.subset_span ha)))
  set K := Ideal.span ((s.image f : Finset R) : Set R)
  have hker : RingHom.ker (Ideal.Quotient.mk K) ≤ maximalIdeal R := by
    rw [Ideal.mk_ker]
    refine Ideal.span_le.mpr fun z hz ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hf.mem_maximalIdeal (hs.1.2 (Ideal.subset_span ha))
  have h0 : ringKrullDim (R ⧸ K) ≤ (0 : ℕ) := by
    refine Ring.krullDimLE_iff.mp (Ring.krullDimLE_zero_iff.mpr fun Q hQ ↦ ?_)
    have hQ' : Q.comap (Ideal.Quotient.mk K) = maximalIdeal R := by
      refine hf.eq_maximalIdeal ?_
      have hsP : Ideal.span (s : Set A) ≤ (Q.comap (Ideal.Quotient.mk K)).comap f := by
        refine Ideal.span_le.mpr fun a ha ↦ ?_
        rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f ha)))]
        exact Q.zero_mem
      exact hs.2 ⟨inferInstance, hsP⟩ (le_maximalIdeal Ideal.IsPrime.ne_top')
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, hQ']
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker
  calc ringKrullDim R ≤ _ + ((s.image f).card : WithBot ℕ∞) :=
        ringKrullDim_le_ringKrullDim_quotient_add_card _ hjac
    _ ≤ (0 : ℕ) + (s.card : WithBot ℕ∞) := by
        gcongr
        exact_mod_cast Finset.card_image_le
    _ = (maximalIdeal A).height := by rw [Nat.cast_zero, zero_add]; exact_mod_cast hcard
    _ ≤ ringKrullDim A := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

end IsPureLocal

/-- The bound `dim A ≤ dim R` for a pure local map with primary fibre, by induction on `dim R`. -/
theorem IsPureLocal.ringKrullDim_le_of_le (n : ℕ) : ∀ {A : Type u} {R : Type v} [CommRing A]
    [CommRing R] [IsLocalRing A] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing R]
    {f : A →+* R}, IsPureLocal f → ringKrullDim R ≤ n → ringKrullDim A ≤ n := by
  induction n with
  | zero =>
    intro A R _ _ _ _ _ _ f hf h
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h
    exact Ring.krullDimLE_iff.mp hf.krullDimLE_zero
  | succ n ih =>
    intro A R _ _ _ _ _ _ f hf h
    by_cases h0 : ringKrullDim R ≤ (0 : ℕ)
    · have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h0
      exact (Ring.krullDimLE_iff.mp hf.krullDimLE_zero).trans (by exact_mod_cast Nat.zero_le _)
    have hmin : ∀ Q ∈ minimalPrimes R, ¬ maximalIdeal R ≤ Q := fun Q hQ hle ↦ h0 <|
      Ring.krullDimLE_iff.mp <| Ring.krullDimLE_zero_iff.mpr fun P hP ↦ by
        have hQP : Q ≤ P := hQ.2 ⟨hP, bot_le⟩ ((le_maximalIdeal hP.ne_top).trans hle)
        rw [le_antisymm (le_maximalIdeal hP.ne_top) (hle.trans hQP)]
        exact maximalIdeal.isMaximal R
    have hfin := minimalPrimes.finite_of_isNoetherianRing R
    obtain ⟨x, hxm, hx⟩ : ∃ x ∈ maximalIdeal A, ∀ Q ∈ minimalPrimes R, f x ∉ Q := by
      by_contra! hc
      have hsub : (maximalIdeal A : Set A) ⊆
          ⋃ Q ∈ (hfin.toFinset : Set (Ideal R)), (Q.comap f : Set A) := fun x hx ↦ by
        obtain ⟨Q, hQ, hxQ⟩ := hc x hx
        exact Set.mem_biUnion (by simpa using hQ) hxQ
      obtain ⟨Q, hQ, hle⟩ := (Ideal.subset_union_prime (f := fun Q : Ideal R ↦ Q.comap f) ⊥ ⊥
        fun (Q : Ideal R) hQ _ _ ↦
          have : Q.IsPrime := (hfin.mem_toFinset.mp hQ).1.1
          Ideal.comap_isPrime f Q).mp hsub
      have hQ' := hfin.mem_toFinset.mp hQ
      have : Q.IsPrime := hQ'.1.1
      exact hmin Q hQ' (hf.eq_maximalIdeal hle).ge
    set I := Ideal.span {x}
    have hI : I ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have hIR : I.map f = Ideal.span {f x} := by rw [Ideal.map_span, Set.image_singleton]
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal A).ne_top hI)
    have : Nontrivial (R ⧸ I.map f) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top ((Ideal.map_mono hI).trans hf.map_maximalIdeal_le))
    have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalRing (R ⧸ I.map f) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hR : ringKrullDim (R ⧸ I.map f) ≤ n := by
      rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hIR)]
      refine le_of_add_one_le_add_one ((ringKrullDim_quotient_span_succ_le hx).trans ?_)
      exact_mod_cast h
    have hA := ih (hf.quotient I) hR
    have hjac : ({x} : Set A) ⊆ Ring.jacobson A := by
      rw [Set.singleton_subset_iff, ← Ideal.jacobson_bot]
      exact maximalIdeal_le_jacobson _ hxm
    calc ringKrullDim A ≤ ringKrullDim (A ⧸ I) + ({x} : Set A).encard :=
          ringKrullDim_le_ringKrullDim_quotient_add_encard _ hjac
      _ ≤ (n : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) := by
          rw [Set.encard_singleton]
          exact add_le_add hA le_rfl
      _ = ((n + 1 : ℕ) : WithBot ℕ∞) := by norm_cast

namespace IsPureLocal

variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
  {f : A →+* R}

/-- A pure local map with primary fibre between Noetherian local rings preserves dimension. -/
theorem ringKrullDim_eq [IsNoetherianRing A] [IsNoetherianRing R] (hf : IsPureLocal f) :
    ringKrullDim A = ringKrullDim R := by
  refine le_antisymm ?_ hf.ringKrullDim_le
  obtain ⟨s, -, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hn : ringKrullDim R = (s.card : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  rw [hn]
  exact IsPureLocal.ringKrullDim_le_of_le s.card hf hn.le

/-- A pure local map with primary fibre preserves the dimension of quotients. -/
theorem ringKrullDim_quotient_eq [IsNoetherianRing A] [IsNoetherianRing R] (hf : IsPureLocal f)
    (I : Ideal A) (hI : I ≤ maximalIdeal A) :
    ringKrullDim (A ⧸ I) = ringKrullDim (R ⧸ I.map f) := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal A).ne_top hI)
  have : Nontrivial (R ⧸ I.map f) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal R).ne_top ((Ideal.map_mono hI).trans hf.map_maximalIdeal_le))
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ I.map f) := .of_surjective' _ Ideal.Quotient.mk_surjective
  exact (hf.quotient I).ringKrullDim_eq

/-- Contraction commutes with radicals along a pure map. -/
theorem comap_radical_map (hf : IsPureLocal f) (I : Ideal A) :
    (I.map f).radical.comap f = I.radical := by
  rw [Ideal.comap_radical, hf.comap_map]

end IsPureLocal

end Pure

section Wall

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

theorem frac_pow {κ : F} {d : ℤ} (h : IsFrac D y κ d) (n : ℕ) :
    frac D y κ d ^ n = frac D y (κ ^ n) (n * d) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, frac_one]
  | succ n ih =>
    rw [pow_succ, ih, frac_mul (h.pow n) h, pow_succ]
    congr 1
    push_cast
    ring

/-- Every ideal `J` of `B₀` is the contraction of `J D_y`. -/
theorem comap_map_locMap (hD : IsGraded D) (J : Ideal (degZero D y)) :
    (J.map (locMap D y)).comap (locMap D y) = J := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap, Ideal.map, Set.image_eq_range] at hx
  obtain ⟨S, μ, hμ, hκ⟩ := exists_expansion hD (ι := (J : Set (degZero D y)))
    (fun i ↦ ((i : degZero D y) : F)) 0 (fun i ↦ mem_degZero.mp (i : degZero D y).2)
    (mem_degZero.mp x.2) hx
  have hμ' : ∀ i, (μ i) ∈ degZero D y := fun i ↦ mem_degZero.mpr ((hμ i).of_eq rfl (by simp))
  have hx' : x = ∑ i ∈ S, (i : degZero D y) * ⟨μ i, hμ' i⟩ := Subtype.ext (by
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    exact hκ)
  rw [hx']
  exact J.sum_mem fun i _ ↦ J.mul_mem_right _ i.2

/-- `B₀` is Noetherian when `D` is. -/
theorem isNoetherianRing_degZero (hD : IsGraded D) [IsNoetherianRing D] :
    IsNoetherianRing (degZero D y) := by
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  exact isNoetherianRing_of_comap_map (comap_map_locMap hD)

/-- Contraction to `B₀` commutes with radicals: `√(I D_y) ∩ B₀ = √I`. -/
theorem radical_comap_map_locMap (hD : IsGraded D) (I : Ideal (degZero D y)) :
    (I.map (locMap D y)).radical.comap (locMap D y) = I.radical := by
  rw [Ideal.comap_radical, comap_map_locMap hD]

section Unit

variable {υ : F} {e : ℕ}

/-- The `e`-th power of a fraction `κ t^d` in the maximal ideal of `D_y` lies in the ideal
generated by the maximal ideal of `B₀`: it is `κ^e υ^{-d} t^0` times `υ^d t^{d e}`. -/
theorem pow_mem_map_maximalIdeal [NeZero e] (hυ : IsFrac D y υ e) (hυ' : IsFrac D y υ⁻¹ (-e))
    (hυ0 : υ ≠ 0) {κ : F} {d : ℤ} (hκ : IsFrac D y κ d)
    (hm : frac D y κ d ∈ maximalIdeal (Localization.AtPrime y)) :
    frac D y κ d ^ e ∈ (maximalIdeal (degZero D y)).map (locMap D y) := by
  have hz : IsFrac D y (κ ^ e * υ ^ (-d)) 0 :=
    ((hκ.pow e).mul (hυ.zpow hυ' (-d))).of_eq rfl (by ring)
  have hzm : (⟨_, mem_degZero.mpr hz⟩ : degZero D y) ∈ maximalIdeal (degZero D y) := by
    refine mem_maximalIdeal_of_locMap ?_
    rw [locMap_apply]
    show frac D y (κ ^ e * υ ^ (-d)) 0 ∈ _
    rw [frac_mul_of_eq (hκ.pow e) (hυ.zpow hυ' (-d)) (by ring), ← frac_pow hκ]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hm e (Nat.pos_of_ne_zero NeZero.out))
  have hmap := Ideal.mem_map_of_mem (locMap D y) hzm
  rw [locMap_apply] at hmap
  have hκe : κ ^ e = κ ^ e * υ ^ (-d) * υ ^ d := by
    rw [mul_assoc, ← zpow_add₀ hυ0, neg_add_cancel, zpow_zero, mul_one]
  rw [frac_pow hκ, hκe, frac_mul_of_eq hz (hυ.zpow hυ' d) (by ring)]
  exact Ideal.mul_mem_right _ _ hmap

end Unit

namespace HomChart

variable {π : Ideal (Localization.AtPrime y)} {υ : F} {e : ℕ}

/-- The fibre of `B₀ → D_y` is primary: the maximal ideal of `D_y` is the radical of the ideal
generated by the maximal ideal of `B₀`, as soon as `υ t^e` is a homogeneous unit with `e ≥ 1`. -/
theorem maximalIdeal_le_radical [NeZero e] (Ch : HomChart D y π) (hυ : IsFrac D y υ e)
    (hυ' : IsFrac D y υ⁻¹ (-e)) (hυ0 : υ ≠ 0) : maximalIdeal (Localization.AtPrime y) ≤
      ((maximalIdeal (degZero D y)).map (locMap D y)).radical := by
  rw [← Ch.span_gen, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨e, pow_mem_map_maximalIdeal hυ hυ' hυ0 (Ch.isFrac_gen i) ?_⟩
  rw [← Ch.span_gen]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The map `B₀ → D_y` is pure with primary fibre. -/
theorem isPureLocal_locMap [NeZero e] (Ch : HomChart D y π) (hD : IsGraded D) (hυ : IsFrac D y υ e)
    (hυ' : IsFrac D y υ⁻¹ (-e)) (hυ0 : υ ≠ 0) : IsPureLocal (locMap D y) :=
  ⟨comap_map_locMap hD, Ch.maximalIdeal_le_radical hυ hυ' hυ0⟩

/-- `dim B₀ = dim D_y`. -/
theorem ringKrullDim_degZero [NeZero e] (Ch : HomChart D y π) [IsNoetherianRing D] (hD : IsGraded D)
    (hυ : IsFrac D y υ e) (hυ' : IsFrac D y υ⁻¹ (-e)) (hυ0 : υ ≠ 0) :
    ringKrullDim (degZero D y) = ringKrullDim (Localization.AtPrime y) := by
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have := isNoetherianRing_degZero (y := y) hD
  exact (Ch.isPureLocal_locMap hD hυ hυ' hυ0).ringKrullDim_eq

/-- `dim B₀ / I = dim D_y / I D_y` for every proper ideal `I` of `B₀`. -/
theorem ringKrullDim_degZero_quotient [NeZero e] (Ch : HomChart D y π) [IsNoetherianRing D]
    (hD : IsGraded D)
    (hυ : IsFrac D y υ e) (hυ' : IsFrac D y υ⁻¹ (-e)) (hυ0 : υ ≠ 0) (I : Ideal (degZero D y))
    (hI : I ≤ maximalIdeal (degZero D y)) :
    ringKrullDim (degZero D y ⧸ I) =
      ringKrullDim (Localization.AtPrime y ⧸ I.map (locMap D y)) := by
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have := isNoetherianRing_degZero (y := y) hD
  exact (Ch.isPureLocal_locMap hD hυ hυ' hυ0).ringKrullDim_quotient_eq I hI

end HomChart

end Wall

end Singularity.WallQuotient
