/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.CenterChart
import Singularity.Scheme.BlowupCompositeCharts
import Singularity.Scheme.BlowupSequence

/-!
# The center of a valuation along blowups of closed points

This file proves Step 4 of the proof of Proposition 22.3.4 of Volume 10. Let `A ⊆ V` be a Noetherian ring with fraction field `K`, where `V` is a valuation ring of `K`, let `t, h ∈ A` with `v(t) < 1` and `t ∣ h`, and let `X_N ⟶ ... ⟶ X_0 = Spec A` be a sequence of blowups of closed points (`IsBlowupSequence`). Let `l : Spec V ⟶ X_N` lift `Spec V ⟶ Spec A`. Then there is an affine open set `U` of `X_N` that contains the center `l(closed point)` such that each element `c` of the image `B` of `Γ(X_N, U)` in `K` has a denominator `m ∈ A` with `m c ∈ A` and `m` a divisor of a power of `h` in the local ring of `B` at the center of `V`.

The book builds rings `A = B_0 ⊆ B_1 ⊆ ... ⊆ B_N` with `B_i = B_{i-1}[f_1/g, ..., f_m/g]`, where either `|g| = 1` or `g` divides `t` in `B_i`. Here `B_i` is the image of the sections over the chart of the blowup (`BlowupChartData`) that contains the center, with `g` its generator. If the blown up point is not the center, some `f` in its ideal is not in the prime of the center, and `f = g r` gives `|g| = 1`. If it is the center, then `t` is in its ideal, and `t = g r`.

## Main results

* `Singularity.dvdPowSubmonoid`: the elements of `K` that divide a power of `h` in the local ring of `B` at the center of `V`.
* `Singularity.IsBlowupSequence.exists_affineOpen_dvdPow`: Step 4 of the proof of Proposition 22.3.4.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {K : Type u} [Field K] (V : ValuationSubring K)

/-- The elements `m` of `K` that divide a power of `h` in the local ring of `B` at the center of `V`: `s h ^ N = m r` with `r, s ∈ B` and `v(s) = 1`. -/
def dvdPowSubmonoid (B : Subring K) (h : K) : Submonoid K where
  carrier := {m | ∃ N : ℕ, ∃ r ∈ B, ∃ s ∈ B, V.valuation s = 1 ∧ s * h ^ N = m * r}
  mul_mem' := by
    rintro m m' ⟨N, r, hr, s, hs, hs1, he⟩ ⟨N', r', hr', s', hs', hs1', he'⟩
    refine ⟨N + N', r * r', mul_mem hr hr', s * s', mul_mem hs hs',
      by rw [map_mul, hs1, hs1', one_mul], ?_⟩
    rw [pow_add, show s * s' * (h ^ N * h ^ N') = s * h ^ N * (s' * h ^ N') by ring, he, he']
    ring
  one_mem' := ⟨0, 1, one_mem _, 1, one_mem _, map_one _, by rw [pow_zero]⟩

variable {V}

theorem dvdPowSubmonoid_mono {B B' : Subring K} (hBB' : B ≤ B') (h : K) :
    dvdPowSubmonoid V B h ≤ dvdPowSubmonoid V B' h := by
  rintro m ⟨N, r, hr, s, hs, hs1, he⟩
  exact ⟨N, r, hBB' hr, s, hBB' hs, hs1, he⟩

variable {k : Type u} [Field k] [Algebra k K] {A : Subalgebra k K}
  {hAV : ∀ a : A, algebraMap A K a ∈ V}

/-- **Step 4 of the proof of Proposition 22.3.4.** Let `A ⊆ V` be Noetherian, let `t, h ∈ A` with `v(t) < 1` and `t ∣ h`, and let `π : W ⟶ Spec A` be a composite of blowups of closed points. Then `W` is locally Noetherian, and for each lift `l : Spec V ⟶ W` of `Spec V ⟶ Spec A` there is an affine open set `U` of `W` that contains `l(closed point)` with the following property. Let `ψ : Γ(W, U) → K` be the pull back along `l` (`sectionVal`). Each `ψ(x)` has a denominator `m ∈ A`, with `m ψ(x) ∈ A`, that divides a power of `h` in the local ring of the image of `ψ` at the center of `V`.

The proof is by induction on the sequence. For `Spec A` itself take `U = Spec A` and `m = 1`. For a blowup `b : W' ⟶ W` of a closed point `Q`, take the chart `V_j` of `b` over `U` that contains the center, with generator `g` of the ideal of `Q` on `U`. Each section `c` over `V_j` has `g^n c = a` with `a ∈ Γ(W, U)`, so the denominators of `a` and `g^n` over `U` give a denominator of `c`. The element `g` divides a power of `h`: if the center of `V` on `W` is `Q`, then `t` lies in the ideal of `Q`, so `g` divides `t`, and otherwise `g` divides an element of value `1`. -/
theorem IsBlowupSequence.exists_affineOpen_dvdPow [IsNoetherianRing A] {t h : A}
    (ht : V.valuation (t : K) < 1) (hth : t ∣ h) {X : (Spec (.of A)).IdealSheafData}
    {W : Scheme.{u}} {π : W ⟶ Spec (.of A)} {X' B' : W.IdealSheafData}
    (hπ : IsBlowupSequence X (fun W _ E => ∃ (Q : W) (hQ : IsClosed {Q}),
      E = Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩) π X' B') :
    IsLocallyNoetherian W ∧ ∀ l : Spec (.of V) ⟶ W,
      l ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)) →
      ∃ (U : W.affineOpens) (hU : l (closedPoint V) ∈ U.1), ∀ x : Γ(W, U),
        ∃ m ∈ A, m ∈ dvdPowSubmonoid V (sectionVal l hU).range (h : K) ∧
          m * sectionVal l hU x ∈ A := by
  induction hπ with
  | refl =>
    refine ⟨inferInstance, fun l hl => ⟨⟨⊤, isAffineOpen_top _⟩, trivial, fun x =>
      ⟨1, one_mem _, one_mem _, ?_⟩⟩⟩
    rw [Category.comp_id] at hl
    rw [one_mul]
    exact Set.mem_of_eq_of_mem (sectionVal_spec hl trivial x) ((Scheme.ΓSpecIso (.of A)).hom x).2
  | @blowup W W' π X' B' _ D hD b hb ih =>
    obtain ⟨hW, ih⟩ := ih
    refine ⟨hb.locallyNoetherian, fun l' hl' => ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := hD
    have hl : (l' ≫ b) ≫ π =
        Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)) := by
      rw [Category.assoc, hl']
    obtain ⟨U, hU, hgood⟩ := ih (l' ≫ b) hl
    let C := (hb.nonempty_blowupChartData U).some
    obtain ⟨j, hj⟩ := C.cover (l' (closedPoint V)) hU
    refine ⟨C.V j, hj, fun x => ?_⟩
    -- `ρ` pulls back sections from `U` to the chart `V_j`.
    have hρ : ∀ y, sectionVal l' hj ((b.appLE U (C.V j) (C.le_preimage j)).hom y) =
        sectionVal (l' ≫ b) hU y := sectionVal_appLE b rfl (C.le_preimage j) hU hj
    have hle : dvdPowSubmonoid V (sectionVal (l' ≫ b) hU).range (h : K) ≤
        dvdPowSubmonoid V (sectionVal l' hj).range h :=
      dvdPowSubmonoid_mono (by rintro _ ⟨y, rfl⟩; exact ⟨_, hρ y⟩) _
    -- The elements of `A` are values of sections over `U`.
    have hA : ∀ a : A, ∃ y : Γ(W, U), sectionVal (l' ≫ b) hU y = a := fun a =>
      ⟨_, (sectionVal_pullback hl hU ((Scheme.ΓSpecIso (.of A)).inv a)).trans
        (by rw [Iso.inv_hom_id_apply]; rfl)⟩
    -- The generator `g` of the chart divides a power of `h`.
    have hg : sectionVal (l' ≫ b) hU (C.g j) ∈ dvdPowSubmonoid V (sectionVal l' hj).range h := by
      have hspan := C.map_eq_span j
      by_cases hpS : U.2.fromSpec (U.2.primeIdealOf ⟨_, hU⟩) = Q
      · -- The center of `V` on `W` is `Q`, and `t` lies in the ideal of `Q`.
        obtain ⟨t', ht'⟩ := hA t
        obtain ⟨h₀, rfl⟩ := hth
        obtain ⟨h₀', hh₀'⟩ := hA h₀
        have ht'J : t' ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩).ideal U := by
          rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
          intro x hx
          have hx : U.2.fromSpec x = Q := hx
          have := IsAffineOpen.isOpenImmersion_fromSpec U.2
          rw [U.2.fromSpec.isOpenEmbedding.injective (hx.trans hpS.symm)]
          exact (mem_primeIdealOf_iff U.2 hU t').2 (by rw [ht']; exact ht)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.mem_map_of_mem _ ht'J)
        have hr' := congrArg (sectionVal l' hj) hr
        rw [map_mul, hρ, hρ, ht'] at hr'
        refine ⟨1, _, ⟨r * (b.appLE U (C.V j) (C.le_preimage j)).hom h₀', rfl⟩, 1, one_mem _,
          map_one _, ?_⟩
        rw [one_mul, pow_one, map_mul, hρ, hh₀', MulMemClass.coe_mul, ← hr']
        ring
      · -- Otherwise some `f` in the ideal of `Q` has value `1`, and so has `g`.
        have hcl : IsClosed (U.2.fromSpec ⁻¹' {Q}) := hQ.preimage U.2.fromSpec.continuous
        obtain ⟨f, hfJ, hfp⟩ : ∃ f ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩).ideal U,
            f ∉ (U.2.primeIdealOf ⟨_, hU⟩).asIdeal := by
          by_contra! hle
          have hmem : U.2.primeIdealOf ⟨_, hU⟩ ∈ PrimeSpectrum.zeroLocus
              (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' {Q}) : Set Γ(W, U)) := hle
          rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hmem
          exact hpS (hcl.closure_subset hmem)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.mem_map_of_mem _ hfJ)
        have hr' := congrArg (sectionVal l' hj) hr
        rw [map_mul, hρ, hρ] at hr'
        have hf1 : V.valuation (sectionVal (l' ≫ b) hU f) = 1 :=
          ((V.valuation_le_one_iff _).2 (sectionVal_mem hU f)).eq_of_not_lt fun h1 =>
            hfp ((mem_primeIdealOf_iff U.2 hU f).2 h1)
        have hv : V.valuation (sectionVal l' hj r) *
            V.valuation (sectionVal (l' ≫ b) hU (C.g j)) = 1 := by
          rw [← map_mul, hr', hf1]
        have hg1 : V.valuation (sectionVal (l' ≫ b) hU (C.g j)) = 1 :=
          le_antisymm ((V.valuation_le_one_iff _).2 (sectionVal_mem hU _))
            (hv.symm.le.trans (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2
              (sectionVal_mem hj r))))
        exact ⟨0, 1, one_mem _, _, ⟨_, hρ (C.g j)⟩, hg1, by rw [pow_zero]⟩
    -- The denominator of `x`: `g ^ n x = a` with `a` a section over `U`.
    obtain ⟨n, a, -, ha⟩ := C.exists_pow_mul_eq j x
    obtain ⟨m₁, hm₁A, hm₁P, hm₁⟩ := hgood a
    obtain ⟨m₂, hm₂A, hm₂P, hm₂⟩ := hgood (C.g j ^ n)
    rw [map_pow] at hm₂
    have hx := congrArg (sectionVal l' hj) ha
    rw [map_mul, map_pow, hρ, hρ] at hx
    refine ⟨m₁ * (m₂ * sectionVal (l' ≫ b) hU (C.g j) ^ n), mul_mem hm₁A hm₂,
      mul_mem (hle hm₁P) (mul_mem (hle hm₂P) (pow_mem hg n)), ?_⟩
    rw [show m₁ * (m₂ * sectionVal (l' ≫ b) hU (C.g j) ^ n) * sectionVal l' hj x =
      m₂ * (m₁ * (sectionVal (l' ≫ b) hU (C.g j) ^ n * sectionVal l' hj x)) by ring, hx]
    exact mul_mem hm₂A hm₁

end Singularity
