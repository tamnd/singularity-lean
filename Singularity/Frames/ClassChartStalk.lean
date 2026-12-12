/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassChartRing
import Singularity.Control.TaylorMonomialBasic

/-!
# The class product as a power of a monomial ideal, and the stalks of its blowup

This file is the ring part of the step "(DS) at the scheme level" of the plan for P2
(`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue #1432). Let `D_y` have a homogeneous chart
`Ch` with `H_y = eℤ` and `e ∣ N`. The class product `𝓘 = ∏_{j ≠ 0 mod N} I^{(j)}` becomes, in
`D_y`, the `(N / e)`-th power of the ideal spanned by the boundary monomials `e^{q_i}`, where the
`q_i = ∑_{c ≠ 0} g_c` run over the sums of class generators `g_c ∈ G c`. On a normalized blowup
along such a power, the stalk data of `IsNormalizedBlowup.exists_stalk_data` are taken for the
products `∏_k e^{q_{I_k}}`.

## Main results

* `Singularity.Toric.exists_isClassGenerators`: a finitely generated monoid `S_σ` has finite
  class generators for every class map to `ℤ / e`.
* `Singularity.WallQuotient.HomChart.exists_classSum_enum`: the class sums `∑_{c ≠ 0} g_c` can be
  listed as monoid elements `q_1, …, q_n` of the boundary chart.
* `Singularity.WallQuotient.HomChart.map_classProduct_eq_span_pow`: `𝓘 D_y` is spanned by the
  products `∏_k e^{q_{I_k}}` over `I : Fin (N / e) → Fin n`.
-/

open LaurentPolynomial IsLocalRing Pointwise

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- **Class generators exist.** If `S_σ` is finitely generated, by `a_1, …, a_m`, then for each
class `c` the sums `∑ n_i a_i` with `n_i < e` of class `c` are class generators: an element
`∑ k_i a_i` of class `c` is `∑ (k_i mod e) a_i` plus `e` times an element of `S_σ`. -/
theorem exists_isClassGenerators {e : ℕ} [NeZero e] (σ : PointedCone ℝ (Fin r → ℝ))
    (hσ : (monoid σ).FG) (χ : (Fin r → ℤ) →+ ZMod e) :
    ∃ G : ZMod e → Finset (Fin r → ℤ), IsClassGenerators σ χ G := by
  classical
  obtain ⟨s₀, hs₀, hfin₀⟩ := (AddSubmonoid.fg_iff _).1 hσ
  obtain ⟨s, hs⟩ :
      ∃ s : Finset (Fin r → ℤ), AddSubmonoid.closure (s : Set (Fin r → ℤ)) = monoid σ :=
    ⟨hfin₀.toFinset, by rw [Set.Finite.coe_toFinset, hs₀]⟩
  have hmem : ∀ a : s, (a : Fin r → ℤ) ∈ monoid σ := fun a => by
    rw [← hs]
    exact AddSubmonoid.subset_closure (Finset.mem_coe.2 a.2)
  refine ⟨fun c => ((Finset.univ : Finset (s → Fin e)).image
      fun n => ∑ a : s, (n a : ℕ) • (a : Fin r → ℤ)).filter (χ · = c), fun c => ⟨?_, ?_⟩⟩
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hg
    obtain ⟨⟨n, rfl⟩, hc⟩ := hg
    exact ⟨AddSubmonoid.sum_mem _ fun a _ => AddSubmonoid.nsmul_mem _ (hmem a) _, hc⟩
  · intro m hm hmc
    rw [← hs, AddSubmonoid.mem_closure_finset'] at hm
    obtain ⟨k, rfl⟩ := hm
    have hsplit : ∑ a : s, k a • (a : Fin r → ℤ) =
        ∑ a : s, (k a % e) • (a : Fin r → ℤ) + e • ∑ a : s, (k a / e) • (a : Fin r → ℤ) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, ← add_smul, Nat.mod_add_div]
    have hχ : χ (e • ∑ a : s, (k a / e) • (a : Fin r → ℤ)) = 0 := by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine ⟨∑ a : s, (k a % e) • (a : Fin r → ℤ), Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨fun a => ⟨k a % e, Nat.mod_lt _ (NeZero.pos e)⟩, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · rw [← hmc, hsplit, map_add, hχ, add_zero]
    · rw [hsplit, add_sub_cancel_left]
      exact AddSubmonoid.nsmul_mem _
        (AddSubmonoid.sum_mem _ fun a _ => AddSubmonoid.nsmul_mem _ (hmem a) _) _

end Toric

namespace WallQuotient

namespace HomChart

open Toric

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π) [IsNoetherianRing D]

/-- The monoid `Q × ℕ^c` of the boundary chart is the monoid of its dual cone. -/
theorem boundary_monoid_eq :
    Ch.boundary.chart.monoid = monoid (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim)) := by
  obtain ⟨g₀, h1, -, h2⟩ :=
    exists_monoidDual_eq (isToricMonoid_prodOrthant (m := Ch.chart.dim) Ch.chart.isToric)
  rw [h1]
  exact h2

/-- **The class sums can be listed.** For class generators `G` of the boundary chart, the sums
`∑_{c ≠ 0} g_c` with `g_c ∈ G c` form a finite set of elements of the monoid `Q × ℕ^c`. -/
theorem exists_classSum_enum {e : ℕ} [NeZero e]
    (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G) :
    ∃ (n : ℕ) (q : Fin n → Ch.boundary.chart.monoid),
      Set.range (fun i => (q i : Fin Ch.boundary.chart.rank → ℤ)) =
        {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
          m = ∑ c ∈ Finset.univ.erase 0, g c} := by
  classical
  set S := {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
    m = ∑ c ∈ Finset.univ.erase 0, g c}
  have hfin : S.Finite := by
    refine ((Fintype.piFinset fun c : ZMod e => if c = 0 then {0} else G c).image
      fun g => ∑ c ∈ Finset.univ.erase 0, g c).finite_toSet.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun c => if c = 0 then 0 else g c,
      Fintype.mem_piFinset.2 fun c => ?_,
      Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.ne_of_mem_erase hc)⟩)
    by_cases hc : c = 0
    · simp [hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact hg c hc
  have hmem : ∀ m ∈ S, m ∈ Ch.boundary.chart.monoid := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Ch.boundary_monoid_eq]
    exact AddSubmonoid.sum_mem _ fun c hc => ((hG c).1 _ (hg c (Finset.ne_of_mem_erase hc))).1
  refine ⟨hfin.toFinset.card, fun i => ⟨hfin.toFinset.equivFin.symm i,
    hmem _ (hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2)⟩, ?_⟩
  ext m
  refine ⟨?_, fun hm => ⟨hfin.toFinset.equivFin ⟨m, hfin.mem_toFinset.2 hm⟩, by simp⟩⟩
  rintro ⟨i, rfl⟩
  exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2

/-- The chart monomials of class `c` span the same ideal as the boundary monomials `e^g`,
`g ∈ G c`. -/
theorem classSpan_eq_span {e : ℕ} (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G) (c : ZMod e) :
    Ch.classSpan e c = Ideal.span ((fun p => Ch.boundary.chart.mono p) ''
      {p | (p : Fin Ch.boundary.chart.rank → ℤ) ∈ G c}) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨p, n, rfl, hpn⟩
    obtain ⟨x, hxd⟩ : ∃ x : prodOrthant Ch.chart.monoid Ch.chart.dim,
        x = prodOrthantEquiv.symm (Finsupp.equivFunOnFinite.symm n, p) := ⟨_, rfl⟩
    have hx : Ch.boundary.chart.mono x = Ch.monoParam p n := hxd ▸ Ch.boundary_mono_symm p _
    have hxc : Ch.boundary.classMap e x.1 = c := by
      change ((Ch.boundaryDeg x : ℤ) : ZMod e) = c
      rw [← hpn, Ch.boundaryDeg_eq, hxd, AddEquiv.apply_symm_apply]
      rfl
    have hxm : x.1 ∈ monoid (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim)) := by
      rw [← Ch.boundary_monoid_eq]
      exact x.2
    obtain ⟨g, hg, hxg⟩ := (hG c).2 _ hxm hxc
    have hgm : g ∈ prodOrthant Ch.chart.monoid Ch.chart.dim := by
      have h := ((hG c).1 g hg).1
      rw [← Ch.boundary_monoid_eq] at h
      exact h
    have hxg' : x.1 - g ∈ prodOrthant Ch.chart.monoid Ch.chart.dim := by
      rw [← Ch.boundary_monoid_eq] at hxg
      exact hxg
    have hsum : x = ⟨g, hgm⟩ + ⟨_, hxg'⟩ := Subtype.ext (by simp)
    have hmx : Ch.boundary.chart.mono x =
        Ch.boundary.chart.mono ⟨g, hgm⟩ * Ch.boundary.chart.mono ⟨_, hxg'⟩ :=
      (congrArg Ch.boundary.chart.mono hsum).trans (Ch.boundary.chart.mono_add _ _)
    rw [← hx, hmx]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨g, hgm⟩, hg, rfl⟩)
  · rintro _ ⟨⟨p, hp0⟩, hp, rfl⟩
    have hp0' : p ∈ prodOrthant Ch.chart.monoid Ch.chart.dim := hp0
    have h := Ch.monoParam_mem_classSpan e (prodOrthantEquiv ⟨p, hp0'⟩).2
      (prodOrthantEquiv ⟨p, hp0'⟩).1
    have hc : ((Ch.monoParamDeg (prodOrthantEquiv ⟨p, hp0'⟩).2 (prodOrthantEquiv ⟨p, hp0'⟩).1 :
        ℤ) : ZMod e) = c := by
      rw [← Ch.boundaryDeg_eq]
      exact ((hG c).1 _ hp).2
    rw [hc] at h
    exact h

/-- **The class product is a power of a monomial ideal.** If `H_y = eℤ` with `e ∣ N` and the
`q_i` list the class sums `∑_{c ≠ 0} g_c`, then `𝓘 D_y` is spanned by the products
`∏_k e^{q_{I_k}}` over `I : Fin (N / e) → Fin n`. The factors of `𝓘 D_y` are the class spans of
the classes `j mod e`, each class `c` occurring `N / e` times, the class `0` giving `D_y`, and the
product of the class spans of the classes `c ≠ 0` is spanned by the `e^{q_i}`. -/
theorem map_classProduct_eq_span_pow (hD : IsGraded D) {e N : ℕ} [NeZero e] [NeZero N]
    (he : unitDegrees D y = AddSubgroup.zmultiples (e : ℤ)) (heN : e ∣ N)
    (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G)
    {n : ℕ} (q : Fin n → Ch.boundary.chart.monoid)
    (hq : Set.range (fun i => (q i : Fin Ch.boundary.chart.rank → ℤ)) =
      {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
        m = ∑ c ∈ Finset.univ.erase 0, g c}) :
    (classProduct D N).map (algebraMap D (Localization.AtPrime y)) =
      Ideal.span (Set.range fun I : Fin (N / e) → Fin n =>
        ∏ k, Ch.boundary.chart.mono (q (I k))) := by
  classical
  have h0 : Ch.classSpan e 0 = 1 := by rw [Ch.classSpan_zero_eq_top, Ideal.one_eq_top]
  -- Each class mod `e` has `N / e` lifts mod `N`.
  have hcard : ∀ c : ZMod e,
      (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = c).card = N / e := by
    have hsurj := ZMod.ringHom_surjective (ZMod.castHom heN (ZMod e))
    have hall : ∀ c, (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = c).card =
        (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = 0).card := fun c =>
      AddMonoidHom.card_fiber_eq_of_mem_range (ZMod.castHom heN (ZMod e)) (hsurj c) (hsurj 0)
    have hsum : N = e *
        (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = 0).card := by
      calc N = (Finset.univ : Finset (ZMod N)).card := by rw [Finset.card_univ, ZMod.card]
        _ = ∑ c : ZMod e,
            (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = c).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
        _ = ∑ _c : ZMod e,
            (Finset.univ.filter fun j : ZMod N => ZMod.castHom heN (ZMod e) j = 0).card :=
          Finset.sum_congr rfl fun c _ => hall c
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    intro c
    rw [hall c, Nat.div_eq_of_eq_mul_left (NeZero.pos e) (hsum.trans (mul_comm _ _))]
  -- The power of the class spans.
  have hpow : (classProduct D N).map (algebraMap D (Localization.AtPrime y)) =
      (∏ c ∈ Finset.univ.erase (0 : ZMod e), Ch.classSpan e c) ^ (N / e) := by
    rw [Ch.map_classProduct_eq hD he heN,
      Finset.prod_erase (f := fun j : ZMod N => Ch.classSpan e (ZMod.castHom heN (ZMod e) j))
        (a := 0) Finset.univ (by simp only [map_zero, h0]),
      Finset.prod_erase (f := Ch.classSpan e) (a := 0) Finset.univ h0,
      ← Finset.prod_fiberwise' Finset.univ (ZMod.castHom heN (ZMod e)) (Ch.classSpan e),
      ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun c _ => by rw [Finset.prod_const, hcard c]
  -- The product of the class spans of the nonzero classes.
  have hmem : ∀ c, c ≠ 0 → ∀ g ∈ G c, g ∈ Ch.boundary.chart.monoid := fun c _ g hg => by
    rw [Ch.boundary_monoid_eq]
    exact ((hG c).1 g hg).1
  have hset : ∏ c ∈ Finset.univ.erase (0 : ZMod e), (fun p => Ch.boundary.chart.mono p) ''
      {p | (p : Fin Ch.boundary.chart.rank → ℤ) ∈ G c} =
      Set.range fun i => Ch.boundary.chart.mono (q i) := by
    ext a
    rw [Set.mem_finsetProd]
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : ∀ c ∈ Finset.univ.erase (0 : ZMod e), ∃ p : Ch.boundary.chart.monoid,
          (p : Fin Ch.boundary.chart.rank → ℤ) ∈ G c ∧ Ch.boundary.chart.mono p = g c :=
        fun c hc => hg hc
      let P : ZMod e → Ch.boundary.chart.monoid := fun c =>
        if h : c ≠ 0 then (hg' c (Finset.mem_erase.2 ⟨h, Finset.mem_univ c⟩)).choose else 0
      have hP : ∀ c ∈ Finset.univ.erase (0 : ZMod e),
          (P c : Fin Ch.boundary.chart.rank → ℤ) ∈ G c ∧ Ch.boundary.chart.mono (P c) = g c :=
        fun c hc => by
          simp only [P, dite_eq_left (Finset.ne_of_mem_erase hc)]
          exact (hg' c hc).choose_spec
      have hS : ((∑ c ∈ Finset.univ.erase 0, P c : Ch.boundary.chart.monoid) :
          Fin Ch.boundary.chart.rank → ℤ) ∈ Set.range fun i => (q i : Fin _ → ℤ) := by
        rw [hq, AddSubmonoid.coe_finsetSum]
        exact ⟨fun c => (P c : Fin Ch.boundary.chart.rank → ℤ),
          fun c hc => (hP c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)).1, rfl⟩
      obtain ⟨i, hi⟩ := hS
      refine ⟨i, ?_⟩
      show Ch.boundary.chart.mono (q i) = _
      rw [Subtype.ext hi, LogChart.mono_sum]
      exact Finset.prod_congr rfl fun c hc => (hP c hc).2
    · rintro ⟨i, rfl⟩
      have hqi : (q i : Fin Ch.boundary.chart.rank → ℤ) ∈
          Set.range fun i => (q i : Fin Ch.boundary.chart.rank → ℤ) := ⟨i, rfl⟩
      rw [hq] at hqi
      obtain ⟨g, hg, hgq⟩ := hqi
      let P : ZMod e → Ch.boundary.chart.monoid := fun c =>
        if h : c ≠ 0 then ⟨g c, hmem c h _ (hg c h)⟩ else 0
      have hPq : q i = ∑ c ∈ Finset.univ.erase 0, P c := Subtype.ext (by
        rw [hgq, AddSubmonoid.coe_finsetSum]
        exact Finset.sum_congr rfl fun c hc => by
          simp only [P, dite_eq_left (Finset.ne_of_mem_erase hc)])
      refine ⟨fun c => Ch.boundary.chart.mono (P c), fun {c} hc => ⟨P c, ?_, rfl⟩, ?_⟩
      · simp only [P, dite_eq_left (Finset.ne_of_mem_erase hc)]
        exact hg c (Finset.ne_of_mem_erase hc)
      · show ∏ c ∈ Finset.univ.erase 0, Ch.boundary.chart.mono (P c) = Ch.boundary.chart.mono (q i)
        rw [hPq, LogChart.mono_sum]
  -- The power of the span.
  have hpowset : (Set.range fun i => Ch.boundary.chart.mono (q i)) ^ (N / e) =
      Set.range fun I : Fin (N / e) → Fin n => ∏ k, Ch.boundary.chart.mono (q (I k)) := by
    ext a
    rw [Set.mem_pow]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨fun k => (Set.mem_range.1 (f k).2).choose, ?_⟩
      rw [List.prod_ofFn]
      exact Finset.prod_congr rfl fun k _ => (Set.mem_range.1 (f k).2).choose_spec
    · rintro ⟨I, rfl⟩
      exact ⟨fun k => ⟨_, I k, rfl⟩, List.prod_ofFn⟩
  rw [hpow, Finset.prod_congr rfl fun c hc => Ch.classSpan_eq_span G hG c, Ideal.prod_span, hset,
    ← hpowset]
  exact Submodule.span_pow _ _

end HomChart

end WallQuotient

end Singularity
