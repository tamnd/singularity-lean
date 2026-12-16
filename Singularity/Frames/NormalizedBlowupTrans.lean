/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.QuadraticFactorization
import Singularity.Frames.ChartDescentCentre
import Singularity.Frames.NormalizedChartStableCentre

/-!
# A local ring of a normalized blowup of a local ring of a normalized blowup

Statement P (issue #1432), items PC.7f and PC.7g, step B0a.

Let `R0` be a local subring of a field `K`, integrally closed in `K`. Let `R'` be a local ring of the normalized blowup of `R0` along a finite set `F₁`, in the chart of `j₁`, and `z` a local ring of the normalized blowup of `R'` along a finite set `F₂`, in the chart of `j₂`. Then `z` is a local ring of a normalized blowup of `R0` (`isLocalRingOfNormalizedBlowup_trans`).

The proof stays at the level of rings. Write `B₁` for the integral closure of `R0[F₁/j₁]`, so that `R'` is a localization of `B₁`, and `B₂` for the integral closure of `R'[F₂/j₂]`, so that `z` is a localization of `B₂`. Every element of `R'` is a quotient of elements of `B₁`, and every element of `B₁` times a power of `j₁` lies in `R0`, since `R0` is integrally closed. So there is `c ∈ R0`, `c ≠ 0`, with `f c ∈ R0` for all `f ∈ F₂`. Put `a₁ = j₂ c`, `G = a₁ F₁ ∪ j₁ c F₂` and `g = j₁ a₁`. Then `R0[G/g]` is generated over `R0` by the `t / j₁`, `t ∈ F₁`, and the `f / j₂`, `f ∈ F₂`, so `B₁ ⊆ B ⊆ B₂ ⊆ z` for the integral closure `B` of `R0[G/g]`. Every element of `R'[F₂/j₂]`, and then by scaling the roots of an integral equation every element of `B₂`, becomes an element of `B` after multiplication by an element of `B` invertible in `z`. Hence `z` is the localization of `B` at the contraction of the maximal ideal of `z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial IsLocalRing

universe u

namespace Singularity

variable {K : Type u} [Field K]

/-- Integrality over a subring passes to a larger subring. -/
private theorem isIntegral_of_subring_le {A A' : Subring K} (h : A ≤ A') {x : K}
    (hx : IsIntegral A x) : IsIntegral A' x := by
  obtain ⟨q, hq, hqx⟩ := hx
  refine ⟨q.map (Subring.inclusion h), hq.map _, ?_⟩
  rw [eval₂_map]
  exact hqx

private theorem normalizedBlowupChartRing_mono {R0 R1 : Subring K} {F : Finset R0} {j : R0}
    {F' : Finset R1} {j' : R1} (h : blowupChartRing R0 F j ≤ blowupChartRing R1 F' j') :
    normalizedBlowupChartRing R0 F j ≤ normalizedBlowupChartRing R1 F' j' :=
  fun _ hx => isIntegral_of_subring_le h hx

private theorem mem_normalizedBlowupChartRing_of_isIntegral {R0 : Subring K} {F : Finset R0}
    {j : R0} {x : K} (hx : IsIntegral (normalizedBlowupChartRing R0 F j) x) :
    x ∈ normalizedBlowupChartRing R0 F j :=
  isIntegral_trans (A := integralClosure (blowupChartRing R0 F j) K) x hx

private theorem blowupChartRing_le_normalized {R0 : Subring K} {F : Finset R0} {j : R0} {x : K}
    (hx : x ∈ blowupChartRing R0 F j) : x ∈ normalizedBlowupChartRing R0 F j :=
  (integralClosure (blowupChartRing R0 F j) K).algebraMap_mem ⟨x, hx⟩

private theorem coe_unit_mul_inv {R : Subring K} (u : Rˣ) :
    ((u : R) : K) * ((↑u⁻¹ : R) : K) = 1 := by
  have h := congrArg Subtype.val u.mul_inv
  rwa [Subring.coe_mul, Subring.coe_one] at h

private theorem coe_unit_inv_mem {R : Subring K} (u : Rˣ) : ((u : R) : K)⁻¹ ∈ R := by
  rw [inv_eq_of_mul_eq_one_right (coe_unit_mul_inv u)]
  exact (↑u⁻¹ : R).2

private theorem coe_unit_ne_zero {R : Subring K} (u : Rˣ) : ((u : R) : K) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (coe_unit_mul_inv u)

/-- A quotient `b / s` with `s` outside the prime `P` lies in the localization at `P`. -/
private theorem div_mem_ofPrime {B : Subring K} {P : Ideal B} [P.IsPrime] (b : B) {s : B}
    (hs : s ∉ P) : (b : K) / s ∈ (LocalSubring.ofPrime B P).toSubring := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (M := P.primeCompl)
    (LocalSubring.ofPrime B P).toSubring ⟨s, hs⟩
  have hsu : ((u : (LocalSubring.ofPrime B P).toSubring) : K) = s := by rw [hu]; rfl
  rw [div_eq_mul_inv, ← hsu, inv_eq_of_mul_eq_one_right (coe_unit_mul_inv u)]
  exact Subring.mul_mem _ (LocalSubring.le_ofPrime B P b.2)
    (↑u⁻¹ : (LocalSubring.ofPrime B P).toSubring).2

/-- **Step B0a.** Let `R0` be integrally closed in `K`, `R'` a local ring of the normalized blowup of `R0` along `F₁` in the chart of `j₁`, and `z` a local ring of the normalized blowup of `R'` along `F₂` in the chart of `j₂`. Then `z` is a local ring of a normalized blowup of `R0`. -/
theorem isLocalRingOfNormalizedBlowup_trans {R0 R' z : LocalSubring K}
    (hR0n : ∀ f : K, IsIntegral R0.toSubring f → f ∈ R0.toSubring)
    {F₁ : Finset R0.toSubring} {j₁ : R0.toSubring}
    (h₁ : IsLocalRingOfNormalizedBlowup R0 F₁ j₁ R')
    {F₂ : Finset R'.toSubring} {j₂ : R'.toSubring}
    (h₂ : IsLocalRingOfNormalizedBlowup R' F₂ j₂ z) :
    ∃ (F : Finset R0.toSubring) (j : R0.toSubring), IsLocalRingOfNormalizedBlowup R0 F j z := by
  classical
  obtain ⟨hj₁F, hj₁, hR0R', P₁, _, hR'⟩ := h₁
  obtain ⟨hj₂F, hj₂, hR'z, P₂, _, hz⟩ := h₂
  have hB₁R' := le_toSubring_of_eq_ofPrime hR'
  have hB₂z := le_toSubring_of_eq_ofPrime hz
  have hR'zs : R'.toSubring ≤ z.toSubring := hR'z.1
  -- a common denominator `c ∈ R0` of `F₂`
  have hden : ∀ f : R'.toSubring, ∃ c : R0.toSubring, (c : K) ≠ 0 ∧ (f : K) * c ∈ R0.toSubring := by
    intro f
    obtain ⟨n, hn, u, hfu, huB⟩ := exists_mul_mem_of_eq_ofPrime hR' f
    obtain ⟨m₁, hm₁⟩ := Charts.ValuedField.exists_pow_mul_mem_of_mem_normalizedBlowup hR0n hn
    obtain ⟨m₂, hm₂⟩ := Charts.ValuedField.exists_pow_mul_mem_of_mem_normalizedBlowup hR0n huB
    refine ⟨⟨(j₁ : K) ^ m₁ * ((j₁ : K) ^ m₂ * u),
      R0.toSubring.mul_mem (R0.toSubring.pow_mem j₁.2 m₁) hm₂⟩,
      mul_ne_zero (pow_ne_zero _ hj₁) (mul_ne_zero (pow_ne_zero _ hj₁) (coe_unit_ne_zero u)), ?_⟩
    change (f : K) * ((j₁ : K) ^ m₁ * ((j₁ : K) ^ m₂ * u)) ∈ _
    rw [show (f : K) * ((j₁ : K) ^ m₁ * ((j₁ : K) ^ m₂ * u)) =
      (j₁ : K) ^ m₂ * ((j₁ : K) ^ m₁ * ((f : K) * u)) by ring, hfu]
    exact R0.toSubring.mul_mem (R0.toSubring.pow_mem j₁.2 m₂) hm₁
  choose cf hcf0 hcf using hden
  obtain ⟨c, hc0, hc⟩ : ∃ c : R0.toSubring, (c : K) ≠ 0 ∧
      ∀ f ∈ F₂, (f : K) * c ∈ R0.toSubring := by
    refine ⟨∏ f ∈ F₂, cf f, ?_, fun f hf => ?_⟩
    · rw [SubmonoidClass.coe_finsetProd]
      exact Finset.prod_ne_zero_iff.2 fun f _ => hcf0 f
    · rw [← Finset.mul_prod_erase F₂ cf hf, Subring.coe_mul, ← mul_assoc]
      exact R0.toSubring.mul_mem (hcf f) (Subtype.mem _)
  -- the composite centre
  set a₁ : R0.toSubring := ⟨(j₂ : K) * c, hc j₂ hj₂F⟩ with ha₁
  have ha₁0 : (a₁ : K) ≠ 0 := mul_ne_zero hj₂ hc0
  set G : Finset R0.toSubring := F₁.image (· * a₁) ∪
    F₂.attach.image (fun f => j₁ * ⟨(f.1 : K) * c, hc f.1 f.2⟩) with hG
  set g : R0.toSubring := j₁ * a₁ with hg
  have hgG : g ∈ G := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj₁F)
  have hg0 : (g : K) ≠ 0 := mul_ne_zero hj₁ ha₁0
  have gen₁ : ∀ t : R0.toSubring, ((t * a₁ : R0.toSubring) : K) / g = t / j₁ := fun t =>
    mul_div_mul_right _ _ ha₁0
  have gen₂ : ∀ f : R'.toSubring, ∀ hf : f ∈ F₂,
      ((j₁ * ⟨(f : K) * c, hc f hf⟩ : R0.toSubring) : K) / g = f / j₂ := fun f _ => by
    change (j₁ : K) * ((f : K) * c) / ((j₁ : K) * ((j₂ : K) * c)) = f / j₂
    rw [mul_div_mul_left _ _ hj₁, mul_div_mul_right _ _ hc0]
  set B := normalizedBlowupChartRing R0.toSubring G g
  have hA₁A : blowupChartRing R0.toSubring F₁ j₁ ≤ blowupChartRing R0.toSubring G g :=
    Subring.closure_le.2 (Set.union_subset (fun x hx => Subring.subset_closure (Or.inl hx))
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact Subring.subset_closure (Or.inr ⟨t * a₁, Finset.mem_coe.2
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ht))), gen₁ t⟩)))
  have hAA₂ : blowupChartRing R0.toSubring G g ≤ blowupChartRing R'.toSubring F₂ j₂ := by
    refine Subring.closure_le.2 (Set.union_subset
      (fun x hx => Subring.subset_closure (Or.inl (hR0R'.1 hx))) ?_)
    rintro _ ⟨y, hy, rfl⟩
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      beta_reduce
      rw [gen₁ t]
      exact Subring.subset_closure (Or.inl (hB₁R' (blowupChartRing_le_normalized
        (Subring.subset_closure (Or.inr ⟨t, Finset.mem_coe.2 ht, rfl⟩)))))
    · obtain ⟨⟨f, hf⟩, -, rfl⟩ := Finset.mem_image.1 hy
      beta_reduce
      rw [gen₂ f hf]
      exact Subring.subset_closure (Or.inr ⟨f, Finset.mem_coe.2 hf, rfl⟩)
  have hB₁B : normalizedBlowupChartRing R0.toSubring F₁ j₁ ≤ B :=
    normalizedBlowupChartRing_mono hA₁A
  have hBz : B ≤ z.toSubring := (normalizedBlowupChartRing_mono hAA₂).trans hB₂z
  -- elements of `R'[F₂/j₂]` have denominators in `B` invertible in `z`
  have hcl : ∀ r ∈ blowupChartRing R'.toSubring F₂ j₂, ∃ σ ∈ B, σ ≠ 0 ∧ σ⁻¹ ∈ z.toSubring ∧
      σ * r ∈ B := by
    have one : ∀ r ∈ B, ∃ σ ∈ B, σ ≠ 0 ∧ σ⁻¹ ∈ z.toSubring ∧ σ * r ∈ B := fun r hr =>
      ⟨1, B.one_mem, one_ne_zero, by rw [inv_one]; exact z.toSubring.one_mem,
        by rwa [one_mul]⟩
    intro r hr
    induction hr using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨f, hf, rfl⟩
      · obtain ⟨n, hn, u, hxu, huB⟩ := exists_mul_mem_of_eq_ofPrime hR' ⟨x, hx⟩
        exact ⟨u, hB₁B huB, coe_unit_ne_zero u, hR'zs (coe_unit_inv_mem u),
          by rw [mul_comm]; exact hxu ▸ hB₁B hn⟩
      · refine one _ (blowupChartRing_le_normalized ?_)
        beta_reduce
        rw [← gen₂ f hf]
        exact Subring.subset_closure (Or.inr ⟨_, Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩)
    | zero => exact one 0 B.zero_mem
    | one => exact one 1 B.one_mem
    | add x y _ _ hx hy =>
      obtain ⟨σ, hσB, hσ0, hσz, hσx⟩ := hx
      obtain ⟨σ', hσ'B, hσ'0, hσ'z, hσ'y⟩ := hy
      refine ⟨σ * σ', B.mul_mem hσB hσ'B, mul_ne_zero hσ0 hσ'0,
        by rw [mul_inv]; exact z.toSubring.mul_mem hσz hσ'z, ?_⟩
      rw [show σ * σ' * (x + y) = σ' * (σ * x) + σ * (σ' * y) by ring]
      exact B.add_mem (B.mul_mem hσ'B hσx) (B.mul_mem hσB hσ'y)
    | neg x _ hx =>
      obtain ⟨σ, hσB, hσ0, hσz, hσx⟩ := hx
      exact ⟨σ, hσB, hσ0, hσz, by rw [mul_neg]; exact B.neg_mem hσx⟩
    | mul x y _ _ hx hy =>
      obtain ⟨σ, hσB, hσ0, hσz, hσx⟩ := hx
      obtain ⟨σ', hσ'B, hσ'0, hσ'z, hσ'y⟩ := hy
      refine ⟨σ * σ', B.mul_mem hσB hσ'B, mul_ne_zero hσ0 hσ'0,
        by rw [mul_inv]; exact z.toSubring.mul_mem hσz hσ'z, ?_⟩
      rw [mul_mul_mul_comm]
      exact B.mul_mem hσx hσ'y
  -- and so do the elements of `B₂`, by scaling the roots of an integral equation
  have hkey : ∀ y ∈ normalizedBlowupChartRing R'.toSubring F₂ j₂, ∃ σ ∈ B, σ ≠ 0 ∧
      σ⁻¹ ∈ z.toSubring ∧ σ * y ∈ B := by
    intro y hy
    obtain ⟨q, hqm, hq⟩ := (hy : IsIntegral (blowupChartRing R'.toSubring F₂ j₂) y)
    choose σ hσB hσ0 hσz hσq using fun i => hcl _ (q.coeff i).2
    set τ : K := ∏ i ∈ Finset.range q.natDegree, σ i with hτ
    have hτB : τ ∈ B := prod_mem fun i _ => hσB i
    have hτi : ∀ i < q.natDegree, (q.coeff i : K) * τ ∈ B := fun i hi => by
      rw [hτ, ← Finset.mul_prod_erase _ σ (Finset.mem_range.2 hi), ← mul_assoc,
        mul_comm (q.coeff i : K)]
      exact B.mul_mem (hσq i) (prod_mem fun j _ => hσB j)
    refine ⟨τ, hτB, Finset.prod_ne_zero_iff.2 fun i _ => hσ0 i, ?_, ?_⟩
    · rw [hτ, ← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => hσz i
    set Q := q.map (algebraMap (blowupChartRing R'.toSubring F₂ j₂) K)
    have hQm : Q.Monic := hqm.map _
    have hlift : Q.scaleRoots τ ∈ Polynomial.lifts (algebraMap B K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      have : (Q.scaleRoots τ).coeff i ∈ B := by
        rw [Polynomial.coeff_scaleRoots, hqm.natDegree_map, Polynomial.coeff_map]
        change (q.coeff i : K) * τ ^ (q.natDegree - i) ∈ B
        rcases lt_trichotomy i q.natDegree with hi | rfl | hi
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
          rw [hk, show i + k + 1 - i = k + 1 by omega, pow_succ', ← mul_assoc]
          exact B.mul_mem (hτi i hi) (B.pow_mem hτB k)
        · rw [Nat.sub_self, pow_zero, mul_one, hqm.coeff_natDegree, OneMemClass.coe_one]
          exact B.one_mem
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, ZeroMemClass.coe_zero, zero_mul]
          exact B.zero_mem
      exact ⟨⟨_, this⟩, rfl⟩
    obtain ⟨Q', hQ', -, hQ'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
      ((Polynomial.monic_scaleRoots_iff τ).2 hQm)
    refine mem_normalizedBlowupChartRing_of_isIntegral ⟨Q', hQ'm, ?_⟩
    have h0 : Polynomial.eval₂ (RingHom.id K) y Q = 0 := by
      rw [Polynomial.eval₂_map, RingHom.id_comp]; exact hq
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := τ) h0
    rw [← hQ', Polynomial.eval₂_map, RingHom.id_comp, RingHom.id_apply] at this
    exact this
  -- `z` is the localization of `B` at the contraction of its maximal ideal
  refine ⟨G, g, hgG, hg0, le_trans hR0R' hR'z,
    (maximalIdeal z.toSubring).comap (Subring.inclusion hBz), inferInstance, ?_⟩
  apply LocalSubring.toSubring_injective
  refine le_antisymm (fun y hy => ?_) (Algebra.ofPrime_le_of_le hBz).1
  obtain ⟨n, hn, u, hyu, huB₂⟩ := exists_mul_mem_of_eq_ofPrime hz ⟨y, hy⟩
  obtain ⟨σ, hσB, hσ0, hσz, hσn⟩ := hkey n hn
  obtain ⟨σ', hσ'B, hσ'0, hσ'z, hσ'u⟩ := hkey _ huB₂
  have hu0 := coe_unit_ne_zero u
  have hs0 : σ * (σ' * ((u : z.toSubring) : K)) ≠ 0 := mul_ne_zero hσ0 (mul_ne_zero hσ'0 hu0)
  have hsP : (⟨_, B.mul_mem hσB hσ'u⟩ : B) ∉
      (maximalIdeal z.toSubring).comap (Subring.inclusion hBz) := by
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, ?_⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
    change (σ * (σ' * ((u : z.toSubring) : K)))⁻¹ ∈ z.toSubring
    rw [mul_inv, mul_inv]
    exact z.toSubring.mul_mem hσz (z.toSubring.mul_mem hσ'z (coe_unit_inv_mem u))
  have := div_mem_ofPrime ⟨_, B.mul_mem hσn hσ'B⟩ hsP
  convert this using 1
  change y = σ * n * σ' / (σ * (σ' * ((u : z.toSubring) : K)))
  rw [eq_div_iff hs0, ← hyu]
  ring

end Singularity
