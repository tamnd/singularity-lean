/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataIdealOps
import Singularity.Valuation.T8NagataClosed

/-!
# Extension of an ideal sheaf from an open submodel

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It proves Vojta, Lemma 1.2, in the language of models: an ideal sheaf on an open submodel `W` of a model `X` extends to an ideal sheaf on `X`. File L7 of the plan of box E9n.

Let `W` have its local rings in `X` (`T8Reductions.HasLocalRingsIn`), so `W` is an open subscheme of `X`. Let `I` be an ideal sheaf on `W`, given by a finite set `I D` of elements of `K` on each chart `D` of `W` (`IsIdealSheaf`). Fix a finite set `B` of `K` such that, at each center on `W`, the ideal of `I` is in the ideal that `B` generates. On a chart `C` of `X`, the extension is the `C`-submodule of `K` of the elements `x` of `C · B` such that `x` is in the ideal of `I` at each center on `C` and on `W`. In the language of sheaves, this is the module of sections of `j_* I ∩ B · O_X` on `C`. It is finitely generated, because `C` is noetherian. The extension is an ideal sheaf on `X`, and it has the same ideal as `I` at each center on `W`.

The main step is the quasi-coherence of `j_* I`. Let `s ∈ C` and let `x` be in the ideal of `I` at each center on `C` where `s` is a unit. Then `s^N x` is in the ideal of `I` at each center on `C`, for some `N`. On a chart `C ⊔ D` of the intersection with a chart `D` of `W`, the elements `r` with `r x` in the submodule that `I D` generates form an ideal `b`. Each prime that does not contain `s` is the center of a valuation (`Singularity.exists_valuationSubring_of_isPrime`). There, `x` is a combination of the elements of `I D` with coefficients in the local ring, and the product of the denominators is in `b` and not in the prime. Thus `s` is in the radical of `b`. The model `W` has finitely many charts, so one `N` works for all of them.

The plan of box E9n gives a fallback through projective models for this file. It was not necessary: this file follows the direct route.

## Main results

* `exists_extension_idealSheaf_of_bound`: the extension, with its values in `C · B` on each chart `C`.
* `exists_extension_idealSheaf`: Vojta, Lemma 1.2. If `I D ⊆ D` for each chart `D` of `W`, then the extension has `J C ⊆ C` for each chart `C` of `X`. This is the statement of the plan.
* `exists_extension_idealSheaf_frac`: Vojta, Lemma 1.2, for a fractional ideal sheaf. Take for `B` the union of the sets `I D`.
* `isPrincipalAtCenter_of_spanAt_eq`: if two finite sets generate the same ideal at a center and one ideal is principal, then the other is principal with a generator in its own set. So the extension is principal at each center on `W` where `I` is principal.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 1.2.
* [Har77] R. Hartshorne, *Algebraic geometry*, 1977, Chapter II, Exercise 5.15.
-/

open IsLocalRing

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Ideals at the center and submodules of `K` -/

section Submodule

variable {V : ValuationSubring K} {C D : Subalgebra k K} {S : Finset K}

/-- The ideal that `S` generates at the center of `V` depends on the chart only through its local ring. -/
theorem spanAt_congr (h : centerLocalRing V C = centerLocalRing V D) (S : Finset K) :
    spanAt V C S = spanAt V D S := by
  unfold spanAt
  rw [h]

/-- Let `x` be in the `C`-submodule of `K` that `S` generates, and let `a` be in the local ring of `C` at the center of `V`. Then `a x` is in the ideal that `S` generates at the center of `V`. -/
theorem mul_mem_spanAt_of_mem_submoduleSpan {x a : K} (hx : x ∈ Submodule.span C (S : Set K))
    (ha : a ∈ centerLocalRing V C) : a * x ∈ spanAt V C S := by
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp hx
  refine ⟨fun s => a * (f s : K), fun s _ => ?_, ?_⟩
  · exact (centerLocalSubalgebra V C).mul_mem ha (Monomialization.subset_centerLocalRing V C (f s).2)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change a * ((f s : K) * s) = a * (f s : K) * s
    ring

/-- Let `w ∈ C` be a unit of `V`. If `w x` is in the `C`-submodule of `K` that `S` generates, then `x` is in the ideal that `S` generates at the center of `V`. -/
theorem mem_spanAt_of_mul_mem_span {x w : K} (hw : w ∈ C) (hw0 : w ≠ 0) (hwV : w⁻¹ ∈ V)
    (hx : w * x ∈ Submodule.span C (S : Set K)) : x ∈ spanAt V C S := by
  have h := mul_mem_spanAt_of_mem_submoduleSpan hx
    (⟨1, C.one_mem, w, hw, hw0, hwV, (one_div w).symm⟩ : w⁻¹ ∈ centerLocalRing V C)
  rwa [← mul_assoc, inv_mul_cancel₀ hw0, one_mul] at h

/-- Let `u` and `s` be elements of `C` that are units of `V`. If `s^N (u x)` is in the `C`-submodule of `K` that `S` generates, then `x` is in the ideal that `S` generates at the center of `V`. -/
theorem mem_spanAt_of_pow_mul_mem_span {x u s : K} {N : ℕ} (hu : u ∈ C) (hu0 : u ≠ 0)
    (huV : u⁻¹ ∈ V) (hs : s ∈ C) (hs0 : s ≠ 0) (hsV : s⁻¹ ∈ V)
    (h : s ^ N * (u * x) ∈ Submodule.span C (S : Set K)) : x ∈ spanAt V C S := by
  refine mem_spanAt_of_mul_mem_span (C.mul_mem (pow_mem hs N) hu)
    (mul_ne_zero (pow_ne_zero N hs0) hu0) ?_ ?_
  · rw [mul_inv, ← inv_pow]
    exact mul_mem (pow_mem hsV N) huV
  · rwa [mul_assoc]

/-- Let `x` be in the ideal that `S` generates at the center of `V` on `C`. Then `w x` is in the `C`-submodule of `K` that `S` generates, for some `w ∈ C` that is a unit of `V`: take the product of the denominators of the coefficients. -/
theorem exists_mul_mem_span_of_mem_spanAt {x : K} (hx : x ∈ spanAt V C S) :
    ∃ w ∈ C, w ≠ 0 ∧ w⁻¹ ∈ V ∧ w * x ∈ Submodule.span C (S : Set K) := by
  classical
  obtain ⟨c, hc, rfl⟩ := hx
  choose! a ha t ht ht0 htV hct using hc
  refine ⟨∏ s ∈ S, t s, prod_mem fun s hs => ht s hs,
    Finset.prod_ne_zero_iff.mpr fun s hs => ht0 s hs, ?_, ?_⟩
  · rw [← Finset.prod_inv_distrib]
    exact prod_mem fun s hs => htV s hs
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hmem : (∏ s' ∈ S, t s') * c s ∈ C := by
      rw [← Finset.mul_prod_erase S t hs, hct s hs, mul_comm (t s), mul_assoc,
        mul_div_cancel₀ _ (ht0 s hs)]
      exact C.mul_mem (prod_mem fun s' hs' => ht s' (Finset.mem_of_mem_erase hs')) (ha s hs)
    have h := Submodule.smul_mem (Submodule.span C (S : Set K)) (⟨_, hmem⟩ : C)
      (Submodule.subset_span (Finset.mem_coe.mpr hs))
    convert h using 1
    change _ = (∏ s' ∈ S, t s') * c s * s
    ring

/-- Let the finitely generated subalgebra `E` be in the local ring of `C` at the center of `V`. Then there is `s ∈ C`, a unit of `V`, such that each valuation that contains `C` and `1/s` contains `E`. So the basic open set of `s` in `Spec C` is a neighbourhood of the center of `V` on which `E` is regular. -/
theorem exists_unit_forall_mem {E : Subalgebra k K} (hE : E.FG)
    (hEC : (E : Set K) ⊆ centerLocalRing V C) :
    ∃ s ∈ C, s ≠ 0 ∧ s⁻¹ ∈ V ∧ ∀ V' : ValuationSubring K, (∀ c : C, (c : K) ∈ V') →
      s⁻¹ ∈ V' → ∀ e : E, (e : K) ∈ V' := by
  classical
  obtain ⟨F, hF, hle⟩ := exists_finset_le_sup hE hEC
  refine ⟨∏ y ∈ F, y⁻¹, prod_mem fun y hy => (hF y hy).2.1,
    Finset.prod_ne_zero_iff.mpr fun y hy => inv_ne_zero (hF y hy).1, ?_, ?_⟩
  · rw [Finset.prod_inv_distrib, inv_inv]
    exact prod_mem fun y hy => (hF y hy).2.2
  · intro V' hCV' hsV' e
    have hFV' : ∀ y ∈ F, y ∈ V' := by
      intro y hy
      have hP : ∏ z ∈ F.erase y, z⁻¹ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun z hz => inv_ne_zero (hF z (Finset.mem_of_mem_erase hz)).1
      have hprod := Finset.mul_prod_erase F (fun z : K => z⁻¹) hy
      have hy' : y = (∏ z ∈ F, z⁻¹)⁻¹ * ∏ z ∈ F.erase y, z⁻¹ := by
        rw [← hprod, mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hP, mul_one]
      rw [hy']
      exact mul_mem hsV' (prod_mem fun z hz => hCV' ⟨z⁻¹, (hF z (Finset.mem_of_mem_erase hz)).2.1⟩)
    have hk : ∀ c : k, algebraMap k K c ∈ V' := fun c => hCV' ⟨_, C.algebraMap_mem c⟩
    exact sup_subset_valuationSubring hCV' (forall_mem_adjoin hk fun y hy => hFV' y hy)
      ⟨e, hle e.2⟩

end Submodule

/-! ### The local-global step -/

section LocalGlobal

/-- **The quasi-coherence step.** Let `C` and `D` be charts such that `C` is in the local ring of `D` at each center on both. Let `s ∈ C`, and let `a` be in the ideal that `T` generates at the center of each valuation `V ⊇ C, D` with `1/s ∈ V`. Then for some `N`, the element `s^N a` is in the ideal that `T` generates at the center of each valuation `V ⊇ C, D`.

On the chart `R = C ⊔ D`, let `b` be the ideal of the elements `r` such that `r a` is in the `R`-submodule of `K` that `T` generates. Let `Q` be a prime of `R` with `s ∉ Q`. A valuation `V` has the center `Q` on `R`. Then `1/s ∈ V`, so `a = ∑ c_t t` with `c_t = x_t / y_t` and `x_t, y_t ∈ D`, `y_t` a unit of `V`. The product of the `y_t` is in `b` and not in `Q`. So `s` is in each prime that contains `b`: it is in the radical of `b`. -/
theorem exists_pow_mul_mem_spanAt {C D : Subalgebra k K} {T : Finset K} {a s : K} (hs : s ∈ C)
    (hCD : ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
      (C : Set K) ⊆ centerLocalRing V D)
    (h : ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
      s⁻¹ ∈ V → a ∈ spanAt V D T) :
    ∃ N : ℕ, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
      s ^ N * a ∈ spanAt V D T := by
  classical
  set R : Subalgebra k K := C ⊔ D with hR
  let M : Submodule R K := Submodule.span R (T : Set K)
  let b : Ideal R := M.comap (LinearMap.toSpanSingleton R K a)
  have hmemb : ∀ r : R, r ∈ b ↔ (r : K) * a ∈ M := by
    intro r
    show (LinearMap.toSpanSingleton R K a) r ∈ M ↔ _
    rw [LinearMap.toSpanSingleton_apply]
    rfl
  have hsR : s ∈ R := Algebra.mem_sup_left hs
  have hrad : (⟨s, hsR⟩ : R) ∈ b.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hbQ, hQ⟩
    by_contra hsQ
    have := hQ
    obtain ⟨V, -, hRV, hQV⟩ := exists_valuationSubring_of_isPrime R.toSubring Q
    have hRV' : ∀ r : R, (r : K) ∈ V := fun r => hRV r.2
    have hCV : ∀ c : C, (c : K) ∈ V := fun c => hRV' ⟨c, Algebra.mem_sup_left c.2⟩
    have hDV : ∀ d : D, (d : K) ∈ V := fun d => hRV' ⟨d, Algebra.mem_sup_right d.2⟩
    have hsV : s⁻¹ ∈ V := by
      have hlt : ¬ V.valuation s < 1 := fun hlt => hsQ ((hQV ⟨s, hsR⟩).mpr hlt)
      exact (ne_zero_and_inv_mem_of_not_lt (hCV ⟨s, hs⟩) hlt).2
    obtain ⟨c, hc, hca⟩ := h V hCV hDV hsV
    choose! x hx y hy hy0 hyV hcxy using hc
    have huD : ∏ t ∈ T, y t ∈ D := prod_mem fun t ht => hy t ht
    have hub : (⟨∏ t ∈ T, y t, Algebra.mem_sup_right huD⟩ : R) ∈ b := by
      rw [hmemb, hca, Finset.mul_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      have hmem : (∏ t' ∈ T, y t') * c t ∈ R := by
        rw [← Finset.mul_prod_erase T y ht, hcxy t ht, mul_comm (y t), mul_assoc,
          mul_div_cancel₀ _ (hy0 t ht)]
        exact Algebra.mem_sup_right
          (D.mul_mem (prod_mem fun t' ht' => hy t' (Finset.mem_of_mem_erase ht')) (hx t ht))
      have h' := M.smul_mem (⟨_, hmem⟩ : R) (Submodule.subset_span (Finset.mem_coe.mpr ht))
      convert h' using 1
      change _ = (∏ t' ∈ T, y t') * c t * t
      ring
    have huQ := (hQV _).mp (hbQ hub)
    refine not_lt_of_inv_mem (Finset.prod_ne_zero_iff.mpr fun t ht => hy0 t ht) ?_ huQ
    rw [← Finset.prod_inv_distrib]
    exact prod_mem fun t ht => hyV t ht
  obtain ⟨N, hN⟩ := hrad
  refine ⟨N, fun V hCV hDV => ?_⟩
  have hNM : s ^ N * a ∈ M := by
    have h' := (hmemb _).mp hN
    rwa [SubmonoidClass.coe_pow] at h'
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hNM
  refine ⟨fun t => (f t : K), fun t _ => ?_, ?_⟩
  · exact sup_subset_centerLocalRing (hCD V hCV hDV) (Monomialization.subset_centerLocalRing V D) (f t).2
  · rw [← hf]
    rfl

end LocalGlobal

/-! ### The extension -/

section Extension

/-- If `W` has its local rings in the model `X`, then a chart of `X` and a chart of `W` have the same local ring at the center of each valuation that contains both. -/
theorem centerLocalRing_eq_of_hasLocalRingsIn {X W : Set (Subalgebra k K)} (hX : IsModel k X)
    (hWX : HasLocalRingsIn W X) {V : ValuationSubring K} {C D : Subalgebra k K} (hC : C ∈ X)
    (hD : D ∈ W) (hCV : ∀ c : C, (c : K) ∈ V) (hDV : ∀ d : D, (d : K) ∈ V) :
    centerLocalRing V C = centerLocalRing V D := by
  obtain ⟨C', hC', hC'V, hDC'⟩ := hWX D hD V hDV
  rw [hDC']
  exact centerLocalRing_eq_of_isModel hX hC hC' hCV hC'V

/-- **Vojta, Lemma 1.2, with a bound.** Let `W` have its local rings in the model `X`, and let `I` be an ideal sheaf on `W`. Let `B` be a finite set of `K` such that the ideal of `I` at each center on `W` is in the ideal that `B` generates. Then there is an ideal sheaf `J` on `X` with the same ideal as `I` at each center on `W`. On each chart `C` of `X`, the elements of `J C` are in the `C`-submodule of `K` that `B` generates.

The set `J C` generates the `C`-module of the elements `x` of `C · B` such that `x` is in the ideal of `I` at each center on `C` and on `W`. Let `V` contain `C` and `D`, and let `g ∈ I D`. Write `u g ∈ C · B` with `u ∈ C` a unit of `V`. Take `s ∈ C`, a unit of `V`, such that each valuation that contains `C` and `1/s` contains `D` (`exists_unit_forall_mem`). Then `u g` is in the ideal of `I` at each center on `C` where `s` is a unit, so `s^N u g` is in the module for some `N` (`exists_pow_mul_mem_spanAt`). Thus `g` is in the ideal of `J C` at the center of `V`. The agreement of `J` on two charts of `X` has the same proof. The set `J C` has an element that is not zero: apply the agreement to the trivial valuation `K`. -/
theorem exists_extension_idealSheaf_of_bound {X W : Set (Subalgebra k K)} (hX : IsModel k X)
    (hW : IsModel k W) (hWX : HasLocalRingsIn W X) {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf W I) (B : Finset K)
    (hB : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → ∀ g ∈ I D, g ∈ spanAt V C B) :
    ∃ J : Subalgebra k K → Finset K, IsIdealSheaf X J ∧
      (∀ C ∈ X, ∀ x ∈ J C, x ∈ Submodule.span C (B : Set K)) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → spanAt V C (J C) = spanAt V D (I D) := by
  classical
  have hloc : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → centerLocalRing V C = centerLocalRing V D :=
    fun V C hC D hD hCV hDV => centerLocalRing_eq_of_hasLocalRingsIn hX hWX hC hD hCV hDV
  have hCD : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → (C : Set K) ⊆ centerLocalRing V D := fun V C hC D hD hCV hDV =>
    (hloc V C hC D hD hCV hDV) ▸ Monomialization.subset_centerLocalRing V C
  have hDC : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → (D : Set K) ⊆ centerLocalRing V C := fun V C hC D hD hCV hDV =>
    (hloc V C hC D hD hCV hDV) ▸ Monomialization.subset_centerLocalRing V D
  have hIc : ∀ V : ValuationSubring K, ∀ D ∈ W, ∀ D' ∈ W, (∀ d : D, (d : K) ∈ V) →
      (∀ d : D', (d : K) ∈ V) → ∀ a ∈ spanAt V D (I D), a ∈ spanAt V D' (I D') :=
    fun V D hD D' hD' hDV hD'V a ha =>
      spanAt_subset (centerLocalRing_eq_of_isModel hW hD hD' hDV hD'V).le
        (hI.2 V D hD D' hD' hDV hD'V) ha
  -- The module of sections on each chart of `X` is finitely generated.
  have hfg : ∀ C ∈ X, ∃ S : Finset K, ∀ x : K, x ∈ Submodule.span C (S : Set K) ↔
      x ∈ Submodule.span C (B : Set K) ∧ ∀ V : ValuationSubring K, ∀ D ∈ W,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) → x ∈ spanAt V D (I D) := by
    intro C hC
    let N : Submodule C K :=
      { carrier := {x | x ∈ Submodule.span C (B : Set K) ∧ ∀ V : ValuationSubring K, ∀ D ∈ W,
          (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) → x ∈ spanAt V D (I D)}
        add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun V D hD hCV hDV =>
          add_mem_spanAt (ha.2 V D hD hCV hDV) (hb.2 V D hD hCV hDV)⟩
        zero_mem' := ⟨zero_mem _, fun V D _ _ _ => zero_mem_spanAt V D (I D)⟩
        smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun V D hD hCV hDV =>
          mul_mem_spanAt (hCD V C hC D hD hCV hDV c.2) (hx.2 V D hD hCV hDV)⟩ }
    have : IsNoetherianRing C := isNoetherianRing_of_fg (hX.2.2.1 C hC).1
    have hN : N.FG := isNoetherian_submodule.mp
      (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span B.finite_toSet)) N fun x hx => hx.1
    obtain ⟨S, hS⟩ := hN
    exact ⟨S, fun x => by rw [hS]; rfl⟩
  choose! J hJ using hfg
  have hJmem : ∀ C ∈ X, ∀ x ∈ J C, x ∈ Submodule.span C (B : Set K) ∧
      ∀ V : ValuationSubring K, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
        x ∈ spanAt V D (I D) :=
    fun C hC x hx => (hJ C hC x).mp (Submodule.subset_span (Finset.mem_coe.mpr hx))
  -- The quasi-coherence step on a chart of `X`, for all the charts of `W` at once.
  have hG : ∀ C ∈ X, ∀ {a s : K}, s ∈ C → a ∈ Submodule.span C (B : Set K) →
      (∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → s⁻¹ ∈ V → ∀ D ∈ W,
        (∀ d : D, (d : K) ∈ V) → a ∈ spanAt V D (I D)) →
      ∃ N : ℕ, s ^ N * a ∈ Submodule.span C (J C : Set K) := by
    intro C hC a s hs haB ha
    have hex : ∀ D ∈ W, ∃ N : ℕ, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → s ^ N * a ∈ spanAt V D (I D) := fun D hD =>
      exists_pow_mul_mem_spanAt hs (fun V hCV hDV => hCD V C hC D hD hCV hDV)
        (fun V hCV hDV hsV => ha V hCV hsV D hD hDV)
    choose! Nf hNf using hex
    refine ⟨∑ D ∈ hW.2.1.toFinset, Nf D, (hJ C hC _).mpr
      ⟨Submodule.smul_mem _ (⟨_, pow_mem hs _⟩ : C) haB, fun V D hD hCV hDV => ?_⟩⟩
    have hle : Nf D ≤ ∑ D ∈ hW.2.1.toFinset, Nf D :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hW.2.1.mem_toFinset.mpr hD)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem_spanAt (hCD V C hC D hD hCV hDV (pow_mem hs _)) (hNf D hD V hCV hDV)
  -- The extension has the same ideal as `I` at each center on `W`.
  have hA : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → spanAt V C (J C) = spanAt V D (I D) := by
    intro V C hC D hD hCV hDV
    have hl := hloc V C hC D hD hCV hDV
    refine (spanAt_subset hl.le fun x hx => (hJmem C hC x hx).2 V D hD hCV hDV).antisymm
      (spanAt_subset hl.ge fun g hg => ?_)
    obtain ⟨u, hu, hu0, huV, hug⟩ :=
      exists_mul_mem_span_of_mem_spanAt (hB V C hC D hD hCV hDV g hg)
    obtain ⟨s, hs, hs0, hsV, hsD⟩ :=
      exists_unit_forall_mem (hW.2.2.1 D hD).1 (hDC V C hC D hD hCV hDV)
    obtain ⟨N, hN⟩ := hG C hC hs hug fun V' hCV' hsV' D' hD' hD'V' => by
      have hDV' := hsD V' hCV' hsV'
      exact hIc V' D hD D' hD' hDV' hD'V' _
        (mul_mem_spanAt (hCD V' C hC D hD hCV' hDV' hu) (mem_spanAt_of_mem hg))
    exact mem_spanAt_of_pow_mul_mem_span hu hu0 huV hs hs0 hsV hN
  refine ⟨J, ⟨fun C hC => ?_, fun V C hC C' hC' hCV hC'V x hx => ?_⟩,
    fun C hC x hx => (hJmem C hC x hx).1, hA⟩
  · -- A generator that is not zero, from the trivial valuation `K`.
    obtain ⟨D₀, hD₀⟩ := hW.1
    obtain ⟨g₀, hg₀, hg₀0⟩ := hI.1 D₀ hD₀
    have hg : g₀ ∈ spanAt ⊤ C (J C) := by
      rw [hA ⊤ C hC D₀ hD₀ (fun c => ValuationSubring.mem_top _)
        (fun d => ValuationSubring.mem_top _)]
      exact mem_spanAt_of_mem hg₀
    by_contra hall
    push Not at hall
    obtain ⟨c, -, rfl⟩ := hg
    exact hg₀0 (Finset.sum_eq_zero fun t ht => by rw [hall t ht, mul_zero])
  · -- The agreement on two charts of `X`.
    obtain ⟨hxB, hxE⟩ := hJmem C hC x hx
    have hCC' : (C : Set K) ⊆ centerLocalRing V C' := hX.2.2.2 C hC C' hC' V hCV hC'V
    have hxB' : x ∈ spanAt V C' B := by
      have h1 := mul_mem_spanAt_of_mem_submoduleSpan (V := V) hxB
        (Monomialization.subset_centerLocalRing V C C.one_mem)
      rw [one_mul] at h1
      exact spanAt_subset (centerLocalRing_subset_of_subset hCC')
        (fun b hb => mem_spanAt_of_mem hb) h1
    obtain ⟨u, hu, hu0, huV, hux⟩ := exists_mul_mem_span_of_mem_spanAt hxB'
    obtain ⟨s, hs, hs0, hsV, hsC⟩ := exists_unit_forall_mem (hX.2.2.1 C hC).1 hCC'
    obtain ⟨N, hN⟩ := hG C' hC' hs hux fun V' hC'V' hsV' D hD hDV' =>
      mul_mem_spanAt (hCD V' C' hC' D hD hC'V' hDV' hu) (hxE V' D hD (hsC V' hC'V' hsV') hDV')
    exact mem_spanAt_of_pow_mul_mem_span hu hu0 huV hs hs0 hsV hN

/-- **Vojta, Lemma 1.2.** Let `W` have its local rings in the model `X`, and let `I` be an ideal sheaf on `W` with `I D ⊆ D` for each chart `D`. Then there is an ideal sheaf `J` on `X` with `J C ⊆ C` for each chart `C`, and with the same ideal as `I` at each center on `W`. Use `exists_extension_idealSheaf_of_bound` with `B = {1}`: an element of `D` is in the local ring of `C` at each center on `C` and `D`. -/
theorem exists_extension_idealSheaf {X W : Set (Subalgebra k K)} (hX : IsModel k X)
    (hW : IsModel k W) (hWX : HasLocalRingsIn W X) {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf W I) (hIC : ∀ D ∈ W, (I D : Set K) ⊆ D) :
    ∃ J : Subalgebra k K → Finset K, IsIdealSheaf X J ∧ (∀ C ∈ X, (J C : Set K) ⊆ C) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → spanAt V C (J C) = spanAt V D (I D) := by
  obtain ⟨J, hJ, hJB, hJeq⟩ := exists_extension_idealSheaf_of_bound hX hW hWX hI {1}
    fun V C hC D hD hCV hDV g hg => by
      have hgC : g ∈ centerLocalRing V C := by
        rw [centerLocalRing_eq_of_hasLocalRingsIn hX hWX hC hD hCV hDV]
        exact Monomialization.subset_centerLocalRing V D (hIC D hD hg)
      have h := mul_mem_spanAt hgC (mem_spanAt_of_mem (Finset.mem_singleton_self (1 : K)))
      rwa [mul_one] at h
  refine ⟨J, hJ, fun C hC x hx => ?_, hJeq⟩
  have h := hJB C hC x hx
  rw [Finset.coe_singleton] at h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
  change (c : K) * 1 ∈ C
  rw [mul_one]
  exact c.2

/-- **Vojta, Lemma 1.2, for a fractional ideal sheaf.** Let `W` have its local rings in the model `X`, and let `I` be an ideal sheaf on `W`, possibly fractional. Then there is an ideal sheaf `J` on `X` with the same ideal as `I` at each center on `W`. Use `exists_extension_idealSheaf_of_bound` with `B` the union of the sets `I D` for the charts `D` of `W`. -/
theorem exists_extension_idealSheaf_frac {X W : Set (Subalgebra k K)} (hX : IsModel k X)
    (hW : IsModel k W) (hWX : HasLocalRingsIn W X) {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf W I) :
    ∃ J : Subalgebra k K → Finset K, IsIdealSheaf X J ∧
      ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ W, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → spanAt V C (J C) = spanAt V D (I D) := by
  classical
  obtain ⟨J, hJ, -, hJeq⟩ := exists_extension_idealSheaf_of_bound hX hW hWX hI
    (hW.2.1.toFinset.biUnion I) fun V C hC D hD hCV hDV g hg =>
      mem_spanAt_of_mem (Finset.mem_biUnion.mpr ⟨D, hW.2.1.mem_toFinset.mpr hD, hg⟩)
  exact ⟨J, hJ, hJeq⟩

/-- Let `S` on `C` and `T` on `D` generate the same ideal at the center of `V`, and let `C` and `D` have the same local ring there. If the ideal of `T` is principal, then the ideal of `S` is principal, with a generator in `S`. Let `f ∈ T` generate. Then `f = ∑ c_s s` and each `s / f` is in the local ring, so `1 = ∑ c_s (s / f)`. Some term is a unit of `V`, so `s / f` is a unit of the local ring for this `s`, and `s` generates. -/
theorem isPrincipalAtCenter_of_spanAt_eq {V : ValuationSubring K} {C D : Subalgebra k K}
    {S T : Finset K} (hCV : ∀ c : C, (c : K) ∈ V)
    (hloc : centerLocalRing V C = centerLocalRing V D) (h : spanAt V C S = spanAt V D T)
    (hT : IsPrincipalAtCenter V D T) : IsPrincipalAtCenter V C S := by
  obtain ⟨f, hf, hf0, hdiv⟩ := hT
  have hSf : ∀ s ∈ S, s / f ∈ centerLocalRing V C := by
    intro s hs
    have hs' : s ∈ spanAt V D T := h ▸ mem_spanAt_of_mem hs
    rw [hloc]
    exact div_mem_centerLocalRing_of_mem_spanAt le_rfl hs' hdiv
  have hfS : f ∈ spanAt V C S := h ▸ mem_spanAt_of_mem hf
  obtain ⟨c, hc, hfc⟩ := hfS
  have hsum : ∑ s ∈ S, c s * (s / f) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← hfc, div_self hf0]
  obtain ⟨s₀, hs₀, hnot⟩ : ∃ s ∈ S, ¬ V.valuation (c s * (s / f)) < 1 := by
    by_contra hall
    push Not at hall
    have hlt := Valuation.map_sum_lt V.valuation one_ne_zero hall
    rw [hsum, map_one] at hlt
    exact lt_irrefl _ hlt
  have hO : centerLocalRing V C ⊆ V := centerLocalRing_subset_valuationSubring hCV
  have hnot' : ¬ V.valuation (s₀ / f) < 1 := fun hlt => hnot (by
    rw [mul_comm]
    exact valuation_mul_lt_one_of_mem hlt (hO (hc s₀ hs₀)))
  obtain ⟨hq0, hqinv⟩ := ne_zero_and_inv_mem_of_not_lt (hO (hSf s₀ hs₀)) hnot'
  have hs₀0 : s₀ ≠ 0 := by
    rintro rfl
    exact hq0 (zero_div f)
  have hfs₀ : f / s₀ ∈ centerLocalRing V C := by
    have h1 := div_mem_centerLocalRing (Monomialization.subset_centerLocalRing V C C.one_mem)
      (hSf s₀ hs₀) hq0 hqinv
    rwa [one_div_div] at h1
  refine ⟨s₀, hs₀, hs₀0, fun s hs => ?_⟩
  have h2 : s / f * (f / s₀) ∈ centerLocalSubalgebra V C := mul_mem (hSf s hs) hfs₀
  rwa [div_mul_div_cancel₀ hf0] at h2

end Extension

end Singularity.T8Nagata
