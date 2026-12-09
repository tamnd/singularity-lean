/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.RamificationInertia.Basic
import Singularity.Monomialization.Valuation.Fundamental

/-!
# The case of equality in the fundamental inequality

Theorem 4.4.3 of Volume 10 of the handbook, the case of equality. Let `(K, v)` be a valued field with `O_v` a discrete valuation ring, `L / K` finite, and suppose that the integral closure `B` of `O_v` in `L` is a finite `O_v`-module. Then `∑ e(w_i / v) f(w_i / v) = [L : K]`, the sum over the extensions `w_i` of `v` to `L`. This holds when `L / K` is separable, since then `B` is finite.

## The proof

The inequality `≤` is `sum_ramificationIndex_mul_inertiaDegree_le_finrank`. For `≥` we follow [Ser79, Chapter I, Section 4]. The ring `B` is Noetherian, being finite over `O_v`, integrally closed, and of dimension one, being integral over `O_v`; so it is a Dedekind domain with fraction field `L`. Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` gives `∑ e_q f_q = [L : K]`, the sum over the primes `q` of `B` over the maximal ideal `p` of `O_v`, with `e_q` and `f_q` the ramification index and inertia degree of `q`.

Each such `q` gives the valuation ring `W_q` of the `q`-adic valuation `v_q` of `L`. It extends `O_v` (`isExtension_heightOneValuationSubring`), and `q` is the set of `b ∈ B` with `b = 0` or `b⁻¹ ∉ W_q`, so different primes give different valuation rings. It remains to compare the indices.

* `e_q ≤ e(w_q / v)`. With `ϖ` a uniformizer of `O_v`, `p B = ϖ B` and `v_q(ϖ) = exp(-e_q)`. So the value of every element of `K^×` lies in `exp(e_q ℤ)`, and the map `L^× → ℤ / e_q ℤ`, `x ↦ log v_q(x)`, kills the units of `W_q` and the image of `K^×`. It is onto, since `v_q` has an element of value `exp(-1)`. So the index `e(w_q / v)` of `K^× O_w^×` in `L^×` is at least `e_q`.
* `f_q ≤ f(w_q / v)`. The ring `B` lies in `W_q` and `q` maps into the maximal ideal, so `B / q` embeds in the residue field `κ_w`, and the image of `O_v / p` is the image `κ_v` of the residue field of `v`. A basis of `B / q` over `O_v / p` stays linearly independent over `κ_v` in `κ_w`.

So `[L : K] = ∑ e_q f_q ≤ ∑_q e(w_q / v) f(w_q / v) ≤ ∑_i e(w_i / v) f(w_i / v)`.

## Main results

* `Singularity.Monomialization.sum_ramificationIndex_mul_inertiaDegree_eq_finrank`: Theorem 4.4.3, the case of equality, when the integral closure is finite.
* `Singularity.Monomialization.sum_ramificationIndex_mul_inertiaDegree_eq_finrank_of_isSeparable`: the case of equality for `L / K` separable.
-/

open IsLocalRing IsDedekindDomain WithZero

universe u v

namespace Singularity.Monomialization

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
  [Algebra V L] [IsScalarTower V K L]

/-- The map from `O_v` to its integral closure `B` in `L` is injective. -/
theorem algebraMap_integralClosure_injective :
    Function.Injective (algebraMap V (integralClosure V L)) := by
  intro a b h
  have h' := congrArg (algebraMap (integralClosure V L) L) h
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply V K L, IsScalarTower.algebraMap_apply V K L] at h'
  exact IsFractionRing.injective V K ((algebraMap K L).injective h')

/-- For `c ∈ O_v`, the image of `c` in `L` is the image of `c` through `B`. -/
theorem algebraMap_coe_eq (a : V) :
    algebraMap K L (a : K) =
      algebraMap (integralClosure V L) L (algebraMap V (integralClosure V L) a) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply V K L]
  rfl

/-- If the integral closure `B` of a discrete valuation ring `O_v` in `L` is a finite `O_v`-module, it is a Dedekind domain. -/
theorem isDedekindDomain_integralClosure [FiniteDimensional K L] [IsDiscreteValuationRing V]
    (hB : Module.Finite V (integralClosure V L)) : IsDedekindDomain (integralClosure V L) :=
  have : IsNoetherianRing (integralClosure V L) := isNoetherian_of_tower V inferInstance
  have : IsIntegrallyClosed (integralClosure V L) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  { (inferInstance : IsNoetherianRing (integralClosure V L)),
    (inferInstance : Ring.DimensionLEOne (integralClosure V L)),
    (inferInstance : IsIntegrallyClosed (integralClosure V L)) with :
    IsDedekindDomain (integralClosure V L) }

section HeightOne

variable [IsDedekindDomain (integralClosure V L)] [IsFractionRing (integralClosure V L) L]
  (q : HeightOneSpectrum (integralClosure V L))

omit [Algebra K L] [IsScalarTower V K L] in
/-- For a maximal ideal `q` of `B` and `x ∈ L`, `v_q(x) < 1` if and only if `x = 0` or `x⁻¹ ∉ W_q`. -/
theorem valuation_lt_one_iff_inv_notMem (x : L) :
    q.valuation L x < 1 ↔ x = 0 ∨ x⁻¹ ∉ (q.valuation L).valuationSubring := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Valuation.mem_valuationSubring_iff, not_le, (q.valuation L).val_lt_one_iff hx]
    exact (or_iff_right hx).symm

omit [Algebra K L] [IsScalarTower V K L] in
/-- Different maximal ideals of `B` give different valuation rings `W_q`. -/
theorem valuationSubring_injective :
    Function.Injective fun q : HeightOneSpectrum (integralClosure V L) =>
      (q.valuation L).valuationSubring := by
  intro q q' h
  refine HeightOneSpectrum.ext (Ideal.ext fun b => ?_)
  rw [← q.valuation_lt_one_iff_mem (K := L), ← q'.valuation_lt_one_iff_mem (K := L),
    valuation_lt_one_iff_inv_notMem, valuation_lt_one_iff_inv_notMem]
  simp only at h
  rw [h]

/-- The `q`-adic valuation is at most `1` on `O_v`. -/
theorem valuation_algebraMap_le_one (a : V) : q.valuation L (algebraMap K L (a : K)) ≤ 1 := by
  rw [algebraMap_coe_eq]
  exact q.valuation_le_one _

variable [q.asIdeal.LiesOver (maximalIdeal V)]

/-- Theorem 4.4.3: for `q` over the maximal ideal of `O_v`, the valuation ring `W_q` of the `q`-adic valuation extends `O_v`. -/
theorem isExtension_valuationSubring_of_liesOver : IsExtension V (q.valuation L).valuationSubring := by
  ext c
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  refine ⟨fun hc => ?_, fun hc => valuation_algebraMap_le_one q ⟨c, hc⟩⟩
  by_contra hcV
  have hc0 : c ≠ 0 := fun h => hcV (h ▸ V.zero_mem)
  have hinv : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hcV
  have hmax : (⟨c⁻¹, hinv⟩ : V) ∈ maximalIdeal V := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply hcV
    have h2 : ((u : V) : K) * ((u⁻¹ : Vˣ) : V) = 1 := congrArg Subtype.val u.mul_inv
    rw [show ((u : V) : K) = c⁻¹ from congrArg Subtype.val hu, inv_mul_eq_one₀ hc0] at h2
    exact h2 ▸ ((u⁻¹ : Vˣ) : V).2
  have hq : algebraMap V (integralClosure V L) ⟨c⁻¹, hinv⟩ ∈ q.asIdeal := by
    have : maximalIdeal V = q.asIdeal.under V := Ideal.LiesOver.over
    rw [this] at hmax
    exact hmax
  have hlt : q.valuation L (algebraMap K L c⁻¹) < 1 := by
    have h := algebraMap_coe_eq (L := L) ⟨c⁻¹, hinv⟩
    change algebraMap K L c⁻¹ = _ at h
    rw [h]
    exact (q.valuation_lt_one_iff_mem (K := L) _).mpr hq
  rw [map_inv₀, ← (q.valuation L).one_lt_val_iff ((map_ne_zero _).mpr hc0)] at hlt
  exact not_lt.mpr hc hlt

variable [IsDiscreteValuationRing V] [FiniteDimensional K L]

/-- The ramification index `e_q` of `q` over `O_v` is at most the ramification index `e(w_q / v)` of Definition 4.4.1. The map `L^× → ℤ / e_q ℤ`, `x ↦ log v_q(x)`, is onto and kills `K^× O_w^×`. -/
theorem ramificationIdx_le_ramificationIndex :
    q.asIdeal.ramificationIdx V ≤ ramificationIndex K (q.valuation L).valuationSubring := by
  let P : HeightOneSpectrum V :=
    ⟨maximalIdeal V, inferInstance, IsDiscreteValuationRing.not_a_field V⟩
  have : Module.IsTorsionFree V (integralClosure V L) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr algebraMap_integralClosure_injective
  have : q.asIdeal.LiesOver P.asIdeal := ‹_›
  let e := q.asIdeal.ramificationIdx V
  let χ : Lˣ →* Multiplicative (ZMod e) :=
    MonoidHom.mk' (fun x => .ofAdd ((log (q.valuation L x) : ℤ) : ZMod e)) fun x y => by
      rw [Units.val_mul, map_mul, log_mul (by simp) (by simp), Int.cast_add, ofAdd_add]
  have hker (x : Lˣ) : x ∈ χ.ker ↔ (e : ℤ) ∣ log (q.valuation L x) := by
    rw [MonoidHom.mem_ker, MonoidHom.mk'_apply, ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod e) e]
  have hsurj : Function.Surjective χ := by
    obtain ⟨π, hπ⟩ := q.valuation_exists_uniformizer L
    have hπ0 : π ≠ 0 := fun h => exp_ne_zero (by rw [← hπ, h, map_zero])
    intro z
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (-Multiplicative.toAdd z)
    refine ⟨Units.mk0 π hπ0 ^ n, ?_⟩
    show Multiplicative.ofAdd ((log (q.valuation L ((Units.mk0 π hπ0 ^ n : Lˣ) : L)) : ℤ) : ZMod e) = z
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, hπ, log_zpow, log_exp, smul_eq_mul,
      mul_neg, mul_one, Int.cast_neg, hn, neg_neg, ofAdd_toAdd]
  have hle : (q.valuation L).valuationSubring.unitGroup ⊔
      (Units.map (algebraMap K L : K →* L)).range ≤ χ.ker := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [hker, (Valuation.mem_unitGroup_iff (K := L) (v := q.valuation L) (x := x)).mp hx, log_one]
      exact dvd_zero _
    · rintro _ ⟨c, rfl⟩
      rw [hker]
      change (e : ℤ) ∣ log (q.valuation L (algebraMap K L c))
      rw [← HeightOneSpectrum.valuation_liesOver L P q, log_pow, nsmul_eq_mul]
      exact dvd_mul_right _ _
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at hdvd
  exact (Nat.card_zmod e).symm.trans_le (Nat.le_of_dvd (ramificationIndex_pos K _) hdvd)

omit [IsDiscreteValuationRing V] in
/-- The inertia degree `f_q` of `q` over `O_v` is at most the inertia degree `f(w_q / v)` of Definition 4.4.1: `B / q` embeds in `κ_w` over the image `κ_v` of `O_v / p`. -/
theorem inertiaDeg_le_inertiaDegree [Module.Finite V (integralClosure V L)] :
    q.asIdeal.inertiaDeg V ≤ inertiaDegree K (q.valuation L).valuationSubring := by
  let W := (q.valuation L).valuationSubring
  let B := integralClosure V L
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal V) q.asIdeal]
  let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field _
  let : Field (B ⧸ q.asIdeal) := Ideal.Quotient.field _
  have : Module.Finite (V ⧸ maximalIdeal V) (B ⧸ q.asIdeal) :=
    Module.Finite.of_restrictScalars_finite V _ _
  have : FiniteDimensional (residueImage K W) (ResidueField W) :=
    finiteDimensional_residueField_of_finiteDimensional (K := K) W (F := residueImage K W)
      (exists_algebraMap_residueImage_eq W)
  let g : B →+* W := (algebraMap B L).codRestrict W fun b => q.valuation_le_one (K := L) b
  let φ : B ⧸ q.asIdeal →+* ResidueField W :=
    Ideal.Quotient.lift q.asIdeal ((residue W).comp g) fun b hb => by
      rw [RingHom.comp_apply, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
      exact (q.valuation_lt_one_iff_mem (K := L) b).mpr hb
  have hres : residueImage K W ≤
      (φ.comp (algebraMap (V ⧸ maximalIdeal V) (B ⧸ q.asIdeal))).fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨x, ⟨c, hc⟩, rfl⟩
    have hcV : c ∈ V := by
      rw [← isExtension_valuationSubring_of_liesOver q, ValuationSubring.mem_comap, hc]
      exact x.2
    refine ⟨Ideal.Quotient.mk _ ⟨c, hcV⟩, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.lift_mk,
      RingHom.comp_apply]
    congr 1
    exact Subtype.ext ((algebraMap_coe_eq ⟨c, hcV⟩).symm.trans hc)
  let b := Module.finBasis (V ⧸ maximalIdeal V) (B ⧸ q.asIdeal)
  have hli : LinearIndependent (residueImage K W) fun i => φ (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose a ha using fun j => hres (c j).2
    have h0 : φ (∑ j, a j • b j) = 0 := by
      rw [map_sum]
      convert hc using 2 with j
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply φ, ha j]
      rfl
    rw [map_eq_zero_iff φ φ.injective] at h0
    have hai := Fintype.linearIndependent_iff.mp b.linearIndependent a h0 i
    apply Subtype.ext
    rw [← ha i, hai, map_zero]
    rfl
  exact (Fintype.card_fin _).symm.trans_le hli.fintype_card_le_finrank

end HeightOne

variable [FiniteDimensional K L] [IsDiscreteValuationRing V]

/-- **Theorem 4.4.3, the case of equality**, Appendix A.4.5 [Ser79, Chapter I, Section 4, Propositions 8 and 10]. Let `L / K` be finite, let `O_v` be a discrete valuation ring of `K`, and let the integral closure of `O_v` in `L` be a finite `O_v`-module. Then `∑ e(w_i / v) f(w_i / v) = [L : K]`, the sum over the extensions `w_i` of `v` to `L`. -/
theorem sum_ramificationIndex_mul_inertiaDegree_eq_finrank
    (hB : Module.Finite V (integralClosure V L)) :
    ∑ W ∈ (finite_setOf_isExtension (L := L) V).toFinset,
      ramificationIndex K W * inertiaDegree K W = Module.finrank K L := by
  classical
  refine le_antisymm (sum_ramificationIndex_mul_inertiaDegree_le_finrank V) ?_
  let B := integralClosure V L
  have := hB
  have := isDedekindDomain_integralClosure (K := K) hB
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension V K L B
  have : Module.IsTorsionFree V B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr algebraMap_integralClosure_injective
  have : Fintype ((maximalIdeal V).primesOver B) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  have hfin := finite_setOf_isExtension (L := L) V
  let Q : (maximalIdeal V).primesOver B → HeightOneSpectrum B := fun P =>
    have := P.2.2
    ⟨P.1, P.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field V) P.1⟩
  let w : (maximalIdeal V).primesOver B → ValuationSubring L :=
    fun P => ((Q P).valuation L).valuationSubring
  have hw : Function.Injective w := fun P P' h =>
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal (valuationSubring_injective h))
  calc Module.finrank K L = Module.finrank V B := IsFractionRing.finrank_eq V K B L
    _ = ∑ P : (maximalIdeal V).primesOver B, P.1.ramificationIdx V * P.1.inertiaDeg V :=
      (Ideal.sum_ramification_inertia_eq_finrank _ _).symm
    _ ≤ ∑ P, ramificationIndex K (w P) * inertiaDegree K (w P) :=
      Finset.sum_le_sum fun P _ =>
        have : (Q P).asIdeal.LiesOver (maximalIdeal V) := P.2.2
        Nat.mul_le_mul (ramificationIdx_le_ramificationIndex (Q P))
          (inertiaDeg_le_inertiaDegree (Q P))
    _ = ∑ W ∈ Finset.univ.image w, ramificationIndex K W * inertiaDegree K W :=
      (Finset.sum_image (f := fun W => ramificationIndex K W * inertiaDegree K W)
        fun P _ P' _ h => hw h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun W hW => by
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hW
      have : (Q P).asIdeal.LiesOver (maximalIdeal V) := P.2.2
      exact hfin.mem_toFinset.mpr (isExtension_valuationSubring_of_liesOver (Q P))

/-- **Theorem 4.4.3, the case of equality for separable extensions.** Let `O_v` be a discrete valuation ring of `K` and `L / K` finite and separable. Then `∑ e(w_i / v) f(w_i / v) = [L : K]`. The integral closure of `O_v` in `L` is a finite `O_v`-module by Mathlib (`IsIntegralClosure.finite`). -/
theorem sum_ramificationIndex_mul_inertiaDegree_eq_finrank_of_isSeparable
    [Algebra.IsSeparable K L] :
    ∑ W ∈ (finite_setOf_isExtension (L := L) V).toFinset,
      ramificationIndex K W * inertiaDegree K W = Module.finrank K L :=
  sum_ramificationIndex_mul_inertiaDegree_eq_finrank
    (IsIntegralClosure.finite V K L (integralClosure V L))

end Singularity.Monomialization
