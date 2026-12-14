/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChartDescentCentre
import Singularity.Frames.DirectionConclusion
import Singularity.Frames.NormalizedChartNoetherian
import Singularity.Statements.FFinite
import Singularity.Algebra.FFiniteNagata
import Singularity.AllFields.RegularMap
import Mathlib.Algebra.CharP.Subring

/-!
# Chart descent: the centre ring

Statement P (issue #1432), item PC.7g, step G18d, first part.

Let `C` be a regular local chart of a field `L` with monomial denominators over a local subring `R0`, `p ∈ R0` with `p / (z_1 ⋯ z_r) ∈ R`, and `φ` a flow in `d` variables whose coefficients are the nested coefficients of flows `ψ_i` in one variable. This file runs Steps 1 to 4 of the chart descent at once (`exists_chartCentre`): a common monomial denominator `b`, semi-invariant generators `F0` of the canonical ideal `I = {f ∈ R0 : f / b ∈ R}` with a power of `p` among them, the generator `j` with the largest `w`, and the centre `z` of `w` on the normalized blowup of `R0` along `F0` in the chart of `j`. It also proves what the later steps need about `z`.

* Every element of `L` is a quotient of two elements of `R0`, since the model of `C` has fraction field `L` and has monomial denominators over `R0`.
* The axis flow `ψ_i` keeps every subring that `φ` keeps, and maps `a` to a unit multiple whenever `φ` does: `coeff_n (ψ_i f) = coeff_{n e_i} (φ f)`.
* If `R0` is a localization of a finitely generated algebra over a perfect field `k` of characteristic `p'`, then `z` is Noetherian, integrally closed and F-finite.
* If `z` is Noetherian, then `w` is bounded on the maximal ideal of `z` by a constant `c < 1`: the largest `w` of a finite set of generators.

For example, over `k = 𝔽₂` with `R0 = k[x, y]_(x, y)`, `p = x`, `φ y = y + x X` and the monomial valuation of `x`, the chart ring is `k[x, y]_(x)`, one may take `b = j = 1`, and `z = R0`.

## Main results

* `IsRegularLocalChart.exists_eq_div_of_hasMonomialDenominators`: `L` is the fraction field of `R0`.
* `nestCoeff_single`: the nested coefficient at `n e_i` is the `n`-th coefficient of `ψ_i`.
* `preserves_and_eq_C_mul_of_nestCoeff`: the axis flows keep what `φ` keeps.
* `isNoetherianRing_isFFinite_of_isLocalRingOfNormalizedBlowup`: `z` is Noetherian, normal and F-finite.
* `exists_lt_one_of_maxSet`: the uniform bound `c < 1` of `w` on the maximal ideal of `z`.
* `IsRegularLocalChart.exists_chartCentre`: Steps 1 to 4 of the chart descent.
-/

open PowerSeries NNReal Singularity.Hartogs

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {v : AbsValue k L} {C : Chart k L}

/-- An element of `R0` outside the maximal ideal is nonzero with inverse in `R0`. -/
private theorem ne_zero_and_inv_mem {R0 : LocalSubring L} {b : L} (hb : b ∈ R0.toSubring)
    (hbm : b ∉ maxSet R0) : b ≠ 0 ∧ b⁻¹ ∈ R0.toSubring := by
  have hu : IsUnit (⟨b, hb⟩ : R0.toSubring) :=
    IsLocalRing.notMem_maximalIdeal.1 fun h => hbm ⟨_, h, rfl⟩
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 hu
  have hc' : b * c = 1 := congrArg Subtype.val hc
  refine ⟨left_ne_zero_of_mul_eq_one hc', ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hc']
  exact c.2

/-- `w 0 = 0` for a multiplicative `w` with `w 0 < 1`. -/
private theorem eq_zero_of_mul {O : Subring L} {w : L → ℝ≥0}
    (hwmul : ∀ f ∈ O, ∀ g ∈ O, w (f * g) = w f * w g) (h0 : w 0 < 1) : w 0 = 0 := by
  have h := hwmul 0 O.zero_mem 0 O.zero_mem
  rw [mul_zero] at h
  by_contra hne
  exact h0.ne ((mul_eq_left₀ hne).1 h.symm)

namespace IsRegularLocalChart

/-- **The fraction field of the base.** If a regular local chart `C` has monomial denominators over
a subring `R0`, every element of `L` is a quotient of two elements of `R0`: write it as `m₁ / m₂`
with `mᵢ` in the model, and clear `mᵢ` by monomials `bᵢ ∈ R0`. -/
theorem exists_eq_div_of_hasMonomialDenominators (hC : IsRegularLocalChart v C) {R0 : Subring L}
    (hden : HasMonomialDenominators v C (R0 : Set L)) (x : L) :
    ∃ a ∈ R0, ∃ b ∈ R0, b ≠ 0 ∧ x = a / b := by
  have := hC.model.1.2
  have hb0 : ∀ {b : L}, IsMonomial v C b → b ≠ 0 := by
    rintro _ ⟨e, ⟨-, he0, -⟩, m, rfl⟩
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.z_ne_zero i))
  obtain ⟨m₁, m₂, hm₂, rfl⟩ := IsFractionRing.div_surjective (A := C.model) x
  have hm₂0 : (m₂ : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm₂
  obtain ⟨b₁, hb₁, hbm₁, h₁⟩ := hden.2 _ (mem_chartRing_of_mem_model (v := v) m₁.2)
  obtain ⟨b₂, hb₂, hbm₂, h₂⟩ := hden.2 _ (mem_chartRing_of_mem_model (v := v) m₂.2)
  refine ⟨_, R0.mul_mem h₁ hb₂, _, R0.mul_mem h₂ hb₁,
    mul_ne_zero (mul_ne_zero hm₂0 (hb0 hbm₂)) (hb0 hbm₁), ?_⟩
  change (m₁ : L) / m₂ = _
  rw [div_eq_div_iff hm₂0 (mul_ne_zero (mul_ne_zero hm₂0 (hb0 hbm₂)) (hb0 hbm₁))]
  ring

end IsRegularLocalChart

section Axes

variable {d : ℕ} {ψ : Fin d → (L →ₐ[k] PowerSeries L)} (hψ0 : ∀ i f, constantCoeff (ψ i f) = f)
include hψ0

/-- The nested coefficient at `n e_i` of flows with constant coefficient the identity is the
`n`-th coefficient of `ψ_i`: the other axes contribute their constant coefficients. -/
theorem nestCoeff_single (i : Fin d) (n : ℕ) (f : L) :
    nestCoeff ψ (Finsupp.single i n) f = coeff n (ψ i f) := by
  have key : ∀ l : List (Fin d), l.Nodup → ∀ f : L,
      l.foldl (fun g i' => coeff ((Finsupp.single i n : Fin d →₀ ℕ) i') (ψ i' g)) f =
        if i ∈ l then coeff n (ψ i f) else f := by
    intro l hl
    induction l with
    | nil => intro f; simp
    | cons a l ih =>
      intro f
      rw [List.nodup_cons] at hl
      rw [List.foldl_cons]
      by_cases ha : a = i
      · subst ha
        rw [Finsupp.single_eq_same, ih hl.2]
        simp [hl.1]
      · have h0 : (Finsupp.single i n : Fin d →₀ ℕ) a = 0 := by
          rw [Finsupp.single_apply]
          exact ite_eq_right_iff.2 fun h => absurd h.symm ha
        rw [h0, coeff_zero_eq_constantCoeff_apply, hψ0, ih hl.2]
        simp [Ne.symm ha]
  unfold nestCoeff
  rw [key _ (List.nodup_finRange d) f]
  simp

variable {φ : L →ₐ[k] MvPowerSeries (Fin d) L}
  (hfac : ∀ f e, MvPowerSeries.coeff e (φ f) = nestCoeff ψ e f)
include hfac

/-- **The axes of a factored flow.** If the coefficients of `φ` are the nested coefficients of the
`ψ_i`, then each `ψ_i` keeps every subring `A` that `φ` keeps, and `ψ_i a = a U_i` with `U_i` a
series over `A` with constant term `1` whenever `φ a = a U` with `U` such a series. -/
theorem preserves_and_eq_C_mul_of_nestCoeff {A : Subring L} (hφA : PreservesSubring φ A) {a : L}
    (hφa : MapsToUnitMultiple φ A a) (i : Fin d) :
    (∀ f ∈ A, ∀ n, coeff n (ψ i f) ∈ A) ∧
      ∃ U : PowerSeries L, (∀ n, coeff n U ∈ A) ∧ constantCoeff U = 1 ∧ ψ i a = PowerSeries.C a * U := by
  have h : ∀ f n, coeff n (ψ i f) = MvPowerSeries.coeff (Finsupp.single i n) (φ f) :=
    fun f n => by rw [hfac, nestCoeff_single hψ0]
  obtain ⟨U, hU, hU0, hφa⟩ := hφa
  refine ⟨fun f hf n => by rw [h]; exact hφA f hf _,
    PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single i n) U,
    fun n => by rw [coeff_mk]; exact hU _, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, Finsupp.single_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hU0]
  · ext n
    rw [h, hφa, coeff_C_mul, coeff_mk, MvPowerSeries.coeff_C_mul]

end Axes

/-- **The centre is Noetherian, normal and F-finite.** Let `R0` be a localization of a finitely
generated algebra `A` over a perfect field `k` of characteristic `p'`, with fraction field `L`.
Then a local ring `z` of the normalized blowup of `R0` is Noetherian, integrally closed and
F-finite: `A` is F-finite, hence so are `R0`, `R0[F/j]`, its integral closure, which is finite over
it, and `z`. -/
theorem isNoetherianRing_isFFinite_of_isLocalRingOfNormalizedBlowup [PerfectField k] {p' : ℕ}
    [Fact p'.Prime] [CharP k p'] [CharP L p'] {R0 : LocalSubring L}
    (hfrac : ∀ x : L, ∃ a ∈ R0.toSubring, ∃ b ∈ R0.toSubring, b ≠ 0 ∧ x = a / b)
    (hft : ∃ A : Subalgebra k L, A.FG ∧ A.toSubring ≤ R0.toSubring ∧
      ∀ f ∈ R0.toSubring, ∃ a ∈ A, ∃ b ∈ A, b ∉ maxSet R0 ∧ f = a / b)
    {F : Finset R0.toSubring} {j : R0.toSubring} {z : LocalSubring L}
    (hz : IsLocalRingOfNormalizedBlowup R0 F j z) :
    IsNoetherianRing z.toSubring ∧ IsIntegrallyClosed z.toSubring ∧
      IsFFinite z.toSubring p' := by
  classical
  obtain ⟨A, hAfg, hAR, hAloc⟩ := hft
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have hNA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing A.toSubring := hNA
  have hfracA : ∀ g : L, ∃ a ∈ A.toSubring, ∃ b ∈ A.toSubring, b ≠ 0 ∧ g * b = a := fun g => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac g
    obtain ⟨a₁, ha₁, a₂, ha₂, ha₂m, rfl⟩ := hAloc a ha
    obtain ⟨b₁, hb₁, b₂, hb₂, hb₂m, rfl⟩ := hAloc b hb
    have ha₂0 := (ne_zero_and_inv_mem (hAR ha₂) ha₂m).1
    have hb₁0 : b₁ ≠ 0 := fun h => hb0 (by rw [h, zero_div])
    refine ⟨a₁ * b₂, A.mul_mem ha₁ hb₂, a₂ * b₁, A.mul_mem ha₂ hb₁, mul_ne_zero ha₂0 hb₁0, ?_⟩
    rw [div_div_div_eq, div_mul_cancel₀ _ (mul_ne_zero ha₂0 hb₁0)]
  have hloc : ∀ o ∈ R0.toSubring, ∃ s ∈ A.toSubring, s ≠ 0 ∧ s⁻¹ ∈ R0.toSubring ∧
      s * o ∈ A.toSubring := fun o ho => by
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hAloc o ho
    obtain ⟨hb0, hbi⟩ := ne_zero_and_inv_mem (hAR hb) hbm
    exact ⟨b, hb, hb0, hbi, by rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hb0]⟩
  have hUFN : Algebra.UniversallyFiniteNormalization A :=
    (Algebra.UniversallyFiniteNormalization.of_field k).of_finiteType (C := A) (algebraMap k A)
      (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨hN, hIC⟩ :=
    isNoetherianRing_of_isLocalRingOfNormalizedBlowup hAR hUFN hfracA hloc rfl hz
  refine ⟨hN, hIC, ?_⟩
  -- `A` and its localization `R0` are F-finite.
  have : CharP A p' := charP_of_injective_algebraMap' k p'
  have hFk : IsFFinite k p' := isFFiniteField_of_perfectRing k p'
  have hFA : IsFFinite A p' := hFk.of_finiteType
  let M : Submonoid A :=
    { carrier := {m | (m : L) ≠ 0 ∧ (m : L)⁻¹ ∈ R0.toSubring}
      one_mem' := ⟨one_ne_zero, by rw [OneMemClass.coe_one, inv_one]; exact R0.toSubring.one_mem⟩
      mul_mem' := fun ha hb => ⟨mul_ne_zero ha.1 hb.1, by
        rw [MulMemClass.coe_mul, mul_inv]; exact R0.toSubring.mul_mem ha.2 hb.2⟩ }
  have hAR' : ∀ r : A, algebraMap A L r ∈ R0.toSubring := fun r => hAR r.2
  let _ : Algebra A R0.toSubring := ((algebraMap A L).codRestrict R0.toSubring hAR').toAlgebra
  have : IsLocalization M R0.toSubring := isLocalization_of_subring R0.toSubring hAR'
    Subtype.val_injective M (fun m hm => hm) fun t ht => by
      obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hAloc t ht
      obtain ⟨hb0, hbi⟩ := ne_zero_and_inv_mem (hAR hb) hbm
      exact ⟨⟨b, hb⟩, ⟨hb0, hbi⟩, ⟨a, ha⟩, by
        change a = b * (a / b); rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb0]⟩
  have hFR0 : IsFFinite R0.toSubring p' := hFA.localization M R0.toSubring
  have : IsNoetherianRing R0.toSubring := IsLocalization.isNoetherianRing M _ hNA
  -- `R0[F/j]` is generated over `R0` by the finite set `F / j`.
  let S : Finset L := F.image fun f : R0.toSubring => (f : L) / j
  let B' : Subalgebra R0.toSubring L := Algebra.adjoin R0.toSubring (S : Set L)
  have hge : blowupChartRing R0.toSubring F j ≤ B'.toSubring :=
    Subring.closure_le.2 (Set.union_subset (fun x hx => B'.algebraMap_mem (⟨x, hx⟩ : R0.toSubring))
      (by rintro _ ⟨f, hf, rfl⟩; exact Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_image_of_mem _ hf))))
  have hle : ∀ x ∈ B', x ∈ blowupChartRing R0.toSubring F j := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact Subring.subset_closure (Or.inr ⟨f, hf, rfl⟩)
    | algebraMap r => exact Subring.subset_closure (Or.inl r.2)
    | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy
  have : Algebra.FiniteType R0.toSubring B' :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset S)
  have : CharP B' p' := inferInstanceAs (CharP B'.toSubring p')
  have hFB' : IsFFinite B' p' := hFR0.of_finiteType
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing R0.toSubring B'
  let f : B' →+* blowupChartRing R0.toSubring F j :=
    B'.val.toRingHom.codRestrict _ fun x => hle x x.2
  have hfs : Function.Surjective f := fun y => ⟨⟨y, hge y.2⟩, rfl⟩
  let _ : Algebra B' (blowupChartRing R0.toSubring F j) := f.toAlgebra
  have : Algebra.FiniteType B' (blowupChartRing R0.toSubring F j) :=
    RingHom.FiniteType.of_surjective f hfs
  have hFB : IsFFinite (blowupChartRing R0.toSubring F j) p' := hFB'.of_finiteType
  have : IsNoetherianRing (blowupChartRing R0.toSubring F j) :=
    isNoetherianRing_of_surjective _ _ f hfs
  -- Its integral closure is finite over it, and `z` is a localization of the integral closure.
  have : IsFractionRing (blowupChartRing R0.toSubring F j) L :=
    isFractionRing_of_range Subtype.val_injective A.toSubring
      (fun a ha => ⟨⟨a, Subring.subset_closure (Or.inl (hAR ha))⟩, rfl⟩) hfracA
  have : Module.Finite (blowupChartRing R0.toSubring F j)
      (integralClosure (blowupChartRing R0.toSubring F j) L) :=
    Singularity.Algebra.finite_integralClosure_of_isFFinite hFB
  have : CharP (integralClosure (blowupChartRing R0.toSubring F j) L) p' :=
    inferInstanceAs (CharP (normalizedBlowupChartRing R0.toSubring F j) p')
  have hFs : IsFFinite (normalizedBlowupChartRing R0.toSubring F j) p' :=
    (hFB.of_finite : IsFFinite (integralClosure (blowupChartRing R0.toSubring F j) L) p')
  obtain ⟨-, -, -, P, hP, rfl⟩ := hz
  exact hFs.localization P.primeCompl _

/-- **The uniform bound on the maximal ideal.** If `z` is Noetherian, and `w` is multiplicative,
ultrametric and at most `1` on `z` and below `1` on its maximal ideal, there is `c < 1` with
`w ≤ c` on the maximal ideal: the largest `w` of a finite set of generators. -/
theorem exists_lt_one_of_maxSet {z : LocalSubring L} [IsNoetherianRing z.toSubring]
    {w : L → ℝ≥0} {O : Subring L} (hzO : z.toSubring ≤ O)
    (hwmul : ∀ f ∈ O, ∀ g ∈ O, w (f * g) = w f * w g)
    (hwadd : ∀ f ∈ O, ∀ g ∈ O, w (f + g) ≤ max (w f) (w g))
    (hwz : ∀ f ∈ z.toSubring, w f ≤ 1) (hwm : ∀ f ∈ maxSet z, w f < 1) :
    ∃ c < 1, ∀ f ∈ maxSet z, w f ≤ c := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal z.toSubring)
  have hw0 := eq_zero_of_mul hwmul (hwm 0 (zero_mem_maxSet z))
  refine ⟨S.sup fun s => w s, (Finset.sup_lt_iff (by simp)).2 fun s hs =>
    hwm _ ⟨s, hS ▸ Submodule.subset_span hs, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun s : z.toSubring => w s) hx
  | zero => rw [ZeroMemClass.coe_zero, hw0]; exact zero_le
  | add x y _ _ hx hy => exact (hwadd _ (hzO x.2) _ (hzO y.2)).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, MulMemClass.coe_mul, hwmul _ (hzO a.2) _ (hzO x.2)]
    exact (mul_le_mul' (hwz _ a.2) hx).trans_eq (one_mul _)

namespace IsRegularLocalChart

/-- **Steps 1 to 4 of the chart descent.** Let `C` be a regular local chart with monomial
denominators over a local subring `R0`, `p ∈ R0` nonzero with `p / (z_1 ⋯ z_r) ∈ R`, `P` a set of
flows and `φ` a flow whose coefficients are the nested coefficients of flows `ψ_i`, all keeping
`R0` and `R` and mapping `p` to unit multiples, with `|f| = ‖φ f‖_w` on `R0`. Suppose that every
ideal kept by `P` is generated by semi-invariant elements, one of which may be prescribed. Then
there are a monomial `b ∈ R0` clearing generators `G` of the model, semi-invariant generators `F0`
of `I = {f ∈ R0 : f / b ∈ R}` with a power of `p` in `F0`, kept by `P` and `φ`, the `j ∈ F0` of
largest `w`, with `j / b` a unit of `R` and `|j| = w j > 0`, and the centre `z ⊆ O` of `w` on the
normalized blowup of `R0` along `F0` in the chart of `j`. -/
theorem exists_chartCentre (hC : IsRegularLocalChart v C) {R0 : LocalSubring L} {p : L}
    (hp : p ∈ R0.toSubring) (hp0 : p ≠ 0) {P : Set (L →+* PowerSeries L)}
    (hPR : ∀ θ ∈ P, PreservesRing θ R0.toSubring)
    (hPp : ∀ θ ∈ P, ∃ U : PowerSeries L, (∀ e, coeff e U ∈ R0.toSubring) ∧
      constantCoeff U = 1 ∧ θ p = PowerSeries.C p * U)
    (hP0 : ∀ θ ∈ P, ∀ f, constantCoeff (θ f) = f) {d : ℕ}
    {φ : L →ₐ[k] MvPowerSeries (Fin d) L} (hφR : PreservesSubring φ R0.toSubring)
    (hφp : MapsToUnitMultiple φ R0.toSubring p) {ψ : Fin d → (L →ₐ[k] PowerSeries L)}
    (hψ0 : ∀ i f, constantCoeff (ψ i f) = f)
    (hfac : ∀ f e, MvPowerSeries.coeff e (φ f) = nestCoeff ψ e f) {hom : L → Prop}
    (hpom : hom p) (hom_pow : ∀ f (n : ℕ), hom f → hom (f ^ n))
    (hgen : ∀ I : Ideal R0.toSubring,
      (∀ θ ∈ P, ∀ f ∈ I, ∀ e, ∃ g ∈ I, (g : L) = coeff e (θ f)) →
      ∀ a ∈ I, hom a → ∃ F0 : Finset R0.toSubring, a ∈ F0 ∧ Ideal.span F0 = I ∧ ∀ f ∈ F0, hom f)
    {w : L → ℝ≥0} (hwR : ∀ f ∈ R0.toSubring, w f ≤ 1) (hwm : ∀ f ∈ maxSet R0, w f < 1)
    {O : Subring L} (hRO : R0.toSubring ≤ O) (hOint : ∀ f : L, IsIntegral O f → f ∈ O)
    (hwmul : ∀ f ∈ O, ∀ g ∈ O, w (f * g) = w f * w g)
    (hwadd : ∀ f ∈ O, ∀ g ∈ O, w (f + g) ≤ max (w f) (w g))
    (hwdiv : ∀ a ∈ O, ∀ c ∈ O, 0 < w c → w a ≤ w c → a / c ∈ O) (hwp : 0 < w p)
    (hnorm : ∀ f ∈ R0.toSubring, v.val f = ⨆ e, w (MvPowerSeries.coeff e (φ f)))
    (hden : HasMonomialDenominators v C (R0.toSubring : Set L))
    (hCP : ∀ θ ∈ P, ∀ f ∈ chartRing v C, ∀ e, coeff e (θ f) ∈ chartRing v C)
    (hψC : ∀ i, ∀ f ∈ chartRing v C, ∀ n, coeff n (ψ i f) ∈ chartRing v C)
    (hpx : p / ∏ i, C.z i ∈ chartRing v C) :
    ∃ b ∈ R0.toSubring, IsMonomial v C b ∧
      (∃ G : Finset L, Algebra.adjoin k (G : Set L) = C.model ∧ ∀ g ∈ G, g * b ∈ R0.toSubring) ∧
      ∃ (F0 : Finset R0.toSubring) (j : R0.toSubring) (z : LocalSubring L),
        Ideal.span (F0 : Set R0.toSubring) = hC.chartIdeal hden.1 b ∧
        (∃ N : ℕ, ∃ f ∈ F0, (f : L) = p ^ N) ∧ (∀ f ∈ F0, hom (f : L)) ∧
        (∀ θ ∈ P, ∀ f ∈ Ideal.span (F0 : Set R0.toSubring), ∀ e,
          ∃ g ∈ Ideal.span (F0 : Set R0.toSubring), (g : L) = coeff e (θ f)) ∧
        (∀ f ∈ Ideal.span (F0 : Set R0.toSubring), ∀ e,
          ∃ g ∈ Ideal.span (F0 : Set R0.toSubring), (g : L) = MvPowerSeries.coeff e (φ f)) ∧
        j ∈ F0 ∧ (∀ t ∈ F0, w t ≤ w j) ∧ 0 < w j ∧ (j : L) / b ∈ chartRing v C ∧
        b / j ∈ chartRing v C ∧ v.val (j : L) = w j ∧
        IsLocalRingOfNormalizedBlowup R0 F0 j z ∧ (∀ f ∈ z.toSubring, w f ≤ 1) ∧
        (∀ f ∈ maxSet z, w f < 1) ∧ z.toSubring ≤ O ∧
        ∀ f ∈ z.toSubring, ∃ n ∈ normalizedBlowupChartRing R0.toSubring F0 j,
          ∃ u ∈ normalizedBlowupChartRing R0.toSubring F0 j, w u = 1 ∧ f * u = n := by
  classical
  obtain ⟨b, hbR, hbm, G, hG, hGb⟩ := hC.exists_commonDenominator hden
  -- Step 2: the flows of `P`, the axis flows and `φ` keep the canonical ideal.
  have hPI : ∀ θ ∈ P, ∀ f ∈ hC.chartIdeal hden.1 b, ∀ e,
      ∃ g ∈ hC.chartIdeal hden.1 b, (g : L) = coeff e (θ f) := fun θ hθ f hf e => by
    obtain ⟨U, hU, -, hθp⟩ := hPp θ hθ
    exact hC.coeff_mem_chartIdeal (hP0 θ hθ) (hCP θ hθ) hp0 ⟨U, fun n => hden.1 (hU n), hθp⟩ hpx
      (hPR θ hθ) hbm hf e
  have hψI : ∀ i, ∀ f ∈ hC.chartIdeal hden.1 b, ∀ n,
      ∃ g ∈ hC.chartIdeal hden.1 b, (g : L) = coeff n (ψ i f) := fun i f hf n => by
    obtain ⟨hψR, U, hU, -, hψp⟩ := preserves_and_eq_C_mul_of_nestCoeff hψ0 hfac hφR hφp i
    exact hC.coeff_mem_chartIdeal (θ := (ψ i : L →+* PowerSeries L)) (hψ0 i) (hψC i) hp0
      ⟨U, fun n => hden.1 (hU n), hψp⟩ hpx hψR hbm hf n
  have hφI : ∀ f ∈ hC.chartIdeal hden.1 b, ∀ e,
      ∃ g ∈ hC.chartIdeal hden.1 b, (g : L) = MvPowerSeries.coeff e (φ f) := fun f hf e => by
    rw [hfac]
    refine nestCoeff_mem (S := {x | ∃ g ∈ hC.chartIdeal hden.1 b, (g : L) = x}) ?_ e ⟨f, hf, rfl⟩
    rintro i _ ⟨g, hg, rfl⟩ n
    exact hψI i g hg n
  have hφ0 : ∀ f, MvPowerSeries.constantCoeff (φ f) = f := fun f => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hfac, nestCoeff_zero hψ0]
  -- Semi-invariant generators, with a power of `p` among them.
  obtain ⟨N, hN⟩ := hC.exists_pow_mem_chartIdeal (hR0 := hden.1) hbm hp hpx
  obtain ⟨F0, hpF, hspan, hFom⟩ := hgen _ hPI _ hN (hom_pow p N hpom)
  have hw0 := eq_zero_of_mul hwmul (hwm 0 (zero_mem_maxSet R0))
  have hwpow : ∀ n : ℕ, 0 < w (p ^ n) := by
    intro n
    induction n with
    | zero =>
      have h := hwmul p (hRO hp) 1 O.one_mem
      rw [mul_one] at h
      rw [pow_zero, (mul_eq_left₀ hwp.ne').1 h.symm]
      exact one_pos
    | succ n ih =>
      rw [pow_succ, hwmul _ (O.pow_mem (hRO hp) n) _ (hRO hp)]
      exact mul_pos ih hwp
  -- Step 3: the denominator `j`. Step 4: the centre `z`.
  obtain ⟨j, hjF, hjmax, hwj, hjb, hbj, hvj⟩ := hC.exists_chartDenominator hden.1 hbR hbm hspan
    hRO hwmul hwadd hwR hφ0 (fun f hf hfb e => by
      obtain ⟨g, hg, hgf⟩ := hφI ⟨f, hf⟩ hfb e
      have hgf' : (g : L) = MvPowerSeries.coeff e (φ f) := hgf
      rw [← hgf']
      exact ⟨g.2, hg⟩) hnorm (R0.toSubring.pow_mem hp N) hN (hwpow N)
  have hj0 : (j : L) ≠ 0 := fun h => hwj.ne' (by rw [h, hw0])
  obtain ⟨z, hz, hzw, hzm, hzs⟩ :=
    exists_centre_of_normalizedBlowup hRO hOint hwmul hwadd hwR hwm hwdiv hjF hj0 hwj hjmax
  refine ⟨b, hbR, hbm, ⟨G, hG, hGb⟩, F0, j, z, hspan, ⟨N, _, hpF, rfl⟩, hFom, ?_, ?_, hjF, hjmax,
    hwj, hjb, hbj, hvj, hz, hzw, hzm, ?_, hzs⟩
  · rw [hspan]; exact hPI
  · rw [hspan]; exact hφI
  · intro f hf
    obtain ⟨n, hn, u, hu, hwu, hfu⟩ := hzs f hf
    have hs := fun x (hx : x ∈ normalizedBlowupChartRing R0.toSubring F0 j) =>
      mem_and_le_one_of_mem_normalizedBlowup hRO hwmul hwadd hwR hwdiv hj0 hwj hjmax hOint hx
    have hu0 : u ≠ 0 := fun h => by rw [h, hw0] at hwu; exact zero_ne_one hwu
    rw [show f = n / u by rw [← hfu, mul_div_cancel_right₀ _ hu0]]
    exact hwdiv n (hs n hn).1 u (hs u hu).1 (by rw [hwu]; exact one_pos)
      (by rw [hwu]; exact (hs n hn).2)

end IsRegularLocalChart

end Singularity.Charts.ValuedField
