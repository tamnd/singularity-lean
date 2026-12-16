/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.TaylorCoeff
import Singularity.Control.Step

/-!
# Taylor coefficient ideals and boundary factors

Let `τ : R → R[[x]]` be a ring map and let `r` be an element with `τ(r) = r W` for a unit `W` of `R[[x]]`. Then multiplying an ideal by `r` commutes with taking Taylor coefficients: `Tc(r J) = r Tc(J)`. The coefficients of `τ(r f) = r W τ(f)` are `r` times coefficients of `W τ(f)`, which lie in `Tc(J)`; conversely `r` times a coefficient of `τ(f)` is a coefficient of `W⁻¹ τ(r f)`.

For a log Taylor map of a log chart, every monomial `e^a` has this form, since `τ(e^a) = e^a ∏ (1 + Xᵢ)^(aᵢ)`, and so does every unit. By Lemma 9.1.8 of Volume 10 of the handbook, every boundary section is a unit times a monomial, so `Tc(r J) = r Tc(J)` for every boundary section `r`. This is the step of the extension lemma for round frames (item PC.9c of Statement P) where a principal boundary factor is removed from an ideal without changing control.

The boundary hypothesis is needed: over `k[x]` localized at `x`, with the log chart of rank `0` and parameter `x`, the element `x²` has `τ(x²) = x² + 2 x Y + Y²`, so `Tc(x²) = R` while `x² Tc(R) = (x²)`.

As a consequence, control is unchanged by a boundary factor: if at every point over `w` the inverse image of `K` is `r` times that of `J` for a boundary section `r`, then a model controls `J` at `w` exactly when it controls `K` (`controls_iff_of_pullbackIdealAt_eq_span_mul`). Both sides of the inequality `|Tc(J)| ≤ |J|` are multiplied by `|r| > 0`.

The file also proves that a factor of a nonzero principal ideal of a local domain is principal.

## Main results

* `taylorCoeffIdeal_span_mul_of_map_eq`: `Tc(r J) = r Tc(J)` when `τ(r) = r W` with `W` a unit.
* `IsLogTaylorMap.exists_map_mono_eq`: `τ(e^a) = e^a W` with `W` a unit.
* `IsLogTaylorMap.taylorCoeffIdeal_span_mul_of_le_radical`: `Tc(r J) = r Tc(J)` for a boundary section `r`.
* `controls_iff_of_pullbackIdealAt_eq_span_mul`: control is unchanged by a boundary factor.
* `exists_eq_span_singleton_of_mul_eq_span`: a factor of a nonzero principal ideal of a local domain is principal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry MvPowerSeries IsLocalRing

universe u

namespace Singularity

section TaylorMap

variable {R : Type*} [CommRing R] {σ : Type*} {τ : R →+* MvPowerSeries σ R}

/-- A coefficient of `g τ(f)` with `f ∈ J` lies in `Tc(J)`. -/
theorem coeff_mul_map_mem_taylorCoeffIdeal (g : MvPowerSeries σ R) {J : Ideal R} {f : R}
    (hf : f ∈ J) (n : σ →₀ ℕ) : coeff n (g * τ f) ∈ taylorCoeffIdeal τ J := by
  classical
  rw [coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, p.2, rfl⟩)

/-- A unit `v` has `τ(v) = v W` with `W` a unit. -/
theorem exists_map_eq_C_mul_of_isUnit {v : R} (hv : IsUnit v) :
    ∃ W : MvPowerSeries σ R, IsUnit W ∧ τ v = C v * W := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨C (↑u⁻¹ : R) * τ u, ((Units.isUnit u⁻¹).map C).mul ((Units.isUnit u).map τ), ?_⟩
  rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- **Lemma CM**: if `τ(r) = r W` with `W` a unit, then `Tc(r J) = r Tc(J)` for every ideal `J`. -/
theorem taylorCoeffIdeal_span_mul_of_map_eq {r : R} {W : MvPowerSeries σ R} (hW : IsUnit W)
    (hr : τ r = C r * W) (J : Ideal R) :
    taylorCoeffIdeal τ (Ideal.span {r} * J) = Ideal.span {r} * taylorCoeffIdeal τ J := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_singleton_mul_le_iff.2 fun z hz => ?_)
  · rintro _ ⟨g, hg, n, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Ideal.mem_span_singleton_mul.1 hg
    rw [map_mul, hr, mul_assoc, coeff_C_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r)
      (coeff_mul_map_mem_taylorCoeffIdeal W hf n)
  · obtain ⟨V, hV⟩ := hW.exists_left_inv
    unfold taylorCoeffIdeal at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, n, rfl⟩ := hx
      have e : V * τ (r * f) = C r * τ f := by
        rw [map_mul, hr]
        calc V * (C r * W * τ f) = C r * (V * W) * τ f := by ring
          _ = C r * τ f := by rw [hV, mul_one]
      have h := coeff_mul_map_mem_taylorCoeffIdeal (τ := τ) V
        (Ideal.mem_span_singleton_mul.2 ⟨f, hf, rfl⟩ : r * f ∈ Ideal.span {r} * J) n
      rwa [e, coeff_C_mul] at h
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx

/-- If `τ(r) = r W` and `τ(r') = r' W'` with `W` and `W'` units, then `τ(r r') = r r' W W'`. -/
theorem map_mul_eq_C_mul {r r' : R} {W W' : MvPowerSeries σ R} (hr : τ r = C r * W)
    (hr' : τ r' = C r' * W') : τ (r * r') = C (r * r') * (W * W') := by
  rw [map_mul, hr, hr', map_mul]
  ring

end TaylorMap

section LogTaylorMap

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} {C : LogChart R P} {s : ℕ}
  {b : Fin s → R} {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R}

/-- For a log Taylor map, `τ(e^a) = e^a W` with `W` a unit: `W = ∏ (1 + Xᵢ)^(aᵢ)`. -/
theorem IsLogTaylorMap.exists_map_mono_eq (hτ : IsLogTaylorMap C b τ) (a : C.monoid) :
    ∃ W, IsUnit W ∧ τ (C.mono a) = MvPowerSeries.C (C.mono a) * W := by
  have hu : ∀ n : Fin C.rank → ℕ, IsUnit (∏ i, (1 + X (Sum.inl i) :
      MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R) ^ n i) :=
    fun n => IsUnit.prod_univ_iff.2 fun i => (isUnit_iff_constantCoeff.2 (by simp)).pow _
  obtain ⟨U, hU⟩ := hu fun i => (-(a : Fin C.rank → ℤ) i).toNat
  refine ⟨(∏ i, (1 + X (Sum.inl i)) ^ ((a : Fin C.rank → ℤ) i).toNat) * ↑U⁻¹,
    (hu _).mul U⁻¹.isUnit, ?_⟩
  rw [← mul_assoc, ← hτ.map_mono a, ← hU, mul_assoc, Units.mul_inv, mul_one]

/-- `Tc(u e^a J) = u e^a Tc(J)` for a log Taylor map, a unit `u` and a monomial `e^a`. -/
theorem IsLogTaylorMap.taylorCoeffIdeal_span_unit_mul_mono (hτ : IsLogTaylorMap C b τ) (u : Rˣ)
    (a : C.monoid) (J : Ideal R) :
    taylorCoeffIdeal τ (Ideal.span {(u : R) * C.mono a} * J) =
      Ideal.span {(u : R) * C.mono a} * taylorCoeffIdeal τ J := by
  obtain ⟨W, hW, hWe⟩ := hτ.exists_map_mono_eq a
  obtain ⟨V, hV, hVe⟩ := exists_map_eq_C_mul_of_isUnit (τ := τ) u.isUnit
  exact taylorCoeffIdeal_span_mul_of_map_eq (hV.mul hW) (map_mul_eq_C_mul hVe hWe) J

variable [IsNoetherianRing R] {p : ℕ} [Fact p.Prime]

/-- **Lemma CM** for a boundary section, in prime characteristic `p`: if `P ⊆ √(r)`, then `Tc(r J) = r Tc(J)`. By Lemma 9.1.8, `r` is a unit times a monomial. -/
theorem IsLogTaylorMap.taylorCoeffIdeal_span_mul_of_le_radical (hp : (p : R) = 0)
    (hτ : IsLogTaylorMap C b τ) {r : R} (hr : P ≤ (Ideal.span {r}).radical) (J : Ideal R) :
    taylorCoeffIdeal τ (Ideal.span {r} * J) = Ideal.span {r} * taylorCoeffIdeal τ J := by
  obtain ⟨u, a, rfl⟩ := C.exists_eq_unit_mul_mono hp hr
  exact hτ.taylorCoeffIdeal_span_unit_mul_mono u a J

/-- `Tc(r) = (r)` for a boundary section `r`, in prime characteristic `p`. -/
theorem IsLogTaylorMap.taylorCoeffIdeal_span_of_le_radical (hp : (p : R) = 0)
    (hτ : IsLogTaylorMap C b τ) {r : R} (hr : P ≤ (Ideal.span {r}).radical) :
    taylorCoeffIdeal τ (Ideal.span {r}) = Ideal.span {r} := by
  have h := hτ.taylorCoeffIdeal_span_mul_of_le_radical hp hr ⊤
  rwa [Ideal.mul_top, taylorCoeffIdeal_top hτ.constantCoeff_eq, Ideal.mul_top] at h

end LogTaylorMap

/-- A factor of a nonzero principal ideal of a local domain is principal. If `I I₂ = (r)` with `r ≠ 0`, some product `a b` with `a ∈ I` and `b ∈ I₂` is `c r` with `c` a unit, since otherwise `(r) ⊆ r m`. Then `I = (a)`: for `x ∈ I`, `x b = d r` gives `x c r = a d r`, so `x = a d c⁻¹`. -/
theorem exists_eq_span_singleton_of_mul_eq_span {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] {I I₂ : Ideal R} {r : R} (hr : r ≠ 0) (h : I * I₂ = Ideal.span {r}) :
    ∃ g, I = Ideal.span {g} := by
  have hmem : ∀ {x y : R}, x ∈ I → y ∈ I₂ → x * y ∈ Ideal.span {r} := fun hx hy => by
    rw [← h]
    exact Ideal.mul_mem_mul hx hy
  obtain ⟨a, ha, b, hb, habm⟩ : ∃ a ∈ I, ∃ b ∈ I₂, a * b ∉ Ideal.span {r} * maximalIdeal R := by
    by_contra! H
    have hle : Ideal.span {r} ≤ Ideal.span {r} * maximalIdeal R :=
      h.symm.trans_le (Ideal.mul_le.2 H)
    obtain ⟨x, hx, hxr⟩ := Ideal.mem_span_singleton_mul.1 (hle (Ideal.mem_span_singleton_self r))
    have hx1 : x = 1 := mul_left_cancel₀ hr (by rw [hxr, mul_one])
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (hx1 ▸ hx))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hmem ha hb)
  have hcu : IsUnit c := by
    by_contra hcu
    refine habm (hc ▸ Ideal.mem_span_singleton_mul.2 ⟨c, ?_, mul_comm r c⟩)
    exact (mem_maximalIdeal c).2 (mem_nonunits_iff.2 hcu)
  refine ⟨a, le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ha)⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hmem hx hb)
  have hxc : x * c = a * d := mul_right_cancel₀ hr (by
    calc x * c * r = x * (c * r) := mul_assoc _ _ _
      _ = a * (d * r) := by rw [hc, hd]; ring
      _ = a * d * r := (mul_assoc _ _ _).symm)
  obtain ⟨u, rfl⟩ := hcu
  refine Ideal.mem_span_singleton'.2 ⟨d * ↑u⁻¹, ?_⟩
  calc d * ↑u⁻¹ * a = a * d * ↑u⁻¹ := by ring
    _ = x := by rw [← hxc, mul_assoc, Units.mul_inv, mul_one]

section Controls

variable {X Y : Scheme.{u}}

/-- At a point `w'` over a point `w` of the link, a boundary section `r` has positive value: some power of the boundary lies in `(r)`, and `|π|_w' = |π|_w = e⁻¹`. -/
theorem BethPoint.LiesOver.seminorm_pos_of_le_radical {f : Y ⟶ X} {π : X.IdealSheafData}
    {w : LinkPoint X π} {w' : BethPoint Y} (hw' : w'.LiesOver f w.toBethPoint)
    [IsNoetherianRing (Y.presheaf.stalk w'.centre)] {r : Y.presheaf.stalk w'.centre}
    (hr : pullbackIdealAt f π w'.centre ≤ (Ideal.span {r}).radical) : 0 < w'.seminorm r := by
  obtain ⟨n, hn⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg_radical hr (IsNoetherian.noetherian _)
  have h1 : w'.norm (pullbackIdealAt f π w'.centre) = Real.exp (-1) :=
    (hw'.norm_pullbackIdealAt π).trans w.idealNorm_boundary
  have h2 := seminormIdeal_mono w'.le_one hn
  simp only [BethPoint.norm] at h1
  rw [seminormIdeal_pow w'.le_one, h1, seminormIdeal_span_singleton w'.le_one] at h2
  exact (pow_pos (Real.exp_pos _) n).trans_le h2

/-- **Control is unchanged by a boundary factor.** Let `w` be a point of the link and `f : Y ⟶ X` a model with Noetherian local rings of characteristic `p`. Suppose that at the centre of every point `w'` of `Y` over `w`, the inverse image of `K` is `r` times that of `J`, for a boundary section `r`. Then `f` controls `J` at `w` if and only if it controls `K`. The witnesses are the same: by Lemma CM, `Tc(r J) = r Tc(J)`, so both sides of the inequality are multiplied by `|r|_w' > 0`. -/
theorem controls_iff_of_pullbackIdealAt_eq_span_mul {p : ℕ} [Fact p.Prime] {f : Y ⟶ X}
    {π J K : X.IdealSheafData} (w : LinkPoint X π) [IsLocallyNoetherian Y]
    (hp : ∀ y : Y, (p : Y.presheaf.stalk y) = 0)
    (hK : ∀ w' : BethPoint Y, w'.LiesOver f w.toBethPoint → ∃ r,
      pullbackIdealAt f π w'.centre ≤ (Ideal.span {r}).radical ∧
        pullbackIdealAt f K w'.centre = Ideal.span {r} * pullbackIdealAt f J w'.centre) :
    Controls p f π J w.toBethPoint ↔ Controls p f π K w.toBethPoint := by
  have key : ∀ w' : BethPoint Y, w'.LiesOver f w.toBethPoint →
      ∀ (C : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f π w'.centre)) (s : ℕ)
        (b : Fin s → Y.presheaf.stalk w'.centre) τ, IsLogTaylorMap C b τ →
      (w'.norm (taylorCoeffIdeal τ (pullbackIdealAt f J w'.centre)) ≤
          w'.norm (pullbackIdealAt f J w'.centre) ↔
        w'.norm (taylorCoeffIdeal τ (pullbackIdealAt f K w'.centre)) ≤
          w'.norm (pullbackIdealAt f K w'.centre)) := by
    intro w' hw' C s b τ hτ
    obtain ⟨r, hr, hKr⟩ := hK w' hw'
    have hpos := hw'.seminorm_pos_of_le_radical hr
    rw [hKr, hτ.taylorCoeffIdeal_span_mul_of_le_radical (hp _) hr]
    simp only [BethPoint.norm]
    rw [seminormIdeal_mul w'.le_one, seminormIdeal_mul w'.le_one,
      seminormIdeal_span_singleton w'.le_one]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h hpos.le, fun h => le_of_mul_le_mul_left h hpos⟩
  constructor
  · rintro ⟨w', hw', C, s, b, hb, τ, hτ, hle⟩
    exact ⟨w', hw', C, s, b, hb, τ, hτ, (key w' hw' C s b τ hτ).1 hle⟩
  · rintro ⟨w', hw', C, s, b, hb, τ, hτ, hle⟩
    exact ⟨w', hw', C, s, b, hb, τ, hτ, (key w' hw' C s b τ hτ).2 hle⟩

end Controls

end Singularity
