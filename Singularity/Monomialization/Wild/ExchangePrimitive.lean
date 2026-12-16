/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ExchangePoint

/-!
# The primitive element of the exchange point

The second claim after Statement 16.6.4 of Volume 10 of the handbook, without thickness (item W8 of the plan on issue #1433), the field part. `Wild/ExchangePoint.lean` gives the exchange point `u = (w_0, θ_0)`: a zero of a square system with coefficients in `F = k(z_j : j ≠ i)(T)`, separable over `F`, the only zero at distance less than `ω`, and with the branch inequality `|θ' - θ_0| ≤ |w' - w_0|` at the zeros of the first equation within distance `1`. Here we show that a separating polynomial `q_0` over `k` (item W3) gives a primitive element `c' = q_0(w_0, θ_0)`:

* `F(c') = F(w_0, θ_0)`;
* `c'` is separable over `F`, so it is a simple zero of its minimal polynomial over `F`;
* every other zero `r ∈ Ω` of the minimal polynomial has `|r - c'| ≥ ω`.

The argument: since `Ω` is algebraically closed, the `F`-embeddings `φ` of `K = F(w_0, θ_0)` into `Ω` send `u` to zeros `φ(u)` of the system. The conjugate points other than `u` form a finite set, at distance at least `ω` from `u` and with the branch inequality, so item W3 gives `q_0` over `k` with `|q_0(φ(u)) - q_0(u)| ≥ ω` for each of them. Then `φ(c') = q_0(φ(u))` differs from `c'` unless `φ` is the inclusion, which makes `c'` primitive (the primitive element theorem in the form `Field.primitive_element_iff_algHom_eq_of_eval`), and each zero of the minimal polynomial of `c'` is `φ(c')` for some `φ`.

## Main results

* `exists_primitive_of_isolated`: the primitive element for an isolated separable zero of a system of polynomials over a subfield `F`, with the branch inequality.
* `exists_exchangePrimitive`: the same for the exchange system `G = 0`, `P = t Q`.
* `IsRegularLocalChart.exists_exchangeField`: **the exchange point with its primitive element**, the conclusions of `IsRegularLocalChart.exists_exchangePoint` together with `c' = q_0(w_0, θ_0)`.

## Choices

`Ω = κ((t^ℝ))` is algebraically closed by Proposition 14.1.1(a); this is the hypothesis `IsAlgClosed (HahnSeries ℝ κ)`, an instance for algebraically closed `κ`. The radius of isolation of `c'` is the radius `ω` of isolation of the exchange point, which is `ρ_i` of the plan. The fields are intermediate fields of `Ω` over `F = insideExchangedField C T i`, so `l' = F(w_0, θ_0)` of item W9 is `IntermediateField.adjoin F {w₀, θ₀}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

open scoped IntermediateField

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The primitive element of an isolated zero.** Let `F` be a subfield of `Ω`, `E` a finite
family of polynomials over `F` in two variables and `u` a common zero with `|u| ≤ 1` and separable
coordinates. Suppose every other common zero is at distance at least `ρ` from `u`, with
`0 < ρ ≤ 1`, and every common zero `v` with `|v - u| < 1` has `|v_1 - u_1| ≤ |v_0 - u_0|`. Then
some `q` over `k` gives `c = q(u)` with `F(c) = F(u_0, u_1)`, `c` separable over `F`, `|c| ≤ 1`
and every other zero of the minimal polynomial of `c` over `F` at distance at least `ρ` from
`c`. -/
theorem exists_primitive_of_isolated [IsAlgClosed (HahnSeries ℝ κ)]
    (F : IntermediateField k (HahnSeries ℝ κ)) {n : ℕ} (E : Fin n → MvPolynomial (Fin 2) F)
    {u : Fin 2 → HahnSeries ℝ κ} (hu : vecAbs u ≤ 1) (hE : ∀ r, aeval u (E r) = 0)
    (hs0 : IsSeparable F (u 0)) (hs1 : IsSeparable F (u 1)) {ρ : ℝ≥0} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1)
    (hiso : ∀ v : Fin 2 → HahnSeries ℝ κ, (∀ r, aeval v (E r) = 0) → v ≠ u →
      ρ ≤ vecAbs (v - u))
    (hbr : ∀ v : Fin 2 → HahnSeries ℝ κ, (∀ r, aeval v (E r) = 0) → vecAbs (v - u) < 1 →
      absVal (v 1 - u 1) ≤ absVal (v 0 - u 0)) :
    ∃ q : MvPolynomial (Fin 2) k,
      IntermediateField.adjoin F {aeval u q} = IntermediateField.adjoin F {u 0, u 1} ∧
      IsSeparable F (aeval u q) ∧ absVal (aeval u q) ≤ 1 ∧
      ∀ r ∈ (minpoly F (aeval u q)).aroots (HahnSeries ℝ κ), r ≠ aeval u q →
        ρ ≤ absVal (r - aeval u q) := by
  classical
  let K : IntermediateField F (HahnSeries ℝ κ) := IntermediateField.adjoin F {u 0, u 1}
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin_pair hs0.isIntegral hs1.isIntegral
  have : Algebra.IsSeparable F K :=
    IntermediateField.isSeparable_adjoin_pair_of_isSeparable F _ hs0 hs1
  have hmem : ∀ r, u r ∈ K := fun r => by
    fin_cases r
    · exact IntermediateField.subset_adjoin F _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
  let ub : Fin 2 → K := fun r => ⟨u r, hmem r⟩
  -- the conjugate points `φ(u)`
  let conj : (K →ₐ[F] HahnSeries ℝ κ) → Fin 2 → HahnSeries ℝ κ := fun φ r => φ (ub r)
  have hconj : ∀ (φ : K →ₐ[F] HahnSeries ℝ κ) (p : MvPolynomial (Fin 2) F),
      aeval (conj φ) p = φ (aeval ub p) := fun φ p => (MvPolynomial.comp_aeval_apply ub φ p).symm
  have hval : ∀ p : MvPolynomial (Fin 2) F, ((aeval ub p : K) : HahnSeries ℝ κ) = aeval u p :=
    fun p => (hconj K.val p).symm
  have hzero : ∀ (φ : K →ₐ[F] HahnSeries ℝ κ) r, aeval (conj φ) (E r) = 0 := by
    intro φ r
    have h : aeval ub (E r) = 0 := by
      apply Subtype.ext
      rw [hval]
      exact hE r
    rw [hconj, h, map_zero]
  have hext : ∀ φ : K →ₐ[F] HahnSeries ℝ κ, conj φ = u → φ = K.val := by
    intro φ h
    refine IntermediateField.adjoin_algHom_ext F fun x hx => ?_
    rcases hx with rfl | rfl
    · exact congrFun h 0
    · exact congrFun h 1
  -- the separating polynomial
  let S : Finset (Fin 2 → HahnSeries ℝ κ) := (Finset.univ.image conj).filter (· ≠ u)
  have hS : ∀ P ∈ S, ρ ≤ vecAbs (P - u) := by
    intro P hP
    obtain ⟨hP, hne⟩ := Finset.mem_filter.1 hP
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hP
    exact hiso _ (hzero φ) hne
  have hnear : ∀ P ∈ S, vecAbs (P - u) < 1 → absVal (P 1 - u 1) ≤ absVal (P 0 - u 0) := by
    intro P hP
    obtain ⟨hP, -⟩ := Finset.mem_filter.1 hP
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hP
    exact hbr _ (hzero φ)
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (Fin 2) k,
      ∀ P ∈ S, ρ ≤ absVal (aeval P q - aeval u q) := by
    rcases finite_or_infinite k with hk | hk
    · exact exists_separatingPoly_of_finite u hu hρ0 hρ1 S hS hnear
    · exact exists_separatingPoly_of_infinite u S hS
  -- `c = q(u)` and its copy `cb` in `K`
  let qF : MvPolynomial (Fin 2) F := map (algebraMap k F) q
  have hqF : ∀ v : Fin 2 → HahnSeries ℝ κ, aeval v qF = aeval v q :=
    fun v => aeval_map_algebraMap F v q
  let cb : K := aeval ub qF
  have hcb : (cb : HahnSeries ℝ κ) = aeval u q := (hval qF).trans (hqF u)
  -- an embedding with `φ(c) = c` is the inclusion; otherwise `|φ(c) - c| ≥ ρ`
  have hfar : ∀ φ : K →ₐ[F] HahnSeries ℝ κ, φ ≠ K.val →
      ρ ≤ absVal (φ cb - aeval u q) := by
    intro φ hφ
    have hP : conj φ ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hφ (hext φ h)⟩
    have h := hq _ hP
    rwa [← hqF, hconj] at h
  have hinj : ∀ φ : K →ₐ[F] HahnSeries ℝ κ, φ cb = aeval u q → φ = K.val := by
    intro φ h
    by_contra hφ
    have h' := hfar φ hφ
    rw [h, sub_self, map_zero] at h'
    exact absurd h' (not_le.2 hρ0)
  have hA : ∀ x : K, ((minpoly F x).map (algebraMap F (HahnSeries ℝ κ))).Splits :=
    fun _ => IsAlgClosed.splits _
  have hprim : F⟮cb⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval F
    (HahnSeries ℝ κ) hA cb K.val).2 fun ψ hψ => (hinj ψ (hψ.symm.trans hcb)).symm
  have hcK : aeval u q ∈ K := hcb ▸ cb.2
  have hKc : F⟮aeval u q⟯ = K := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2 hcK) fun x hx => ?_
    have h1 : (⟨x, hx⟩ : K) ∈ F⟮cb⟯ := by
      rw [hprim]
      exact IntermediateField.mem_top
    have h2 : x ∈ (F⟮cb⟯).map K.val := (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val, hcb] at h2
  have hsep : IsSeparable F (aeval u q) :=
    IntermediateField.isSeparable_of_mem_isSeparable F _ hcK
  refine ⟨q, hKc, hsep, absVal_aeval_le_one_of_vecAbs hu q, fun r hr hrc => ?_⟩
  -- a zero `r` of the minimal polynomial is `ψ(c)` for an embedding `ψ` of `K`
  let φ0 := (IntermediateField.algHomAdjoinIntegralEquiv F hsep.isIntegral).symm ⟨r, hr⟩
  have hφ0 : φ0 (IntermediateField.AdjoinSimple.gen F (aeval u q)) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hsep.isIntegral ⟨r, hr⟩
  let ψ : K →ₐ[F] HahnSeries ℝ κ := φ0.comp (IntermediateField.inclusion hKc.ge)
  have hψ : ψ cb = r := by
    rw [← hφ0]
    exact congrArg φ0 (Subtype.ext hcb)
  have hψK : ψ ≠ K.val := fun h => hrc (by rw [← hψ, h, IntermediateField.coe_val, hcb])
  rw [← hψ]
  exact hfar ψ hψK

/-- **The primitive element of the exchange point.** For a zero `(w_0, θ_0)` of the exchange
system `G = 0`, `P = t Q` with `|w_0|, |θ_0| ≤ 1`, separable over a subfield `F` containing `t`
and the `x_j` for `j ≠ i`, isolated at radius `ρ` with `0 < ρ ≤ 1` and with the branch
inequality, some `q` over `k` gives `c' = q(w_0, θ_0)` with `F(c') = F(w_0, θ_0)`, `c'` separable
over `F`, `|c'| ≤ 1`, and every other zero of the minimal polynomial of `c'` over `F` at distance
at least `ρ` from `c'`. -/
theorem exists_exchangePrimitive [IsAlgClosed (HahnSeries ℝ κ)] {ι : Type*} [DecidableEq ι]
    {x : Option ι → HahnSeries ℝ κ} (i : ι) {t : HahnSeries ℝ κ}
    {G P Q : MvPolynomial (Option ι) k} (F : IntermediateField k (HahnSeries ℝ κ))
    (htF : t ∈ F) (hxF : ∀ j, j ≠ i → x (some j) ∈ F) {w₀ θ₀ : HahnSeries ℝ κ}
    (hw₀ : absVal w₀ ≤ 1) (hθ₀ : absVal θ₀ ≤ 1)
    (h0 : aeval (exchangePt i x ![w₀, θ₀]) G = 0)
    (h1 : aeval (exchangePt i x ![w₀, θ₀]) P = t * aeval (exchangePt i x ![w₀, θ₀]) Q)
    {ρ : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hiso : ∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i x v) G = 0 →
      aeval (exchangePt i x v) P = t * aeval (exchangePt i x v) Q → v ≠ ![w₀, θ₀] →
        ρ ≤ vecAbs (v - ![w₀, θ₀]))
    (hbr : ∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i x v) G = 0 →
      vecAbs (v - ![w₀, θ₀]) < 1 → absVal (v 1 - θ₀) ≤ absVal (v 0 - w₀))
    (hs0 : IsSeparable F w₀) (hs1 : IsSeparable F θ₀) :
    ∃ q : MvPolynomial (Fin 2) k,
      IntermediateField.adjoin F {aeval ![w₀, θ₀] q} = IntermediateField.adjoin F {w₀, θ₀} ∧
      IsSeparable F (aeval ![w₀, θ₀] q) ∧ absVal (aeval ![w₀, θ₀] q) ≤ 1 ∧
      ∀ r ∈ (minpoly F (aeval ![w₀, θ₀] q)).aroots (HahnSeries ℝ κ), r ≠ aeval ![w₀, θ₀] q →
        ρ ≤ absVal (r - aeval ![w₀, θ₀] q) := by
  let cF : ι → F := fun j => if h : j = i then 0 else ⟨x (some j), hxF j h⟩
  have heF : ∀ r, algebraMap F (HahnSeries ℝ κ) (algebraMap k F r) =
      algebraMap k (HahnSeries ℝ κ) r := fun r => (IsScalarTower.algebraMap_apply k F _ r).symm
  have hcF : ∀ j, j ≠ i → algebraMap F (HahnSeries ℝ κ) (cF j) = x (some j) := by
    intro j hj
    simp [cF, hj]
  have htF' : algebraMap F (HahnSeries ℝ κ) ⟨t, htF⟩ = t := rfl
  have hE : ∀ v : Fin 2 → HahnSeries ℝ κ,
      (∀ r, aeval v (exchangeSystem i (algebraMap k F) cF ⟨t, htF⟩ G P Q r) = 0) ↔
        aeval (exchangePt i x v) G = 0 ∧
          aeval (exchangePt i x v) P = t * aeval (exchangePt i x v) Q := by
    intro v
    simp only [aeval_def]
    rw [Fin.forall_fin_two, eval₂_exchangeSystem_zero _ heF hcF,
      eval₂_exchangeSystem_one _ heF hcF, htF', sub_eq_zero]
    simp only [aeval_def]
  have hu : vecAbs ![w₀, θ₀] ≤ 1 := vecAbs_le_iff.2 fun r => by
    fin_cases r
    exacts [hw₀, hθ₀]
  exact exists_primitive_of_isolated F (exchangeSystem i (algebraMap k F) cF ⟨t, htF⟩ G P Q) hu
    ((hE _).2 ⟨h0, h1⟩) hs0 hs1 hρ0 hρ1 (fun v hv hne => hiso v ((hE v).1 hv).1 ((hE v).1 hv).2 hne)
    (fun v hv => hbr v ((hE v).1 hv).1)

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **The exchange point with its primitive element.** The conclusions of
`IsRegularLocalChart.exists_exchangePoint` for a regular local chart, `a ∈ R`, an index `i` with
`|d_i(a)| ≥ ω`, `|T| ≤ 1` and `σ = |T^q - a| < ω^2`, together with a polynomial `q_0` over `k`
such that `c' = q_0(w_0, θ_0)` has `F(c') = F(w_0, θ_0)` for `F = k(z_j : j ≠ i)(T)`, is
separable over `F`, has `|c'| ≤ 1`, and every other zero of its minimal polynomial over `F` is at
distance at least `ω` from `c'`. -/
theorem IsRegularLocalChart.exists_exchangeField [IsAlgClosed (HahnSeries ℝ κ)]
    [DecidableEq C.Idx] (hC : IsRegularLocalChart L C) {a : L}
    (ha : (a : HahnSeries ℝ κ) ∈ C.ring) (i : C.Idx) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    {T : HahnSeries ℝ κ} (hT : absVal T ≤ 1) (q : ℕ)
    (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2) :
    ∃ θ ∈ C.ring, ∃ G P Q : MvPolynomial (Option C.Idx) k,
      aeval (etalePoint C θ) G = 0 ∧ absVal (aeval (etalePoint C θ) (pderiv none G)) = 1 ∧
      absVal (aeval (etalePoint C θ) Q) = 1 ∧
      aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q ∧
      (∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring) ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
        (g.map (aeval C.coord).toRingHom).Monic) ∧
      ∃ w₀ θ₀ : HahnSeries ℝ κ,
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0 ∧
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
          T ^ q * aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q ∧
        absVal (aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1 ∧
        ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ)) ∧
        absVal (w₀ - C.coord i) < ω ∧ absVal (θ₀ - θ) < ω ∧
        (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i (etalePoint C θ) v) G = 0 →
          aeval (exchangePt i (etalePoint C θ) v) P =
            T ^ q * aeval (exchangePt i (etalePoint C θ) v) Q →
          v ≠ ![w₀, θ₀] → ω ≤ vecAbs (v - ![w₀, θ₀])) ∧
        (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i (etalePoint C θ) v) G = 0 →
          vecAbs (v - ![w₀, θ₀]) < 1 → absVal (v 1 - θ₀) ≤ absVal (v 0 - w₀)) ∧
        IsSeparable (insideExchangedField C T i) w₀ ∧
        IsSeparable (insideExchangedField C T i) θ₀ ∧
        ∃ q₀ : MvPolynomial (Fin 2) k,
          IntermediateField.adjoin (insideExchangedField C T i) {aeval ![w₀, θ₀] q₀} =
            IntermediateField.adjoin (insideExchangedField C T i) {w₀, θ₀} ∧
          IsSeparable (insideExchangedField C T i) (aeval ![w₀, θ₀] q₀) ∧
          absVal (aeval ![w₀, θ₀] q₀) ≤ 1 ∧
          ∀ r ∈ (minpoly (insideExchangedField C T i) (aeval ![w₀, θ₀] q₀)).aroots
              (HahnSeries ℝ κ), r ≠ aeval ![w₀, θ₀] q₀ →
            ω ≤ absVal (r - aeval ![w₀, θ₀] q₀) := by
  obtain ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, hg, w₀, θ₀, h0, h1, hQ1, hb, hw, hθw,
    hiso, hbr, hs0, hs1⟩ := IsRegularLocalChart.exists_exchangePoint hC ha i hω hT q hσ
  have hω0 : 0 < ω := by
    rw [pos_iff_ne_zero]
    rintro rfl
    exact absurd hσ (by simp)
  have hω1 : ω ≤ 1 := hω.trans ((IsRegularLocalChart.absVal_logDual_le_partialCoord hC i a).trans
    (hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i ha)))
  have hle : ∀ {y z : HahnSeries ℝ κ}, absVal (y - z) < ω → absVal z ≤ 1 → absVal y ≤ 1 := by
    intro y z hyz hz
    have h := Valuation.map_add absVal (y - z) z
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hyz.le.trans hω1) hz)
  have hw1 : absVal w₀ ≤ 1 :=
    hle hw (hC.model.absVal_le_one (IsRegularLocalChart.coord_mem hC i))
  have hθ1 : absVal θ₀ ≤ 1 := hle hθw (hC.model.absVal_le_one hθ)
  obtain ⟨q₀, hq₀⟩ := exists_exchangePrimitive i (insideExchangedField C T i)
    (pow_mem (mem_insideExchangedField_self i) q) (fun j hj => coord_mem_insideExchangedField hj)
    hw1 hθ1 h0 h1 hω0 hω1 hiso hbr hs0 hs1
  exact ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, hg, w₀, θ₀, h0, h1, hQ1, hb, hw, hθw, hiso,
    hbr, hs0, hs1, q₀, hq₀⟩

end Singularity.Monomialization
