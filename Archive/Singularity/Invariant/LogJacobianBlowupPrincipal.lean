/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianBlowupLocal

/-!
# A principal log-Jacobian ideal stays principal under a point chart

Let `k` be a field, let `g ∈ k[x_i : i ∈ σ]`, and let `Δ` give the divisor
`E = V(∏_{i ∈ Δ} x_i)`. Let `π = pointChart j t` be the `x_j`-chart of the blowup of the origin,
followed by the translation `t`, and let `Δ' = blowupDivisor Δ j t` be the new divisor. Let `O` be
the local ring of `k[x]` at the origin (`OriginLocalRing σ k`).

This file proves Lemma A1 of research note 104 (Section 5), the persistence of `J = (1)`. The
residual ideal `J = Θ / gcd(Θ)` is `(1)` exactly when `Θ` is principal. So the statement is: if
`Θ(g) O = (h)`, then `Θ'(π(g)) O = (π(h) x_j^e)` with `e ∈ {0, 1}`
(`exists_map_logJacobian_pointChart_eq_span`). The lemma does not use the characteristic, and it
holds for each finite set `σ` of variables, not only for surfaces.

The proof. Write `Θ(g) = Θ_Δ + Θ_N`, with `Θ_Δ = (x_i ∂_i g : i ∈ Δ)` (`logJacobianBoundary`) and
`Θ_N = (∂_l g : l ∉ Δ)` (`logJacobianFree`). The chain rules of `LogJacobianBlowup.lean` give, in
`O`, the uniform formula

  `Θ'(π(g)) O = π(Θ_Δ) O + x_j π(Θ_N) O`

(`map_logJacobian_pointChart_eq_sup`). This is the chart computation of note 104 for all the
cases at once: for `Δ = {1, 2}` it is `(A + B, B) = (A, B)`, for `Δ = {1}` it is
`(A + x_1 (x_2 + λ) B, x_1 B) = (A, x_1 B)`, and for `Δ = ∅` it is `x_j (A, B)`. In the local ring
`O`, `Θ_Δ + Θ_N = (h)` gives `Θ_Δ = (h)`, or `Θ_N = (h)` and `Θ_Δ ⊆ h m`
(`eq_span_or_eq_span_and_le_mul_maximalIdeal`). The chart sends `m` into `(x_j)`. In the first
case `e = 0`, and in the second case `e = 1`.

The note writes `h' = (h ∘ π) s^e`, with `s = x_j` the exceptional parameter. Here `π(g)` is the
total transform. For the strict transform `g'` with `π(g) = x_j^p g'`, the ideals differ by the
factor `x_j^p` (`logJacobian_pointChart_eq`).

## Main definitions

* `logJacobianBoundary Δ g`: the ideal `(x_i ∂_i g : i ∈ Δ)`.
* `logJacobianFree Δ g`: the ideal `(∂_l g : l ∉ Δ)`.
* `originChartHom j t`: the local homomorphism `O → O` that `pointChart j t` induces.

## Main results

* `map_logJacobian_pointChart_eq_sup`: `Θ'(π(g)) O = π(Θ_Δ) O + x_j π(Θ_N) O`.
* `logJacobian_pointChart_empty`: for `Δ = ∅`, `Θ'(π(g)) = x_j π(Θ(g))` in `k[x]`.
* `logJacobian_pointChart_fin_two`: for two variables and `Δ = {0}`, in `k[x]`,
  `Θ'(π(g)) = (π(A) + x_0 (x_1 + t_1) π(B), x_0 π(B))` with `A = x_0 ∂_0 g` and `B = ∂_1 g`.
* `map_logJacobian_pointChart_eq_of_mem`, `map_logJacobian_pointChart_eq_of_notMem`: the two cases
  `e = 0` and `e = 1`.
* `exists_map_logJacobian_pointChart_eq_span`: Lemma A1 of research note 104.
* `map_logJacobian_pointChart_empty_eq_span`: for `Δ = ∅` the exponent is `e = 1`.

## References

* Research note 104, Section 5: Lemma A1.
* Volume 7, Section 3.2 of the handbook: Lemma 3.2.2 and Theorem 3.2.3.
-/

open MvPolynomial

namespace Singularity

section Parts

variable {σ k : Type*} [CommSemiring k]

/-- The boundary part `Θ_Δ(g) = (x_i ∂_i g : i ∈ Δ)` of the log-Jacobian ideal. -/
noncomputable def logJacobianBoundary (Δ : Finset σ) (g : MvPolynomial σ k) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun i => X i * pderiv i g) '' (Δ : Set σ))

/-- The free part `Θ_N(g) = (∂_l g : l ∉ Δ)` of the log-Jacobian ideal. -/
noncomputable def logJacobianFree (Δ : Finset σ) (g : MvPolynomial σ k) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun i => pderiv i g) '' (Δ : Set σ)ᶜ)

/-- `Θ(g) = Θ_Δ(g) + Θ_N(g)`. -/
theorem logJacobian_eq_sup (Δ : Finset σ) (g : MvPolynomial σ k) :
    logJacobian Δ g = logJacobianBoundary Δ g ⊔ logJacobianFree Δ g := by
  rw [logJacobian, logJacobianBoundary, logJacobianFree, Ideal.span_union]

end Parts

/-! ### The chart and the ideal of the origin -/

section Chart

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

/-- `π(f) - f(0)` is a multiple of `x_j`: the chart sends each variable to a multiple of `x_j`. -/
theorem pointChart_sub_C_constantCoeff_mem (j : σ) (t : σ → k) (f : MvPolynomial σ k) :
    pointChart j t f - C (constantCoeff f) ∈ Ideal.span {(X j : MvPolynomial σ k)} := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have hPQ : pointChart j t (P + Q) - C (constantCoeff (P + Q)) =
        (pointChart j t P - C (constantCoeff P)) + (pointChart j t Q - C (constantCoeff Q)) := by
      rw [map_add, map_add, map_add]
      ring
    rw [hPQ]
    exact Ideal.add_mem _ hP hQ
  | mul_X P l _ =>
    obtain ⟨c, hc⟩ := exists_pointChart_X_eq_X_mul j t l
    rw [map_mul, hc, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- The chart keeps the constant term. -/
theorem constantCoeff_pointChart (j : σ) (t : σ → k) (f : MvPolynomial σ k) :
    constantCoeff (pointChart j t f) = constantCoeff f := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (pointChart_sub_C_constantCoeff_mem j t f)
  have h := congrArg constantCoeff hc
  rw [map_sub, constantCoeff_C, map_mul, constantCoeff_X, zero_mul, sub_eq_zero] at h
  exact h

end Chart

section Local

variable {σ k : Type*} [Field k] [DecidableEq σ]

/-- The chart sends the maximal ideal of the origin into `(x_j)`. -/
theorem map_pointChart_originIdeal_le (j : σ) (t : σ → k) :
    Ideal.map (pointChart j t) (originIdeal σ k) ≤ Ideal.span {(X j : MvPolynomial σ k)} := by
  refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
  have h := pointChart_sub_C_constantCoeff_mem j t f
  rw [mem_originIdeal.mp hf, map_zero, sub_zero] at h
  exact h

/-- The maximal ideal of the origin is the inverse image of itself under the chart. -/
theorem originIdeal_eq_comap_pointChart (j : σ) (t : σ → k) :
    originIdeal σ k =
      (originIdeal σ k).comap (pointChart j t : MvPolynomial σ k →+* MvPolynomial σ k) := by
  ext f
  rw [Ideal.mem_comap, mem_originIdeal, mem_originIdeal]
  change _ ↔ constantCoeff (pointChart j t f) = 0
  rw [constantCoeff_pointChart]

/-- **The chart on the local ring of the origin**: the local homomorphism `O → O` that
`pointChart j t` induces. The origin of the chart lies over the origin. -/
noncomputable def originChartHom (j : σ) (t : σ → k) :
    OriginLocalRing σ k →+* OriginLocalRing σ k :=
  Localization.localRingHom (originIdeal σ k) (originIdeal σ k)
    (pointChart j t : MvPolynomial σ k →+* MvPolynomial σ k) (originIdeal_eq_comap_pointChart j t)

theorem originChartHom_algebraMap (j : σ) (t : σ → k) (f : MvPolynomial σ k) :
    originChartHom j t (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) f) =
      algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (pointChart j t f) :=
  Localization.localRingHom_to_map _ _ _ _ f

/-- The image under `originChartHom` of the extension of an ideal `I` is the extension of
`π(I)`. -/
theorem map_originChartHom_map (j : σ) (t : σ → k) (I : Ideal (MvPolynomial σ k)) :
    Ideal.map (originChartHom j t) (Ideal.map (algebraMap _ (OriginLocalRing σ k)) I) =
      Ideal.map (algebraMap _ (OriginLocalRing σ k)) (Ideal.map (pointChart j t) I) := by
  change _ = Ideal.map _ (Ideal.map (pointChart j t : MvPolynomial σ k →+* MvPolynomial σ k) I)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun f => originChartHom_algebraMap j t f

/-- `originChartHom` sends the maximal ideal of `O` into `(x_j) O`. -/
theorem map_originChartHom_maximalIdeal_le (j : σ) (t : σ → k) :
    Ideal.map (originChartHom j t) (IsLocalRing.maximalIdeal (OriginLocalRing σ k)) ≤
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X j)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (originIdeal σ k) (OriginLocalRing σ k),
    map_originChartHom_map, ← Set.image_singleton, ← Ideal.map_span]
  exact Ideal.map_mono (map_pointChart_originIdeal_le j t)

end Local

/-! ### The log-Jacobian ideal of the total transform -/

section Formula

variable {σ k : Type*} [CommRing k] [DecidableEq σ] [DecidableEq k] [Fintype σ]
  (Δ : Finset σ) (j : σ) (t : σ → k) (g : MvPolynomial σ k)

/-- `π(Θ_Δ(g)) + x_j π(Θ_N(g)) ⊆ Θ'(π(g))` in `k[x]`. -/
theorem sup_le_logJacobian_pointChart :
    Ideal.map (pointChart j t) (logJacobianBoundary Δ g) ⊔
        Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobianFree Δ g) ≤
      logJacobian (blowupDivisor Δ j t) (pointChart j t g) := by
  refine sup_le ?_ ?_
  · rw [logJacobianBoundary, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact pointChart_X_mul_pderiv_mem Δ j t g i
  · rw [logJacobianFree, Ideal.map_span, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, rfl, _, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
    exact X_mul_pointChart_pderiv_mem hl j t g

omit [DecidableEq k] [Fintype σ] in
/-- `π(Θ₀(g)) ⊆ π(Θ_Δ(g)) + x_j π(Θ_N(g))` in `k[x]`. -/
theorem map_pointChart_logJacobianTangent_le_sup :
    Ideal.map (pointChart j t) (logJacobianTangent Δ g) ≤
      Ideal.map (pointChart j t) (logJacobianBoundary Δ g) ⊔
        Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobianFree Δ g) := by
  rw [logJacobianTangent, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨s, (⟨i, hi, rfl⟩ | ⟨⟨m, l⟩, hl, rfl⟩), rfl⟩
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩))
  · obtain ⟨c, hc⟩ := exists_pointChart_X_eq_X_mul j t m
    refine Ideal.mem_sup_right ?_
    have hmem : X j * pointChart j t (pderiv l g) ∈
        Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobianFree Δ g) :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, hl, rfl⟩))
    have heq : (pointChart j t) (X m * pderiv l g) = c * (X j * pointChart j t (pderiv l g)) := by
      rw [map_mul, hc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hmem

/-- `u Θ'(π(g)) ⊆ π(Θ_Δ(g)) + x_j π(Θ_N(g))` in `k[x]`, with `u = blowupUnit Δ j t`. -/
theorem span_mul_logJacobian_pointChart_le_sup :
    Ideal.span {blowupUnit Δ j t} * logJacobian (blowupDivisor Δ j t) (pointChart j t g) ≤
      Ideal.map (pointChart j t) (logJacobianBoundary Δ g) ⊔
        Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobianFree Δ g) :=
  (span_mul_logJacobian_pointChart_le Δ j t g).trans
    (map_pointChart_logJacobianTangent_le_sup Δ j t g)

/-- **The fidelity check for `E = ∅`.** For `Δ = ∅`, `Θ'(π(g)) = x_j π(Θ(g))` in `k[x]`. -/
theorem logJacobian_pointChart_empty :
    logJacobian (blowupDivisor ∅ j t) (pointChart j t g) =
      Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobian ∅ g) := by
  have hB : logJacobianBoundary (∅ : Finset σ) g = ⊥ := by
    simp [logJacobianBoundary]
  have hN : logJacobianFree (∅ : Finset σ) g = logJacobian ∅ g := by
    rw [logJacobian_eq_sup, hB, bot_sup_eq]
  have hu : blowupUnit (∅ : Finset σ) j t = 1 := by
    simp [blowupUnit]
  refine le_antisymm ?_ ?_
  · have h := span_mul_logJacobian_pointChart_le_sup ∅ j t g
    rw [hu, Ideal.span_singleton_one, Ideal.top_mul, hB, Ideal.map_bot, bot_sup_eq, hN] at h
    exact h
  · have h := sup_le_logJacobian_pointChart ∅ j t g
    rw [hB, Ideal.map_bot, bot_sup_eq, hN] at h
    exact h

end Formula

section FinTwo

variable {k : Type*} [CommRing k] [DecidableEq k]

/-- For two variables, `Δ = {0}` and the chart of `x_0`, the new divisor is `{0}`. -/
theorem blowupDivisor_fin_two (t : Fin 2 → k) : blowupDivisor ({0} : Finset (Fin 2)) 0 t = {0} := by
  ext i
  rw [mem_blowupDivisor, Finset.mem_singleton]
  tauto

/-- **The explicit formula for `E = {1}`** of note 104, with the variables `x_0, x_1`. Let
`π = pointChart 0 t`, `A = x_0 ∂_0 g` and `B = ∂_1 g`. Then in `k[x]`,
`Θ'(π(g)) = (π(A) + x_0 (x_1 + t_1) π(B), x_0 π(B))`. -/
theorem logJacobian_pointChart_fin_two (t : Fin 2 → k) (g : MvPolynomial (Fin 2) k) :
    logJacobian (blowupDivisor ({0} : Finset (Fin 2)) 0 t) (pointChart 0 t g) =
      Ideal.span {(pointChart 0 t (X 0 * pderiv 0 g) +
          X 0 * (X 1 + C (t 1)) * pointChart 0 t (pderiv 1 g)),
        (X 0 * pointChart 0 t (pderiv 1 g))} := by
  have hs : (((({0} : Finset (Fin 2)) : Set (Fin 2)))ᶜ) = {1} := by
    ext i
    fin_cases i <;> simp
  rw [blowupDivisor_fin_two, logJacobian, hs, Finset.coe_singleton, Set.image_singleton,
    Set.image_singleton, Set.singleton_union]
  have h0 : X 0 * pderiv 0 (pointChart 0 t g) = pointChart 0 t (X 0 * pderiv 0 g) +
      X 0 * (X 1 + C (t 1)) * pointChart 0 t (pderiv 1 g) := by
    rw [X_mul_pderiv_pointChart, Fin.sum_univ_two, map_add, map_mul (pointChart 0 t) (X 1),
      pointChart_X_of_ne t (by decide : (1 : Fin 2) ≠ 0)]
  have h1 : pderiv 1 (pointChart 0 t g) = X 0 * pointChart 0 t (pderiv 1 g) :=
    pderiv_pointChart_of_ne (by decide) t g
  rw [h0, h1]

end FinTwo

/-! ### Lemma A1 -/

section LemmaA1

/-- In a local ring, if `P + N = (h)`, then `P = (h)`, or `N = (h)` and `P ⊆ h m`. -/
theorem eq_span_or_eq_span_and_le_mul_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {P N : Ideal R} {h : R} (hPN : P ⊔ N = Ideal.span {h}) :
    P = Ideal.span {h} ∨
      (N = Ideal.span {h} ∧ P ≤ Ideal.span {h} * IsLocalRing.maximalIdeal R) := by
  have hPle : P ≤ Ideal.span {h} := le_sup_left.trans hPN.le
  have hNle : N ≤ Ideal.span {h} := le_sup_right.trans hPN.le
  by_cases hh : h ∈ P
  · exact Or.inl (le_antisymm hPle ((Ideal.span_singleton_le_iff_mem _).mpr hh))
  · have hmax : ∀ c : R, c * h ∈ P → c ∈ IsLocalRing.maximalIdeal R := fun c hc => by
      by_contra hc'
      exact hh ((Ideal.unit_mul_mem_iff_mem P (IsLocalRing.notMem_maximalIdeal.mp hc')).mp hc)
    refine Or.inr ⟨le_antisymm hNle ?_, fun x hx => ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : h ∈ P ⊔ N := hPN.ge (Ideal.mem_span_singleton_self h)
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hPle hx)
      have hc := hmax c hx
      have hu : IsUnit (1 - c) := by
        rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hc' | hc'
        · exact absurd hc (IsLocalRing.notMem_maximalIdeal.mpr hc')
        · exact hc'
      have hy' : (1 - c) * h = y := by
        rw [sub_mul, one_mul]
        nth_rewrite 1 [← hxy]
        ring
      rw [← hy'] at hy
      exact (Ideal.unit_mul_mem_iff_mem N hu).mp hy
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hPle hx)
      rw [mul_comm c h]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self h) (hmax c hx)

variable {σ k : Type*} [Field k] [DecidableEq σ] [DecidableEq k] [Fintype σ]
  {Δ : Finset σ} {j : σ} {t : σ → k} {g h : MvPolynomial σ k}

/-- **The uniform chart formula** (research note 104, proof of Lemma A1). In the local ring `O`
of the origin of the chart, `Θ'(π(g)) O = π(Θ_Δ(g)) O + x_j π(Θ_N(g)) O`. -/
theorem map_logJacobian_pointChart_eq_sup (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPolynomial σ k) :
    Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t g)) =
      Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (Ideal.map (pointChart j t) (logJacobianBoundary Δ g) ⊔
          Ideal.span {X j} * Ideal.map (pointChart j t) (logJacobianFree Δ g)) := by
  set L := algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
  refine le_antisymm ?_ (Ideal.map_mono (sup_le_logJacobian_pointChart Δ j t g))
  have hu : Ideal.map L (Ideal.span {blowupUnit Δ j t}) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact isUnit_algebraMap_blowupUnit Δ j t
  calc Ideal.map L (logJacobian (blowupDivisor Δ j t) (pointChart j t g))
      = Ideal.map L (Ideal.span {blowupUnit Δ j t} *
          logJacobian (blowupDivisor Δ j t) (pointChart j t g)) := by
        rw [Ideal.map_mul, hu, Ideal.top_mul]
    _ ≤ _ := Ideal.map_mono (span_mul_logJacobian_pointChart_le_sup Δ j t g)

/-- The chart formula, written with `originChartHom`: with `P_Δ = Θ_Δ(g) O` and `P_N = Θ_N(g) O`,
`Θ'(π(g)) O = Π(P_Δ) + (x_j) Π(P_N)`. -/
theorem map_logJacobian_pointChart_eq_sup_originChartHom (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPolynomial σ k) :
    Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t g)) =
      Ideal.map (originChartHom j t)
          (Ideal.map (algebraMap _ (OriginLocalRing σ k)) (logJacobianBoundary Δ g)) ⊔
        Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X j)} *
          Ideal.map (originChartHom j t)
            (Ideal.map (algebraMap _ (OriginLocalRing σ k)) (logJacobianFree Δ g)) := by
  rw [map_logJacobian_pointChart_eq_sup, Ideal.map_sup, Ideal.map_mul, Ideal.map_span,
    Set.image_singleton, map_originChartHom_map, map_originChartHom_map]

/-- **Lemma A1, the case `e = 0`.** If `Θ(g) O = (h)` and `h ∈ Θ_Δ(g) O`, then
`Θ'(π(g)) O = (π(h))`. -/
theorem map_logJacobian_pointChart_eq_of_mem
    (hgen : Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobian Δ g) =
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h})
    (hh : algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h ∈
      Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobianBoundary Δ g)) :
    Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t g)) =
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (pointChart j t h)} := by
  set L := algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
  have hPN : Ideal.map L (logJacobianBoundary Δ g) ⊔ Ideal.map L (logJacobianFree Δ g) =
      Ideal.span {L h} := by
    rw [← Ideal.map_sup, ← logJacobian_eq_sup, hgen]
  have hP : Ideal.map L (logJacobianBoundary Δ g) = Ideal.span {L h} :=
    le_antisymm (le_sup_left.trans hPN.le) ((Ideal.span_singleton_le_iff_mem _).mpr hh)
  have hspan : Ideal.map (originChartHom j t) (Ideal.span {L h}) =
      Ideal.span {L (pointChart j t h)} := by
    rw [Ideal.map_span, Set.image_singleton, originChartHom_algebraMap]
  have hN : Ideal.map (originChartHom j t) (Ideal.map L (logJacobianFree Δ g)) ≤
      Ideal.span {L (pointChart j t h)} :=
    (Ideal.map_mono (le_sup_right.trans hPN.le)).trans hspan.le
  rw [map_logJacobian_pointChart_eq_sup_originChartHom, hP, hspan]
  exact sup_eq_left.mpr (Ideal.mul_le_right.trans hN)

/-- **Lemma A1, the case `e = 1`.** If `Θ(g) O = (h)` and `h ∉ Θ_Δ(g) O`, then
`Θ'(π(g)) O = (π(h) x_j)`. -/
theorem map_logJacobian_pointChart_eq_of_notMem
    (hgen : Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobian Δ g) =
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h})
    (hh : algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h ∉
      Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobianBoundary Δ g)) :
    Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t g)) =
      Ideal.span {(algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
        (pointChart j t h * X j))} := by
  set L := algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
  have hPN : Ideal.map L (logJacobianBoundary Δ g) ⊔ Ideal.map L (logJacobianFree Δ g) =
      Ideal.span {L h} := by
    rw [← Ideal.map_sup, ← logJacobian_eq_sup, hgen]
  have hspan : Ideal.map (originChartHom j t) (Ideal.span {L h}) =
      Ideal.span {L (pointChart j t h)} := by
    rw [Ideal.map_span, Set.image_singleton, originChartHom_algebraMap]
  rcases eq_span_or_eq_span_and_le_mul_maximalIdeal hPN with hP | ⟨hN, hP⟩
  · exact absurd (hP.ge (Ideal.mem_span_singleton_self (L h))) hh
  have hgen' : Ideal.span {L (X j)} * Ideal.span {L (pointChart j t h)} =
      Ideal.span {L (pointChart j t h * X j)} := by
    rw [Ideal.span_singleton_mul_span_singleton, map_mul, mul_comm]
  rw [map_logJacobian_pointChart_eq_sup_originChartHom, hN, hspan, hgen']
  refine sup_eq_right.mpr ((Ideal.map_mono hP).trans ?_)
  rw [Ideal.map_mul, hspan, ← hgen', mul_comm (Ideal.span {L (X j)})]
  exact Ideal.mul_mono_right (map_originChartHom_maximalIdeal_le j t)

/-- **Lemma A1 of research note 104** (persistence of `J = (1)`). Let `Θ(g) O = (h)` in the local
ring `O` of the origin. Then for each chart `π = pointChart j t`, the log-Jacobian ideal of `π(g)`
for the new divisor `Δ' = blowupDivisor Δ j t` is principal in the local ring of the origin of the
chart, generated by `π(h) x_j^e` with `e ∈ {0, 1}`. -/
theorem exists_map_logJacobian_pointChart_eq_span
    (hgen : Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobian Δ g) =
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h}) :
    ∃ e ≤ 1, Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t g)) =
      Ideal.span {(algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
        (pointChart j t h * X j ^ e))} := by
  by_cases hh : algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h ∈
      Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobianBoundary Δ g)
  · refine ⟨0, zero_le_one, ?_⟩
    rw [pow_zero, mul_one]
    exact map_logJacobian_pointChart_eq_of_mem hgen hh
  · exact ⟨1, le_rfl, by rw [pow_one]; exact map_logJacobian_pointChart_eq_of_notMem hgen hh⟩

/-- **The fidelity check: `E = ∅` gives `e = 1`.** If `Δ = ∅` and `Θ(g) O = (h)`, then
`Θ'(π(g)) O = (π(h) x_j)`. -/
theorem map_logJacobian_pointChart_empty_eq_span
    (hgen : Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)) (logJacobian ∅ g) =
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) h}) :
    Ideal.map (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k))
        (logJacobian (blowupDivisor ∅ j t) (pointChart j t g)) =
      Ideal.span {(algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
        (pointChart j t h * X j))} := by
  set L := algebraMap (MvPolynomial σ k) (OriginLocalRing σ k)
  rw [logJacobian_pointChart_empty, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    ← map_originChartHom_map, hgen, Ideal.map_span, Set.image_singleton,
    originChartHom_algebraMap, Ideal.span_singleton_mul_span_singleton, map_mul, mul_comm]

end LemmaA1

end Singularity
