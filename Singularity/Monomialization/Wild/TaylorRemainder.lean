/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.TaylorMap

/-!
# The remainder of the Taylor map in a ring

Item W10c of the plan on issue #1433, its first half: the error of the truncated Taylor map
lies in a ring, and not only in `Ω`.

Let `Θ : R → B[[X]]` be a Taylor map as in `exists_taylorMap`, with `x = z_i - w_0`, and let
`R''` be the local ring of `k[θ, T, w_0, θ_0, z]`, which contains `R` and `B`. For every `f ∈ R`
and `M ≥ 1`, `f - ∑_{m < M} Θ(f)_m x^m` lies in `x^M R''`. The same holds for a polynomial
`ψ` with coefficients in `R`, evaluated at an element `t` of `B` and, after `Θ`, at `X = x`.

## Main definitions

* `taylorRing C θ T w₀ θ₀`: the ring `R''`.

## Main results

* `exists_sub_truncEval_eq_mul`: `ψ(t) - ∑_{m < M} Θ(ψ)(t)_m x^m ∈ x^M R''`.
* `exists_sub_eq_linear`: `T^q - a = -a_1 x - x^2 r_2` with `a_1 ∈ B` the linear coefficient of
  `Θ(a)`, `|a_1| |x| = σ` and `r_2 ∈ R''`.

## Proof

Let `I = x^M R''`. The map `F ↦ ∑_{m < M} F_m x^m mod I` is a ring map `φ : B[[X]] → R''/I`,
since the truncation of a product at `M` only depends on the truncations of the factors, and a
polynomial divisible by `X^M` maps into `I`. The maps `φ ∘ Θ` and `R → R''/I` agree on `z_j` for
`j ≠ i` and on `z_i = w_0 + x`. They agree on `θ` by Hensel's lemma in `R''`: let `t` be the
truncation of `Θ(θ)` at `x`, so that `|t - θ| ≤ |x|^M < 1`. With `p = g(z; Y)`, the binomial
expansion gives `p(t) = (t - θ) ε` with `|ε - p'(θ)| < 1`, so `ε` is a unit of `R''`; and
`p(t) ∈ I`, since `p(t) mod I` is the image of `p(θ) = 0` under `φ ∘ Θ`. Hence `t - θ ∈ I`. So
the two maps agree on `k[z, θ]`, and then on its local ring, as both send inverses to inverses.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

open scoped Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Remainder

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  {i : C.Idx} {θ w₀ θ₀ T : HahnSeries ℝ κ}

/-- The ring `R''`: the local ring of `k[θ, T, w_0, θ_0, z]`. It contains the ring `R` of the
chart and the ring `B` of the coefficients of the Taylor map. -/
noncomputable def taylorRing (C : Chart k κ) (θ T w₀ θ₀ : HahnSeries ℝ κ) :
    Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k ({θ, T, w₀, θ₀} ∪ Set.range C.coord))

/-- The ring `R` of the chart, as a short name inside the proofs below. -/
private noncomputable abbrev chartR (C : Chart k κ) (θ : HahnSeries ℝ κ) :
    Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))

/-- The ring `B` of the coefficients of the Taylor map, as a short name inside the proofs
below. -/
private noncomputable abbrev baseR (C : Chart k κ) (i : C.Idx) (T w₀ θ₀ : HahnSeries ℝ κ) :
    Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))

/-- The ring `R` of the chart lies in `R''`. -/
theorem localRing_chart_le_taylorRing :
    localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ≤ taylorRing C θ T w₀ θ₀ := by
  have hsub : insert θ (Set.range C.coord) ⊆ ({θ, T, w₀, θ₀} ∪ Set.range C.coord) :=
    Set.insert_subset_iff.2 ⟨Or.inl (Set.mem_insert _ _), Set.subset_union_right⟩
  exact localRing_le_localRing fun _ h => mem_localRing_of_mem (Algebra.adjoin_mono hsub h)

/-- The ring `B` of the coefficients of the Taylor map lies in `R''`. -/
theorem localRing_taylorBase_le_taylorRing :
    localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) ≤ taylorRing C θ T w₀ θ₀ := by
  have hsub : ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ : Set (HahnSeries ℝ κ)) ⊆
      ({θ, T, w₀, θ₀} ∪ Set.range C.coord) := by
    rintro y ((h | h | h) | ⟨j, -, h⟩)
    · rw [h]
      exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [h]
      exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [Set.mem_singleton_iff.1 h]
      exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [← h]
      exact Or.inr ⟨j, rfl⟩
  exact localRing_le_localRing fun _ h => mem_localRing_of_mem (Algebra.adjoin_mono hsub h)

/-- The elements of `R''` have absolute value at most `1`. -/
theorem absVal_le_one_of_mem_taylorRing (hz : ∀ j, absVal (C.coord j) ≤ 1)
    (hθ : absVal θ ≤ 1) (hT : absVal T ≤ 1) (hw : absVal (w₀ - C.coord i) < 1)
    (hθ₀ : absVal (θ₀ - θ) < 1) : ∀ y ∈ taylorRing C θ T w₀ θ₀, absVal y ≤ 1 := by
  have hle : ∀ {a b : HahnSeries ℝ κ}, absVal (a - b) < 1 → absVal b ≤ 1 → absVal a ≤ 1 :=
    fun {a b} h hb => by
      rw [show a = (a - b) + b by ring]
      exact (Valuation.map_add _ _ _).trans (max_le h.le hb)
  have hS : ∀ s ∈ ({θ, T, w₀, θ₀} ∪ Set.range C.coord : Set (HahnSeries ℝ κ)),
      absVal s ≤ 1 := by
    rintro s ((h | h | h | h) | ⟨j, h⟩) <;> subst s
    exacts [hθ, hT, hle hw (hz i), hle hθ₀ hθ, hz j]
  exact fun y hy => absVal_le_one_of_mem_localRing
    (fun _ h => absVal_le_one_of_mem_adjoin hS h) hy

/-- Evaluating `g(c; Y)` at `t` commutes with `k`-algebra maps. -/
private theorem map_eval_map_aeval {σ S S' : Type*} [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra k S'] (f : S →ₐ[k] S') (c : σ → S) (t : S) (g : Polynomial (MvPolynomial σ k)) :
    f ((g.map (MvPolynomial.aeval c).toRingHom).eval t) =
      (g.map (MvPolynomial.aeval (f ∘ c)).toRingHom).eval (f t) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  change f.toRingHom (g.eval₂ _ t) = _
  rw [Polynomial.hom_eval₂]
  exact congrArg₂ (fun φ y => g.eval₂ φ y)
    (RingHom.ext fun q => AlgHom.congr_fun (MvPolynomial.comp_aeval c f) q) rfl

/-- For subalgebras `R, B ≤ S` of `Ω`, a ring map `ι : A → R`, `ψ ∈ A[Y]` and `t ∈ B`, the value
`ψ(t)` computed in `S` is `ψ(t)` computed in `Ω`. It is stated for general subalgebras: proving it by
unfolding for concrete ones such as `taylorRing` makes the kernel check very slow. -/
private theorem coe_eval₂_inclusion {R B S : Subalgebra k (HahnSeries ℝ κ)} (hR : R ≤ S)
    (hB : B ≤ S) {A : Type*} [CommRing A] (ι : A →+* R) (ψ : A[X]) (t : B) :
    ((ψ.eval₂ ((Subalgebra.inclusion hR).toRingHom.comp ι) (Subalgebra.inclusion hB t) : S) :
      HahnSeries ℝ κ) = ψ.eval₂ (R.val.toRingHom.comp ι) (t : HahnSeries ℝ κ) := by
  change S.val.toRingHom (ψ.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  exact congrArg₂ (fun φ' z => ψ.eval₂ φ' z) (RingHom.ext fun _ => rfl) rfl

/-- The truncated sum `F ↦ ∑_{m ≤ M} F_m x^m` is a `k`-algebra map `S[[X]] → R'/I`, when
`x^(M+1) ∈ I`: the truncation of a product only depends on the truncations of the factors, and a
polynomial divisible by `X^(M+1)` maps into `I`. -/
private theorem exists_truncHom {S R' : Type*} [CommRing S] [CommRing R'] [Algebra k S]
    [Algebra k R'] (ιB : S →ₐ[k] R') (x : R') (M : ℕ) (I : Ideal R') (hI : x ^ (M + 1) ∈ I) :
    ∃ φ : PowerSeries S →ₐ[k] R' ⧸ I,
      (∀ F, φ F = Ideal.Quotient.mk I ((PowerSeries.trunc (M + 1) F).eval₂ ιB.toRingHom x)) ∧
      ∀ p : S[X], φ (p : PowerSeries S) = Ideal.Quotient.mk I (p.eval₂ ιB.toRingHom x) := by
  classical
  let ev : S[X] →+* R' ⧸ I := (Ideal.Quotient.mk I).comp (Polynomial.eval₂RingHom ιB.toRingHom x)
  have hev : ∀ p : S[X], ev p = Ideal.Quotient.mk I (p.eval₂ ιB.toRingHom x) := fun _ => rfl
  have hevX : ev (Polynomial.X ^ (M + 1)) = 0 := by
    rw [hev, Polynomial.eval₂_X_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hI
  have hevtr : ∀ p : S[X], ev (PowerSeries.trunc (M + 1) (p : PowerSeries S)) = ev p := by
    intro p
    obtain ⟨q, hq⟩ := (Polynomial.X_pow_dvd_iff
      (f := PowerSeries.trunc (M + 1) (p : PowerSeries S) - p) (n := M + 1)).2 fun d hd => by
        rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, Polynomial.coeff_coe]
        simp [hd]
    have h := congrArg ev hq
    rw [map_mul, hevX, zero_mul, map_sub] at h
    exact sub_eq_zero.1 h
  refine ⟨{ toFun := fun F => ev (PowerSeries.trunc (M + 1) F)
            map_one' := ?_
            map_mul' := fun F G => ?_
            map_zero' := ?_
            map_add' := fun F G => ?_
            commutes' := fun c => ?_ }, fun _ => rfl, hevtr⟩
  · show ev (PowerSeries.trunc (M + 1) 1) = 1
    rw [PowerSeries.trunc_one, map_one]
  · show ev (PowerSeries.trunc (M + 1) (F * G)) =
      ev (PowerSeries.trunc (M + 1) F) * ev (PowerSeries.trunc (M + 1) G)
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, hevtr, map_mul]
  · show ev (PowerSeries.trunc (M + 1) 0) = 0
    rw [map_zero, map_zero]
  · show ev (PowerSeries.trunc (M + 1) (F + G)) =
      ev (PowerSeries.trunc (M + 1) F) + ev (PowerSeries.trunc (M + 1) G)
    rw [map_add, map_add]
  · show ev (PowerSeries.trunc (M + 1) (algebraMap k (PowerSeries S) c)) = _
    rw [PowerSeries.algebraMap_apply, PowerSeries.trunc_C, hev, Polynomial.eval₂_C]
    show Ideal.Quotient.mk I (ιB (algebraMap k S c)) = _
    rw [AlgHom.commutes, Ideal.Quotient.mk_algebraMap]

/-- Two `k`-algebra maps on the local ring of `k[s]` that agree on `s` agree. -/
private theorem algHom_localRing_eq {s : Set (HahnSeries ℝ κ)} {Q : Type*} [CommRing Q]
    [Algebra k Q] (α β : localRing (Algebra.adjoin k s) →ₐ[k] Q)
    (h : ∀ f : localRing (Algebra.adjoin k s), (f : HahnSeries ℝ κ) ∈ s → α f = β f)
    (f : localRing (Algebra.adjoin k s)) : α f = β f := by
  have hset : s ⊆ ((AlgHom.equalizer α β).map (localRing (Algebra.adjoin k s)).val :
      Set (HahnSeries ℝ κ)) :=
    fun y hy => ⟨⟨y, mem_localRing_of_mem (Algebra.subset_adjoin hy)⟩, h _ hy, rfl⟩
  have hadj : ∀ f : localRing (Algebra.adjoin k s),
      (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k s → α f = β f := by
    intro f hf
    obtain ⟨f', hf', he⟩ := Algebra.adjoin_le hset hf
    rw [← show f' = f from Subtype.ext he]
    exact hf'
  obtain ⟨a, ha, s', hs, hs1, hf⟩ := f.2
  have hs0 : s' ≠ 0 := fun h => by
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  let aR : localRing (Algebra.adjoin k s) := ⟨a, mem_localRing_of_mem ha⟩
  let sR : localRing (Algebra.adjoin k s) := ⟨s', mem_localRing_of_mem hs⟩
  let siR : localRing (Algebra.adjoin k s) :=
    ⟨s'⁻¹, inv_mem_localRing (mem_localRing_of_mem hs) hs1⟩
  have hf' : f = aR * siR := Subtype.ext (hf.trans (div_eq_mul_inv a s'))
  have hssi : sR * siR = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
  have hsi : α siR = β siR := by
    calc α siR = α siR * (β sR * β siR) := by rw [← map_mul, hssi, map_one, mul_one]
      _ = (α siR * α sR) * β siR := by rw [hadj sR hs]; ring
      _ = β siR := by rw [mul_comm (α siR), ← map_mul, hssi, map_one, one_mul]
  rw [hf', map_mul, map_mul, hadj aR ha, hsi]

/-- **The remainder of the Taylor map.** Let `Θ : R → B[[X]]` be a Taylor map as in
`exists_taylorMap`, `x = z_i - w_0`, `M ≥ 1`, `ι : A → R` a ring map, `t ∈ B` and `ψ ∈ A[Y]`.
Then `ψ(t) - ∑_{m < M} Θ(ψ)(t)_m x^m = x^M r` with `r ∈ R''`, where `Θ(ψ)(t)` is `ψ` with the
coefficients mapped by `Θ ∘ ι`, evaluated at `t`. -/
theorem exists_sub_truncEval_eq_mul (hz : ∀ j, absVal (C.coord j) ≤ 1) (hθ : absVal θ ≤ 1)
    (hT : absVal T ≤ 1) (hw : absVal (w₀ - C.coord i) < 1) (hθ₀ : absVal (θ₀ - θ) < 1)
    {g : Polynomial (MvPolynomial C.Idx k)}
    (hG : MvPolynomial.aeval (etalePoint C θ) (polyOption g) = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint C θ)
      (MvPolynomial.pderiv none (polyOption g))) = 1)
    (Θ : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →ₐ[k]
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))))
    (hΘj : ∀ j, j ≠ i → ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord j → (b : HahnSeries ℝ κ) = C.coord j →
          Θ f = PowerSeries.C b)
    (hΘi : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord i → (b : HahnSeries ℝ κ) = w₀ →
          Θ f = PowerSeries.C b + PowerSeries.X)
    (hΘ : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) (n : ℕ),
        absVal (∑ m ∈ Finset.range n, (↑(PowerSeries.coeff m (Θ f)) : HahnSeries ℝ κ) *
          (C.coord i - w₀) ^ m - (f : HahnSeries ℝ κ)) ≤ absVal (C.coord i - w₀) ^ n)
    {M : ℕ} (hM : 1 ≤ M) {A : Type*} [CommRing A]
    (ι : A →+* localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (t : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) (ψ₀ : A[X]) :
    ∃ r ∈ taylorRing C θ T w₀ θ₀,
      ψ₀.eval₂ ((localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).val.toRingHom.comp
          ι) (t : HahnSeries ℝ κ) -
        truncEval (C.coord i - w₀) (ψ₀.eval₂ (Θ.toRingHom.comp ι) (PowerSeries.C t)) M =
      (C.coord i - w₀) ^ M * r := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hRR : chartR C θ ≤ taylorRing C θ T w₀ θ₀ := localRing_chart_le_taylorRing
  have hBR : baseR C i T w₀ θ₀ ≤ taylorRing C θ T w₀ θ₀ := localRing_taylorBase_le_taylorRing
  have h1 : ∀ y ∈ taylorRing C θ T w₀ θ₀, absVal y ≤ 1 :=
    absVal_le_one_of_mem_taylorRing hz hθ hT hw hθ₀
  have hmem : ∀ y ∈ ({θ, T, w₀, θ₀} ∪ Set.range C.coord : Set (HahnSeries ℝ κ)),
      y ∈ taylorRing C θ T w₀ θ₀ :=
    fun y hy => mem_localRing_of_mem (Algebra.subset_adjoin hy)
  have hzR : ∀ j, C.coord j ∈ taylorRing C θ T w₀ θ₀ := fun j => hmem _ (Or.inr ⟨j, rfl⟩)
  have hθR : θ ∈ taylorRing C θ T w₀ θ₀ := hmem _ (Or.inl (Set.mem_insert _ _))
  have hwR : w₀ ∈ taylorRing C θ T w₀ θ₀ :=
    hmem _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hmemR : ∀ y ∈ insert θ (Set.range C.coord), y ∈ chartR C θ :=
    fun y hy => mem_localRing_of_mem (Algebra.subset_adjoin hy)
  have hwB : w₀ ∈ baseR C i T w₀ θ₀ :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))))
  have hx1 : absVal (C.coord i - w₀) < 1 := by
    rw [Valuation.map_sub_swap]
    exact hw
  -- the ideal `I = x^M R''` and the truncated sum `φ : B[[X]] → R''/I`
  obtain ⟨xR, hxR⟩ : ∃ xR : taylorRing C θ T w₀ θ₀, (xR : HahnSeries ℝ κ) = C.coord i - w₀ :=
    ⟨⟨_, sub_mem (hzR i) hwR⟩, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (taylorRing C θ T w₀ θ₀), I = Ideal.span {xR ^ (M + 1)} :=
    ⟨_, rfl⟩
  obtain ⟨φ, hφ, hφp⟩ := exists_truncHom (Subalgebra.inclusion hBR) xR M I
    (hI ▸ Ideal.mem_span_singleton_self _)
  have hφC : ∀ b, φ (PowerSeries.C b) = Ideal.Quotient.mk I (Subalgebra.inclusion hBR b) :=
    fun b => by
      rw [← Polynomial.coe_C, hφp, Polynomial.eval₂_C]
      rfl
  have hvalev : ∀ p : (baseR C i T w₀ θ₀)[X],
      ((p.eval₂ (Subalgebra.inclusion hBR).toRingHom xR : taylorRing C θ T w₀ θ₀) :
        HahnSeries ℝ κ) = Polynomial.aeval (C.coord i - w₀) p := by
    intro p
    rw [Polynomial.aeval_def, ← hxR]
    change (taylorRing C θ T w₀ θ₀).val.toRingHom (p.eval₂ _ _) = _
    rw [Polynomial.hom_eval₂]
    exact congrArg₂ (fun φ' y => p.eval₂ φ' y) (RingHom.ext fun _ => rfl) rfl
  -- the two maps `R → R''/I`
  obtain ⟨α, hα⟩ : ∃ α : chartR C θ →ₐ[k] taylorRing C θ T w₀ θ₀ ⧸ I,
      ∀ f, α f = φ (Θ f) := ⟨φ.comp Θ, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : chartR C θ →ₐ[k] taylorRing C θ T w₀ θ₀ ⧸ I,
      ∀ f : chartR C θ, β f = Ideal.Quotient.mk I ⟨f, hRR f.2⟩ :=
    ⟨(Ideal.Quotient.mkₐ k I).comp (Subalgebra.inclusion hRR), fun _ => rfl⟩
  -- they agree on the coordinates
  have hzj : ∀ j (hj : C.coord j ∈ chartR C θ), α ⟨C.coord j, hj⟩ = β ⟨C.coord j, hj⟩ := by
    intro j hj
    rw [hα, hβ]
    by_cases hji : j = i
    · subst hji
      rw [hΘi ⟨C.coord j, hj⟩ ⟨w₀, hwB⟩ rfl rfl, ← Polynomial.coe_C, ← Polynomial.coe_X,
        ← Polynomial.coe_add, hφp, Polynomial.eval₂_add, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      congr 1
      refine Subtype.ext ?_
      show w₀ + (xR : HahnSeries ℝ κ) = _
      rw [hxR]
      ring
    · have hzB : C.coord j ∈ baseR C i T w₀ θ₀ :=
        mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨j, hji, rfl⟩))
      rw [hΘj j hji ⟨C.coord j, hj⟩ ⟨C.coord j, hzB⟩ rfl rfl, hφC]
      rfl
  -- they agree on `θ`, by Hensel's lemma in `R''`
  have hθRR : θ ∈ chartR C θ := hmemR θ (Set.mem_insert _ _)
  have hθgen : α ⟨θ, hθRR⟩ = β ⟨θ, hθRR⟩ := by
    obtain ⟨tR, htR⟩ : ∃ tR : taylorRing C θ T w₀ θ₀, tR = (PowerSeries.trunc (M + 1)
        (Θ ⟨θ, hθRR⟩)).eval₂ (Subalgebra.inclusion hBR).toRingHom xR := ⟨_, rfl⟩
    have hαθ : α ⟨θ, hθRR⟩ = Ideal.Quotient.mkₐ k I tR := by
      rw [hα, hφ, htR, Ideal.Quotient.mkₐ_eq_mk]
    have htθ : absVal ((tR : HahnSeries ℝ κ) - θ) ≤ absVal (C.coord i - w₀) ^ (M + 1) := by
      have h := hΘ ⟨θ, hθRR⟩ (M + 1)
      rw [← truncEval_eq_sum] at h
      rw [htR, hvalev]
      exact h
    have hd1 : absVal ((tR : HahnSeries ℝ κ) - θ) < 1 :=
      htθ.trans_lt (pow_lt_one₀ zero_le hx1 (Nat.succ_ne_zero M))
    let cR : C.Idx → taylorRing C θ T w₀ θ₀ := fun j => ⟨C.coord j, hzR j⟩
    let θR : taylorRing C θ T w₀ θ₀ := ⟨θ, hθR⟩
    have hcR : ⇑(taylorRing C θ T w₀ θ₀).val ∘ cR = etalePoint C θ ∘ some := rfl
    obtain ⟨p, hp⟩ : ∃ p : (taylorRing C θ T w₀ θ₀)[X],
        p = g.map (MvPolynomial.aeval cR).toRingHom := ⟨_, rfl⟩
    have hp0 : p.eval θR = 0 := by
      apply Subtype.ext
      have e := map_eval_map_aeval (taylorRing C θ T w₀ θ₀).val cR θR g
      rw [hcR] at e
      rw [aeval_polyOption] at hG
      rw [hp]
      exact e.trans hG
    have hpd : absVal ((p.derivative.eval θR : taylorRing C θ T w₀ θ₀) : HahnSeries ℝ κ) = 1 := by
      have e := map_eval_map_aeval (taylorRing C θ T w₀ θ₀).val cR θR (Polynomial.derivative g)
      rw [hcR, ← Polynomial.derivative_map] at e
      rw [pderiv_none_polyOption, aeval_polyOption] at hGY
      rw [hp]
      exact (congrArg absVal e).trans hGY
    obtain ⟨kk, hkk⟩ := Polynomial.binomExpansion p θR (tR - θR)
    rw [show θR + (tR - θR) = tR by ring, hp0, zero_add] at hkk
    obtain ⟨ε, hε⟩ : ∃ ε : taylorRing C θ T w₀ θ₀,
        ε = p.derivative.eval θR + kk * (tR - θR) := ⟨_, rfl⟩
    have hpt : p.eval tR = (tR - θR) * ε := by
      rw [hkk, hε]
      ring
    have hε1 : absVal (ε : HahnSeries ℝ κ) = 1 := by
      refine absVal_eq_one_of_absVal_sub_lt_one ?_ hpd
      rw [hε]
      show absVal (((p.derivative.eval θR : taylorRing C θ T w₀ θ₀) : HahnSeries ℝ κ) +
        (kk : HahnSeries ℝ κ) * ((tR : HahnSeries ℝ κ) - θ) -
          ((p.derivative.eval θR : taylorRing C θ T w₀ θ₀) : HahnSeries ℝ κ)) < 1
      rw [show ∀ a b : HahnSeries ℝ κ, a + b - a = b from fun a b => by ring, map_mul]
      exact (mul_le_of_le_one_left zero_le (h1 _ kk.2)).trans_lt hd1
    have hε0 : (ε : HahnSeries ℝ κ) ≠ 0 := fun h => by
      rw [h, map_zero] at hε1
      exact zero_ne_one hε1
    let εi : taylorRing C θ T w₀ θ₀ := ⟨(ε : HahnSeries ℝ κ)⁻¹, inv_mem_localRing ε.2 hε1⟩
    have hεεi : ε * εi = 1 := Subtype.ext (mul_inv_cancel₀ hε0)
    -- `p(t) ∈ I`, as the image of `p(θ) = 0` under `α`
    let cRR : C.Idx → chartR C θ :=
      fun j => ⟨C.coord j, hmemR _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩
    have hRθ : (g.map (MvPolynomial.aeval cRR).toRingHom).eval ⟨θ, hθRR⟩ = 0 := by
      apply Subtype.ext
      have e := map_eval_map_aeval (chartR C θ).val cRR ⟨θ, hθRR⟩ g
      have hc : ⇑(chartR C θ).val ∘ cRR = etalePoint C θ ∘ some := rfl
      rw [hc] at e
      rw [aeval_polyOption] at hG
      exact e.trans hG
    have hfun : ⇑(Ideal.Quotient.mkₐ k I) ∘ cR = ⇑α ∘ cRR :=
      funext fun j => ((hzj j _).trans (hβ _)).symm
    have hpI : Ideal.Quotient.mkₐ k I (p.eval tR) = 0 := by
      have e1 := map_eval_map_aeval (S' := taylorRing C θ T w₀ θ₀ ⧸ I) (Ideal.Quotient.mkₐ k I)
        cR tR g
      have e2 := map_eval_map_aeval (S' := taylorRing C θ T w₀ θ₀ ⧸ I) α cRR ⟨θ, hθRR⟩ g
      rw [hp, e1, hfun, ← hαθ, ← e2, hRθ, map_zero]
    have hdI : tR - θR ∈ I := by
      have h : tR - θR = p.eval tR * εi := by rw [hpt, mul_assoc, hεεi, mul_one]
      rw [h]
      exact Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.1 hpI)
    rw [hαθ, hβ]
    exact Ideal.Quotient.eq.2 hdI
  -- they agree on `R`
  have hall : ∀ f, α f = β f :=
      algHom_localRing_eq (s := insert θ (Set.range C.coord))
        (Q := taylorRing C θ T w₀ θ₀ ⧸ I) α β fun f hf => by
    rcases hf with hf | ⟨j, hj⟩
    · rw [show f = ⟨θ, hθRR⟩ from Subtype.ext hf]
      exact hθgen
    · rw [show f = ⟨C.coord j, hmemR _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩ from
        Subtype.ext hj.symm]
      exact hzj j _
  -- the conclusion for `ψ`
  obtain ⟨F, hF⟩ : ∃ F : PowerSeries (baseR C i T w₀ θ₀),
      F = ψ₀.eval₂ (Θ.toRingHom.comp ι) (PowerSeries.C t) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : taylorRing C θ T w₀ θ₀, y = ψ₀.eval₂
      ((Subalgebra.inclusion hRR).toRingHom.comp ι) (Subalgebra.inclusion hBR t) := ⟨_, rfl⟩
  have hφF : φ F = Ideal.Quotient.mk I y := by
    rw [hF, hy]
    calc φ (ψ₀.eval₂ (Θ.toRingHom.comp ι) (PowerSeries.C t))
        = ψ₀.eval₂ ((φ : PowerSeries (baseR C i T w₀ θ₀) →+* taylorRing C θ T w₀ θ₀ ⧸ I).comp
            (Θ.toRingHom.comp ι)) (φ (PowerSeries.C t)) :=
          Polynomial.hom_eval₂ (p := ψ₀) (f := Θ.toRingHom.comp ι)
            (g := (φ : PowerSeries (baseR C i T w₀ θ₀) →+* taylorRing C θ T w₀ θ₀ ⧸ I))
            (x := PowerSeries.C t)
      _ = ψ₀.eval₂ ((Ideal.Quotient.mk I).comp ((Subalgebra.inclusion hRR).toRingHom.comp ι))
          (Ideal.Quotient.mk I (Subalgebra.inclusion hBR t)) := by
          rw [hφC]
          exact congrArg₂ (fun φ' z => ψ₀.eval₂ φ' z)
            (RingHom.ext fun a' => (hα _).symm.trans ((hall (ι a')).trans (hβ _))) rfl
      _ = Ideal.Quotient.mk I (ψ₀.eval₂ ((Subalgebra.inclusion hRR).toRingHom.comp ι)
          (Subalgebra.inclusion hBR t)) :=
          (Polynomial.hom_eval₂ (p := ψ₀) (f := (Subalgebra.inclusion hRR).toRingHom.comp ι)
            (g := Ideal.Quotient.mk I) (x := Subalgebra.inclusion hBR t)).symm
  have hmk : y - (PowerSeries.trunc (M + 1) F).eval₂ (Subalgebra.inclusion hBR).toRingHom xR ∈
      I := Ideal.Quotient.eq.1 (hφF.symm.trans (hφ F))
  rw [hI] at hmk
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmk
  refine ⟨c, c.2, ?_⟩
  have hyv : (y : HahnSeries ℝ κ) =
      ψ₀.eval₂ ((localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).val.toRingHom.comp
        ι) (t : HahnSeries ℝ κ) := by
    rw [hy]
    exact coe_eval₂_inclusion hRR hBR ι ψ₀ t
  -- push the coercion through `c x^(M+1) = y - ∑ ...`
  have e := congrArg Subtype.val hc
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub, hxR, hyv, hvalev] at e
  rw [← hF, truncEval]
  exact e.symm.trans (mul_comm _ _)

/-- The linear coefficient of `f(v)` for power series `v_o` of which only `v_{some i}` and
`v_none` have a linear term: `∂_i f(v(0)) v_{some i,1} + ∂_Y f(v(0)) v_{none,1}`. -/
theorem coeff_one_aeval_powerSeries {ι S : Type*} [CommRing S] [Algebra k S] (i : ι)
    (v : Option ι → PowerSeries S)
    (hv : ∀ j, j ≠ i → PowerSeries.coeff 1 (v (some j)) = 0) (f : MvPolynomial (Option ι) k) :
    PowerSeries.coeff 1 (MvPolynomial.aeval v f) =
      MvPolynomial.aeval (fun o => PowerSeries.constantCoeff (v o))
          (MvPolynomial.pderiv (some i) f) * PowerSeries.coeff 1 (v (some i)) +
        MvPolynomial.aeval (fun o => PowerSeries.constantCoeff (v o))
          (MvPolynomial.pderiv none f) * PowerSeries.coeff 1 (v none) := by
  classical
  let cc : PowerSeries S →ₐ[k] S :=
    { (PowerSeries.constantCoeff : PowerSeries S →+* S) with
      commutes' := fun c => by
        rw [PowerSeries.algebraMap_apply]
        exact PowerSeries.constantCoeff_C _ }
  have hcc : ∀ p : MvPolynomial (Option ι) k, PowerSeries.constantCoeff (MvPolynomial.aeval v p) =
      MvPolynomial.aeval (fun o => PowerSeries.constantCoeff (v o)) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (f := v) cc) p
  have h1 : ∀ φ ψ : PowerSeries S, PowerSeries.coeff 1 (φ * ψ) =
      PowerSeries.constantCoeff φ * PowerSeries.coeff 1 ψ +
        PowerSeries.coeff 1 φ * PowerSeries.constantCoeff ψ := fun φ ψ => by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
      Finset.Nat.antidiagonal_zero, Finset.sum_map, Finset.sum_singleton]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    rw [map_mul, MvPolynomial.aeval_X, h1, hp, hcc, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
    rcases o with _ | j
    · simp
      ring
    · by_cases hj : j = i
      · subst hj
        simp
        ring
      · simp [hj, hv j hj]
        ring

/-- **The Jacobian determinant at the exchange point.** For the Taylor map `Θ` of
`exists_taylorMap`, `a_1` the linear coefficient of `Θ(a)` and `x_q` the exchange point, the
Jacobian determinant of `(G, P - T^q Q)` at `x_q` is `-a_1 Q(x_q) G_Y(x_q)`: the linear
coefficients of `Θ(G) = 0` and `Θ(P) = Θ(a) Θ(Q)` are `∂_i G + θ_1 ∂_Y G = 0` and
`∂_i P + θ_1 ∂_Y P = T^q (∂_i Q + θ_1 ∂_Y Q) + a_1 Q`. -/
theorem exchangeJac_taylorMap
    (Θ : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →ₐ[k]
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))))
    (hΘj : ∀ j, j ≠ i → ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord j → (b : HahnSeries ℝ κ) = C.coord j →
          Θ f = PowerSeries.C b)
    (hΘi : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord i → (b : HahnSeries ℝ κ) = w₀ →
          Θ f = PowerSeries.C b + PowerSeries.X)
    (hΘθ : ∀ f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))),
        (f : HahnSeries ℝ κ) = θ →
          ((PowerSeries.constantCoeff (Θ f) : localRing (Algebra.adjoin k
            ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ) = θ₀)
    (a : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {G P Q : MvPolynomial (Option C.Idx) k} {q : ℕ}
    (hG : MvPolynomial.aeval (etalePoint C θ) G = 0)
    (hPQ : MvPolynomial.aeval (etalePoint C θ) P =
      (a : HahnSeries ℝ κ) * MvPolynomial.aeval (etalePoint C θ) Q)
    (hPQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ q * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q ≠ 0) :
    exchangeJac i (exchangePt i (etalePoint C θ) ![w₀, θ₀]) (T ^ q) G P Q =
      -((↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ) *
        MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q *
          MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀])
            (MvPolynomial.pderiv none G)) := by
  classical
  have hmemB : ∀ s ∈ ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ : Set (HahnSeries ℝ κ)),
      s ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    fun s hs => mem_localRing_of_mem (Algebra.subset_adjoin hs)
  have hwB := hmemB w₀ (Or.inl (Or.inr (Or.inl rfl)))
  have hzB : ∀ j, j ≠ i →
      C.coord j ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    fun j hj => hmemB _ (Or.inr ⟨j, hj, rfl⟩)
  have hmemR : ∀ o,
      etalePoint C θ o ∈ localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := by
    rintro (_ | j)
    · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  let yR : Option C.Idx → localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) :=
    fun o => ⟨etalePoint C θ o, hmemR o⟩
  have hyR : ∀ p, (↑(MvPolynomial.aeval yR p) : HahnSeries ℝ κ) =
      MvPolynomial.aeval (etalePoint C θ) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (f := yR)
      (localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).val) p
  -- the power series `v_o = Θ(x_o)` and their constant terms `c_o`
  let v : Option C.Idx → PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) :=
    fun o => Θ (yR o)
  have hΘv : ∀ p, Θ (MvPolynomial.aeval yR p) = MvPolynomial.aeval v p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (f := yR) Θ) p
  have hvi : v (some i) = PowerSeries.C ⟨w₀, hwB⟩ + PowerSeries.X := hΘi (yR (some i)) _ rfl rfl
  have hvj : ∀ j (hj : j ≠ i), v (some j) = PowerSeries.C ⟨C.coord j, hzB j hj⟩ := fun j hj =>
    hΘj j hj (yR (some j)) _ rfl rfl
  have hv1 : ∀ j, j ≠ i → PowerSeries.coeff 1 (v (some j)) = 0 := fun j hj => by
    rw [hvj j hj, PowerSeries.coeff_C]
    rfl
  have hvi1 : PowerSeries.coeff 1 (v (some i)) = 1 := by
    rw [hvi, map_add, PowerSeries.coeff_C, PowerSeries.coeff_one_X]
    simp
  have hfun : (fun o => ((PowerSeries.constantCoeff (v o) :
      localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ)) =
      exchangePt i (etalePoint C θ) ![w₀, θ₀] := by
    funext o
    rcases o with _ | j
    · exact hΘθ _ rfl
    · by_cases hj : j = i
      · subst hj
        rw [hvi, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        simp [exchangePt]
      · rw [hvj j hj, PowerSeries.constantCoeff_C]
        simp [exchangePt, etalePoint, hj]
  have hval : ∀ p, (↑(MvPolynomial.aeval (fun o => PowerSeries.constantCoeff (v o)) p) :
      HahnSeries ℝ κ) = MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) p :=
    fun p => by
      rw [← hfun]
      exact DFunLike.congr_fun (MvPolynomial.comp_aeval
        (f := fun o => PowerSeries.constantCoeff (v o))
        (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))).val) p
  let cc : PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) →ₐ[k]
      localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    { (PowerSeries.constantCoeff :
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) →+*
          localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) with
      commutes' := fun c => by
        rw [PowerSeries.algebraMap_apply]
        exact PowerSeries.constantCoeff_C _ }
  have hcc : ∀ p, PowerSeries.constantCoeff (MvPolynomial.aeval v p) =
      MvPolynomial.aeval (fun o => PowerSeries.constantCoeff (v o)) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (f := v) cc) p
  -- the equations `G(x) = 0` and `P(x) = a Q(x)` in `R`
  have hGR : MvPolynomial.aeval yR G = 0 := Subtype.ext (by rw [hyR]; exact hG)
  have hPQR : MvPolynomial.aeval yR P = a * MvPolynomial.aeval yR Q :=
    Subtype.ext (by rw [hyR, MulMemClass.coe_mul, hyR]; exact hPQ)
  -- the constant term of `Θ(a)` is `T^q`
  have h0 := congrArg (fun f => ((PowerSeries.constantCoeff (Θ f) :
    localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ)) hPQR
  simp only [map_mul, hΘv, hcc, MulMemClass.coe_mul, hval, hPQ₀] at h0
  have ha0 : (↑(PowerSeries.constantCoeff (Θ a)) : HahnSeries ℝ κ) = T ^ q :=
    (mul_right_cancel₀ hQ₀ h0).symm
  -- the linear terms
  have h1G := congrArg (fun f => ((PowerSeries.coeff 1 (Θ f) :
    localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ)) hGR
  have h1P := congrArg (fun f => ((PowerSeries.coeff 1 (Θ f) :
    localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ)) hPQR
  have hmul : ∀ φ ψ : PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
      PowerSeries.coeff 1 (φ * ψ) = PowerSeries.constantCoeff φ * PowerSeries.coeff 1 ψ +
        PowerSeries.coeff 1 φ * PowerSeries.constantCoeff ψ := fun φ ψ => by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
      Finset.Nat.antidiagonal_zero, Finset.sum_map, Finset.sum_singleton]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [hΘv, map_zero, coeff_one_aeval_powerSeries i v hv1, hvi1] at h1G h1P
  simp only [map_mul, hΘv, hmul, coeff_one_aeval_powerSeries i v hv1, hvi1, hcc] at h1P
  simp only [Subalgebra.coe_one, Subalgebra.coe_zero, hval, ha0, MulMemClass.coe_mul,
    AddMemClass.coe_add] at h1G h1P
  unfold exchangeJac
  linear_combination (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀])
      (MvPolynomial.pderiv none P) - T ^ q * MvPolynomial.aeval
        (exchangePt i (etalePoint C θ) ![w₀, θ₀]) (MvPolynomial.pderiv none Q)) * h1G -
    MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) (MvPolynomial.pderiv none G) * h1P

/-- **The linear term of `T^q - a`.** In the setting of `isGaussDominant_taylorMap`, let
`a_1 ∈ B` be the linear coefficient of `Θ(a)`. Then `|a_1| |x| = σ`, the Jacobian determinant
of `(G, P - T^q Q)` at the exchange point `x_q` is `-a_1 Q(x_q) G_Y(x_q)` and
`T^q - a = -a_1 x - x^2 r_2` with `r_2 ∈ R''`, where `x = z_i - w_0`. -/
theorem exists_sub_eq_linear (hz : ∀ j, absVal (C.coord j) ≤ 1) (hθ : absVal θ ≤ 1)
    (hT : absVal T ≤ 1) (hw : absVal (w₀ - C.coord i) < 1) (hθ₀ : absVal (θ₀ - θ) < 1)
    {g : Polynomial (MvPolynomial C.Idx k)}
    (hG : MvPolynomial.aeval (etalePoint C θ) (polyOption g) = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint C θ)
      (MvPolynomial.pderiv none (polyOption g))) = 1)
    (Θ : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →ₐ[k]
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))))
    (hΘj : ∀ j, j ≠ i → ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord j → (b : HahnSeries ℝ κ) = C.coord j →
          Θ f = PowerSeries.C b)
    (hΘi : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord i → (b : HahnSeries ℝ κ) = w₀ →
          Θ f = PowerSeries.C b + PowerSeries.X)
    (hΘθ : ∀ f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))),
        (f : HahnSeries ℝ κ) = θ →
          ((PowerSeries.constantCoeff (Θ f) : localRing (Algebra.adjoin k
            ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ) = θ₀)
    (hΘ : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) (n : ℕ),
        absVal (∑ m ∈ Finset.range n, (↑(PowerSeries.coeff m (Θ f)) : HahnSeries ℝ κ) *
          (C.coord i - w₀) ^ m - (f : HahnSeries ℝ κ)) ≤ absVal (C.coord i - w₀) ^ n)
    (a : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {P Q : MvPolynomial (Option C.Idx) k} {q : ℕ} {ω : ℝ≥0}
    (hPQ : MvPolynomial.aeval (etalePoint C θ) P =
      (a : HahnSeries ℝ κ) * MvPolynomial.aeval (etalePoint C θ) Q)
    (hPQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ q * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hQ₀ : absVal (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1)
    (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2)
    (hσ0 : 0 < absVal (T ^ q - (a : HahnSeries ℝ κ)))
    (hb : ω * absVal (C.coord i - w₀) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ))) :
    ∃ a₁ ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)),
      absVal a₁ * absVal (C.coord i - w₀) = absVal (T ^ q - (a : HahnSeries ℝ κ)) ∧
      exchangeJac i (exchangePt i (etalePoint C θ) ![w₀, θ₀]) (T ^ q) (polyOption g) P Q =
        -(a₁ * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q *
          MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀])
            (MvPolynomial.pderiv none (polyOption g))) ∧
      ∃ r ∈ taylorRing C θ T w₀ θ₀,
        T ^ q - (a : HahnSeries ℝ κ) = -(a₁ * (C.coord i - w₀)) - (C.coord i - w₀) ^ 2 * r := by
  have hTB : T ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _)))
  obtain ⟨hc, hD⟩ := isGaussDominant_taylorMap hz hθ hT hw hθ₀ Θ hΘj hΘi hΘθ hΘ a hPQ hPQ₀ hQ₀
    (⟨T, hTB⟩ ^ q) (SubmonoidClass.coe_pow _ _) hσ hσ0 hb
  refine ⟨(↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ), (PowerSeries.coeff 1 (Θ a)).2, ?_,
    exchangeJac_taylorMap Θ hΘj hΘi hΘθ a hG hPQ hPQ₀ fun h0 => by simp [h0] at hQ₀, ?_⟩
  · have h := hD.eq
    have hco : PowerSeries.coeff 1 (PowerSeries.C (⟨T, hTB⟩ ^ q) - Θ a) =
        -PowerSeries.coeff 1 (Θ a) := by
      rw [map_sub, PowerSeries.coeff_C]
      simp
    rw [hco, pow_one, Valuation.comap_apply, map_neg, Valuation.map_neg] at h
    exact h
  · obtain ⟨r, hr, he⟩ := exists_sub_truncEval_eq_mul hz hθ hT hw hθ₀ hG hGY Θ hΘj hΘi hΘ
      (M := 2) (by norm_num) (RingHom.id _) 0 (Polynomial.C a)
    refine ⟨r, hr, ?_⟩
    have hcv : ((↑(PowerSeries.coeff 0 (Θ a)) : HahnSeries ℝ κ)) = T ^ q := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
      exact SubmonoidClass.coe_pow _ _
    rw [truncEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, Polynomial.eval₂_C,
      Polynomial.eval₂_C] at he
    change (a : HahnSeries ℝ κ) - ((↑(PowerSeries.coeff 0 (Θ a)) : HahnSeries ℝ κ) *
      (C.coord i - w₀) ^ 0 + (↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ) *
        (C.coord i - w₀) ^ 1) = (C.coord i - w₀) ^ 2 * r at he
    rw [hcv, pow_zero, pow_one, mul_one] at he
    linear_combination -he

end Remainder

end Singularity.Monomialization
