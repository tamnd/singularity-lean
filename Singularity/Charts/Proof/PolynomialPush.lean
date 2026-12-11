/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankZeroTight
import Singularity.Charts.Proof.Push

/-!
# The moves keep polynomial models

Item SC7d of the proof of Statement C (Section 21.3 of Volume 10). The push of moves 1 to 5 builds the formal flows of the new configuration `X'` in two ways: by transporting old formal flows along a `k`-embedding `Q`, and as new formal flows on a Gauss extension. Both keep hypothesis (H5''), polynomial models (`Charts.FormalFlow.IsPolynomialModel`). So the corank step can be stated for configurations with polynomial models, through Hensel pushes (`Charts.Configuration.IsAlgPushOf`): `Charts.PolynomialPushStepK₀`. With the corank `0` case it gives conclusions in every corank (`Charts.polynomialConclusions_of_step`); for ground-fixing flows over a perfect field the corank `0` case is proved, so the step alone suffices (`Charts.polynomialConclusions_of_pushStep`).

**Transport.** Let `(t, θ, P)` be a polynomial model of a formal flow `α` of `L`, and `Q` a `k`-embedding of `L` into `Ω` that keeps `|·| ≤ 1` on `k[t, θ]` and keeps the elements of `k[t, θ]` of absolute value `1` at absolute value `1`. `Q` need not be isometric. If the coefficients of `α'(Q f)` are the images under `Q` of those of `α(f)`, then `(Q t, Q θ, P)` is a polynomial model of `α'` (`Charts.FormalFlow.IsPolynomialModel.map`). Indeed `Q` maps `k[t, θ]` onto `k[Q t, Q θ]` and its local ring into the local ring of `k[Q t, Q θ]`, `P(Q t, Q θ) = Q(P(t, θ)) = 0`, `|∂_Y P(Q t, Q θ)| = |Q(∂_Y P(t, θ))| = 1`, and `Q(L) = k(Q t, Q θ)`.

**Gauss extension.** Let `b` be a Gauss tuple over `L` with radii at most `1`, and `α'` a formal flow of `L(b)` that agrees with `α` coefficientwise on `L`. If the images `α'(b_j)` are polynomials in `X` over the local ring of `k[t, b, θ]`, then `(t ⊕ b, θ, P)` is a polynomial model of `α'` (`Charts.FormalFlow.IsPolynomialModel.adjoinTuple`).

**Separability.** In both cases separability comes from the root: if `P(t, θ) = 0` and `∂_Y P(t, θ) ≠ 0`, then `θ` is a simple root of the image of `P` over `k(t)`, so `k(t, θ)` is separable over `k(t)` (`Charts.isSeparable_of_eval₂_derivative_ne_zero`).

## Main definitions and results

* `Charts.isSeparable_of_eval₂_derivative_ne_zero`: a simple root `θ` of a polynomial over `k[t]` makes `k(t, θ)` separable over `k(t)`.
* `Charts.FormalFlow.IsPolynomialModel.map`: **SC7d-a**, transport of a polynomial model along an embedding.
* `Charts.FormalFlow.IsPolynomialModel.adjoinTuple`: **SC7d-b**, a polynomial model on a Gauss extension.
* `Charts.PolynomialPushStepK₀`, `Charts.polynomialConclusions_of_step`: **SC7d-c**, the corank step for configurations with polynomial models, and the induction on the corank.
* `Charts.polynomialConclusions_of_pushStep`: over a perfect field, `Charts.PolynomialPushStepK₀` for ground-fixing flows gives conclusions in every corank.
-/

open NNReal Polynomial

open scoped IntermediateField

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Polynomials over `k[T]` -/

/-- The value at `(t, θ)` of a polynomial over `k[T]` lies in `k[t, θ]`. -/
theorem eval₂_mem_adjoin {ι : Type*} (P : Polynomial (MvPolynomial ι k))
    (t : ι → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ) :
    P.eval₂ (MvPolynomial.aeval t).toRingHom θ ∈ Algebra.adjoin k (insert θ (Set.range t)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact AlgHom.mem_range_self _ _

/-- Evaluation of a polynomial over `k[T]` commutes with `k`-algebra maps:
`P(φ s, φ x) = φ(P(s, x))`. -/
theorem eval₂_aeval_map {ι : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (φ : A →ₐ[k] B) (P : Polynomial (MvPolynomial ι k)) (s : ι → A) (x : A) :
    P.eval₂ (MvPolynomial.aeval fun i => φ (s i)).toRingHom (φ x) =
      φ (P.eval₂ (MvPolynomial.aeval s).toRingHom x) := by
  rw [← MvPolynomial.comp_aeval]
  exact (Polynomial.hom_eval₂ P (MvPolynomial.aeval s).toRingHom φ.toRingHom x).symm

/-- **Separability from a simple root.** If `θ` is a root of a polynomial `P` over `k[T]` at `t`, with `∂_Y P(t, θ) ≠ 0`, then every element of `k(t, θ)` is separable over `k(t)`. -/
theorem isSeparable_of_eval₂_derivative_ne_zero {ι : Type*} (P : Polynomial (MvPolynomial ι k))
    (t : ι → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ)
    (h0 : P.eval₂ (MvPolynomial.aeval t).toRingHom θ = 0)
    (h1 : P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom θ ≠ 0) {f : HahnSeries ℝ κ}
    (hf : f ∈ IntermediateField.adjoin k (insert θ (Set.range t))) :
    IsSeparable (IntermediateField.adjoin k (Set.range t)) f := by
  set K := IntermediateField.adjoin k (Set.range t) with hK
  let tK : ι → K := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hcomp : (algebraMap K (HahnSeries ℝ κ)).comp (MvPolynomial.aeval tK).toRingHom =
      (MvPolynomial.aeval t).toRingHom :=
    RingHom.ext fun x => MvPolynomial.comp_aeval_apply (f := tK) (φ := K.val) (p := x)
  have hev : ∀ R : Polynomial (MvPolynomial ι k),
      aeval θ (R.map (MvPolynomial.aeval tK).toRingHom) =
        R.eval₂ (MvPolynomial.aeval t).toRingHom θ := fun R => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  have hG0 : aeval θ (P.map (MvPolynomial.aeval tK).toRingHom) = 0 := by rw [hev]; exact h0
  have hG1 : aeval θ (derivative (P.map (MvPolynomial.aeval tK).toRingHom)) ≠ 0 := by
    rw [Polynomial.derivative_map, hev]; exact h1
  have hGne : P.map (MvPolynomial.aeval tK).toRingHom ≠ 0 := fun h =>
    hG1 (by rw [h, derivative_zero, map_zero])
  have hint : IsIntegral K θ := IsAlgebraic.isIntegral ⟨_, hGne, hG0⟩
  have hsepθ : IsSeparable K θ := by
    refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2
      fun h => hG1 ?_
    obtain ⟨q, hq⟩ := minpoly.dvd K θ hG0
    rw [hq, derivative_mul, h, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hsep : Algebra.IsSeparable K K⟮θ⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K _).2 hsepθ
  have hf' : f ∈ K⟮θ⟯ := by
    refine (IntermediateField.adjoin_le_iff.2 ?_ :
      IntermediateField.adjoin k (insert θ (Set.range t)) ≤ K⟮θ⟯.restrictScalars k) hf
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact K⟮θ⟯.algebraMap_mem (tK i)
  have h := Algebra.IsSeparable.isSeparable K (⟨f, hf'⟩ : K⟮θ⟯)
  rwa [IsSeparable, IntermediateField.minpoly_eq] at h

/-! ### Images of adjoined algebras under an embedding -/

/-- If `S ⊆ L` and a `k`-embedding `Q` of `L` maps `S` into a subalgebra `M`, then it maps the elements of `k[S]` into `M`. -/
theorem map_mem_of_mem_algebraAdjoin {L : IntermediateField k (HahnSeries ℝ κ)}
    {S : Set (HahnSeries ℝ κ)} (hS : S ⊆ L) (Q : L →ₐ[k] HahnSeries ℝ κ)
    {M : Subalgebra k (HahnSeries ℝ κ)} (hQ : ∀ x (hx : x ∈ S), Q ⟨x, hS hx⟩ ∈ M) (f : L)
    (hf : (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k S) : Q f ∈ M := by
  have hAL : Algebra.adjoin k S ≤ L.toSubalgebra := Algebra.adjoin_le hS
  have key : ∀ x (hx : x ∈ Algebra.adjoin k S), Q ⟨x, hAL hx⟩ ∈ M := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hQ x hx
    | algebraMap r =>
      rw [show (⟨algebraMap k _ r, hAL (Subalgebra.algebraMap_mem _ r)⟩ : L) =
        algebraMap k L r from rfl, Q.commutes]
      exact M.algebraMap_mem r
    | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, hAL (add_mem hx hy)⟩ : L) = ⟨x, hAL hx⟩ + ⟨y, hAL hy⟩ from rfl, map_add]
      exact M.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [show (⟨x * y, hAL (mul_mem hx hy)⟩ : L) = ⟨x, hAL hx⟩ * ⟨y, hAL hy⟩ from rfl, map_mul]
      exact M.mul_mem ihx ihy
  exact key f hf

/-- If `S ⊆ L` and a `k`-embedding `Q` of `L` maps `S` into a subfield `M`, then it maps the elements of `k(S)` into `M`. -/
theorem map_mem_of_mem_adjoin {L : IntermediateField k (HahnSeries ℝ κ)}
    {S : Set (HahnSeries ℝ κ)} (hS : S ⊆ L) (Q : L →ₐ[k] HahnSeries ℝ κ)
    {M : IntermediateField k (HahnSeries ℝ κ)} (hQ : ∀ x (hx : x ∈ S), Q ⟨x, hS hx⟩ ∈ M) (f : L)
    (hf : (f : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k S) : Q f ∈ M := by
  have hAL : IntermediateField.adjoin k S ≤ L := IntermediateField.adjoin_le_iff.2 hS
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin k S), Q ⟨x, hAL hx⟩ ∈ M := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hQ x hx
    | algebraMap r =>
      rw [show (⟨algebraMap k _ r, hAL (IntermediateField.algebraMap_mem _ r)⟩ : L) =
        algebraMap k L r from rfl, Q.commutes]
      exact M.algebraMap_mem r
    | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, hAL (add_mem hx hy)⟩ : L) = ⟨x, hAL hx⟩ + ⟨y, hAL hy⟩ from rfl, map_add]
      exact M.add_mem ihx ihy
    | inv x hx ihx =>
      rw [show (⟨x⁻¹, hAL (inv_mem hx)⟩ : L) = (⟨x, hAL hx⟩ : L)⁻¹ from rfl, map_inv₀]
      exact M.inv_mem ihx
    | mul x y hx hy ihx ihy =>
      rw [show (⟨x * y, hAL (mul_mem hx hy)⟩ : L) = ⟨x, hAL hx⟩ * ⟨y, hAL hy⟩ from rfl, map_mul]
      exact M.mul_mem ihx ihy
  exact key f hf

/-! ### Transport and Gauss extension -/

namespace FormalFlow.IsPolynomialModel

variable {L : IntermediateField k (HahnSeries ℝ κ)} {F : FormalFlow L} {D : ℕ}
  {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ} {P : Polynomial (MvPolynomial (Fin D) k)}

/-- The entries `t_i` of a polynomial model lie in `L = k(t, θ)`. -/
theorem mem_t (hF : F.IsPolynomialModel t θ P) (i : Fin D) : t i ∈ L := by
  rw [hF.2.1]
  exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- The element `θ` of a polynomial model lies in `L = k(t, θ)`. -/
theorem mem_θ (hF : F.IsPolynomialModel t θ P) : θ ∈ L := by
  rw [hF.2.1]
  exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

/-- **SC7d-a, transport.** Let `(t, θ, P)` be a polynomial model of the formal flow `α` of `L`, and `Q` a `k`-embedding of `L` with `L' = Q(L)` that keeps `|·| ≤ 1` on `k[t, θ]` and keeps the elements of `k[t, θ]` of absolute value `1` at absolute value `1`. If the formal flow `α'` of `L'` has `coeff_e α'(Q f) = Q(coeff_e α(f))`, then `(Q t, Q θ, P)` is a polynomial model of `α'`. -/
theorem map {L' : IntermediateField k (HahnSeries ℝ κ)} {F' : FormalFlow L'}
    (hF : F.IsPolynomialModel t θ P) (Q : L →ₐ[k] HahnSeries ℝ κ) (hL' : L' = Q.fieldRange)
    (hcoeff : ∀ (f : L) e, seriesCoeff L' F'.toAlgHom e (Q f) =
      Q (PowerSeries.coeff e (F.toAlgHom f)))
    (hball : ∀ f : L, (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) →
      absVal (Q f) ≤ 1)
    (hunit : ∀ f : L, (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) →
      absVal (f : HahnSeries ℝ κ) = 1 → absVal (Q f) = 1) :
    F'.IsPolynomialModel (fun i => Q ⟨t i, hF.mem_t i⟩) (Q ⟨θ, hF.mem_θ⟩) P := by
  obtain ⟨hPm, hL, -, -, -, h0, h1, hc⟩ := id hF
  have hSL : insert θ (Set.range t) ⊆ L := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [hF.mem_θ, hF.mem_t i]
  have hAL : ∀ x ∈ Algebra.adjoin k (insert θ (Set.range t)), x ∈ L := fun x hx => by
    rw [hL]; exact IntermediateField.algebra_adjoin_le_adjoin k _ hx
  -- `Q` maps `k[t, θ]` into `k[Q t, Q θ]` and its local ring into the local ring of `k[Q t, Q θ]`.
  have hQA : ∀ f : L, (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) →
      Q f ∈ Algebra.adjoin k (insert (Q ⟨θ, hF.mem_θ⟩)
        (Set.range fun i => Q ⟨t i, hF.mem_t i⟩)) := by
    refine map_mem_of_mem_algebraAdjoin hSL Q fun x hx => ?_
    rcases hx with rfl | ⟨i, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hQR : ∀ f : L, (f : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q f ∈ localRing (Algebra.adjoin k (insert (Q ⟨θ, hF.mem_θ⟩)
        (Set.range fun i => Q ⟨t i, hF.mem_t i⟩))) := by
    rintro f ⟨a, ha, s, hs, hs1, hf⟩
    have hfe : f = ⟨a, hAL a ha⟩ / ⟨s, hAL s hs⟩ := Subtype.ext hf
    rw [hfe, map_div₀]
    exact ⟨_, hQA _ ha, _, hQA _ hs, hunit _ hs hs1, rfl⟩
  -- Values at `(t, θ)` in `L`.
  have hval : ∀ R : Polynomial (MvPolynomial (Fin D) k),
      ((R.eval₂ (MvPolynomial.aeval fun i => (⟨t i, hF.mem_t i⟩ : L)).toRingHom
        ⟨θ, hF.mem_θ⟩ : L) : HahnSeries ℝ κ) = R.eval₂ (MvPolynomial.aeval t).toRingHom θ :=
    fun R => (eval₂_aeval_map L.val R _ _).symm
  have h0' : P.eval₂ (MvPolynomial.aeval fun i => Q ⟨t i, hF.mem_t i⟩).toRingHom
      (Q ⟨θ, hF.mem_θ⟩) = 0 := by
    have hz : (P.eval₂ (MvPolynomial.aeval fun i => (⟨t i, hF.mem_t i⟩ : L)).toRingHom
        ⟨θ, hF.mem_θ⟩ : L) = 0 := Subtype.ext ((hval P).trans h0)
    rw [eval₂_aeval_map Q P, hz, map_zero]
  have h1' : absVal (P.derivative.eval₂ (MvPolynomial.aeval fun i => Q ⟨t i, hF.mem_t i⟩).toRingHom
      (Q ⟨θ, hF.mem_θ⟩)) = 1 := by
    rw [eval₂_aeval_map Q]
    exact hunit _ (by rw [hval]; exact eval₂_mem_adjoin _ _ _) (by rw [hval]; exact h1)
  -- `Q(L) = k(Q t, Q θ)`.
  have hL'' : L' = IntermediateField.adjoin k
      (insert (Q ⟨θ, hF.mem_θ⟩) (Set.range fun i => Q ⟨t i, hF.mem_t i⟩)) := by
    rw [hL']
    apply le_antisymm
    · intro y hy
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      refine map_mem_of_mem_adjoin hSL Q (fun x hx => ?_) f (by rw [← hL]; exact f.2)
      rcases hx with rfl | ⟨i, rfl⟩
      · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩) <;> exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  refine ⟨hPm, hL'', fun f hf => ?_,
    fun i => hball _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)),
    hball _ (Algebra.subset_adjoin (Set.mem_insert _ _)), h0', h1', fun i => ⟨fun e => ?_, ?_⟩⟩
  · rw [hL''] at hf
    refine isSeparable_of_eval₂_derivative_ne_zero P _ _ h0' (fun h => ?_) hf
    rw [h, map_zero] at h1'
    exact zero_ne_one h1'
  · have h := (hc i).1 e
    rw [seriesCoeff, ofAmbient_of_mem (hF.mem_t i)] at h
    rw [hcoeff]
    exact hQR _ h
  · obtain ⟨N, hN⟩ := (hc i).2
    refine ⟨N, fun e he => ?_⟩
    have h := hN e he
    rw [seriesCoeff, ofAmbient_of_mem (hF.mem_t i)] at h
    rw [hcoeff, show PowerSeries.coeff e (F.toAlgHom ⟨t i, hF.mem_t i⟩) = 0 from Subtype.ext h,
      map_zero]

/-- **SC7d-b, Gauss extension.** Let `(t, θ, P)` be a polynomial model of the formal flow `α` of `L`, `b` a Gauss tuple over `L` with radii at most `1`, and `α'` a formal flow of `L(b)` that agrees with `α` coefficientwise on `L`. If the images `α'(b_j)` are polynomials in `X` with coefficients in the local ring of `k[t, b, θ]`, then `(t ⊕ b, θ, P)` is a polynomial model of `α'`. -/
theorem adjoinTuple (hF : F.IsPolynomialModel t θ P) {d : ℕ} {b : Fin d → HahnSeries ℝ κ}
    {c : Fin d → ℝ≥0} (hb : IsGaussTuple L b c) (hc1 : ∀ j, c j ≤ 1)
    {F' : FormalFlow (adjoinTuple L b)}
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L b) F'.toAlgHom e f =
      seriesCoeff L F.toAlgHom e f)
    (hb' : ∀ j, (∀ e, seriesCoeff (adjoinTuple L b) F'.toAlgHom e (b j) ∈
        localRing (Algebra.adjoin k (insert θ (Set.range (Fin.append t b))))) ∧
      ∃ N, ∀ e, N < e → seriesCoeff (adjoinTuple L b) F'.toAlgHom e (b j) = 0) :
    F'.IsPolynomialModel (Fin.append t b) θ
      (P.map (MvPolynomial.rename (Fin.castAdd d)).toRingHom) := by
  obtain ⟨hPm, hL, -, ht, hθ, h0, h1, hc⟩ := id hF
  have hcomp : (MvPolynomial.aeval (Fin.append t b)).toRingHom.comp
      (MvPolynomial.rename (Fin.castAdd d)).toRingHom = (MvPolynomial.aeval (R := k) t).toRingHom :=
    RingHom.ext fun x => by
      change MvPolynomial.aeval _ (MvPolynomial.rename _ x) = MvPolynomial.aeval t x
      rw [MvPolynomial.aeval_rename]
      exact congrArg (MvPolynomial.aeval · x) (funext fun i => Fin.append_left t b i)
  have hev : ∀ R : Polynomial (MvPolynomial (Fin D) k),
      (R.map (MvPolynomial.rename (Fin.castAdd d)).toRingHom).eval₂
        (MvPolynomial.aeval (Fin.append t b)).toRingHom θ =
        R.eval₂ (MvPolynomial.aeval t).toRingHom θ := fun R => by
    rw [Polynomial.eval₂_map, hcomp]
  have hsub : insert θ (Set.range t) ⊆ insert θ (Set.range (Fin.append t b)) :=
    Set.insert_subset_insert (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd d i, Fin.append_left t b i⟩)
  -- `L(b) = k(t, b, θ)`.
  have hLb : Charts.adjoinTuple L b =
      IntermediateField.adjoin k (insert θ (Set.range (Fin.append t b))) := by
    apply le_antisymm
    · rw [Charts.adjoinTuple, IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, hL] at hx
        exact IntermediateField.adjoin.mono k _ _ hsub hx
      · exact IntermediateField.subset_adjoin k _
          (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t b j⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact le_adjoinTuple L b hF.mem_θ
      · induction i using Fin.addCases with
        | left i => rw [SetLike.mem_coe, Fin.append_left]; exact le_adjoinTuple L b (hF.mem_t i)
        | right j => rw [SetLike.mem_coe, Fin.append_right]; exact mem_adjoinTuple L b j
  refine ⟨hPm.map _, hLb, fun f hf => ?_, fun i => ?_, hθ, by rw [hev]; exact h0,
    by rw [Polynomial.derivative_map, hev]; exact h1, fun i => ?_⟩
  · rw [hLb] at hf
    refine isSeparable_of_eval₂_derivative_ne_zero _ _ _ (by rw [hev]; exact h0) (fun h => ?_) hf
    rw [Polynomial.derivative_map, hev] at h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ht i
    | right j => rw [Fin.append_right, hb.absVal_eq j]; exact hc1 j
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      obtain ⟨hci, N, hN⟩ := hc i
      refine ⟨fun e => ?_, N, fun e he => ?_⟩
      · rw [hext _ (hF.mem_t i)]
        exact Monomialization.localRing_mono (Algebra.adjoin_mono hsub) (hci e)
      · rw [hext _ (hF.mem_t i)]
        exact hN e he
    | right j => rw [Fin.append_right]; exact hb' j

end FormalFlow.IsPolynomialModel

/-! ### The step with polynomial models -/

variable (k) in
/-- **SC7d-c, the corank step with polynomial models** (Section 21.3, Part 4, moves 1 to 5). Every configuration `X` with polynomial models and `cork(K₀) > 0` has a Hensel push `X'` (`Charts.Configuration.IsAlgPushOf`) that is again a configuration with polynomial models, with `cork(K₀') < cork(K₀)`, such that a conclusion of `X'` gives a conclusion of `X`. This is `Charts.PushStepK₀` for configurations with polynomial models. -/
def PolynomialPushStepK₀ (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → X.HasPolynomialModels →
        0 < Monomialization.corank X.K₀ →
          ∃ X' : Configuration k κ, X'.IsConfiguration (G κ) n ∧ X'.HasPolynomialModels ∧
            X.IsAlgPushOf X' ∧ Monomialization.corank X'.K₀ < Monomialization.corank X.K₀ ∧
            ((∃ S' : X'.Conclusion, S'.IsConclusion (G κ)) →
              ∃ S : X.Conclusion, S.IsConclusion (G κ))

/-- **The induction on the corank with polynomial models.** If every generic flow of the class `G` is isometric, configurations of corank `0` with polynomial models have conclusions, and `Charts.PolynomialPushStepK₀` holds, then configurations with polynomial models have conclusions in every corank. -/
theorem polynomialConclusions_of_step {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
      G κ g → IsIsometric g)
    (h₀ : PolynomialConclusionsUpToCorank k n G 0) (hstep : PolynomialPushStepK₀ k n G) :
    ∀ c, PolynomialConclusionsUpToCorank k n G c := by
  intro c
  induction c with
  | zero => exact h₀
  | succ c ih =>
    intro κ _ _ _ h0 hcard X hX hpm hc
    by_cases hle : X.corank ≤ c
    · exact ih κ h0 hcard X hX hpm hle
    · rw [hX.corank_eq_corank_K₀ (hG κ)] at hc hle
      obtain ⟨X', hX', hpm', -, hlt, hdesc⟩ := hstep κ h0 hcard X hX hpm (by omega)
      refine hdesc (ih κ h0 hcard X' hX' hpm' ?_)
      rw [hX'.corank_eq_corank_K₀ (hG κ)]
      omega

/-- **The corank step suffices.** Over a perfect field, if `Charts.PolynomialPushStepK₀` holds for ground-fixing flows, then configurations with ground-fixing flows and polynomial models have conclusions in every corank. The corank `0` case is `Charts.polynomialConclusionsUpToCorank_zero`. -/
theorem polynomialConclusions_of_pushStep {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (n : ℕ) (hstep : PolynomialPushStepK₀ k n (groundFixingFlows k)) :
    ∀ c, PolynomialConclusionsUpToCorank k n (groundFixingFlows k) c :=
  polynomialConclusions_of_step (fun _ _ _ _ hg => hg.1)
    (polynomialConclusionsUpToCorank_zero (k := k) n) hstep

end

end Singularity.Charts
