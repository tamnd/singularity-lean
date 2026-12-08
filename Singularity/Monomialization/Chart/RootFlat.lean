/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Singularity.Algebra.EtalePair
import Singularity.Algebra.FlatLocal
import Singularity.Monomialization.Chart.NewtonIterates
import Singularity.Monomialization.Chart.Regular

/-!
# Flatness of the local ring at the root of a unit Hensel datum

Step 1 of the proof of Proposition 13.3.4 of Volume 10 of the handbook. Let `R = R_A` be the ring of a chart, the local ring of a `k`-subalgebra `A ⊆ Ω` with `|a| ≤ 1` on `A` (Definition 13.1.3). Let `H` be a unit Hensel datum over `R` with root `Z`, and let `R'` be the local ring at the centre of `R[Z]`. Assume that every polynomial over `R` vanishing at `Z` becomes a multiple of `H` after multiplication by some nonzero element of `R`. In the descent of 13.3.4 this holds because `deg H = [K(Z) : K]`. Then `R → R'` is faithfully flat. So `R' ∩ Frac R = R`, and an element of `R` that is a combination of elements `v_i ∈ R` with coefficients in `R'` is a combination of the `v_i` with coefficients in `R` [Mat, Theorem 7.5].

## Main results

* `mem_adjoin_insert_iff`: the elements of `R[Z]` are the `p(Z)` with `p` a polynomial over `R`.
* `faithfullyFlat_localRing_adjoin_insert`: `R → R'` is faithfully flat.
* `div_mem_of_div_mem_localRing_adjoin_insert`: `R' ∩ Frac R = R`.
* `exists_eq_sum_of_eq_sum_localRing_adjoin_insert`: the contraction of finitely generated ideals.

## Departure from the book

The book shows that `S = (R[X]/(H))_{(m_R, X)}` is flat over `R` by the local flatness criterion [Mat, Theorem 22.5], and that the map `S → R'` sending `X` to `Z` is an isomorphism. Here the ring `E = R[X][1/H']/(H)` is étale over `R`, hence flat (`Singularity.Algebra.EtalePair.flat`). The map `E → R'` sending `X` to `Z` is injective, since `E` is torsion free over `R` and the hypothesis on `H` kills its kernel modulo torsion, and `R'` is a localization of `E`. So `R'` is flat over `R`, and faithfully flat since `R → R'` is a local homomorphism [Mat, Theorem 7.2].
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Adjoin

variable {R : Subalgebra k (HahnSeries ℝ κ)} {Z : HahnSeries ℝ κ}

/-- The elements of `R[Z]` are the values `p(Z)` of the polynomials `p` over `R`. -/
theorem mem_adjoin_insert_iff {x : HahnSeries ℝ κ} :
    x ∈ Algebra.adjoin k (insert Z (R : Set (HahnSeries ℝ κ))) ↔ ∃ p : R[X], aeval Z p = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · exact ⟨X, aeval_X _⟩
      · exact ⟨C ⟨x, hx⟩, by rw [aeval_C]; rfl⟩
    | algebraMap c => exact ⟨C (algebraMap k R c), by rw [aeval_C]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, map_mul _ _ _⟩
  · rintro ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ a.2))
        (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

/-- `p(Z)` for `p` over `R` is the value at `Z` of `p` mapped into `Ω`. -/
theorem aeval_eq_eval_map (p : R[X]) :
    aeval Z p = (p.map (algebraMap R (HahnSeries ℝ κ))).eval Z := by
  rw [aeval_def, eval_map]

/-- If `|g(0)| = 1`, `|x| < 1` and the coefficients of `g` have absolute value at most `1`, then `|g(x)| = 1`. -/
theorem absVal_eval_eq_one {g : (HahnSeries ℝ κ)[X]}
    (hg : ∀ i, g.coeff i ∈ (absVal (κ := κ)).integer) (h0 : absVal (g.eval 0) = 1)
    {x : HahnSeries ℝ κ} (hx : absVal x < 1) : absVal (g.eval x) = 1 := by
  have h := absVal_eval_sub_eval_le g hg (y := 0) hx.le (by simp)
  rw [sub_zero] at h
  rw [← h0]
  exact Valuation.map_eq_of_sub_lt _ (h.trans_lt (hx.trans_eq h0.symm))

/-- If `|f| ≤ 1` on `R` and `|Z| ≤ 1`, then `|f| ≤ 1` on `R[Z]`. -/
theorem absVal_le_one_of_mem_adjoin_insert (hR : ∀ x ∈ R, absVal x ≤ 1) (hZ : absVal Z ≤ 1)
    {x : HahnSeries ℝ κ} (hx : x ∈ Algebra.adjoin k (insert Z (R : Set (HahnSeries ℝ κ)))) :
    absVal x ≤ 1 := by
  obtain ⟨p, rfl⟩ := mem_adjoin_insert_iff.1 hx
  set q := p.map (algebraMap R (HahnSeries ℝ κ))
  have hint : ∀ i, q.coeff i ∈ (absVal (κ := κ)).integer := fun i => by
    rw [coeff_map]
    exact hR _ (p.coeff i).2
  have h := absVal_eval_sub_eval_le q hint (y := 0) hZ (by simp)
  rw [sub_zero] at h
  rw [aeval_eq_eval_map, ← sub_add_cancel (q.eval Z) (q.eval 0)]
  refine absVal.map_add_le (h.trans hZ) ?_
  rw [← coeff_zero_eq_eval_zero]
  exact hint 0

/-- `R ⊆ R'`, for `R'` the local ring at the centre of `R[Z]`. -/
theorem le_localRing_adjoin_insert :
    R ≤ localRing (Algebra.adjoin k (insert Z (R : Set (HahnSeries ℝ κ)))) := fun _ hx =>
  mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))

end Adjoin

section RootFlat

variable {A : Subalgebra k (HahnSeries ℝ κ)} {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}

/-- Step 1 of the proof of Proposition 13.3.4 of Volume 10. Let `R = R_A` with `|a| ≤ 1` on `A`, and let `Z` be the root of a unit Hensel datum `H` over `R`. Assume that for each polynomial `p` over `R` with `p(Z) = 0` there are `c ∈ R \ {0}` and `q` over `R` with `c p = H q`. Then the inclusion of `R` into the local ring `R'` at the centre of `R[Z]` is faithfully flat. -/
theorem faithfullyFlat_localRing_adjoin_insert (hA : ∀ a ∈ A, absVal a ≤ 1)
    (hH : IsUnitHenselDatumRoot (localRing A) H Z)
    (hdvd : ∀ p : (HahnSeries ℝ κ)[X], (∀ i, p.coeff i ∈ localRing A) → p.eval Z = 0 →
      ∃ c ∈ localRing A, c ≠ 0 ∧ ∃ q : (HahnSeries ℝ κ)[X], (∀ i, q.coeff i ∈ localRing A) ∧
        C c * p = H * q) :
    RingHom.FaithfullyFlat
      (Subalgebra.inclusion (le_localRing_adjoin_insert (R := localRing A) (Z := Z)) :
      localRing A →+*
        localRing (Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ))))) := by
  set B := Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ)))
  obtain ⟨⟨hcoeff, -, hH1⟩, hHZ, hZ1⟩ := hH
  have hB : ∀ x ∈ B, absVal x ≤ 1 := fun _ hx => absVal_le_one_of_mem_adjoin_insert
    (fun _ hy => absVal_le_one_of_mem_localRing hA hy) hZ1.le hx
  have hle : localRing A ≤ localRing B := le_localRing_adjoin_insert
  let : Algebra (localRing A) (localRing B) :=
    (Subalgebra.inclusion hle : localRing A →+* localRing B).toAlgebra
  have hZR' : Z ∈ localRing B := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  set Z' : localRing B := ⟨Z, hZR'⟩
  have hcoe : ∀ p : (localRing A)[X],
      ((aeval Z' p : localRing B) : HahnSeries ℝ κ) = aeval Z p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
  -- the étale pair `(H, H')` over `R`
  obtain ⟨Hr, hHr⟩ := exists_map_eq hcoeff
  let P : Singularity.Algebra.EtalePair (localRing A) := ⟨Hr, derivative Hr, ⟨1, 0, 1, by ring⟩⟩
  have hint : ∀ i, H.coeff i ∈ (absVal (κ := κ)).integer := fun i =>
    absVal_le_one_of_mem_localRing hA (hcoeff i)
  have hmap : P.HasMap Z' := by
    refine ⟨Subtype.ext ?_, ?_⟩
    · show ((aeval Z' Hr : localRing B) : HahnSeries ℝ κ) = 0
      rw [hcoe, aeval_eq_eval_map, hHr, hHZ]
    · show IsUnit (aeval Z' (derivative Hr))
      rw [isUnit_localRing_iff hB, hcoe, aeval_eq_eval_map, ← derivative_map, hHr]
      exact absVal_eval_eq_one (coeff_derivative_mem_integer hint) hH1 hZ1
  set φ := P.lift Z' hmap
  have hφX : ∀ p : (localRing A)[X], φ (aeval P.X p) = aeval Z' p := fun p => by
    rw [← Polynomial.aeval_algHom_apply, P.lift_X]
  -- `φ` is injective, since `E` is torsion free over `R`
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨p, m, rfl⟩ := P.exists_eq_mul_pow e
    have hu : φ (aeval P.X P.g) * φ P.invG = 1 := by
      rw [← map_mul, P.aeval_X_g_mul_invG, map_one]
    have hp : aeval Z' p = 0 := by
      rw [map_mul, map_pow, hφX] at he
      exact (mul_eq_zero.1 he).resolve_right (pow_ne_zero _ (right_ne_zero_of_mul_eq_one hu))
    have hp' : (p.map (algebraMap (localRing A) (HahnSeries ℝ κ))).eval Z = 0 := by
      rw [← aeval_eq_eval_map, ← hcoe, hp]
      rfl
    obtain ⟨c, hc, hc0, q, hq, hpq⟩ :=
      hdvd _ (fun i => by rw [coeff_map]; exact (p.coeff i).2) hp'
    obtain ⟨qr, rfl⟩ := exists_map_eq hq
    have hpq' : C (⟨c, hc⟩ : localRing A) * p = Hr * qr := by
      apply map_injective (algebraMap (localRing A) (HahnSeries ℝ κ)) Subtype.val_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hHr, ← hpq]
      rfl
    have hf : aeval P.X Hr = 0 := P.aeval_X_f
    have hcX : (⟨c, hc⟩ : localRing A) • aeval P.X p = 0 := by
      rw [Algebra.smul_def, ← aeval_C P.X, ← map_mul, hpq', map_mul, hf, zero_mul]
    have hc0' : (⟨c, hc⟩ : localRing A) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := P.Ring)
      (mem_nonZeroDivisors_of_ne_zero hc0')
    exact hreg (show (⟨c, hc⟩ : localRing A) • (aeval P.X p * P.invG ^ m) =
        (⟨c, hc⟩ : localRing A) • 0 by
      rw [smul_zero, ← smul_mul_assoc, hcX, zero_mul])
  -- `R'` is a localization of `E`
  let : Algebra P.Ring (localRing B) := φ.toRingHom.toAlgebra
  let M : Submonoid P.Ring := (IsUnit.submonoid (localRing B)).comap φ.toRingHom
  have hloc : IsLocalization M (localRing B) := by
    rw [isLocalization_iff]
    refine ⟨fun y => (IsUnit.mem_submonoid_iff _).1 y.2, fun z => ?_,
      fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
    obtain ⟨a, ha, s, hs, hs1, hz⟩ := mem_localRing.1 z.2
    obtain ⟨pa, rfl⟩ := mem_adjoin_insert_iff.1 ha
    obtain ⟨ps, rfl⟩ := mem_adjoin_insert_iff.1 hs
    have hs0 : aeval Z ps ≠ 0 := fun h => by simp [h] at hs1
    have hmem : aeval P.X ps ∈ M := by
      show φ (aeval P.X ps) ∈ IsUnit.submonoid (localRing B)
      rw [IsUnit.mem_submonoid_iff, hφX, isUnit_localRing_iff hB, hcoe]
      exact hs1
    refine ⟨⟨aeval P.X pa, ⟨aeval P.X ps, hmem⟩⟩, ?_⟩
    show z * φ (aeval P.X ps) = φ (aeval P.X pa)
    rw [hφX, hφX]
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hcoe, hcoe, hz, div_mul_cancel₀ _ hs0]
  -- flatness
  have hP : (algebraMap (localRing A) P.Ring).Flat := RingHom.flat_algebraMap_iff.2 P.flat
  have hφ : (algebraMap P.Ring (localRing B)).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (localRing B) M)
  have hcomp : (Subalgebra.inclusion hle : localRing A →+* localRing B) =
      (algebraMap P.Ring (localRing B)).comp (algebraMap (localRing A) P.Ring) :=
    RingHom.ext fun r => (φ.commutes r).symm
  have hflat : (Subalgebra.inclusion hle : localRing A →+* localRing B).Flat := by
    rw [hcomp]
    exact RingHom.Flat.comp hP hφ
  -- faithful flatness, since `R → R'` is local
  have : IsLocalRing (localRing A) := isLocalRing_localRing hA
  have : IsLocalRing (localRing B) := isLocalRing_localRing hB
  have : Module.Flat (localRing A) (localRing B) := hflat
  have : IsLocalHom (algebraMap (localRing A) (localRing B)) := ⟨fun a ha => by
    rw [isUnit_localRing_iff hB] at ha
    exact (isUnit_localRing_iff hA).2 ha⟩
  exact (Singularity.Algebra.faithfullyFlat_and_injective_of_flat_of_isLocalHom
    (localRing A) (localRing B)).1

/-- Step 2 of the proof of Proposition 13.3.4 of Volume 10, the contraction of ideals [Mat, Theorem 7.5]. Under the hypotheses of `faithfullyFlat_localRing_adjoin_insert`, let `f ∈ R` and `v_i ∈ R` with `f = Σ a_i v_i` for some `a_i ∈ R'`. Then `f = Σ b_i v_i` for some `b_i ∈ R`. -/
theorem exists_eq_sum_of_eq_sum_localRing_adjoin_insert (hA : ∀ a ∈ A, absVal a ≤ 1)
    (hH : IsUnitHenselDatumRoot (localRing A) H Z)
    (hdvd : ∀ p : (HahnSeries ℝ κ)[X], (∀ i, p.coeff i ∈ localRing A) → p.eval Z = 0 →
      ∃ c ∈ localRing A, c ≠ 0 ∧ ∃ q : (HahnSeries ℝ κ)[X], (∀ i, q.coeff i ∈ localRing A) ∧
        C c * p = H * q)
    {ι : Type*} [Fintype ι] {v : ι → HahnSeries ℝ κ} (hv : ∀ i, v i ∈ localRing A)
    {f : HahnSeries ℝ κ} (hf : f ∈ localRing A) {a : ι → HahnSeries ℝ κ}
    (ha : ∀ i, a i ∈ localRing (Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ)))))
    (hfa : f = ∑ i, a i * v i) :
    ∃ b : ι → HahnSeries ℝ κ, (∀ i, b i ∈ localRing A) ∧ f = ∑ i, b i * v i := by
  set B := Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ)))
  have hle : localRing A ≤ localRing B := le_localRing_adjoin_insert
  have hff := faithfullyFlat_localRing_adjoin_insert hA hH hdvd
  let : Algebra (localRing A) (localRing B) :=
    (Subalgebra.inclusion hle : localRing A →+* localRing B).toAlgebra
  have : Module.FaithfullyFlat (localRing A) (localRing B) := hff
  let v' : ι → localRing A := fun i => ⟨v i, hv i⟩
  have hI := Ideal.comap_map_eq_self_of_faithfullyFlat (B := localRing B)
    (Ideal.span (Set.range v'))
  have hmem : (⟨f, hf⟩ : localRing A) ∈ Ideal.span (Set.range v') := by
    rw [← hI, Ideal.mem_comap]
    have : algebraMap (localRing A) (localRing B) ⟨f, hf⟩ =
        ∑ i, (⟨a i, ha i⟩ : localRing B) * algebraMap (localRing A) (localRing B) (v' i) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hfa
    rw [this]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun i => b i, fun i => (b i).2, ?_⟩
  have h := congrArg Subtype.val hb
  rw [AddSubmonoidClass.coe_finsetSum] at h
  exact h.symm

/-- Step 2 of the proof of Proposition 13.3.4 of Volume 10, `R' ∩ Frac R = R`. Under the hypotheses of `faithfullyFlat_localRing_adjoin_insert`, if `g, h ∈ R` with `h ≠ 0` and `g / h ∈ R'`, then `g / h ∈ R`. -/
theorem div_mem_of_div_mem_localRing_adjoin_insert (hA : ∀ a ∈ A, absVal a ≤ 1)
    (hH : IsUnitHenselDatumRoot (localRing A) H Z)
    (hdvd : ∀ p : (HahnSeries ℝ κ)[X], (∀ i, p.coeff i ∈ localRing A) → p.eval Z = 0 →
      ∃ c ∈ localRing A, c ≠ 0 ∧ ∃ q : (HahnSeries ℝ κ)[X], (∀ i, q.coeff i ∈ localRing A) ∧
        C c * p = H * q)
    {g h : HahnSeries ℝ κ} (hg : g ∈ localRing A) (hh : h ∈ localRing A) (h0 : h ≠ 0)
    (hgh : g / h ∈ localRing (Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ))))) :
    g / h ∈ localRing A := by
  obtain ⟨b, hb, hgb⟩ := exists_eq_sum_of_eq_sum_localRing_adjoin_insert hA hH hdvd
    (ι := Unit) (v := fun _ => h) (fun _ => hh) hg (a := fun _ => g / h) (fun _ => hgh)
    (by rw [Fintype.sum_unique, div_mul_cancel₀ _ h0])
  rw [Fintype.sum_unique] at hgb
  rw [← (eq_div_iff h0).2 hgb.symm]
  exact hb _

end RootFlat

end Singularity.Monomialization
