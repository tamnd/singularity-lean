/-
Copyright (c) 2026 Singularity Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Singularity.Valuation.T3PBasisValues
import Singularity.Valuation.T3CompletionPBasis
import Singularity.Valuation.T3PBasisExchange
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# Target T3: a `p`-basis with independent values

This file is a part of the proof of Target T3 (issue #673, box B4). It proves the rest of Lemma 7.3.9 and Lemma 7.3.10, parts 1 and 2, of Volume 9 of the handbook (Lemmas 6.8.1, 6.8.2 and 6.6.6). It works with a valued field `F` of rank one and characteristic `p` and its completion `F̂ = UniformSpace.Completion F`. The additive value is `logValue x = log v(x)`.

## Main definitions

* `Singularity.T3PBasisChoice.logValue`: the additive value `log v(x)` of an element of `F`.
* `Singularity.T3PBasisChoice.logValueGroup`: the group of the additive values of the nonzero elements of `F`, as a subgroup of `ℝ`.

## Main results

* `Singularity.T3PBasisChoice.exists_completion_family`: Lemma 7.2.3, part 2, as a family. Some `c_1, ..., c_d ∈ F` form a `p`-basis of `F̂`.
* `Singularity.T3PBasisChoice.exists_isPBasis_completion_linearIndependent`: Lemma 7.3.9. Some `b_1, ..., b_d ∈ F` form a `p`-basis of `F̂`, and their values are linearly independent over `ℚ`.
* `Singularity.T3PBasisChoice.exists_isPBasis_insert_of_isPBasis_completion`: Steps 2 to 5 of the proof of Lemma 7.3.10, part 1.
* `Singularity.T3PBasisChoice.exists_good_family`: Lemma 7.3.10, part 1. There are `x ∈ F^m` and `t ∈ F` such that the values of `x` are linearly independent over `ℚ`, `x, t` is a `p`-basis of `F`, and `x_1, ..., x_d` is a `p`-basis of `F̂`.
* `Singularity.T3PBasisChoice.exists_good_family_of_isIndependentModP`: Lemma 7.3.10, part 2. If the values of `y_1, ..., y_d` are independent modulo `p`, then `x` can be chosen with `x_i = y_i w_i^p`, so the classes of the values do not change.

## The proof

Lemma 7.2.3 (`Singularity.T3CompletionDegree.pBasis_completion`) gives a `p`-basis `c` of `F̂` inside `F`. Step 1 of Lemma 7.3.10 and Steps 1 to 3 of Lemma 7.3.9 are one step here: put `c_i = 1` for `d ≤ i < m`, and move all the values `ν(c_i)` inside their classes modulo `pΓ_F` to values that are linearly independent over `ℚ` (`Singularity.exists_linearIndependent_add_nsmul_real`). Rescaling by `p`-th powers keeps a `p`-basis (`Singularity.T3PBasisValues.isPBasis_image_mul_pow`). Step 2 extends `y_1, ..., y_d` to a `p`-basis of `F` (Lemma 6.2.2 of Volume 1) and makes the values of the new elements large. Steps 3 to 5 are `Singularity.T3PBasisExchange.exists_isPBasis_add_mul_family`, over the prime field. In part 2 the monomials of `y` are linearly independent over `F̂^p` by fact (F4) (`Singularity.T3CompletionDegree.linearIndependent_monomial_of_isIndependentModP`), so `y` is a `p`-basis of `F̂`.

## The scope

* The rational rank enters as the hypothesis that some `m` values are linearly independent over `ℚ`, and the bound `d ≤ m` is a hypothesis. In part 2 the handbook gets `d = s ≤ m` from Lemma 3.55.6, part 1. This file does not prove that lemma.
* The scalars `λ_i` of Steps 3 to 5 are in the prime field. One of `0` and `1` works for each `i`, so `k` need not be infinite.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3: Lemma 7.3.9 (Lemma 6.8.1) and Lemma 7.3.10 (Lemmas 6.8.2 and 6.6.6).
* The handbook, Volume 9, Sections 6.6 and 6.8: Lemmas 6.6.6, 6.8.1 and 6.8.2.
-/

open scoped NNReal

open Module Singularity.Algebra Singularity.T3CompletionDegree Singularity.T3PBasisValues

namespace Singularity

namespace T3PBasisChoice

/-! ### Transfer along a ring homomorphism -/

section Transfer

variable {p : ℕ}

/-- **Linear independence goes down along a ring homomorphism.** Let `f : K → K'` be a ring homomorphism of fields and `g` a family in `K`. If the family `f ∘ g` is linearly independent over `K'^p`, then `g` is linearly independent over `K^p`, since `f(K^p) ⊆ K'^p`. -/
theorem linearIndependent_of_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K') {ι : Type*}
    {g : ι → K} (hg : LinearIndependent (pthPowers K' p) fun i => f (g i)) :
    LinearIndependent (pthPowers K p) g := by
  rw [linearIndependent_iff'] at hg ⊢
  intro s c hsum i hi
  have h1 := hg s (fun j => ⟨f (c j), map_mem_pthPowers f (c j).2⟩) (by
    have := congrArg f hsum
    simpa [Subfield.smul_def, map_sum, map_mul] using this) i hi
  have h2 : f (c i : K) = 0 := congrArg (fun x : pthPowers K' p => (x : K')) h1
  exact Subtype.ext ((map_eq_zero f).1 h2)

variable [hp : Fact p.Prime]

/-- **`p`-independence goes down along a ring homomorphism.** If the image of a finite set `B` under `f : K → K'` is `p`-independent in `K'`, then `B` is `p`-independent in `K`. -/
theorem isPIndependent_of_image {K K' : Type*} [Field K] [Field K'] [CharP K p] [CharP K' p]
    [DecidableEq K'] (f : K →+* K') {B : Finset K}
    (h : IsPIndependent (⊥ : Subfield K') p (B.image f)) : IsPIndependent (⊥ : Subfield K) p B := by
  rw [isPIndependent_bot_iff] at h ⊢
  exact linearIndependent_of_map f (T3PDegreeAtMostM.linearIndependent_map_pMonomial (p := p) f B h)

/-- **An element of a `p`-basis is not `0`.** -/
theorem ne_zero_of_mem_isPBasis {K : Type*} [Field K] [CharP K p] {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) {b : K} (hb : b ∈ B) : b ≠ 0 := by
  classical
  rintro rfl
  have h := ((isPBasis_bot_iff B).1 hB).1
  apply h.ne_zero (Pi.single (⟨0, hb⟩ : B) ⟨1, hp.out.one_lt⟩)
  unfold pMonomial
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hb⟩) (by simp)

/-- **Monomials of a family and of its image.** Let `x` be an injective family of `n` elements of `K`. If the `p ^ n` monomials `x^α` are linearly independent over `K^p`, then the image of `x` is `p`-independent. -/
theorem isPIndependent_image_of_linearIndependent {K : Type*} [Field K] [CharP K p]
    [DecidableEq K] {ι : Type*} [Fintype ι] {x : ι → K} (hx : Function.Injective x)
    (h : LinearIndependent (pthPowers K p) fun α : ι → Fin p => ∏ i, x i ^ (α i : ℕ)) :
    IsPIndependent (⊥ : Subfield K) p (Finset.univ.image x) := by
  rw [isPIndependent_bot_iff]
  let e : ι ≃ Finset.univ.image x := Equiv.ofBijective
    (fun i => ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j hij => hx (congrArg Subtype.val hij), fun b => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 b.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have heq : pMonomial (p := p) (Finset.univ.image x) =
      (fun α : ι → Fin p => ∏ i, x i ^ (α i : ℕ)) ∘ fun β => β ∘ e := by
    funext β
    simp only [pMonomial, Function.comp_apply]
    exact (Fintype.prod_equiv e _ _ fun i => rfl).symm
  rw [heq]
  refine h.comp _ fun β β' hββ' => funext fun b => ?_
  obtain ⟨i, rfl⟩ := e.surjective b
  exact congrFun hββ' i

end Transfer

/-! ### The additive value -/

section LogValue

variable {F : Type*} [Field F] [Valued F ℝ≥0]

/-- **The additive value.** The real number `log v(x)` for `x ∈ F`. On nonzero elements it is additive. -/
noncomputable def logValue (x : F) : ℝ :=
  Real.log ((Valued.v x : ℝ≥0) : ℝ)

theorem logValue_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logValue (x * y) = logValue x + logValue y := by
  unfold logValue
  rw [map_mul, NNReal.coe_mul, Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy))]

variable (F) in
/-- **The additive value group.** The values `log v(w)` of the nonzero elements `w ∈ F`, as a subgroup of `ℝ`. -/
noncomputable def logValueGroup : AddSubgroup ℝ where
  carrier := {γ | ∃ w : F, w ≠ 0 ∧ logValue w = γ}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, logValue_mul ha hb⟩
  zero_mem' := ⟨1, one_ne_zero, by simp [logValue]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, inv_ne_zero ha, by simp [logValue, map_inv₀, Real.log_inv]⟩

/-- **The members of the additive value group.** -/
theorem mem_logValueGroup {γ : ℝ} : γ ∈ logValueGroup F ↔ ∃ w : F, w ≠ 0 ∧ logValue w = γ :=
  Iff.rfl

/-- **Equal values give equal additive values.** -/
theorem logValue_eq_of_valuation_eq {x y : F} (h : Valued.v x = Valued.v y) :
    logValue x = logValue y := by
  unfold logValue
  rw [h]

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The values of the prime field.** In characteristic `p` each element of the prime field `c` has `c ^ p = c`, so `v(c) ≤ 1`. -/
theorem valuation_le_one_of_bot [CharP F p] (c : (⊥ : Subfield F)) : Valued.v (c : F) ≤ 1 := by
  have hc : (c : F) ∈ (frobenius F p).eqLocusField (RingHom.id F) :=
    (bot_le : (⊥ : Subfield F) ≤ (frobenius F p).eqLocusField (RingHom.id F)) c.2
  have h : frobenius F p c = c := hc
  rw [frobenius_def] at h
  by_contra! hlt
  have h1 : Valued.v (c : F) ^ p = Valued.v (c : F) := by rw [← map_pow, h]
  have h2 : Valued.v (c : F) ^ 1 < Valued.v (c : F) ^ p := pow_lt_pow_right₀ hlt hp.out.one_lt
  rw [pow_one, h1] at h2
  exact lt_irrefl _ h2

variable [(Valued.v : Valuation F ℝ≥0).IsNontrivial]

/-- **Making a value small by a `p`-th power.** For `a ∈ F` and `b ≠ 0` there is `w ≠ 0` with `v(a w^p) < v(b)`. -/
theorem exists_valuation_mul_pow_lt (a : F) {b : F} (hb : b ≠ 0) :
    ∃ w : F, w ≠ 0 ∧ Valued.v (a * w ^ p) < Valued.v b := by
  have hvb : 0 < Valued.v b := (Valuation.pos_iff _).2 hb
  by_cases ha : a = 0
  · exact ⟨1, one_ne_zero, by rw [ha, zero_mul, map_zero]; exact hvb⟩
  have hva : 0 < Valued.v a := (Valuation.pos_iff _).2 ha
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := (Valued.v : Valuation F ℝ≥0))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hvb hva) hπ1
  have hπ : π ≠ 0 := fun h => hπ0 (by simp [h])
  refine ⟨π ^ N, pow_ne_zero _ hπ, ?_⟩
  rw [map_mul, map_pow, map_pow, ← pow_mul]
  calc Valued.v a * Valued.v π ^ (N * p) ≤ Valued.v a * Valued.v π ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hπ1.le
          (Nat.le_mul_of_pos_right N hp.out.pos)) zero_le
    _ < Valued.v a * (Valued.v b / Valued.v a) := mul_lt_mul_of_pos_left hN hva
    _ = Valued.v b := by rw [mul_comm]; exact div_mul_cancel₀ _ hva.ne'

end LogValue

/-! ### Lemma 7.3.9 and Lemma 7.3.10 -/

section Choice

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] [DecidableEq F]
  [DecidableEq (UniformSpace.Completion F)]

omit [DecidableEq F] in
/-- **A `p`-basis of `F̂` inside `F`, as a family.** Volume 9, Lemma 7.2.3, part 2, of the handbook (Lemma 6.1.3). Let `[F : F^p]` be finite and `[F̂ : F̂^p] = p ^ d`. Then there are nonzero `c_1, ..., c_d ∈ F`, pairwise different, whose images form a `p`-basis of `F̂`. -/
theorem exists_completion_family [FiniteDimensional (pthPowers F p) F] {d : ℕ}
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) :
    ∃ c : Fin d → F, (∀ i, c i ≠ 0) ∧ Function.Injective c ∧
      IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
        (Finset.univ.image fun i => ((c i : F) : UniformSpace.Completion F)) := by
  obtain ⟨B, hB⟩ := exists_isPBasis_bot (K := F) (p := p)
  obtain ⟨-, ⟨C, hCB, hC, hdeg, -⟩, -⟩ := pBasis_completion hB
  have hcard : C.card = d := Nat.pow_right_injective hp.out.two_le (hdeg.symm.trans hd)
  have hpre : ∀ y : C, ∃ x ∈ B, (x : UniformSpace.Completion F) = y := fun y =>
    Finset.mem_image.1 (hCB y.2)
  choose pre hpreB hpre using hpre
  let e : Fin d ≃ C := (C.equivFin.trans (finCongr hcard)).symm
  have hce : ∀ i, ((pre (e i) : F) : UniformSpace.Completion F) = e i := fun i => hpre (e i)
  refine ⟨fun i => pre (e i), fun i h => ?_, fun i j hij => ?_, ?_⟩
  · apply ne_zero_of_mem_isPBasis hC (e i).2
    rw [← hce i, show pre (e i) = 0 from h, UniformSpace.Completion.coe_zero]
  · have hij' : pre (e i) = pre (e j) := hij
    apply e.injective
    apply Subtype.ext
    rw [← hce i, ← hce j, hij']
  · convert hC using 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hce]
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩

omit [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] [DecidableEq F]
  [DecidableEq (UniformSpace.Completion F)] in
/-- **The first `d` entries of the extended family.** -/
theorem dite_castLE {m d : ℕ} (hdm : d ≤ m) (c : Fin d → F) (i : Fin d) :
    (if h : ((Fin.castLE hdm i : Fin m) : ℕ) < d then c ⟨Fin.castLE hdm i, h⟩ else 1) = c i := by
  rw [dite_eq_left (show ((Fin.castLE hdm i : Fin m) : ℕ) < d from by simp)]
  rfl

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] [DecidableEq F]
  [DecidableEq (UniformSpace.Completion F)] in
/-- **The image of `a b^n` in the completion.** -/
theorem coe_mul_pow (a b : F) (n : ℕ) :
    ((a * b ^ n : F) : UniformSpace.Completion F) =
      (a : UniformSpace.Completion F) * (b : UniformSpace.Completion F) ^ n := by
  rw [UniformSpace.Completion.coe_mul]
  congr 1
  exact map_pow (UniformSpace.Completion.coeRingHom (α := F)) b n

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] [DecidableEq F]
  [DecidableEq (UniformSpace.Completion F)] in
/-- **A nonzero element stays nonzero in the completion.** -/
theorem coe_ne_zero {a : F} (ha : a ≠ 0) : (a : UniformSpace.Completion F) ≠ 0 := fun h =>
  ha (UniformSpace.Completion.coe_injective F (h.trans UniformSpace.Completion.coe_zero.symm))

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] [DecidableEq F]
  [DecidableEq (UniformSpace.Completion F)] in
/-- **Step 1 of the proof of Lemma 7.3.10, part 1, with Steps 1 to 3 of Lemma 7.3.9** (Volume 9 of the handbook, Lemmas 6.8.1 and 6.8.2). Let `Γ_F` contain `m` values that are linearly independent over `ℚ`. Let `c_1, ..., c_d ∈ F` be nonzero. Then there are nonzero `w_1, ..., w_m ∈ F` such that the values of `y_i = c_i w_i^p` for `i < d` and `y_i = w_i^p` for `d ≤ i < m` are linearly independent over `ℚ`. -/
theorem exists_linearIndependent_mul_pow {m d : ℕ}
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (c : Fin d → F) (hc0 : ∀ i, c i ≠ 0) :
    ∃ w : Fin m → F, (∀ i, w i ≠ 0) ∧ LinearIndependent ℚ fun i : Fin m =>
      logValue ((if h : (i : ℕ) < d then c ⟨i, h⟩ else 1) * w i ^ p) := by
  obtain ⟨e, he0, hli⟩ := hrk
  have hc'0 : ∀ i : Fin m, (if h : (i : ℕ) < d then c ⟨i, h⟩ else (1 : F)) ≠ 0 := fun i => by
    split_ifs
    · exact hc0 _
    · exact one_ne_zero
  obtain ⟨g, hgΓ, hgli⟩ := exists_linearIndependent_add_nsmul_real (n := p) hp.out.ne_zero
    (Γ := logValueGroup F) (he := fun i => mem_logValueGroup.2 ⟨e i, he0 i, rfl⟩) hli le_rfl
    fun i => logValue (if h : (i : ℕ) < d then c ⟨i, h⟩ else (1 : F))
  choose w hw0 hwv using fun i => mem_logValueGroup.1 (hgΓ i)
  refine ⟨w, hw0, ?_⟩
  convert hgli using 2 with i
  rw [logValue_mul (hc'0 i) (pow_ne_zero _ (hw0 i)),
    map_pow_of_add logValue (fun x y hx hy => logValue_mul hx hy) (hw0 i), hwv]

omit [DecidableEq F] in
/-- **Lemma 7.3.9** (Volume 9 of the handbook, which is Lemma 6.8.1, a `p`-basis of `F̂` with independent values). Let `[F : F^p]` be finite, let `[F̂ : F̂^p] = p ^ d`, and let `Γ_F` contain `m ≥ d` values that are linearly independent over `ℚ`. Then there are nonzero `b_1, ..., b_d ∈ F` that form a `p`-basis of `F̂`, and `ν(b_1), ..., ν(b_d)` are linearly independent over `ℚ`. -/
theorem exists_isPBasis_completion_linearIndependent [FiniteDimensional (pthPowers F p) F]
    {m d : ℕ} (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i)) :
    ∃ b : Fin d → F, (∀ i, b i ≠ 0) ∧ Function.Injective b ∧
      IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
        (Finset.univ.image fun i => ((b i : F) : UniformSpace.Completion F)) ∧
      LinearIndependent ℚ fun i => logValue (b i) := by
  obtain ⟨c, hc0, hcinj, hcB⟩ := exists_completion_family hd
  obtain ⟨w, hw0, hli⟩ := exists_linearIndependent_mul_pow (p := p) hrk c hc0
  have hli' : LinearIndependent ℚ fun i : Fin d => logValue (c i * w (Fin.castLE hdm i) ^ p) := by
    convert hli.comp (Fin.castLE hdm) (Fin.castLE_injective hdm) using 2 with i
    simp only [Function.comp_apply]
    rw [dite_castLE]
  refine ⟨fun i => c i * w (Fin.castLE hdm i) ^ p, fun i => mul_ne_zero (hc0 i)
    (pow_ne_zero _ (hw0 _)), fun i j hij => hli'.injective (congrArg logValue hij), ?_, hli'⟩
  have h := isPBasis_image_mul_pow ((UniformSpace.Completion.coe_injective F).comp hcinj) hcB
    (fun i => ((w (Fin.castLE hdm i) : F) : UniformSpace.Completion F))
    (fun i => coe_ne_zero (hw0 (Fin.castLE hdm i)))
  simpa only [Function.comp_apply, coe_mul_pow] using h

/-- **Steps 2 to 5 of the proof of Lemma 7.3.10, part 1** (Volume 9 of the handbook, which is Lemma 6.8.2). Let `[F : F^p] = p ^ (m + 1)` and `d ≤ m`. Let `y_1, ..., y_m ∈ F` be nonzero and pairwise different, such that `y_1, ..., y_d` form a `p`-basis of `F̂`. Then there are `x ∈ F^m` and `t ∈ F` such that `x_i = y_i` for `i < d`, `v(x_i) = v(y_i)` for all `i`, and `x_1, ..., x_m, t` form a `p`-basis of `F`. -/
theorem exists_isPBasis_insert_of_isPBasis_completion {m d : ℕ} (hm : IsAnalyticRegime F p m)
    (hdm : d ≤ m) (y : Fin m → F) (hy0 : ∀ i, y i ≠ 0) (hyinj : Function.Injective y)
    (hyN : IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
      (Finset.univ.image fun i : Fin d => ((y (Fin.castLE hdm i) : F) : UniformSpace.Completion F))) :
    ∃ x : Fin m → F, ∃ t : F, (∀ i : Fin d, x (Fin.castLE hdm i) = y (Fin.castLE hdm i)) ∧
      (∀ i, Valued.v (x i) = Valued.v (y i)) ∧
      IsPBasis (⊥ : Subfield F) p (insert t (Finset.univ.image x)) := by
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (hm.symm ▸ pow_pos hp.out.pos _)
  have : FiniteDimensional (pSubring (K := F) (⊥ : Subfield F) p) F := by
    obtain ⟨s, hs⟩ := (inferInstance : FiniteDimensional (pthPowers F p) F).fg_top
    exact ⟨⟨s, (span_pSubring_bot_eq_top_iff _).mpr hs⟩⟩
  -- Step 2: a `p`-basis of `F` around `y_1, ..., y_d`.
  set Y : Finset F := Finset.univ.image fun i : Fin d => y (Fin.castLE hdm i) with hY
  have hYcard : Y.card = d := by
    rw [hY, Finset.card_image_of_injective _ (show Function.Injective
      (fun i : Fin d => y (Fin.castLE hdm i)) from hyinj.comp (Fin.castLE_injective hdm)),
      Finset.card_univ, Fintype.card_fin]
  have hYind : IsPIndependent (⊥ : Subfield F) p Y := by
    apply isPIndependent_of_image (UniformSpace.Completion.coeRingHom (α := F))
    rw [hY, Finset.image_image]
    exact hyN.1
  obtain ⟨B', hYB', hB'⟩ := hYind.exists_isPBasis_superset
  have hB'card : B'.card = m + 1 := card_pBasis_eq_of_isAnalyticRegime hm hB'
  set n := m - d with hn
  set Z := B' \ Y with hZ
  have hZcard : Z.card = n + 1 := by
    rw [hZ, Finset.card_sdiff_of_subset hYB', hB'card, hYcard]
    omega
  let eZ := Z.equivFin
  let z : ℕ → F := fun j => if h : j < Z.card then (eZ.symm ⟨j, h⟩ : F) else 0
  have hzZ : ∀ w ∈ Z, ∃ j < Z.card, z j = w := fun w hw =>
    ⟨((eZ ⟨w, hw⟩ : Fin Z.card) : ℕ), (eZ ⟨w, hw⟩).2, by simp [z]⟩
  set y' : ℕ → F := fun j => if h : d + j < m then y ⟨d + j, h⟩ else 1 with hy'
  have hy'0 : ∀ j, y' j ≠ 0 := fun j => by
    simp only [hy']
    split_ifs
    · exact hy0 _
    · exact one_ne_zero
  choose w hw0 hwv using fun j => exists_valuation_mul_pow_lt (p := p) (z j) (hy'0 j)
  set z' : ℕ → F := fun j => z j * w j ^ p with hz'
  -- The rescaled family is a `p`-basis of `F`.
  set S := Y ∪ (Finset.range (n + 1)).image z' with hS
  have hSB : IsPBasis (⊥ : Subfield F) p S := by
    refine isPBasis_of_adjoin_eq_top_of_card_le hB' ?_ ?_
    · rw [eq_top_iff, ← adjoin_eq_top_of_isPBasis hB', IntermediateField.adjoin_le_iff]
      intro b hb
      set E := IntermediateField.adjoin (pSubring (K := F) (⊥ : Subfield F) p) (S : Set F)
      by_cases hbY : b ∈ Y
      · exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_left _ hbY))
      obtain ⟨j, hj, rfl⟩ := hzZ b (Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 hb, hbY⟩)
      have hw' : w j ^ p ∈ E :=
        E.algebraMap_mem (⟨w j ^ p, pow_mem_pSubring _⟩ : pSubring (K := F) (⊥ : Subfield F) p)
      have hzw : z' j ∈ E := IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))))
      have e : z j = z' j * (w j ^ p)⁻¹ := by
        simp only [hz', mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hw0 j)), mul_one]
      rw [SetLike.mem_coe, e]
      exact E.mul_mem hzw (E.inv_mem hw')
    · calc S.card ≤ Y.card + ((Finset.range (n + 1)).image z').card := Finset.card_union_le _ _
        _ ≤ d + (n + 1) := by
          rw [hYcard]
          exact Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _
        _ = B'.card := by omega
  have hScard : S.card = m + 1 := card_pBasis_eq_of_isAnalyticRegime hm hSB
  have hIcard : ((Finset.range (n + 1)).image z').card = n + 1 := by
    have h1 := Finset.card_union_le Y ((Finset.range (n + 1)).image z')
    have h2 : ((Finset.range (n + 1)).image z').card ≤ n + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    rw [← hS, hScard, hYcard] at h1
    omega
  have hinj : Set.InjOn z' (Finset.range (n + 1)) := by
    rw [← Finset.card_image_iff, hIcard, Finset.card_range]
  have hdisj : Disjoint Y ((Finset.range (n + 1)).image z') := by
    rw [← Finset.card_union_eq_card_add_card, ← hS, hScard, hYcard, hIcard]
    omega
  -- Steps 3 to 5.
  have hpb : IsPBasis (⊥ : Subfield F) p (insert (z' n) Y ∪ (Finset.range n).image z') := by
    have e : insert (z' n) Y ∪ (Finset.range n).image z' = S := by
      rw [hS, Finset.range_add_one, Finset.image_insert, Finset.insert_union, Finset.union_insert]
    rw [e]
    exact hSB
  have hzB : ∀ i < n, z' i ∉ insert (z' n) Y := fun i hi h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hi.ne (hinj (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h)
    · exact Finset.disjoint_left.1 hdisj h
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  obtain ⟨l, hpb', hvl⟩ := T3PBasisExchange.exists_isPBasis_add_mul_family (k := (⊥ : Subfield F)) (p := p)
    (Valued.v : Valuation F ℝ≥0) (fun c => valuation_le_one_of_bot (p := p) c) y' z' n
    (insert (z' n) Y) (fun i _ => hwv i)
    (fun i hi j hj h => hinj (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h) hzB hpb
  have hy'eq : ∀ i : Fin m, d ≤ (i : ℕ) → y' (i - d) = y i := fun i hi => by
    simp only [hy']
    rw [dite_eq_left (show d + ((i : ℕ) - d) < m by omega)]
    exact congrArg y (Fin.ext (by show d + ((i : ℕ) - d) = i; omega))
  let x : Fin m → F := fun i => if (i : ℕ) < d then y i else
    y' (i - d) + algebraMap (⊥ : Subfield F) F (l (i - d)) * z' (i - d)
  refine ⟨x, z' n, fun i => ite_eq_left (by simp), fun i => ?_, ?_⟩
  · by_cases hi : (i : ℕ) < d
    · simp only [x, ite_eq_left hi]
    · simp only [x, ite_eq_right hi]
      rw [hvl ((i : ℕ) - d) (by omega), hy'eq i (by omega)]
  · convert hpb' using 1
    ext b
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range, hY]
    constructor
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hi : (i : ℕ) < d
        · exact Or.inl (Or.inr ⟨⟨i, hi⟩, (ite_eq_left hi).symm⟩)
        · exact Or.inr ⟨i - d, by omega, (ite_eq_right hi).symm⟩
    · rintro ((h | ⟨i, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Fin.castLE hdm i, ite_eq_left (by simp)⟩
      · refine Or.inr ⟨⟨d + j, by omega⟩, ?_⟩
        simp [x]

/-- **The count in a `p`-basis.** If `insert t (image x)` is a `p`-basis of `F` with `m + 1` elements, then `t` is not in the image of `x` and `x` is injective. -/
theorem injective_of_card_insert {α : Type*} [DecidableEq α] {m : ℕ} {x : Fin m → α} {t : α}
    (h : (insert t (Finset.univ.image x)).card = m + 1) :
    Function.Injective x ∧ t ∉ Finset.univ.image x := by
  have h1 := Finset.card_insert_le t (Finset.univ.image x)
  have h2 : (Finset.univ.image x).card ≤ m := Finset.card_image_le.trans (by simp)
  have h3 : (Finset.univ.image x).card = m := by omega
  refine ⟨fun i j hij => ?_, fun ht => ?_⟩
  · have := Finset.card_image_iff.1 (h3.trans (by simp))
    exact this (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  · rw [Finset.insert_eq_of_mem ht] at h
    omega

/-- **Lemma 7.3.10, part 1** (Volume 9 of the handbook, which is Lemma 6.8.2, a good `x` when `d ≤ m`). Let `[F : F^p] = p ^ (m + 1)`, let `[F̂ : F̂^p] = p ^ d` with `d ≤ m`, and let `Γ_F` contain `m` values that are linearly independent over `ℚ`. Then there are `x ∈ F^m` and `t ∈ F` such that the values of `x` are linearly independent over `ℚ`, `x_1, ..., x_m, t` are pairwise different and form a `p`-basis of `F` (so `x` is `p`-independent in `F`), and `x_1, ..., x_d` form a `p`-basis of `F̂`. -/
theorem exists_good_family {m d : ℕ} (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i)) :
    ∃ x : Fin m → F, ∃ t : F, LinearIndependent ℚ (fun i => logValue (x i)) ∧
      Function.Injective x ∧ t ∉ Finset.univ.image x ∧
      IsPBasis (⊥ : Subfield F) p (insert t (Finset.univ.image x)) ∧
      IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
        (Finset.univ.image fun i : Fin d => ((x (Fin.castLE hdm i) : F) : UniformSpace.Completion F)) := by
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (hm.symm ▸ pow_pos hp.out.pos _)
  obtain ⟨c, hc0, hcinj, hcB⟩ := exists_completion_family hd
  obtain ⟨w, hw0, hli⟩ := exists_linearIndependent_mul_pow (p := p) hrk c hc0
  set y : Fin m → F := fun i => (if h : (i : ℕ) < d then c ⟨i, h⟩ else 1) * w i ^ p with hy
  have hy0 : ∀ i, y i ≠ 0 := fun i => by
    refine mul_ne_zero ?_ (pow_ne_zero _ (hw0 i))
    split_ifs
    · exact hc0 _
    · exact one_ne_zero
  have hcast : ∀ i : Fin d, y (Fin.castLE hdm i) = c i * w (Fin.castLE hdm i) ^ p := fun i => by
    simp only [hy]
    rw [dite_castLE]
  have hyN : IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
      (Finset.univ.image fun i : Fin d => ((y (Fin.castLE hdm i) : F) : UniformSpace.Completion F)) := by
    have h := isPBasis_image_mul_pow ((UniformSpace.Completion.coe_injective F).comp hcinj) hcB
      (fun i => ((w (Fin.castLE hdm i) : F) : UniformSpace.Completion F))
      (fun i => coe_ne_zero (hw0 (Fin.castLE hdm i)))
    simp only [hcast]
    simpa only [Function.comp_apply, coe_mul_pow] using h
  obtain ⟨x, t, hxy, hv, hpb⟩ :=
    exists_isPBasis_insert_of_isPBasis_completion hm hdm y hy0
      (fun i j hij => hli.injective (congrArg logValue hij)) hyN
  obtain ⟨hxinj, ht⟩ := injective_of_card_insert (card_pBasis_eq_of_isAnalyticRegime hm hpb)
  refine ⟨x, t, ?_, hxinj, ht, hpb, ?_⟩
  · convert hli using 2 with i
    exact logValue_eq_of_valuation_eq (hv i)
  · simp only [hxy]
    exact hyN

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [DecidableEq F] in
/-- **`p`-monomials with independent values give a `p`-basis of `F̂`.** Volume 9, Lemma 7.3.10, the first step of the proof of part 2, of the handbook (Lemma 6.6.6). Let `[F̂ : F̂^p] = p ^ d` and let `y_1, ..., y_d ∈ F` be nonzero with values that are independent modulo `p` in `Γ_F`. Then `y_1, ..., y_d` form a `p`-basis of `F̂`. The monomials `y^α` have values in pairwise different classes modulo `pΓ_F = pΓ_{F̂}`, so they are linearly independent over `F̂^p` by fact (F4). -/
theorem isPBasis_completion_of_isIndependentModP {d : ℕ}
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (y : Fin d → Fˣ)
    (hy : IsIndependentModP p fun i => Additive.ofMul (valuationUnits F (y i))) :
    Function.Injective (fun i => ((y i : F) : UniformSpace.Completion F)) ∧
      IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
        (Finset.univ.image fun i => ((y i : F) : UniformSpace.Completion F)) := by
  let x : Fin d → (UniformSpace.Completion F)ˣ := fun i =>
    Units.map (UniformSpace.Completion.coeRingHom (α := F)).toMonoidHom (y i)
  let g : Fin d → Additive (valueGroup (UniformSpace.Completion F)) := fun i => Additive.ofMul (valuationUnits (UniformSpace.Completion F) (x i))
  have hg : IsIndependentModP p g := by
    have h := isIndependentModP_map (MulEquiv.toAdditive
      (MulEquiv.subgroupCongr (valueGroup_completion (F := F)).symm)) hy
    convert h using 2 with i
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    show Valued.v ((y i : F) : (UniformSpace.Completion F)) = Valued.v (y i : F)
    exact Valued.valuedCompletion_apply _
  have hli := linearIndependent_monomial_of_isIndependentModP hg (x := x) fun i => rfl
  let o : Fin p := ⟨1, hp.out.one_lt⟩
  have hα : ∀ k : Fin d, (∏ l, ((x l : (UniformSpace.Completion F)ˣ) : (UniformSpace.Completion F)) ^ ((Pi.single k o : Fin d → Fin p) l : ℕ)) =
      ((y k : F) : (UniformSpace.Completion F)) := by
    intro k
    rw [Finset.prod_eq_single k (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp)]
    simp [x, o]
    rfl
  have hinj : Function.Injective (fun i => ((y i : F) : (UniformSpace.Completion F))) := by
    intro i j hij
    have h1 := hli.injective (show (fun α : Fin d → Fin p => ∏ l, ((x l : (UniformSpace.Completion F)ˣ) : (UniformSpace.Completion F)) ^ (α l : ℕ))
      (Pi.single i o) = (fun α : Fin d → Fin p => ∏ l, ((x l : (UniformSpace.Completion F)ˣ) : (UniformSpace.Completion F)) ^ (α l : ℕ))
      (Pi.single j o) from (hα i).trans (hij.trans (hα j).symm))
    by_contra hne
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    exact absurd (congrArg Fin.val h2) (by simp [o])
  refine ⟨hinj, ?_⟩
  have hind : IsPIndependent (⊥ : Subfield (UniformSpace.Completion F)) p (Finset.univ.image fun i => ((y i : F) : (UniformSpace.Completion F))) :=
    isPIndependent_image_of_linearIndependent hinj hli
  have : FiniteDimensional (pSubring (K := (UniformSpace.Completion F)) (⊥ : Subfield (UniformSpace.Completion F)) p) (UniformSpace.Completion F) := by
    have : FiniteDimensional (pthPowers (UniformSpace.Completion F) p) (UniformSpace.Completion F) :=
      Module.finite_of_finrank_pos (by unfold pDegree at hd; rw [hd]; exact pow_pos hp.out.pos _)
    obtain ⟨s, hs⟩ := (inferInstance : FiniteDimensional (pthPowers (UniformSpace.Completion F) p) (UniformSpace.Completion F)).fg_top
    exact ⟨⟨s, (span_pSubring_bot_eq_top_iff _).mpr hs⟩⟩
  obtain ⟨B', hsub, hB'⟩ := hind.exists_isPBasis_superset
  have hcard : B'.card = d :=
    Nat.pow_right_injective hp.out.two_le ((pDegree_eq_of_isPBasis hB').symm.trans hd)
  have hcard' : (Finset.univ.image fun i => ((y i : F) : (UniformSpace.Completion F))).card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  convert hB' using 1
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard'])

/-- **Lemma 7.3.10, part 2** (Volume 9 of the handbook, which is Lemma 6.6.6). Let `[F : F^p] = p ^ (m + 1)`, let `[F̂ : F̂^p] = p ^ d` with `d ≤ m`, and let `Γ_F` contain `m` values that are linearly independent over `ℚ`. Let `y_1, ..., y_d ∈ F` be nonzero with values that are independent modulo `p` in `Γ_F` (for `d = s` their classes are a basis of `Γ_F / pΓ_F`). Then there are `x` and `t` as in part 1 with `x_i = y_i w_i^p` for `i < d`, so the classes of `ν(x_1), ..., ν(x_d)` modulo `pΓ_F` are the classes of `ν(y_1), ..., ν(y_d)`. -/
theorem exists_good_family_of_isIndependentModP {m d : ℕ} (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (y₀ : Fin d → Fˣ) (hy₀ : IsIndependentModP p fun i => Additive.ofMul (valuationUnits F (y₀ i))) :
    ∃ x : Fin m → F, ∃ t : F, LinearIndependent ℚ (fun i => logValue (x i)) ∧
      Function.Injective x ∧ t ∉ Finset.univ.image x ∧
      IsPBasis (⊥ : Subfield F) p (insert t (Finset.univ.image x)) ∧
      IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
        (Finset.univ.image fun i : Fin d => ((x (Fin.castLE hdm i) : F) : UniformSpace.Completion F)) ∧
      ∀ i : Fin d, ∃ w : F, w ≠ 0 ∧ x (Fin.castLE hdm i) = y₀ i * w ^ p := by
  obtain ⟨hcinj, hcB⟩ := isPBasis_completion_of_isIndependentModP hd y₀ hy₀
  set c : Fin d → F := fun i => (y₀ i : F) with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => (y₀ i).ne_zero
  obtain ⟨w, hw0, hli⟩ := exists_linearIndependent_mul_pow (p := p) hrk c hc0
  set y : Fin m → F := fun i => (if h : (i : ℕ) < d then c ⟨i, h⟩ else 1) * w i ^ p with hy
  have hy0 : ∀ i, y i ≠ 0 := fun i => by
    refine mul_ne_zero ?_ (pow_ne_zero _ (hw0 i))
    split_ifs
    · exact hc0 _
    · exact one_ne_zero
  have hcast : ∀ i : Fin d, y (Fin.castLE hdm i) = c i * w (Fin.castLE hdm i) ^ p := fun i => by
    simp only [hy]
    rw [dite_castLE]
  have hyN : IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p
      (Finset.univ.image fun i : Fin d => ((y (Fin.castLE hdm i) : F) : UniformSpace.Completion F)) := by
    have h := isPBasis_image_mul_pow hcinj hcB
      (fun i => ((w (Fin.castLE hdm i) : F) : UniformSpace.Completion F))
      (fun i => coe_ne_zero (hw0 (Fin.castLE hdm i)))
    simp only [hcast]
    simpa only [coe_mul_pow] using h
  obtain ⟨x, t, hxy, hv, hpb⟩ :=
    exists_isPBasis_insert_of_isPBasis_completion hm hdm y hy0
      (fun i j hij => hli.injective (congrArg logValue hij)) hyN
  obtain ⟨hxinj, ht⟩ := injective_of_card_insert (card_pBasis_eq_of_isAnalyticRegime hm hpb)
  refine ⟨x, t, ?_, hxinj, ht, hpb, ?_, fun i => ⟨w (Fin.castLE hdm i), hw0 _, ?_⟩⟩
  · convert hli using 2 with i
    exact logValue_eq_of_valuation_eq (hv i)
  · simp only [hxy]
    exact hyN
  · exact (hxy i).trans (hcast i)

end Choice

end T3PBasisChoice

end Singularity
