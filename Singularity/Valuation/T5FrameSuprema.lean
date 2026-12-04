/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5DominantCounterexample

/-!
# Frame suprema and the inseparable obstruction to attainment

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4 (the henselian rational form at the second level). It formalizes the short frame results of the fourth research note on the dominant index question, with the repairs of its referee report. The note continues Section 9.28 of the handbook (condition (P) and the negative answer to the dominant index question), and it uses the t-elements of Section 9.26 and the setting of Section 3.60.

The central result is Theorem P4.14 of the note: in a frame `(B, L, W)` with `λ = dist(W, B)`, the frame supremum of the Artin-Schreier class of `g = A₀ + v W + u W ^ p` is `D_B(g) = min(κ, τ)`, with `κ = ν(η + v) + λ`, `τ = p(δ + λ)`, `η = u^{1/p}` and `δ = dist(η, B)`, and it is attained if and only if `κ < τ`.

The valuation is an abstract additive valuation `ν : AddValuation Ω (WithTop ℝ)`, as in `Singularity.T5DominantCounterexample`: a smaller value means that the element is farther from `0`. The map `℘(y) = y ^ p - y` is the Artin-Schreier map. The weights `w_i`, the least weight `μ` and the dominant set `M` are `weight`, `minWeight` and `dominantSet` of `Singularity.T5DominantCounterexample`, at the point `W` and with `Λ = λ`.

## Main results

* **The data.** `valSet ν B e` is the set of the values `ν(e - b)` with `b ∈ B`, so `dist(e, B)` is its least upper bound. `asClass p L g` is the class `[g] = g + ℘(L)`. `frameSupSet ν p B L g` is the union of the sets `valSet ν B e` for `e ∈ [g]`, so the frame supremum `D_B(g)` is its least upper bound. `IsAttained` says that `dist(e, B) = D_B(g)` for some `e ∈ [g]`. `fPoly p a v η` is the polynomial `a + v X + (η X) ^ p`, that is, `F = A₀ + v X + u X ^ p` with `u = η ^ p`.
* **Frames.** `IsFrame ν B L W λ` is a frame `(B, L, W)` with `λ = dist(W, B)` (Section 9.26 of the handbook): `W` is a t-element over `B` (Definition 9.26.2, with the algebraic point test `apt`), the density of Lemma 4.5.8 over `B` holds (Lemma 9.26.10, part 1), and `dist(P(W), B) = μ_P` for each nonconstant `P ∈ B[X]` (Proposition 9.26.6).
* **Lemma P4.14a (algebraic elements in a frame).** `exists_mem_val_eq`, `not_mem_of_isAlgebraic` and `valSet_eq_of_isAlgebraic`: if `η` is algebraic over `B` and `δ = dist(η, B)` is finite, then `η ∉ L` and `{ν(η - c) : c ∈ L} = {ν(η - b) : b ∈ B}`. `val_sub_lt_of_isAlgebraic`: if `δ` is not attained in `B`, then `ν(η - c) < δ` for each `c ∈ L`. This is Lemma 3.60.11 of the handbook in the form of a frame, and the proof is the one of Lemma 3.60.11.
* **The cores.** `minWeight_ap_le` (the upper bound of part 1 and of Proposition P4.2, part 3) and `minWeight_ap_lt` (the upper bound of part 2): bounds for `μ_P` with `P = F + ℘(G)`.
* **Proposition P4.2, part 3.** `isLUB_frameSup_of_isFrame`: if `(B, L, V)` is a frame with `λ' < 0`, then `D_B(V) = λ'`, and it is attained.
* **Theorem P4.14.** `frameSup_of_lt` (part 1): if `κ < τ`, then `D_B(g) = κ`, it is attained, and `[g]` contains `F_b(W)` with `M(F_b) = {1}` and `μ(F_b) = κ` for some `b ∈ B`, where `F_b = A₀ + (v + b) X + (η - b) ^ p X ^ p`. `frameSup_of_le` (part 2): if `τ ≤ κ`, then `dist(e, B) < τ` for each `e ∈ [g]`, `D_B(g) = τ`, it is not attained, and no `V ∈ [g]` gives a frame `(B, L, V)`. `frameSup_eq_min`: `D_B(g) = min(κ, τ)`, attained if and only if `κ < τ`.
* **Remark 1 after Theorem P4.14** (with the repair of the referee). `not_isAttained_iff`: under the hypotheses of the theorem (`δ` finite and not attained, `τ < 0`), the frame supremum is not attained if and only if `pδ + (p - 1)λ ≤ ν(η + v)`. In the frame `(N₁, N₂, t₂)` with `u = B`, `v = C` and `η = β`, this is the twin of the criterion `pδ + (p - 1)λ₂ ≤ ν(C)` of Lemma 3.60.25 of the handbook.
* **Corollary P4.18 (the decision test).** `MeetsGenWith` and `IsExchangedGenWith` are `[g]` meets `Gen(N)` with the partner `z`, and (Alt3) with the partner `z`, that is, (b) of Theorem 9.28.27 of the handbook with this `z`. `meetsGenWith_iff_isExchangedGenWith` is their equivalence. `isExchangedGenWith_iff_lt` is Corollary P4.18: (Alt3) holds with the partner `z` if and only if `κ < τ`. `isExchangedGenWith_of_mem` is its last sentence: if `η ∈ B_z` and `v + η ≠ 0`, then (Alt3) holds with the partner `z`.
* **Proposition P4.19 (Lemma 3.60.25 in any frame).** `exists_dominant_of_lt` ((c) implies (b)), `untwisted_of_dominant` ((b) implies (a)), `lt_of_untwisted` ((a) implies (c)), and `untwisted_iff_lt` and `dominant_iff_lt` (the equivalences). `lt_iff_lt_real` is the form `ν(v) < pδ + (p - 1)λ` of (c) for a finite `δ`.
* **Lemma P4.15, the valuation parts.** `valuation_artinSchreier_of_neg` and `valuation_artinSchreier_nonneg` (the directness argument of part 1), `artinSchreier_ne_of_not_isNsmulValue` (an element of negative value outside `pΓ` is not in `℘(H)`), and `valuation_add_eq_min` and `valuation_sub_eq_min` (the formula `ν(θ - c) = min(ν(ρ - c), ν(z)/p)` of part 2 (b)).

## The repairs of the referee

* Lemma P4.14a: the proof is the one of Lemma 3.60.11 of the handbook, in a frame.
* Theorem P4.14, Remark 1: the hypotheses that `δ` is finite and not attained and that `p(δ + λ) < 0` are added. `not_isAttained_iff` has them.
* Theorem P4.14, Remark 2: over `B = h(K₀)` the obstruction does not occur, because `h(K₀)` is defectless (Theorem 4.2.5 of the handbook and the argument after it), and by Lemma 4.2.40, part 2, each `α` in a finite extension of `h(K₀)` with `α ∉ h(K₀)` has a best approximation in `h(K₀)`. So `dist(η, h(K₀))` is attained, and the hypothesis `hna` fails. This remark is in this text only. It is not formalized.
* Lemma P4.15: the citations are Setting H of Section 3.60 of the handbook for the Hahn field, and Lemmas 9.28.1 and 9.28.2 for the defect conclusion.
* Corollary P4.18: "(b) of Theorem P2.8" is Theorem 9.28.27 of the handbook.
* Proposition P4.19: the last sentence holds for `a = A + C t₂ + B t₂ ^ p` not in `N₂ ^ p`, with `C ≠ 0`. In this file the hypothesis `b ∉ M ^ p` is the hypothesis `hb`, and it is used only by the input `hcoord` (Proposition P4.11, part 3, where it gives the membership in `S_b`). The hypothesis `C ≠ 0` is `hv0`. Lemma 4.5.10 of the handbook has no sign condition on `μ`, so (b) implies (a) needs none. In the frame `(N₁, N₂, t₂)` under (T), with `λ = λ₂`, `B' = N₁`, `v = C` and `η = β`, condition (c) is the negation of the criterion `pδ + (p - 1)λ₂ ≤ ν(C)` of case (ii) of Lemma 3.60.25. So an untwisted element `d ^ p a + E ^ p` generates `N₂` over `N₁` if and only if `a` is in case (i) of Lemma 3.60.25.

## The choices

* The frame axioms that are not in Lean are fields of `IsFrame`: the density of Lemma 4.5.8 over `B` (Lemma 9.26.10, part 1, of the handbook), and the distance formula of Proposition 9.26.6. The algebraic point test is the field `apt`. The fields do not say that `B` is henselian or that `L / B` is immediate: the proofs here do not use it.
* Corollary P4.18 has two named inputs. `hcoord` is Lemma 9.26.10, part 2, of the handbook: if `M(F) = {1}`, then `N = h(E₀(F(W), z))`. `hframe` is Lemma P4.1, part 2, of the note: a generator `V` with `N = h(E₀(V, z))` gives a frame `(B_z, N, V)`.
* Proposition P4.19 has two named inputs about an abstract predicate `IsSecond` (the second member of a generating pair `(u', V')` of `M`). `hcoord` is Proposition P4.11, part 3, with `d = 1`: under `b ∉ M ^ p`, `M(F_b + G ^ p) = {1}` makes `b + G(s) ^ p` a second member. `happrox` is Proposition P4.11, part 1, with Lemma 9.26.10, part 3: the good approximants of a second member have `M = {1}`.
* The henselizations are the henselizations inside the algebraically closed field `Ω` (`Singularity.henselization`), as in `Singularity.T5DominantCounterexample`, and the field `B_z` of Corollary P4.18 is an abstract subfield `B`. The valuation `ν` of the frame and the valuation ring `W` of the henselizations are not linked: the inputs `hcoord` and `hframe` carry the link.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* The inputs of the choices above are not derived from the data of Part T5-R here.
* Lemma P4.15: the existence part of part 1 (the decomposition `H = ℘(H) + H_od^-` with Hahn series supports and the condition (FD)), part 2 (a), and the ramified and defect conclusions of part 2 (b) (they need the monomial condition (Mon), Setting H of Section 3.60 and Lemmas 9.28.1 and 9.28.2 of the handbook) are not formalized. Lean has no Hahn field with the value group `Γ` and the residue field `k` of Setting H in this project.
* Remark 2 after Theorem P4.14 is not formalized (see above).
* Theorem P4.16, Proposition P4.17 and Proposition P4.20 of the note are not formalized.

## References

* The handbook, Volume 9, Section 9.26 (Definition 9.26.2, Proposition 9.26.6, Lemma 9.26.10), Section 9.28 (Lemmas 9.28.1 and 9.28.2, Theorem 9.28.27), Section 3.60 (Setting H, Lemmas 3.60.11 and 3.60.25), Section 4.5 (Lemmas 4.5.8, 4.5.10 and 4.5.11), Theorem 4.2.5 and Lemma 4.2.40.
* The fourth research note on the dominant index question, Lemma P4.14a, Theorem P4.14, Lemma P4.15, Corollary P4.18 and Proposition P4.19, and its referee report.
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5FrameSuprema

open T5OddClasses T5DominantCounterexample

/-! ### Arithmetic in `WithTop ℝ` -/

section WithTopReal

theorem nsmul_coe_add (p : ℕ) (a b : ℝ) :
    p • ((a : WithTop ℝ) + (b : WithTop ℝ)) = ((p * (a + b) : ℝ) : WithTop ℝ) := by
  rw [← WithTop.coe_add, coe_mul_eq_nsmul]

theorem coe_le_add_coe_iff (a b : ℝ) (x : WithTop ℝ) :
    (a : WithTop ℝ) ≤ x + b ↔ ((a - b : ℝ) : WithTop ℝ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

theorem add_coe_lt_coe_iff (x : WithTop ℝ) (a b : ℝ) :
    x + b < (a : WithTop ℝ) ↔ x < ((a - b : ℝ) : WithTop ℝ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem coe_lt_nsmul_add {p : ℕ} (hp : 0 < p) {r lam : ℝ} {y : WithTop ℝ}
    (h : (r : WithTop ℝ) < y) : ((p * (r + lam) : ℝ) : WithTop ℝ) < p • (y + lam) := by
  rw [← nsmul_coe_add]
  exact nsmul_lt_nsmul_of_lt (WithTop.add_lt_add_right WithTop.coe_ne_top h) hp.ne'

end WithTopReal

/-! ### Distances, classes and frames -/

section Defs

variable {Ω : Type*} [Field Ω]

/-- The values `ν(e - b)` with `b ∈ B`. The distance `dist(e, B)` is the least upper bound of this set. -/
def valSet (ν : AddValuation Ω (WithTop ℝ)) (B : Subfield Ω) (e : Ω) : Set (WithTop ℝ) :=
  {γ | ∃ b ∈ B, ν (e - b) = γ}

/-- **The Artin-Schreier class** `[g] = g + ℘(L)`. -/
def asClass (p : ℕ) (L : Subfield Ω) (g : Ω) : Set Ω :=
  {e | ∃ c ∈ L, e = g + (c ^ p - c)}

/-- The union of the sets `valSet ν B e` for `e ∈ [g]`. The frame supremum `D_B(g) = sup_{e ∈ [g]} dist(e, B)` is the least upper bound of this set. -/
def frameSupSet (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) :
    Set (WithTop ℝ) :=
  {γ | ∃ e ∈ asClass p L g, γ ∈ valSet ν B e}

/-- The value `γ` is attained in `[g]`: `dist(e, B) = γ` for some `e ∈ [g]`. -/
def IsAttained (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω)
    (γ : WithTop ℝ) : Prop :=
  ∃ e ∈ asClass p L g, IsLUB (valSet ν B e) γ

/-- The polynomial `F = a + v X + (η X) ^ p = a + v X + u X ^ p` with `u = η ^ p`. -/
noncomputable def fPoly (p : ℕ) (a v η : Ω) : Polynomial Ω :=
  C a + C v * X + (C η * X) ^ p

/-- **A frame** `(B, L, W)` with `λ = dist(W, B)` (Section 9.26 of the handbook). The element `W ∈ L` is a t-element over `B` (Definition 9.26.2): its distance `λ` is finite, and `ν(W - r) < λ` for each `r` algebraic over `B` (`apt`). The field `dense` is Lemma 4.5.8 over `B` (Lemma 9.26.10, part 1), and the field `dist_eq` is Proposition 9.26.6: `dist(P(W), B) = μ_P` for each nonconstant `P ∈ B[X]`. -/
structure IsFrame (ν : AddValuation Ω (WithTop ℝ)) (B L : Subfield Ω) (W : Ω) (lam : ℝ) :
    Prop where
  le : B ≤ L
  mem : W ∈ L
  isLUB : IsLUB (valSet ν B W) (lam : WithTop ℝ)
  dense : ∀ c ∈ L, ∀ γ : ℝ, ∃ G ∈ coeffs B, (γ : WithTop ℝ) < ν (c - G.eval W)
  apt : ∀ r : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval r = 0) → ν (W - r) < lam
  dist_eq : ∀ F ∈ coeffs B, 0 < F.natDegree →
    IsLUB (valSet ν B (F.eval W)) (minWeight ν lam W F)

end Defs

/-! ### Basic facts on classes and distances -/

section Basic

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω}

omit [CharP Ω p] in
theorem self_mem_asClass (g : Ω) : g ∈ asClass p L g :=
  ⟨0, zero_mem L, by rw [zero_pow hp.out.ne_zero, sub_zero, add_zero]⟩

theorem asClass_eq_of_sub {g e d : Ω} (hd : d ∈ L) (h : g = e + (d ^ p - d)) :
    asClass p L g = asClass p L e := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨d + c, add_mem hd hc, by rw [h, add_pow_char]; ring⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c - d, sub_mem hc hd, by rw [h, sub_pow_char]; ring⟩

theorem asClass_eq_of_mem {g e : Ω} (he : e ∈ asClass p L g) : asClass p L e = asClass p L g := by
  obtain ⟨c, hc, rfl⟩ := he
  exact asClass_eq_of_sub hc rfl

omit hp [CharP Ω p] in
theorem frameSupSet_congr {g e : Ω} (h : asClass p L g = asClass p L e) :
    frameSupSet ν p B L g = frameSupSet ν p B L e := by
  simp only [frameSupSet, h]

omit hp [CharP Ω p] in
theorem isAttained_congr {g e : Ω} (h : asClass p L g = asClass p L e) (γ : WithTop ℝ) :
    IsAttained ν p B L g γ ↔ IsAttained ν p B L e γ := by
  simp only [IsAttained, h]

theorem artinSchreier_neg (c : Ω) : (-c) ^ p - (-c) = -(c ^ p - c) := by
  have h : (-c) ^ p + c ^ p = 0 := by
    rw [← add_pow_char, neg_add_cancel, zero_pow hp.out.ne_zero]
  linear_combination h

omit hp [CharP Ω p] in
theorem valSet_sub (η : Ω) {b : Ω} (hb : b ∈ B) : valSet ν B (η - b) = valSet ν B η := by
  ext γ
  constructor
  · rintro ⟨b', hb', rfl⟩
    exact ⟨b + b', add_mem hb hb', by congr 1; ring⟩
  · rintro ⟨b', hb', rfl⟩
    exact ⟨b' - b, sub_mem hb' hb, by congr 1; ring⟩

omit hp [CharP Ω p] in
/-- If `dist(y, B) = μ < ν(x - y)`, then `x` and `y` have the same values over `B`. -/
theorem valSet_eq_of_lt {x y : Ω} {μ : WithTop ℝ} (h : IsLUB (valSet ν B y) μ)
    (hlt : μ < ν (x - y)) : valSet ν B x = valSet ν B y := by
  have key : ∀ b ∈ B, ν (x - b) = ν (y - b) := fun b hb => by
    have hle : ν (y - b) ≤ μ := h.1 ⟨b, hb, rfl⟩
    rw [show x - b = (x - y) + (y - b) by ring,
      AddValuation.map_add_eq_of_lt_right ν (hle.trans_lt hlt)]
  ext γ
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, (key b hb).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, key b hb⟩

omit [CharP Ω p] in
/-- Elements `b ∈ B` that bring `ν(η - b)` above a threshold below `δ`, with `p(ν(η - b) + λ)` above `x`. -/
theorem exists_lt_nsmul_and_lt {η : Ω} {δ x y : WithTop ℝ} {lam : ℝ}
    (hδ : IsLUB (valSet ν B η) δ) (hx : x ≠ ⊤) (hxδ : x < p • (δ + lam)) (hy : y < δ) :
    ∃ b ∈ B, x < p • (ν (η - b) + lam) ∧ y < ν (η - b) := by
  lift x to ℝ using hx
  lift y to ℝ using ne_top_of_lt hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr : ((max (x / p - lam) y : ℝ) : WithTop ℝ) < δ := by
    induction δ using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top _
    | coe d =>
      rw [nsmul_coe_add] at hxδ
      have h1 : x < p * (d + lam) := WithTop.coe_lt_coe.1 hxδ
      have h2 : y < d := WithTop.coe_lt_coe.1 hy
      rw [WithTop.coe_lt_coe, max_lt_iff]
      refine ⟨?_, h2⟩
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp0]
      linarith
  obtain ⟨γ, ⟨b, hb, rfl⟩, hγ⟩ := (lt_isLUB_iff hδ).1 hr
  refine ⟨b, hb, ?_, (WithTop.coe_le_coe.2 (le_max_right _ _)).trans_lt hγ⟩
  have := coe_lt_nsmul_add hp.out.pos (lam := lam)
    ((WithTop.coe_le_coe.2 (le_max_left _ _)).trans_lt hγ)
  rwa [show (p : ℝ) * (x / p - lam + lam) = x by field_simp; ring] at this

omit [CharP Ω p] in
/-- The same with no second threshold. -/
theorem exists_lt_nsmul {η : Ω} {δ x : WithTop ℝ} {lam : ℝ}
    (hδ : IsLUB (valSet ν B η) δ) (hx : x ≠ ⊤) (hxδ : x < p • (δ + lam)) :
    ∃ b ∈ B, x < p • (ν (η - b) + lam) := by
  lift x to ℝ using hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr : ((x / p - lam : ℝ) : WithTop ℝ) < δ := by
    induction δ using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top _
    | coe d =>
      rw [nsmul_coe_add] at hxδ
      have h1 : x < p * (d + lam) := WithTop.coe_lt_coe.1 hxδ
      rw [WithTop.coe_lt_coe, sub_lt_iff_lt_add, div_lt_iff₀ hp0]
      linarith
  obtain ⟨γ, ⟨b, hb, rfl⟩, hγ⟩ := (lt_isLUB_iff hδ).1 hr
  refine ⟨b, hb, ?_⟩
  have := coe_lt_nsmul_add hp.out.pos (lam := lam) hγ
  rwa [show (p : ℝ) * (x / p - lam + lam) = x by field_simp; ring] at this

end Basic

/-! ### The polynomial `F = a + v X + u X ^ p` and its weights -/

section Poly

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {lam : ℝ} {W : Ω}

theorem eval_hasseDeriv_C_mul_X (v x : Ω) {i : ℕ} (hi : 1 ≤ i) :
    (hasseDeriv i (C v * X)).eval x = if i = 1 then v else 0 := by
  split_ifs with h
  · subst h
    rw [hasseDeriv_one', derivative_C_mul_X, eval_C]
  · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ ((natDegree_C_mul_le v X).trans_lt
      (natDegree_X_le.trans_lt (by omega))), eval_zero]

/-- **(HD1) for `F`.** `F^[1] = v`, `F^[p] = η ^ p = u`, and the other Hasse derivatives of positive order vanish. -/
theorem eval_hasseDeriv_fPoly (a v η x : Ω) {i : ℕ} (hi : 1 ≤ i) :
    (hasseDeriv i (fPoly p a v η)).eval x =
      (if i = 1 then v else 0) + (if i = p then η ^ p else 0) := by
  rw [fPoly, (hasseDeriv i).map_add, (hasseDeriv i).map_add, hasseDeriv_C i a hi, zero_add,
    eval_add, eval_hasseDeriv_C_mul_X v x hi, eval_hasseDeriv_pow_char]
  congr 1
  by_cases hd : p ∣ i
  · obtain ⟨j, rfl⟩ := hd
    have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    rw [ite_eq_left (dvd_mul_right p j), Nat.mul_div_cancel_left j hp.out.pos,
      eval_hasseDeriv_C_mul_X η x hj]
    by_cases hj1 : j = 1
    · subst hj1
      simp
    · rw [ite_eq_right hj1, ite_eq_right, zero_pow hp.out.ne_zero]
      intro h
      exact hj1 (Nat.eq_of_mul_eq_mul_left hp.out.pos (h.trans (mul_one p).symm))
  · rw [ite_eq_right hd, ite_eq_right]
    rintro rfl
    exact hd dvd_rfl

omit hp [CharP Ω p] in
theorem eval_fPoly (a v η x : Ω) : (fPoly p a v η).eval x = a + v * x + η ^ p * x ^ p := by
  rw [fPoly]
  simp [mul_pow]

omit hp [CharP Ω p] in
theorem fPoly_mem_coeffs {B : Subfield Ω} {a v η : Ω} (ha : a ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B) :
    fPoly p a v η ∈ coeffs B := by
  rw [fPoly, mul_pow, ← C_pow]
  exact add_mem (add_mem (C_mem_coeffs ha) (mul_mem (C_mem_coeffs hv) (X_mem_coeffs B)))
    (mul_mem (C_mem_coeffs hu) (pow_mem (X_mem_coeffs B) p))

/-- **The normalization.** `g - ℘(bW) = A₀ + (v + b) W + (η - b) ^ p W ^ p`. -/
theorem eval_fPoly_shift (a v η b x : Ω) :
    (fPoly p a v η).eval x = (fPoly p a (v + b) (η - b)).eval x + ((b * x) ^ p - b * x) := by
  rw [eval_fPoly, eval_fPoly, sub_pow_char, mul_pow]
  ring

theorem fPoly_add_pow (a v η b : Ω) : fPoly p a v η + (C (-b) * X) ^ p = fPoly p a v (η - b) := by
  rw [fPoly, fPoly, add_assoc, ← add_pow_char, ← add_mul, ← C_add, ← sub_eq_add_neg]

omit [CharP Ω p] in
theorem weight_add_of_eval_zero {F Y : Polynomial Ω} {i : ℕ}
    (h : (hasseDeriv i F).eval W = 0) : weight ν lam W (F + Y) i = weight ν lam W Y i := by
  rw [weight, weight, (hasseDeriv i).map_add, eval_add, h, zero_add]

omit [CharP Ω p] in
theorem weight_add_of_eval_zero' {F Y : Polynomial Ω} {i : ℕ}
    (h : (hasseDeriv i Y).eval W = 0) : weight ν lam W (F + Y) i = weight ν lam W F i := by
  rw [weight, weight, (hasseDeriv i).map_add, eval_add, h, add_zero]

theorem weight_fPoly_one (a v η : Ω) : weight ν lam W (fPoly p a v η) 1 = ν v + lam := by
  rw [weight, eval_hasseDeriv_fPoly _ _ _ _ le_rfl, ite_eq_left rfl, ite_eq_right hp.out.one_lt.ne, add_zero,
    Nat.cast_one, one_mul]

theorem weight_fPoly_p (a v η : Ω) : weight ν lam W (fPoly p a v η) p = p • (ν η + lam) := by
  rw [weight, eval_hasseDeriv_fPoly _ _ _ _ hp.out.one_lt.le, ite_eq_right hp.out.one_lt.ne', ite_eq_left rfl,
    zero_add, AddValuation.map_pow, coe_mul_eq_nsmul, smul_add]

theorem weight_fPoly_of_ne (a v η : Ω) {i : ℕ} (hi : 1 ≤ i) (h1 : i ≠ 1) (hpi : i ≠ p) :
    weight ν lam W (fPoly p a v η) i = ⊤ := by
  rw [weight, eval_hasseDeriv_fPoly _ _ _ _ hi, ite_eq_right h1, ite_eq_right hpi, add_zero,
    AddValuation.map_zero, WithTop.top_add]

theorem minWeight_fPoly (a v η : Ω) :
    minWeight ν lam W (fPoly p a v η) = min (ν v + lam) (p • (ν η + lam)) := by
  apply le_antisymm
  · exact le_min ((minWeight_le le_rfl).trans_eq (weight_fPoly_one a v η))
      ((minWeight_le hp.out.one_lt.le).trans_eq (weight_fPoly_p a v η))
  · apply le_minWeight
    intro i hi
    by_cases h1 : i = 1
    · rw [h1, weight_fPoly_one]
      exact min_le_left _ _
    by_cases hpi : i = p
    · rw [hpi, weight_fPoly_p]
      exact min_le_right _ _
    rw [weight_fPoly_of_ne a v η hi h1 hpi]
    exact le_top

/-- If `w₁(F) < w_p(F)`, then `μ_F = w₁(F)` and `M(F) = {1}`. -/
theorem dominantSet_fPoly {a v η : Ω} (hlt : ν v + lam < p • (ν η + lam)) :
    dominantSet ν lam W (fPoly p a v η) = {1} := by
  have hmin : minWeight ν lam W (fPoly p a v η) = ν v + lam := by
    rw [minWeight_fPoly, min_eq_left hlt.le]
  ext i
  simp only [dominantSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, hmin]
  constructor
  · rintro ⟨hi, -, hw⟩
    by_contra h1
    by_cases hpi : i = p
    · rw [hpi, weight_fPoly_p] at hw
      exact hlt.ne' hw
    · rw [weight_fPoly_of_ne a v η hi h1 hpi] at hw
      exact (ne_top_of_lt hlt) hw.symm
  · rintro rfl
    exact ⟨le_rfl, ne_top_of_lt hlt, weight_fPoly_one a v η⟩

/-! ### The approximants `P = F + ℘(G)` -/

theorem eval_hasseDeriv_ap (a v η x : Ω) (G : Polynomial Ω) (i : ℕ) :
    (hasseDeriv i (fPoly p a v η + (G ^ p - G))).eval x = (hasseDeriv i (fPoly p a v η)).eval x +
      ((if p ∣ i then (hasseDeriv (i / p) G).eval x ^ p else 0) - (hasseDeriv i G).eval x) := by
  rw [(hasseDeriv i).map_add, map_sub (hasseDeriv i), eval_add, eval_sub, eval_hasseDeriv_pow_char]

/-- `w₁(P) = ν(v - G^[1](W)) + λ`. -/
theorem weight_ap_one (a v η : Ω) (G : Polynomial Ω) :
    weight ν lam W (fPoly p a v η + (G ^ p - G)) 1 = ν (v - (hasseDeriv 1 G).eval W) + lam := by
  rw [weight, eval_hasseDeriv_ap, eval_hasseDeriv_fPoly _ _ _ _ le_rfl, ite_eq_left rfl,
    ite_eq_right hp.out.one_lt.ne, ite_eq_right (Nat.Prime.not_dvd_one hp.out), add_zero, zero_sub,
    ← sub_eq_add_neg, Nat.cast_one, one_mul]

/-- `P^[p](W) + G^[p](W) = (η + G^[1](W)) ^ p`, so `min(w_p(P), w_p(G)) ≤ p(ν(η + G^[1](W)) + λ)`. -/
theorem weight_ap_p_min (a v η : Ω) (G : Polynomial Ω) :
    min (weight ν lam W (fPoly p a v η + (G ^ p - G)) p) (weight ν lam W G p) ≤
      p • (ν (η + (hasseDeriv 1 G).eval W) + lam) := by
  have e : (hasseDeriv p (fPoly p a v η + (G ^ p - G))).eval W + (hasseDeriv p G).eval W =
      (η + (hasseDeriv 1 G).eval W) ^ p := by
    rw [eval_hasseDeriv_ap, eval_hasseDeriv_fPoly _ _ _ _ hp.out.one_lt.le,
      ite_eq_right hp.out.one_lt.ne', ite_eq_left (rfl : p = p), ite_eq_left (dvd_refl p),
      Nat.div_self hp.out.pos, add_pow_char]
    ring
  rw [weight, weight, min_add_add_right_eq]
  calc min (ν ((hasseDeriv p (fPoly p a v η + (G ^ p - G))).eval W))
        (ν ((hasseDeriv p G).eval W)) + (((p : ℝ) * lam : ℝ) : WithTop ℝ)
      ≤ ν ((hasseDeriv p (fPoly p a v η + (G ^ p - G))).eval W + (hasseDeriv p G).eval W) +
          (((p : ℝ) * lam : ℝ) : WithTop ℝ) := add_le_add (AddValuation.map_add ν _ _) le_rfl
    _ = p • (ν (η + (hasseDeriv 1 G).eval W) + lam) := by
      rw [e, AddValuation.map_pow, coe_mul_eq_nsmul, smul_add]

/-- If `h ≥ 2` lies in `M(G)` and `μ_G < 0`, then `w_{ph}(P) = p μ_G`. -/
theorem weight_ap_mul (a v η : Ω) {G : Polynomial Ω} {h : ℕ} (hh : 2 ≤ h)
    (hGh : weight ν lam W G h = minWeight ν lam W G) (hneg : minWeight ν lam W G < 0) :
    weight ν lam W (fPoly p a v η + (G ^ p - G)) (p * h) = p • minWeight ν lam W G := by
  have h2p : 2 ≤ p := hp.out.two_le
  have h4 : p * 2 ≤ p * h := Nat.mul_le_mul_left p hh
  have hzero : (hasseDeriv (p * h) (fPoly p a v η)).eval W = 0 := by
    rw [eval_hasseDeriv_fPoly _ _ _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have hGp : weight ν lam W (G ^ p) (p * h) = p • minWeight ν lam W G := by
    rw [weight_pow_char_mul, hGh]
  have hlt : weight ν lam W (G ^ p) (p * h) < weight ν lam W (-G) (p * h) := by
    rw [hGp, weight_neg]
    exact (nsmul_lt_self_of_neg hneg hp.out.one_lt).trans_le (minWeight_le (by omega))
  rw [weight_add_of_eval_zero hzero, sub_eq_add_neg, weight_add_eq_left hlt, hGp]

/-- **The core of part 1 and of Proposition P4.2, part 3.** If `ν(v) + λ < 0` and `ν(v) < ν(η)`, then `μ_P ≤ ν(v) + λ` for each `P = F + ℘(G)`. -/
theorem minWeight_ap_le {a v η : Ω} (hneg : ν v + lam < 0) (hlt : ν v < ν η)
    (G : Polynomial Ω) : minWeight ν lam W (fPoly p a v η + (G ^ p - G)) ≤ ν v + lam := by
  by_contra hcon
  rw [not_le] at hcon
  have hw : ∀ i, 1 ≤ i → ν v + lam < weight ν lam W (fPoly p a v η + (G ^ p - G)) i :=
    fun i hi => hcon.trans_le (minWeight_le hi)
  have h1 := hw 1 le_rfl
  rw [weight_ap_one] at h1
  have hv1 : ν v < ν (v - (hasseDeriv 1 G).eval W) := lt_of_add_lt_add_right_coe h1
  have hG1 : ν ((hasseDeriv 1 G).eval W) = ν v := by
    rw [show (hasseDeriv 1 G).eval W = v + -(v - (hasseDeriv 1 G).eval W) by ring,
      AddValuation.map_add_eq_of_lt_left ν (by rw [AddValuation.map_neg]; exact hv1)]
  have hGw1 : weight ν lam W G 1 = ν v + lam := by
    rw [weight, hG1, Nat.cast_one, one_mul]
  have hμle : minWeight ν lam W G ≤ ν v + lam := (minWeight_le le_rfl).trans_eq hGw1
  have hμneg : minWeight ν lam W G < 0 := hμle.trans_lt hneg
  rcases hμle.lt_or_eq with hμlt | hμeq
  · obtain ⟨h, hh, hGh⟩ := exists_weight_eq_minWeight (ne_top_of_lt hμneg)
    have hh2 : 2 ≤ h := by
      by_contra h2
      have h1' : h = 1 := by omega
      rw [h1', hGw1] at hGh
      exact hμlt.ne hGh.symm
    have := hw (p * h) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.out.ne_zero (by omega)))
    rw [weight_ap_mul a v η hh2 hGh hμneg] at this
    exact absurd this (not_lt.2 ((nsmul_lt_self_of_neg hμneg hp.out.one_lt).trans hμlt).le)
  · have hηG : ν (η + (hasseDeriv 1 G).eval W) = ν v := by
      rw [AddValuation.map_add_eq_of_lt_right ν (by rw [hG1]; exact hlt), hG1]
    have hmin := weight_ap_p_min (ν := ν) (lam := lam) (W := W) a v η G
    rw [hηG] at hmin
    have hp1 := hw p hp.out.one_lt.le
    have hp2 : ν v + lam ≤ weight ν lam W G p := by
      rw [← hμeq]
      exact minWeight_le hp.out.one_lt.le
    have : ν v + lam ≤ p • (ν v + lam) := (le_min hp1.le hp2).trans hmin
    exact absurd (nsmul_lt_self_of_neg hneg hp.out.one_lt) (not_lt.2 this)

/-- **The core of part 2 of Theorem P4.14.** If `τ < 0`, `τ ≤ ν(v) + λ` (the normalization (N)) and `p(ν(η + G^[1](W)) + λ) < τ`, then `μ_P < τ`. -/
theorem minWeight_ap_lt {a v η : Ω} {G : Polynomial Ω} {τ : WithTop ℝ} (hτ : τ < 0)
    (hN : τ ≤ ν v + lam) (hη : p • (ν (η + (hasseDeriv 1 G).eval W) + lam) < τ) :
    minWeight ν lam W (fPoly p a v η + (G ^ p - G)) < τ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hw : ∀ i, 1 ≤ i → τ ≤ weight ν lam W (fPoly p a v η + (G ^ p - G)) i :=
    fun i hi => hcon.trans (minWeight_le hi)
  have hGp : τ ≤ weight ν lam W G p := by
    by_cases hμ : 0 ≤ minWeight ν lam W G
    · exact hτ.le.trans (hμ.trans (minWeight_le hp.out.one_lt.le))
    rw [not_le] at hμ
    obtain ⟨h, hh, hGh⟩ := exists_weight_eq_minWeight (ne_top_of_lt hμ)
    rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl | hh2
    · have h1 := hw 1 le_rfl
      rw [weight_ap_one] at h1
      have hle : min (ν v) (ν (v - (hasseDeriv 1 G).eval W)) ≤ ν ((hasseDeriv 1 G).eval W) := by
        have := AddValuation.map_sub ν v (v - (hasseDeriv 1 G).eval W)
        rwa [sub_sub_cancel] at this
      have hG1 : τ ≤ weight ν lam W G 1 := by
        rw [weight, Nat.cast_one, one_mul]
        calc τ ≤ min (ν v + lam) (ν (v - (hasseDeriv 1 G).eval W) + lam) := le_min hN h1
          _ = min (ν v) (ν (v - (hasseDeriv 1 G).eval W)) + lam := min_add_add_right_eq _ _ _
          _ ≤ ν ((hasseDeriv 1 G).eval W) + lam := add_le_add hle le_rfl
      exact (hG1.trans_eq hGh).trans (minWeight_le hp.out.one_lt.le)
    · have := hw (p * h) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.out.ne_zero (by omega)))
      rw [weight_ap_mul a v η hh2 hGh hμ] at this
      exact this.trans ((nsmul_lt_self_of_neg hμ hp.out.one_lt).le.trans
        (minWeight_le hp.out.one_lt.le))
  have hP := hw p hp.out.one_lt.le
  exact absurd ((le_min hP hGp).trans (weight_ap_p_min a v η G)) (not_le.2 hη)

end Poly

/-! ### Approximation in a frame -/

section Frame

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- Each `e ∈ [F(W)]` is close to `P(W)` for some `P = F + ℘(G)` with `G ∈ B[X]`: `ν(e - P(W)) > 0`. -/
theorem exists_approx (hF : IsFrame ν B L W lam) {F : Polynomial Ω} {e : Ω}
    (he : e ∈ asClass p L (F.eval W)) :
    ∃ G ∈ coeffs B, 0 < ν (e - (F + (G ^ p - G)).eval W) := by
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨G, hG, hGv⟩ := hF.dense c hc 0
  have hGv' : 0 < ν (c - G.eval W) := by
    rw [← WithTop.coe_zero]
    exact hGv
  refine ⟨G, hG, ?_⟩
  have e1 : F.eval W + (c ^ p - c) - (F + (G ^ p - G)).eval W =
      (c - G.eval W) ^ p - (c - G.eval W) := by
    rw [eval_add, eval_sub, eval_pow, sub_pow_char]
    ring
  rw [e1, valuation_artinSchreier_of_pos hGv']
  exact hGv'

omit [CharP Ω p] hp in
theorem isLUB_valSet_of_approx (hF : IsFrame ν B L W lam) {P : Polynomial Ω} (hP : P ∈ coeffs B)
    (hneg : minWeight ν lam W P < 0) {e : Ω} (hpos : 0 < ν (e - P.eval W)) :
    IsLUB (valSet ν B e) (minWeight ν lam W P) := by
  have hd := hF.dist_eq P hP (natDegree_pos_of_minWeight_ne_top (ne_top_of_lt hneg))
  rw [valSet_eq_of_lt hd (hneg.trans hpos)]
  exact hd

/-- With the hypotheses of the core of part 1, each `e ∈ [F(W)]` has `dist(e, B) ≤ ν(v) + λ`. -/
theorem exists_isLUB_le (hF : IsFrame ν B L W lam) {a v η : Ω} (ha : a ∈ B) (hv : v ∈ B)
    (hu : η ^ p ∈ B) (hneg : ν v + lam < 0) (hlt : ν v < ν η) {e : Ω}
    (he : e ∈ asClass p L ((fPoly p a v η).eval W)) :
    ∃ γ ≤ ν v + lam, IsLUB (valSet ν B e) γ := by
  obtain ⟨G, hG, hpos⟩ := exists_approx hF he
  have hle := minWeight_ap_le (a := a) (W := W) hneg hlt G
  exact ⟨_, hle, isLUB_valSet_of_approx hF
    (add_mem (fPoly_mem_coeffs ha hv hu) (sub_mem (pow_mem hG p) hG)) (hle.trans_lt hneg) hpos⟩

/-- If `ν(v) + λ < 0`, `ν(v) < ν(η)` and `w₁(F) < w_p(F)`, then `D_B(F(W)) = ν(v) + λ`, attained at `F(W)`. -/
theorem isLUB_frameSup_of_core (hF : IsFrame ν B L W lam) {a v η : Ω} (ha : a ∈ B) (hv : v ∈ B)
    (hu : η ^ p ∈ B) (hneg : ν v + lam < 0) (hlt : ν v < ν η)
    (hdom : ν v + lam < p • (ν η + lam)) :
    IsLUB (frameSupSet ν p B L ((fPoly p a v η).eval W)) (ν v + lam) ∧
      IsAttained ν p B L ((fPoly p a v η).eval W) (ν v + lam) := by
  have hd : IsLUB (valSet ν B ((fPoly p a v η).eval W)) (ν v + lam) := by
    have := hF.dist_eq _ (fPoly_mem_coeffs ha hv hu) (natDegree_pos_of_minWeight_ne_top (Λ := lam) (T := W)
      (by rw [minWeight_fPoly, min_eq_left hdom.le]; exact ne_top_of_lt hneg))
    rwa [minWeight_fPoly, min_eq_left hdom.le] at this
  refine ⟨⟨?_, fun x hx => hd.2 fun γ hγ =>
    hx ⟨(fPoly p a v η).eval W, self_mem_asClass _, hγ⟩⟩, (fPoly p a v η).eval W,
    self_mem_asClass _, hd⟩
  rintro γ ⟨e, he, hγ⟩
  obtain ⟨γ', hγ', he'⟩ := exists_isLUB_le hF ha hv hu hneg hlt he
  exact (he'.1 hγ).trans hγ'

/-- **Proposition P4.2, part 3, in a frame.** If `(B, L, V)` is a frame with `λ' = dist(V, B) < 0`, then the frame supremum of `[V]` is `λ'`, and it is attained at `V`. -/
theorem isLUB_frameSup_of_isFrame {V : Ω} {lam' : ℝ} (hV : IsFrame ν B L V lam') (hneg : lam' < 0) :
    IsLUB (frameSupSet ν p B L V) lam' ∧ IsAttained ν p B L V lam' := by
  have h := isLUB_frameSup_of_core (p := p) (a := 0) (v := 1) (η := 0) hV (zero_mem B) (one_mem B)
    (by rw [zero_pow hp.out.ne_zero]; exact zero_mem B)
    (by rw [AddValuation.map_one, zero_add]; exact_mod_cast hneg)
    (by rw [AddValuation.map_one, AddValuation.map_zero]; exact WithTop.coe_lt_top 0)
    (by rw [AddValuation.map_zero, WithTop.top_add, nsmul_top_eq hp.out.ne_zero,
      AddValuation.map_one, zero_add]; exact WithTop.coe_lt_top _)
  have hev : (fPoly p (0 : Ω) 1 0).eval V = V := by
    rw [eval_fPoly]
    simp [zero_pow hp.out.ne_zero]
  rw [hev, AddValuation.map_one, zero_add] at h
  exact h

end Frame

/-! ### Lemma P4.14a: algebraic elements in a frame -/

section Algebraic

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {B L : Subfield Ω} {W : Ω}
  {lam : ℝ}

theorem val_prod_eq {b W : Ω} (m : Multiset Ω) (h : ∀ r ∈ m, ν (b - r) = ν (W - r)) :
    ν ((m.map fun r => b - r).prod) = ν ((m.map fun r => W - r).prod) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      AddValuation.map_mul, AddValuation.map_mul, h a (by simp),
      ih fun r hr => h r (Multiset.mem_cons_of_mem hr)]

theorem comp_mem_coeffs {f G : Polynomial Ω} (hf : f ∈ coeffs B) (hG : G ∈ coeffs B) :
    f.comp G ∈ coeffs B := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  exact sum_mem fun i _ => mul_mem (C_mem_coeffs (mem_coeffs.1 hf i)) (pow_mem hG i)

theorem exists_poly_of_pow_mem {p : ℕ} (hp0 : 0 < p) {η : Ω} (hu : η ^ p ∈ B) :
    ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0 :=
  ⟨X ^ p - C (η ^ p), sub_mem (pow_mem (X_mem_coeffs B) p) (C_mem_coeffs hu),
    X_pow_sub_C_ne_zero hp0 _, by rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]⟩

variable [IsAlgClosed Ω]

theorem eval_eq_prod (H : Polynomial Ω) (y : Ω) :
    H.eval y = H.leadingCoeff * (H.roots.map fun r => y - r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := H))]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
  simp

/-- If all roots `r` of `H` have `ν(W - r) < λ = dist(W, B)`, then `ν(H(b)) = ν(H(W))` for some `b ∈ B`. -/
theorem exists_val_eval_eq {lam : WithTop ℝ} (hW : IsLUB (valSet ν B W) lam) {H : Polynomial Ω}
    (hroots : ∀ r ∈ H.roots, ν (W - r) < lam) :
    ∃ b ∈ B, ν (H.eval b) = ν (H.eval W) := by
  classical
  have hsep : ∃ b ∈ B, ∀ r ∈ H.roots, ν (W - r) < ν (W - b) := by
    by_cases hs : H.roots.toFinset.Nonempty
    · obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image H.roots.toFinset (fun r => ν (W - r)) hs
      obtain ⟨γ, ⟨b, hb, rfl⟩, hγ⟩ := (lt_isLUB_iff hW).1 (hroots r₀ (Multiset.mem_toFinset.1 hr₀))
      exact ⟨b, hb, fun r hr => (hmax r (Multiset.mem_toFinset.2 hr)).trans_lt hγ⟩
    · exact ⟨0, zero_mem B, fun r hr => (hs ⟨r, Multiset.mem_toFinset.2 hr⟩).elim⟩
  obtain ⟨b, hb, hbr⟩ := hsep
  refine ⟨b, hb, ?_⟩
  have hprod : ν ((H.roots.map fun r => b - r).prod) = ν ((H.roots.map fun r => W - r).prod) :=
    val_prod_eq _ fun r hr => by
      have h1 : ν (W - r) < ν (b - W) := by
        rw [AddValuation.map_sub_swap ν b W]
        exact hbr r hr
      rw [show b - r = (b - W) + (W - r) by ring, AddValuation.map_add_eq_of_lt_right ν h1]
  rw [eval_eq_prod H b, eval_eq_prod H W, AddValuation.map_mul, AddValuation.map_mul, hprod]

/-- **Lemma P4.14a, the key step** (the proof of Lemma 3.60.11 of the handbook). Let `η` be algebraic over `B` and `G ∈ B[X]`. Then `ν(η - G(W)) = ν(η - b)` for some `b ∈ B`. -/
theorem exists_mem_val_eq (hF : IsFrame ν B L W lam) {η : Ω}
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) {G : Polynomial Ω} (hG : G ∈ coeffs B) :
    ∃ b ∈ B, ν (η - b) = ν (η - G.eval W) := by
  by_cases hdeg : G.natDegree = 0
  · refine ⟨G.coeff 0, mem_coeffs.1 hG 0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, coeff_C_zero]
  obtain ⟨f, hf, hf0, hfη⟩ := hη
  have hh0 : G - C η ≠ 0 := fun h0 => hdeg (by rw [← natDegree_sub_C (a := η), h0, natDegree_zero])
  have hroots : ∀ r ∈ (G - C η).roots, ν (W - r) < lam := fun r hr => by
    have hr' : G.eval r = η := by
      have := ((mem_roots hh0).1 hr).eq_zero
      rwa [eval_sub, eval_C, sub_eq_zero] at this
    refine hF.apt r ⟨f.comp G, comp_mem_coeffs hf hG, ?_, by rw [eval_comp, hr', hfη]⟩
    rw [Ne, comp_eq_zero_iff, not_or]
    refine ⟨hf0, fun ⟨_, hGc⟩ => hdeg ?_⟩
    rw [hGc, natDegree_C]
  obtain ⟨b, hb, hbv⟩ := exists_val_eval_eq hF.isLUB hroots
  refine ⟨G.eval b, eval_mem_of_mem_coeffs hG hb, ?_⟩
  rw [eval_sub, eval_C, eval_sub, eval_C] at hbv
  rw [AddValuation.map_sub_swap ν η, AddValuation.map_sub_swap ν η, hbv]

/-- **Lemma P4.14a, part 1.** If `η` is algebraic over `B` and `dist(η, B)` is finite, then `η ∉ L`. -/
theorem not_mem_of_isAlgebraic (hF : IsFrame ν B L W lam) {η : Ω}
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) {δ : ℝ}
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) : η ∉ L := by
  intro hηL
  obtain ⟨G, hG, hGv⟩ := hF.dense η hηL δ
  obtain ⟨b, hb, hbv⟩ := exists_mem_val_eq hF hη hG
  exact absurd (hδ.1 ⟨b, hb, rfl⟩) (not_le.2 (by rw [hbv]; exact hGv))

/-- **Lemma P4.14a, part 2.** If `η` is algebraic over `B` and `dist(η, B)` is finite, then `{ν(η - c) : c ∈ L} = {ν(η - b) : b ∈ B}`. -/
theorem valSet_eq_of_isAlgebraic (hF : IsFrame ν B L W lam) {η : Ω}
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) {δ : ℝ}
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) : valSet ν L η = valSet ν B η := by
  have hηL := not_mem_of_isAlgebraic hF hη hδ
  ext γ
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hne : ν (η - c) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff, sub_eq_zero]
      rintro rfl
      exact hηL hc
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    obtain ⟨G, hG, hGv⟩ := hF.dense c hc r
    obtain ⟨b, hb, hbv⟩ := exists_mem_val_eq hF hη hG
    refine ⟨b, hb, ?_⟩
    rw [hbv, show η - G.eval W = (η - c) + (c - G.eval W) by ring,
      AddValuation.map_add_eq_of_lt_left ν (by rw [← hr]; exact hGv)]
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hF.le hb, rfl⟩

/-- **Lemma P4.14a, part 2, the distance.** `dist(η, L) = dist(η, B)`. -/
theorem isLUB_valSet_of_isAlgebraic (hF : IsFrame ν B L W lam) {η : Ω}
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) {δ : ℝ}
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) : IsLUB (valSet ν L η) (δ : WithTop ℝ) := by
  rw [valSet_eq_of_isAlgebraic hF hη hδ]
  exact hδ

/-- **Lemma P4.14a, part 3.** If moreover `δ = dist(η, B)` is not attained in `B`, then `ν(η - c) < δ` for each `c ∈ L`. -/
theorem val_sub_lt_of_isAlgebraic (hF : IsFrame ν B L W lam) {η : Ω}
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) {δ : ℝ}
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hna : ∀ b ∈ B, ν (η - b) ≠ δ) :
    ∀ c ∈ L, ν (η - c) < δ := by
  intro c hc
  have hmem : ν (η - c) ∈ valSet ν B η := by
    rw [← valSet_eq_of_isAlgebraic hF hη hδ]
    exact ⟨c, hc, rfl⟩
  obtain ⟨b, hb, hbv⟩ := hmem
  rw [← hbv]
  exact (hδ.1 ⟨b, hb, rfl⟩).lt_of_ne (hna b hb)

end Algebraic

/-! ### Theorem P4.14: the frame supremum -/

section FrameSup

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ} {A₀ v η : Ω} {δ : ℝ}

omit [IsAlgClosed Ω] in
/-- **Theorem P4.14, part 1.** Let `(B, L, W)` be a frame, `g = A₀ + v W + η ^ p W ^ p` with `A₀, v, η ^ p ∈ B`, `δ = dist(η, B)` finite and `τ = p(δ + λ) < 0`. If `κ = ν(η + v) + λ < τ`, then `D_B(g) = κ`, it is attained, and `[g]` contains `F_b(W)` with `b ∈ B`, `M(F_b) = {1}` and `μ(F_b) = κ`. -/
theorem frameSup_of_lt (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hτ : (p : ℝ) * (δ + lam) < 0)
    (hκ : ν (η + v) + lam < ((p * (δ + lam) : ℝ) : WithTop ℝ)) :
    IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W)) (ν (η + v) + lam) ∧
      IsAttained ν p B L ((fPoly p A₀ v η).eval W) (ν (η + v) + lam) ∧
      ∃ b ∈ B, (fPoly p A₀ (v + b) (η - b)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) ∧
        dominantSet ν lam W (fPoly p A₀ (v + b) (η - b)) = {1} ∧
        minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) = ν (η + v) + lam := by
  have hκne : ν (η + v) ≠ ⊤ := by
    intro h
    rw [h, WithTop.top_add] at hκ
    exact not_top_lt hκ
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hκne
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hδlam : δ + lam < 0 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hrδ : r < δ := by
    have h := hκ
    rw [← hr, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
    nlinarith
  obtain ⟨b, hb, hb1, hb2⟩ := exists_lt_nsmul_and_lt (p := p) (x := ν (η + v) + lam)
    (y := ν (η + v)) (lam := lam) hδ (by rw [← hr, ← WithTop.coe_add]; exact WithTop.coe_ne_top)
    (by rw [nsmul_coe_add]; exact hκ) (by rw [← hr]; exact WithTop.coe_lt_coe.2 hrδ)
  have hvb : ν (v + b) = ν (η + v) := by
    rw [show v + b = (η + v) + -(η - b) by ring,
      AddValuation.map_add_eq_of_lt_left ν (by rw [AddValuation.map_neg]; exact hb2)]
  have hu' : (η - b) ^ p ∈ B := by
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb p)
  have hτ' : ((p * (δ + lam) : ℝ) : WithTop ℝ) < 0 := by exact_mod_cast hτ
  have hdom : ν (v + b) + lam < p • (ν (η - b) + lam) := by rw [hvb]; exact hb1
  have h := isLUB_frameSup_of_core hF hA (add_mem hv hb) hu' (by rw [hvb]; exact hκ.trans hτ')
    (by rw [hvb]; exact hb2) hdom
  have hcl : asClass p L ((fPoly p A₀ v η).eval W) =
      asClass p L ((fPoly p A₀ (v + b) (η - b)).eval W) :=
    asClass_eq_of_sub (mul_mem (hF.le hb) hF.mem) (eval_fPoly_shift A₀ v η b W)
  rw [hvb] at h
  refine ⟨by rw [frameSupSet_congr hcl]; exact h.1, by rw [isAttained_congr hcl]; exact h.2, b, hb,
    by rw [hcl]; exact self_mem_asClass _, dominantSet_fPoly hdom, ?_⟩
  rw [minWeight_fPoly, min_eq_left hdom.le, hvb]

/-- **Theorem P4.14, part 2.** With the data of part 1, let `η` have `δ = dist(η, B)` not attained in `B`. If `τ ≤ κ`, then `dist(e, B) < τ` for each `e ∈ [g]`, `D_B(g) = τ`, the supremum is not attained, and no `V ∈ [g]` gives a frame `(B, L, V)`. -/
theorem frameSup_of_le (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hna : ∀ b ∈ B, ν (η - b) ≠ δ)
    (hτ : (p : ℝ) * (δ + lam) < 0) (hκ : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (η + v) + lam) :
    (∀ e ∈ asClass p L ((fPoly p A₀ v η).eval W),
        ∃ γ < ((p * (δ + lam) : ℝ) : WithTop ℝ), IsLUB (valSet ν B e) γ) ∧
      IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W)) ((p * (δ + lam) : ℝ) : WithTop ℝ) ∧
      ¬ IsAttained ν p B L ((fPoly p A₀ v η).eval W) ((p * (δ + lam) : ℝ) : WithTop ℝ) ∧
      ¬ ∃ V ∈ asClass p L ((fPoly p A₀ v η).eval W), ∃ lam' : ℝ, IsFrame ν B L V lam' := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hδlam : δ + lam < 0 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hτ' : ((p * (δ + lam) : ℝ) : WithTop ℝ) < 0 := by exact_mod_cast hτ
  have hδlam' : (δ : WithTop ℝ) + lam ≤ 0 := by
    rw [← WithTop.coe_add]
    exact_mod_cast hδlam.le
  have hlt := val_sub_lt_of_isAlgebraic hF (exists_poly_of_pow_mem hp.out.pos hu) hδ hna
  have huB : ∀ b ∈ B, (η - b) ^ p ∈ B := fun b hb => by
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb p)
  have hmin : ∀ b : Ω, min (ν (η + v)) (ν (η - b)) ≤ ν (v + b) := fun b => by
    have h := AddValuation.map_add ν (η + v) (-(η - b))
    rwa [show η + v + -(η - b) = v + b by ring, AddValuation.map_neg] at h
  -- the normalization (N)
  obtain ⟨γ₀, ⟨b₀, hb₀, rfl⟩, hγ₀⟩ := (lt_isLUB_iff hδ).1
    (show (((p : ℝ) * (δ + lam) - lam : ℝ) : WithTop ℝ) < δ from
      WithTop.coe_lt_coe.2 (by nlinarith))
  have hN : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (v + b₀) + lam := by
    have h2 : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (η - b₀) + lam :=
      (coe_le_add_coe_iff _ _ _).2 hγ₀.le
    calc ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ min (ν (η + v) + lam) (ν (η - b₀) + lam) :=
          le_min hκ h2
      _ = min (ν (η + v)) (ν (η - b₀)) + lam := min_add_add_right_eq _ _ _
      _ ≤ ν (v + b₀) + lam := add_le_add (hmin b₀) le_rfl
  have hcl : asClass p L ((fPoly p A₀ v η).eval W) =
      asClass p L ((fPoly p A₀ (v + b₀) (η - b₀)).eval W) :=
    asClass_eq_of_sub (mul_mem (hF.le hb₀) hF.mem) (eval_fPoly_shift A₀ v η b₀ W)
  have key : ∀ e ∈ asClass p L ((fPoly p A₀ v η).eval W),
      ∃ γ < ((p * (δ + lam) : ℝ) : WithTop ℝ), IsLUB (valSet ν B e) γ := by
    intro e he
    rw [hcl] at he
    obtain ⟨G, hG, hpos⟩ := exists_approx hF he
    have hGL : (hasseDeriv 1 G).eval W ∈ L :=
      eval_mem_of_mem_coeffs (coeffs_mono hF.le (hasseDeriv_mem_coeffs hG 1)) hF.mem
    have hηG : p • (ν (η - b₀ + (hasseDeriv 1 G).eval W) + lam) <
        ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
      have h1 := hlt (b₀ - (hasseDeriv 1 G).eval W) (sub_mem (hF.le hb₀) hGL)
      rw [show η - (b₀ - (hasseDeriv 1 G).eval W) = η - b₀ + (hasseDeriv 1 G).eval W by ring]
        at h1
      rw [← nsmul_coe_add]
      exact nsmul_lt_nsmul_of_lt (WithTop.add_lt_add_right WithTop.coe_ne_top h1) hp.out.ne_zero
    have hμ := minWeight_ap_lt (a := A₀) hτ' hN hηG
    exact ⟨_, hμ, isLUB_valSet_of_approx hF
      (add_mem (fPoly_mem_coeffs hA (add_mem hv hb₀) (huB b₀ hb₀)) (sub_mem (pow_mem hG p) hG))
      (hμ.trans hτ') hpos⟩
  have hub : ∀ γ ∈ frameSupSet ν p B L ((fPoly p A₀ v η).eval W),
      γ ≤ ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
    rintro γ ⟨e, he, hγ⟩
    obtain ⟨γ', hγ', he'⟩ := key e he
    exact (he'.1 hγ).trans hγ'.le
  have hlow : ∀ x < ((p * (δ + lam) : ℝ) : WithTop ℝ),
      ∃ γ ∈ frameSupSet ν p B L ((fPoly p A₀ v η).eval W), x < γ := by
    intro x hx
    obtain ⟨b, hb, hb1⟩ := exists_lt_nsmul (p := p) hδ (ne_top_of_lt hx) (by rwa [nsmul_coe_add])
    have hnp : ν (η - b) + lam ≤ 0 :=
      (add_le_add (hδ.1 ⟨b, hb, rfl⟩) le_rfl).trans hδlam'
    have hx2 : x < ν (η - b) + lam := hb1.trans_le (nsmul_le_self_of_nonpos hnp hp.out.one_lt.le)
    have hx1 : x < ν (v + b) + lam :=
      calc x < min (ν (η + v) + lam) (ν (η - b) + lam) := lt_min (hx.trans_le hκ) hx2
        _ = min (ν (η + v)) (ν (η - b)) + lam := min_add_add_right_eq _ _ _
        _ ≤ ν (v + b) + lam := add_le_add (hmin b) le_rfl
    have hmw : x < minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) := by
      rw [minWeight_fPoly]
      exact lt_min hx1 hb1
    have hmwne : minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) ≠ ⊤ := by
      rw [minWeight_fPoly]
      refine ne_top_of_le_ne_top (by simp) ((min_le_right _ _).trans
        ((nsmul_le_self_of_nonpos hnp hp.out.one_lt.le).trans hnp))
    have hd := hF.dist_eq _ (fPoly_mem_coeffs hA (add_mem hv hb) (huB b hb))
      (natDegree_pos_of_minWeight_ne_top hmwne)
    obtain ⟨γ, hγ, hxγ⟩ := (lt_isLUB_iff hd).1 hmw
    have hcl' : asClass p L ((fPoly p A₀ v η).eval W) =
        asClass p L ((fPoly p A₀ (v + b) (η - b)).eval W) :=
      asClass_eq_of_sub (mul_mem (hF.le hb) hF.mem) (eval_fPoly_shift A₀ v η b W)
    exact ⟨γ, ⟨_, by rw [hcl']; exact self_mem_asClass _, hγ⟩, hxγ⟩
  have hLUB : IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W))
      ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
    refine ⟨fun γ hγ => hub γ hγ, fun x hx => ?_⟩
    by_contra hlt'
    obtain ⟨γ, hγ, hxγ⟩ := hlow x (not_le.1 hlt')
    exact absurd (hx hγ) (not_le.2 hxγ)
  refine ⟨key, hLUB, ?_, ?_⟩
  · rintro ⟨e, he, hlub⟩
    obtain ⟨γ, hγ, he'⟩ := key e he
    exact hγ.ne (he'.unique hlub)
  · rintro ⟨V, hV, lam', hVF⟩
    obtain ⟨γ, hγ, he'⟩ := key V hV
    have hγV : γ = lam' := he'.unique hVF.isLUB
    rw [hγV] at hγ
    have hneg : lam' < 0 := by exact_mod_cast hγ.trans hτ'
    have h := (isLUB_frameSup_of_isFrame (p := p) hVF hneg).1
    rw [frameSupSet_congr (asClass_eq_of_mem hV)] at h
    exact hγ.ne (h.unique hLUB)

/-- **Theorem P4.14.** `D_B(g) = min(κ, τ)`, and the supremum is attained if and only if `κ < τ`. -/
theorem frameSup_eq_min (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hna : ∀ b ∈ B, ν (η - b) ≠ δ)
    (hτ : (p : ℝ) * (δ + lam) < 0) :
    IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W))
        (min (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ)) ∧
      (IsAttained ν p B L ((fPoly p A₀ v η).eval W)
          (min (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ)) ↔
        ν (η + v) + lam < ((p * (δ + lam) : ℝ) : WithTop ℝ)) := by
  rcases lt_or_ge (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ) with h | h
  · obtain ⟨h1, h2, -⟩ := frameSup_of_lt hF hA hv hu hδ hτ h
    rw [min_eq_left h.le]
    exact ⟨h1, iff_of_true h2 h⟩
  · obtain ⟨-, h1, h2, -⟩ := frameSup_of_le hF hA hv hu hδ hna hτ h
    rw [min_eq_right h]
    exact ⟨h1, iff_of_false h2 (not_lt.2 h)⟩

/-- **Remark 1 after Theorem P4.14** (with the repair of the referee). If `δ = dist(η, B)` is finite and not attained and `p(δ + λ) < 0`, then the frame supremum `min(κ, τ)` of `[g]` is not attained if and only if `pδ + (p - 1)λ ≤ ν(η + v)`. -/
theorem not_isAttained_iff (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B)
    (hu : η ^ p ∈ B) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ))
    (hna : ∀ b ∈ B, ν (η - b) ≠ δ) (hτ : (p : ℝ) * (δ + lam) < 0) :
    ¬ IsAttained ν p B L ((fPoly p A₀ v η).eval W)
        (min (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ)) ↔
      ((p * δ + (p - 1) * lam : ℝ) : WithTop ℝ) ≤ ν (η + v) := by
  rw [(frameSup_eq_min hF hA hv hu hδ hna hτ).2, not_lt, coe_le_add_coe_iff,
    show (p : ℝ) * (δ + lam) - lam = p * δ + (p - 1) * lam by ring]

end FrameSup

/-! ### Proposition P4.19: Lemma 3.60.25 in any frame -/

section Untwisted

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {B L : Subfield Ω} {s : Ω} {lam : ℝ} {A₀ v η : Ω}

omit hp [CharP Ω p] in
/-- The real form of condition (c): `ν(v) + λ < p(δ + λ)` if and only if `ν(v) < pδ + (p - 1)λ`. -/
theorem lt_iff_lt_real (v : Ω) (δ : ℝ) :
    ν v + lam < p • ((δ : WithTop ℝ) + lam) ↔ ν v < ((p * δ + (p - 1) * lam : ℝ) : WithTop ℝ) := by
  rw [nsmul_coe_add, add_coe_lt_coe_iff, show (p : ℝ) * (δ + lam) - lam = p * δ + (p - 1) * lam by
    ring]

/-- **Proposition P4.19, (c) implies (b).** If `v ≠ 0` and `ν(v) + λ < p(δ + λ)` with `δ = dist(η, B)`, then `M(F + G ^ p) = {1}` for some `G ∈ B[X]`. -/
theorem exists_dominant_of_lt (hv0 : v ≠ 0) {δ : WithTop ℝ} (hδ : IsLUB (valSet ν B η) δ)
    (hc : ν v + lam < p • (δ + lam)) :
    ∃ G ∈ coeffs B, dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1} := by
  have hne : ν v + lam ≠ ⊤ := by
    rw [Ne, WithTop.add_eq_top, not_or, AddValuation.top_iff]
    exact ⟨hv0, WithTop.coe_ne_top⟩
  obtain ⟨b, hb, hb1⟩ := exists_lt_nsmul hδ hne hc
  refine ⟨C (-b) * X, mul_mem (C_mem_coeffs (neg_mem hb)) (X_mem_coeffs B), ?_⟩
  rw [fPoly_add_pow]
  exact dominantSet_fPoly hb1

omit hp [CharP Ω p] in
/-- **Proposition P4.19, (b) implies (a).** Here `IsSecond` is the property to be a second member of a generating pair of `L`, and `hcoord` is Proposition P4.11, part 3, with `d = 1`: under `a ∉ L ^ p`, `M(F + G ^ p) = {1}` makes `a + G(s) ^ p` a second member. -/
theorem untwisted_of_dominant (hF : IsFrame ν B L s lam) {IsSecond : Ω → Prop}
    (hb : ∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s)
    (hcoord : (∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s) → ∀ G ∈ coeffs B,
      dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1} →
        IsSecond ((fPoly p A₀ v η + G ^ p).eval s))
    (h : ∃ G ∈ coeffs B, dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1}) :
    ∃ d ∈ B, d ≠ 0 ∧ ∃ E ∈ L, IsSecond (d ^ p * (fPoly p A₀ v η).eval s + E ^ p) := by
  obtain ⟨G, hG, hdom⟩ := h
  refine ⟨1, one_mem B, one_ne_zero, G.eval s,
    eval_mem_of_mem_coeffs (coeffs_mono hF.le hG) hF.mem, ?_⟩
  convert hcoord hb G hG hdom using 1
  rw [eval_add, eval_pow, one_pow, one_mul]

variable [IsAlgClosed Ω]

/-- **Proposition P4.19, (a) implies (c).** Here `happrox` is Proposition P4.11, part 1, with Lemma 9.26.10, part 3, of the handbook: the polynomials `F ∈ B[X]` with `F(s)` close enough to a second member have `M(F) = {1}`. If an untwisted element `d ^ p a + E ^ p` is a second member, then `ν(v) + λ < p(δ + λ)`. -/
theorem lt_of_untwisted (hF : IsFrame ν B L s lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    {δ : ℝ} (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) {IsSecond : Ω → Prop}
    (happrox : ∀ V', IsSecond V' → ∃ ε : ℝ, ∀ F ∈ coeffs B,
      (ε : WithTop ℝ) < ν (V' - F.eval s) → dominantSet ν lam s F = {1})
    (h : ∃ d ∈ B, d ≠ 0 ∧ ∃ E ∈ L, IsSecond (d ^ p * (fPoly p A₀ v η).eval s + E ^ p)) :
    ν v + lam < p • ((δ : WithTop ℝ) + lam) := by
  obtain ⟨d, hd, hd0, E, hE, hsec⟩ := h
  obtain ⟨ε, hε⟩ := happrox _ hsec
  obtain ⟨G, hG, hGv⟩ := hF.dense E hE |ε|
  set F := C (d ^ p) * fPoly p A₀ v η + G ^ p with hFdef
  have hFB : F ∈ coeffs B :=
    add_mem (mul_mem (C_mem_coeffs (pow_mem hd p)) (fPoly_mem_coeffs hA hv hu)) (pow_mem hG p)
  have h0 : (0 : WithTop ℝ) < ν (E - G.eval s) :=
    lt_of_le_of_lt (by exact_mod_cast abs_nonneg ε) hGv
  have hclose : (ε : WithTop ℝ) < ν (d ^ p * (fPoly p A₀ v η).eval s + E ^ p - F.eval s) := by
    have e1 : d ^ p * (fPoly p A₀ v η).eval s + E ^ p - F.eval s = (E - G.eval s) ^ p := by
      rw [hFdef, eval_add, eval_mul, eval_C, eval_pow, sub_pow_char]
      ring
    rw [e1, AddValuation.map_pow]
    calc (ε : WithTop ℝ) ≤ ((|ε| : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.2 (le_abs_self ε)
      _ < ν (E - G.eval s) := hGv
      _ ≤ p • ν (E - G.eval s) := by
        by_cases ht : ν (E - G.eval s) = ⊤
        · rw [ht, nsmul_top_eq hp.out.ne_zero]
        · exact (lt_nsmul_self_of_pos h0 ht hp.out.one_lt).le
  have hdom := hε F hFB hclose
  have h1 : 1 ∈ dominantSet ν lam s F := by
    rw [hdom]
    exact Set.mem_singleton 1
  have hp' : p ∉ dominantSet ν lam s F := by
    rw [hdom, Set.mem_singleton_iff]
    exact hp.out.one_lt.ne'
  obtain ⟨-, hne, hw1⟩ := h1
  have hlt : weight ν lam s F 1 < weight ν lam s F p := by
    rw [hw1]
    exact (minWeight_le hp.out.one_lt.le).lt_of_ne fun h => hp' ⟨hp.out.one_lt.le, hne, h.symm⟩
  have hw1' : weight ν lam s F 1 = ν (d ^ p) + (ν v + lam) := by
    rw [hFdef, weight_add_of_eval_zero' (by
      rw [eval_hasseDeriv_pow_char, ite_eq_right (Nat.Prime.not_dvd_one hp.out)]), weight_C_mul,
      weight_fPoly_one]
  have hwp : weight ν lam s F p = p • (ν (d * η + (hasseDeriv 1 G).eval s) + lam) := by
    have e : (hasseDeriv p F).eval s = (d * η + (hasseDeriv 1 G).eval s) ^ p := by
      rw [hFdef, (hasseDeriv p).map_add, eval_add, C_mul', (hasseDeriv p).map_smul, eval_smul,
        smul_eq_mul, eval_hasseDeriv_fPoly _ _ _ _ hp.out.one_lt.le, ite_eq_right hp.out.one_lt.ne',
        ite_eq_left rfl, zero_add, eval_hasseDeriv_pow_char, ite_eq_left (dvd_refl p),
        Nat.div_self hp.out.pos, add_pow_char, mul_pow]
    rw [weight, e, AddValuation.map_pow, coe_mul_eq_nsmul, smul_add]
  have hG1L : (hasseDeriv 1 G).eval s ∈ L :=
    eval_mem_of_mem_coeffs (coeffs_mono hF.le (hasseDeriv_mem_coeffs hG 1)) hF.mem
  have hbound : ν (d * η + (hasseDeriv 1 G).eval s) ≤ ν d + δ := by
    have hc : -((hasseDeriv 1 G).eval s) / d ∈ L := div_mem (neg_mem hG1L) (hF.le hd)
    have hmem : ν (η - -((hasseDeriv 1 G).eval s) / d) ∈ valSet ν B η := by
      rw [← valSet_eq_of_isAlgebraic hF (exists_poly_of_pow_mem hp.out.pos hu) hδ]
      exact ⟨_, hc, rfl⟩
    rw [show d * η + (hasseDeriv 1 G).eval s = d * (η - -((hasseDeriv 1 G).eval s) / d) by
      field_simp; ring, AddValuation.map_mul]
    exact add_le_add le_rfl (hδ.1 hmem)
  have hd' : ν (d ^ p) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact pow_ne_zero p hd0
  have key : ν (d ^ p) + (ν v + lam) < ν (d ^ p) + p • ((δ : WithTop ℝ) + lam) :=
    calc ν (d ^ p) + (ν v + lam) = weight ν lam s F 1 := hw1'.symm
      _ < weight ν lam s F p := hlt
      _ = p • (ν (d * η + (hasseDeriv 1 G).eval s) + lam) := hwp
      _ ≤ p • (ν d + δ + lam) := nsmul_le_nsmul_of_le (add_le_add hbound le_rfl) p
      _ = ν (d ^ p) + p • ((δ : WithTop ℝ) + lam) := by
        rw [AddValuation.map_pow, add_assoc, smul_add]
  exact (WithTop.add_lt_add_iff_left hd').1 key

/-- **Proposition P4.19, (a) is equivalent to (c).** Let `(B, L, s)` be a frame, `a = A₀ + v s + η ^ p s ^ p` with `A₀, v, η ^ p ∈ B`, `v ≠ 0`, `a ∉ L ^ p` and `δ = dist(η, B)` finite. Then some untwisted element `d ^ p a + E ^ p` (`d ∈ B` nonzero, `E ∈ L`) is a second member if and only if `ν(v) + λ < p(δ + λ)`. -/
theorem untwisted_iff_lt (hF : IsFrame ν B L s lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hv0 : v ≠ 0)
    (hu : η ^ p ∈ B) {δ : ℝ} (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) {IsSecond : Ω → Prop}
    (hb : ∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s)
    (hcoord : (∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s) → ∀ G ∈ coeffs B,
      dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1} →
        IsSecond ((fPoly p A₀ v η + G ^ p).eval s))
    (happrox : ∀ V', IsSecond V' → ∃ ε : ℝ, ∀ F ∈ coeffs B,
      (ε : WithTop ℝ) < ν (V' - F.eval s) → dominantSet ν lam s F = {1}) :
    (∃ d ∈ B, d ≠ 0 ∧ ∃ E ∈ L, IsSecond (d ^ p * (fPoly p A₀ v η).eval s + E ^ p)) ↔
      ν v + lam < p • ((δ : WithTop ℝ) + lam) :=
  ⟨lt_of_untwisted hF hA hv hu hδ happrox, fun hc =>
    untwisted_of_dominant hF hb hcoord (exists_dominant_of_lt (A₀ := A₀) (s := s) hv0 hδ hc)⟩

/-- **Proposition P4.19, (b) is equivalent to (c).** -/
theorem dominant_iff_lt (hF : IsFrame ν B L s lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hv0 : v ≠ 0)
    (hu : η ^ p ∈ B) {δ : ℝ} (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) {IsSecond : Ω → Prop}
    (hb : ∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s)
    (hcoord : (∀ y ∈ L, y ^ p ≠ (fPoly p A₀ v η).eval s) → ∀ G ∈ coeffs B,
      dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1} →
        IsSecond ((fPoly p A₀ v η + G ^ p).eval s))
    (happrox : ∀ V', IsSecond V' → ∃ ε : ℝ, ∀ F ∈ coeffs B,
      (ε : WithTop ℝ) < ν (V' - F.eval s) → dominantSet ν lam s F = {1}) :
    (∃ G ∈ coeffs B, dominantSet ν lam s (fPoly p A₀ v η + G ^ p) = {1}) ↔
      ν v + lam < p • ((δ : WithTop ℝ) + lam) :=
  ⟨fun h => lt_of_untwisted hF hA hv hu hδ happrox (untwisted_of_dominant hF hb hcoord h),
    exists_dominant_of_lt hv0 hδ⟩

end Untwisted

/-! ### Corollary P4.18: the decision test -/

section Decision

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {W : ValuationSubring Ω}

/-- **Condition (a) of Theorem 9.28.27 with the partner `z`**: `N = h(E₀(y, z))` for some `y ∈ [g]_N`. -/
def MeetsGenWith (W : ValuationSubring Ω) (p : ℕ) (E₀ N : IntermediateField k Ω) (z g : Ω) : Prop :=
  ∃ c ∈ N, N = henselization W.valuation (E₀ ⊔ k⟮g - (c ^ p - c)⟯ ⊔ k⟮z⟯)

/-- **Condition (b) of Theorem 9.28.27 with the partner `z`** ((Alt3) with this `z`): `N(θ) = h(E₀(θ', z))` with `θ' - θ ∈ N`. -/
def IsExchangedGenWith (W : ValuationSubring Ω) (E₀ N : IntermediateField k Ω) (z θ : Ω) : Prop :=
  ∃ θ' : Ω, θ' - θ ∈ N ∧ N ⊔ k⟮θ⟯ = henselization W.valuation (E₀ ⊔ k⟮θ'⟯ ⊔ k⟮z⟯)

/-- (a) is equivalent to (b) of Theorem 9.28.27 with a fixed partner `z ∈ N`. -/
theorem meetsGenWith_iff_isExchangedGenWith {E₀ N : IntermediateField k Ω} {g θ z : Ω}
    (hN : IsHenselianIn W.valuation N) (hE₀ : E₀ ≤ N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (hdef : ∀ x ∈ N, x ^ p - x ≠ g) (hz : z ∈ N) :
    MeetsGenWith W p E₀ N z g ↔ IsExchangedGenWith W E₀ N z θ := by
  constructor
  · rintro ⟨c, hc, hNeq⟩
    refine ⟨θ - c, ?_, sup_adjoin_eq_hen_of_eq_hen hN hg hθ hc hNeq⟩
    rw [show θ - c - θ = -c by ring]
    exact neg_mem hc
  · rintro ⟨θ', hθ'N, heq⟩
    have hNeq := eq_hen_of_sup_adjoin_eq hN hE₀ hg hθ hdef hθ'N hz heq
    have hc : θ - θ' ∈ N := by
      rw [show θ - θ' = -(θ' - θ) by ring]
      exact neg_mem hθ'N
    have hy : g - ((θ - θ') ^ p - (θ - θ')) = θ' ^ p - θ' := by
      rw [sub_pow_char, ← hθ]
      ring
    exact ⟨θ - θ', hc, by rw [hy]; exact hNeq⟩

omit [IsAlgClosed Ω] in
/-- Condition (a) with the partner `z` in terms of the class `[g]_N`. -/
theorem meetsGenWith_iff_exists {E₀ N : IntermediateField k Ω} {g z : Ω} :
    MeetsGenWith W p E₀ N z g ↔
      ∃ V ∈ asClass p N.toSubfield g, N = henselization W.valuation (E₀ ⊔ k⟮V⟯ ⊔ k⟮z⟯) := by
  constructor
  · rintro ⟨c, hc, hNeq⟩
    exact ⟨_, ⟨-c, neg_mem hc, by rw [artinSchreier_neg, sub_eq_add_neg]⟩, hNeq⟩
  · rintro ⟨V, ⟨c, hc, rfl⟩, hNeq⟩
    exact ⟨-c, neg_mem hc, by rw [artinSchreier_neg, sub_neg_eq_add]; exact hNeq⟩

/-- **Corollary P4.18 (the decision test).** Let `N` be henselian with `E₀ ≤ N`, `g ∈ N \ ℘(N)`, `℘(θ) = g`, and `z ∈ N`. Let `(B, N, w)` be a frame (with `B = B_z`), and let `[g]_N` contain `A₀ + v w + η ^ p w ^ p` with the data of Theorem P4.14 (`δ = dist(η, B)` finite and not attained, `τ = p(δ + λ) < 0`). Assume the inputs `hcoord` (Lemma 9.26.10, part 2, of the handbook) and `hframe` (Lemma P4.1, part 2). Then (b) of Theorem 9.28.27 holds with the partner `z` if and only if `κ < τ`. -/
theorem isExchangedGenWith_iff_lt {ν : AddValuation Ω (WithTop ℝ)} {E₀ N : IntermediateField k Ω}
    {B : Subfield Ω} {g θ z w A₀ v η : Ω} {lam δ : ℝ}
    (hN : IsHenselianIn W.valuation N) (hE₀ : E₀ ≤ N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (hdef : ∀ x ∈ N, x ^ p - x ≠ g) (hz : z ∈ N) (hF : IsFrame ν B N.toSubfield w lam)
    (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ))
    (hna : ∀ b ∈ B, ν (η - b) ≠ δ) (hτ : (p : ℝ) * (δ + lam) < 0)
    (hrep : (fPoly p A₀ v η).eval w ∈ asClass p N.toSubfield g)
    (hcoord : ∀ F ∈ coeffs B, dominantSet ν lam w F = {1} →
      N = henselization W.valuation (E₀ ⊔ k⟮F.eval w⟯ ⊔ k⟮z⟯))
    (hframe : ∀ V : Ω, N = henselization W.valuation (E₀ ⊔ k⟮V⟯ ⊔ k⟮z⟯) →
      ∃ lam' : ℝ, IsFrame ν B N.toSubfield V lam') :
    IsExchangedGenWith W E₀ N z θ ↔ ν (η + v) + lam < ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
  rw [← meetsGenWith_iff_isExchangedGenWith hN hE₀ hg hθ hdef hz, meetsGenWith_iff_exists,
    ← asClass_eq_of_mem hrep]
  constructor
  · rintro ⟨V, hV, hNeq⟩
    by_contra hlt
    obtain ⟨lam', hV'⟩ := hframe V hNeq
    exact (frameSup_of_le hF hA hv hu hδ hna hτ (not_lt.1 hlt)).2.2.2 ⟨V, hV, lam', hV'⟩
  · intro hlt
    obtain ⟨-, -, b, hb, hmem, hdom, -⟩ := frameSup_of_lt hF hA hv hu hδ hτ hlt
    refine ⟨_, hmem, hcoord _ (fPoly_mem_coeffs hA (add_mem hv hb) ?_) hdom⟩
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb p)

/-- **Corollary P4.18, the last sentence.** If `η ∈ B` and `v + η ≠ 0`, then `[g]_N` contains the degree one element `A₀ + (v + η) w`, and (b) of Theorem 9.28.27 holds with the partner `z`. -/
theorem isExchangedGenWith_of_mem {ν : AddValuation Ω (WithTop ℝ)}
    {E₀ N : IntermediateField k Ω} {B : Subfield Ω} {g θ z w A₀ v η : Ω} {lam : ℝ}
    (hN : IsHenselianIn W.valuation N) (hE₀ : E₀ ≤ N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (hdef : ∀ x ∈ N, x ^ p - x ≠ g) (hz : z ∈ N) (hF : IsFrame ν B N.toSubfield w lam)
    (hA : A₀ ∈ B) (hv : v ∈ B) (hη : η ∈ B) (hvη : v + η ≠ 0)
    (hrep : (fPoly p A₀ v η).eval w ∈ asClass p N.toSubfield g)
    (hcoord : ∀ F ∈ coeffs B, dominantSet ν lam w F = {1} →
      N = henselization W.valuation (E₀ ⊔ k⟮F.eval w⟯ ⊔ k⟮z⟯)) :
    IsExchangedGenWith W E₀ N z θ := by
  rw [← meetsGenWith_iff_isExchangedGenWith hN hE₀ hg hθ hdef hz, meetsGenWith_iff_exists,
    ← asClass_eq_of_mem hrep]
  have hcl : asClass p N.toSubfield ((fPoly p A₀ v η).eval w) =
      asClass p N.toSubfield ((fPoly p A₀ (v + η) 0).eval w) := by
    have := asClass_eq_of_sub (L := N.toSubfield) (mul_mem (hF.le hη) hF.mem)
      (eval_fPoly_shift A₀ v η η w)
    rwa [sub_self] at this
  have hdom : dominantSet ν lam w (fPoly p A₀ (v + η) 0) = {1} := by
    apply dominantSet_fPoly
    rw [AddValuation.map_zero, WithTop.top_add, nsmul_top_eq hp.out.ne_zero, lt_top_iff_ne_top,
      Ne, WithTop.add_eq_top, not_or, AddValuation.top_iff]
    exact ⟨hvη, WithTop.coe_ne_top⟩
  refine ⟨_, by rw [hcl]; exact self_mem_asClass _, hcoord _ (fPoly_mem_coeffs hA (add_mem hv hη)
    ?_) hdom⟩
  rw [zero_pow hp.out.ne_zero]
  exact zero_mem B

end Decision

/-! ### Lemma P4.15: the valuation parts -/

section HahnSplit

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma P4.15, part 1, the directness.** If `ν(f) < 0`, then `ν(℘(f)) = p ν(f)`. -/
theorem valuation_artinSchreier_of_neg {f : Ω} (hf : ν f < 0) : ν (f ^ p - f) = p • ν f := by
  have h : ν (f ^ p) < ν (-f) := by
    rw [AddValuation.map_pow, AddValuation.map_neg]
    exact nsmul_lt_self_of_neg hf hp.out.one_lt
  rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left ν h, AddValuation.map_pow]

omit hp in
/-- If `0 ≤ ν(f)`, then `0 ≤ ν(℘(f))`. -/
theorem valuation_artinSchreier_nonneg {f : Ω} (hf : 0 ≤ ν f) : 0 ≤ ν (f ^ p - f) := by
  refine le_trans (le_min ?_ hf) (AddValuation.map_sub ν _ _)
  rw [AddValuation.map_pow]
  exact nsmul_nonneg_of_nonneg hf p

/-- **Lemma P4.15, part 1, the odd part is direct.** If `ν(z) < 0` and `ν(z) ∉ p ν(H)`, then `z ∉ ℘(H)`. -/
theorem artinSchreier_ne_of_not_isNsmulValue {H : Subfield Ω} {z : Ω} (hz : ν z < 0)
    (hzp : ¬ IsNsmulValue ν p H (ν z)) : ∀ f ∈ H, f ^ p - f ≠ z := by
  intro f hf h
  rcases lt_or_ge (ν f) 0 with hneg | hnn
  · exact hzp ⟨f, hf, by rw [← h, valuation_artinSchreier_of_neg hneg]⟩
  · exact absurd (show 0 ≤ ν z by rw [← h]; exact valuation_artinSchreier_nonneg hnn)
      (not_le.2 hz)

omit hp in
/-- **Lemma P4.15, part 2 (b), the distance formula.** If `p ν(ζ) = ν(z)` with `ν(z) ∉ p ν(H)`, then `ν(x + ζ) = min(ν(x), ν(ζ))` for each `x ∈ H`. -/
theorem valuation_add_eq_min {H : Subfield Ω} {z ζ x : Ω} (hζ : p • ν ζ = ν z)
    (hzp : ¬ IsNsmulValue ν p H (ν z)) (hx : x ∈ H) : ν (x + ζ) = min (ν x) (ν ζ) := by
  apply AddValuation.map_add_of_distinct_val
  intro h
  exact hzp ⟨x, hx, by rw [h, hζ]⟩

omit hp in
/-- **Lemma P4.15, part 2 (b).** With `θ = ρ + ζ`, `℘(ζ)` close to `z`: `ν(θ - c) = min(ν(ρ - c), ν(z) / p)`, in the form `ν(x - ζ) = min(ν(x), ν(ζ))` for `x ∈ H`. -/
theorem valuation_sub_eq_min {H : Subfield Ω} {z ζ x : Ω} (hζ : p • ν ζ = ν z)
    (hzp : ¬ IsNsmulValue ν p H (ν z)) (hx : x ∈ H) : ν (x - ζ) = min (ν x) (ν ζ) := by
  rw [sub_eq_add_neg, ← AddValuation.map_neg ν ζ]
  exact valuation_add_eq_min (by rwa [AddValuation.map_neg]) hzp hx

end HahnSplit

end T5FrameSuprema

end Singularity
