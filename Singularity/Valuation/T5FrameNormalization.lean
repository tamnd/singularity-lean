/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FrameSuprema

/-!
# The number `μ_A`, the empty case (Res-r), and the attained frame obstruction

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4 (the henselian rational form at the second level). It formalizes results of the fifth research note on the dominant index question, with the repairs of its referee report. The note continues Section 9.28 of the handbook (the number `μ_A` of Lemma 9.28.42, Question 9.28.43 and Proposition 9.28.47) and the frame results of `Singularity.T5FrameSuprema`.

The central results are Proposition P5.7 of the note, `μ_A = s_A` for every normalization, which answers Question 9.28.43 of the handbook, and Proposition P5.8, which says that the case (Res-r) of Proposition 9.28.47 is empty for every `A`.

The valuation is an abstract additive valuation `ν : AddValuation Ω (WithTop ℝ)`, as in `Singularity.T5DominantCounterexample` and `Singularity.T5FrameSuprema`: a smaller value means that the element is farther from `0`. The map `℘(y) = y ^ p - y` is the Artin-Schreier map. The frames, the classes `[g] = g + ℘(L)`, the distances, the frame suprema and the weights are those of `Singularity.T5FrameSuprema` and `Singularity.T5DominantCounterexample`.

## Main results

* **The data.** `classValSet ν p L A` is the set of the values `ν(e)` of the elements `e` of the class `[A] = A + ℘(L)`, so the supremum `s_A` of the class is its least upper bound. `IsImmediate ν B L` is the fact (Imm) of the note for an immediate extension `L / B`: each `e ∈ L` with `e ∉ B` has `ν(e) < ν(e - b)` for some `b ∈ B`.
* **The dominant core.** `minWeight_add_artinSchreier_le`: if `w₁(F) = μ_F < 0`, then `μ_P ≤ μ_F` for each `P = F + ℘(G)`. This is the common core of Proposition P4.2, part 3, of the fourth note and of the proof of P5.7. `isLUB_frameSup_of_weight_one`: in a frame `(B, L, W)`, if `F ∈ B[X]` has `w₁(F) = μ_F < 0`, then `D_B(F(W)) = μ_F`, attained at `F(W)`, and each `e ∈ [F(W)]` has `ν(e) ≤ dist(e, B) ≤ μ_F` (`val_le_minWeight_of_mem`).
* **Proposition P5.7 (`μ_A = s_A`).** `isLUB_classValSet`: in the frame `(h(K₀), N₁, t₁)`, let `(c₀, f₁)` be a normalization of the class `[A]_{N₁}`, that is, `A - ℘(c₀) = f₁(t₁)`, and let `μ_A = w₁(f₁) = μ(f₁)`. Then `s_A = μ_A`, and `dist(ζ', N₁) = dist(ζ', h(K₀))` for the root `ζ'` of `℘(ζ') = f₁(t₁)`. `minWeight_eq_of_normalizations`: `μ_A` does not depend on the normalization. This answers both questions of Question 9.28.43 of the handbook. The proof also gives part 3 of Lemma 9.28.42, `μ_A ≤ s_A`, from part 1.
* **Proposition P5.8 ((Res-r) is empty).** `val_lt_and_isLUB_le`: in the setting of Proposition 9.28.47, if (R') fails, that is, `dist(e, B₂) ≤ μ_A` for each `e ∈ [Y]_{N₂}`, then each `e ∈ [Y]_{N₂}` has `e ∉ B₂` and `ν(e) < dist(e, B₂) ≤ μ_A`. `val_lt_of_not_R'` and `not_exists_val_eq`: no `e ∈ [Y]_{N₂}` has the value `μ_A`, so the case (Res-r) is empty. `isLUB_classValSet_le`: `s_Y ≤ μ_A`, so only (Res-d) (`s_Y = s_A`) and (Y-dom) (`s_Y < s_A`) remain. `resR_empty`: the same statement with `μ_A = s_A` of P5.7.
* **Theorem P5.4 (the attained twin of Theorem P4.14).** `not_value_of_attained` is part 0: `δ` is not a value of `B`, and `pδ = ν(u - b₀ ^ p)` is a value of `B` that is not in `pΓ`. `minWeight_ap_le_of_le` is the core of part 2. `frameSup_of_le_of_attained` is part 2: if `δ = dist(η, B)` is attained at `b₀`, `τ = p(δ + λ) < 0` and `τ ≤ κ`, then `D_B(g) = τ`, attained at `F_{b₀}(W)`, with `μ(F_{b₀}) = τ` and `p ∈ M(F_{b₀})`. `frameSup_eq_min_of_attained`: `D_B(g) = min(κ, τ)`, and it is attained. Part 1 is `frameSup_of_lt` of `Singularity.T5FrameSuprema`, which has no hypothesis on the attainment of `δ`.
* **Lemma P5.4a (`τ ≥ 0`).** `exists_dominant_of_nonneg` (part 1): if `τ ≥ 0` and `κ < 0`, then `[g]` contains `F_b(W)` with `b ∈ B`, `M(F_b) = {1}` and `μ(F_b) = κ`. `meets_of_pos` (part 2): if `τ > 0` and `κ > 0`, then `[g]` meets `B`.

## The repairs of the referee

* Theorem P5.4 and the introduction of Section 1 of the note (R3): the exclusion of a t-coordinate in part 2 of P5.4 needs `λ ∈ Γ`. That exclusion is not formalized here (see below). The statements here make no claim about it.
* Theorem P5.4, "Relation to the handbook" (R3): P5.4 covers Theorem 9.28.19 of the handbook only for representatives of degree `p`. This remark is in this text only.
* Proposition P5.7: the referee checked that the proof of Proposition P4.2, part 3, needs no defect hypothesis. Here this part is `isLUB_frameSup_of_weight_one`, and its proof uses only the frame axioms of `IsFrame`. The case `μ_A ≥ 0` uses `s_A ≤ 0`.
* Proposition P5.8: the failure of (R') is the hypothesis `hR`, in the form `ν(e - b) ≤ μ_A` for each `e ∈ [Y]_{N₂}` and `b ∈ B₂`, which is `dist(e, B₂) ≤ μ_A`.

## The choices

* The frame axioms that are not in Lean are the fields of `IsFrame` of `Singularity.T5FrameSuprema`.
* The normalization `(c₀, f₁)` asks only that the index `1` is in `M(f₁)` (`w₁(f₁) = μ(f₁)`). The normalization of the handbook asks `M(f₁) = {1}`, which is stronger.
* Proposition P5.7 has two named inputs. `hpδ` is Lemma 9.28.42, part 1, of the handbook: `p dist(ζ', h(K₀)) = μ_A`, with `ζ'` the root of `℘(ζ') = f₁(t₁)`. `hdef` is Lemma 9.28.1, part 3: a defect class has only negative values.
* Proposition P5.8 has the named input `himm`: the fact (Imm) for `N₂ / B₂`, which is immediate because `(B₂, N₂, t₁)` is a frame (Lemma 9.28.39 of the handbook).
* Theorem P5.4, part 0, has the named input `hres`: an element `y` with `ν(y) = 0` that is algebraic over `B` has `ν(y - c) > 0` for some `c ∈ B`. This holds when the residue field of `B` is algebraically closed, as for `h(K₀)` with the algebraically closed field `k`.
* Lemma P5.4a, part 2, has the named input `hhens`: each `x ∈ L` with `ν(x) > 0` is in `℘(L)`. This holds because `L` is henselian.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* The named inputs of the choices above are not derived here from the data of Part T5-R.
* Theorem P5.4, part 2: the exclusion of a t-coordinate in `[g]` when `λ ∈ Γ`. It needs the second half of Proposition P4.2, part 3 (if `D_B(g) ∈ Γ \ pΓ`, then each `F` with `F(W) ∈ [g]` and `μ_F = D_B(g)` has `M(F) = {1}`), and Lemma 9.26.10, part 2, of the handbook.
* Theorem P5.2 (the gamma criterion), Lemma P5.1, Theorem P5.3, Lemma P5.5, Theorem P5.6, Lemma P5.6a, Corollaries P5.6b and P5.9, Theorem P5.10, Corollary P5.11 and Section 4 of the note are not formalized.

## References

* The handbook, Volume 9, Section 9.26 (Definition 9.26.2, Proposition 9.26.6, Lemma 9.26.10), Section 9.28 (Lemmas 9.28.1, 9.28.39 and 9.28.42, Question 9.28.43, Propositions 9.28.45 and 9.28.47, Theorem 9.28.19).
* The fifth research note on the dominant index question, Theorem P5.4, Lemma P5.4a, Propositions P5.7 and P5.8, and its referee report.
* The fourth research note, Proposition P4.2 and Theorem P4.14 (`Singularity.T5FrameSuprema`).
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5FrameNormalization

open T5DominantCounterexample T5FrameSuprema

/-! ### The supremum of a class and immediate extensions -/

section Defs

variable {Ω : Type*} [Field Ω]

/-- The values `ν(e)` of the elements `e` of the class `[A] = A + ℘(L)`. The supremum `s_A` of the class is the least upper bound of this set. -/
def classValSet (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (L : Subfield Ω) (A : Ω) :
    Set (WithTop ℝ) :=
  {γ | ∃ e ∈ asClass p L A, ν e = γ}

/-- **The fact (Imm)** for an immediate extension `L / B`: each `e ∈ L` with `e ∉ B` has `ν(e) < ν(e - b)` for some `b ∈ B`. -/
def IsImmediate (ν : AddValuation Ω (WithTop ℝ)) (B L : Subfield Ω) : Prop :=
  ∀ e ∈ L, e ∉ B → ∃ b ∈ B, ν e < ν (e - b)

end Defs

/-! ### The dominant core -/

section Core

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {lam : ℝ} {W : Ω}

/-- `w₁(G ^ p - G) = w₁(G)`. -/
theorem weight_artinSchreier_one (G : Polynomial Ω) :
    weight ν lam W (G ^ p - G) 1 = weight ν lam W G 1 := by
  have h0 : (hasseDeriv 1 (G ^ p)).eval W = 0 := by
    rw [eval_hasseDeriv_pow_char, ite_eq_right (Nat.Prime.not_dvd_one hp.out)]
  rw [sub_eq_add_neg, weight_add_of_eval_zero h0, weight_neg]

/-- **The dominant core.** If `w₁(F) = μ_F < 0`, then `μ_P ≤ μ_F` for each `P = F + ℘(G)`. -/
theorem minWeight_add_artinSchreier_le {F : Polynomial Ω}
    (h1 : weight ν lam W F 1 = minWeight ν lam W F) (hneg : minWeight ν lam W F < 0)
    (G : Polynomial Ω) : minWeight ν lam W (F + (G ^ p - G)) ≤ minWeight ν lam W F := by
  by_contra hcon
  rw [not_le] at hcon
  have hw : ∀ i, 1 ≤ i → minWeight ν lam W F < weight ν lam W (F + (G ^ p - G)) i :=
    fun i hi => hcon.trans_le (minWeight_le hi)
  -- the index `1` gives `w₁(G) ≤ μ_F`
  have hG1 : weight ν lam W G 1 ≤ minWeight ν lam W F := by
    by_contra hG
    rw [not_le, ← h1, ← weight_artinSchreier_one (p := p) G] at hG
    have h := hw 1 le_rfl
    rw [weight_add_eq_left hG, h1] at h
    exact lt_irrefl _ h
  have hμ : minWeight ν lam W G ≤ minWeight ν lam W F := (minWeight_le le_rfl).trans hG1
  have hμneg : minWeight ν lam W G < 0 := hμ.trans_lt hneg
  obtain ⟨h, hh, hGh⟩ := exists_weight_eq_minWeight (ne_top_of_lt hμneg)
  have hph : 1 ≤ p * h := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.out.ne_zero (by omega))
  have hpμ : p • minWeight ν lam W G < minWeight ν lam W G :=
    nsmul_lt_self_of_neg hμneg hp.out.one_lt
  have hGp : weight ν lam W (G ^ p) (p * h) = p • minWeight ν lam W G := by
    rw [weight_pow_char_mul, hGh]
  have hlt : weight ν lam W (G ^ p) (p * h) < weight ν lam W (-G) (p * h) := by
    rw [hGp, weight_neg]
    exact hpμ.trans_le (minWeight_le hph)
  have hY : weight ν lam W (G ^ p - G) (p * h) = p • minWeight ν lam W G := by
    rw [sub_eq_add_neg, weight_add_eq_left hlt, hGp]
  have hlt' : weight ν lam W (G ^ p - G) (p * h) < weight ν lam W F (p * h) := by
    rw [hY]
    exact hpμ.trans_le (hμ.trans (minWeight_le hph))
  have h := hw (p * h) hph
  rw [weight_add_eq_right hlt', hY] at h
  exact absurd ((h.trans hpμ).trans_le hμ) (lt_irrefl _)

end Core

/-! ### Frame suprema of a representative with the dominant index `1` -/

section Frame

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

omit hp [CharP Ω p] in
/-- `ν(e) ≤ dist(e, B)`, because `0 ∈ B`. -/
theorem val_le_of_isLUB {e : Ω} {γ : WithTop ℝ} (h : IsLUB (valSet ν B e) γ) : ν e ≤ γ :=
  h.1 ⟨0, zero_mem B, by rw [sub_zero]⟩

/-- In a frame, if `w₁(f) = μ_f < 0`, then each `e ∈ [f(W)]` has `dist(e, B) ≤ μ_f`. -/
theorem exists_isLUB_le_minWeight (hF : IsFrame ν B L W lam) {f : Polynomial Ω}
    (hf : f ∈ coeffs B) (h1 : weight ν lam W f 1 = minWeight ν lam W f)
    (hneg : minWeight ν lam W f < 0) {e : Ω} (he : e ∈ asClass p L (f.eval W)) :
    ∃ γ ≤ minWeight ν lam W f, IsLUB (valSet ν B e) γ := by
  obtain ⟨G, hG, hpos⟩ := exists_approx hF he
  have hle := minWeight_add_artinSchreier_le (p := p) h1 hneg G
  exact ⟨_, hle, isLUB_valSet_of_approx hF (add_mem hf (sub_mem (pow_mem hG p) hG))
    (hle.trans_lt hneg) hpos⟩

/-- In a frame, if `w₁(f) = μ_f < 0`, then each `e ∈ [f(W)]` has `ν(e) ≤ μ_f`. -/
theorem val_le_minWeight_of_mem (hF : IsFrame ν B L W lam) {f : Polynomial Ω}
    (hf : f ∈ coeffs B) (h1 : weight ν lam W f 1 = minWeight ν lam W f)
    (hneg : minWeight ν lam W f < 0) {e : Ω} (he : e ∈ asClass p L (f.eval W)) :
    ν e ≤ minWeight ν lam W f := by
  obtain ⟨γ, hγ, he'⟩ := exists_isLUB_le_minWeight hF hf h1 hneg he
  exact (val_le_of_isLUB he').trans hγ

/-- **Proposition P4.2, part 3, for a representative with the dominant index `1`.** In a frame, if `f ∈ B[X]` has `w₁(f) = μ_f < 0`, then `D_B(f(W)) = μ_f`, and it is attained at `f(W)`. -/
theorem isLUB_frameSup_of_weight_one (hF : IsFrame ν B L W lam) {f : Polynomial Ω}
    (hf : f ∈ coeffs B) (h1 : weight ν lam W f 1 = minWeight ν lam W f)
    (hneg : minWeight ν lam W f < 0) :
    IsLUB (frameSupSet ν p B L (f.eval W)) (minWeight ν lam W f) ∧
      IsAttained ν p B L (f.eval W) (minWeight ν lam W f) := by
  have hd := hF.dist_eq f hf (natDegree_pos_of_minWeight_ne_top (ne_top_of_lt hneg))
  refine ⟨⟨?_, fun x hx => hd.2 fun γ hγ => hx ⟨f.eval W, self_mem_asClass _, hγ⟩⟩,
    f.eval W, self_mem_asClass _, hd⟩
  rintro γ ⟨e, he, hγ⟩
  obtain ⟨γ', hγ', he'⟩ := exists_isLUB_le_minWeight hF hf h1 hneg he
  exact (he'.1 hγ).trans hγ'

end Frame

/-! ### Proposition P5.7: `μ_A = s_A` -/

section MuA

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

omit [CharP Ω p] in
/-- If `℘(y)` has a negative value, then `ν(℘(y)) = p ν(y)`. -/
theorem valuation_artinSchreier_of_val_neg {y : Ω} (h : ν (y ^ p - y) < 0) :
    ν (y ^ p - y) = p • ν y := by
  rcases lt_or_ge (ν y) 0 with hneg | hnn
  · exact valuation_artinSchreier_of_neg hneg
  · exact absurd (valuation_artinSchreier_nonneg hnn) (not_le.2 h)

/-- **Proposition P5.7 (`μ_A = s_A`).** Let `(B, L, W) = (h(K₀), N₁, t₁)` be a frame, and let `(c₀, f)` be a normalization of the class `[A]_L`: `c₀ ∈ L`, `f ∈ B[X]`, `A = f(W) + ℘(c₀)` and `w₁(f) = μ_f = μ_A`. Let `ζ'` be a root of `℘(ζ') = f(W)` with `δ = dist(ζ', B)` and `pδ = μ_A` (Lemma 9.28.42, part 1, of the handbook, the input `hpδ`), and let the class have only negative values (Lemma 9.28.1, part 3, the input `hdef`). Then the supremum `s_A` of the class is `μ_A`, and `dist(ζ', L) = δ = dist(ζ', B)`. -/
theorem isLUB_classValSet (hF : IsFrame ν B L W lam) {A c₀ ζ : Ω} {f : Polynomial Ω}
    {δ : WithTop ℝ} (hc₀ : c₀ ∈ L) (hf : f ∈ coeffs B) (hA : A = f.eval W + (c₀ ^ p - c₀))
    (h1 : weight ν lam W f 1 = minWeight ν lam W f) (hζ : ζ ^ p - ζ = f.eval W)
    (hδ : IsLUB (valSet ν B ζ) δ) (hpδ : p • δ = minWeight ν lam W f)
    (hdef : ∀ e ∈ asClass p L A, ν e < 0) :
    IsLUB (classValSet ν p L A) (minWeight ν lam W f) ∧ IsLUB (valSet ν L ζ) δ := by
  have hcl : asClass p L A = asClass p L (f.eval W) := asClass_eq_of_sub hc₀ hA
  rw [hcl] at hdef
  -- the elements `℘(ζ' - c)` of the class
  have hmem : ∀ c ∈ L, (ζ - c) ^ p - (ζ - c) ∈ asClass p L (f.eval W) := fun c hc =>
    ⟨-c, neg_mem hc, by rw [artinSchreier_neg, sub_pow_char, ← hζ]; ring⟩
  have hval : ∀ c ∈ L, ν ((ζ - c) ^ p - (ζ - c)) = p • ν (ζ - c) := fun c hc =>
    valuation_artinSchreier_of_val_neg (hdef _ (hmem c hc))
  -- the upper bound `s_A ≤ μ_A`
  have hub : ∀ γ ∈ classValSet ν p L A, γ ≤ minWeight ν lam W f := by
    rintro γ ⟨e, he, rfl⟩
    rw [hcl] at he
    rcases lt_or_ge (minWeight ν lam W f) 0 with hneg | hnn
    · exact val_le_minWeight_of_mem hF hf h1 hneg he
    · exact (hdef e he).le.trans hnn
  -- the lower bound `μ_A ≤ s_A` (Lemma 9.28.42, part 3)
  have hlow : ∀ x < minWeight ν lam W f, ∃ γ ∈ classValSet ν p L A, x < γ := by
    intro x hx
    rw [← hpδ] at hx
    obtain ⟨b, hb, hb1⟩ := exists_lt_nsmul (p := p) (lam := 0) hδ (ne_top_of_lt hx)
      (by rwa [WithTop.coe_zero, add_zero])
    rw [WithTop.coe_zero, add_zero] at hb1
    refine ⟨_, ⟨_, by rw [hcl]; exact hmem b (hF.le hb), rfl⟩, ?_⟩
    rw [hval b (hF.le hb)]
    exact hb1
  have hLUB : IsLUB (classValSet ν p L A) (minWeight ν lam W f) := by
    refine ⟨hub, fun y hy => ?_⟩
    by_contra hlt
    obtain ⟨γ, hγ, hyγ⟩ := hlow y (not_le.1 hlt)
    exact absurd (hy hγ) (not_le.2 hyγ)
  refine ⟨hLUB, ⟨?_, fun y hy => hδ.2 fun γ ⟨b, hb, hbγ⟩ => hy ⟨b, hF.le hb, hbγ⟩⟩⟩
  rintro γ ⟨c, hc, rfl⟩
  have h2 : p • ν (ζ - c) ≤ p • δ := by
    rw [← hval c hc, hpδ]
    exact hub _ ⟨_, by rw [hcl]; exact hmem c hc, rfl⟩
  by_contra hlt
  exact absurd h2 (not_le.2 (nsmul_lt_nsmul_of_lt (not_le.1 hlt) hp.out.ne_zero))

/-- **Proposition P5.7, the independence.** Two normalizations `(c₀, f)` and `(c₀', f')` of the same class `[A]_L` give the same number `μ_A = μ_f = μ_{f'}`. -/
theorem minWeight_eq_of_normalizations (hF : IsFrame ν B L W lam) {A c₀ ζ c₀' ζ' : Ω}
    {f f' : Polynomial Ω} {δ δ' : WithTop ℝ} (hdef : ∀ e ∈ asClass p L A, ν e < 0)
    (hc₀ : c₀ ∈ L) (hf : f ∈ coeffs B) (hA : A = f.eval W + (c₀ ^ p - c₀))
    (h1 : weight ν lam W f 1 = minWeight ν lam W f) (hζ : ζ ^ p - ζ = f.eval W)
    (hδ : IsLUB (valSet ν B ζ) δ) (hpδ : p • δ = minWeight ν lam W f)
    (hc₀' : c₀' ∈ L) (hf' : f' ∈ coeffs B) (hA' : A = f'.eval W + (c₀' ^ p - c₀'))
    (h1' : weight ν lam W f' 1 = minWeight ν lam W f') (hζ' : ζ' ^ p - ζ' = f'.eval W)
    (hδ' : IsLUB (valSet ν B ζ') δ') (hpδ' : p • δ' = minWeight ν lam W f') :
    minWeight ν lam W f = minWeight ν lam W f' :=
  (isLUB_classValSet hF hc₀ hf hA h1 hζ hδ hpδ hdef).1.unique
    (isLUB_classValSet hF hc₀' hf' hA' h1' hζ' hδ' hpδ' hdef).1

end MuA

/-! ### Proposition P5.8: the case (Res-r) is empty -/

section ResR

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} {B₂ N₂ : Subfield Ω}
  {Y : Ω} {μ : WithTop ℝ}

/-- If (R') fails, then `[Y]_{N₂}` does not meet `B₂`, and (Imm) applies to each `e ∈ [Y]_{N₂}`. -/
theorem not_mem_and_exists_lt (himm : IsImmediate ν B₂ N₂) (hY : Y ∈ N₂) (hμ : μ ≠ ⊤)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ μ) {e : Ω} (he : e ∈ asClass p N₂ Y) :
    e ∉ B₂ ∧ ∃ b ∈ B₂, ν e < ν (e - b) := by
  have heB : e ∉ B₂ := fun h => by
    have h' := hR e he e h
    rw [sub_self, AddValuation.map_zero] at h'
    exact hμ (top_le_iff.1 h')
  have heN : e ∈ N₂ := by
    obtain ⟨c, hc, rfl⟩ := he
    exact add_mem hY (sub_mem (pow_mem hc p) hc)
  exact ⟨heB, himm e heN heB⟩

/-- **Proposition P5.8.** In the setting of Proposition 9.28.47 of the handbook, let (R') fail: `ν(e - b) ≤ μ_A` for each `e ∈ [Y]_{N₂}` and `b ∈ B₂`. Then each `e ∈ [Y]_{N₂}` has `e ∉ B₂` and `ν(e) < dist(e, B₂) ≤ μ_A`. -/
theorem val_lt_and_isLUB_le (himm : IsImmediate ν B₂ N₂) (hY : Y ∈ N₂) (hμ : μ ≠ ⊤)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ μ) {e : Ω} (he : e ∈ asClass p N₂ Y)
    {γ : WithTop ℝ} (hγ : IsLUB (valSet ν B₂ e) γ) :
    e ∉ B₂ ∧ ν e < γ ∧ γ ≤ μ := by
  obtain ⟨heB, b, hb, hlt⟩ := not_mem_and_exists_lt himm hY hμ hR he
  refine ⟨heB, hlt.trans_le (hγ.1 ⟨b, hb, rfl⟩), hγ.2 ?_⟩
  rintro x ⟨b', hb', rfl⟩
  exact hR e he b' hb'

/-- **Proposition P5.8, the strict inequality.** If (R') fails, then `ν(e) < μ_A` for each `e ∈ [Y]_{N₂}`. -/
theorem val_lt_of_not_R' (himm : IsImmediate ν B₂ N₂) (hY : Y ∈ N₂) (hμ : μ ≠ ⊤)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ μ) {e : Ω} (he : e ∈ asClass p N₂ Y) :
    ν e < μ := by
  obtain ⟨-, b, hb, hlt⟩ := not_mem_and_exists_lt himm hY hμ hR he
  exact hlt.trans_le (hR e he b hb)

/-- **Proposition P5.8, (Res-r) is empty.** If (R') fails, then no `e ∈ [Y]_{N₂}` has the value `μ_A`. -/
theorem not_exists_val_eq (himm : IsImmediate ν B₂ N₂) (hY : Y ∈ N₂) (hμ : μ ≠ ⊤)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ μ) :
    ¬ ∃ e ∈ asClass p N₂ Y, ν e = μ := by
  rintro ⟨e, he, hμe⟩
  exact (val_lt_of_not_R' himm hY hμ hR he).ne hμe

/-- **Proposition P5.8, the dichotomy.** If (R') fails, then the supremum `s_Y` of `[Y]_{N₂}` has `s_Y ≤ μ_A`: either `s_Y = μ_A` (Res-d) or `s_Y < μ_A` (Y-dom). -/
theorem isLUB_classValSet_le (himm : IsImmediate ν B₂ N₂) (hY : Y ∈ N₂) (hμ : μ ≠ ⊤)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ μ) {s : WithTop ℝ}
    (hs : IsLUB (classValSet ν p N₂ Y) s) : s = μ ∨ s < μ := by
  refine eq_or_lt_of_le (hs.2 ?_)
  rintro x ⟨e, he, rfl⟩
  exact (val_lt_of_not_R' himm hY hμ hR he).le

end ResR

section ResRMuA

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L B₂ N₂ : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **Proposition P5.8 with P5.7.** Let `(c₀, f)` be a normalization of `[A]_L` as in `isLUB_classValSet`, with the supremum `s_A`, and let (R') fail for `μ_A = μ_f`. Then each `e ∈ [Y]_{N₂}` has `ν(e) < s_A`, no `e ∈ [Y]_{N₂}` has the value `s_A`, so (Res-r) is empty, and the supremum `s_Y` of `[Y]_{N₂}` is `s_A` or less than `s_A`. -/
theorem resR_empty (hF : IsFrame ν B L W lam) {A c₀ ζ : Ω} {f : Polynomial Ω}
    {δ : WithTop ℝ} (hc₀ : c₀ ∈ L) (hf : f ∈ coeffs B) (hA : A = f.eval W + (c₀ ^ p - c₀))
    (h1 : weight ν lam W f 1 = minWeight ν lam W f) (hζ : ζ ^ p - ζ = f.eval W)
    (hδ : IsLUB (valSet ν B ζ) δ) (hpδ : p • δ = minWeight ν lam W f)
    (hdef : ∀ e ∈ asClass p L A, ν e < 0) {sA : WithTop ℝ}
    (hsA : IsLUB (classValSet ν p L A) sA) (himm : IsImmediate ν B₂ N₂) {Y : Ω} (hY : Y ∈ N₂)
    (hR : ∀ e ∈ asClass p N₂ Y, ∀ b ∈ B₂, ν (e - b) ≤ minWeight ν lam W f) :
    (∀ e ∈ asClass p N₂ Y, ν e < sA) ∧ (¬ ∃ e ∈ asClass p N₂ Y, ν e = sA) ∧
      ∀ sY, IsLUB (classValSet ν p N₂ Y) sY → sY = sA ∨ sY < sA := by
  have hμ := (isLUB_classValSet hF hc₀ hf hA h1 hζ hδ hpδ hdef).1
  have hμs : minWeight ν lam W f = sA := hμ.unique hsA
  have hne : minWeight ν lam W f ≠ ⊤ := by
    refine ne_top_of_le_ne_top (WithTop.coe_ne_top (a := (0 : ℝ))) (hμ.2 ?_)
    rintro x ⟨e, he, rfl⟩
    exact (hdef e he).le
  rw [hμs] at hR hne
  exact ⟨fun e he => val_lt_of_not_R' himm hY hne hR he, not_exists_val_eq himm hY hne hR,
    fun sY hsY => isLUB_classValSet_le himm hY hne hR hsY⟩

end ResRMuA

/-! ### Theorem P5.4: the attained twin of Theorem P4.14 -/

section AttainedCore

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {lam : ℝ} {W : Ω}

/-- **The core of part 2 of Theorem P5.4.** If `τ < 0`, `τ ≤ ν(v) + λ` (the normalization (N)) and `p(ν(η + G^[1](W)) + λ) ≤ τ`, then `μ_P ≤ τ` for `P = F + ℘(G)`. -/
theorem minWeight_ap_le_of_le {a v η : Ω} {G : Polynomial Ω} {τ : WithTop ℝ} (hτ : τ < 0)
    (hN : τ ≤ ν v + lam) (hη : p • (ν (η + (hasseDeriv 1 G).eval W) + lam) ≤ τ) :
    minWeight ν lam W (fPoly p a v η + (G ^ p - G)) ≤ τ := by
  by_contra hcon
  rw [not_le] at hcon
  have hw : ∀ i, 1 ≤ i → τ < weight ν lam W (fPoly p a v η + (G ^ p - G)) i :=
    fun i hi => hcon.trans_le (minWeight_le hi)
  -- `τ ≤ w₁(G)`
  have hG1 : τ ≤ weight ν lam W G 1 := by
    have h1 := (hw 1 le_rfl).le
    rw [weight_ap_one] at h1
    have hle : min (ν v) (ν (v - (hasseDeriv 1 G).eval W)) ≤ ν ((hasseDeriv 1 G).eval W) := by
      have := AddValuation.map_sub ν v (v - (hasseDeriv 1 G).eval W)
      rwa [sub_sub_cancel] at this
    rw [weight, Nat.cast_one, one_mul]
    calc τ ≤ min (ν v + lam) (ν (v - (hasseDeriv 1 G).eval W) + lam) := le_min hN h1
      _ = min (ν v) (ν (v - (hasseDeriv 1 G).eval W)) + lam := min_add_add_right_eq _ _ _
      _ ≤ ν ((hasseDeriv 1 G).eval W) + lam := add_le_add hle le_rfl
  -- `τ < w_p(G)`
  have hGp : τ < weight ν lam W G p := by
    by_contra hGp
    rw [not_lt] at hGp
    have hμ : minWeight ν lam W G ≤ τ := (minWeight_le hp.out.one_lt.le).trans hGp
    have hμneg : minWeight ν lam W G < 0 := hμ.trans_lt hτ
    have hex : ∃ h, 2 ≤ h ∧ weight ν lam W G h = minWeight ν lam W G := by
      obtain ⟨h, hh, hGh⟩ := exists_weight_eq_minWeight (ne_top_of_lt hμneg)
      rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl | hh2
      · refine ⟨p, hp.out.two_le, le_antisymm ?_ (minWeight_le hp.out.one_lt.le)⟩
        rw [← hGh]
        exact hGp.trans hG1
      · exact ⟨h, hh2, hGh⟩
    obtain ⟨h, hh2, hGh⟩ := hex
    have h' := hw (p * h) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.out.ne_zero (by omega)))
    rw [weight_ap_mul a v η hh2 hGh hμneg] at h'
    exact absurd ((h'.trans (nsmul_lt_self_of_neg hμneg hp.out.one_lt)).trans_le hμ)
      (lt_irrefl τ)
  have hP := hw p hp.out.one_lt.le
  exact absurd ((lt_min hP hGp).trans_le (weight_ap_p_min a v η G)) (not_lt.2 hη)

end AttainedCore

section AttainedValue

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B : Subfield Ω} {η b₀ : Ω} {δ : ℝ}

/-- **Theorem P5.4, part 0.** Let `η` be algebraic over `B` with `δ = dist(η, B)` finite and attained at `b₀ ∈ B`. Let the residue field not grow on the elements algebraic over `B` (the input `hres`). Then `δ` is not a value of `B`, `ν(η ^ p - b₀ ^ p) = pδ`, and `pδ` is not `p` times a value of `B`. So `pδ ∈ Γ \ pΓ`. -/
theorem not_value_of_attained
    (hres : ∀ y : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 → ∃ c ∈ B, 0 < ν (y - c))
    (hη : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval η = 0) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ))
    (hb₀ : b₀ ∈ B) (hat : ν (η - b₀) = δ) :
    (∀ m ∈ B, ν m ≠ δ) ∧ ν (η ^ p - b₀ ^ p) = p • (δ : WithTop ℝ) ∧
      ¬ IsNsmulValue ν p B (p • (δ : WithTop ℝ)) := by
  have hnot : ∀ m ∈ B, ν m ≠ δ := by
    intro m hm hmδ
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hmδ
      exact WithTop.coe_ne_top hmδ.symm
    set y := (η - b₀) * m⁻¹ with hy
    have hym : y * m = η - b₀ := by rw [hy, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    have hy0 : ν y = 0 := by
      have h := congrArg ν hym
      rw [AddValuation.map_mul, hat, hmδ] at h
      induction hνy : ν y using WithTop.recTopCoe with
      | top => rw [hνy, WithTop.top_add] at h; exact absurd h WithTop.top_ne_coe
      | coe r =>
        rw [hνy, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
        rw [← WithTop.coe_zero, WithTop.coe_eq_coe]
        linarith
    obtain ⟨f, hf, hf0, hfη⟩ := hη
    have hq : C m * X + C b₀ ∈ coeffs B :=
      add_mem (mul_mem (C_mem_coeffs hm) (X_mem_coeffs B)) (C_mem_coeffs hb₀)
    have hyalg : ∃ g ∈ coeffs B, g ≠ 0 ∧ g.eval y = 0 := by
      refine ⟨f.comp (C m * X + C b₀), comp_mem_coeffs hf hq, ?_, ?_⟩
      · rw [Ne, comp_eq_zero_iff, not_or]
        refine ⟨hf0, fun ⟨_, hc⟩ => hm0 ?_⟩
        have h := congrArg (fun q => coeff q 1) hc
        simpa using h
      · rw [eval_comp]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [mul_comm, hym, sub_add_cancel, hfη]
    obtain ⟨c, hc, hcpos⟩ := hres y hyalg hy0
    have hlt : (δ : WithTop ℝ) < ν (η - (b₀ + c * m)) := by
      rw [show η - (b₀ + c * m) = (y - c) * m by rw [sub_mul, hym]; ring, AddValuation.map_mul,
        hmδ]
      induction hνc : ν (y - c) using WithTop.recTopCoe with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top δ
      | coe r =>
        rw [hνc] at hcpos
        rw [← WithTop.coe_add, WithTop.coe_lt_coe]
        have := WithTop.coe_lt_coe.1 hcpos
        linarith
    exact absurd (hδ.1 ⟨b₀ + c * m, add_mem hb₀ (mul_mem hc hm), rfl⟩) (not_le.2 hlt)
  have hpow : ν (η ^ p - b₀ ^ p) = p • (δ : WithTop ℝ) := by
    rw [← sub_pow_char, AddValuation.map_pow, hat]
  refine ⟨hnot, hpow, ?_⟩
  rintro ⟨m, hm, hmδ⟩
  exact hnot m hm (nsmul_injective_of_ne_zero hp.out.ne_zero hmδ)

end AttainedValue

section Attained

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ} {A₀ v η b₀ : Ω} {δ : ℝ}

/-- **Theorem P5.4, part 2.** Let `(B, L, W)` be a frame, `g = A₀ + v W + η ^ p W ^ p` with `A₀, v, η ^ p ∈ B`, and let `δ = dist(η, B)` be finite and attained at `b₀ ∈ B`, with `τ = p(δ + λ) < 0`. If `τ ≤ κ = ν(η + v) + λ`, then `[g]` contains `F_{b₀}(W)` with `μ(F_{b₀}) = τ` and `p ∈ M(F_{b₀})`, each `e ∈ [g]` has `dist(e, B) ≤ τ`, and `D_B(g) = τ`, attained at `F_{b₀}(W)`. -/
theorem frameSup_of_le_of_attained (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B)
    (hu : η ^ p ∈ B) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hb₀ : b₀ ∈ B)
    (hat : ν (η - b₀) = δ) (hτ : (p : ℝ) * (δ + lam) < 0)
    (hκ : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (η + v) + lam) :
    (fPoly p A₀ (v + b₀) (η - b₀)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) ∧
      p ∈ dominantSet ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) ∧
      minWeight ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) = ((p * (δ + lam) : ℝ) : WithTop ℝ) ∧
      (∀ e ∈ asClass p L ((fPoly p A₀ v η).eval W),
        ∃ γ ≤ ((p * (δ + lam) : ℝ) : WithTop ℝ), IsLUB (valSet ν B e) γ) ∧
      IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W)) ((p * (δ + lam) : ℝ) : WithTop ℝ) ∧
      IsAttained ν p B L ((fPoly p A₀ v η).eval W) ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hδlam : δ + lam < 0 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hτ' : ((p * (δ + lam) : ℝ) : WithTop ℝ) < 0 := by exact_mod_cast hτ
  have hu' : (η - b₀) ^ p ∈ B := by
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb₀ p)
  have hFb : fPoly p A₀ (v + b₀) (η - b₀) ∈ coeffs B := fPoly_mem_coeffs hA (add_mem hv hb₀) hu'
  -- `w_p(F_{b₀}) = τ`
  have hwp : weight ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) p = ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
    rw [weight_fPoly_p, hat, nsmul_coe_add]
  -- the normalization (N): `τ ≤ w₁(F_{b₀})`
  have hN : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (v + b₀) + lam := by
    have hmin : min (ν (η + v)) (ν (η - b₀)) ≤ ν (v + b₀) := by
      have h := AddValuation.map_add ν (η + v) (-(η - b₀))
      rwa [show η + v + -(η - b₀) = v + b₀ by ring, AddValuation.map_neg] at h
    have h2 : ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ ν (η - b₀) + lam := by
      rw [hat, ← WithTop.coe_add, WithTop.coe_le_coe]
      nlinarith
    calc ((p * (δ + lam) : ℝ) : WithTop ℝ) ≤ min (ν (η + v) + lam) (ν (η - b₀) + lam) :=
          le_min hκ h2
      _ = min (ν (η + v)) (ν (η - b₀)) + lam := min_add_add_right_eq _ _ _
      _ ≤ ν (v + b₀) + lam := add_le_add hmin le_rfl
  have hmw : minWeight ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) =
      ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
    rw [minWeight_fPoly, ← weight_fPoly_p (ν := ν) (lam := lam) (W := W) A₀ (v + b₀), hwp,
      min_eq_right hN]
  have hcl : asClass p L ((fPoly p A₀ v η).eval W) =
      asClass p L ((fPoly p A₀ (v + b₀) (η - b₀)).eval W) :=
    asClass_eq_of_sub (mul_mem (hF.le hb₀) hF.mem) (eval_fPoly_shift A₀ v η b₀ W)
  -- the upper bound
  have key : ∀ e ∈ asClass p L ((fPoly p A₀ v η).eval W),
      ∃ γ ≤ ((p * (δ + lam) : ℝ) : WithTop ℝ), IsLUB (valSet ν B e) γ := by
    intro e he
    rw [hcl] at he
    obtain ⟨G, hG, hpos⟩ := exists_approx hF he
    have hGL : (hasseDeriv 1 G).eval W ∈ L :=
      eval_mem_of_mem_coeffs (coeffs_mono hF.le (hasseDeriv_mem_coeffs hG 1)) hF.mem
    have hηG : p • (ν (η - b₀ + (hasseDeriv 1 G).eval W) + lam) ≤
        ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
      have hmem : ν (η - (b₀ - (hasseDeriv 1 G).eval W)) ∈ valSet ν B η := by
        rw [← valSet_eq_of_isAlgebraic hF (exists_poly_of_pow_mem hp.out.pos hu) hδ]
        exact ⟨_, sub_mem (hF.le hb₀) hGL, rfl⟩
      rw [show η - (b₀ - (hasseDeriv 1 G).eval W) = η - b₀ + (hasseDeriv 1 G).eval W by ring]
        at hmem
      rw [← nsmul_coe_add]
      exact nsmul_le_nsmul_of_le (add_le_add (hδ.1 hmem) le_rfl) p
    have hμ := minWeight_ap_le_of_le (a := A₀) hτ' hN hηG
    exact ⟨_, hμ, isLUB_valSet_of_approx hF (add_mem hFb (sub_mem (pow_mem hG p) hG))
      (hμ.trans_lt hτ') hpos⟩
  -- the lower bound, attained at `F_{b₀}(W)`
  have hd : IsLUB (valSet ν B ((fPoly p A₀ (v + b₀) (η - b₀)).eval W))
      ((p * (δ + lam) : ℝ) : WithTop ℝ) := by
    have h := hF.dist_eq _ hFb (natDegree_pos_of_minWeight_ne_top (by rw [hmw]; exact WithTop.coe_ne_top))
    rwa [hmw] at h
  have hself : (fPoly p A₀ (v + b₀) (η - b₀)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) := by
    rw [hcl]
    exact self_mem_asClass _
  refine ⟨hself, ?_, hmw, key, ⟨?_, fun x hx => hd.2 fun γ hγ => hx ⟨_, hself, hγ⟩⟩, _, hself, hd⟩
  · show 1 ≤ p ∧ minWeight ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) ≠ ⊤ ∧
      weight ν lam W (fPoly p A₀ (v + b₀) (η - b₀)) p =
        minWeight ν lam W (fPoly p A₀ (v + b₀) (η - b₀))
    exact ⟨hp.out.one_lt.le, by rw [hmw]; exact WithTop.coe_ne_top, by rw [hwp, hmw]⟩
  · rintro γ ⟨e, he, hγ⟩
    obtain ⟨γ', hγ', he'⟩ := key e he
    exact (he'.1 hγ).trans hγ'

/-- **Theorem P5.4.** If `δ = dist(η, B)` is finite and attained and `τ = p(δ + λ) < 0`, then `D_B(g) = min(κ, τ)`, and it is attained. -/
theorem frameSup_eq_min_of_attained (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B)
    (hu : η ^ p ∈ B) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hb₀ : b₀ ∈ B)
    (hat : ν (η - b₀) = δ) (hτ : (p : ℝ) * (δ + lam) < 0) :
    IsLUB (frameSupSet ν p B L ((fPoly p A₀ v η).eval W))
        (min (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ)) ∧
      IsAttained ν p B L ((fPoly p A₀ v η).eval W)
        (min (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ)) := by
  rcases lt_or_ge (ν (η + v) + lam) ((p * (δ + lam) : ℝ) : WithTop ℝ) with h | h
  · obtain ⟨h1, h2, -⟩ := frameSup_of_lt hF hA hv hu hδ hτ h
    rw [min_eq_left h.le]
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, -, -, h1, h2⟩ := frameSup_of_le_of_attained hF hA hv hu hδ hb₀ hat hτ h
    rw [min_eq_right h]
    exact ⟨h1, h2⟩

end Attained

/-! ### Lemma P5.4a: the case `τ ≥ 0` -/

section Nonneg

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ} {A₀ v η : Ω} {δ : ℝ}

omit hp [CharP Ω p] in
theorem pos_add_coe_of_lt {x : WithTop ℝ} (h : ((-lam : ℝ) : WithTop ℝ) < x) : 0 < x + lam := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have := WithTop.coe_lt_coe.1 h
    linarith

/-- **Lemma P5.4a, part 1.** Let `(B, L, W)` be a frame, `g = A₀ + v W + η ^ p W ^ p` with `A₀, v, η ^ p ∈ B`, `δ = dist(η, B)` finite and `τ = p(δ + λ) ≥ 0`. If `κ = ν(η + v) + λ < 0`, then `[g]` contains `F_b(W)` with `b ∈ B`, `M(F_b) = {1}` and `μ(F_b) = κ`. -/
theorem exists_dominant_of_nonneg (hF : IsFrame ν B L W lam)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hτ : 0 ≤ (p : ℝ) * (δ + lam))
    (hκ : ν (η + v) + lam < 0) :
    ∃ b ∈ B, (fPoly p A₀ (v + b) (η - b)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) ∧
      dominantSet ν lam W (fPoly p A₀ (v + b) (η - b)) = {1} ∧
      minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) = ν (η + v) + lam := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hδlam : 0 ≤ δ + lam := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hκne : ν (η + v) ≠ ⊤ := by
    intro h
    rw [h, WithTop.top_add] at hκ
    exact not_top_lt hκ
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hκne
  have hrδ : r < δ := by
    have h := hκ
    rw [← hr, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
    linarith
  have hκτ : ν (η + v) + lam < p • ((δ : WithTop ℝ) + lam) := by
    rw [nsmul_coe_add]
    exact hκ.trans_le (by exact_mod_cast hτ)
  obtain ⟨b, hb, hb1, hb2⟩ := exists_lt_nsmul_and_lt (p := p) (x := ν (η + v) + lam)
    (y := ν (η + v)) (lam := lam) hδ (ne_top_of_lt hκ) hκτ
    (by rw [← hr]; exact WithTop.coe_lt_coe.2 hrδ)
  have hvb : ν (v + b) = ν (η + v) := by
    rw [show v + b = (η + v) + -(η - b) by ring,
      AddValuation.map_add_eq_of_lt_left ν (by rw [AddValuation.map_neg]; exact hb2)]
  have hdom : ν (v + b) + lam < p • (ν (η - b) + lam) := by rw [hvb]; exact hb1
  refine ⟨b, hb, ?_, dominantSet_fPoly hdom, ?_⟩
  · rw [asClass_eq_of_sub (mul_mem (hF.le hb) hF.mem) (eval_fPoly_shift A₀ v η b W)]
    exact self_mem_asClass _
  · rw [minWeight_fPoly, min_eq_left hdom.le, hvb]

/-- **Lemma P5.4a, part 2.** With the data of part 1, let `τ > 0` and `κ > 0`, and let each `x ∈ L` with `ν(x) > 0` be in `℘(L)` (the input `hhens`, true because `L` is henselian). Then `[g]` meets `B`. -/
theorem meets_of_pos (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hτ : 0 < (p : ℝ) * (δ + lam))
    (hκ : 0 < ν (η + v) + lam) (hhens : ∀ x ∈ L, 0 < ν x → ∃ y ∈ L, y ^ p - y = x) :
    ∃ b ∈ B, b ∈ asClass p L ((fPoly p A₀ v η).eval W) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hδlam : 0 < δ + lam := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hy : min (ν (η + v)) ((-lam : ℝ) : WithTop ℝ) < δ :=
    (min_le_right _ _).trans_lt (WithTop.coe_lt_coe.2 (by linarith))
  have hx : (0 : WithTop ℝ) < p • ((δ : WithTop ℝ) + lam) := by
    rw [nsmul_coe_add]
    exact_mod_cast hτ
  obtain ⟨b, hb, hb1, hb2⟩ := exists_lt_nsmul_and_lt (p := p) (lam := lam) hδ
    WithTop.zero_ne_top hx hy
  -- `w₁(F_b) > 0`
  have hw1 : 0 < ν (v + b) + lam := by
    have hmin : min (ν (η + v)) (ν (η - b)) ≤ ν (v + b) := by
      have h := AddValuation.map_add ν (η + v) (-(η - b))
      rwa [show η + v + -(η - b) = v + b by ring, AddValuation.map_neg] at h
    by_cases hc : ν (η + v) < ν (η - b)
    · have hvb : ν (v + b) = ν (η + v) := by
        rw [show v + b = (η + v) + -(η - b) by ring,
          AddValuation.map_add_eq_of_lt_left ν (by rw [AddValuation.map_neg]; exact hc)]
      rw [hvb]
      exact hκ
    · rw [not_lt] at hc
      have hlam : ((-lam : ℝ) : WithTop ℝ) < ν (η - b) := by
        rcases min_lt_iff.1 hb2 with h | h
        · exact absurd (h.trans_le hc) (lt_irrefl _)
        · exact h
      refine pos_add_coe_of_lt (hlam.trans_le ?_)
      rwa [min_eq_right hc] at hmin
  have hu' : (η - b) ^ p ∈ B := by
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb p)
  have hFb : fPoly p A₀ (v + b) (η - b) ∈ coeffs B := fPoly_mem_coeffs hA (add_mem hv hb) hu'
  have hpos : 0 < minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) := by
    rw [minWeight_fPoly]
    exact lt_min hw1 hb1
  have hne : minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) ≠ ⊤ := by
    have hηb : ν (η - b) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hδ.1 ⟨b, hb, rfl⟩)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hηb
    refine ne_top_of_le_ne_top ?_ ((minWeight_le hp.out.one_lt.le).trans_eq (weight_fPoly_p _ _ _))
    rw [← hr, nsmul_coe_add]
    exact WithTop.coe_ne_top
  have hd := hF.dist_eq _ hFb (natDegree_pos_of_minWeight_ne_top hne)
  obtain ⟨γ, ⟨b', hb', rfl⟩, hγ⟩ := (lt_isLUB_iff hd).1 hpos
  have hxL : (fPoly p A₀ (v + b) (η - b)).eval W - b' ∈ L :=
    sub_mem (eval_mem_of_mem_coeffs (coeffs_mono hF.le hFb) hF.mem) (hF.le hb')
  obtain ⟨y, hyL, hy⟩ := hhens _ hxL hγ
  refine ⟨b', hb', ?_⟩
  rw [asClass_eq_of_sub (mul_mem (hF.le hb) hF.mem) (eval_fPoly_shift A₀ v η b W)]
  refine ⟨-y, neg_mem hyL, ?_⟩
  rw [artinSchreier_neg, hy]
  ring

end Nonneg

end T5FrameNormalization

end Singularity
