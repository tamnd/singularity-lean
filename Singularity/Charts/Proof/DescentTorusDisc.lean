/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentChart
import Singularity.Charts.Proof.PushLetterIsometry

/-!
# Torus and isometry moves of descent points

The descent chart compares the unit balls of descent points with the discs of the identity point.
This file gives the moves of descent points that the comparison reads, and the nearness of
points of `H(C, a)` that it needs.

* `Charts.exists_absVal_sub_lt_one_of_mem_chartHensel`: every element of `H(C, a)` lies within
  distance `< 1` of the ring of the product chart.
* `Charts.absVal_extendToHensel_sub_lt_one`: points of the product chart that are near each
  other have near extensions to `H(C, a)`.
* `Charts.Descent.torusMult`, `Charts.Descent.LaterGauss.torusAct`: the torus action on descent
  points, which multiplies `(u, b)` by `1 + a_l` or its inverse, read at the point.
* `Charts.Descent.LaterGauss.move_torusAct`: the torus action commutes with the letter moves.
* `Charts.Descent.LaterGauss.autPt`: an algebra map of `Ω` acting on descent points, with
  `move_true_autPt` (an isometry commutes with the forward letter move at a centred point),
  `sameBall_autPt` (an isometry keeps unit balls) and `autPt_idPt` (on the identity point it is
  the torus action, when it rescales `(u, b)` accordingly).

## The proof

The elements `x` with `|x| ≤ 1` within distance `< 1` of some `y` of norm at most `1` in a
subring `S` form a subring. If `S` contains the inverses of its elements of norm `1`, that
subring is Hensel closed: the inverse of `x` is near the inverse of `y`, and a Hensel root near
`x` is near `y`. Taking for `S` the ring of the product chart gives the first item, and the
second follows since local contractions send elements of norm `< 1` to elements of norm `< 1`.
The letter moves keep the values at `a` (`TowerData.coord_eq`), so they commute with the torus
action. The forward letter move commutes with an isometry at a centred point
(`TowerData.mΘ_comp_isometry_of_centred`). An algebra map fixing `K` and `a` fixes the identity
point of the product chart of `C₁` (`Tower.chartPt_ext`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Tower

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### Elements of `H(C, a)` near the product chart -/

/-- The elements `x` with `|x| ≤ 1` within distance `< 1` of an element of `S` of norm at most
`1`. -/
def ballNearSubring (S : Subring Ω) : Subring Ω where
  carrier := {x | absVal x ≤ 1 ∧ ∃ y ∈ S, absVal y ≤ 1 ∧ absVal (x - y) < 1}
  zero_mem' := ⟨by simp, 0, S.zero_mem, by simp, by simp⟩
  one_mem' := ⟨by simp, 1, S.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro x x' ⟨hx, y, hy, hy1, hxy⟩ ⟨hx', y', hy', hy1', hxy'⟩
    refine ⟨absVal.map_add_le hx hx', y + y', S.add_mem hy hy', absVal.map_add_le hy1 hy1', ?_⟩
    rw [add_sub_add_comm]
    exact Valuation.map_add_lt _ hxy hxy'
  neg_mem' := by
    rintro x ⟨hx, y, hy, hy1, hxy⟩
    refine ⟨by rwa [Valuation.map_neg], -y, S.neg_mem hy, by rwa [Valuation.map_neg], ?_⟩
    rw [neg_sub_neg, Valuation.map_sub_swap]
    exact hxy
  mul_mem' := by
    rintro x x' ⟨hx, y, hy, hy1, hxy⟩ ⟨hx', y', hy', hy1', hxy'⟩
    refine ⟨by rw [map_mul]; exact mul_le_one' hx hx', y * y', S.mul_mem hy hy',
      by rw [map_mul]; exact mul_le_one' hy1 hy1', ?_⟩
    rw [show x * x' - y * y' = x * (x' - y') + (x - y) * y' by ring]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hx).trans_lt hxy'
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hy1').trans_lt hxy

theorem mem_ballNearSubring {S : Subring Ω} {x : Ω} :
    x ∈ ballNearSubring S ↔ absVal x ≤ 1 ∧ ∃ y ∈ S, absVal y ≤ 1 ∧ absVal (x - y) < 1 :=
  Iff.rfl

/-- If `S` contains the inverse of each of its elements of norm `1`, the elements near `S` form a
Hensel closed subring. -/
theorem isHenselClosed_ballNearSubring {S : Subring Ω}
    (hS : ∀ y ∈ S, absVal y = 1 → y⁻¹ ∈ S) : IsHenselClosed (ballNearSubring S) := by
  refine ⟨fun s hs hs1 => ?_, fun P _ _ ϑ _ _ hex => ?_⟩
  · obtain ⟨-, y, hy, -, hsy⟩ := mem_ballNearSubring.1 hs
    have hy1 : absVal y = 1 := by
      rw [show y = s + (y - s) by ring, Valuation.map_add_eq_of_lt_left _
        (by rw [Valuation.map_sub_swap, hs1]; exact hsy), hs1]
    have hs0 : s ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs1]; exact one_ne_zero)
    have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy1]; exact one_ne_zero)
    refine mem_ballNearSubring.2 ⟨by rw [map_inv₀, hs1, inv_one], y⁻¹, hS y hy hy1,
      by rw [map_inv₀, hy1, inv_one], ?_⟩
    rw [inv_sub_inv hs0 hy0, map_div₀, map_mul, hs1, hy1, mul_one, div_one,
      Valuation.map_sub_swap]
    exact hsy
  · obtain ⟨ϑ₀, h0, hlt⟩ := hex
    obtain ⟨hϑ₀, y, hy, hy1, h0y⟩ := mem_ballNearSubring.1 h0
    refine mem_ballNearSubring.2 ⟨?_, y, hy, hy1, ?_⟩
    · rw [← sub_add_cancel ϑ ϑ₀]
      exact absVal.map_add_le hlt.le hϑ₀
    · rw [← sub_add_sub_cancel ϑ ϑ₀ y]
      exact Valuation.map_add_lt _ hlt h0y

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- **`H(C, a)` is near the product chart.** For a regular local chart `C` and `|a| ≤ 1`, every
element of `H(C, a)` lies within distance `< 1` of the ring of the product chart of `C` and `a`. -/
theorem exists_absVal_sub_lt_one_of_mem_chartHensel (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) {x : Ω} (hx : x ∈ chartHensel C a) :
    ∃ y ∈ (productChart C a).ring, absVal (x - y) < 1 := by
  have h1 : ∀ y ∈ (productChart C a).ring, absVal y ≤ 1 := fun y hy =>
    hC.chartHenselSubring_le_integer ha (inclHens C a ⟨y, hy⟩).2
  have hle : chartHenselSubring C a ≤ ballNearSubring (productChart C a).ring.toSubring := by
    refine hensClosure_le (Subring.closure_le.2 ?_)
      (isHenselClosed_ballNearSubring fun y hy hy1 => inv_mem_localRing hy hy1)
    rintro f (hf | ⟨i, rfl⟩)
    · have hf' : f ∈ (productChart C a).ring := ring_le_productChart hf
      exact mem_ballNearSubring.2 ⟨h1 f hf', f, hf', h1 f hf', by simp⟩
    · exact mem_ballNearSubring.2 ⟨ha i, a i, (aPt C a i).2, ha i, by simp⟩
  obtain ⟨-, y, hy, -, hxy⟩ := mem_ballNearSubring.1 (hle hx)
  exact ⟨y, hy, hxy⟩

/-- Two local contractions of `H(C, a)` that are near on the product chart are near on
`H(C, a)`. -/
theorem absVal_sub_lt_one_of_isLocalContraction (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) {σ σ' : chartHenselSubring C a →+* Ω}
    (hσ : IsLocalContraction σ) (hσ' : IsLocalContraction σ')
    (hn : ∀ f, absVal (σ' (inclHens C a f) - σ (inclHens C a f)) < 1)
    (x : chartHenselSubring C a) : absVal (σ' x - σ x) < 1 := by
  obtain ⟨y, hy, hxy⟩ := exists_absVal_sub_lt_one_of_mem_chartHensel hC ha x.2
  have hd : absVal ((x - inclHens C a ⟨y, hy⟩ : chartHenselSubring C a) : Ω) < 1 := hxy
  rw [show σ' x - σ x = σ' (x - inclHens C a ⟨y, hy⟩) + -σ (x - inclHens C a ⟨y, hy⟩) +
      (σ' (inclHens C a ⟨y, hy⟩) - σ (inclHens C a ⟨y, hy⟩)) by rw [map_sub, map_sub]; ring]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (hσ'.2 _ hd) ?_) (hn _)
  rw [Valuation.map_neg]
  exact hσ.2 _ hd

/-- **Near points have near extensions.** If two points of the product chart of a regular local
chart `C` extend to local contractions of `H(C, a)` and are near each other, so are their
extensions. -/
theorem absVal_extendToHensel_sub_lt_one (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) {π π' : ChartPt C a}
    (hπ : ∃ σ : chartHenselSubring C a →+* Ω, IsLocalContraction σ ∧
      ∀ f, σ (inclHens C a f) = π f)
    (hπ' : ∃ σ : chartHenselSubring C a →+* Ω, IsLocalContraction σ ∧
      ∀ f, σ (inclHens C a f) = π' f)
    (hn : ∀ f, absVal (π' f - π f) < 1) (x : chartHenselSubring C a) :
    absVal (extendToHensel π' x - extendToHensel π x) < 1 := by
  obtain ⟨h1, h2⟩ := extendToHensel_spec hπ
  obtain ⟨h1', h2'⟩ := extendToHensel_spec hπ'
  exact absVal_sub_lt_one_of_isLocalContraction hC ha h1 h1'
    (fun f => by rw [h2, h2']; exact hn f) x

namespace Descent

/-- The multiplier of the `i`-th entry under the torus pattern `q`: `1` if `q i = none`, and
`1 + a l` forward, `(1 + a l)⁻¹` backward, if `q i = some l`. -/
def torusMult (a : Fin N → Ω) {m : ℕ} (q : Fin m → Option (Fin N)) (ε : Bool) (i : Fin m) : Ω :=
  match q i with
  | none => 1
  | some l => if ε then 1 + a l else (1 + a l)⁻¹

open Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P) (hG : G.IsLater)

/-! ### The torus action -/

/-- The torus action of the pattern `q` in the direction `ε` on a descent point: `(u, b)` is
multiplied by the multipliers of `q`, with `a` read at the point. -/
def torusAct (q : Fin (G.m + 1) → Option (Fin N)) (ε : Bool) (D : G.DPt) : G.DPt :=
  (D.1, fun i => D.2 i * torusMult (fun l => D.1 (aPt R.C₁ a l)) q ε i)

/-- The torus action commutes with the letter moves at a point of level `1`. -/
theorem move_torusAct {D : G.DPt} (hD : D.1 ∈ R.Lev 1) (b : Bool) {s : Fin R.e → Ω}
    (hs : ∀ i, absVal (s i) ≤ R.ρ) (q : Fin (G.m + 1) → Option (Fin N)) (ε : Bool) :
    G.move b s (G.torusAct q ε D) = G.torusAct q ε (G.move b s D) := by
  have h : (fun l => R.mΘ b s D.1 (aPt R.C₁ a l)) = fun l => D.1 (aPt R.C₁ a l) :=
    funext fun l => (R.coord_eq _ hD l).1 b s hs
  unfold move torusAct
  dsimp only
  rw [h]

/-! ### Algebra maps of `Ω` acting on descent points -/

/-- An algebra map of `Ω` acting on a descent point. -/
def autPt (j : Ω →ₐ[k] Ω) (D : G.DPt) : G.DPt := (j.comp D.1, fun i => j (D.2 i))

/-- The point of `C₁` of the identity point is the base point of the tower record. -/
theorem idPt_fst : G.idPt.1 = R.basePt :=
  AlgHom.ext fun f => (R.basePt_apply f).symm

/-- At the restriction of a centred point of `C₂`, the forward letter move commutes with an
isometry that fixes the parameter. -/
theorem move_true_autPt {ψ : ChartPt R.C₂ a}
    (hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ) {D : G.DPt}
    (hD : D.1 = restrictChartPt ψ (R.h₂ true).dom.ring_le) (j : Ω →ₐ[k] Ω)
    (hj : ∀ z, absVal (j z) = absVal z) {s : Fin R.e → Ω} (hs : ∀ i, absVal (s i) ≤ R.ρ)
    (hjs : ∀ i, j (s i) = s i) :
    G.move true s (G.autPt j D) = G.autPt j (G.move true s D) := by
  have h := R.mΘ_comp_isometry_of_centred hψ j hj hs
  rw [show (fun i => j (s i)) = s from funext hjs] at h
  obtain ⟨D₁, D₂⟩ := D
  dsimp only at hD
  subst hD
  exact Prod.ext h rfl

/-- An algebra map of `Ω` keeps a point of `R₁` over a descent point. -/
theorem liesOver_autPt (j : Ω →ₐ[k] Ω) {π : ChartPt G.R₁ a} {D : G.DPt}
    (h : G.LiesOver π D) : G.LiesOver (j.comp π) (G.autPt j D) :=
  ⟨⟨fun g f₀ f₁ hg h₀ h₁ => congrArg j (h.1.1 g f₀ f₁ hg h₀ h₁),
    fun i f₀ f₁ h₀ h₁ => congrArg j (h.1.2 i f₀ f₁ h₀ h₁)⟩,
    fun i f hf => congrArg j (h.2 i f hf)⟩

/-- An isometry of `Ω` keeps near points of `R₁` near. -/
theorem isNear_comp_isometry (j : Ω →ₐ[k] Ω) (hj : ∀ z, absVal (j z) = absVal z)
    {π π' : ChartPt G.R₁ a} (h : G.IsNear π π') : G.IsNear (j.comp π) (j.comp π') := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub, hj]
    exact h.1 f
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub, hj, hj]
    exact h.2 i f hf

/-- An isometry of `Ω` keeps the unit balls of descent points. -/
theorem sameBall_autPt (j : Ω →ₐ[k] Ω) (hj : ∀ z, absVal (j z) = absVal z) {D D' : G.DPt}
    (h : G.SameBall hG D D') : G.SameBall hG (G.autPt j D) (G.autPt j D') := by
  rcases h with rfl | ⟨π, π', hc, hl, hl', hn⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j.comp π, j.comp π', hc.comp_isometry j hj, G.liesOver_autPt j hl,
      G.liesOver_autPt j hl', G.isNear_comp_isometry j hj hn⟩

/-- An algebra map of `Ω` that fixes `K` and `a` and multiplies `(u, b)` by the multipliers of a
torus pattern sends the identity point to its torus image. -/
theorem autPt_idPt (j : Ω →ₐ[k] Ω) (hjK : ∀ f ∈ K, j f = f) (hja : ∀ l, j (a l) = a l)
    (q : Fin (G.m + 1) → Option (Fin N)) (ε : Bool)
    (hjub : ∀ i, j (G.ub i) = G.ub i * torusMult a q ε i) :
    G.autPt j G.idPt = G.torusAct q ε G.idPt :=
  Prod.ext (chartPt_ext R.mono.1.toIsRegularLocalChart (fun f => hjK _ (f : K).2) hja)
    (funext hjub)

end LaterGauss

end Descent

end

end Singularity.Charts
