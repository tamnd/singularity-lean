/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPush

/-!
# The push point on `K(a)` and the compatible letters

This file starts the proof that the field `Q(K)(u)` of the later datum of a push has local
monomialization. The push point `Q` of `Hens(K(a))` restricts to `K(a)`, where it is a `k`-algebra
map whose image is `Q(K)(a)`. A compatible letter for a letter `g_t` of the datum is an isometric
automorphism of `Ω` that fixes `u` and satisfies `g ∘ Q = Q ∘ g_t` on `K`.

## Main definitions

* `Charts.ThetaPush.IsPushCore`: the fields of `IsThetaPush` that do not mention the later datum.
* `Charts.ThetaPush.pushAdjoin`, `Charts.ThetaPush.imageAdjoin`: `Q` on `K(a)` and its image.
* `Charts.ThetaPush.IsIsometricOnChartAdjoin`: the letters keep `|Q|` on `k[R, a]` for a chart ring
  `R` of `K`.
* `Charts.ChartTowerθ.LettersEnter`: the letters and their inverses map a chart ring of `K` into
  the henselized chart ring of the tower.
* `Charts.ThetaPush.IsCompatibleLetter`: a compatible letter.

## Main results

* `Charts.ThetaPush.Qf_algebraMap`: `Q` fixes `k`, since it is a ball point with bound `0`.
* `Charts.ThetaPush.imageAdjoin_eq`: `Q(K(a)) = Q(K)(a)`.
* `Charts.ThetaPush.IsThetaPush.isCompatibleLetter_transport`: the transported letters are
  compatible letters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `K(a) ⊆ Hens(K(a))`, as subrings of `Ω`. -/
theorem adjoinTuple_le_hensRing (D : Datum k κ) :
    (adjoinTuple D.field D.a).toSubring ≤ hensRing D := fun _ hx =>
  Subring.subset_closure (subset_henselization _ hx)

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- The fields of `IsThetaPush` used to study the image `Q(K)(u)`: `Q` is the tower at `s′ / u`,
`Q` fixes `a`, `(u, s′, c)` is Gauss over `K(a)` with `0 < r < 1 < ρ r`, and `u` is Gauss over
`Q(K)(a′)`. -/
structure IsPushCore : Prop where
  Q_eq : ∀ f (hf : f ∈ hensRing D) (hR : f ∈ chartHenselSubring T.H.C D.a),
    P.Q ⟨f, hf⟩ = T.eval (chartHenselSubring T.H.C' D.a).subtype (fun i => P.s' i / P.u) ⟨f, hR⟩
  Q_a : ∀ i, P.Qf (D.a i) = D.a i
  gauss : IsGaussTuple (adjoinTuple D.field D.a)
    (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u (Fin.append P.s' P.c))
    (Fin.cons (α := fun _ => ℝ≥0) P.r 1)
  r_pos : 0 < P.r
  r_lt_one : P.r < 1
  push : 1 < T.ρ * P.r
  gauss_u : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) P.later.a)
    ![P.u] ![P.r]

/-- A push gives its core. -/
theorem IsThetaPush.isPushCore {p : ℕ} {w : D.field}
    {letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)} {XA : Bridge.TowerAt p D.field D.a w letters}
    {T : ChartTowerθ D.field D.a ϑ (Bridge.toThetaAction XA)} {P : ThetaPush D T}
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (h : P.IsThetaPush G n) : P.IsPushCore :=
  ⟨h.Q_eq, h.Q_a, h.gauss, h.r_pos, h.r_lt_one, h.push, h.gauss_u⟩

/-- `Qf` is `Q` on `Hens(K(a))`. -/
theorem Qf_apply_of_mem {x : HahnSeries ℝ κ} (h : x ∈ hensRing D) : P.Qf x = P.Q ⟨x, h⟩ :=
  dite_eq_left h

/-- The push parameter lies strictly inside the disc of the tower: `|s′_i / u| = 1 / r < ρ`. -/
theorem absVal_div_lt_ρ (hP : P.IsPushCore) (i : Fin e) : absVal (P.s' i / P.u) < T.ρ := by
  have hu : absVal P.u = P.r := by simpa using hP.gauss.absVal_eq 0
  have hs : absVal (P.s' i) = 1 := by
    simpa [Fin.append_left] using hP.gauss.absVal_eq (Fin.castAdd _ i).succ
  rw [map_div₀, hu, hs]
  exact (div_lt_iff₀ hP.r_pos).2 hP.push

/-- The push parameter stays in the closed disc of the tower: `|s′_i / u| ≤ ρ`. -/
theorem absVal_div_le_ρ (hP : P.IsPushCore) (i : Fin e) : absVal (P.s' i / P.u) ≤ T.ρ :=
  (P.absVal_div_lt_ρ hP i).le

/-- `Q` fixes `k`: on the chart ring it is the tower at `s′ / u` over the inclusion, a ball point
with bound `0` on `k`. -/
theorem Qf_algebraMap (hP : P.IsPushCore) (c : k) :
    P.Qf (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c := by
  have hR : algebraMap k (HahnSeries ℝ κ) c ∈ chartHenselSubring T.H.C D.a :=
    le_hensClosure _ (Subring.subset_closure (Or.inl (T.H.C.ring.algebraMap_mem c)))
  have hf : algebraMap k (HahnSeries ℝ κ) c ∈ hensRing D :=
    adjoinTuple_le_hensRing D ((adjoinTuple D.field D.a).algebraMap_mem c)
  have hB := T.ballPoint _ (IsBallPoint.subtype _ T.H.chart'.z_ne_zero 0) _
    (P.absVal_div_le_ρ hP)
  have h0 := hB.ground c hR
  rw [P.Qf_apply_of_mem hf, hP.Q_eq _ hf hR]
  exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h0 zero_le))

/-- `Q` on `K(a)`, as a `k`-algebra map. -/
noncomputable def pushAdjoin (hP : P.IsPushCore) :
    adjoinTuple D.field D.a →ₐ[k] HahnSeries ℝ κ where
  toFun x := P.Q ⟨x, adjoinTuple_le_hensRing D x.2⟩
  map_one' := map_one P.Q
  map_mul' x y := by
    show P.Q _ = P.Q _ * P.Q _
    rw [← map_mul]
    exact congrArg P.Q (Subtype.ext (by simp))
  map_zero' := map_zero P.Q
  map_add' x y := by
    show P.Q _ = P.Q _ + P.Q _
    rw [← map_add]
    exact congrArg P.Q (Subtype.ext (by simp))
  commutes' c := by
    rw [← P.Qf_apply_of_mem]
    exact P.Qf_algebraMap hP c

theorem pushAdjoin_apply (hP : P.IsPushCore) (x : adjoinTuple D.field D.a) :
    P.pushAdjoin hP x = P.Qf x :=
  (P.Qf_apply_of_mem _).symm

/-- The image field `Q(K(a))`. -/
noncomputable abbrev imageAdjoin (hP : P.IsPushCore) : IntermediateField k (HahnSeries ℝ κ) :=
  (P.pushAdjoin hP).fieldRange

/-- `Q(x) ∈ Q(K(a))` for `x ∈ K(a)`. -/
theorem mem_imageAdjoin (hP : P.IsPushCore) (x : adjoinTuple D.field D.a) :
    P.Qf x ∈ P.imageAdjoin hP :=
  AlgHom.mem_fieldRange.2 ⟨x, P.pushAdjoin_apply hP x⟩

/-- `Q(K(a)) = Q(K)(a)`, since `Q` fixes `a`. -/
theorem imageAdjoin_eq (hP : P.IsPushCore) :
    P.imageAdjoin hP = adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) D.a := by
  have hK : ∀ f ∈ D.field, P.Qf f ∈ P.imageAdjoin hP := fun f hf =>
    P.mem_imageAdjoin hP ⟨f, le_adjoinTuple D.field D.a hf⟩
  have ha : ∀ i, D.a i ∈ P.imageAdjoin hP := fun i =>
    hP.Q_a i ▸ P.mem_imageAdjoin hP ⟨D.a i, mem_adjoinTuple D.field D.a i⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    clear hy
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [P.pushAdjoin_apply]
      rcases hx with hx | ⟨i, rfl⟩
      · exact le_adjoinTuple _ D.a (IntermediateField.subset_adjoin k _ ⟨x, hx, rfl⟩)
      · rw [hP.Q_a]
        exact mem_adjoinTuple _ D.a i
    | algebraMap c =>
      rw [P.pushAdjoin_apply]
      exact (P.Qf_algebraMap hP c).symm ▸ IntermediateField.algebraMap_mem _ c
    | add x y hx hy ihx ihy =>
      exact (map_add (P.pushAdjoin hP) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      exact (map_mul (P.pushAdjoin hP) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem ihx ihy
    | inv x hx ihx =>
      exact (map_inv₀ (P.pushAdjoin hP) ⟨x, hx⟩).symm ▸ inv_mem ihx
  · refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
    · intro x hx
      refine (IntermediateField.adjoin_le_iff.2 ?_) hx
      rintro _ ⟨f, hf, rfl⟩
      exact hK f hf
    · rintro _ ⟨i, rfl⟩
      exact ha i

/-- The letters keep `|Q|` on the ring generated by the chart ring `R` of `C₁` and by `a`. -/
def IsIsometricOnChartAdjoin (C₁ : Chart k κ) : Prop :=
  ∀ t (x : HahnSeries ℝ κ), x ∈ Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a) →
    absVal (P.Qf (D.g t x)) = absVal (P.Qf x)

end ThetaPush

/-- Every letter and its inverse map the ring of the chart `C₁` into the henselized chart ring
`H(C, a)` of the tower. -/
def ChartTowerθ.LettersEnter {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
    (T : ChartTowerθ D.field D.a ϑ Θ) (C₁ : Chart k κ) : Prop :=
  ∀ t, ∀ f ∈ C₁.ring, D.g t f ∈ chartHensel T.H.C D.a ∧ (D.g t).symm f ∈ chartHensel T.H.C D.a

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- A compatible letter for the letter `t`: an isometric automorphism of `Ω` that fixes `u` and
satisfies `g ∘ Q = Q ∘ g_t` on `K`. -/
def IsCompatibleLetter (t : Fin D.q) (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) : Prop :=
  IsIsometric g ∧ g P.u = P.u ∧ ∀ f ∈ D.field, g (P.Qf f) = P.Qf (D.g t f)

/-- A generic flow of `D` maps `K(a)` into `Hens(K(a))`. -/
theorem mem_hensRing_of_isGenericFlow {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G D.field D.a g)
    {f : HahnSeries ℝ κ} (hf : f ∈ adjoinTuple D.field D.a) : g f ∈ hensRing D := by
  obtain ⟨-, -, himg⟩ := hg
  have hh : g f ∈ g '' henselization (adjoinTuple D.field D.a) :=
    ⟨f, subset_henselization _ hf, rfl⟩
  rw [himg] at hh
  exact Subring.subset_closure hh

/-- The transported letters of a push are compatible letters. -/
theorem IsThetaPush.isCompatibleLetter_transport {p : ℕ} {w : D.field}
    {letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)} {XA : Bridge.TowerAt p D.field D.a w letters}
    {T : ChartTowerθ D.field D.a ϑ (Bridge.toThetaAction XA)} {P : ThetaPush D T}
    {n : ℕ} (h : P.IsThetaPush (groundFixingFlows k κ) n)
    (t : Fin D.q) : P.IsCompatibleLetter t (P.g (P.transport t)) := by
  obtain ⟨hiso, -⟩ := (h.datum.flow (P.transport t)).1
  exact ⟨hiso, h.transport_u t, fun f hf => h.transport t f (le_adjoinTuple D.field D.a hf)⟩

end ThetaPush

end Singularity.Charts
