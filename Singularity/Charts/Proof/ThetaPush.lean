/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaTower
import Singularity.Charts.Proof.Push
import Singularity.Charts.Proof.NormalTower

/-!
# The push of route Θ

This file states the push of route Θ for Statement C♭ with no translations (item Θ0-ii of Statement C, part c). From start data, a normal action and a chart tower `T`:

* Θ4 gives the push: a point `Q` of `Hens(K(a))`, which is `T.eval` at `s′ / u` for a new Gauss variable `u` of radius `r` with `1 < T.ρ r`, and the later datum `X′` of smaller corank (L3, L4);
* Θ6 compares the tower along its first coordinate with the realization of the start flow, on every finite set, slightly beyond the unit disc.

## Main definitions

* `Charts.hensRing`, `Charts.ThetaPush`, `Charts.ThetaPush.later`, `Charts.ThetaPush.IsThetaPush`: the output of Θ4.
* `Charts.ThetaPushStep`, `Charts.StartFamilyBallMoves`: Θ4 and Θ6, as statements.

## Main results

* `Charts.ThetaPush.later_field`: the field of `X′` is `Q(K)(u)`.

## The choices

* In the later datum the new variable `u` joins `T′`, and `K₀′ = Q(K₀)`. So the torus flow of `u` fixes `K₀′` (`IsThetaPush.gauss_u`, `IsThetaPush.torusU`).
* The flow of `Θ` fixes the new coordinates `c`: like every later flow it is generic for `a′ = (a, c)` (`IsThetaPush.datum`). What depends on `c` is its action on `Q(K)`, the lift `T₂ true` of the tower record at the point `Q` of `C₂` with parameter `c / u` (`IsThetaPush.theta_eq`), so its moves along `c` realize `Θ`. A flow of `Θ` that moves `c` would contradict `IsThetaPush.datum` for `e ≥ 1`.
* `IsThetaPush.centred` asks that `Q` be a centred point of the product chart of `C₂`. Nothing else forces it, and without it `theta_eq` is outside the clauses of the record. With it, `g_θ` preserves `Hens(Q(K)(u)(a′))`: `theta_eq` gives one inclusion, and the inverse lift (`TowerData.mΘ_eq` with `b = false`, `m_inv`, `lev_six`) the other.
* `IsThetaPush.transport` is stated on `K(a)`, which is where it is read (`IsThetaPush.isCompatibleLetter_transport`).
* All fields of `IsThetaPush` hold together, on one object, with the tower record, for the bottom push `y ↦ y + u₀ s′ / u` (`e = 1`) of `K = k(z₁, z₂, y, u₀, u₁, u₂)` in Model B_p with `k = F̄_p`, the algebraic closure of `F_p`, with `y` of transcendental type over `k(z, u₀, u₁, u₂)` of breadth `e^(-1)`. The record has `1 < ρ < e`, a `z`-monomial `ν₂` with `e^(-1) < |ν₂| ≤ 1 / ρ`, and `T₂ b` the substitution `y ↦ y ± (u₀ / ν₂) X`; the chart tower has the bottom chart `C₁` and the top chart `C₂` of the record, and over the inclusion it is `T₂ true`, so `Q` is the tower at `s′ / u`. The radius is `r = e^(-ε)` with `ε` transcendental, chosen after the record, the model `A` and `ρ`: `IsThetaPush.A_le` and `IsThetaPush.datum` force `|Q a| ≤ 1` on `A`, and `IsThetaPush.centred` holds once `e^(-1) / r` is below the distance from `y` to the finitely many roots met by the coordinates of `C₂`. The flow of `Θ` is `y′ ↦ y′ + u₀ c / u` on `Q(K)(u)(a, c)`, and `theta_eq` holds exactly: both sides are `f(y + u₀ s′ / u + u₀ c / u)`. The corank drops from `1` to `0`. `Q` extends from `K(a)` to `Hens(K(a))` by algebraicity. The later datum is full by `lm_of_corank_eq_zero` and `isFull_of_hasLM`, since its corank is `0`. The constants of the group laws are `0` and `1`, in the later field. The later flows extend to isometric automorphisms of `Ω` by `exists_isIsometric_of_cardinalMk_le` in characteristic `p`. Every point and flow in the witness fixes `k`: `Q`, the points of the record and the flow of `Θ` are substitutions over `k`, and the extended flows fix `k`.
* `ThetaPushStep` asks for positive corank, as Θ1 does (`StartFamilyStep`). The push lowers the corank, so at corank `0` there is none. It takes the tower record of `Bridge.NormalTowerStep` as a hypothesis, in characteristic `p` over a perfect field.
* Θ6 is stated on finite sets. The realization of the start flow is analytic on the disc of radius `T.ρ`, since `T.ρ r(F) < 1`, but it may vanish beyond `r(F)`, so no single relative bound holds for every element. On a finite set it holds after shrinking the radius, and the corank drop of Θ4 uses only finitely many elements.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ## Θ4: the push and the later datum (L3, L4) -/

/-- The ring `Hens(K(a))` on which the push point is defined. Generic flows preserve it. -/
noncomputable abbrev hensRing (D : Datum k κ) : Subring (HahnSeries ℝ κ) :=
  Subring.closure (henselization (adjoinTuple D.field D.a))

/-- Push data over the tower `T` of `D`, where `D` plays the role of `D₁`. `Q` is `T.eval` at `s′ / u`; `u` is the new Gauss variable of radius `r`; `c` are the `e` new coordinates of the tuple; and `g` are the later flows: the transported letters, the flow of `Θ` and the torus flow of `u`. -/
structure ThetaPush (D : Datum k κ) {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
    (T : ChartTowerθ D.field D.a ϑ Θ) where
  /-- The new Gauss variable. -/
  u : HahnSeries ℝ κ
  /-- The radius of `u`. -/
  r : ℝ≥0
  /-- The push parameter. -/
  s' : Fin e → HahnSeries ℝ κ
  /-- The new coordinates of the tuple `a′ = (a, c)`. -/
  c : Fin e → HahnSeries ℝ κ
  /-- The push point. -/
  Q : hensRing D →+* HahnSeries ℝ κ
  /-- The number of later flows. -/
  q : ℕ
  /-- The later flows. -/
  g : Fin q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The index of the transport of each flow of `D`. -/
  transport : Fin D.q → Fin q
  /-- The index of the flow of `Θ`. -/
  theta : Fin q
  /-- The index of the torus flow of `u`. -/
  torusU : Fin q
  /-- The later model. -/
  A : Subalgebra k (HahnSeries ℝ κ)
  /-- The later finite set. -/
  Ψ : Finset (HahnSeries ℝ κ)

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0} {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

open scoped Classical in
/-- `Q` as a function on `HahnSeries ℝ κ`, zero off `Hens(K(a))`. -/
noncomputable def Qf : HahnSeries ℝ κ → HahnSeries ℝ κ := fun x => if h : x ∈ hensRing D then P.Q ⟨x, h⟩ else 0

/-- **The later datum `X′`.** `K₀′ = Q(K₀)`, `T′ = (Q(T), u)`, `a′ = (a, c)`, and no translations. -/
noncomputable def later : Datum k κ where
  K₀ := IntermediateField.adjoin k (P.Qf '' D.K₀)
  j := D.j + 1
  T := Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P.Qf (D.T i)) P.u
  N := D.N + e
  a := Fin.append D.a P.c
  q := P.q
  g := P.g
  m := 0
  σ := Fin.elim0
  dir := fun l => l.elim0
  α := Fin.elim0
  cap := Fin.elim0
  γ := D.γ
  A := P.A
  Ψ := P.Ψ

private theorem mem_hensRing_of_mem_field {x : HahnSeries ℝ κ} (hx : x ∈ D.field) : x ∈ hensRing D :=
  Subring.subset_closure (subset_henselization _ (le_adjoinTuple D.field D.a hx))

private theorem qf_of_mem {x : HahnSeries ℝ κ} (h : x ∈ hensRing D) : P.Qf x = P.Q ⟨x, h⟩ :=
  dite_eq_left h

private theorem qf_mem_later_of_mem_K₀ {x : HahnSeries ℝ κ} (hx : x ∈ D.K₀) : P.Qf x ∈ P.later.field :=
  le_adjoinTuple P.later.K₀ P.later.T (IntermediateField.subset_adjoin k _ ⟨x, hx, rfl⟩)

private theorem qf_mem_later_of_mem_field {x : HahnSeries ℝ κ} (hx : x ∈ D.field) : P.Qf x ∈ P.later.field := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact P.qf_mem_later_of_mem_K₀ hx
    · have h := mem_adjoinTuple P.later.K₀ P.later.T (Fin.castSucc i)
      simpa [later, Datum.field] using h
  | algebraMap c => exact P.qf_mem_later_of_mem_K₀ (IntermediateField.algebraMap_mem _ c)
  | add x y hx hy ihx ihy =>
    have hx' := mem_hensRing_of_mem_field hx
    have hy' := mem_hensRing_of_mem_field hy
    rw [P.qf_of_mem (add_mem hx' hy')]
    rw [P.qf_of_mem hx'] at ihx
    rw [P.qf_of_mem hy'] at ihy
    have : P.Q ⟨x + y, add_mem hx' hy'⟩ = P.Q ⟨x, hx'⟩ + P.Q ⟨y, hy'⟩ := by
      rw [← map_add]; rfl
    rw [this]
    exact add_mem ihx ihy
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · subst hx0
      rw [inv_zero, P.qf_of_mem (zero_mem _)]
      have : P.Q ⟨0, zero_mem _⟩ = 0 := map_zero P.Q
      rw [this]
      exact zero_mem _
    have hx' := mem_hensRing_of_mem_field hx
    have hxi' := mem_hensRing_of_mem_field (inv_mem hx)
    rw [P.qf_of_mem hx'] at ihx
    rw [P.qf_of_mem hxi']
    have h1 : P.Q ⟨x, hx'⟩ * P.Q ⟨x⁻¹, hxi'⟩ = 1 := by
      rw [← map_mul, ← map_one P.Q]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ hx0)
    rw [← inv_eq_of_mul_eq_one_right h1]
    exact inv_mem ihx
  | mul x y hx hy ihx ihy =>
    have hx' := mem_hensRing_of_mem_field hx
    have hy' := mem_hensRing_of_mem_field hy
    rw [P.qf_of_mem (mul_mem hx' hy')]
    rw [P.qf_of_mem hx'] at ihx
    rw [P.qf_of_mem hy'] at ihy
    have : P.Q ⟨x * y, mul_mem hx' hy'⟩ = P.Q ⟨x, hx'⟩ * P.Q ⟨y, hy'⟩ := by
      rw [← map_mul]; rfl
    rw [this]
    exact mul_mem ihx ihy

/-- The field of `X′` is `Q(K)(u)`. -/
theorem later_field : P.later.field =
    adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u] := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
    · intro x hx
      refine le_adjoinTuple _ _ ?_
      refine IntermediateField.adjoin.mono k _ _ ?_ hx
      exact Set.image_mono (le_adjoinTuple D.K₀ D.T)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        have h := mem_adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u] 0
        simpa [later] using h
      | cast i =>
        have h : P.Qf (D.T i) ∈ IntermediateField.adjoin k (P.Qf '' D.field) :=
          IntermediateField.subset_adjoin k _ ⟨D.T i, mem_adjoinTuple D.K₀ D.T i, rfl⟩
        simpa [later] using le_adjoinTuple _ ![P.u] h
  · refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
    · intro x hx
      refine (IntermediateField.adjoin_le_iff.2 ?_) hx
      rintro _ ⟨y, hy, rfl⟩
      exact P.qf_mem_later_of_mem_field hy
    · rintro _ ⟨i, rfl⟩
      have h := mem_adjoinTuple P.later.K₀ P.later.T (Fin.last D.j)
      simpa [later, Datum.field, Fin.fin_one_eq_zero i] using h

end ThetaPush

namespace ThetaPush

variable {D : Datum k κ} {p : ℕ} {w : D.field} {letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)}
  {XA : Bridge.TowerAt p D.field D.a w letters} {ϑ : ℝ≥0}
  {T : ChartTowerθ D.field D.a ϑ (Bridge.toThetaAction XA)} (P : ThetaPush D T)

/-- **(L3, L4).** The push point is `T.eval` over the inclusion at `s′ / u` and fixes `a`; `(u, s′, c)` is Gauss over `K(a)` with radii `(r, 1, …, 1)` and `0 < r < 1 < ρ r`, with `-log r` outside the divisible hull of the value group of `K`; `u` is Gauss over `Q(K)(a′)`, so its torus flow is isometric and fixes `K₀′`; the transported letters commute with `Q` on `K(a)` and fix `u`; the flow of `Θ` is the tower at `c / u` over `Q` and fixes `u`; `X′` is a flat datum of smaller corank; and the model and `Ψ` are carried along. -/
structure IsThetaPush (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (n : ℕ) : Prop where
  /-- `Q` is the tower at `s′ / u`, beyond the unit polydisc. -/
  Q_eq : ∀ f (hf : f ∈ hensRing D) (hR : f ∈ chartHenselSubring T.H.C D.a),
    P.Q ⟨f, hf⟩ = T.eval (chartHenselSubring T.H.C' D.a).subtype (fun i => P.s' i / P.u) ⟨f, hR⟩
  Q_a : ∀ i, P.Qf (D.a i) = D.a i
  gauss : IsGaussTuple (adjoinTuple D.field D.a)
    (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u (Fin.append P.s' P.c)) (Fin.cons (α := fun _ => ℝ≥0) P.r 1)
  r_pos : 0 < P.r
  r_lt_one : P.r < 1
  push : 1 < T.ρ * P.r
  log_r : -Real.log P.r ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ D.field, f ≠ 0 ∧ f.order = x}
  /-- `u` is Gauss over `Q(K)(a′)`, so the torus flow of `u` is isometric and fixes `K₀′`. -/
  gauss_u : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) P.later.a)
    ![P.u] ![P.r]
  /-- The torus flow for the new element `T′_last = u`. -/
  torusU : IsTorusFlow P.later.K₀ P.later.T (Fin.last D.j) P.later.a (P.g P.torusU)
  /-- The transported letters: `g′ ∘ Q = Q ∘ g` on `K(a)`. -/
  transport : ∀ t, ∀ f ∈ adjoinTuple D.field D.a, P.g (P.transport t) (P.Qf f) = P.Qf (D.g t f)
  transport_u : ∀ t, P.g (P.transport t) P.u = P.u
  /-- `Q` is a centred point of the product chart of `C₂` and `a` of the tower record. -/
  centred : ∃ π : Tower.ChartPt XA.X.C₂ D.a,
    Tower.IsCentredPt (Tower.ptTuple XA.X.mono.2.1.toIsRegularLocalChart D.a) π ∧
      ∀ f, π f = P.Qf f
  /-- The flow of `Θ` is the lift `T₂` at `c / u` over `Q`: on the ring of `C₁`, `g_θ ∘ Q` is
  `T₂ true` at the point of `C₂` given by `Q`, with parameter `c / u`. This is the level move
  `mΘ true (c / u)` of the record at `Q` (`TowerData.mΘ_eq`). It fixes `a′ = (a, c)` like every
  later flow (`datum`), and its moves along `c` realize `Θ`. -/
  theta_eq : ∀ π : Tower.ChartPt XA.X.C₂ D.a, (∀ f, π f = P.Qf f) →
    ∀ f : Tower.chartSub D.field XA.X.C₁,
      P.g P.theta (P.Qf ((f : D.field) : HahnSeries ℝ κ)) =
        XA.X.T₂ true (Tower.extendPt
          ((π : _ →+* HahnSeries ℝ κ).comp (Tower.chartPtIncl D.field XA.X.C₂ D.a))
          fun i => π (Tower.chartPtIncl D.field XA.X.C₂ D.a XA.X.ν₂) * (P.c i / P.u)) f
  /-- The flow of `Θ` fixes `u`. -/
  theta_u : P.g P.theta P.u = P.u
  datum : P.later.IsFlatDatum G n
  /-- The corank drops. It is the corank over `k`: the ground of the route is `k` and `Q` fixes
  `k` (`Qf_algebraMap`), so the drop relative to the moved ground is this absolute drop. -/
  corank_lt : Monomialization.corank P.later.field < Monomialization.corank D.field
  A_le : P.Qf '' (D.A : Set (HahnSeries ℝ κ)) ⊆ P.A
  Ψ_le : P.Qf '' (D.Ψ : Set (HahnSeries ℝ κ)) ⊆ P.Ψ

end ThetaPush

variable (k) in
/-- **Θ4.** Every chart tower of start data of positive corank, given with the tower record of Θ2 and Θ3 as in `Bridge.NormalTowerStep`, with `T.ρ r(F) < 1`, gives a push. The hypothesis `hG` says that the flows of `G` are isometric.

The record is a hypothesis because the push reads the flow of `Θ` from its lift `T₂` (`IsThetaPush.theta_eq`), and the chart tower over the inclusion is `T₂ true` on its radius.

The step is stated in characteristic `p` over a perfect field, as `Bridge.NormalTowerStep` is. That is the case of the headline `resolution_of_perfect_of_codimPatchingFlat_charP` (MainTheorem/ConditionalCodimFlat.lean:93), which has `[PerfectField k] [CharP k p]`, and so `PerfectRing k p`; a later chain into `MarkedFlatPushStep` carries the binder from there. No characteristic `0` version is planned.

The corank must be positive, as in Θ1 (`StartFamilyStep`), since the push lowers it. Corank `0` needs no push: in the marked push step (`MarkedFlatPushStep`, MarkedFlat.lean:117) the datum has corank `c + 1`, a start datum of corank at most `c` falls under the induction hypothesis (a start datum carries no marked translations, `withStart` has `m := 0`, so the induction hypothesis asks nothing of them), and the base `(I_0)` is the separate hypothesis `h0` of `markedFlatUpToCorank_of_pushStep` (MarkedFlat.lean:133). -/
def ThetaPushStep (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        0 < Monomialization.corank (D.withStart u g₁).field →
        ∀ (FF : Fin (D.withStart u g₁).q → Bridge.IsometricFamily (D.withStart u g₁).field D.a)
          (PA : Tower.PushAxioms p (D.withStart u g₁).field D.a FF)
          (XA : Bridge.TowerAt p (D.withStart u g₁).field D.a (ofAmbient _ (u 1 / u 2))
            (Set.range g₁)),
          (∀ t f, (FF t).flow true f = (D.withStart u g₁).g t f) → (∀ t, (FF t).IsGroupLaw) →
          (XA.X.e = PA.e ∧ HEq XA.X.Θ PA.Θ ∧ HEq XA.X.Θi PA.Θi) →
          ∀ (Dg : ℕ) (ϑ : ℝ≥0),
            (XA.X.e : Cardinal) ≤ Algebra.trdeg k (D.withStart u g₁).field →
            IsNormalActionθ p (D.withStart u g₁).field D.a XA.X.e Dg ϑ (Bridge.toThetaAction XA)
              (Bridge.toThetaInverse XA) (ofAmbient _ (u 1 / u 2)) (Set.range g₁) →
            ∀ T : ChartTowerθ (D.withStart u g₁).field D.a ϑ (Bridge.toThetaAction XA),
              T.ρ * F.radius < 1 → T.HasExpansion → T.HasLaurentExpansion →
              T.H.C = XA.X.C₁ → T.ρ ≤ XA.X.ρ →
              (∀ s : Fin XA.X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
                ∀ (f : Tower.chartSub (D.withStart u g₁).field XA.X.C₁)
                  (hf : ((f : (D.withStart u g₁).field) : HahnSeries ℝ κ) ∈
                    chartHenselSubring T.H.C D.a),
                  T.eval (chartHenselSubring T.H.C' D.a).subtype s ⟨_, hf⟩ =
                    XA.X.T₂ true (Tower.extendPt
                      (Tower.restrictPt (D.withStart u g₁).field.val XA.X.C₂)
                      fun i => ((XA.X.ν₂ : (D.withStart u g₁).field) : HahnSeries ℝ κ) * s i) f) →
              (∃ E₂ : Tower.InclusionEval (D.withStart u g₁).field XA.X.C₂ D.a XA.X.e T.ρ,
                ∀ s : Fin XA.X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
                  ∀ (f : Tower.chartSub (D.withStart u g₁).field XA.X.C₂)
                    (hf : ((f : (D.withStart u g₁).field) : HahnSeries ℝ κ) ∈
                      chartHenselSubring XA.X.C₂ D.a),
                    E₂.eval s ⟨_, hf⟩ =
                      XA.X.T₃ true (Tower.extendPt
                        (Tower.restrictPt (D.withStart u g₁).field.val XA.X.C₃)
                        fun i => ((XA.X.ν₃ : (D.withStart u g₁).field) : HahnSeries ℝ κ) * s i) f) →
              ∃ P : ThetaPush (D.withStart u g₁) T, P.IsThetaPush (G κ) n

/-! ## Θ6: ball moves of the start family, consumed by Θ4 -/

variable (k) in
/-- **Θ6.** On every finite set `S` of non-zero elements of the ring of `C`, there are `1 < ρ_S ≤ T.ρ` and `ϑ_S < 1` such that, along the first coordinate, the tower over the inclusion at `σ` is the realization of the start flow `F` at `σ u₀`, up to `ϑ_S`, for every `|σ| ≤ ρ_S`. -/
def StartFamilyBallMoves (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∀ (e Dg : ℕ) (ϑ : ℝ≥0) (Θ Θi : ((D.withStart u g₁).field →+* HahnSeries ℝ κ) →
            (Fin e → HahnSeries ℝ κ) → ((D.withStart u g₁).field →+* HahnSeries ℝ κ))
          (w : (D.withStart u g₁).field),
          IsNormalActionθ p (D.withStart u g₁).field D.a e Dg ϑ Θ Θi w (Set.range g₁) →
          ∀ T : ChartTowerθ (D.withStart u g₁).field D.a ϑ Θ, T.ρ * F.radius < 1 →
          ∀ S : Finset (HahnSeries ℝ κ), (∀ f ∈ S, f ∈ C.ring ∧ f ≠ 0) →
            ∃ ρS ϑS : ℝ≥0, 1 < ρS ∧ ρS ≤ T.ρ ∧ ϑS < 1 ∧
              ∀ σ : HahnSeries ℝ κ, absVal σ ≤ ρS → ∀ f ∈ S,
                ∀ h : f ∈ chartHenselSubring T.H.C D.a,
                  absVal (T.eval (chartHenselSubring T.H.C' D.a).subtype
                      (fun i => if (i : ℕ) = 0 then σ else 0) ⟨f, h⟩ -
                    F.realize (σ * u 0) (ofAmbient _ f)) ≤ ϑS * absVal f

end Singularity.Charts
