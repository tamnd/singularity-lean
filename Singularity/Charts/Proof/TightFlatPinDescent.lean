/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatPin

/-!
# Tight `C♭`: the descent from a pinned extension

Let `D` be a marked datum of `C♭` and `D'` a pin shape of `D` (`Charts.Datum.IsPinShape`), with the Gauss tuple `z` of the marked translations. A solution `S'` of `C♭` for `D'` gives a tight-flat solution of `D` (`Charts.Datum.Solution.IsTightFlatSolution`), once clauses (3b) and (3c) hold at each pin (`Charts.Datum.IsPinShape.exists_isTightFlatSolution`).

## The proof

The new variables are `u = (z, u')`, with radii `(ρ, c')`. A marked translation `α_l`, `l = pin i`, is rescaled by its own `z_i`, of radius `ρ_l`, and an unmarked one by its variable in `S'`. The chart, the flows and the tori come from `S'`; the torus of `z_i` is a flow of `D'`. The translations are extended to `K(u)` so as to fix `u`. For an unmarked translation this extension has the coefficients of the corresponding translation of `S'` (`Charts.seriesCoeff_eq_of_adjoinTuple`), so clause (3b) is that of `S'`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

private theorem transfer_heq {N N' : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {a' : Fin N' → HahnSeries ℝ κ} (hN : N' = N) (ha : HEq a' a)
    (P : (N : ℕ) → (Fin N → HahnSeries ℝ κ) → Prop) (h : P N' a') : P N a := by
  subst hN
  cases ha
  exact h

namespace Datum

/-- **The descent from a pinned extension.** A solution `S'` of `C♭` for a pin shape `D'` of a marked datum `D` gives a tight-flat solution of `D`, with new variables `(z, u')`, provided clauses (3b) and (3c) hold at each `z_i` for every extension of the marked translation `α_{pin i}` to `K(z, u')` that fixes `(z, u')`. -/
theorem IsPinShape.exists_isTightFlatSolution {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} {M : D.Marking} (hD : D.IsMarkedFlatDatum G n M)
    {z : Fin M.Λ.card → HahnSeries ℝ κ} {D' : Datum k κ} {ext : Fin D.q → Fin D'.q}
    {tor : Fin M.Λ.card → Fin D'.q} {src : ∀ l, l ∉ M.Λ → Fin D'.m}
    (hE : IsPinShape D M z D' ext tor src) {S' : D'.Solution} (hS' : S'.IsFlatSolution G)
    (hpin : ∀ i (β : adjoinTuple D.field (Fin.append z S'.u) →+*
        PowerSeries (adjoinTuple D.field (Fin.append z S'.u))),
      (∀ f ∈ D.field, ∀ e, seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e f =
        seriesCoeff D.field (D.α (M.pin i)) e f) →
      (∀ b, β (ofAmbient _ (Fin.append z S'.u b)) =
        PowerSeries.C (ofAmbient _ (Fin.append z S'.u b))) →
      IsPinScaled (adjoinTuple D.field (Fin.append z S'.u)) S'.C (z i) (M.ρ (M.pin i))
        (D.cap (M.pin i)) β) :
    ∃ S : D.Solution, S.IsTightFlatSolution G M := by
  classical
  have key : ∀ P : (N : ℕ) → (Fin N → HahnSeries ℝ κ) → Prop, P D'.N D'.a → P D.N D.a :=
    fun P h => transfer_heq hE.N_eq hE.a_eq P h
  have hzD : ∀ i, z i ∈ D'.field := fun i => by rw [hE.field_eq]; exact mem_adjoinTuple _ _ i
  have hKD : ∀ f ∈ D.field, f ∈ D'.field := fun f hf => by
    rw [hE.field_eq]; exact le_adjoinTuple _ _ hf
  have hrange : Set.range (Fin.append z S'.u) = Set.range z ∪ Set.range S'.u := by
    ext x
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left i => exact Or.inl ⟨i, (Fin.append_left _ _ _).symm⟩
      | right b => exact Or.inr ⟨b, (Fin.append_right _ _ _).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨b, rfl⟩)
      exacts [⟨_, Fin.append_left _ _ i⟩, ⟨_, Fin.append_right _ _ b⟩]
  have hfield : S'.field = adjoinTuple D.field (Fin.append z S'.u) := by
    rw [Solution.field, hE.field_eq, adjoinTuple_adjoinTuple]
    exact adjoinTuple_congr_range (by rw [Set.Sum.elim_range, hrange])
  have hCF : ∀ x ∈ S'.C.ring, x ∈ S'.field := fun x hx => hS'.chart.model.localRing_subset hx
  -- the Gauss tuple `u = (z, u')`
  have hρpos : ∀ i, 0 < M.ρ (M.pin i) := fun i => hD.floor_pos _ (M.pin_mem i)
  have hρ1 : ∀ i, M.ρ (M.pin i) < 1 := fun i =>
    (hD.floor_le_cap _ (M.pin_mem i)).trans_lt (hD.flat.cap_lt_one _)
  have hgauss : IsGaussTuple (adjoinTuple D.field D.a) (Fin.append z S'.u)
      (Fin.append (fun i => M.ρ (M.pin i)) S'.c) := by
    refine hE.gauss.finAppend ?_
    have h : IsGaussTuple (adjoinTuple D'.field D.a) S'.u S'.c :=
      key (fun N (a : Fin N → HahnSeries ℝ κ) => IsGaussTuple (adjoinTuple D'.field a) S'.u S'.c)
        hS'.gauss
    have hc : adjoinTuple (adjoinTuple D.field D.a) z = adjoinTuple (adjoinTuple D.field z) D.a := by
      rw [adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple]
      exact adjoinTuple_congr_range (by rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm])
    rw [hc, ← hE.field_eq]
    exact h
  have hcpos : ∀ b, 0 < Fin.append (fun i => M.ρ (M.pin i)) S'.c b := fun b => by
    induction b using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hρpos i
    | right b => rw [Fin.append_right]; exact hS'.radius_pos b
  have hind : AlgebraicIndependent D.field (Fin.append z S'.u) :=
    (hgauss.mono (le_adjoinTuple _ _)).algebraicIndependent hcpos
  -- the extensions `α'_l` that fix `u`
  obtain ⟨α', hα'⟩ : ∃ α' : Fin D.m → adjoinTuple D.field (Fin.append z S'.u) →+*
      PowerSeries (adjoinTuple D.field (Fin.append z S'.u)),
      ∀ l, α' l = extendTupleHom (D.α l).toRingHom (fun f => (hD.flat.integralModel l).1 f) hind :=
    ⟨_, fun _ => rfl⟩
  have hext : ∀ l, ∀ f ∈ D.field, ∀ e, seriesCoeff (adjoinTuple D.field (Fin.append z S'.u))
      (α' l) e f = seriesCoeff D.field (D.α l) e f := fun l f hf e => by
    rw [hα']; exact seriesCoeff_extendTupleHom _ _ hind hf e
  have hfix : ∀ l b, α' l (ofAmbient _ (Fin.append z S'.u b)) =
      PowerSeries.C (ofAmbient _ (Fin.append z S'.u b)) := fun l b => by
    rw [hα']; exact extendTupleHom_fix _ _ hind b
  have hfix' : ∀ l' b, S'.α' l' (ofAmbient S'.field (Fin.append z S'.u b)) =
      PowerSeries.C (ofAmbient S'.field (Fin.append z S'.u b)) := fun l' b => by
    induction b using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact map_ofAmbient_eq_C_of_seriesCoeff (le_adjoinTuple _ _ (hzD i)) fun e =>
        (hS'.extension l' _ (hzD i) e).trans (hE.coeff_z l' i e)
    | right b => rw [Fin.append_right]; exact hS'.extension_fix l' b
  have hagree : ∀ l (hl : l ∉ M.Λ), ∀ x ∈ S'.field, ∀ e,
      seriesCoeff S'.field (S'.α' (src l hl)) e x =
        seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) (α' l) e x := fun l hl x hx e =>
    seriesCoeff_eq_of_adjoinTuple hind hfield.ge
      (fun f hf e => (hS'.extension _ f (hKD f hf) e).trans
        ((hE.coeff_eq l hl f hf e).trans (hext l f hf e).symm)) (hfix l) (hfix' _)
      (by rw [← hfield]; exact hx) e
  -- the variable `u_{ℓ(l)}`: `z_i` at the pin `l = pin i`, the variable of `S'` otherwise
  obtain ⟨ℓ, hℓin, hℓout⟩ : ∃ ℓ : Fin D.m → Fin (M.Λ.card + S'.d),
      (∀ i, ℓ (M.pin i) = Fin.castAdd S'.d i) ∧
        ∀ l (hl : l ∉ M.Λ), ℓ l = Fin.natAdd M.Λ.card (S'.ℓ (src l hl)) :=
    ⟨fun l => if hl : l ∈ M.Λ then Fin.castAdd S'.d (M.pinIndex hl)
      else Fin.natAdd M.Λ.card (S'.ℓ (src l hl)),
      fun i => by simp only [dite_eq_left (M.pin_mem i), M.pinIndex_pin],
      fun l hl => by simp only [dite_eq_right hl]⟩
  have hint : ∀ l, (∀ f ∈ S'.C.ring, ∀ e, Fin.append z S'.u (ℓ l) ^ e *
      seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) (α' l) e f ∈ S'.C.ring) ∧
      ∀ j e, Fin.append z S'.u (ℓ l) ^ e * seriesCoeff (adjoinTuple D.field (Fin.append z S'.u))
        (α' l) e (S'.C.z j) / S'.C.z j ∈ S'.C.ring := by
    intro l
    by_cases hl : l ∈ M.Λ
    · obtain ⟨i, rfl⟩ : ∃ i, M.pin i = l := ⟨_, M.pin_pinIndex hl⟩
      rw [hℓin, Fin.append_left]
      exact ⟨(hpin i (α' _) (hext _) (hfix _)).1, (hpin i (α' _) (hext _) (hfix _)).2.1⟩
    · rw [hℓout l hl, Fin.append_right]
      refine ⟨fun f hf e => ?_, fun j e => ?_⟩
      · rw [← hagree l hl f (hCF f hf) e]; exact hS'.integral _ f hf e
      · rw [← hagree l hl _ (hCF _ (hS'.chart.z_mem j)) e]; exact hS'.integral_z _ j e
  -- the flows of `S'`, over `D.a`
  have hflow : ∀ t, IsGenericFlow G (adjoinTuple D.field (Fin.append z S'.u)) D.a (S'.g' t) :=
    fun t => by
      rw [← hfield]
      exact key (fun N (a : Fin N → HahnSeries ℝ κ) => IsGenericFlow G S'.field a (S'.g' t))
        (hS'.flow t)
  have htor : ∀ b, IsGenericFlow G (adjoinTuple D.field (Fin.append z S'.u)) D.a (S'.θ b) :=
    fun b => by
      rw [← hfield]
      exact key (fun N (a : Fin N → HahnSeries ℝ κ) => IsGenericFlow G S'.field a (S'.θ b))
        (hS'.torus b)
  -- the model: `A[u] ⊆ A'[u']`, and a power of `s` clears `A'[u']` into `A[u]`
  have hRR' : Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range (Fin.append z S'.u)) ≤
      Algebra.adjoin k ((D'.A : Set (HahnSeries ℝ κ)) ∪ Set.range S'.u) := by
    rw [hrange]
    refine Algebra.adjoin_le (Set.union_subset ?_ (Set.union_subset ?_ ?_))
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (hE.A_le (Algebra.subset_adjoin (Or.inl hx))))
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (hE.A_le (Algebra.subset_adjoin (Or.inr hx))))
    · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hzR : Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range z) ≤
      Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range (Fin.append z S'.u)) :=
    Algebra.adjoin_mono (Set.union_subset_union_right _ (by rw [hrange]; exact Set.subset_union_left))
  obtain ⟨s, hsA, hsΨ, hsden⟩ := hE.A_den
  have hsR : s ∈ Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range (Fin.append z S'.u)) :=
    Algebra.subset_adjoin (Or.inl hsA)
  have hden : ∀ x ∈ Algebra.adjoin k ((D'.A : Set (HahnSeries ℝ κ)) ∪ Set.range S'.u), ∃ n : ℕ,
      x * s ^ n ∈ Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range (Fin.append z S'.u)) :=
    fun x hx => exists_mul_pow_mem_of_mem_adjoin hsR (fun y hy => by
      rcases hy with hy | ⟨b, rfl⟩
      · obtain ⟨n, hn⟩ := hsden y hy
        exact ⟨n, hzR hn⟩
      · refine ⟨0, ?_⟩
        rw [pow_zero, mul_one]
        exact Algebra.subset_adjoin (Or.inr ⟨Fin.natAdd _ b, Fin.append_right _ _ b⟩)) hx
  have hsM : IsMonomial S'.C s := (hS'.adapted_Ψ s hsΨ).1
  -- the solution
  refine ⟨⟨M.Λ.card + S'.d, Fin.append z S'.u, Fin.append (fun i => M.ρ (M.pin i)) S'.c, ℓ,
    S'.C, fun t => S'.g' (ext t), Fin.append (fun i => S'.g' (tor i)) S'.θ, α'⟩, ?_, ?_, ?_⟩
  · exact
    { radius_pos := hcpos
      radius_lt_one := fun b => by
        show Fin.append (fun i => M.ρ (M.pin i)) S'.c b < 1
        induction b using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hρ1 i
        | right b => rw [Fin.append_right]; exact hS'.radius_lt_one b
      gauss := hgauss
      chart := by
        show IsMonomialChart (adjoinTuple D.field (Fin.append z S'.u)) S'.C
        rw [← hfield]; exact hS'.chart
      denominators := by
        show HasMonomialDenominators S'.C
          (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range (Fin.append z S'.u)))
        obtain ⟨hR'C, hR'den⟩ := hS'.denominators
        refine ⟨fun x hx => hR'C (hRR' hx), fun f hf => ?_⟩
        obtain ⟨b, hb, hbM, hfb⟩ := hR'den f hf
        obtain ⟨n₁, hn₁⟩ := hden b hb
        obtain ⟨n₂, hn₂⟩ := hden _ hfb
        refine ⟨b * s ^ (n₁ + n₂), ?_, ?_, ?_⟩
        · rw [pow_add, ← mul_assoc]
          exact Subalgebra.mul_mem _ hn₁ (Subalgebra.pow_mem _ hsR _)
        · exact Monomialization.isMonomial_mul hS'.chart.z_ne_zero hbM
            (Monomialization.isMonomial_pow hS'.chart.z_ne_zero hsM _)
        · have e : f * (b * s ^ (n₁ + n₂)) = f * b * s ^ n₂ * s ^ n₁ := by ring
          rw [e]
          exact Subalgebra.mul_mem _ hn₂ (Subalgebra.pow_mem _ hsR _)
      adapted_Ψ := fun ψ hψ => hS'.adapted_Ψ ψ (hE.Ψ_subset hψ)
      adapted_u := fun b => by
        show IsAdapted S'.C (Fin.append z S'.u b)
        induction b using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hS'.adapted_Ψ _ (hE.z_mem_Ψ i)
        | right b => rw [Fin.append_right]; exact hS'.adapted_u b
      flow := fun t => hflow (ext t)
      flow_eq := fun t f hf => (hS'.flow_eq (ext t) f (hKD f hf)).trans (hE.ext_eq t f hf)
      flow_fix := fun t b => by
        show S'.g' (ext t) (Fin.append z S'.u b) = Fin.append z S'.u b
        induction b using Fin.addCases with
        | left i => rw [Fin.append_left, hS'.flow_eq _ _ (hzD i)]; exact hE.ext_fix t i
        | right b => rw [Fin.append_right]; exact hS'.flow_fix _ b
      flow_stable := fun t =>
        key (fun N (a : Fin N → HahnSeries ℝ κ) => IsStableAt S'.C a (S'.g' (ext t)))
          (hS'.flow_stable (ext t))
      torus := fun b => by
        show IsGenericFlow G (adjoinTuple D.field (Fin.append z S'.u)) D.a
          (Fin.append (fun i => S'.g' (tor i)) S'.θ b)
        induction b using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hflow (tor i)
        | right b => rw [Fin.append_right]; exact htor b
      torus_isTorusFlow := fun b => by
        show IsTorusFlow D.field (Fin.append z S'.u) b D.a
          (Fin.append (fun i => S'.g' (tor i)) S'.θ b)
        induction b using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          show IsTorusFlow D.field (Fin.append z S'.u) (Fin.castAdd S'.d i) D.a (S'.g' (tor i))
          refine ⟨fun f hf => ?_, ?_, fun i' hi' => ?_⟩
          · rw [hS'.flow_eq _ f (hKD f hf)]; exact hE.tor_fix i f hf
          · obtain ⟨i', h⟩ := hE.tor_mul i
            refine ⟨i', ?_⟩
            rw [Fin.append_left, hS'.flow_eq _ _ (hzD i)]; exact h
          · induction i' using Fin.addCases with
            | left j =>
              rw [Fin.append_left, hS'.flow_eq _ _ (hzD j)]
              exact hE.tor_other i j fun h => hi' (by rw [h])
            | right b => rw [Fin.append_right]; exact hS'.flow_fix _ b
        | right b =>
          rw [Fin.append_right]
          obtain ⟨h1, ⟨i', h2⟩, h3⟩ : IsTorusFlow D'.field S'.u b D.a (S'.θ b) :=
            key (fun N (a : Fin N → HahnSeries ℝ κ) => IsTorusFlow D'.field S'.u b a (S'.θ b))
              (hS'.torus_isTorusFlow b)
          refine ⟨fun f hf => h1 f (hKD f hf), ⟨i', by rw [Fin.append_right]; exact h2⟩,
            fun i' hi' => ?_⟩
          induction i' using Fin.addCases with
          | left j => rw [Fin.append_left]; exact h1 _ (hzD j)
          | right b' => rw [Fin.append_right]; exact h3 b' fun h => hi' (by rw [h])
      torus_stable := fun b => by
        show IsStableAt S'.C D.a (Fin.append (fun i => S'.g' (tor i)) S'.θ b)
        induction b using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          exact key (fun N (a : Fin N → HahnSeries ℝ κ) => IsStableAt S'.C a (S'.g' (tor i)))
            (hS'.flow_stable (tor i))
        | right b =>
          rw [Fin.append_right]
          exact key (fun N (a : Fin N → HahnSeries ℝ κ) => IsStableAt S'.C a (S'.θ b))
            (hS'.torus_stable b)
      extension := hext
      extension_fix := hfix
      cap := fun l => by
        show Fin.append (fun i => M.ρ (M.pin i)) S'.c (ℓ l) ≤ D.cap l
        by_cases hl : l ∈ M.Λ
        · obtain ⟨i, rfl⟩ : ∃ i, M.pin i = l := ⟨_, M.pin_pinIndex hl⟩
          rw [hℓin, Fin.append_left]; exact hD.floor_le_cap _ (M.pin_mem i)
        · rw [hℓout l hl, Fin.append_right, ← hE.cap_eq l hl]; exact hS'.cap _
      integral := fun l => (hint l).1
      integral_z := fun l => (hint l).2 }
  · intro l hl
    obtain ⟨i, rfl⟩ : ∃ i, M.pin i = l := ⟨_, M.pin_pinIndex hl⟩
    show Fin.append (fun i => M.ρ (M.pin i)) S'.c (ℓ (M.pin i)) = M.ρ (M.pin i)
    rw [hℓin, Fin.append_left]
  · intro l hl hlt
    obtain ⟨i, rfl⟩ : ∃ i, M.pin i = l := ⟨_, M.pin_pinIndex hl⟩
    change Fin.append (fun i => M.ρ (M.pin i)) S'.c (ℓ (M.pin i)) < D.cap (M.pin i) at hlt
    rw [hℓin, Fin.append_left] at hlt
    dsimp only
    rw [hℓin, Fin.append_left]
    exact (hpin i (α' _) (hext _) (hfix _)).2.2 hlt

end Datum

end Charts

end Singularity
