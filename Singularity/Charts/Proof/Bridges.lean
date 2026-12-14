/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HensClosure
import Singularity.Monomialization.Chart.Monomial

/-!
# Equivalent forms of the definitions of Statement C

The proof of Statement C (Volume 10, Chapters 20 and 21) uses some definitions of `Singularity/Statements/StableChart.lean` in forms that differ from the ones there. This file proves that the forms agree.

**Fullness (Definition 20.1.6).** `Charts.IsFull L` asks for a monomial chart `C` of `L` and a bound `ε > 0` with `ε ≤ |logJac(C, C')|` for every monomial chart `C'` of `L` that dominates `C`. Equivalently, the infimum of these values is positive (`Charts.isFull_iff_sInf_pos`). The set of values is not empty: `C` dominates itself (`Charts.Chart.dominates_self`), with the identity as its logarithmic Jacobian matrix (`Charts.isLogJacobianMatrix_refl`), so `1` is one of the values (`Charts.one_mem_logJacValues`).

**Group laws (Definition 20.2.7).** `Charts.HasGroupLaw L a g` asks that the move by `a'` followed by the move by `a''`, `Q₂`, is near the move by `a' + a'' + c a' a''`, `Q₃`, in the form `|Q₂(f) - Q₃(f)| ≤ ϑ |Q₃(f)|`. For an isometric `g` every move is isometric on `L` (`Charts.Moves.absVal_eq`), and nearness of two maps that agree in absolute value on `L` does not depend on the order (`Charts.areNear_comm_of_absVal_eq`). So the group law can be checked with the nearness read in either direction (`Charts.hasGroupLaw_iff_areNear_symm`).

**Hensel closures (Definition 20.2.5).** The ring `H(C, a) = Hens(R[a])` of a chart, with `R = R_A` the local ring of the affine model `A`, is also the Hensel closure of `A[a]` (`Charts.chartHensel_eq_hensClosure_model`), and the Hensel closure of the local ring of `A[a]` at its centre (`Charts.chartHensel_eq_hensClosure_localRing`). The reason is that a Hensel closed ring contains the inverses of its elements of absolute value `1`, so it contains the local ring of each subalgebra it contains (`Charts.IsHenselClosed.localRing_subset`).

## Main results

* `Charts.isFull_iff_sInf_pos`: fullness as a positive infimum of `|logJac(C, C')|`.
* `Charts.hasGroupLaw_iff_areNear_symm`: the group law with the nearness in the other direction.
* `Charts.chartHensel_eq_hensClosure_model`, `Charts.chartHensel_eq_hensClosure_localRing`: `H(C, a)` from the affine model.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Full

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Every chart dominates itself (Definition 20.1.6): `1` is a monomial denominator, and each `z_i` is a monomial. -/
theorem Chart.dominates_self (C : Chart k κ) : C.Dominates C :=
  ⟨⟨le_rfl, fun f hf => ⟨1, C.ring.one_mem, Monomialization.isMonomial_one, by rwa [mul_one]⟩⟩,
    Monomialization.isMonomial_z⟩

/-- The logarithmic Jacobian matrix of a chart with respect to itself, for the identity bijection of the coordinates, is the identity matrix. -/
theorem isLogJacobianMatrix_refl (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) :
    IsLogJacobianMatrix L C C (Equiv.refl C.Idx) 1 := by
  classical
  intro l
  simp [Matrix.one_apply, ite_smul]

variable (L) in
/-- The values `|logJac(C, C')|` for the monomial charts `C'` of `L` that dominate `C`, over all bijections of the coordinates and all logarithmic Jacobian matrices. -/
def logJacValues (C : Chart k κ) : Set ℝ≥0 :=
  {x | ∃ C' : Chart k κ, IsMonomialChart L C' ∧ C'.Dominates C ∧ ∃ (e : C.Idx ≃ C'.Idx)
    (M : Matrix C.Idx C.Idx L), IsLogJacobianMatrix L C C' e M ∧
      x = absVal ((M.det : L) : HahnSeries ℝ κ)}

/-- For a monomial chart `C` of `L`, the value `|logJac(C, C)| = 1` is one of the values `|logJac(C, C')|`. -/
theorem one_mem_logJacValues {C : Chart k κ} (hC : IsMonomialChart L C) :
    (1 : ℝ≥0) ∈ logJacValues L C :=
  ⟨C, hC, C.dominates_self, Equiv.refl _, 1, isLogJacobianMatrix_refl L C, by simp⟩

/-- **Fullness as an infimum** (Definition 20.1.6). The subfield `L` is full exactly when some monomial chart `C` of `L` has a positive infimum of `|logJac(C, C')|` over the monomial charts `C'` of `L` that dominate `C`. -/
theorem isFull_iff_sInf_pos :
    IsFull L ↔ ∃ C : Chart k κ, IsMonomialChart L C ∧ 0 < sInf (logJacValues L C) := by
  constructor
  · rintro ⟨C, hC, ε, hε, hle⟩
    refine ⟨C, hC, hε.trans_le (le_csInf ⟨1, one_mem_logJacValues hC⟩ ?_)⟩
    rintro _ ⟨C', hC', hD, e, M, hM, rfl⟩
    exact hle C' hC' hD e M hM
  · rintro ⟨C, hC, hpos⟩
    refine ⟨C, hC, _, hpos, fun C' hC' hD e M hM => csInf_le (OrderBot.bddBelow _) ?_⟩
    exact ⟨C', hC', hD, e, M, hM, rfl⟩

end Full

section GroupLaw

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A move by an isometric automorphism is isometric on `L`: if `g` moves `Q` by `a'` to `Q'`, then `|Q'(f)| = |f|` and `|Q(f)| = |f|` for `f ∈ L`. -/
theorem Moves.absVal_eq {Q Q' : HahnSeries ℝ κ → HahnSeries ℝ κ} {a' : Fin N → HahnSeries ℝ κ}
    (h : Moves L a g Q a' Q') (hg : IsIsometric g) {f : HahnSeries ℝ κ} (hf : f ∈ L) :
    absVal (Q' f) = absVal f ∧ absVal (Q f) = absVal f := by
  obtain ⟨j, hj, hjQ, -, hQ'⟩ := h
  exact ⟨by rw [hQ' f hf, hj, hg], by rw [← hjQ f hf, hj]⟩

/-- Two maps that agree in absolute value on `L` are near in one order exactly when they are near in the other. -/
theorem areNear_comm_of_absVal_eq {Q Q' : HahnSeries ℝ κ → HahnSeries ℝ κ}
    (h : ∀ f ∈ L, absVal (Q f) = absVal (Q' f)) : AreNear L Q Q' ↔ AreNear L Q' Q := by
  constructor <;> rintro ⟨ϑ, hϑ, hle⟩ <;> refine ⟨ϑ, hϑ, fun f hf => ?_⟩
  · rw [Valuation.map_sub_swap, ← h f hf]
    exact hle f hf
  · rw [Valuation.map_sub_swap, h f hf]
    exact hle f hf

/-- **The group law in either direction** (Definition 20.2.7). For an isometric automorphism `g`, the group law can be checked with `Q₂` near `Q₃` in place of `Q₃` near `Q₂`. -/
theorem hasGroupLaw_iff_areNear_symm (hg : IsIsometric g) :
    HasGroupLaw L a g ↔ ∃ c : Fin N → HahnSeries ℝ κ, (∀ i, c i ∈ L) ∧ (∀ i, absVal (c i) ≤ 1) ∧
      ∀ a' a'' : Fin N → HahnSeries ℝ κ, IsGaussTuple L (Sum.elim a' a'') (fun _ => 1) →
        ∀ Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ, Moves L a g id a' Q₁ →
          Moves L a g Q₁ a'' Q₂ → Moves L a g id (fun i => a' i + a'' i + c i * a' i * a'' i) Q₃ →
            AreNear L Q₂ Q₃ := by
  have key : ∀ (c a' a'' : Fin N → HahnSeries ℝ κ) (Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ),
      Moves L a g Q₁ a'' Q₂ → Moves L a g id (fun i => a' i + a'' i + c i * a' i * a'' i) Q₃ →
        (AreNear L Q₃ Q₂ ↔ AreNear L Q₂ Q₃) := fun c a' a'' Q₁ Q₂ Q₃ h₂ h₃ =>
    areNear_comm_of_absVal_eq fun f hf =>
      ((h₃.absVal_eq hg hf).1).trans ((h₂.absVal_eq hg hf).1).symm
  constructor
  · rintro ⟨c, hcL, hc1, h⟩
    exact ⟨c, hcL, hc1, fun a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃ =>
      (key c a' a'' Q₁ Q₂ Q₃ h₂ h₃).1 (h a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃)⟩
  · rintro ⟨c, hcL, hc1, h⟩
    exact ⟨c, hcL, hc1, fun a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃ =>
      (key c a' a'' Q₁ Q₂ Q₃ h₂ h₃).2 (h a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃)⟩

end GroupLaw

section HensClosure

/-- A Hensel closed subring that contains the subalgebra `A` contains its local ring `R_A`: for `f = x / s` with `|s| = 1`, the ring contains `s⁻¹`. -/
theorem IsHenselClosed.localRing_subset {A : Subalgebra k (HahnSeries ℝ κ)}
    {H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H) (hA : (A : Set (HahnSeries ℝ κ)) ⊆ H) :
    (localRing A : Set (HahnSeries ℝ κ)) ⊆ H := by
  intro f hf
  obtain ⟨x, hx, s, hs, h1, rfl⟩ := mem_localRing.1 hf
  rw [div_eq_mul_inv]
  exact H.mul_mem (hA hx) (hH.1 s (hA hs) h1)

/-- If `D ⊆ D' ⊆ Hens(D)`, then `Hens(D') = Hens(D)` (Lemma 20.2.6(a) and (c)). -/
theorem hensClosure_eq_of_le {D D' : Subring (HahnSeries ℝ κ)} (h : D ≤ D')
    (h' : D' ≤ hensClosure D) : hensClosure D' = hensClosure D :=
  le_antisymm (hensClosure_le h' (isHenselClosed_hensClosure D)) (hensClosure_mono h)

/-- The Hensel closure of the local ring `R_B` of a subalgebra `B` is the Hensel closure of `B`. -/
theorem hensClosure_localRing (B : Subalgebra k (HahnSeries ℝ κ)) :
    hensClosure (localRing B).toSubring = hensClosure B.toSubring :=
  hensClosure_eq_of_le (fun _ hx => Monomialization.mem_localRing_of_mem hx)
    ((isHenselClosed_hensClosure _).localRing_subset fun _ hx =>
      le_hensClosure B.toSubring hx)

/-- The subalgebra generated by a subalgebra `A` and a set `S` is, as a ring, generated by `A` and `S`. -/
theorem toSubring_adjoin_union (A : Subalgebra k (HahnSeries ℝ κ)) (S : Set (HahnSeries ℝ κ)) :
    (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ S)).toSubring =
      Subring.closure ((A : Set (HahnSeries ℝ κ)) ∪ S) := by
  rw [Algebra.adjoin_eq_ring_closure, Set.union_eq_right.2]
  rintro _ ⟨c, rfl⟩
  exact Or.inl (A.algebraMap_mem c)

/-- **`H(C, a)` from the affine model** (Definition 20.2.5). For a chart `C` with affine model `A`, the ring `H(C, a) = Hens(R_A[a])` is the Hensel closure of `A[a]`. -/
theorem chartHensel_eq_hensClosure_model (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    chartHensel C a =
      (hensClosure (Subring.closure ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :
        Set (HahnSeries ℝ κ)) := by
  have hle : Subring.closure ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤
      Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) :=
    Subring.closure_mono (Set.union_subset_union_left _ fun _ hx =>
      Monomialization.mem_localRing_of_mem hx)
  have hH := isHenselClosed_hensClosure
    (Subring.closure ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hR : (C.ring : Set (HahnSeries ℝ κ)) ⊆
      hensClosure (Subring.closure ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :=
    hH.localRing_subset fun _ hx =>
      le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  have hge : Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤
      hensClosure (Subring.closure ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :=
    Subring.closure_le.2 (Set.union_subset hR fun _ hx =>
      le_hensClosure _ (Subring.subset_closure (Or.inr hx)))
  unfold chartHensel
  rw [hensClosure_eq_of_le hle hge]

/-- **`H(C, a)` as the Hensel closure of a local ring** (Definition 20.2.5). For a chart `C` with affine model `A`, the ring `H(C, a)` is the Hensel closure of the local ring of `A[a]` at its centre. -/
theorem chartHensel_eq_hensClosure_localRing (C : Chart k κ) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) :
    chartHensel C a = (hensClosure (localRing (Algebra.adjoin k
      ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a))).toSubring : Set (HahnSeries ℝ κ)) := by
  rw [hensClosure_localRing, toSubring_adjoin_union, chartHensel_eq_hensClosure_model]

end HensClosure

end Singularity.Charts
