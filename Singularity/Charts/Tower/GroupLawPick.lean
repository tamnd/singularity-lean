/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ModelLarge
import Singularity.Charts.Proof.ColumnRank
import Singularity.Charts.Proof.GaussHull
import Singularity.Charts.Proof.GroupLawNear
import Singularity.Charts.Proof.PushHenselization
import Singularity.Charts.Proof.SwapAssembly
import Singularity.Charts.Tower.StableTower
import Singularity.Charts.Tower.ThetaError

/-!
# The group-law data of an isometric family

An isometric family `Φ` over `(K, a)` with a group law moves the inclusion of `K` by a Gauss pair
`(a', a'')` twice, first by `a'` and then by `a''`, and once by the group-law tuple
`a' + a'' + c a' a''`. This file picks such a pair together with the three moves, a ratio `ϑ < 1`
by which the second and the third move are near on `K`, and records that both of them take values
in the henselization of `K(a', a'')`.

## Main definitions

* `Tower.GroupLawPick`: the group-law data of one isometric family.

## Main results

* `Bridge.IsometricFamily.Moves.mem_henselization`: a move of `Q` by `b` takes values in the
  henselization of `Q(K)(b)`.
* `Bridge.IsometricFamily.nonempty_groupLawPick`: in a large model the group-law data of a family
  with a group law exist.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- An automorphism `g` of `Ω` that is the `k`-embedding `Q` on `K` and sends `w` to `w'` maps
`K(w)` onto `Q(K)(w')`. -/
theorem image_adjoinTuple_of_agree {g : Ω ≃+* Ω} {Q : K →ₐ[k] Ω} (hgK : ∀ f : K, g f = Q f)
    {ι : Type*} {w w' : ι → Ω} (hw : ∀ i, g (w i) = w' i) :
    g '' (adjoinTuple K w : Set Ω) = adjoinTuple Q.fieldRange w' := by
  have hk : ∀ r : k, g (algebraMap k Ω r) = algebraMap k Ω r := fun r => by
    have h := hgK (algebraMap k K r)
    rwa [AlgHom.commutes, IntermediateField.coe_algebraMap_apply] at h
  let e : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := g) hk
  have hKe : K.map (e : Ω →ₐ[k] Ω) = Q.fieldRange := by
    ext y
    rw [IntermediateField.mem_map, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hgK ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, hgK x⟩
  have hmap : (adjoinTuple K w).map (e : Ω →ₐ[k] Ω) = adjoinTuple Q.fieldRange w' := by
    rw [adjoinTuple, adjoinTuple, IntermediateField.adjoin_map, Set.image_union,
      ← IntermediateField.coe_map, hKe, ← Set.range_comp]
    exact congrArg (fun x => IntermediateField.adjoin k ((Q.fieldRange : Set Ω) ∪ Set.range x))
      (funext hw)
  have h := congrArg (fun F : IntermediateField k Ω => (F : Set Ω)) hmap
  rwa [IntermediateField.coe_map] at h

namespace Bridge.IsometricFamily

/-- A move of the point `Q` by `b` takes its values in the henselization of `Q(K)(b)`: the
automorphism `j` of the move maps `K(a)` onto `Q(K)(b)`, hence their henselizations onto each
other, and the flow of `Φ` keeps `K` in the henselization of `K(a)`. -/
theorem Moves.mem_henselization {Φ : IsometricFamily K a} {b : Bool} {w : Fin N → Ω}
    {Q Q' : K →ₐ[k] Ω} (h : Φ.Moves b w Q Q') (f : K) :
    Q' f ∈ henselization (adjoinTuple Q.fieldRange w) := by
  obtain ⟨j, hj, hjQ, hjw, hQ'⟩ := h
  have hjK : ∀ x : K, j x = Q x := fun x => by
    rw [hjQ x x.2]
    simp only [ofAmbient_coe]
  rw [← _root_.Singularity.Charts.image_henselization hj (image_adjoinTuple_of_agree hjK hjw)]
  refine ⟨Φ.flow b f, (Φ.isLetter_flow b).2 f, ?_⟩
  have h' := hQ' f f.2
  simp only [ofAmbient_coe] at h'
  exact h'.symm

end Bridge.IsometricFamily

namespace Tower

/-- The group-law data of one isometric family `Φ` over `(K, a)`: a twist `c` with entries in `K`
of absolute value at most `1`, a Gauss pair `(a', a'')` of radius `1` over `K`, the three moves of
`g` from the inclusion of `K` by `a'`, then by `a''`, and by `a' + a'' + c a' a''`, a ratio `ϑ < 1`
bounding `|Q₂ f - Q₃ f| / |f|` on `K`, and the values of `Q₂`, `Q₃` in the henselization of
`K(a', a'')`. -/
structure GroupLawPick (Φ : Bridge.IsometricFamily K a) where
  (c a' a'' : Fin N → Ω)
  (Q₁ Q₂ Q₃ : K →ₐ[k] Ω)
  ϑ : ℝ≥0
  c_mem : ∀ i, c i ∈ K
  c_le : ∀ i, absVal (c i) ≤ 1
  gauss : IsGaussTuple K (Fin.append a' a'') 1
  moves₁ : Φ.Moves true a' K.val Q₁
  moves₂ : Φ.Moves true a'' Q₁ Q₂
  moves₃ : Φ.Moves true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃
  ϑ_lt : ϑ < 1
  near : ∀ f : K, absVal (Q₂ f - Q₃ f) ≤ ϑ * absVal (f : Ω)
  hens : ∀ f : K, Q₂ f ∈ henselization (adjoinTuple K (Fin.append a' a'')) ∧
    Q₃ f ∈ henselization (adjoinTuple K (Fin.append a' a''))

end Tower

/-- **The group-law data exist.** In a large model, for a function field `K`, a Gauss tuple `a`
of radius `1` and a family `Φ` with a group law, take a Gauss pair `(a', a'')` of radius `1` over
`K`. The family moves the inclusion of `K` by `a'` and by the group-law tuple, and moves the first
move by `a''`, since `a''` stays a Gauss tuple over the algebraic hull of `K(a')`, where the first
move takes its values. The group law makes the second and third move near, and both take values in
the henselization of `K(a', a'')`. -/
theorem Bridge.IsometricFamily.nonempty_groupLawPick {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : Monomialization.IsFunctionFieldIn K) (ha : IsGaussTuple K a 1)
    (Φ : Bridge.IsometricFamily K a) (hΦ : Φ.IsGroupLaw) : Nonempty (Tower.GroupLawPick Φ) := by
  obtain ⟨c, hc, hc1, hlaw⟩ := hΦ
  have hKt : Algebra.trdeg k K ≤ ℵ₀ := (Monomialization.trdeg_lt_aleph0_of_fg hK.1).le
  have hκ : IsLarge k κ := isLarge_model (p := p) h0 h1
  obtain ⟨a', a'', hpair⟩ := exists_isGaussTuple_sumElim h0 h1 hKt N
  have hval : IsPt K.val := fun _ => rfl
  have hfr : K.val.fieldRange = K := IntermediateField.fieldRange_val K
  -- The first move, by `a'`, and the third move, by the group-law tuple.
  obtain ⟨Q₁, h₁⟩ := Φ.exists_moves_of_gauss hκ hKt ha true (a' := a') hval fun R =>
    hpair.inl_of_sumElim_one.absVal_eval₂_eq_gaussNorm hval (fun x => le_algHull K x.2) R
  obtain ⟨Q₃, h₃⟩ := Φ.exists_moves_of_gauss hκ hKt ha true
      (a' := fun i => a' i + a'' i + c i * a' i * a'' i) hval fun R =>
    (hpair.groupLaw hc hc1).absVal_eval₂_eq_gaussNorm hval (fun x => le_algHull K x.2) R
  -- The second move: `Q₁` takes values in the henselization of `K(a')`.
  have hQ₁ : ∀ x : K, Q₁ x ∈ henselizationField (adjoinTuple K a') := fun x => by
    have hx := h₁.mem_henselization x
    rwa [hfr, ← coe_henselizationField] at hx
  obtain ⟨Q₂, h₂⟩ := Φ.exists_moves_of_gauss hκ hKt ha true (a' := a'') h₁.isPt fun R =>
    hpair.sumElim_one.of_sumElim.absVal_eval₂_eq_gaussNorm h₁.isPt
      (fun x => henselizationField_le_algHull _ (hQ₁ x)) R
  -- The group law.
  obtain ⟨ϑ, hϑ, hnear⟩ := hlaw a' a'' hpair _ _ _ (Tower.moves_id_of_val (g := Φ.g) h₁) h₂
    (Tower.moves_id_of_val (g := Φ.g) h₃)
  -- The henselization of `A = K(a', a'')` holds the values of `Q₂` and `Q₃`.
  set A := adjoinTuple K (Fin.append a' a'')
  have hAH := le_henselizationField A
  have hsub : ∀ F, F ≤ henselizationField A → henselization F ⊆ henselization A :=
    fun F hF x hx => by
      rw [← coe_henselizationField] at hx
      rw [← henselization_eq_of_le hAH le_rfl, ← coe_henselizationField]
      exact henselizationField_mono hF hx
  have hKA : K ≤ A := le_adjoinTuple K _
  have hA' : ∀ i, a' i ∈ A := fun i => by
    simpa using mem_adjoinTuple K (Fin.append a' a'') (Fin.castAdd N i)
  have hA'' : ∀ i, a'' i ∈ A := fun i => by
    have h := mem_adjoinTuple K (Fin.append a' a'') (Fin.natAdd N i)
    rwa [Fin.append_right] at h
  have hQ₁A : Q₁.fieldRange ≤ henselizationField A := by
    intro y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact henselizationField_mono (adjoinTuple_le_of hKA hA') (hQ₁ x)
  have hgl : ∀ i, a' i + a'' i + c i * a' i * a'' i ∈ A := fun i =>
    add_mem (add_mem (hA' i) (hA'' i)) (mul_mem (mul_mem (hKA (hc i)) (hA' i)) (hA'' i))
  refine ⟨⟨c, a', a'', Q₁, Q₂, Q₃, ϑ, hc, hc1, ?_, h₁, h₂, h₃, hϑ, fun f => ?_, fun f => ?_⟩⟩
  · have he : Sum.elim a' a'' ∘ finSumFinEquiv.symm = Fin.append a' a'' := by
      funext i
      induction i using Fin.addCases with
      | left i => simp
      | right i =>
        simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
          Fin.append_right]
    have h' := hpair.comp (finSumFinEquiv (m := N) (n := N)).symm.injective
    rw [he] at h'
    exact h'
  · have hf := hnear f f.2
    simp only [ofAmbient_coe] at hf
    rwa [show absVal (Q₃ f) = absVal (f : Ω) from h₃.isPt f] at hf
  · have h3 := h₃.mem_henselization f
    rw [hfr] at h3
    exact ⟨hsub _ (adjoinTuple_le_of hQ₁A fun i => hAH (hA'' i)) (h₂.mem_henselization f),
      hsub _ (adjoinTuple_le_of (hKA.trans hAH) fun i => hAH (hgl i)) h3⟩

end Singularity.Charts
