/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ConfigurationPush
import Singularity.Charts.Proof.HenselRootLift
import Singularity.Charts.Proof.Push
import Singularity.Charts.Proof.PushGaussLater
import Singularity.Charts.Proof.SwapFrame
import Singularity.Charts.Proof.TightPair

/-!
# The corank of the ground field drops under a push

A push of a configuration `X` replaces the ground field `K₀` by its image `Q(K₀)`. When the core
conditions of the push hold and the flows of `X` are isometric, `cork Q(K₀) < cork K₀`.

## Main statements

* `Charts.delta_algHull_adjoinTuple_add_trdeg_le`: `δ(E(x)^alg / E^alg) + trdeg E ≤ trdeg E(x)`.
* `Charts.corank_le_corank_adjoinTuple`: adjoining a finite tuple does not lower the corank.
* `Charts.Configuration.field_eq_adjoinTuple`: `Q(K) = Q(K₀)(Q(T))`.
* `Charts.Configuration.pushK₀_eq_fieldRange`: `Q(K₀)` is the image of `K₀` under `Q`.
* `Charts.Configuration.pushField_eq`: the later field `Q(K₀)(Q(T), u)` is `Q(K(u))`.
* `Charts.Configuration.PushData.corank_laterK₀_lt`: `cork Q(K₀) < cork K₀`.

## The proofs

One element `w` raises `δ` of the algebraic hulls by `0` if it is algebraic and by at most `1`
otherwise, while it raises `trdeg` by `0` or `1` accordingly. Since `δ(E(x)/E) = rr(E(x)/E) +
s(E(x)/E)` is the growth of `rr + s`, the corank of `E(x)` is at least that of `E`. For a push,
`Q(K) = Q(K₀)(Q(T))`, so `cork Q(K₀) ≤ cork Q(K) < cork K = cork K₀`.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- One step of `delta_algHull_adjoinTuple_add_trdeg_le`: adjoining `w` to `G ⊇ E`. -/
private theorem delta_algHull_adjoinOne_add_trdeg_le [IsAlgClosed κ]
    {E G : IntermediateField k Ω} (hG : Algebra.trdeg k G < ℵ₀) (hEG : E ≤ G) (w : Ω)
    (ih : delta (algHull E) (algHull G) + Algebra.trdeg k E ≤ Algebra.trdeg k G) :
    delta (algHull E) (algHull (adjoinOne G w)) + Algebra.trdeg k E ≤
      Algebra.trdeg k (adjoinOne G w) := by
  rw [delta_algHull_adjoinOne_add hG (algHull_mono hEG), ← algHull_adjoinOne_algHull G,
    add_right_comm]
  by_cases hw : IsAlgebraic G w
  · rw [delta_algHull_adjoinOne_of_mem (mem_algHull.2 hw), add_zero,
      trdeg_adjoinOne_of_isAlgebraic hw]
    exact ih
  · rw [trdeg_adjoinOne_of_transcendental hw]
    exact add_le_add ih (delta_algHull_adjoinOne_le_one hG w)

/-- **Relative Abhyankar for a finite tuple.** `δ(E(x)^alg / E^alg) + trdeg_k E ≤ trdeg_k E(x)`
when `trdeg_k E` is finite. -/
theorem delta_algHull_adjoinTuple_add_trdeg_le [IsAlgClosed κ] {E : IntermediateField k Ω}
    (hE : Algebra.trdeg k E < ℵ₀) {ι : Type*} [Finite ι] (x : ι → Ω) :
    delta (algHull E) (algHull (adjoinTuple E x)) + Algebra.trdeg k E ≤
      Algebra.trdeg k (adjoinTuple E x) := by
  induction ι using Finite.induction_empty_option with
  | @of_equiv ι₁ ι₂ e ih =>
    have h := ih (x ∘ e)
    rwa [show adjoinTuple E (x ∘ e) = adjoinTuple E x by
      simp only [adjoinTuple, e.surjective.range_comp]] at h
  | h_empty =>
    have h0 := delta_algHull (algHull E)
    rw [algHull_algHull] at h0
    refine le_of_eq ?_
    rw [adjoinTuple_of_isEmpty, h0, zero_add]
  | @h_option ι _ ih =>
    have hG := trdeg_algHull_adjoinTuple_lt_aleph0 hE (x ∘ some)
    rw [trdeg_eq_of_isAlgebraic (le_algHull (adjoinTuple E (x ∘ some)))
      fun _ hy => mem_algHull.1 hy] at hG
    rw [adjoinTuple_option]
    exact delta_algHull_adjoinOne_add_trdeg_le hG (le_adjoinTuple E _) (x none) (ih (x ∘ some))

/-- From `a + b = c` with `c` finite, `a`, `b` and `c` are the natural numbers `m`, `n`, `m + n`. -/
private theorem exists_nat_of_add_eq {a b c : Cardinal} (hc : c < ℵ₀) (h : a + b = c) :
    ∃ m n : ℕ, a = m ∧ b = n ∧ c = (m + n : ℕ) := by
  obtain ⟨m, rfl⟩ := lt_aleph0.1 ((le_self_add.trans_eq h).trans_lt hc)
  obtain ⟨n, rfl⟩ := lt_aleph0.1 ((le_add_self.trans_eq h).trans_lt hc)
  exact ⟨m, n, rfl, rfl, by rw [← h, Nat.cast_add]⟩

/-- **Adjoining a finite tuple does not lower the corank**, when `trdeg_k E` is finite. -/
theorem corank_le_corank_adjoinTuple [IsAlgClosed κ] {E : IntermediateField k Ω}
    (hE : Algebra.trdeg k E < ℵ₀) {ι : Type*} [Finite ι] (x : ι → Ω) :
    corank E ≤ corank (adjoinTuple E x) := by
  have hEM := le_adjoinTuple E x
  have hMa := trdeg_algHull_adjoinTuple_lt_aleph0 hE x
  have hM := hMa
  rw [trdeg_eq_of_isAlgebraic (le_algHull (adjoinTuple E x)) fun _ hy => mem_algHull.1 hy] at hM
  -- `δ(E(x)/E) = δ(E(x)^alg / E^alg)`.
  have h1 := delta_add hEM (le_algHull (adjoinTuple E x)) hMa
  have h2 := delta_add (le_algHull E) (algHull_mono hEM) hMa
  rw [delta_algHull (adjoinTuple E x), add_zero] at h1
  rw [delta_algHull E, zero_add, ← h1] at h2
  have h3 := delta_algHull_adjoinTuple_add_trdeg_le hE x
  rw [h2] at h3
  -- Pass to natural numbers.
  obtain ⟨hrM, hsM⟩ := ratRank_lt_aleph0_of_trdeg hM
  obtain ⟨a, b, ha, hb, hab⟩ := exists_nat_of_add_eq hrM (ratRank_add_relRatRank hEM)
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_nat_of_add_eq hsM (residueTrdeg_add_relResidueTrdeg hEM)
  obtain ⟨t, ht⟩ := lt_aleph0.1 hE
  obtain ⟨t', ht'⟩ := lt_aleph0.1 hM
  rw [delta, hb, hd, ht, ht', lift_natCast] at h3
  norm_cast at h3
  unfold corank
  rw [ha, hc, ht, hab, hcd, ht']
  simp only [toNat_natCast]
  omega

namespace Configuration

section View

variable {X : Configuration k κ} {p : ℕ} {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
  {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
  {R : Tower.TowerData p X.field X.a FF ℓA} (V : Descent.PushView R)

/-- `Q` on `K` is the function `pushFun Q`. -/
theorem QK_eq_pushFun (f : X.field) : V.QK f = pushFun V.Q f := by
  rw [pushFun_of_mem V.Q (le_adjoinTuple _ _ f.2)]
  rfl

/-- **The image of `K` is `Q(K₀)(Q(T))`.** -/
theorem field_eq_adjoinTuple :
    V.field = adjoinTuple (X.pushK₀ V.Q) fun i => pushFun V.Q (X.T i) := by
  refine le_antisymm (fieldRange_le_of_forall_mem (S := (X.K₀ : Set Ω) ∪ Set.range X.T) V.QK
    fun f hf => ?_) (IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_))
  · show V.QK f ∈ _
    rw [QK_eq_pushFun V f]
    rcases hf with hf | ⟨i, hi⟩
    · exact le_adjoinTuple (X.pushK₀ V.Q) _
        (IntermediateField.subset_adjoin k (pushFun V.Q '' (X.K₀ : Set Ω)) ⟨_, hf, rfl⟩)
    · exact (congrArg (fun y => pushFun V.Q y ∈
        adjoinTuple (X.pushK₀ V.Q) fun i => pushFun V.Q (X.T i)) hi).mp (mem_adjoinTuple _ _ i)
  · intro y hy
    refine (IntermediateField.adjoin_le_iff.2 ?_ : X.pushK₀ V.Q ≤ V.field) hy
    rintro _ ⟨y, hy, rfl⟩
    exact SetLike.mem_coe.2
      (AlgHom.mem_fieldRange.2 ⟨⟨y, le_adjoinTuple X.K₀ X.T hy⟩, QK_eq_pushFun V _⟩)
  · rintro _ ⟨i, rfl⟩
    exact SetLike.mem_coe.2
      (AlgHom.mem_fieldRange.2 ⟨⟨X.T i, mem_adjoinTuple X.K₀ X.T i⟩, QK_eq_pushFun V _⟩)

/-- `Q(K₀)` is the image of `K₀` under `Q`. -/
theorem pushK₀_eq_fieldRange :
    X.pushK₀ V.Q = (V.QK.comp (IntermediateField.inclusion
      (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field))).fieldRange := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact SetLike.mem_coe.2 (AlgHom.mem_fieldRange.2
      ⟨⟨y, hy⟩, QK_eq_pushFun V ⟨y, le_adjoinTuple X.K₀ X.T hy⟩⟩)
  · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact (congrArg (· ∈ X.pushK₀ V.Q) (QK_eq_pushFun V ⟨f, le_adjoinTuple X.K₀ X.T f.2⟩)).mpr
      (IntermediateField.subset_adjoin k (pushFun V.Q '' (X.K₀ : Set Ω)) ⟨(f : Ω), f.2, rfl⟩)

/-- **The later field.** On a push, the later field `Q(K₀)(Q(T), u)` is the image `Q(K(u))`. -/
theorem pushField_eq (hV : V.IsPushCoreView) : X.pushField V.Q = V.Q.fieldRange := by
  rw [hV.fieldRange_Q, pushField, pushT, adjoinTuple_snoc, ← field_eq_adjoinTuple V]
  exact adjoinTuple_congr_range (by rw [Set.range_const, Set.range_unique]; rfl)

end View

namespace PushData

variable {X : Configuration k κ} (P : X.PushData)

/-- `Q` on `K` is the function `pushFun Q`. -/
theorem QK_eq_pushFun (f : X.field) : P.V.QK f = pushFun P.V.Q f :=
  Configuration.QK_eq_pushFun P.V f

/-- **The image of `K` is `Q(K₀)(Q(T))`.** -/
theorem field_eq_adjoinTuple :
    P.V.field = adjoinTuple P.laterK₀ fun i => pushFun P.V.Q (X.T i) :=
  Configuration.field_eq_adjoinTuple P.V

/-- `Q(K₀)` is the image of `K₀` under `Q`. -/
theorem laterK₀_eq_fieldRange :
    P.laterK₀ = (P.V.QK.comp (IntermediateField.inclusion
      (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field))).fieldRange :=
  pushK₀_eq_fieldRange P.V

/-- **The corank of the ground field drops.** If the core conditions of the push hold and the
flows of `X` are isometric, then `cork Q(K₀) < cork K₀`. -/
theorem corank_laterK₀_lt [IsAlgClosed κ] {G : (Ω ≃+* Ω) → Prop} {n : ℕ}
    (hX : X.IsConfiguration G n) (hG : ∀ g, G g → IsIsometric g) (hP : P.V.IsPushCoreView) :
    Monomialization.corank P.laterK₀ < Monomialization.corank X.K₀ := by
  have hE : Algebra.trdeg k P.laterK₀ < ℵ₀ := by
    rw [P.laterK₀_eq_fieldRange, trdeg_fieldRange]
    exact trdeg_lt_aleph0_of_fg hX.fg
  have h1 := (corank_le_corank_adjoinTuple hE fun i => pushFun P.V.Q (X.T i)).trans_eq
    (congrArg Monomialization.corank P.field_eq_adjoinTuple.symm)
  exact h1.trans_lt (hP.corank_lt.trans_eq (hX.corank_eq.symm.trans (hX.corank_eq_corank_K₀ hG)))

end PushData

end Configuration

end

end Singularity.Charts
