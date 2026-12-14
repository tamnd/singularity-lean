/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Immediate
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The size of an immediate subfield

This file is item F26-1e2 of the plan for Statement F (issue #1434). Let `v` be a valuation of rank at most one on a field `E`, and let `F ≤ L` be subfields of `E` with `L` immediate over `F`. Then `#L ≤ (#F ⊔ ℵ₀) ^ ℵ₀`. In the level towers of Section 19.3 (`Singularity.Model.LevelTower`), this bounds the size of the spherically complete immediate field `K'` of `Singularity.exists_isSphericallyComplete_isImmediateSubfield`, which is built by Zorn's lemma, so that the field `KK` is a small set of a big extension chosen afterwards.

## Main results

* `Singularity.cardinalMk_le_of_isImmediateSubfield`: if `L` is immediate over `F ≤ L`, then `#L ≤ (#F ⊔ ℵ₀) ^ ℵ₀`.

## The proof

Fix `x ∈ L`. Define `s_α ∈ L` for the ordinals `α` by transfinite recursion. Set `s_0 = 0` and `s_(α+1) = s_α + y_α`, where `y_α ∈ F` is a fixed choice with `|x - s_α - y_α| < |x - s_α|` when `s_α ≠ x`, and `y_α = 0` when `s_α = x`. Then `|s_(α+2) - s_(α+1)| = |x - s_(α+1)|`. At a limit `λ`, let `s_λ` be a fixed choice in the set of the points of `L` in all the balls `B(s_(β+1), |s_(β+2) - s_(β+1)|)` with `β < λ`. This set depends on the earlier `s_β` alone, and it contains `x`, so `|x - s_λ| ≤ |x - s_(β+1)|` for `β < λ`. Hence `|x - s_α|` decreases, and strictly while `s_α ≠ x`. A strictly decreasing family of reals indexed by all ordinals cannot exist, so `s_γ = x` for a least `γ`. Rationals between `|x - s_(β+1)|` and `|x - s_β|` for `β < γ` are distinct, so `γ` is a countable ordinal. By induction, `γ` and the family `(y_β)_(β < γ)` determine the `s_α` for `α ≤ γ`, hence `x = s_γ`. Encoding `γ < ω₁` by a sequence of booleans, as `ℵ₁ ≤ 2 ^ ℵ₀`, and the family `(y_β)` by a sequence in `F` along an injection of `{β | β < γ}` into `ℕ`, gives an injection of `L` into a set of size `2 ^ ℵ₀ * #F ^ ℵ₀`. No spherical completeness is needed.
-/

open Cardinal NNReal Order Set

universe u

namespace Singularity

namespace ImmediateCard

variable {E : Type u} [Field E] {v : Valuation E ℝ≥0} {F L : Subfield E}

open Classical in
/-- The step of the recursion: an element of `F` within less than `|z|` of `z` when `z ∈ L` is not `0`, and `0` otherwise. -/
noncomputable def step (h : IsImmediateSubfield v F L) (z : E) : F :=
  if hz : z ∈ L ∧ z ≠ 0 then ⟨(h z hz.1 hz.2).choose, (h z hz.1 hz.2).choose_spec.1⟩ else 0

theorem step_lt (h : IsImmediateSubfield v F L) {z : E} (hz : z ∈ L) (hz0 : z ≠ 0) :
    v (z - step h z) < v z := by
  unfold step
  split_ifs with hz'
  · exact (h z hz'.1 hz'.2).choose_spec.2
  · exact absurd ⟨hz, hz0⟩ hz'

theorem step_zero (h : IsImmediateSubfield v F L) : step h 0 = 0 := by
  unfold step
  split_ifs with hz
  · exact absurd rfl hz.2
  · rfl

theorem valuation_step (h : IsImmediateSubfield v F L) {z : E} (hz : z ∈ L) :
    v (step h z : E) = v z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [step_zero, ZeroMemClass.coe_zero]
  · exact Kaplansky.valuation_eq_of_sub_lt v (step_lt h hz hz0)

variable (v L) in
/-- The points of `L` in the balls `B(g(β+1), |g(β+2) - g(β+1)|)` for `β < o`. -/
def limSet (o : Ordinal.{0}) (g : Ordinal.{0} → E) : Set E :=
  {z | z ∈ L ∧ ∀ β < o, v (z - g (β + 1)) ≤ v (g (β + 1 + 1) - g (β + 1))}

variable (v L) in
open Classical in
/-- The limit step of the recursion: a fixed point of `limSet v L o g`, or `0` when it is empty. -/
noncomputable def limStep (o : Ordinal.{0}) (g : Ordinal.{0} → E) : E :=
  if hs : (limSet v L o g).Nonempty then hs.some else 0

theorem limStep_mem (o : Ordinal.{0}) (g : Ordinal.{0} → E) : limStep v L o g ∈ L := by
  unfold limStep
  split_ifs with hs
  · exact hs.some_mem.1
  · exact L.zero_mem

theorem limStep_mem_limSet {o : Ordinal.{0}} {g : Ordinal.{0} → E}
    (hs : (limSet v L o g).Nonempty) : limStep v L o g ∈ limSet v L o g := by
  unfold limStep
  split_ifs
  exact hs.some_mem

/-- The approximations `s_α` of `x`. -/
noncomputable def seq (h : IsImmediateSubfield v F L) (x : E) (o : Ordinal.{0}) : E :=
  Ordinal.limitRecOn o 0 (fun _ s => s + step h (x - s))
    (fun o _ f => limStep v L o (fun β => if hβ : β < o then f β hβ else 0))

/-- The approximations `s_β` for `β < o`, extended by `0`. -/
noncomputable def seqBelow (h : IsImmediateSubfield v F L) (x : E) (o : Ordinal.{0}) :
    Ordinal.{0} → E :=
  fun β => if β < o then seq h x β else 0

variable (h : IsImmediateSubfield v F L) {x : E}

theorem seq_zero : seq h x 0 = 0 := by
  rw [seq, Ordinal.limitRecOn_zero]

theorem seq_add_one (o : Ordinal.{0}) : seq h x (o + 1) = seq h x o + step h (x - seq h x o) := by
  rw [seq, Ordinal.limitRecOn_add_one]
  rfl

theorem seq_limit {o : Ordinal.{0}} (ho : IsSuccLimit o) :
    seq h x o = limStep v L o (seqBelow h x o) := by
  rw [seq, Ordinal.limitRecOn_limit _ _ _ _ ho]
  rfl

theorem add_one_lt_of_isSuccLimit {o β : Ordinal.{0}} (ho : IsSuccLimit o) (hβ : β < o) :
    β + 1 < o :=
  ho.add_one_lt hβ

variable {h}

theorem seq_mem (hFL : F ≤ L) (o : Ordinal.{0}) : seq h x o ∈ L := by
  induction o using Ordinal.limitRecOn with
  | zero => rw [seq_zero]; exact L.zero_mem
  | add_one o ih => rw [seq_add_one]; exact L.add_mem ih (hFL (step h _).2)
  | limit o ho _ => rw [seq_limit h ho]; exact limStep_mem _ _

variable (hFL : F ≤ L) (hx : x ∈ L)
include hFL hx

theorem valuation_sub_seq_add_one_le (o : Ordinal.{0}) :
    v (x - seq h x (o + 1)) ≤ v (x - seq h x o) := by
  rw [seq_add_one, sub_add_eq_sub_sub]
  by_cases h0 : x - seq h x o = 0
  · rw [h0, step_zero, ZeroMemClass.coe_zero, sub_zero]
  · exact (step_lt h (L.sub_mem hx (seq_mem hFL o)) h0).le

theorem valuation_sub_seq_add_one_lt {o : Ordinal.{0}} (hne : seq h x o ≠ x) :
    v (x - seq h x (o + 1)) < v (x - seq h x o) := by
  rw [seq_add_one, sub_add_eq_sub_sub]
  exact step_lt h (L.sub_mem hx (seq_mem hFL o)) (sub_ne_zero.2 hne.symm)

theorem valuation_seq_add_one_sub (o : Ordinal.{0}) :
    v (seq h x (o + 1) - seq h x o) = v (x - seq h x o) := by
  rw [seq_add_one, add_sub_cancel_left]
  exact valuation_step h (L.sub_mem hx (seq_mem hFL o))

theorem mem_limSet {o : Ordinal.{0}} (ho : IsSuccLimit o) : x ∈ limSet v L o (seqBelow h x o) := by
  refine ⟨hx, fun β hβ => ?_⟩
  have h1 := add_one_lt_of_isSuccLimit ho hβ
  have h2 := add_one_lt_of_isSuccLimit ho h1
  simp only [seqBelow, h1, h2, ↓reduceIte]
  rw [valuation_seq_add_one_sub hFL hx]

theorem valuation_sub_seq_limit_le {o β : Ordinal.{0}} (ho : IsSuccLimit o) (hβ : β < o) :
    v (x - seq h x o) ≤ v (x - seq h x (β + 1)) := by
  have hm := limStep_mem_limSet (v := v) (g := seqBelow h x o) ⟨x, mem_limSet (h := h) hFL hx ho⟩
  rw [← seq_limit h ho] at hm
  have h1 := add_one_lt_of_isSuccLimit ho hβ
  have h2 := add_one_lt_of_isSuccLimit ho h1
  have hb := hm.2 β hβ
  simp only [seqBelow, h1, h2, ↓reduceIte] at hb
  rw [valuation_seq_add_one_sub hFL hx] at hb
  calc v (x - seq h x o) = v ((x - seq h x (β + 1)) - (seq h x o - seq h x (β + 1))) := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ max (v (x - seq h x (β + 1))) (v (seq h x o - seq h x (β + 1))) := v.map_sub _ _
    _ ≤ v (x - seq h x (β + 1)) := max_le le_rfl hb

theorem valuation_sub_seq_antitone {o β : Ordinal.{0}} (hβ : β ≤ o) :
    v (x - seq h x o) ≤ v (x - seq h x β) := by
  induction o using Ordinal.limitRecOn generalizing β with
  | zero => rw [nonpos_iff_eq_zero.1 hβ]
  | add_one o ih =>
    rcases hβ.lt_or_eq with hlt | rfl
    · exact (valuation_sub_seq_add_one_le hFL hx o).trans (ih (Order.lt_add_one_iff.1 hlt))
    · exact le_rfl
  | limit o ho _ =>
    rcases hβ.lt_or_eq with hlt | rfl
    · exact (valuation_sub_seq_limit_le hFL hx ho hlt).trans
        (valuation_sub_seq_add_one_le hFL hx β)
    · exact le_rfl

theorem valuation_sub_seq_lt {o β : Ordinal.{0}} (hβ : β < o) (hne : seq h x β ≠ x) :
    v (x - seq h x o) < v (x - seq h x β) :=
  (valuation_sub_seq_antitone hFL hx (Order.add_one_le_of_lt hβ)).trans_lt
    (valuation_sub_seq_add_one_lt hFL hx hne)

theorem exists_seq_eq : ∃ o, seq h x o = x := by
  by_contra hne
  push Not at hne
  refine not_injective_of_ordinal (fun o => v (x - seq h x o)) fun a b hab => ?_
  by_contra hab'
  rcases lt_or_gt_of_ne hab' with hlt | hlt
  · exact (valuation_sub_seq_lt hFL hx hlt (hne a)).ne' hab
  · exact (valuation_sub_seq_lt hFL hx hlt (hne b)).ne hab

omit hFL hx

/-- The stage `γ` at which the approximations reach `x`. -/
noncomputable def stop (h : IsImmediateSubfield v F L) (x : E) : Ordinal.{0} :=
  sInf {o | seq h x o = x}

include hFL hx

theorem seq_stop : seq h x (stop h x) = x :=
  csInf_mem (exists_seq_eq hFL hx)

omit hFL hx in
theorem seq_ne_of_lt_stop {β : Ordinal.{0}} (hβ : β < stop h x) : seq h x β ≠ x :=
  fun hb => notMem_of_lt_csInf' (s := {o : Ordinal.{0} | seq h x o = x}) hβ hb

theorem countable_Iio_stop : (Iio (stop h x)).Countable := by
  have hlt : ∀ β : Iio (stop h x),
      (v (x - seq h x (β.1 + 1)) : ℝ) < v (x - seq h x β.1) := fun β =>
    NNReal.coe_lt_coe.2 (valuation_sub_seq_add_one_lt hFL hx (seq_ne_of_lt_stop β.2))
  choose q hq using fun β : Iio (stop h x) => exists_rat_btwn (hlt β)
  have key : ∀ a b : Iio (stop h x), a.1 < b.1 → q b < q a := fun a b hab => by
    have hab' : (v (x - seq h x b.1) : ℝ) ≤ v (x - seq h x (a.1 + 1)) :=
      NNReal.coe_le_coe.2 (valuation_sub_seq_antitone hFL hx (Order.add_one_le_of_lt hab))
    exact_mod_cast ((hq b).2.trans_le hab').trans (hq a).1
  have hinj : Function.Injective q := fun a b hab => by
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hlt
    · exact absurd hab (key a b hlt).ne'
    · exact Subtype.ext heq
    · exact absurd hab (key b a hlt).ne
  exact Set.countable_coe_iff.1 hinj.countable

theorem stop_lt : stop h x < (ℵ₁).ord := by
  rw [Cardinal.lt_ord]
  have hc : #(Iio (stop h x)) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.2 (countable_Iio_stop hFL hx).to_subtype
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le] at hc
  exact hc.trans_lt aleph0_lt_aleph_one

omit hFL hx

open Classical in
/-- A fixed injection of `{β | β < o}` into `ℕ` when this set is countable. -/
noncomputable def index (o : Ordinal.{0}) : Iio o → ℕ :=
  if hc : (Iio o).Countable then (Set.countable_iff_exists_injective.1 hc).choose else fun _ => 0

theorem index_injective {o : Ordinal.{0}} (hc : (Iio o).Countable) : Function.Injective (index o) := by
  unfold index
  split_ifs
  exact (Set.countable_iff_exists_injective.1 hc).choose_spec

/-- The family `(f β)_(β < o)` as a sequence along `index o`. -/
noncomputable def code (o : Ordinal.{0}) (f : Ordinal.{0} → F) : ℕ → F :=
  Function.extend (index o) (fun β => f β.1) 0

theorem code_index {o β : Ordinal.{0}} (hc : (Iio o).Countable) (f : Ordinal.{0} → F)
    (hβ : β < o) : code o f (index o ⟨β, hβ⟩) = f β :=
  (index_injective hc).extend_apply _ _ ⟨β, hβ⟩

/-- Two points with the same steps below `γ` have the same approximations up to `γ`. -/
theorem seq_eq_of_step_eq {x' : E} {γ : Ordinal.{0}}
    (hs : ∀ β < γ, step h (x - seq h x β) = step h (x' - seq h x' β)) {o : Ordinal.{0}}
    (ho : o ≤ γ) : seq h x o = seq h x' o := by
  induction o using Ordinal.limitRecOn with
  | zero => rw [seq_zero, seq_zero]
  | add_one o ih =>
    have hlt : o < γ := Order.add_one_le_iff.1 ho
    rw [seq_add_one, seq_add_one, hs o hlt, ih hlt.le]
  | limit o hl ih =>
    rw [seq_limit h hl, seq_limit h hl]
    congr 1
    funext β
    simp only [seqBelow]
    split_ifs with hβ
    · exact ih β hβ (hβ.le.trans ho)
    · rfl

/-- The countable ordinals embed into the sequences of booleans, since `ℵ₁ ≤ 2 ^ ℵ₀`. -/
theorem nonempty_embedding : Nonempty (Iio (ℵ₁).ord ↪ (ℕ → Bool)) := by
  refine Cardinal.lift_mk_le'.1 ?_
  simpa [Cardinal.mk_Iio_ordinal] using aleph_one_le_continuum

end ImmediateCard

open ImmediateCard in
/-- **The size of an immediate subfield.** If the subfield `L` of a field `E` with a valuation `v` of rank at most one is immediate over a subfield `F ≤ L`, then `#L ≤ (#F ⊔ ℵ₀) ^ ℵ₀`. -/
theorem cardinalMk_le_of_isImmediateSubfield {E : Type u} [Field E] {v : Valuation E ℝ≥0}
    {F L : Subfield E} (hFL : F ≤ L) (h : IsImmediateSubfield v F L) :
    #L ≤ (#F ⊔ ℵ₀) ^ ℵ₀ := by
  obtain ⟨j⟩ := nonempty_embedding
  let enc : L → (ℕ → Bool) × (ℕ → F) := fun x =>
    (j ⟨stop h x.1, stop_lt hFL x.2⟩, code (stop h x.1) fun β => step h (x.1 - seq h x.1 β))
  have hinj : Function.Injective enc := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ he
    simp only [enc, Prod.mk.injEq] at he
    have hγ : stop h x = stop h x' := congrArg Subtype.val (j.injective he.1)
    have hc := he.2
    rw [hγ] at hc
    have hs : ∀ β < stop h x', step h (x - seq h x β) = step h (x' - seq h x' β) := fun β hβ => by
      have := congrFun hc (index (stop h x') ⟨β, hβ⟩)
      rwa [code_index (countable_Iio_stop hFL hx') _ hβ,
        code_index (countable_Iio_stop hFL hx') _ hβ] at this
    refine Subtype.ext ?_
    change x = x'
    rw [← seq_stop hFL hx, ← seq_stop hFL hx', hγ]
    exact seq_eq_of_step_eq hs le_rfl
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  have hF : ℵ₀ ≤ (#F ⊔ ℵ₀) ^ ℵ₀ := (le_max_right _ _).trans (self_le_power _ one_le_aleph0)
  have h2 : (2 : Cardinal) ^ ℵ₀ ≤ (#F ⊔ ℵ₀) ^ ℵ₀ :=
    power_le_power_right (ofNat_le_aleph0.trans (le_max_right _ _))
  have h3 : #F ^ ℵ₀ ≤ (#F ⊔ ℵ₀) ^ ℵ₀ := power_le_power_right (le_max_left _ _)
  simp only [mk_prod, mk_arrow, mk_fintype, Fintype.card_bool, mk_nat, lift_aleph0,
    lift_id, lift_power, lift_uzero]
  calc _ ≤ (#F ⊔ ℵ₀) ^ ℵ₀ * (#F ⊔ ℵ₀) ^ ℵ₀ := mul_le_mul' (by simpa using h2) h3
    _ = (#F ⊔ ℵ₀) ^ ℵ₀ := mul_eq_self hF

end Singularity
