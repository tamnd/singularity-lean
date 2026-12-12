/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Group

/-!
# Boundary cocycles that are coboundaries

In the proof of Statement C (Section 21.3 of Volume 10), the letters `g` of a datum act on the boundary of a chart through reductions `M_g`, square matrices over the twisted polynomial ring `R{τ}` of the graded residue ring, with the cocycle law `M_{gh} = M_g ḡ(M_h)`. A coordinate change with reduction `A` replaces `M_g` by `A M_g ḡ(A)⁻¹`. This file proves Lemma CB of the cycle exclusion (item P9 of Lemma AB): if one unit `A` has `M_g = A⁻¹ ḡ(A)` for every letter, then the same holds for every element of the group the letters generate, in particular for every word in the letters and their inverses, every word has degree at most `deg A⁻¹ + deg A`, and after the coordinate change by `A` every reduction is `1`.

The file also proves Lemma CM. If the reduction factors through a hom `π`, as P1′ on automorphism orbits gives with `π` the ground motion, then `M_g ḡ(M_h) = M_h h̄(M_g)` whenever `π g` and `π h` commute. So a pair of letters with commuting ground motions cannot carry the witness `E_21(āλτ)`, `E_12(ā′μ)` of an additive cycle.

The statements are pure algebra over a monoid `T` on which a group `G` acts by multiplicative maps. The intended case is `T = Matrix n n S` with `S = R{τ}` and `G` acting on the coefficients; `matrixMulDistribMulAction` supplies that action from an action of `G` on `S` by ring automorphisms. The unit `A` only needs to be invertible in `T`, so the caller chooses the ring: the degree bound is meaningful when `A` and `A⁻¹` have finite degree. Both orders of the cocycle law are covered: `IsCocycle` with coboundaries `A⁻¹ g(A)` and `IsRightCocycle`, the pull-back convention, with coboundaries `g(A) A⁻¹`.
-/

namespace Singularity.Charts.BoundaryCocycle

variable {G T : Type*} [Group G] [Monoid T] [MulDistribMulAction G T]

/-- The action of `g` on the units of `T`. -/
def act (g : G) : Tˣ →* Tˣ := Units.map (MulDistribMulAction.toMonoidHom T g)

@[simp] theorem val_act (g : G) (u : Tˣ) : (act g u : T) = g • (u : T) := rfl

theorem act_mul (g h : G) (u : Tˣ) : act (g * h) u = act g (act h u) := Units.ext (mul_smul g h _)

theorem act_one (u : Tˣ) : act (1 : G) u = u := Units.ext (one_smul G _)

theorem act_inv_act (g : G) (u : Tˣ) : act g⁻¹ (act g u) = u := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- The cocycle law `M (g * h) = M g * g • M h` for reductions with values in the units of `T`. -/
def IsCocycle (M : G → Tˣ) : Prop :=
  ∀ g h : G, (M (g * h) : T) = M g * g • (M h : T)

/-- The cocycle law in the pull-back order, `M (g * h) = g • M h * M g`. -/
def IsRightCocycle (M : G → Tˣ) : Prop :=
  ∀ g h : G, (M (g * h) : T) = g • (M h : T) * M g

/-- `M` is the coboundary `A⁻¹ * g • A` of `A` at `g`. -/
def IsCoboundaryAt (M : G → Tˣ) (A : Tˣ) (g : G) : Prop :=
  (M g : T) = (↑A⁻¹ : T) * g • (A : T)

/-- `M` is the coboundary `g • A * A⁻¹` of `A` at `g`, in the pull-back order. -/
def IsRightCoboundaryAt (M : G → Tˣ) (A : Tˣ) (g : G) : Prop :=
  (M g : T) = g • (A : T) * (↑A⁻¹ : T)

theorem isCocycle_iff {M : G → Tˣ} : IsCocycle M ↔ ∀ g h, M (g * h) = M g * act g (M h) := by
  simp only [IsCocycle, Units.ext_iff, Units.val_mul, val_act]

theorem isRightCocycle_iff {M : G → Tˣ} :
    IsRightCocycle M ↔ ∀ g h, M (g * h) = act g (M h) * M g := by
  simp only [IsRightCocycle, Units.ext_iff, Units.val_mul, val_act]

theorem isCoboundaryAt_iff {M : G → Tˣ} {A : Tˣ} {g : G} :
    IsCoboundaryAt M A g ↔ M g = A⁻¹ * act g A := by
  simp only [IsCoboundaryAt, Units.ext_iff, Units.val_mul, val_act]

theorem isRightCoboundaryAt_iff {M : G → Tˣ} {A : Tˣ} {g : G} :
    IsRightCoboundaryAt M A g ↔ M g = act g A * A⁻¹ := by
  simp only [IsRightCoboundaryAt, Units.ext_iff, Units.val_mul, val_act]

/-- The action commutes with the inverse of a unit. -/
theorem smul_val_inv (g : G) (u : Tˣ) : g • (↑u⁻¹ : T) = ↑(act g u)⁻¹ := by
  rw [← map_inv, val_act]

/-- A cocycle is `1` at `1`. -/
theorem IsCocycle.apply_one {M : G → Tˣ} (hM : IsCocycle M) : M 1 = 1 := by
  have h := isCocycle_iff.1 hM 1 1
  rw [one_mul, act_one] at h
  exact left_eq_mul.1 h

/-- A cocycle in the pull-back order is `1` at `1`. -/
theorem IsRightCocycle.apply_one {M : G → Tˣ} (hM : IsRightCocycle M) : M 1 = 1 := by
  have h := isRightCocycle_iff.1 hM 1 1
  rw [one_mul, act_one] at h
  exact left_eq_mul.1 h

/-- A cocycle at an inverse: `M g⁻¹ = g⁻¹ • (M g)⁻¹`. -/
theorem IsCocycle.apply_inv {M : G → Tˣ} (hM : IsCocycle M) (g : G) :
    M g⁻¹ = act g⁻¹ (M g)⁻¹ := by
  have h := isCocycle_iff.1 hM g g⁻¹
  rw [mul_inv_cancel, hM.apply_one] at h
  rw [← eq_inv_of_mul_eq_one_right h.symm, act_inv_act]

/-- A cocycle in the pull-back order at an inverse. -/
theorem IsRightCocycle.apply_inv {M : G → Tˣ} (hM : IsRightCocycle M) (g : G) :
    M g⁻¹ = act g⁻¹ (M g)⁻¹ := by
  have h := isRightCocycle_iff.1 hM g g⁻¹
  rw [mul_inv_cancel, hM.apply_one] at h
  rw [← eq_inv_of_mul_eq_one_left h.symm, act_inv_act]

/-- Lemma CB1. The coboundaries of one unit form a cocycle. -/
theorem isCocycle_of_isCoboundaryAt {M : G → Tˣ} (A : Tˣ) (hA : ∀ g, IsCoboundaryAt M A g) :
    IsCocycle M := by
  refine isCocycle_iff.2 fun g h => ?_
  rw [isCoboundaryAt_iff.1 (hA _), isCoboundaryAt_iff.1 (hA g), isCoboundaryAt_iff.1 (hA h),
    map_mul, map_inv, act_mul]
  group

/-- Lemma CB2. A cocycle that is the coboundary of one unit `A` on a set of letters is the
coboundary of `A` on the subgroup the letters generate. -/
theorem IsCocycle.isCoboundaryAt_of_mem_closure {M : G → Tˣ} (hM : IsCocycle M) (A : Tˣ)
    {s : Set G} (hs : ∀ g ∈ s, IsCoboundaryAt M A g) {g : G} (hg : g ∈ Subgroup.closure s) :
    IsCoboundaryAt M A g := by
  rw [isCoboundaryAt_iff]
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact isCoboundaryAt_iff.1 (hs x hx)
  | one => rw [hM.apply_one, act_one, inv_mul_cancel]
  | mul x y _ _ hx hy =>
    rw [isCocycle_iff.1 hM, hx, hy, map_mul, map_inv, act_mul]
    group
  | inv x _ hx =>
    rw [hM.apply_inv, hx, map_inv, map_mul, map_inv, act_inv_act]
    group

/-- Lemma CB2 in the pull-back order. -/
theorem IsRightCocycle.isRightCoboundaryAt_of_mem_closure {M : G → Tˣ} (hM : IsRightCocycle M)
    (A : Tˣ) {s : Set G} (hs : ∀ g ∈ s, IsRightCoboundaryAt M A g) {g : G}
    (hg : g ∈ Subgroup.closure s) : IsRightCoboundaryAt M A g := by
  rw [isRightCoboundaryAt_iff]
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact isRightCoboundaryAt_iff.1 (hs x hx)
  | one => rw [hM.apply_one, act_one, mul_inv_cancel]
  | mul x y _ _ hx hy =>
    rw [isRightCocycle_iff.1 hM, hx, hy, map_mul, map_inv, act_mul]
    group
  | inv x _ hx =>
    rw [hM.apply_inv, hx, map_inv, map_mul, map_inv, act_inv_act]
    group

/-- The value of a word in letters `f i` and their inverses: `(i, true)` stands for `f i` and
`(i, false)` for `(f i)⁻¹`, as in `FreeGroup.toWord`. -/
def evalWord {ι : Type*} (f : ι → G) (w : List (ι × Bool)) : G :=
  (w.map fun x => if x.2 then f x.1 else (f x.1)⁻¹).prod

theorem evalWord_mem_closure {ι : Type*} (f : ι → G) (w : List (ι × Bool)) :
    evalWord f w ∈ Subgroup.closure (Set.range f) := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact Subgroup.subset_closure ⟨a.1, rfl⟩
  · exact inv_mem (Subgroup.subset_closure ⟨a.1, rfl⟩)

/-- Lemma CB3. Every word in the letters and their inverses is the coboundary of `A`. -/
theorem IsCocycle.isCoboundaryAt_evalWord {ι : Type*} {M : G → Tˣ} (hM : IsCocycle M) (A : Tˣ)
    (f : ι → G) (hf : ∀ i, IsCoboundaryAt M A (f i)) (w : List (ι × Bool)) :
    IsCoboundaryAt M A (evalWord f w) :=
  hM.isCoboundaryAt_of_mem_closure A (by rintro _ ⟨i, rfl⟩; exact hf i)
    (evalWord_mem_closure f w)

/-- Lemma CB4. For a submultiplicative degree that the action preserves, every element of the
generated subgroup has degree at most `deg A⁻¹ + deg A`, so no word expands. -/
theorem IsCocycle.deg_le_of_mem_closure {M : G → Tˣ} (hM : IsCocycle M) (A : Tˣ)
    {s : Set G} (hs : ∀ g ∈ s, IsCoboundaryAt M A g) (deg : T → ℕ)
    (hmul : ∀ x y : T, deg (x * y) ≤ deg x + deg y)
    (hsmul : ∀ (g : G) (x : T), deg (g • x) = deg x) {g : G} (hg : g ∈ Subgroup.closure s) :
    deg (M g : T) ≤ deg (↑A⁻¹ : T) + deg (A : T) := by
  rw [hM.isCoboundaryAt_of_mem_closure A hs hg, ← hsmul g (A : T)]
  exact hmul _ _

/-- The coordinate change by a unit `B`: `g ↦ B * M g * (g • B)⁻¹`. -/
def gauge (B : Tˣ) (M : G → Tˣ) : G → Tˣ :=
  fun g => B * M g * (act g B)⁻¹

/-- Lemma CB5a. A coordinate change keeps the cocycle law. -/
theorem IsCocycle.isCocycle_gauge {M : G → Tˣ} (hM : IsCocycle M) (B : Tˣ) :
    IsCocycle (gauge B M) := by
  refine isCocycle_iff.2 fun g h => ?_
  simp only [BoundaryCocycle.gauge]
  rw [isCocycle_iff.1 hM, map_mul, map_mul, map_inv, act_mul]
  group

/-- Lemma CB5b. After the coordinate change by `A`, every reduction in the generated subgroup is
`1`. -/
theorem IsCocycle.gauge_eq_one_of_mem_closure {M : G → Tˣ} (hM : IsCocycle M) (A : Tˣ)
    {s : Set G} (hs : ∀ g ∈ s, IsCoboundaryAt M A g) {g : G} (hg : g ∈ Subgroup.closure s) :
    gauge A M g = 1 := by
  rw [BoundaryCocycle.gauge, isCoboundaryAt_iff.1 (hM.isCoboundaryAt_of_mem_closure A hs hg)]
  group

/-- Lemma CB5c. If the coordinate change by `A` makes the reduction at `g` trivial, then `M` is
the coboundary of `A` at `g`. -/
theorem isCoboundaryAt_of_gauge_eq_one {M : G → Tˣ} (A : Tˣ) {g : G} (h : gauge A M g = 1) :
    IsCoboundaryAt M A g := by
  rw [isCoboundaryAt_iff]
  rw [BoundaryCocycle.gauge] at h
  calc M g = A⁻¹ * (A * M g * (act g A)⁻¹) * act g A := by group
    _ = A⁻¹ * act g A := by rw [h, mul_one]

/-- Lemma CB6. Ring automorphisms acting entrywise on square matrices are multiplicative. -/
theorem matrix_smul_mul {n S : Type*} [Fintype n] [Semiring S] [MulSemiringAction G S] (g : G)
    (X Y : Matrix n n S) : g • (X * Y) = g • X * g • Y := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, smul_mul']

/-- The entrywise action on square matrices as a multiplicative action, for use with `letI`. -/
abbrev matrixMulDistribMulAction (n S : Type*) [Fintype n] [DecidableEq n] [Semiring S]
    [MulSemiringAction G S] : MulDistribMulAction G (Matrix n n S) :=
  { (inferInstance : MulAction G (Matrix n n S)) with
    smul_mul := matrix_smul_mul
    smul_one := fun g => by
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp }

section Commuting

variable {Γ : Type*} [Group Γ]

/-- `M` factors through `π`: it takes the same value on elements with the same image. In the proof of Statement C, `π` sends a word to its ground motion, and P1′ on automorphism orbits says that the reduction factors through it. -/
def FactorsThrough (M : G → Tˣ) (π : G →* Γ) : Prop :=
  ∀ g g' : G, π g = π g' → M g = M g'

/-- **Lemma CM.** If `M` factors through `π` and the ground motions `π g` and `π h` commute, then `M_g ḡ(M_h) = M_h h̄(M_g)`: both sides are `M_{gh} = M_{hg}`. -/
theorem IsCocycle.mul_smul_comm_of_commute {M : G → Tˣ} (hM : IsCocycle M) {π : G →* Γ}
    (hπ : FactorsThrough M π) {g h : G} (hgh : Commute (π g) (π h)) :
    (M g : T) * g • (M h : T) = M h * h • (M g : T) := by
  rw [← hM g h, ← hM h g, hπ (g * h) (h * g) (by rw [map_mul, map_mul, hgh.eq])]

/-- Lemma CM in the pull-back order: `ḡ(M_h) M_g = h̄(M_g) M_h`. -/
theorem IsRightCocycle.smul_mul_comm_of_commute {M : G → Tˣ} (hM : IsRightCocycle M)
    {π : G →* Γ} (hπ : FactorsThrough M π) {g h : G} (hgh : Commute (π g) (π h)) :
    g • (M h : T) * M g = h • (M g : T) * M h := by
  rw [← hM g h, ← hM h g, hπ (g * h) (h * g) (by rw [map_mul, map_mul, hgh.eq])]

/-- **Lemma CM, the witness is excluded.** If the reductions of two letters do not satisfy `M_g ḡ(M_h) = M_h h̄(M_g)`, as for the pair `E_21(āλτ)`, `E_12(ā′μ)` with trivial twist, then the ground motions of the letters do not commute. -/
theorem IsCocycle.not_commute_of_ne {M : G → Tˣ} (hM : IsCocycle M) {π : G →* Γ}
    (hπ : FactorsThrough M π) {g h : G}
    (hne : (M g : T) * g • (M h : T) ≠ M h * h • (M g : T)) : ¬ Commute (π g) (π h) :=
  fun hgh => hne (hM.mul_smul_comm_of_commute hπ hgh)

end Commuting

end Singularity.Charts.BoundaryCocycle
