/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.GenericFamily
import Singularity.Charts.Letter.Flow.CoverChange
import Singularity.Charts.Letter.Flow.Defs
import Singularity.Charts.Letter.Flow.WordFamily

/-!
# The flow of the value words at the constants

Part of block B3.4a of round R1 of Statement C (issue #1435). Let `(u, h)` extend a good shape
`sh` equivariantly, and let `α` be tuples of integer constants, read in `κ` at each class `y`
through compatible constants `ι`. The flow `flowOfWords ι h α z y` is the value word of `h y` at
the constants of `y` and at `z`, a permutation of the fibre of `y`, applied to `y` itself.

* `ExtendsEquivariantly.smul_valueWord_apply`: value words move with the group, at tuples where
  `u` does not vanish.
* `ExtendsEquivariantly.valueWord_apply_eq_of_grade_eq`: at two classes with the same graded data
  the value words agree on the common fibre.
* `smulConj`: conjugation by `g` carries the finite rank support group at `y₀` onto the one at
  `g • y₀`.
* `isAdditiveCover_flowConstants`: if the value word at the constants is an additive cover at one
  class, it is one at every class.
* `isFlowOfWords_flowOfWords`: if the value words at the constants are additive covers, the flow
  is a flow of words.

Additivity is the additivity of the cover, and equivariance is the `smul` field of the
extension. Each class is moved by a generic value of `h`, which lies in the range of the cover.
A move that keeps the graded data commutes with the generic values of `h`, by the good shape, so
with the subgroup they generate, which is the range of the cover.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Charts.Letter

universe u

variable {F κ : Type u} [Field F] [Field κ] [Algebra F κ] {𝒜 Y Ξ I : Type*} [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Words.MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I}
  {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

open Words.MoveSystem in
/-- Conjugating by a bijection of fibres that is the action of `g` keeps the finite rank support
groups: the graded-trivial subgroup is normal, and the support moves by `res g`. -/
theorem permCongr_mem_of_smul {y₀ y₁ : Y} (g : 𝒜) (hg : g • y₀ = y₁)
    (Φ : S.Fiber y₀ ≃ S.Fiber y₁) (hΦ : ∀ x, (Φ x).1 = g • x.1)
    {γ : Equiv.Perm (S.Fiber y₀)} (hγ : γ ∈ S.finiteRankSupportSubgroup y₀) :
    Φ.permCongr γ ∈ S.finiteRankSupportSubgroup y₁ := by
  obtain ⟨hG, Z, hZ, hγZ⟩ := hγ
  have hΦ' : ∀ x, (Φ.symm x).1 = g⁻¹ • x.1 := fun x => by
    rw [eq_inv_smul_iff, ← hΦ, Equiv.apply_symm_apply]
  refine ⟨fun τ hτ x x' hx => ?_, S.res g '' Z, ?_, fun σ hσ x => ?_⟩
  · have hmem : g⁻¹ * τ * g ∈ S.Gp := by simpa using S.Gp_normal.conj_mem τ hτ g⁻¹
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, hΦ, hΦ, hG _ hmem (Φ.symm x) (Φ.symm x')
      (by rw [hΦ', hΦ', hx, mul_smul, mul_smul, smul_inv_smul]), mul_smul, mul_smul,
      smul_inv_smul]
  · have hlt := (Dimension.eRk_image_of_injective (S.res g).toAlgHom (S.res g).injective
      Z).trans_lt (Matroid.eRk_lt_top_iff.2 hZ)
    exact Matroid.eRk_lt_top_iff.1 hlt
  · have hσ' : (g⁻¹ * σ.val * g) • y₀ = y₀ := by
      rw [mul_smul, mul_smul, hg, σ.val_smul_eq, ← hg, inv_smul_smul]
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : S.Stab y₀, σ₀.val = g⁻¹ * σ.val * g := ⟨Stab.mk S _ hσ', rfl⟩
    have hfix : ∀ t ∈ Z, σ₀ • t = t := fun t ht => by
      have h2 := hσ (S.res g t) ⟨t, ht, rfl⟩
      rw [Stab.smul_def] at h2 ⊢
      rw [hσ₀, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, S.res_inv_apply]
    have e1 : Φ.symm (σ • x) = σ₀ • Φ.symm x :=
      Subtype.ext (by simp only [Stab.coe_smul, hΦ', hσ₀, mul_smul, smul_inv_smul])
    refine Subtype.ext ?_
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, e1, hγZ σ₀ hfix]
    simp only [hΦ, Stab.coe_smul, hσ₀, mul_smul, smul_inv_smul]

variable (S) in
/-- The bijection `x ↦ g • x` from the fibre of `y₀` to the fibre of `g • y₀`. -/
def fiberSmulEquiv (g : 𝒜) (y₀ : Y) : S.Fiber y₀ ≃ S.Fiber (g • y₀) where
  toFun x := ⟨g • x.1, by rw [S.grade_smul, x.2, S.grade_smul]⟩
  invFun x := ⟨g⁻¹ • x.1, by rw [S.grade_smul, x.2, S.grade_smul, inv_smul_smul]⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.1)
  right_inv x := Subtype.ext (smul_inv_smul g x.1)

variable (S) in
/-- Conjugation by `g` carries the finite rank support group at `y₀` onto the one at `g • y₀`. -/
noncomputable def smulConj (g : 𝒜) (y₀ : Y) :
    S.finiteRankSupportSubgroup y₀ ≃* S.finiteRankSupportSubgroup (g • y₀) where
  toFun γ := ⟨(fiberSmulEquiv S g y₀).permCongr γ.1,
    permCongr_mem_of_smul g rfl _ (fun _ => rfl) γ.2⟩
  invFun δ := ⟨(fiberSmulEquiv S g y₀).symm.permCongr δ.1,
    permCongr_mem_of_smul g⁻¹ (inv_smul_smul g y₀) _ (fun _ => rfl) δ.2⟩
  left_inv γ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])
  right_inv δ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])
  map_mul' γ δ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])

namespace ExtendsEquivariantly

variable (hext : ExtendsEquivariantly S R sh u h)
include hext

/-- Value words of `h` move with the group. At tuples `β` where `u y₀` does not vanish, the value
word at `g • y₀`, with tuples and values moved by `res g`, is the value word at `y₀` conjugated by
`g`. -/
theorem smul_valueWord_apply (g : 𝒜) {y₀ : Y} {m : ℕ} :
    ∀ (β β' : Fin m → Fin (M * N) → κ) (z z' : Fin m → κ),
      (∀ j, MvPolynomial.aeval (β j) (u y₀) ≠ 0) → (∀ j i, β' j i = S.res g (β j i)) →
      (∀ j, z' j = S.res g (z j)) → ∀ (x : S.Fiber y₀) (x' : S.Fiber (g • y₀)), x'.1 = g • x.1 →
      ((↑(valueWord (h (g • y₀)) (fun _ => 1) β' z') : Equiv.Perm (S.Fiber (g • y₀))) x').1 =
        g • ((↑(valueWord (h y₀) (fun _ => 1) β z) : Equiv.Perm (S.Fiber y₀)) x).1 := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ x x' hx
    simpa [valueWord] using hx
  | succ m ih =>
    intro β β' z z' hβ hβ' hz' x x' hx
    rw [valueWord_one_succ, valueWord_one_succ, Subgroup.coe_mul, Subgroup.coe_mul,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      show β' 0 = fun i => S.res g (β 0 i) from funext (hβ' 0), hz' 0]
    exact hext.smul g y₀ (β 0) (z 0) _ _ (hβ 0) (ih (Fin.tail β) (Fin.tail β') (Fin.tail z)
      (Fin.tail z') (fun j => hβ j.succ) (fun j => hβ' j.succ) (fun j => hz' j.succ) x x' hx)

/-- At two classes with the same graded data the value words of `h` agree on the common fibre, at
tuples where `u` does not vanish. The classes differ by an element of `Gp`, which acts trivially
on `κ` and commutes with the value words. -/
theorem valueWord_apply_eq_of_grade_eq {y₀ y₁ : Y} (hy : S.grade y₀ = S.grade y₁) {m : ℕ}
    (β : Fin m → Fin (M * N) → κ) (z : Fin m → κ)
    (hβ : ∀ j, MvPolynomial.aeval (β j) (u y₀) ≠ 0) (x : S.Fiber y₀) (x' : S.Fiber y₁)
    (hx : x.1 = x'.1) :
    ((↑(valueWord (h y₁) (fun _ => 1) β z) : Equiv.Perm (S.Fiber y₁)) x').1 =
      ((↑(valueWord (h y₀) (fun _ => 1) β z) : Equiv.Perm (S.Fiber y₀)) x).1 := by
  obtain ⟨σ, hσ, rfl⟩ := S.Gp_trans y₀ y₁ hy
  have hres : ∀ c, c = S.res σ c := fun c => by rw [S.Gp_res σ hσ, AlgEquiv.one_apply]
  have hw : S.grade (σ⁻¹ • x.1) = S.grade y₀ := (S.grade_smul_of_mem_Gp (inv_mem hσ) _).trans x.2
  obtain ⟨hG, -⟩ := (valueWord (h y₀) (fun _ => 1) β z).2
  rw [hext.smul_valueWord_apply σ β β z z hβ (fun _ _ => hres _) (fun _ => hres _) ⟨_, hw⟩ x'
      (by show x'.1 = σ • σ⁻¹ • x.1; rw [smul_inv_smul, hx]),
    hG σ⁻¹ (inv_mem hσ) x ⟨_, hw⟩ rfl, smul_inv_smul]

end ExtendsEquivariantly

variable {k₀ : Type*} [Field k₀] {ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)} {e : ℕ}
  {α : Fin e → Fin (M * N) → k₀}

/-- The flow of the value words: `flowOfWords ι h α z y` is the value word of `h y` at the
constants of `y` and at `z`, applied to `y` in its own fibre. -/
noncomputable def flowOfWords (ι : ∀ y : Y, k₀ →+* S.defField (S.grade y))
    (h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀)
    (α : Fin e → Fin (M * N) → k₀) (z : Fin e → κ) (y : Y) : Y :=
  ((valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z : S.finiteRankSupportSubgroup y) :
    Equiv.Perm (S.Fiber y)) ⟨y, rfl⟩ |>.1

variable (hext : ExtendsEquivariantly S R sh u h) (hι : Words.ConstantsCompatible S ι)
  (hne : ∀ y j, MvPolynomial.aeval (Words.flowConstants S ι α y j) (u y) ≠ 0)
include hext hι hne

/-- On the fibre of `y`, the flow is the value word at the constants of `y`. -/
theorem flowOfWords_apply_fiber (z : Fin e → κ) {y : Y} (x : S.Fiber y) :
    flowOfWords ι h α z x.1 =
      ((↑(valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z) :
        Equiv.Perm (S.Fiber y)) x).1 := by
  have hfc : Words.flowConstants S ι α x.1 = Words.flowConstants S ι α y :=
    funext fun j => funext fun i => hι.coe_eq_of_grade_eq x.2 (α j i)
  refine (hext.valueWord_apply_eq_of_grade_eq x.2 _ z (hne x.1) ⟨x.1, rfl⟩ x rfl).symm.trans ?_
  rw [hfc]

/-- **Covers at every class.** If the value word at the constants of `y₀` is an additive cover
over the defining field of `y₀`, then the value word at the constants of any class `y` is one
over the defining field of `y`. Take `g` with `g • y₀ = y` and move along `res g`. -/
theorem isAdditiveCover_flowConstants (p : ℕ) {y₀ : Y}
    (hc₀ : IsAdditiveCover p (S.defField (S.grade y₀)) (h y₀)
      (valueWord (h y₀) (fun _ => 1) (Words.flowConstants S ι α y₀))) (y : Y) :
    IsAdditiveCover p (S.defField (S.grade y)) (h y)
      (valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y)) := by
  obtain ⟨g, rfl⟩ := S.trans y₀ y
  refine IsAdditiveCover.map_semilinear p (S.res g) (SetLike.coe_injective ?_) (smulConj S g y₀)
    (fun a ha s => Subtype.ext (Equiv.ext fun x => Subtype.ext ?_))
    (fun z => Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)) hc₀
  · rw [IntermediateField.coe_map, S.grade_smul, S.coe_defField_smul]; rfl
  · exact hext.smul g y₀ a s ((fiberSmulEquiv S g y₀).symm x) x
      (aeval_ne_zero_of_isGenericTupleOver (hext.ne y₀) ha) (smul_inv_smul g x.1).symm
  · exact hext.smul_valueWord_apply g (Words.flowConstants S ι α y₀)
      (Words.flowConstants S ι α (g • y₀)) z _ (hne y₀) (fun j i => (hι g y₀ (α j i)).symm)
      (fun _ => rfl) ((fiberSmulEquiv S g y₀).symm x) x (smul_inv_smul g x.1).symm

/-- **The flow of words.** If the value words at the constants are additive covers at every
class, then `flowOfWords ι h α` is a flow of words. -/
theorem isFlowOfWords_flowOfWords (p : ℕ)
    (hinf : ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ) (hgood : Words.IsGoodShape S R sh)
    (hc : ∀ y, IsAdditiveCover p (S.defField (S.grade y)) (h y)
      (valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y))) :
    Words.IsFlowOfWords S R ι u h α (flowOfWords ι h α) := by
  refine
    { ne_zero := hne
      apply_eq := fun _ _ => rfl
      grade_apply := fun z y => ((↑(valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z) :
        Equiv.Perm (S.Fiber y)) ⟨y, rfl⟩).2
      map_add := fun z z' y =>
        (congrArg
          (fun γ : S.finiteRankSupportSubgroup y => ((γ : Equiv.Perm (S.Fiber y)) ⟨y, rfl⟩).1)
          ((hc y).map_add z z')).trans (flowOfWords_apply_fiber hext hι hne z
            ((↑(valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z') :
              Equiv.Perm (S.Fiber y)) ⟨y, rfl⟩)).symm
      exists_ne := fun y => ?_
      smul := fun g z y => (hext.smul_valueWord_apply g (Words.flowConstants S ι α y)
        (Words.flowConstants S ι α (g • y)) z (fun l => S.res g (z l)) (hne y)
        (fun j i => (hι g y (α j i)).symm) (fun _ => rfl) ⟨y, rfl⟩ ⟨g • y, rfl⟩ rfl).symm
      mv_comm := fun i hi b y hb z => ?_ }
  · -- a generic value of `h` moves `y`, and it lies in the range of the cover
    obtain ⟨a, ha⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf
      (S.defField_fin (S.grade y)) (Fin (M * N))
    have ha' := (Words.isGenericTupleOver_intermediateField_iff _).1 ha
    obtain ⟨s, hs⟩ := (hgood y _ ((isGenericFamilyOver_blocks_iff a).2 ha')).exists_evalShape_ne
    have hmem : h y a s ∈ range (valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y)) := by
      rw [(hc y).range_eq]
      exact Subgroup.subset_closure ⟨a, s, Words.isGenericTupleOver_empty_iff.2 ha', rfl⟩
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, fun hzy => hs ((hext.gen y a s ⟨y, rfl⟩ ha').symm.trans ?_)⟩
    rw [← hz]
    exact hzy
  · -- the move as a permutation of the fibre of `y` commutes with the generic values of `h`
    let m : Equiv.Perm (S.Fiber y) := (S.moveFiberEquiv (i, true) hb).trans
      (Equiv.subtypeEquivRight fun _ => by rw [hi y b hb])
    have hle : genericValuesSubgroup (S.defField (S.grade y)) (h y) ≤
        (Subgroup.centralizer {m}).comap (S.finiteRankSupportSubgroup y).subtype := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨a, s, ha, rfl⟩
      have ha' := Words.isGenericTupleOver_empty_iff.1 ha
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      refine Equiv.ext fun x => Subtype.ext ?_
      have hgx := hgood x.1 _ ((isGenericFamilyOver_blocks_iff a).2 (by rw [x.2]; exact ha'))
      show ((h y a s : Equiv.Perm (S.Fiber y)) (m x)).1 =
        S.mv (i, true) b ((h y a s : Equiv.Perm (S.Fiber y)) x).1
      rw [hext.gen y a s (m x) ha', hext.gen y a s x ha']
      exact hgx.evalShape_mv i hi b (hb.of_grade_eq x.2) s
    have hV := Subgroup.mem_comap.1 (hle (by
      rw [← SetLike.mem_coe, ← (hc y).range_eq]
      exact ⟨z, rfl⟩ : valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z ∈
        genericValuesSubgroup (S.defField (S.grade y)) (h y)))
    refine (flowOfWords_apply_fiber hext hι hne z (m ⟨y, rfl⟩)).trans ?_
    exact congrArg (fun π : Equiv.Perm (S.Fiber y) => (π ⟨y, rfl⟩).1)
      (Subgroup.mem_centralizer_singleton_iff.1 hV)

end Singularity.Charts.Letter
