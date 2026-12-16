/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameGauss
import Singularity.Frames.RoundFrame

/-!
# The invariants of cube frames and round frames

Proposition 11.2.3(1) of Volume 10 of the handbook. Let `A` be a link frame and `S` a finite set of variables. Every link frame whose graded pair is `(X_S, π 𝒪_{X_S})` with the torus `T × 𝔾_m^S` of Definition 11.1.7, whatever its chain, has `n = n(A)` and `j = j(A) + |S|`. This applies to the cube frames `A_S` and to the round frames `A(θ, r)` of Definition 11.4.5, for which `|S| = 1`.

## The proof

A cube frame of `A` for `S` (`LinkFrame.CubeFrame`) identifies the characters of its torus with `ℤ^r × ℤ^S` and its subgroup of weight `(ℓ, a)` with `ι(K_ℓ) t^a`, where `ι : K → K'` is the map of function fields. The coordinates `t_v` are not zero in `K'` (`LinkFrame.CubeFrame.germ_coord_ne_zero`) and `ι` is injective, so `K'_{(ℓ, a)} ≠ 0` if and only if `K_ℓ ≠ 0`. Hence the weight lattice of `A_S` is `M_X × ℤ^S`, of rank `j(A) + |S|`. For `(ℓ, a) = (0, 0)` this gives `K'^T = ι(K^T)`, and `ι` is compatible with the maps from `k`, so `trdeg_k K'^T = trdeg_k K^T`. The round frame `A(θ, r)` has the variety, the torus and the weights of the cube frame `A_{v}`, and `n` and `j` depend on nothing else.

## Main results

* `Singularity.LinkFrame.CubeFrame.weight_ne_bot_iff`: `K'_{(ℓ, a)} ≠ 0` if and only if `K_ℓ ≠ 0`.
* `Singularity.LinkFrame.CubeFrame.ι_toFunctionField`: `ι` is compatible with the maps from `k`.
* `Singularity.LinkFrame.CubeFrame.n_eq`, `Singularity.LinkFrame.CubeFrame.j_eq`: `n(A_S) = n(A)` and `j(A_S) = j(A) + |S|` (Proposition 11.2.3(1)).
* `Singularity.LinkFrame.n_roundFrame`, `Singularity.LinkFrame.j_roundFrame`: `n(A(θ, r)) = n(A)` and `j(A(θ, r)) = j(A) + 1` (Proposition 11.2.3(1)).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  (C : A.CubeFrame S)

/-- The subgroup `K'_{(ℓ, a)} = ι(K_ℓ) t^a` of a cube frame is not zero if and only if `K_ℓ` is not zero, since `ι` is injective and the coordinates `t_v` are not zero. -/
theorem weight_ne_bot_iff (ℓ : Fin A.rank → ℤ) (a : S → ℤ) :
    C.frame.weight (C.weightEquiv.symm (ℓ, a)) ≠ ⊥ ↔ A.weight ℓ ≠ ⊥ := by
  have ht : (∏ v, (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
      C.frame.X.functionField) ^ a v) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (C.germ_coord_ne_zero v _)
  rw [C.frame.weight_ne_bot_iff, A.weight_ne_bot_iff]
  constructor
  · rintro ⟨F, hF, hF0⟩
    obtain ⟨g, hg, rfl⟩ := (C.mem_weight_iff ℓ a F).1 hF
    exact ⟨g, hg, fun h => hF0 (by rw [h, map_zero, zero_mul])⟩
  · rintro ⟨g, hg, hg0⟩
    exact ⟨_, (C.mem_weight_iff ℓ a _).2 ⟨g, hg, rfl⟩, mul_ne_zero ((map_ne_zero C.ι).2 hg0) ht⟩

/-- Proposition 11.2.3(1): `j(A_S) = j(A) + |S|`. The weight lattice of `A_S` is `M_X × ℤ^S` under the identification of the characters with `ℤ^r × ℤ^S` (`LinkFrame.CubeFrame.weight_ne_bot_iff`). -/
theorem j_eq : C.frame.j = A.j + S.card := by
  let e : (Fin C.frame.rank → ℤ) ≃ₗ[ℤ] (Fin A.rank → ℤ) × (S → ℤ) :=
    C.weightEquiv.toIntLinearEquiv
  have h : Submodule.span ℤ {κ : Fin C.frame.rank → ℤ | C.frame.weight κ ≠ ⊥} =
      ((Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥}).prod ⊤).map
        (e.symm : ((Fin A.rank → ℤ) × (S → ℤ)) →ₗ[ℤ] (Fin C.frame.rank → ℤ)) := by
    ext κ
    have hκ := C.weight_ne_bot_iff (C.weightEquiv κ).1 (C.weightEquiv κ).2
    simp only [Prod.mk.eta, AddEquiv.symm_apply_apply] at hκ
    rw [Submodule.mem_map_equiv, C.frame.mem_span_weights_iff, hκ, LinearEquiv.symm_symm,
      Submodule.mem_prod, A.mem_span_weights_iff]
    simp [e]
  rw [j, j, h, LinearEquiv.finrank_map_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The map `ι : K → K'` of a cube frame is compatible with the maps from `k`: both come from the sections of `Spec k`, and the projection `X_S → X` is a map over `k`. -/
theorem ι_toFunctionField (c : k) :
    C.ι (toFunctionField A.toBase c) = toFunctionField C.frame.toBase c := by
  set z := genericPoint C.frame.X
  set s := A.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
  have : Nonempty (⊤ : A.X.Opens) := ⟨⟨C.proj z, trivial⟩⟩
  have hgen : ∀ y, @algebraMap _ C.frame.X.functionField _ _
      (stalkFunctionFieldAlgebra C.frame.X z) y = y := fun y => by
    change (C.frame.X.presheaf.stalkSpecializes _).hom y = y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have h1 : toFunctionField A.toBase c =
      algebraMap _ A.X.functionField (A.X.presheaf.germ ⊤ (C.proj z) trivial s) :=
    ((sectionsToFunctionField_apply ⊤ (C.proj z) trivial s).trans rfl).symm
  rw [h1, ← RingHom.comp_apply, C.ι_comp_algebraMap z, RingHom.comp_apply]
  refine (hgen _).trans ((Scheme.Hom.germ_stalkMap_apply C.proj ⊤ z trivial s).trans ?_)
  change _ = ((Scheme.ΓSpecIso (.of k)).inv ≫ C.frame.toBase.appTop ≫
    C.frame.X.presheaf.germ ⊤ z trivial).hom c
  rw [← C.proj_toBase, Scheme.Hom.comp_appTop]
  rfl

/-- Proposition 11.2.3(1): `n(A_S) = n(A)`. The field `K'^T = K'_{(0, 0)}` is `ι(K^T)`, and `ι` is an injective map of extensions of `k`. -/
theorem n_eq : C.frame.n = A.n := by
  have hmem : ∀ F, F ∈ C.frame.invariantField ↔ ∃ g ∈ A.invariantField, F = C.ι g := fun F => by
    show F ∈ C.frame.weight 0 ↔ ∃ g ∈ A.weight 0, F = C.ι g
    have h := C.mem_weight_iff 0 0 F
    rw [show C.weightEquiv.symm (0, 0) = 0 from map_zero _] at h
    simpa using h
  let f : A.invariantField →ₐ[k] C.frame.invariantField :=
    { toFun := fun g => ⟨C.ι (g : A.X.functionField), (hmem _).2 ⟨g, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one C.ι)
      map_mul' := fun a b => Subtype.ext (map_mul C.ι (a : A.X.functionField) b)
      map_zero' := Subtype.ext (map_zero C.ι)
      map_add' := fun a b => Subtype.ext (map_add C.ι (a : A.X.functionField) b)
      commutes' := fun c => Subtype.ext (C.ι_toFunctionField c) }
  have hf : Function.Bijective f :=
    ⟨fun a b h => Subtype.ext (C.ι.injective (congrArg Subtype.val h)), fun F => by
      obtain ⟨g, hg, h⟩ := (hmem F).1 F.2
      exact ⟨⟨g, hg⟩, Subtype.ext h.symm⟩⟩
  rw [n, n, (AlgEquiv.ofBijective f hf).trdeg_eq]

end CubeFrame

section Round

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)
  (θ : A.X.functionField →+* PowerSeries A.X.functionField) (hθ : ∀ g, constantCoeff (θ g) = g)
  (v : Patching.Var) {Λ r : ℝ} (hr : 0 < r) (hrΛ : r ≤ Λ)
  (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
  (hC3 : ∀ z, FlowBounded θ Λ A.boundary z)

/-- Proposition 11.2.3(1) for the round frame: `n(A(θ, r)) = n(A)`. The round frame has the graded pair of the cube frame `A_{v}`. -/
theorem n_roundFrame : (A.roundFrame θ hθ v hr hrΛ hC1 hC3).n = A.n :=
  (A.cubeFrame {v}).n_eq

/-- Proposition 11.2.3(1) for the round frame: `j(A(θ, r)) = j(A) + 1`. The round frame has the graded pair of the cube frame `A_{v}`. -/
theorem j_roundFrame : (A.roundFrame θ hθ v hr hrΛ hC1 hC3).j = A.j + 1 :=
  (A.cubeFrame {v}).j_eq.trans (by rw [Finset.card_singleton])

end Round

end LinkFrame

end Singularity
