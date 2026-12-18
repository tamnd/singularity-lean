/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassPartStable
import Singularity.Frames.CubeClosurePieces

/-!
# The closure pieces of a stable ideal are stable

Let `A_T` be a cube frame over `A_S` along `q : X_T ⟶ X_S`, for a frame `A` with the chain conditions, and let `d : T → ℕ` vanish on `S`. If `J` is a stable ideal of `X_T` that is integrally closed at every point, for example the integral closure of a power of a stable ideal, then every closure piece `K_d = (J : t^d) ∩ 𝒪_{X_S}` is stable on `A_S` (`Singularity.LinkFrame.CubeFrame.Restricts.isStable_coeffIdeal_coordMonomial`).

## The proof

Invariance and support are in `Singularity.Frames.CubeClosurePieces`. For a flow `θ'` of `A_S`, integral of level `M`, take the flow `θ` of `A_T` with the same radius that restricts to `θ'` on `K_S` and fixes `t^d`. Then `g_0^(M m) θ'_m(e)` is a germ of `K_d` for every germ `e` of `K_d`, where `g_0` generates the boundary: the germ of its pullback times `t^d` is a multiple of the coefficient of `θ` of the germ of `J` given by `e t^d`, which is integral over `J` (Lemma A), hence in `J`. The proof is that of `Restricts.exists_coeff_mem_coeffIdeal` with `t_v` replaced by a fixed section. Then `θ'_m(e)^b g_0^a = (g_0^(M m) θ'_m(e))^b g_0^(a - b M m)` lies in `K_d^b g_0^c` if `a - c ≥ b M m`, and `isStable_iff_isIntegralOverIdeal` applies.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.exists_coeff_mem_coeffIdeal_of_section`: the coefficient ideals along a fixed section are saturated for the restricted flows.
* `Singularity.LinkFrame.CubeFrame.Restricts.isStable_coeffIdeal_coordMonomial`: the closure pieces `K_d` are stable.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace CubeFrame

variable {S T : Finset Patching.Var} {C' : A.CubeFrame T} {C : A.CubeFrame S}
  {q : C'.frame.X ⟶ C.frame.X} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- **The coefficient ideals along a fixed section are saturated for the restricted flows.** This is `Restricts.exists_coeff_mem_coeffIdeal` with `t_v` replaced by a global section `τ` of `X_T`. Let `θ_i` be a flow of `A_T` that fixes `τ` and restricts on `K_S` to the flow `θ'` of `A_S`, both integral of level `M`, with `θ_i` read wherever `θ'` is read below, and let `J` be a stable ideal of `X_T` that is integrally closed at every point. For a germ `e` of `J_n = (J : τ^n) 𝒪_{X_S}` at a point `y` at which `θ'` is read and a generator `g_0` of the boundary of `X_S` at `y`, the coefficient `g_0^(M m) θ'_m(e)` is the image of a germ of `J_n` at `y`. -/
theorem Restricts.exists_coeff_mem_coeffIdeal_of_section (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom)
    (τ : Γ(C'.frame.X, ⊤)) {J : C'.frame.X.IdealSheafData} (hJ : C'.frame.IsStable J)
    (hJc : ∀ (x : C'.frame.X) (f : C'.frame.X.presheaf.stalk x),
      IsIntegralOverIdeal (stalkIdeal J x) f → f ∈ stalkIdeal J x)
    {i : Fin C'.frame.chainLength} {i₀ : Fin C.frame.chainLength} {M : ℕ}
    (hM : C'.frame.IsIntegralFlow i M) (hM₀ : C.frame.IsIntegralFlow i₀ M)
    (hrest : ∀ z, C'.frame.flow i (κ z) = PowerSeries.map κ (C.frame.flow i₀ z))
    (hdom : ∀ z, InDom C.frame.flowDomain i₀ (q z) → InDom C'.frame.flowDomain i z)
    (ht : C'.frame.flow i (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ) =
      PowerSeries.C (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ))
    (n : ℕ) {y : C.frame.X} (hy : InDom C.frame.flowDomain i₀ y) {g₀ : C.frame.X.presheaf.stalk y}
    (hg₀ : stalkIdeal C.frame.boundary y = Ideal.span {g₀}) {e : C.frame.X.presheaf.stalk y}
    (he : e ∈ stalkIdeal (coeffIdeal q τ J n) y) (m : ℕ) :
    ∃ e' ∈ stalkIdeal (coeffIdeal q τ J n) y,
      algebraMap _ C.frame.X.functionField e' =
        algebraMap _ _ g₀ ^ (M * m) * coeff m (C.frame.flow i₀ (algebraMap _ _ e)) := by
  have hκ' (z : C'.frame.X) (a : C.frame.X.presheaf.stalk (q z)) :
      algebraMap _ C'.frame.X.functionField ((q.stalkMap z).hom a) = κ (algebraMap _ _ a) :=
    (DFunLike.congr_fun (hκ z) a).symm
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨e, he, by
      rw [Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
        C.frame.constantCoeff_flow]⟩
  have : IsAffineHom q := hq.isAffineHom
  obtain ⟨e₀, he₀⟩ := hM₀.2 y hy g₀ hg₀ e m
  obtain ⟨V₁, hyV₁, hV₁, f₁, hf₁, rfl⟩ := exists_mem_ideal_germ_eq _
    (O := ⟨C.frame.Dom i₀, C.frame.isOpen_dom i₀⟩) (mem_dom_iff.2 hy) he
  obtain ⟨V₂, hyV₂, hV₂, g₁, hg₁, rfl⟩ := exists_mem_ideal_germ_eq _ (O := V₁.1) hyV₁
    (hg₀ ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨V₃, hyV₃, hV₃, s, hs⟩ := exists_affineOpen_germ_eq (O := V₂.1) hyV₂ fun _ : Unit => e₀
  refine ⟨e₀, ?_, he₀⟩
  rw [← hs ()]
  refine map_ideal_le_stalkIdeal _ V₃ hyV₃ (Ideal.mem_map_of_mem _ ?_)
  refine mem_ideal_map_of_forall_stalkMap q _ V₃ (s ()) fun z hz => ?_
  have hzV₂ : q z ∈ V₂.1 := hV₃ hz
  have hzV₁ : q z ∈ V₁.1 := hV₂ hzV₂
  set F₀ := (C.frame.X.presheaf.germ V₁.1 (q z) hzV₁).hom f₁
  set G₀ := (C.frame.X.presheaf.germ V₂.1 (q z) hzV₂).hom g₁
  set tz := C'.frame.X.presheaf.germ ⊤ z trivial τ
  set tK := C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ
  have htK : algebraMap _ C'.frame.X.functionField tz = tK := C'.frame.algebraMap_germ_top z _
  have hF : (q.stalkMap z).hom F₀ * tz ^ n ∈ stalkIdeal J z :=
    mul_pow_mem_stalkIdeal_of_mem_coeffIdeal q _ J n z
      (map_ideal_le_stalkIdeal _ V₁ hzV₁ (Ideal.mem_map_of_mem _ hf₁))
  obtain ⟨g₂, -, hg₂⟩ := C'.frame.boundary_invertible z
  have hG : (q.stalkMap z).hom G₀ ∈ Ideal.span {g₂} := by
    rw [← hg₂, hq.stalkIdeal_boundary, pullbackIdealAt]
    exact Ideal.mem_map_of_mem _ (map_ideal_le_stalkIdeal _ V₂ hzV₂ (Ideal.mem_map_of_mem _ hg₁))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hG
  obtain ⟨y₁, hy₁, hy₁i⟩ := hM.exists_isIntegralOverIdeal_coeff hJ
    (mem_dom_iff.2 (hdom z (mem_dom_iff.1 (hV₁ hzV₁)))) hg₂ hF hm
  have hS : algebraMap _ C.frame.X.functionField
      ((C.frame.X.presheaf.germ V₃.1 (q z) hz).hom (s ())) =
        algebraMap _ _ G₀ ^ (M * m) * coeff m (C.frame.flow i₀ (algebraMap _ _ F₀)) := by
    rw [algebraMap_germ_congr hz hyV₃, hs (), he₀, algebraMap_germ_congr hyV₂ hzV₂,
      algebraMap_germ_congr hyV₁ hzV₁]
  have hpow : C'.frame.X.presheaf.germ ⊤ z trivial (τ ^ n) = tz ^ n := map_pow _ _ _
  refine mem_stalkIdeal_colonIdeal J _ ?_
  rw [hpow]
  have heq : (q.stalkMap z).hom ((C.frame.X.presheaf.germ V₃.1 (q z) hz).hom (s ())) * tz ^ n =
      b ^ (M * m) * y₁ := by
    apply IsFractionRing.injective (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField
    have hL : algebraMap _ C'.frame.X.functionField
        ((q.stalkMap z).hom ((C.frame.X.presheaf.germ V₃.1 (q z) hz).hom (s ())) * tz ^ n) =
          algebraMap _ _ ((q.stalkMap z).hom G₀) ^ (M * m) *
            (coeff m (C'.frame.flow i (κ (algebraMap _ _ F₀))) * tK ^ n) := by
      rw [map_mul, hκ' z, hS, map_mul, map_pow, ← hκ' z G₀, ← coeff_map, ← hrest, map_pow, htK,
        mul_assoc]
    have hR : algebraMap _ C'.frame.X.functionField (b ^ (M * m) * y₁) =
        algebraMap _ _ b ^ (M * m) * algebraMap _ _ g₂ ^ (M * m) *
          (coeff m (C'.frame.flow i (κ (algebraMap _ _ F₀))) * tK ^ n) := by
      have hCpow : (PowerSeries.C tK : PowerSeries C'.frame.X.functionField) ^ n =
          PowerSeries.C (tK ^ n) := (map_pow _ _ _).symm
      rw [map_mul, hy₁, map_mul, hκ' z F₀, map_pow (algebraMap _ _) tz, htK, map_mul,
        map_pow (C'.frame.flow i), ht, hCpow, coeff_mul_C, map_pow (algebraMap _ _) b]
      ring
    rw [hL, hR, ← hb, map_mul, mul_pow]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (hJc z y₁ hy₁i)

/-- **The closure pieces are stable** (item PC.9). Let `A` have the chain conditions, let `A_T` restrict to `A_S` along `q`, let `d : T → ℕ` vanish on `S`, and let `J` be a stable ideal of `X_T` that is integrally closed at every point. Then the coefficient ideal `K_d = (J : (t^d)^n) ∩ 𝒪_{X_S}` is stable on `A_S`. For a flow `θ'` of `A_S`, integral of level `M`, a flow `θ` of `A_T` with the same radius restricts to `θ'` and fixes `t^d`, so `g^(M m) θ'_m(f)` is a germ `e` of `K_d` for `f` in `K_d` (`Restricts.exists_coeff_mem_coeffIdeal_of_section`), and `θ'_m(f)^b g^a = e^b g^(a - b M m)` lies in `K_d^b g^c` when `a - c ≥ b M m`. -/
theorem Restricts.isStable_coeffIdeal_coordMonomial (hA : A.ChainConditions)
    (hq : C'.Restricts C q) {d : T → ℕ} (hd : ∀ v : T, (v : Patching.Var) ∈ S → d v = 0)
    {J : C'.frame.X.IdealSheafData} (hJ : C'.frame.IsStable J)
    (hJc : ∀ (x : C'.frame.X) (f : C'.frame.X.presheaf.stalk x),
      IsIntegralOverIdeal (stalkIdeal J x) f → f ∈ stalkIdeal J x) (n : ℕ) :
    C.frame.IsStable (coeffIdeal q (C'.coordMonomial d) J n) := by
  refine (C.frame.isStable_iff_isIntegralOverIdeal _).2
    ⟨hq.isInvariant_coeffIdeal_of_mem_weight _ hJ.1 n (C'.germ_coordMonomial_pow_mem_weight d n),
      hq.support_coeffIdeal_subset_of_section _ hJ.2.1 n,
      fun i x _ hx g hg f hf m _ a b c _ habc => ?_⟩
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  obtain ⟨j, hr, hrest, hfix, hdom⟩ := hq.exists_flow_eq_coordMonomial hκ hd i
  obtain ⟨M, hM⟩ := C.integral hA i
  obtain ⟨M', hM'⟩ := C'.integral hA j
  have hMM : M' = M := by
    have h2 := hM'.1.symm.trans (hr.trans hM.1)
    rw [Real.exp_eq_exp, neg_inj] at h2
    exact_mod_cast h2
  rw [hMM] at hM'
  have hle : M * m * b + c ≤ a := by
    rw [hM.1, Real.log_exp] at habc
    have : ((M * m * b + c : ℕ) : ℝ) ≤ a := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨e', he', he'm⟩ :=
    hq.exists_coeff_mem_coeffIdeal_of_section hκ _ hJ hJc hM' hM hrest hdom hfix n
      (mem_dom_iff.1 hx) hg hf m
  refine ⟨e' ^ b * g ^ (a - M * m * b), ?_, isIntegralOverIdeal_of_mem
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow he' b) (Ideal.mem_span_singleton.2
      (pow_dvd_pow g (by omega))))⟩
  rw [map_mul, map_pow, map_pow, he'm, mul_pow, ← pow_mul, mul_comm (_ ^ (M * m * b)), mul_assoc,
    ← pow_add, Nat.add_sub_cancel' (by omega)]

end CubeFrame

end LinkFrame

end Singularity
