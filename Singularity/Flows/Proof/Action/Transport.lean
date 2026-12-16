/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GenericFrame

/-!
# Series identities for transports

This file is part 1 of the proof of the existence of transports, an open step of the re-cut of
item F41 of the plan for Statement F (issue #1434, Section 19.3, subsection "The descent on
levels"). It works with the Taylor map `T` of `K'` in the orthonormal `p`-basis `u`, the twist
`Θ(F) = σ(h(F))` of series in the base variables, and the map `H(F) = τ(h(F))` on series in all
variables, for an isometry `h` of `P` and a pair `(τ, σ)` induced by `h`.

* Taylor series on `K'`. The Taylor map of the ring of the curve is `T` with the base series
  substituted on `K'` (`Singularity.Arc.GenericFrameSetting.taylor_K'`), so `H` takes the Taylor
  series of `κ ∈ K'` to `Θ(T(κ))` with the base series substituted
  (`Singularity.Arc.GenericFrameSetting.subst_map_taylor_K'`).
* Cancellation. A sum `∑_b base(c_b) taylor(y_b)` over a family `y` orthonormal over `K'` with
  bounded coefficients `c_b` vanishes only when every `c_b` does, and the same holds over a
  family of `η(K)` linearly independent over `K'`
  (`Singularity.Arc.GenericFrameSetting.eq_zero_of_sum_subst_base_mul_taylor_eta`). The second
  builds an orthonormal family inside the `K'`-span with best approximations, so it needs no
  determinants.
* Twisted coefficients. If `η(g₀) = ∑_β κ_β η(g_β)` with `η(g_β)` linearly independent over
  `K'`, then `Θ(T(κ_β)) = T(κ_β)` (`Singularity.Arc.GenericFrameSetting.subst_map_taylorK'_eq`).
  This makes the transport well defined on the `K'`-span of `η(K)`.
* Integrality. Coefficients over an orthonormal family have sup norm at most the sup norm of the
  sum (`Singularity.Arc.GenericFrameSetting.unitNorm_le_of_eq_sum`), and the twist and `H` keep
  sup norms. Inverse twists along `h⁻¹`
  (`Singularity.Arc.GenericFrameSetting.exists_inverse_of_isInducedPair`) bound the coefficients
  of the inverse matrix.

## Main definitions

* `Singularity.Arc.CurveSetting.taylorK'`: the Taylor map of `K'` in the base variables.

## Main results

* `Singularity.Arc.GenericFrameSetting.taylor_K'`: the Taylor map of the curve on `K'`.
* `Singularity.Arc.GenericFrameSetting.subst_map_subst_base`: the induced pair on base
  substitutions.
* `Singularity.Arc.GenericFrameSetting.eq_zero_of_sum_subst_base_mul_taylor` and
  `Singularity.Arc.GenericFrameSetting.eq_zero_of_sum_subst_base_mul_taylor_eta`: cancellation.
* `Singularity.Arc.GenericFrameSetting.unitNorm_le_of_eq_sum`: integrality of coefficients.
* `Singularity.Arc.GenericFrameSetting.exists_inverse_of_isInducedPair`: inverse twists.
* `Singularity.Arc.GenericFrameSetting.subst_map_taylorK'_eq`: twisted coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Twist

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Twisting by an isometry and an automorphism.** Moving the coefficients of a bounded series by
an isometry `h` and substituting an automorphism `V` of the closed unit polydisc without constant
terms keeps the series bounded and keeps its sup norm. -/
theorem unitNorm_subst_map_of_isUnitPolydiscAutomorphism {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → MvPowerSeries σ P} (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) (h : P →+* P) (hh : ∀ x, w (h x) = w x)
    {F : MvPowerSeries σ P} (hF : IsUnitBounded w F) :
    IsUnitBounded w (subst V (MvPowerSeries.map h F)) ∧
      unitNorm w (subst V (MvPowerSeries.map h F)) = unitNorm w F := by
  have hb := hF.map_of_isometry h hh
  exact ⟨(unitNorm_subst_le (fun m => ⟨fun u => hV.1 m u, hV0 m⟩) hb).1, by
    rw [unitNorm_subst_of_isUnitPolydiscAutomorphism hV hV0 hb, unitNorm_map h hh]⟩

/-- Differences of bounded series are bounded. -/
theorem IsUnitBounded.sub {σ : Type*} {f g : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) : IsUnitBounded w (f - g) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨C', hC'⟩ := hg.exists_le
  exact isUnitBounded_of_le fun u => by
    rw [map_sub]
    exact (w.map_sub _ _).trans (max_le_max (hC u) (hC' u))

end Twist

end Polydisc

namespace Arc

open Polydisc Hull Model

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- The Taylor map of `K'` in the orthonormal `p`-basis `u`, with values in power series over `P`
in the base variables. -/
def taylorK' : S.K' →+* MvPowerSeries (Fin S.j) S.P :=
  S.isOrthonormalPBasis_u.isRingPBasis.taylorMap S.K'.subtype

/-- The Taylor map of `K'` has constant terms the identity. -/
theorem constantCoeff_taylorK' (κ : S.K') : constantCoeff (S.taylorK' κ) = κ :=
  S.isOrthonormalPBasis_u.isRingPBasis.constantCoeff_taylorMap S.K'.subtype κ

/-- The coefficients of the Taylor map of `K'` are at most the absolute value. -/
theorem valuation_coeff_taylorK'_le (κ : S.K') (I : Fin S.j →₀ ℕ) :
    S.w (coeff I (S.taylorK' κ)) ≤ S.w κ :=
  S.isOrthonormalPBasis_u.isRingPBasis.valuation_coeff_taylorMap_le S.K'.subtype
    S.isOrthonormalPBasis_u κ I

/-- The Taylor series of an element of `K'` are bounded. -/
theorem isUnitBounded_taylorK' (κ : S.K') : IsUnitBounded S.w (S.taylorK' κ) :=
  isUnitBounded_of_le fun I => S.valuation_coeff_taylorK'_le κ I

/-- The absolute value of `K'` takes all values, since the field `P₀ ≤ K'` does. -/
theorem surjective_comap_K' : Function.Surjective (S.w.comap S.K'.subtype) := fun t => by
  obtain ⟨x, hx, hxt⟩ := S.scal.2 t
  exact ⟨⟨x, S.P₀_le hx⟩, hxt⟩

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The Taylor map on `K'`.** On `K'`, the Taylor map of the ring of the curve is the Taylor map
of `K'` in the orthonormal `p`-basis `u` with the base series substituted. -/
theorem taylor_K' (κ : S.K') :
    G.taylor ⟨κ, S.mem_A_of_mem_K' κ.2⟩ = subst G.base (S.taylorK' κ) := by
  let ι : S.K' →+* S.A :=
    { toFun := fun κ => ⟨κ, S.mem_A_of_mem_K' κ.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact S.isOrthonormalPBasis_u.isRingPBasis.eq_subst_taylorMap S.K'.subtype
    (θ := G.taylor.comp ι) G.constantCoeff_base (fun g => G.constantCoeff_taylor (ι g))
    (fun i => G.taylor_u i) κ

/-- The Taylor series of an element `y` of the ring of the curve are bounded with sup norm at most
`|y|`. -/
theorem isUnitBounded_taylor (y : S.A) :
    IsUnitBounded S.w (G.taylor y) ∧ unitNorm S.w (G.taylor y) ≤ S.w y := by
  exact ⟨isUnitBounded_of_le fun I => G.valuation_coeff_taylor_le y I,
    unitNorm_le_of_forall (NNReal.coe_nonneg _) fun t => by
      exact_mod_cast G.valuation_coeff_taylor_le y t⟩

/-- **Cancellation over an orthonormal family.** If `y_1, ..., y_r` have absolute value at most
`1` and are orthonormal over `K'`, then `∑_b base(c_b) taylor(y_b) = 0` with bounded series `c_b`
forces every `c_b` to vanish. -/
theorem eq_zero_of_sum_subst_base_mul_taylor {r : ℕ} {y : Fin r → S.A} (hy1 : ∀ s, S.w (y s) ≤ 1)
    (hy : ∀ c : Fin r → S.P, (∀ s, c s ∈ S.K') → ∀ s, S.w (c s) ≤ S.w (∑ b, c b * y b))
    {c : Fin r → MvPowerSeries (Fin S.j) S.P} (hc : ∀ s, IsUnitBounded S.w (c s))
    (h0 : ∑ b, subst G.base (c b) * G.taylor (y b) = 0) (s : Fin r) : c s = 0 := by
  have h1 := G.orthonormal r y hy1 hy c hc s
  rw [h0] at h1
  have h2 : unitNorm S.w (0 : MvPowerSeries (Fin G.n) S.P) ≤ 0 :=
    unitNorm_le_of_forall le_rfl fun t => by simp
  ext t
  have h4 : (S.w (coeff t (c s)) : ℝ) ≤ 0 := ((hc s).coeff_le t).trans (h1.trans h2)
  have h5 : S.w (coeff t (c s)) = 0 := le_antisymm (by exact_mod_cast h4) zero_le
  rw [map_zero]
  exact (map_eq_zero S.w).1 h5

/-- **Integrality of coefficients.** If `y_1, ..., y_r` have absolute value at most `1` and are
orthonormal over `K'`, then the coefficients `Ψ_b` of a series `F = ∑_b base(Ψ_b) taylor(y_b)` have
sup norm at most the sup norm of `F`. -/
theorem unitNorm_le_of_eq_sum {r : ℕ} {y : Fin r → S.A} (hy1 : ∀ s, S.w (y s) ≤ 1)
    (hy : ∀ c : Fin r → S.P, (∀ s, c s ∈ S.K') → ∀ s, S.w (c s) ≤ S.w (∑ b, c b * y b))
    {Ψ : Fin r → MvPowerSeries (Fin S.j) S.P} (hΨ : ∀ s, IsUnitBounded S.w (Ψ s))
    {F : MvPowerSeries (Fin G.n) S.P} (hF : F = ∑ b, subst G.base (Ψ b) * G.taylor (y b))
    (s : Fin r) : unitNorm S.w (Ψ s) ≤ unitNorm S.w F := by
  subst hF
  exact G.orthonormal r y hy1 hy Ψ hΨ s

/-- **Cancellation over independent elements of `η(K)`.** If `η(g_1), ..., η(g_m)` are linearly
independent over `K'`, then `∑_β base(D_β) taylor(η(g_β)) = 0` with bounded series `D_β` forces
every `D_β` to vanish. The proof writes `η(g_β) = ∑_b C_βb y_b` over an orthonormal family `y` in
the `K'`-span of the `η(g_β)`, with `y_b = ∑_γ B_bγ η(g_γ)`. Independence gives `C B = 1`, the
cancellation over `y` kills `∑_β D_β T(C_βb)`, and multiplying by `T(B)` gives `D = 0`. -/
theorem eq_zero_of_sum_subst_base_mul_taylor_eta {m : ℕ} {g : Fin m → K}
    (hind : ∀ a : Fin m → S.K', ∑ β, (a β : S.P) * S.η (g β) = 0 → a = 0)
    {D : Fin m → MvPowerSeries (Fin S.j) S.P} (hD : ∀ β, IsUnitBounded S.w (D β))
    (h0 : ∑ β, subst G.base (D β) * G.taylor ⟨S.η (g β), S.mem_A (g β)⟩ = 0) (β : Fin m) :
    D β = 0 := by
  classical
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  set M := AddSubgroup.closure (Set.range fun q : S.K' × Fin m => (q.1 : S.P) * S.η (g q.2))
  have hform : ∀ x ∈ M, ∃ b : Fin m → S.K', x = ∑ γ, (b γ : S.P) * S.η (g γ) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      refine ⟨Pi.single q.2 q.1, ?_⟩
      rw [Finset.sum_eq_single q.2 (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
        (fun h => absurd (Finset.mem_univ q.2) h), Pi.single_eq_same]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨b + b', by simp [add_mul, Finset.sum_add_distrib]⟩
    | neg x _ hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨-b, by simp [Finset.sum_neg_distrib, neg_mul]⟩
  have hMmul : ∀ (a : S.K') y, y ∈ M → S.K'.subtype a * y ∈ M := by
    intro a y hy
    induction hy using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨(a * q.1, q.2), by simp [mul_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
  have hMA : ∀ x ∈ M, x ∈ S.A := fun x hx => by
    obtain ⟨b, rfl⟩ := hform x hx
    exact sum_mem fun γ _ => S.A.mul_mem (S.mem_A_of_mem_K' (b γ).2) (S.mem_A (g γ))
  obtain ⟨r, e, heM, he, hs⟩ := exists_orthonormal_span_of_mem (w := S.w.comap S.K'.subtype)
    (w' := S.w) S.K'.subtype (fun _ => rfl) S.surjective_comap_K' M hMmul (Set.range S.η)
    (fun r e heM he x hx => by
      obtain ⟨g', rfl⟩ := hx
      exact G.bestApprox_K' r e (fun i => by
        obtain ⟨b, hb⟩ := hform _ (heM i)
        exact ⟨m, b, g, hb⟩) he g')
    (Finset.univ.image fun γ => S.η (g γ)) (by
      intro x hx
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨AddSubgroup.subset_closure ⟨(1, γ), by simp⟩, ⟨g γ, rfl⟩⟩)
  choose C hC using fun γ => hs (S.η (g γ)) (Finset.mem_image_of_mem _ (Finset.mem_univ γ))
  choose B hB using fun b => hform _ (heM b)
  let y : Fin r → S.A := fun b => ⟨e b, hMA _ (heM b)⟩
  have hy1 : ∀ s, S.w (y s) ≤ 1 := fun s => by
    have h1 := he (Pi.single s 1)
    rw [rowNorm_single] at h1
    refine le_of_eq ?_
    rw [← h1]
    congr 1
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ s) h), Pi.single_eq_same, map_one, one_mul]
  have hy : ∀ d : Fin r → S.P, (∀ s, d s ∈ S.K') → ∀ s, S.w (d s) ≤ S.w (∑ b, d b * y b) := by
    intro d hd s
    calc S.w (d s) = (S.w.comap S.K'.subtype) ⟨d s, hd s⟩ := rfl
      _ ≤ rowNorm (S.w.comap S.K'.subtype) fun b => (⟨d b, hd b⟩ : S.K') :=
        valuation_le_rowNorm (fun b => (⟨d b, hd b⟩ : S.K')) s
      _ = S.w (∑ b, d b * y b) := (he _).symm
  -- the coefficient matrices are inverse to each other
  have hCB : ∀ γ δ, ∑ b, C γ b * B b δ = (Pi.single γ (1 : S.K') : Fin m → S.K') δ := by
    intro γ
    have h1 := hind (fun δ => ∑ b, C γ b * B b δ - (Pi.single γ (1 : S.K') : Fin m → S.K') δ) (by
      have e1 : S.η (g γ) = ∑ δ, ((∑ b, C γ b * B b δ : S.K') : S.P) * S.η (g δ) := by
        calc S.η (g γ) = ∑ b, (C γ b : S.P) * ∑ δ, (B b δ : S.P) * S.η (g δ) := by
              rw [hC γ]
              exact Finset.sum_congr rfl fun b _ => by rw [hB b]; rfl
          _ = ∑ δ, ((∑ b, C γ b * B b δ : S.K') : S.P) * S.η (g δ) := by
              simp only [Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              simp [Finset.sum_mul]
      have e2 : S.η (g γ) =
          ∑ δ, (((Pi.single γ (1 : S.K') : Fin m → S.K') δ : S.K') : S.P) * S.η (g δ) := by
        rw [Finset.sum_eq_single γ (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
          (fun h => absurd (Finset.mem_univ γ) h), Pi.single_eq_same]
        simp
      have e3 : ∑ δ, ((∑ b, C γ b * B b δ - (Pi.single γ (1 : S.K') : Fin m → S.K') δ : S.K') :
          S.P) * S.η (g δ) =
          ∑ δ, ((∑ b, C γ b * B b δ : S.K') : S.P) * S.η (g δ) -
            ∑ δ, (((Pi.single γ (1 : S.K') : Fin m → S.K') δ : S.K') : S.P) * S.η (g δ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun δ _ => by push_cast; ring
      rw [e3, ← e1, ← e2, sub_self])
    intro δ
    exact sub_eq_zero.1 (congrFun h1 δ)
  -- expand the Taylor series of `η(g)` in the orthonormal family
  have hT : ∀ γ, G.taylor ⟨S.η (g γ), S.mem_A (g γ)⟩ =
      ∑ b, subst G.base (S.taylorK' (C γ b)) * G.taylor (y b) := by
    intro γ
    have e1 : (⟨S.η (g γ), S.mem_A (g γ)⟩ : S.A) =
        ∑ b, (⟨C γ b, S.mem_A_of_mem_K' (C γ b).2⟩ : S.A) * y b := by
      apply Subtype.ext
      change S.η (g γ) = _
      rw [hC γ]
      simp [y]
    rw [e1, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul, G.taylor_K']
  have h1 : ∑ b, subst G.base (∑ γ, D γ * S.taylorK' (C γ b)) * G.taylor (y b) = 0 := by
    rw [← h0]
    simp only [hT, ← substAlgHom_apply hb, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  have hE : ∀ b, ∑ γ, D γ * S.taylorK' (C γ b) = 0 := fun b =>
    G.eq_zero_of_sum_subst_base_mul_taylor hy1 hy
      (fun b => isUnitBounded_finsetSum _ fun γ => (hD γ).mul (S.isUnitBounded_taylorK' _)) h1 b
  have key : D β = ∑ γ, D γ * S.taylorK' (∑ b, C γ b * B b β) := by
    simp [hCB, Pi.single_apply]
  rw [key]
  simp only [map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hE, zero_mul, Finset.sum_const_zero]

section Induced

variable {G} {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
  {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}

/-- **The induced pair on base substitutions.** Moving by `h` and substituting `τ` takes a series
in the base series to the series twisted by `h` and `σ`, in the base series. -/
theorem subst_map_subst_base (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (F : MvPowerSeries (Fin S.j) S.P) :
    subst τ (MvPowerSeries.map (h : S.P →+* S.P) (subst G.base F)) =
      subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) F)) := by
  obtain ⟨-, hτ0, -, hσ0, -, hbase⟩ := hτσ
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hmb : HasSubst fun i => MvPowerSeries.map (h : S.P →+* S.P) (G.base i) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, G.constantCoeff_base, map_zero]
  rw [map_subst hb, subst_comp_subst_apply hmb hτs, subst_comp_subst_apply hσs hb]
  simp only [hbase]

/-- Moving by `h` and substituting `τ` takes the Taylor series of an element `κ` of `K'` to the
twisted Taylor series of `κ` in the base series. -/
theorem subst_map_taylor_K' (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (κ : S.K') :
    subst τ (MvPowerSeries.map (h : S.P →+* S.P) (G.taylor ⟨κ, S.mem_A_of_mem_K' κ.2⟩)) =
      subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ))) := by
  rw [G.taylor_K', subst_map_subst_base hτσ]

/-- **Inverse pairs.** For an isometry `h` and a pair `(τ, σ)` induced by `h`, there are families
`τ'` and `σ'` with integral coefficients and no constant terms such that moving by `h⁻¹` and
substituting `τ'` fixes the Taylor series of `η(K)` and takes a series in the base series to the
series moved by `h⁻¹` with `σ'` substituted, in the base series. Twisting by `h⁻¹` and `σ'` is a
right inverse of twisting by `h` and `σ`. -/
theorem exists_inverse_of_isInducedPair (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (hh : ∀ x, S.w (h x) = S.w x) :
    ∃ (τ' : Fin G.n → MvPowerSeries (Fin G.n) S.P) (σ' : Fin S.j → MvPowerSeries (Fin S.j) S.P),
      (∀ m, HasIntegralCoeffs S.w (τ' m) ∧ constantCoeff (τ' m) = 0) ∧
      (∀ i, HasIntegralCoeffs S.w (σ' i) ∧ constantCoeff (σ' i) = 0) ∧
      (∀ g, subst τ' (MvPowerSeries.map (h.symm : S.P →+* S.P) (G.taylor ⟨S.η g, S.mem_A g⟩)) =
        G.taylor ⟨S.η g, S.mem_A g⟩) ∧
      (∀ F : MvPowerSeries (Fin S.j) S.P,
        subst τ' (MvPowerSeries.map (h.symm : S.P →+* S.P) (subst G.base F)) =
          subst G.base (subst σ' (MvPowerSeries.map (h.symm : S.P →+* S.P) F))) ∧
      ∀ F : MvPowerSeries (Fin S.j) S.P,
        subst σ (MvPowerSeries.map (h : S.P →+* S.P)
          (subst σ' (MvPowerSeries.map (h.symm : S.P →+* S.P) F))) = F := by
  obtain ⟨hτ, hτ0, hσ, hσ0, hfix, hbase⟩ := hτσ
  set hr : S.P →+* S.P := (h : S.P →+* S.P) with hr_def
  set hs : S.P →+* S.P := (h.symm : S.P →+* S.P) with hs_def
  have hhs : ∀ x, S.w (hs x) = S.w x := fun x => by
    show S.w (h.symm x) = S.w x
    rw [← hh (h.symm x), AlgEquiv.apply_symm_apply]
  have hsr : ∀ {ι : Type} (F : MvPowerSeries ι S.P),
      MvPowerSeries.map hs (MvPowerSeries.map hr F) = F :=
    fun F => by ext u; simp only [coeff_map]; exact h.symm_apply_apply _
  have hrs : ∀ {ι : Type} (F : MvPowerSeries ι S.P),
      MvPowerSeries.map hr (MvPowerSeries.map hs F) = F :=
    fun F => by ext u; simp only [coeff_map]; exact h.apply_symm_apply _
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hτ10 : ∀ m, constantCoeff (MvPowerSeries.map hs (τ m)) = 0 := fun m => by
    rw [constantCoeff_map, hτ0, map_zero]
  have hσ10 : ∀ i, constantCoeff (MvPowerSeries.map hs (σ i)) = 0 := fun i => by
    rw [constantCoeff_map, hσ0, map_zero]
  obtain ⟨τ', hτ'i, hτ'0, hτ'τ, -⟩ := (hτ.map hs hhs).exists_inverse hτ10
  obtain ⟨σ', hσ'i, hσ'0, -, hσσ'⟩ := (hσ.map hs hhs).exists_inverse hσ10
  have hτ1s : HasSubst fun m => MvPowerSeries.map hs (τ m) := hasSubst_of_constantCoeff_zero hτ10
  have hσ1s : HasSubst fun i => MvPowerSeries.map hs (σ i) := hasSubst_of_constantCoeff_zero hσ10
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero hτ'0
  have hσ's : HasSubst σ' := hasSubst_of_constantCoeff_zero hσ'0
  have hmb : HasSubst fun i => MvPowerSeries.map hs (G.base i) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, G.constantCoeff_base, map_zero]
  have hτX : (fun m => subst τ' (MvPowerSeries.map hs (τ m))) = X := funext hτ'τ
  have hund : ∀ F : MvPowerSeries (Fin G.n) S.P,
      subst τ' (MvPowerSeries.map hs (subst τ (MvPowerSeries.map hr F))) = F := fun F => by
    rw [map_subst hτs, hsr, subst_comp_subst_apply hτ1s hτ's, hτX, subst_self, id_eq]
  obtain ⟨Bv, hBv_def⟩ : ∃ Bv : Fin S.j → MvPowerSeries (Fin G.n) S.P,
      Bv = fun l => subst τ' (MvPowerSeries.map hs (G.base l)) := ⟨_, rfl⟩
  have hBvs : HasSubst Bv := hasSubst_of_constantCoeff_zero fun l => by
    rw [hBv_def]
    exact constantCoeff_subst_eq_zero hτ's hτ'0 (by
      rw [constantCoeff_map, G.constantCoeff_base, map_zero])
  have hBv : ∀ i, G.base i = subst Bv (MvPowerSeries.map hs (σ i)) := fun i => by
    conv_lhs => rw [← hund (G.base i)]
    rw [hbase, map_subst hb, subst_comp_subst_apply hmb hτ's, hBv_def]
  have hBσ : ∀ i, subst τ' (MvPowerSeries.map hs (G.base i)) = subst G.base (σ' i) := fun i => by
    have e1 : Bv i = subst G.base (σ' i) := by
      conv_rhs => rw [show G.base = fun l => subst Bv (MvPowerSeries.map hs (σ l)) from funext hBv]
      rw [← subst_comp_subst_apply hσ1s hBvs, hσσ' i, subst_X hBvs]
    rw [hBv_def] at e1
    exact e1
  have hσ'r : HasSubst fun i => MvPowerSeries.map hr (σ' i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, hσ'0, map_zero]
  have hσX : ∀ i, subst σ (MvPowerSeries.map hr (σ' i)) = X i := fun i => by
    have e1 := congrArg (MvPowerSeries.map hr) (hσσ' i)
    rw [map_subst hσ1s, map_X] at e1
    simpa only [hrs] using e1
  refine ⟨τ', σ', fun m => ⟨hτ'i m, hτ'0 m⟩, fun i => ⟨hσ'i i, hσ'0 i⟩, fun g => ?_,
    fun F => ?_, fun F => ?_⟩
  · exact (congrArg (fun F => subst τ' (MvPowerSeries.map hs F)) (hfix g)).symm.trans (hund _)
  · rw [map_subst hb, subst_comp_subst_apply hmb hτ's, subst_comp_subst_apply hσ's hb]
    simp only [hBσ]
  · rw [map_subst hσ's, hrs, subst_comp_subst_apply hσ'r hσs,
      show (fun i => subst σ (MvPowerSeries.map hr (σ' i))) = X from funext hσX, subst_self,
      id_eq]

/-- **Twisted Taylor series of coefficients.** Let `η(g_1), ..., η(g_m)` be linearly independent
over `K'`, and let `η(g₀) = ∑_β κ_β η(g_β)` with `κ_β ∈ K'`. For an isometry `h` and a pair
`(τ, σ)` induced by `h`, twisting the Taylor series of every `κ_β` by `h` and `σ` gives it back. -/
theorem subst_map_taylorK'_eq (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (hh : ∀ x, S.w (h x) = S.w x) {m : ℕ} {g : Fin m → K}
    (hind : ∀ a : Fin m → S.K', ∑ β, (a β : S.P) * S.η (g β) = 0 → a = 0) {g₀ : K}
    {κ : Fin m → S.K'} (hκ : S.η g₀ = ∑ β, (κ β : S.P) * S.η (g β)) (β : Fin m) :
    subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' (κ β))) = S.taylorK' (κ β) := by
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτσ.2.1
  let H : MvPowerSeries (Fin G.n) S.P →+* MvPowerSeries (Fin G.n) S.P :=
    (substAlgHom hτs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P))
  have hH : ∀ F, H F = subst τ (MvPowerSeries.map (h : S.P →+* S.P) F) := fun F =>
    substAlgHom_apply hτs _
  have hsum : G.taylor ⟨S.η g₀, S.mem_A g₀⟩ = ∑ γ, subst G.base (S.taylorK' (κ γ)) *
      G.taylor ⟨S.η (g γ), S.mem_A (g γ)⟩ := by
    have e1 : (⟨S.η g₀, S.mem_A g₀⟩ : S.A) = ∑ γ,
        (⟨κ γ, S.mem_A_of_mem_K' (κ γ).2⟩ : S.A) * ⟨S.η (g γ), S.mem_A (g γ)⟩ :=
      Subtype.ext (by simpa using hκ)
    rw [e1, map_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [map_mul, G.taylor_K']
  have hfix : ∀ g, H (G.taylor ⟨S.η g, S.mem_A g⟩) = G.taylor ⟨S.η g, S.mem_A g⟩ := fun g =>
    (hH _).trans (hτσ.2.2.2.2.1 g)
  have hbase : ∀ F, H (subst G.base F) =
      subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) F)) := fun F =>
    (hH _).trans (subst_map_subst_base hτσ F)
  have e1 := congrArg H hsum
  simp only [map_sum, map_mul, hfix, hbase] at e1
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have h0 : ∑ γ, subst G.base (S.taylorK' (κ γ) -
      subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' (κ γ)))) *
        G.taylor ⟨S.η (g γ), S.mem_A (g γ)⟩ = 0 := by
    simp only [subst_sub hb, sub_mul, Finset.sum_sub_distrib, ← hsum]
    rw [← e1, sub_self]
  have hD := G.eq_zero_of_sum_subst_base_mul_taylor_eta hind (fun γ =>
    (S.isUnitBounded_taylorK' (κ γ)).sub (unitNorm_subst_map_of_isUnitPolydiscAutomorphism
      hτσ.2.2.1 hτσ.2.2.2.1 (h : S.P →+* S.P) hh (S.isUnitBounded_taylorK' (κ γ))).1) h0 β
  exact (sub_eq_zero.1 hD).symm

end Induced

end GenericFrameSetting

end Arc

end Singularity
