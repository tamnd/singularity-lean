/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.CubeLink
import Singularity.Frames.FramePatching

/-!
# The cubes, log functions and models of the patching system of a frame

Let `A` be a link frame. Definition 11.3.1 of Volume 10 of the handbook builds the patching system `G(A)` from the cube frames `A_S` of Definition 11.1.7. This file builds the part of its data that does not involve visibility, with the cube frame `A_S = LinkFrame.cubeFrame A S` for each finite set `S` of variables:

* the space `L_S`, the cube of `A_S`, with the maps `p_{ST} : L_T → L_S` for `S ⊆ T`;
* the log functions `Φ_S`, the functions `q log |J|` on `L_S` with `q > 0` rational and `J` a stable ideal of `A_S`;
* the models `M_S`, the stable ideals of `A_S`, with the restriction `s|_T = s 𝒪_{X_T}` and the log function `λ_s = log |s|`.

It proves the parts of the axioms (D1) to (D3) of Definition 10.1.2 that are about these data, following part 3 of the proof of Proposition 11.3.2. The coordinates `ℓ_v` of (D2) are not treated here.

## The proof

(D1) is `Singularity.Frames.CubeLink`: `L_S` is compact and Hausdorff, and the maps `p_{ST}` are continuous and compose.

(D2) A stable ideal has positive norm at every point of the link (`LinkFrame.idealNorm_pos`), and its norm is continuous (Proposition 7.3.4) and at most `1`. So `q log |J|` is continuous and nonpositive. The constants are `0 = log |𝒪|` and `-1 = log |π|`. For `q = a/d` and `q' = b/d` with positive integers `a`, `b`, `d`, Proposition 7.1.6 gives `q log |J| + q' log |J'| = (1/d) log |J^a J'^b|` and `max(q log |J|, q' log |J'|) = (1/d) log |J^a + J'^b|`, and these ideals are stable by Proposition 11.1.5(3). The pullback of `q log |J|` along `p_{ST}` is `q log |J 𝒪_{X_T}|` by Proposition 11.3.2(2), and `J 𝒪_{X_T}` is stable.

(D3) The unit ideal is a model, and `λ_{s|_T}` is the pullback of `λ_s` by Proposition 11.3.2(2).

## Main definitions

* `LinkFrame.frameCube A S`: the space `L_S` of `G(A)`.
* `LinkFrame.frameProj A h`: the map `p_{ST} : L_T → L_S`.
* `LinkFrame.frameLogFns A S`: the log functions `Φ_S`.
* `LinkFrame.FrameModel A S`: the models `M_S`.
* `LinkFrame.frameRes A h`, `LinkFrame.frameLogFn A`: the restriction of models and `λ_s`.

## Main results

* `LinkFrame.continuous_frameProj`, `LinkFrame.frameProj_self`, `LinkFrame.frameProj_frameProj`: (D1).
* `LinkFrame.continuous_of_mem_frameLogFns`, `LinkFrame.nonpos_of_mem_frameLogFns`, `LinkFrame.zero_mem_frameLogFns`, `LinkFrame.neg_one_mem_frameLogFns`, `LinkFrame.add_mem_frameLogFns`, `LinkFrame.max_mem_frameLogFns`, `LinkFrame.smul_mem_frameLogFns`, `LinkFrame.comp_mem_frameLogFns`: (D2) without the coordinates.
* `LinkFrame.frameLogFn_mem`, `LinkFrame.frameLogFn_frameRes`: (D3).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Two positive rationals have a common denominator: `q = a / d` and `q' = b / d` with positive integers `a`, `b`, `d`. -/
theorem exists_nat_div_eq_of_pos {q q' : ℚ} (hq : 0 < q) (hq' : 0 < q') :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ q = a / d ∧ q' = b / d := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq).le
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq').le
  have ha0 : 0 < a := by have := Rat.num_pos.2 hq; omega
  have hb0 : 0 < b := by have := Rat.num_pos.2 hq'; omega
  have h₁ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
  have h₂ : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q'.den_pos.ne'
  refine ⟨a * q'.den, b * q.den, q.den * q'.den, Nat.mul_pos ha0 q'.den_pos,
    Nat.mul_pos hb0 q.den_pos, Nat.mul_pos q.den_pos q'.den_pos, ?_, ?_⟩
  · conv_lhs => rw [← Rat.num_div_den q, ha]
    push_cast
    rw [mul_div_mul_right _ _ h₂]
  · conv_lhs => rw [← Rat.num_div_den q', hb]
    push_cast
    rw [mul_comm (q.den : ℚ) q'.den, mul_div_mul_right _ _ h₁]

/-- `(n / d) log x = (1 / d) log (x ^ n)`. -/
theorem ratCast_div_mul_log (n d : ℕ) (x : ℝ) :
    ((n / d : ℚ) : ℝ) * Real.log x = ((1 / d : ℚ) : ℝ) * Real.log (x ^ n) := by
  rw [Real.log_pow]
  push_cast
  ring

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The space `L_S` of the patching system `G(A)` (Definition 11.3.1): the cube of the cube frame `A_S`. -/
abbrev frameCube (S : Finset Patching.Var) : Type u :=
  (A.cubeFrame S).cubeLink

/-- The map `p_{ST} : L_T → L_S` of `G(A)` for `S ⊆ T`, induced by the projection `X_T → X_S`. -/
noncomputable def frameProj {S T : Finset Patching.Var} (h : S ⊆ T) :
    A.frameCube T → A.frameCube S :=
  CubeFrame.cubeRestrict (CubeFrame.restricts_restrictMap (A.cubeFrame T) (A.cubeFrame S) h)

/-- The log functions `Φ_S` of `G(A)` (Definition 11.3.1): the functions `q log |J|` on `L_S` with `q > 0` rational and `J` a stable ideal of `A_S`. -/
def frameLogFns (S : Finset Patching.Var) : Set (A.frameCube S → ℝ) :=
  {f | ∃ (q : ℚ) (J : (A.cubeFrame S).frame.X.IdealSheafData), 0 < q ∧
    (A.cubeFrame S).frame.IsStable J ∧ f = fun z => (q : ℝ) * Real.log (z.1.idealNorm J)}

/-- The models `M_S` of `G(A)` (Definition 11.3.1): the stable ideals of `A_S`. -/
abbrev FrameModel (S : Finset Patching.Var) : Type u :=
  {J : (A.cubeFrame S).frame.X.IdealSheafData // (A.cubeFrame S).frame.IsStable J}

instance (S : Finset Patching.Var) : Nonempty (A.FrameModel S) :=
  ⟨⟨⊤, isStable_top _⟩⟩

/-- The restriction `s|_T = s 𝒪_{X_T}` of a model of `G(A)` (Definition 11.3.1), a stable ideal by Proposition 11.3.2(2). -/
noncomputable def frameRes {S T : Finset Patching.Var} (h : S ⊆ T) (s : A.FrameModel S) :
    A.FrameModel T :=
  ⟨s.1.comap (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h),
    (CubeFrame.restricts_restrictMap _ _ h).isStable (stalkIdeal_comap s.1 _) s.2⟩

/-- The log function `λ_s = log |s|` of a model of `G(A)` (Definition 11.3.1). -/
noncomputable def frameLogFn {S : Finset Patching.Var} (s : A.FrameModel S) (z : A.frameCube S) :
    ℝ :=
  Real.log (z.1.idealNorm s.1)

variable {A}

/-- (D1): `p_{ST}` is continuous. -/
theorem continuous_frameProj {S T : Finset Patching.Var} (h : S ⊆ T) :
    Continuous (A.frameProj h) :=
  CubeFrame.continuous_cubeRestrict _

/-- (D1): `p_{SS}` is the identity. -/
theorem frameProj_self {S : Finset Patching.Var} (h : S ⊆ S) (z : A.frameCube S) :
    A.frameProj h z = z := by
  have key : ∀ (q) (hq : (A.cubeFrame S).Restricts (A.cubeFrame S) q), q = 𝟙 _ →
      CubeFrame.cubeRestrict hq z = z := by
    rintro q hq rfl
    exact CubeFrame.cubeRestrict_self hq z
  exact key _ _ (CubeFrame.restrictMap_self _ h)

/-- (D1): `p_{RS} p_{ST} = p_{RT}`. -/
theorem frameProj_frameProj {R S T : Finset Patching.Var} (h₁ : R ⊆ S) (h₂ : S ⊆ T)
    (z : A.frameCube T) : A.frameProj h₁ (A.frameProj h₂ z) = A.frameProj (h₁.trans h₂) z := by
  have key : ∀ (q) (hq : (A.cubeFrame T).Restricts (A.cubeFrame R) q),
      CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h₂ ≫
        CubeFrame.restrictMap (A.cubeFrame S) (A.cubeFrame R) h₁ = q →
      A.frameProj h₁ (A.frameProj h₂ z) = CubeFrame.cubeRestrict hq z := by
    rintro q hq rfl
    exact CubeFrame.cubeRestrict_cubeRestrict _ _ hq z
  exact key _ _ (CubeFrame.restrictMap_comp _ _ _ h₁ h₂)

/-- (D2): a log function is continuous. -/
theorem continuous_of_mem_frameLogFns {S : Finset Patching.Var} {f : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) : Continuous f := by
  obtain ⟨q, J, -, hJ, rfl⟩ := hf
  exact continuous_const.mul (((LinkPoint.continuous_idealNorm J).comp continuous_subtype_val).log
    fun z => (idealNorm_pos hJ z.1).ne')

/-- (D2): a log function is nonpositive. -/
theorem nonpos_of_mem_frameLogFns {S : Finset Patching.Var} {f : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) (z : A.frameCube S) : f z ≤ 0 := by
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hq.le)
    (Real.log_nonpos (idealNorm_pos hJ z.1).le (z.1.idealNorm_le_one J))

/-- (D2): the constant `0 = log |𝒪|` is a log function. -/
theorem zero_mem_frameLogFns (S : Finset Patching.Var) : (fun _ => (0 : ℝ)) ∈ A.frameLogFns S :=
  ⟨1, ⊤, one_pos, isStable_top _, funext fun z => by simp [BethPoint.idealNorm_top]⟩

/-- (D2): the constant `-1 = log |π|` is a log function. -/
theorem neg_one_mem_frameLogFns (S : Finset Patching.Var) :
    (fun _ => (-1 : ℝ)) ∈ A.frameLogFns S :=
  ⟨1, (A.cubeFrame S).frame.boundary, one_pos, isStable_boundary _, funext fun z => by
    rw [z.1.idealNorm_boundary]
    simp⟩

/-- (D2): `q log |J| + q' log |J'| = (1/d) log |J^a J'^b|` for `q = a/d` and `q' = b/d`. -/
theorem add_mem_frameLogFns {S : Finset Patching.Var} {f g : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) (hg : g ∈ A.frameLogFns S) :
    (fun z => f z + g z) ∈ A.frameLogFns S := by
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  obtain ⟨q', J', hq', hJ', rfl⟩ := hg
  obtain ⟨a, b, d, -, -, hd, rfl, rfl⟩ := exists_nat_div_eq_of_pos hq hq'
  refine ⟨1 / d, J ^ a * J' ^ b, one_div_pos.2 (by exact_mod_cast hd),
    (hJ.pow a).mul (hJ'.pow b), funext fun z => ?_⟩
  have h₁ := idealNorm_pos hJ z.1
  have h₂ := idealNorm_pos hJ' z.1
  dsimp only
  rw [ratCast_div_mul_log, ratCast_div_mul_log, ← mul_add, BethPoint.idealNorm_mul,
    BethPoint.idealNorm_pow, BethPoint.idealNorm_pow,
    Real.log_mul (pow_pos h₁ a).ne' (pow_pos h₂ b).ne']

/-- (D2): `max(q log |J|, q' log |J'|) = (1/d) log |J^a + J'^b|` for `q = a/d` and `q' = b/d`. -/
theorem max_mem_frameLogFns {S : Finset Patching.Var} {f g : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) (hg : g ∈ A.frameLogFns S) :
    (fun z => max (f z) (g z)) ∈ A.frameLogFns S := by
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  obtain ⟨q', J', hq', hJ', rfl⟩ := hg
  obtain ⟨a, b, d, -, -, hd, rfl, rfl⟩ := exists_nat_div_eq_of_pos hq hq'
  refine ⟨1 / d, J ^ a ⊔ J' ^ b, one_div_pos.2 (by exact_mod_cast hd),
    (hJ.pow a).sup (hJ'.pow b), funext fun z => ?_⟩
  have h₁ := idealNorm_pos hJ z.1
  have h₂ := idealNorm_pos hJ' z.1
  dsimp only
  rw [ratCast_div_mul_log, ratCast_div_mul_log, ← mul_max_of_nonneg _ _ (by positivity),
    BethPoint.idealNorm_sup, BethPoint.idealNorm_pow, BethPoint.idealNorm_pow]
  rcases le_total (z.1.idealNorm J ^ a) (z.1.idealNorm J' ^ b) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log (pow_pos h₁ a) h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (pow_pos h₂ b) h)]

/-- (D2): the log functions are closed under positive rational multiples. -/
theorem smul_mem_frameLogFns {S : Finset Patching.Var} (q : ℚ) {f : A.frameCube S → ℝ}
    (hq : 0 < q) (hf : f ∈ A.frameLogFns S) : (fun z => (q : ℝ) * f z) ∈ A.frameLogFns S := by
  obtain ⟨q', J, hq', hJ, rfl⟩ := hf
  exact ⟨q * q', J, mul_pos hq hq', hJ, funext fun z => by push_cast; ring⟩

/-- (D2): the pullback of `q log |J|` along `p_{ST}` is `q log |J 𝒪_{X_T}|` (Proposition 11.3.2(2)). -/
theorem comp_mem_frameLogFns {S T : Finset Patching.Var} (h : S ⊆ T) {f : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) : (fun z => f (A.frameProj h z)) ∈ A.frameLogFns T := by
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  have hr := CubeFrame.restricts_restrictMap (A.cubeFrame T) (A.cubeFrame S) h
  refine ⟨q, J.comap (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h), hq,
    hr.isStable (stalkIdeal_comap J _) hJ, funext fun z => ?_⟩
  rw [CubeFrame.idealNorm_restrictLink hr z.1 (stalkIdeal_comap J _)]
  rfl

/-- (D3): the log function `λ_s` of a model is a log function. -/
theorem frameLogFn_mem {S : Finset Patching.Var} (s : A.FrameModel S) :
    A.frameLogFn s ∈ A.frameLogFns S :=
  ⟨1, s.1, one_pos, s.2, funext fun z => by simp [frameLogFn]⟩

/-- (D3): `λ_{s|_T}` is the pullback of `λ_s` along `p_{ST}` (Proposition 11.3.2(2)). -/
theorem frameLogFn_frameRes {S T : Finset Patching.Var} (h : S ⊆ T) (s : A.FrameModel S)
    (z : A.frameCube T) : A.frameLogFn (A.frameRes h s) z = A.frameLogFn s (A.frameProj h z) :=
  congrArg Real.log (CubeFrame.idealNorm_restrictLink (CubeFrame.restricts_restrictMap _ _ h) z.1
    (stalkIdeal_comap s.1 _))

end LinkFrame

end Singularity
