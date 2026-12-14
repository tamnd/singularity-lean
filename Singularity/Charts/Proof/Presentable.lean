/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselExtend

/-!
# Presentable elements and the specialization of the Hensel closure

This file is part II-b (second half) of the patch base of route Θ for Statement C♭ (item Θ3 of Statement C). Fix a subring `B ≤ 𝒪` of `Ω`. An element `x ∈ Ω` is *presentable* over `B` when `x = q(Y)` for a polynomial `q` over `B` and a solution `Y` in `Ω` of a Hensel system over `B` modulo the ideal of the open unit ball, which has solutions over every local contraction of `B`. The presentable elements form a subring `P(B)`. If `B` is local, then `P(B)` is Hensel closed and `δ`-Hensel closed, so it holds `Hens(B)` and every `δ`-Hensel closure of `B`. If `B` is moreover normal, then every local contraction `π` of `B` extends to a local contraction of `P(B)`: send `q(Y)` to `q^π(y)` for a solution `y` over `π`. This is well defined by the identity principle (`Charts.HenselSystem.eval₂_eq_zero`).

## Main results

* `Charts.PresentedSystem`: a Hensel system over `B` modulo the ideal of the open unit ball with a solution `Y` over the inclusion and solutions over every local contraction.
* `Charts.presentableSubring`: the subring `P(B)` of the presentable elements. It lies between `B` and `𝒪`.
* `Charts.isPresentable_of_root`: a root `ϑ` of a polynomial `P` with presentable coefficients is presentable when there are presentable `ϑ₀` and `w` with `|ϑ - ϑ₀| < 1` and `|P'(ϑ₀) w - 1| < 1`.
* `Charts.isHenselClosed_presentableSubring`, `Charts.isDeltaHenselClosed_presentableSubring`, `Charts.hensClosure_le_presentableSubring`, `Charts.deltaHens_le_presentableSubring`: for local `B`.
* `Charts.exists_specialize_presentableSubring`: for local normal `B`, a local contraction of `B` extends to a local contraction of `P(B)`, given on presentations by evaluation at solutions.
* `Charts.exists_specialize_hensClosure`: for local normal `D ≤ 𝒪`, a local contraction of `D` extends to a local contraction of `Hens(D)`.
-/

universe u

open MvPolynomial NNReal

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

section Presented

variable {B : Subring (HahnSeries ℝ κ)} (hB : B ≤ Valuation.integer (absVal (κ := κ)))

/-- A **presented system** over `B ≤ 𝒪`: a Hensel system over `B` modulo the ideal of the open unit ball, with a solution `Y` over the inclusion of `B` and a solution over every local contraction of `B`. -/
structure PresentedSystem where
  /-- The Hensel system. -/
  sys : HenselSystem B (ballIdeal hB)
  /-- The solution over the inclusion. -/
  Y : Fin sys.m → Ω
  /-- `Y` is a solution over the inclusion. -/
  hY : sys.IsSolution B.subtype Y
  /-- There are solutions over every local contraction. -/
  solvable : ∀ π : B →+* Ω, IsLocalContraction π → ∃ y, sys.IsSolution π y

namespace PresentedSystem

variable {hB}

/-- The presented system with no variables. -/
noncomputable def empty : PresentedSystem hB where
  sys := HenselSystem.empty
  Y := Fin.elim0
  hY := ⟨fun i => i.elim0, fun i => i.elim0⟩
  solvable _ _ := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Two presented systems side by side. -/
noncomputable def append (S T : PresentedSystem hB) : PresentedSystem hB where
  sys := S.sys.append T.sys
  Y := Fin.append S.Y T.Y
  hY := (S.sys.isSolution_append T.sys _ _).2 ⟨S.hY, T.hY⟩
  solvable π hπ := by
    obtain ⟨y, hy⟩ := S.solvable π hπ
    obtain ⟨z, hz⟩ := T.solvable π hπ
    exact ⟨_, (S.sys.isSolution_append T.sys y z).2 ⟨hy, hz⟩⟩

/-- `S` **presents** `x`: `x = q(Y)` for a polynomial `q` over `B`. -/
def Presents (S : PresentedSystem hB) (x : Ω) : Prop :=
  ∃ q : MvPolynomial (Fin S.sys.m) B, eval₂ B.subtype S.Y q = x

theorem presents_append_left {S : PresentedSystem hB} (T : PresentedSystem hB) {x : Ω}
    (h : S.Presents x) : (S.append T).Presents x := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨rename (Fin.castAdd T.sys.m) q, ?_⟩
  show eval₂ B.subtype (Fin.append S.Y T.Y) (rename (Fin.castAdd T.sys.m) q) = _
  rw [eval₂_rename, append_comp_castAdd]

theorem presents_append_right (S : PresentedSystem hB) {T : PresentedSystem hB} {x : Ω}
    (h : T.Presents x) : (S.append T).Presents x := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨rename (Fin.natAdd S.sys.m) q, ?_⟩
  show eval₂ B.subtype (Fin.append S.Y T.Y) (rename (Fin.natAdd S.sys.m) q) = _
  rw [eval₂_rename, append_comp_natAdd]

theorem presents_of_mem (S : PresentedSystem hB) {b : Ω} (hb : b ∈ B) : S.Presents b :=
  ⟨C ⟨b, hb⟩, eval₂_C _ _ _⟩

theorem Presents.add {S : PresentedSystem hB} {x x' : Ω} (h : S.Presents x)
    (h' : S.Presents x') : S.Presents (x + x') := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨q', rfl⟩ := h'
  exact ⟨q + q', eval₂_add _ _⟩

theorem Presents.mul {S : PresentedSystem hB} {x x' : Ω} (h : S.Presents x)
    (h' : S.Presents x') : S.Presents (x * x') := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨q', rfl⟩ := h'
  exact ⟨q * q', eval₂_mul _ _⟩

theorem Presents.neg {S : PresentedSystem hB} {x : Ω} (h : S.Presents x) :
    S.Presents (-x) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨-q, by rw [eval₂_neg]⟩

/-- The solution over the inclusion lies in the closed unit polydisc. -/
theorem absVal_Y_le_one (S : PresentedSystem hB) (i : Fin S.sys.m) : absVal (S.Y i) ≤ 1 :=
  S.sys.absVal_le_one_of_isSolution (isAdmissiblePoint_subtype hB) S.hY i

/-- A presented element lies in `𝒪`. -/
theorem absVal_le_one_of_presents {S : PresentedSystem hB} {x : Ω} (h : S.Presents x) :
    absVal x ≤ 1 := by
  obtain ⟨q, rfl⟩ := h
  exact absVal_eval₂_le_one (fun a => hB a.2) S.absVal_Y_le_one q

/-- The value `q(Y)` is at distance `< 1` from `q(y₀) ∈ B`. -/
theorem absVal_sub_aeval_lt (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B) :
    absVal (eval₂ B.subtype S.Y q - ((aeval S.sys.y₀ q : B) : Ω)) < 1 := by
  have e : ((aeval S.sys.y₀ q : B) : Ω) = eval₂ B.subtype (B.subtype ∘ S.sys.y₀) q :=
    HenselSystem.apply_aeval_eq_eval₂ B.subtype S.sys.y₀ q
  rw [e]
  exact absVal_eval₂_sub_lt (fun a => hB a.2) S.absVal_Y_le_one (fun i => hB (S.sys.y₀ i).2)
    (fun i => S.hY.2 i) q

/-- **Residue lift.** A presented element is at distance `< 1` from an element of `B`. -/
theorem exists_sub_lt_of_presents {S : PresentedSystem hB} {x : Ω} (h : S.Presents x) :
    ∃ b ∈ B, absVal (x - b) < 1 := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨_, (aeval S.sys.y₀ q).2, S.absVal_sub_aeval_lt q⟩

end PresentedSystem

/-- `x ∈ Ω` is **presentable** over `B`: some presented system over `B` presents it. -/
def IsPresentable (x : Ω) : Prop :=
  ∃ S : PresentedSystem hB, S.Presents x

/-- The subring `P(B)` of the **presentable** elements of `Ω` over `B`. -/
def presentableSubring : Subring Ω where
  carrier := {x | IsPresentable hB x}
  mul_mem' := by
    rintro x x' ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨S.append T, (S.presents_append_left T hS).mul (S.presents_append_right hT)⟩
  one_mem' := ⟨PresentedSystem.empty, PresentedSystem.presents_of_mem _ B.one_mem⟩
  add_mem' := by
    rintro x x' ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨S.append T, (S.presents_append_left T hS).add (S.presents_append_right hT)⟩
  zero_mem' := ⟨PresentedSystem.empty, PresentedSystem.presents_of_mem _ B.zero_mem⟩
  neg_mem' := by
    rintro x ⟨S, hS⟩
    exact ⟨S, hS.neg⟩

theorem le_presentableSubring : B ≤ presentableSubring hB := fun _ hb =>
  ⟨PresentedSystem.empty, PresentedSystem.presents_of_mem _ hb⟩

theorem presentableSubring_le_integer : presentableSubring hB ≤ 𝒪 := by
  rintro x ⟨S, hS⟩
  exact PresentedSystem.absVal_le_one_of_presents hS

variable {hB}

theorem mem_presentableSubring {x : Ω} : x ∈ presentableSubring hB ↔ IsPresentable hB x :=
  Iff.rfl

/-- A finite family of presentable elements has a common presented system. -/
theorem exists_presents_fin {N : ℕ} (x : Fin N → Ω) (hx : ∀ i, IsPresentable hB (x i)) :
    ∃ S : PresentedSystem hB, ∀ i, S.Presents (x i) := by
  induction N with
  | zero => exact ⟨PresentedSystem.empty, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨S, hS⟩ := hx 0
    obtain ⟨T, hT⟩ := ih (Fin.tail x) fun i => hx i.succ
    exact ⟨S.append T, Fin.cases (S.presents_append_left T hS)
      fun i => S.presents_append_right (hT i)⟩


/-! ### Roots -/

/-- The equation `Σ q_k(Y) Z ^ k` in the old variables `Y` and one new variable `Z`. -/
noncomputable def rootEquation {m d : ℕ} (q : Fin (d + 1) → MvPolynomial (Fin m) B) :
    MvPolynomial (Fin (m + 1)) B :=
  ∑ k : Fin (d + 1), rename (Fin.castAdd 1) (q k) * X (Fin.natAdd m 0) ^ (k : ℕ)

theorem eval₂_rootEquation {m d : ℕ} (q : Fin (d + 1) → MvPolynomial (Fin m) B)
    (φ : B →+* Ω) (y : Fin m → Ω) (t : Ω) :
    eval₂ φ (Fin.append y fun _ => t) (rootEquation q) =
      ∑ k : Fin (d + 1), eval₂ φ y (q k) * t ^ (k : ℕ) := by
  simp only [rootEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    append_comp_castAdd, Fin.append_right]

theorem eval₂_pderiv_rootEquation {m d : ℕ} (q : Fin (d + 1) → MvPolynomial (Fin m) B)
    (φ : B →+* Ω) (y : Fin m → Ω) (t : Ω) :
    eval₂ φ (Fin.append y fun _ => t) (pderiv (Fin.natAdd m 0) (rootEquation q)) =
      ∑ k : Fin (d + 1), eval₂ φ y (q k) * ((k : ℕ) * t ^ ((k : ℕ) - 1)) := by
  simp only [rootEquation, map_sum, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_natAdd_rename_castAdd, zero_mul, zero_add, mul_one, eval₂_sum, eval₂_mul,
    eval₂_pow, eval₂_X, eval₂_natCast, eval₂_rename, append_comp_castAdd, Fin.append_right]

theorem eval_eq_sum_fin (P : Polynomial Ω) (t : Ω) :
    P.eval t = ∑ k : Fin (P.natDegree + 1), P.coeff k * t ^ (k : ℕ) := by
  rw [Polynomial.eval_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun k => P.coeff k * t ^ k) _).symm

theorem derivative_eval_eq_sum_fin (P : Polynomial Ω) (t : Ω) :
    P.derivative.eval t =
      ∑ k : Fin (P.natDegree + 1), P.coeff k * ((k : ℕ) * t ^ ((k : ℕ) - 1)) := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun n => by simp) _
    (Nat.lt_succ_self _), ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * k * t ^ (k - 1))]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

namespace PresentedSystem

/-- **Roots over a presented system.** If `S` presents the coefficients of `P`, a point `ϑ₀` and a number `w` with `|ϑ - ϑ₀| < 1` and `|P'(ϑ₀) w - 1| < 1` for a root `ϑ` of `P`, then `ϑ` is presentable: extend `S` by the equation `P(Z) = 0`. -/
theorem isPresentable_of_root (S : PresentedSystem hB) (P : Polynomial Ω)
    (hP : ∀ k : Fin (P.natDegree + 1), S.Presents (P.coeff k)) {ϑ ϑ₀ w : Ω}
    (hϑ : P.eval ϑ = 0) (hϑ₀ : S.Presents ϑ₀) (hϑϑ₀ : absVal (ϑ - ϑ₀) < 1)
    (hw : S.Presents w) (hw1 : absVal (P.derivative.eval ϑ₀ * w - 1) < 1) :
    IsPresentable hB ϑ := by
  choose q hq using hP
  set H := rootEquation q with hHdef
  have hHe : ∀ t, eval₂ B.subtype (Fin.append S.Y fun _ : Fin 1 => t) H = P.eval t :=
      fun t => by
    rw [hHdef, eval₂_rootEquation, eval_eq_sum_fin]
    simp only [hq]
  have hH'e : ∀ t,
      eval₂ B.subtype (Fin.append S.Y fun _ : Fin 1 => t) (pderiv (Fin.natAdd S.sys.m 0) H) =
        P.derivative.eval t := fun t => by
    rw [hHdef, eval₂_pderiv_rootEquation, derivative_eval_eq_sum_fin]
    simp only [hq]
  obtain ⟨z₀, hz₀B, hz₀⟩ := exists_sub_lt_of_presents hϑ₀
  obtain ⟨w₀, hw₀B, hw₀⟩ := exists_sub_lt_of_presents hw
  have hϑ₀1 := absVal_le_one_of_presents hϑ₀
  have hw1' := absVal_le_one_of_presents hw
  have hϑ1 : absVal ϑ ≤ 1 := by
    rw [show ϑ = (ϑ - ϑ₀) + ϑ₀ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hϑϑ₀.le hϑ₀1)
  let v₀ : Fin (S.sys.m + 1) → B := Fin.append S.sys.y₀ fun _ : Fin 1 => ⟨z₀, hz₀B⟩
  have hb1 : ∀ a : B, absVal (B.subtype a) ≤ 1 := fun a => hB a.2
  have hpt :
      ∀ t, absVal t ≤ 1 → ∀ i, absVal ((Fin.append S.Y fun _ : Fin 1 => t) i) ≤ 1 := by
    intro t ht i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact S.absVal_Y_le_one i
    · rw [Fin.append_right]; exact ht
  have hv₀1 : ∀ i, absVal ((B.subtype ∘ v₀) i) ≤ 1 := fun i => hb1 _
  have hclose :
      ∀ i, absVal ((Fin.append S.Y fun _ : Fin 1 => ϑ₀) i - (B.subtype ∘ v₀) i) < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [v₀, Function.comp_apply, Fin.append_left]; exact S.hY.2 i
    · simp only [v₀, Function.comp_apply, Fin.append_right]; exact hz₀
  have hclose' :
      ∀ i, absVal ((Fin.append S.Y fun _ : Fin 1 => ϑ) i -
        (Fin.append S.Y fun _ : Fin 1 => ϑ₀) i) < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, sub_self, map_zero]; exact zero_lt_one
    · simp only [Fin.append_right]; exact hϑϑ₀
  have hPϑ₀ : absVal (P.eval ϑ₀) < 1 := by
    have h := absVal_eval₂_sub_lt hb1 (hpt ϑ hϑ1) (hpt ϑ₀ hϑ₀1) hclose' H
    rwa [hHe, hHe, hϑ, zero_sub, Valuation.map_neg] at h
  have hH : ∀ j : Fin 1, aeval v₀ ((fun _ => H) j) ∈ ballIdeal hB := fun _ => by
    rw [mem_ballIdeal]
    have e : ((aeval v₀ H : B) : Ω) = eval₂ B.subtype (B.subtype ∘ v₀) H :=
      HenselSystem.apply_aeval_eq_eval₂ B.subtype v₀ H
    have h := absVal_eval₂_sub_lt hb1 (hpt ϑ₀ hϑ₀1) hv₀1 hclose H
    rw [hHe] at h
    rw [e, show eval₂ B.subtype (B.subtype ∘ v₀) H =
      P.eval ϑ₀ - (P.eval ϑ₀ - eval₂ B.subtype (B.subtype ∘ v₀) H) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hPϑ₀ h)
  have hJ : ∃ w', aeval v₀ (Matrix.of fun i j : Fin 1 =>
      pderiv (Fin.natAdd S.sys.m j) ((fun _ => H) i)).det * w' - 1 ∈ ballIdeal hB := by
    refine ⟨⟨w₀, hw₀B⟩, ?_⟩
    rw [Matrix.det_unique, mem_ballIdeal]
    have e : ((aeval v₀ (pderiv (Fin.natAdd S.sys.m 0) H) : B) : Ω) =
        eval₂ B.subtype (B.subtype ∘ v₀) (pderiv (Fin.natAdd S.sys.m 0) H) :=
      HenselSystem.apply_aeval_eq_eval₂ B.subtype v₀ _
    have h :=
      absVal_eval₂_sub_lt hb1 (hpt ϑ₀ hϑ₀1) hv₀1 hclose (pderiv (Fin.natAdd S.sys.m 0) H)
    have ha0 := absVal_eval₂_le_one hb1 hv₀1 (pderiv (Fin.natAdd S.sys.m 0) H)
    rw [hH'e] at h
    set a0 := eval₂ B.subtype (B.subtype ∘ v₀) (pderiv (Fin.natAdd S.sys.m 0) H)
    set a1 := P.derivative.eval ϑ₀
    show absVal (((aeval v₀ (pderiv (Fin.natAdd S.sys.m 0) H) : B) : Ω) * w₀ - 1) < 1
    rw [e, show a0 * w₀ - 1 = (a1 * w - 1) - (a1 - a0) * w + a0 * (w₀ - w) by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt
      ((Valuation.map_sub _ _ _).trans_lt (max_lt hw1 ?_)) ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hw1') h
    · rw [map_mul, Valuation.map_sub_swap]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha0) hw₀
  let S' : PresentedSystem hB :=
    { sys := S.sys.extend (fun _ => H) (fun _ => ⟨z₀, hz₀B⟩) hH hJ
      Y := Fin.append S.Y fun _ : Fin 1 => ϑ
      hY := (S.sys.isSolution_extend _ _ hH hJ _ _).2 ⟨S.hY, fun _ => by rw [hHe]; exact hϑ,
        fun _ => by
          show absVal (ϑ - z₀) < 1
          rw [show ϑ - z₀ = (ϑ - ϑ₀) + (ϑ₀ - z₀) by ring]
          exact (Valuation.map_add _ _ _).trans_lt (max_lt hϑϑ₀ hz₀)⟩
      solvable := fun π hπ => by
        obtain ⟨y, hy⟩ := S.solvable π hπ
        obtain ⟨z, hz⟩ := S.sys.exists_isSolution_extend_one _ _ hH hJ hπ hy
        exact ⟨_, hz⟩ }
  refine ⟨S', X (Fin.natAdd S.sys.m 0), ?_⟩
  show eval₂ B.subtype (Fin.append S.Y fun _ : Fin 1 => ϑ) (X (Fin.natAdd S.sys.m 0)) = ϑ
  rw [eval₂_X, Fin.append_right]

end PresentedSystem

/-- **Roots.** A root `ϑ` of a polynomial `P` with presentable coefficients is presentable when there are presentable `ϑ₀` and `w` with `|ϑ - ϑ₀| < 1` and `|P'(ϑ₀) w - 1| < 1`. -/
theorem isPresentable_of_root (P : Polynomial Ω) (hP : ∀ k, IsPresentable hB (P.coeff k))
    {ϑ ϑ₀ w : Ω} (hϑ : P.eval ϑ = 0) (hϑ₀ : IsPresentable hB ϑ₀)
    (hϑϑ₀ : absVal (ϑ - ϑ₀) < 1)
    (hw : IsPresentable hB w) (hw1 : absVal (P.derivative.eval ϑ₀ * w - 1) < 1) :
    IsPresentable hB ϑ := by
  obtain ⟨S, hS⟩ :=
    exists_presents_fin (fun k : Fin (P.natDegree + 1) => P.coeff k) fun k => hP k
  obtain ⟨T, hT⟩ := hϑ₀
  obtain ⟨U, hU⟩ := hw
  exact (S.append (T.append U)).isPresentable_of_root P
    (fun k => (S.presents_append_left _ (hS k)))
    hϑ (S.presents_append_right (T.presents_append_left U hT)) hϑϑ₀
    (S.presents_append_right (T.presents_append_right hU)) hw1

/-- **Inverses.** The inverse of a presentable `s` with `|s| = 1` is presentable when `s` is at distance `< 1` from a presentable `s₀` with presentable inverse. -/
theorem isPresentable_inv_of_sub_lt {s s₀ : Ω} (hs : IsPresentable hB s) (hs1 : absVal s = 1)
    (hs₀ : absVal (s - s₀) < 1) (hinv : IsPresentable hB s₀⁻¹) :
    IsPresentable hB s⁻¹ := by
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs1; exact zero_ne_one hs1
  have hs₀1 : absVal s₀ = 1 := by
    rw [← hs1, ← Valuation.map_neg, neg_sub] at hs₀
    rw [Valuation.map_eq_of_sub_lt _ hs₀, hs1]
  have hs₀0 : s₀ ≠ 0 := fun h => by rw [h, map_zero] at hs₀1; exact zero_ne_one hs₀1
  refine isPresentable_of_root (Polynomial.C s * Polynomial.X - 1) (fun k => ?_)
    (ϑ₀ := s₀⁻¹) (w := s₀⁻¹) ?_ hinv ?_ hinv ?_
  · show _ ∈ presentableSubring hB
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    refine (presentableSubring hB).sub_mem ?_ ?_
    · split_ifs
      · exact hs
      · exact (presentableSubring hB).zero_mem
    · split_ifs
      · exact (presentableSubring hB).one_mem
      · exact (presentableSubring hB).zero_mem
  · simp [hs0]
  · have e : s⁻¹ - s₀⁻¹ = (s₀ - s) * s⁻¹ * s₀⁻¹ := by
      rw [show (s₀ - s) * s⁻¹ * s₀⁻¹ =
          s⁻¹ * (s₀ * s₀⁻¹) - s₀⁻¹ * (s * s⁻¹) by ring,
        mul_inv_cancel₀ hs₀0, mul_inv_cancel₀ hs0, mul_one, mul_one]
    rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hs1, hs₀1, inv_one, mul_one, mul_one,
      Valuation.map_sub_swap]
    exact hs₀
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_one,
      sub_zero, Polynomial.eval_C]
    rw [show s * s₀⁻¹ - 1 = (s - s₀) * s₀⁻¹ by rw [sub_mul, mul_inv_cancel₀ hs₀0],
      map_mul, map_inv₀, hs₀1, inv_one, mul_one]
    exact hs₀

/-- **Inverses over a local `B`.** The inverse of a presentable element of absolute value `1` is presentable. -/
theorem isPresentable_inv (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B) {s : Ω}
    (hs : IsPresentable hB s) (hs1 : absVal s = 1) : IsPresentable hB s⁻¹ := by
  obtain ⟨S, hS⟩ := hs
  obtain ⟨s₀, hs₀B, hs₀⟩ := S.exists_sub_lt_of_presents hS
  have hs₀1 : absVal s₀ = 1 := by
    rw [← hs1, ← Valuation.map_neg, neg_sub] at hs₀
    rw [Valuation.map_eq_of_sub_lt _ hs₀, hs1]
  exact isPresentable_inv_of_sub_lt ⟨S, hS⟩ hs1 hs₀
    (le_presentableSubring hB (hloc s₀ hs₀B hs₀1))

/-- A polynomial with coefficients in `𝒪` maps two points of `𝒪` at distance `< 1` to two values at distance `< 1`. -/
theorem absVal_eval_sub_eval_lt {P : Polynomial Ω} (hP : ∀ k, absVal (P.coeff k) ≤ 1)
    {a b : Ω} (ha : absVal a ≤ 1) (hb : absVal b ≤ 1) (hab : absVal (a - b) < 1) :
    absVal (P.eval a - P.eval b) < 1 := by
  have hpow : ∀ k : ℕ, absVal (a ^ k - b ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b by ring]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one₀ zero_le ha)) hab
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) ih
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [← mul_sub, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hP k)) (hpow k)

/-- **Hensel roots.** Over a local `B`, a root `ϑ` of a polynomial `P` with presentable coefficients is presentable when there is a presentable `ϑ₀` with `|ϑ - ϑ₀| < 1` and `|P'(ϑ₀)| = 1`. -/
theorem isPresentable_of_root_of_absVal_eq_one (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B)
    (P : Polynomial Ω) (hP : ∀ k, IsPresentable hB (P.coeff k)) {ϑ ϑ₀ : Ω}
    (hϑ : P.eval ϑ = 0) (hϑ₀ : IsPresentable hB ϑ₀) (hϑϑ₀ : absVal (ϑ - ϑ₀) < 1)
    (hd : absVal (P.derivative.eval ϑ₀) = 1) : IsPresentable hB ϑ := by
  have hc : ∀ k, P.derivative.coeff k ∈ presentableSubring hB := fun k => by
    rw [Polynomial.coeff_derivative]
    exact (presentableSubring hB).mul_mem (hP _)
      ((presentableSubring hB).add_mem (natCast_mem _ k) (presentableSubring hB).one_mem)
  have hdP : IsPresentable hB (P.derivative.eval ϑ₀) := by
    show P.derivative.eval ϑ₀ ∈ presentableSubring hB
    rw [Polynomial.eval_eq_sum_range]
    exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hc k) (Subring.pow_mem _ hϑ₀ k)
  have h0 : P.derivative.eval ϑ₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hd; exact zero_ne_one hd
  refine isPresentable_of_root P hP hϑ hϑ₀ hϑϑ₀ (isPresentable_inv hloc hdP hd) ?_
  rw [mul_inv_cancel₀ h0, sub_self, map_zero]
  exact zero_lt_one

variable (hB) in
/-- Over a local `B`, the presentable subring is **Hensel closed**. -/
theorem isHenselClosed_presentableSubring (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B) :
    IsHenselClosed (presentableSubring hB) := by
  refine ⟨fun s hs hs1 => isPresentable_inv hloc hs hs1,
    fun P _ hP ϑ hϑ hd ⟨ϑ₀, hϑ₀, hϑϑ₀⟩ => ?_⟩
  refine isPresentable_of_root_of_absVal_eq_one hloc P hP hϑ hϑ₀ hϑϑ₀ ?_
  have hcoeff : ∀ k, (P.derivative.coeff k) ∈ presentableSubring hB := fun k => by
    rw [Polynomial.coeff_derivative]
    exact (presentableSubring hB).mul_mem (hP _)
      ((presentableSubring hB).add_mem (natCast_mem _ k) (presentableSubring hB).one_mem)
  have hϑ₀1 : absVal ϑ₀ ≤ 1 := presentableSubring_le_integer hB hϑ₀
  have hϑ1 : absVal ϑ ≤ 1 := by
    rw [show ϑ = (ϑ - ϑ₀) + ϑ₀ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hϑϑ₀.le hϑ₀1)
  have hd' :
      absVal (P.derivative.eval ϑ₀ - P.derivative.eval ϑ) < absVal (P.derivative.eval ϑ) := by
    rw [hd]
    refine absVal_eval_sub_eval_lt (fun k => presentableSubring_le_integer hB (hcoeff k))
      hϑ₀1 hϑ1 ?_
    rwa [← Valuation.map_neg, neg_sub]
  rw [Valuation.map_eq_of_sub_lt _ hd', hd]

variable (hB) in
/-- Over a local `B`, the presentable subring is **`δ`-Hensel closed** for every `δ`. -/
theorem isDeltaHenselClosed_presentableSubring (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B)
    (δ : Ω) : IsDeltaHenselClosed δ (presentableSubring hB) :=
  ⟨fun _ hu hδ => isPresentable_inv hloc hu hδ.1,
    fun P _ hP _ hϑ _ hϑ₀ hϑϑ₀ hδ =>
      isPresentable_of_root_of_absVal_eq_one hloc P hP hϑ hϑ₀ hϑϑ₀ hδ.1⟩

variable (hB) in
/-- Over a local `B`, `Hens(B) ≤ P(B)`. -/
theorem hensClosure_le_presentableSubring (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B) :
    hensClosure B ≤ presentableSubring hB :=
  hensClosure_le (le_presentableSubring hB) (isHenselClosed_presentableSubring hB hloc)

variable (hB) in
/-- Over a local `B`, the `δ`-Hensel closure of `B` lies in `P(B)`. -/
theorem deltaHens_le_presentableSubring (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B)
    (δ : Ω) :
    deltaHens B δ ≤ presentableSubring hB :=
  deltaHens_le (le_presentableSubring hB) (isDeltaHenselClosed_presentableSubring hB hloc δ)

end Presented

/-! ### Specialization -/

section Specialize

variable {B : Subring (HahnSeries ℝ κ)} (hB : B ≤ Valuation.integer (absVal (κ := κ)))
  [IsIntegrallyClosed B]

namespace PresentedSystem

variable {hB}

/-- **Well-definedness of specialization.** Two presentations of the same element give the same value at solutions over a local contraction, by the identity principle. -/
theorem eval₂_eq_of_eq (S T : PresentedSystem hB) {π : B →+* Ω} (hπ : IsLocalContraction π)
    {q : MvPolynomial (Fin S.sys.m) B} {r : MvPolynomial (Fin T.sys.m) B}
    (hqr : eval₂ B.subtype S.Y q = eval₂ B.subtype T.Y r) {y : Fin S.sys.m → Ω}
    {z : Fin T.sys.m → Ω} (hy : S.sys.IsSolution π y) (hz : T.sys.IsSolution π z) :
    eval₂ π y q = eval₂ π z r := by
  have := isPrime_ballIdeal hB
  have key : eval₂ π (Fin.append y z)
      (rename (Fin.castAdd T.sys.m) q - rename (Fin.natAdd S.sys.m) r) = 0 :=
    (S.sys.append T.sys).eval₂_eq_zero (isAdmissiblePoint_subtype hB)
    Subtype.val_injective (isAdmissiblePoint_ballIdeal_iff.2 hπ)
    ((S.sys.isSolution_append T.sys _ _).2 ⟨S.hY, T.hY⟩)
    ((S.sys.isSolution_append T.sys y z).2 ⟨hy, hz⟩)
    (q := rename (Fin.castAdd T.sys.m) q - rename (Fin.natAdd S.sys.m) r)
    (by
      show eval₂ B.subtype (Fin.append S.Y T.Y) _ = 0
      rw [eval₂_sub, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd, hqr,
        sub_self])
  rwa [eval₂_sub, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd,
    sub_eq_zero] at key

end PresentedSystem

variable {hB}

open Classical in
/-- The value of the specialization at `x = q(Y)`: `q^π(y)` for a solution `y` over `π`. -/
noncomputable def specializeFun {π : B →+* Ω} (hπ : IsLocalContraction π)
    (x : presentableSubring hB) : Ω :=
  eval₂ π (Classical.choose ((Classical.choose (mem_presentableSubring.1 x.2)).solvable π hπ))
    (Classical.choose (Classical.choose_spec (mem_presentableSubring.1 x.2)))

theorem specializeFun_eq {π : B →+* Ω} (hπ : IsLocalContraction π) {x : presentableSubring hB}
    (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B)
    (hq : eval₂ B.subtype S.Y q = x) {y : Fin S.sys.m → Ω} (hy : S.sys.IsSolution π y) :
    specializeFun hπ x = eval₂ π y q :=
  PresentedSystem.eval₂_eq_of_eq _ _ hπ
    (by rw [Classical.choose_spec (Classical.choose_spec (mem_presentableSubring.1 x.2)), hq])
    (Classical.choose_spec ((Classical.choose (mem_presentableSubring.1 x.2)).solvable π hπ)) hy

omit [IsIntegrallyClosed B] in
/-- Every element of `P(B)` has a presentation with a solution over `π`. -/
private theorem exists_presentation {π : B →+* Ω} (hπ : IsLocalContraction π)
    (x : presentableSubring hB) :
    ∃ (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B) (y : Fin S.sys.m → Ω),
      eval₂ B.subtype S.Y q = x ∧ S.sys.IsSolution π y := by
  obtain ⟨S, q, hq⟩ := mem_presentableSubring.1 x.2
  obtain ⟨y, hy⟩ := S.solvable π hπ
  exact ⟨S, q, y, hq, hy⟩

/-- The **specialization** `P(B) → Ω` of a local contraction `π` of `B`. -/
noncomputable def specialize {π : B →+* Ω} (hπ : IsLocalContraction π) :
    presentableSubring hB →+* Ω where
  toFun := specializeFun hπ
  map_one' := by
    obtain ⟨y, hy⟩ := (PresentedSystem.empty (hB := hB)).solvable π hπ
    rw [specializeFun_eq hπ (x := 1) PresentedSystem.empty 1 (by rw [eval₂_one]; rfl) hy,
      eval₂_one]
  map_mul' x x' := by
    obtain ⟨S, q, y, hq, hy⟩ := exists_presentation hπ x
    obtain ⟨T, r, z, hr, hz⟩ := exists_presentation hπ x'
    have hyz := (S.sys.isSolution_append T.sys y z).2 ⟨hy, hz⟩
    rw [specializeFun_eq hπ S q hq hy, specializeFun_eq hπ T r hr hz,
      specializeFun_eq hπ (S.append T) (rename (Fin.castAdd T.sys.m) q *
        rename (Fin.natAdd S.sys.m) r) ?_ hyz]
    · show eval₂ π (Fin.append y z) _ = _
      rw [eval₂_mul, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd]
    · show eval₂ B.subtype (Fin.append S.Y T.Y) _ = _
      rw [eval₂_mul, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd,
        hq, hr]
      rfl
  map_zero' := by
    obtain ⟨y, hy⟩ := (PresentedSystem.empty (hB := hB)).solvable π hπ
    rw [specializeFun_eq hπ (x := 0) PresentedSystem.empty 0 (by rw [eval₂_zero]; rfl) hy,
      eval₂_zero]
  map_add' x x' := by
    obtain ⟨S, q, y, hq, hy⟩ := exists_presentation hπ x
    obtain ⟨T, r, z, hr, hz⟩ := exists_presentation hπ x'
    have hyz := (S.sys.isSolution_append T.sys y z).2 ⟨hy, hz⟩
    rw [specializeFun_eq hπ S q hq hy, specializeFun_eq hπ T r hr hz,
      specializeFun_eq hπ (S.append T) (rename (Fin.castAdd T.sys.m) q +
        rename (Fin.natAdd S.sys.m) r) ?_ hyz]
    · show eval₂ π (Fin.append y z) _ = _
      rw [eval₂_add, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd]
    · show eval₂ B.subtype (Fin.append S.Y T.Y) _ = _
      rw [eval₂_add, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd,
        hq, hr]
      rfl

theorem specialize_eq {π : B →+* Ω} (hπ : IsLocalContraction π) {x : presentableSubring hB}
    (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B)
    (hq : eval₂ B.subtype S.Y q = x) {y : Fin S.sys.m → Ω} (hy : S.sys.IsSolution π y) :
    specialize hπ x = eval₂ π y q :=
  specializeFun_eq hπ S q hq hy

/-- The specialization extends `π`. -/
theorem specialize_coe {π : B →+* Ω} (hπ : IsLocalContraction π) (b : B) :
    specialize hπ ⟨b, le_presentableSubring hB b.2⟩ = π b := by
  obtain ⟨y, hy⟩ := (PresentedSystem.empty (hB := hB)).solvable π hπ
  rw [specialize_eq hπ (x := ⟨b, le_presentableSubring hB b.2⟩)
    PresentedSystem.empty (C b) (eval₂_C _ _ _) hy, eval₂_C]

/-- The specialization is a local contraction. -/
theorem isLocalContraction_specialize {π : B →+* Ω} (hπ : IsLocalContraction π) :
    IsLocalContraction (specialize (hB := hB) hπ) := by
  have hπ' := (isAdmissiblePoint_ballIdeal_iff (hB := hB)).2 hπ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨S, q, y, hq, hy⟩ := exists_presentation hπ x
    rw [specialize_eq hπ S q hq hy]
    exact absVal_eval₂_le_one hπ.1 (S.sys.absVal_le_one_of_isSolution hπ' hy) q
  · obtain ⟨S, q, y, hq, hy⟩ := exists_presentation hπ x
    rw [specialize_eq hπ S q hq hy]
    have hb := S.absVal_sub_aeval_lt q
    rw [hq] at hb
    have hb1 : absVal ((aeval S.sys.y₀ q : B) : Ω) < 1 := by
      rw [show ((aeval S.sys.y₀ q : B) : Ω) =
        (x : Ω) - ((x : Ω) - ((aeval S.sys.y₀ q : B) : Ω)) by ring]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hx hb)
    have hπb := hπ.2 _ hb1
    rw [HenselSystem.apply_aeval_eq_eval₂] at hπb
    have hd := absVal_eval₂_sub_lt hπ.1 (S.sys.absVal_le_one_of_isSolution hπ' hy)
      (fun i => hπ.1 (S.sys.y₀ i)) (fun i => hy.2 i) q
    rw [show eval₂ π y q =
        (eval₂ π y q - eval₂ π (π ∘ S.sys.y₀) q) + eval₂ π (π ∘ S.sys.y₀) q by
      ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hd hπb)

variable (hB) in
/-- **Specialization of presentable elements.** Over a normal `B ≤ 𝒪`, a local contraction `π` of `B` extends to a local contraction `σ` of `P(B)`, with `σ(q(Y)) = q^π(y)` for every presented system and every solution `y` over `π`. -/
theorem exists_specialize_presentableSubring {π : B →+* Ω} (hπ : IsLocalContraction π) :
    ∃ σ : presentableSubring hB →+* Ω, IsLocalContraction σ ∧
      (∀ b : B, σ ⟨b, le_presentableSubring hB b.2⟩ = π b) ∧
      ∀ (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B) (x : presentableSubring hB),
        eval₂ B.subtype S.Y q = x → ∀ y, S.sys.IsSolution π y → σ x = eval₂ π y q :=
  ⟨specialize hπ, isLocalContraction_specialize hπ, specialize_coe hπ,
    fun S q _ hq _ hy => specialize_eq hπ S q hq hy⟩

end Specialize

/-- **Specialization of the Hensel closure.** For a local normal subring `D ≤ 𝒪`, every local contraction of `D` extends to a local contraction of `Hens(D)`. -/
theorem exists_specialize_hensClosure {D : Subring Ω} (hD : D ≤ 𝒪) [IsIntegrallyClosed D]
    (hDloc : ∀ x ∈ D, absVal x = 1 → x⁻¹ ∈ D) {π : D →+* Ω}
    (hπ : IsLocalContraction π) :
    ∃ σ : hensClosure D →+* Ω, IsLocalContraction σ ∧
      ∀ x : D, σ ⟨x, le_hensClosure D x.2⟩ = π x := by
  obtain ⟨σ, h1, h2, -⟩ := exists_specialize_presentableSubring hD hπ
  refine ⟨σ.comp (Subring.inclusion (hensClosure_le_presentableSubring hD hDloc)),
    ⟨fun x => h1.1 _, fun x hx => h1.2 _ hx⟩, fun x => h2 x⟩

end Singularity.Charts
