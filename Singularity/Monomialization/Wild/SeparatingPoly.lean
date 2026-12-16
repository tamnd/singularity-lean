/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.CosetCover
import Singularity.Monomialization.Wild.SeparatingResidue

/-!
# Separating polynomials

The third claim after Statement 16.6.4 of Volume 10 of the handbook (Section 16.6, the inside case). Let `Q ∈ Ω^2`, let `ρ > 0`, and let `S` be a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. If `k` is infinite, there is `λ ∈ k` such that `q = X_0 + λ X_1` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. If `k` is finite, `|Q_ν| ≤ 1`, `ρ ≤ 1`, and `|P_1 - Q_1| ≤ |P_0 - Q_0|` whenever both differences are less than `1`, some `q ∈ k[X_0, X_1]` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`.

## Main results

* `eq_of_absVal_add_mul_lt`: if `max(|d_0|, |d_1|) ≥ ρ`, at most one `λ ∈ k` has `|d_0 + λ d_1| < ρ`.
* `exists_separatingLinear_of_infinite`: the linear form `X_0 + λ X_1`.
* `exists_separatingPoly_of_infinite`: some `q ∈ k[X_0, X_1]` separates `Q` from every `P ∈ S` when `k` is infinite.
* `sepPoly`: the candidates `q_C = X_0 + (G - Y_0 + C)(X_0^N, X_1^N)` with `C` in the ideal `J = (Y_i^N - Y_i)`.
* `exists_separatingPoly_of_finite`: some `q ∈ k[X_0, X_1]` separates `Q` from every `P ∈ S` when `k` is finite.

## The proofs

The infinite case is the book's. A nonzero element of `k` has absolute value `1` in `Ω`. Put `d = P - Q`. If `|d_0 + λ d_1| < ρ` and `|d_0 + μ d_1| < ρ` with `λ ≠ μ`, then `|d_1| = |(λ - μ) d_1| < ρ`, and then `|d_0| < ρ`, against `max(|d_0|, |d_1|) ≥ ρ`. So each `P` excludes at most one `λ`, and an infinite `k` has a `λ` that no `P ∈ S` excludes.

The finite case follows the book's plan, with the large points split by their residues. Let `p` be the characteristic, let `F ⊆ κ` be the finite field generated over `k` by the coordinates of the residues `P̄` and `Q̄` that are algebraic over `k`, and put `N = |F|`, a power of `p`, so `z^N = z` on `F` and `(a - b)^N = a^N - b^N` in `Ω`. A finite field is perfect, so some `G ∈ k[Y_0, Y_1]` has `G(P̄) ≠ G(Q̄)` for every `P` with `|P - Q| ≥ 1`, `|P| ≤ 1` and algebraic residues `P̄ ≠ Q̄` (`exists_separating_of_isAlgebraic`). For every `C ∈ J`:
* a point with `|P - Q| < 1` has `|q_C(P) - q_C(Q)| = |P_0 - Q_0| ≥ ρ`, since the `N`-th powers shrink the differences;
* a point as above with algebraic residues has `q_C(P̄) = G(P̄) ≠ G(Q̄) = q_C(Q̄)`, so `|q_C(P) - q_C(Q)| = 1`.
The remaining points have `|P_i| > 1` for some `i`, or a residue coordinate transcendental over `k`. If every `q_C` failed, the group `J` would be covered by finitely many cosets of the subgroups `{D ∈ J : |D(P^N) - D(Q^N)| < ρ}`, and by B. H. Neumann's lemma one of them would have finite index. But the elements `E_i^{n+1}`, with `E_i = Y_i^N - Y_i`, in the first case, and the elements given by `infinite_image_frobIdeal` in the second, form an infinite family whose differences `D` all have `|D(P^N) - D(Q^N)| ≥ 1 ≥ ρ`, so that subgroup has infinite index.

## Choices

The infinite case needs neither `|Q_ν| ≤ 1` nor the condition on the points with both differences less than `1`. The field `k` acts on `Ω` through `κ`, as in `Chart`. The residue level facts are in `Wild/SeparatingResidue.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

namespace Singularity.Monomialization

open Charts

variable {k : Type*} [Field k] {κ : Type*} [Field κ] [Algebra k κ]

/-- If `max(|d_0|, |d_1|) ≥ ρ`, at most one `λ ∈ k` has `|d_0 + λ d_1| < ρ`. -/
theorem eq_of_absVal_add_mul_lt {d₀ d₁ : HahnSeries ℝ κ} {ρ : ℝ≥0}
    (hd : ρ ≤ max (absVal d₀) (absVal d₁)) {a b : k}
    (ha : absVal (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) < ρ)
    (hb : absVal (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁) < ρ) : a = b := by
  by_contra hab
  have hk : ∀ c : k, c ≠ 0 → absVal (algebraMap k (HahnSeries ℝ κ) c) = 1 := fun c hc => by
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C ((map_ne_zero _).2 hc)
  have h1 : absVal d₁ < ρ := by
    have key : (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) -
        (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁) =
          algebraMap k (HahnSeries ℝ κ) (a - b) * d₁ := by
      rw [map_sub]
      ring
    have h := absVal.map_sub (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁)
      (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁)
    rw [key, map_mul, hk _ (sub_ne_zero.2 hab), one_mul] at h
    exact h.trans_lt (max_lt ha hb)
  have h0 : absVal d₀ < ρ := by
    have he : d₀ = (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) -
        algebraMap k (HahnSeries ℝ κ) a * d₁ := by ring
    rw [he]
    refine (absVal.map_sub _ _).trans_lt (max_lt ha ?_)
    rw [map_mul]
    have ha1 : absVal (algebraMap k (HahnSeries ℝ κ) a) ≤ 1 := by
      rw [HahnSeries.algebraMap_apply]
      exact absVal_C_le_one _
    exact (mul_le_of_le_one_left zero_le ha1).trans_lt h1
  exact not_le.2 (max_lt h0 h1) hd

/-- `max(|v_0|, |v_1|)` is the norm of `v ∈ Ω^2`. -/
theorem vecAbs_le_max_fin_two (v : Fin 2 → HahnSeries ℝ κ) :
    vecAbs v ≤ max (absVal (v 0)) (absVal (v 1)) :=
  vecAbs_le_iff.2 fun j => by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- **Separating linear forms over an infinite field.** Let `k` be infinite, `Q ∈ Ω^2`, and `S` a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. Then there is `λ ∈ k` such that `q = X_0 + λ X_1` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. -/
theorem exists_separatingLinear_of_infinite [Infinite k] (Q : Fin 2 → HahnSeries ℝ κ) {ρ : ℝ≥0}
    (S : Finset (Fin 2 → HahnSeries ℝ κ)) (hS : ∀ P ∈ S, ρ ≤ vecAbs (P - Q)) :
    ∃ c : k, ∀ P ∈ S, ρ ≤ absVal (aeval P (X 0 + C c * X 1 : MvPolynomial (Fin 2) k) -
      aeval Q (X 0 + C c * X 1 : MvPolynomial (Fin 2) k)) := by
  set B : (Fin 2 → HahnSeries ℝ κ) → Set k := fun P =>
    {c | absVal ((P 0 - Q 0) + algebraMap k (HahnSeries ℝ κ) c * (P 1 - Q 1)) < ρ}
  have hB : ∀ P ∈ S, (B P).Subsingleton := fun P hP a ha b hb =>
    eq_of_absVal_add_mul_lt ((hS P hP).trans (vecAbs_le_max_fin_two (P - Q))) ha hb
  have hfin : (⋃ P ∈ (S : Set (Fin 2 → HahnSeries ℝ κ)), B P).Finite :=
    S.finite_toSet.biUnion fun P hP => (hB P (Finset.mem_coe.1 hP)).finite
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  refine ⟨c, fun P hP => not_lt.1 fun h => hc (Set.mem_iUnion₂.2 ⟨P, Finset.mem_coe.2 hP, ?_⟩)⟩
  change absVal _ < ρ
  convert h using 2
  simp only [map_add, map_mul, aeval_X, aeval_C]
  ring

/-- **Separating polynomials over an infinite field.** Let `k` be infinite, `Q ∈ Ω^2`, and `S` a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. Then some `q ∈ k[X_0, X_1]` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. -/
theorem exists_separatingPoly_of_infinite [Infinite k] (Q : Fin 2 → HahnSeries ℝ κ) {ρ : ℝ≥0}
    (S : Finset (Fin 2 → HahnSeries ℝ κ)) (hS : ∀ P ∈ S, ρ ≤ vecAbs (P - Q)) :
    ∃ q : MvPolynomial (Fin 2) k, ∀ P ∈ S, ρ ≤ absVal (aeval P q - aeval Q q) :=
  let ⟨_, hc⟩ := exists_separatingLinear_of_infinite Q S hS
  ⟨_, hc⟩

section Finite

variable {m : ℕ}

/-- The candidate `q_C = X_0 + (G - Y_0 + C)(X_0^N, X_1^N)` for the finite case. -/
noncomputable def sepPoly (N : ℕ) (G C : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  X 0 + bind₁ (fun i => X i ^ N) (G - X 0 + C)

theorem aeval_sepPoly {E : Type*} [CommRing E] [Algebra k E] (N : ℕ)
    (G C : MvPolynomial (Fin 2) k) (x : Fin 2 → E) :
    aeval x (sepPoly N G C) = x 0 + aeval (fun i => x i ^ N) (G - X 0 + C) := by
  simp [sepPoly, aeval_bind₁]

/-- `q_C(x) = G(x)` when `x_i^N = x_i` and `C ∈ J`. -/
theorem aeval_sepPoly_of_pow_eq {E : Type*} [CommRing E] [Algebra k E] {N : ℕ}
    (G : MvPolynomial (Fin 2) k) {C : MvPolynomial (Fin 2) k} (hC : C ∈ frobIdeal k 2 N)
    {x : Fin 2 → E} (hx : ∀ i, x i ^ N = x i) : aeval x (sepPoly N G C) = aeval x G := by
  rw [aeval_sepPoly, funext hx, map_add, map_sub, aeval_eq_zero_of_mem_frobIdeal hx hC, aeval_X]
  ring

/-- The point `(x_0^N, …)` lies in the closed unit ball with `x`. -/
theorem vecAbs_pow_le_one {x : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1) (N : ℕ) :
    vecAbs (fun i => x i ^ N) ≤ 1 :=
  vecAbs_le_iff.2 fun j => by
    rw [map_pow]
    exact pow_le_one₀ zero_le ((absVal_le_vecAbs x j).trans hx)

/-- **Near points.** If `|P - Q| < 1` and `|P_1 - Q_1| ≤ |P_0 - Q_0|`, then `|q_C(P) - q_C(Q)| = |P_0 - Q_0| ≥ ρ`. -/
theorem le_absVal_sepPoly_of_near {N : ℕ} (hN : 2 ≤ N)
    (hfrob : ∀ a b : HahnSeries ℝ κ, (a - b) ^ N = a ^ N - b ^ N) {P Q : Fin 2 → HahnSeries ℝ κ}
    (hQ : vecAbs Q ≤ 1) {ρ : ℝ≥0} (hρ : 0 < ρ) (hPQ : ρ ≤ vecAbs (P - Q))
    (hnear : vecAbs (P - Q) < 1) (h10 : absVal (P 1 - Q 1) ≤ absVal (P 0 - Q 0))
    (G C : MvPolynomial (Fin 2) k) :
    ρ ≤ absVal (aeval P (sepPoly N G C) - aeval Q (sepPoly N G C)) := by
  have hd : vecAbs (P - Q) ≤ absVal (P 0 - Q 0) :=
    (vecAbs_le_max_fin_two (P - Q)).trans (max_le le_rfl h10)
  have hP : vecAbs P ≤ 1 := (vecAbs_le_max_sub P Q).trans (max_le hnear.le hQ)
  have h0 : 0 < absVal (P 0 - Q 0) := hρ.trans_le (hPQ.trans hd)
  have h1 : absVal (P 0 - Q 0) < 1 := (absVal_le_vecAbs (P - Q) 0).trans_lt hnear
  have hpow : vecAbs ((fun i => P i ^ N) - fun i => Q i ^ N) ≤ absVal (P 0 - Q 0) ^ N :=
    vecAbs_le_iff.2 fun j => by
      rw [Pi.sub_apply, ← hfrob, map_pow]
      exact pow_le_pow_left₀ zero_le ((absVal_le_vecAbs (P - Q) j).trans hd) N
  have hsmall : absVal (aeval (fun i => P i ^ N) (G - X 0 + C) -
      aeval (fun i => Q i ^ N) (G - X 0 + C)) < absVal (P 0 - Q 0) :=
    ((absVal_aeval_sub_le (vecAbs_pow_le_one hP N) (vecAbs_pow_le_one hQ N) _).trans
      hpow).trans_lt (pow_lt_self_of_lt_one₀ h0 h1 (by omega))
  have he : aeval P (sepPoly N G C) - aeval Q (sepPoly N G C) = (P 0 - Q 0) +
      (aeval (fun i => P i ^ N) (G - X 0 + C) - aeval (fun i => Q i ^ N) (G - X 0 + C)) := by
    rw [aeval_sepPoly, aeval_sepPoly]
    ring
  rw [he, Valuation.map_add_eq_of_lt_left _ hsmall]
  exact hPQ.trans hd

/-- **Large points with algebraic residues.** If `|P|, |Q| ≤ 1`, the residues are fixed by `z ↦ z^N`, `C ∈ J` and `G(P̄) ≠ G(Q̄)`, then `|q_C(P) - q_C(Q)| ≥ 1`. -/
theorem one_le_absVal_sepPoly_of_residue {N : ℕ} {P Q : Fin 2 → HahnSeries ℝ κ}
    (hP : vecAbs P ≤ 1) (hQ : vecAbs Q ≤ 1) (hPN : ∀ i, residue (P i) ^ N = residue (P i))
    (hQN : ∀ i, residue (Q i) ^ N = residue (Q i)) (G : MvPolynomial (Fin 2) k)
    {C : MvPolynomial (Fin 2) k} (hC : C ∈ frobIdeal k 2 N)
    (hG : aeval (fun i => residue (P i)) G ≠ aeval (fun i => residue (Q i)) G) :
    1 ≤ absVal (aeval P (sepPoly N G C) - aeval Q (sepPoly N G C)) := by
  have h1 : absVal (aeval P (sepPoly N G C) - aeval Q (sepPoly N G C)) ≤ 1 :=
    (absVal.map_sub _ _).trans
      (max_le (absVal_aeval_le_one_of_vecAbs hP _) (absVal_aeval_le_one_of_vecAbs hQ _))
  have hr : residue (aeval P (sepPoly N G C) - aeval Q (sepPoly N G C)) ≠ 0 := by
    rw [residue_sub, residue_aeval_of_vecAbs_le_one hP, residue_aeval_of_vecAbs_le_one hQ,
      aeval_sepPoly_of_pow_eq G hC hPN, aeval_sepPoly_of_pow_eq G hC hQN]
    exact sub_ne_zero.2 hG
  exact not_lt.1 fun h => hr ((residue_eq_zero_iff h1).2 h)

/-- The additive map `D ↦ D(u) - D(v)` on an ideal of `k[Y]`. -/
noncomputable def evalSub {E : Type*} [CommRing E] [Algebra k E]
    (I : Ideal (MvPolynomial (Fin m) k)) (u v : Fin m → E) : I →+ E where
  toFun D := aeval u (D : MvPolynomial (Fin m) k) - aeval v (D : MvPolynomial (Fin m) k)
  map_zero' := by simp
  map_add' D D' := by
    simp only [Submodule.coe_add, map_add]
    ring

/-- The subgroup `{D : |L(D)| < ρ}` of an additive map `L` to `Ω`, for `ρ > 0`. -/
def ballSubgroup {A : Type*} [AddCommGroup A] (L : A →+ HahnSeries ℝ κ) {ρ : ℝ≥0}
    (hρ : 0 < ρ) : AddSubgroup A where
  carrier := {D | absVal (L D) < ρ}
  zero_mem' := by simpa using hρ
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (absVal.map_add _ _).trans_lt (max_lt ha hb)
  neg_mem' {a} ha := by simpa using ha

/-- **Neumann's lemma for the bad sets.** Let `L_P : A → Ω` be additive maps and `a_P ∈ Ω` for `P` in a finite set `s`. If every `C ∈ A` has some `P ∈ s` with `|a_P + L_P(C)| < ρ`, then some subgroup `{D : |L_P(D)| < ρ}` has finite index in `A`. -/
theorem exists_finiteIndex_ballSubgroup {A : Type*} [AddCommGroup A] {ι : Type*} (s : Finset ι)
    (L : ι → A →+ HahnSeries ℝ κ) (a : ι → HahnSeries ℝ κ) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (h : ∀ C : A, ∃ P ∈ s, absVal (a P + L P C) < ρ) :
    ∃ P ∈ s, (ballSubgroup (L P) hρ).FiniteIndex := by
  classical
  let c : ι → A := fun P => if hP : ∃ C, absVal (a P + L P C) < ρ then hP.choose else 0
  refine AddSubgroup.exists_finiteIndex_of_leftCoset_cover (g := c) (s := s) ?_
  refine Set.eq_univ_of_forall fun C => ?_
  obtain ⟨P, hP, hC⟩ := h C
  have hex : ∃ C, absVal (a P + L P C) < ρ := ⟨C, hC⟩
  have hc : absVal (a P + L P (c P)) < ρ := by
    simp only [c, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine Set.mem_iUnion₂.2 ⟨P, hP, (mem_leftAddCoset_iff (c P)).2 ?_⟩
  change absVal (L P (-c P + C)) < ρ
  have e : L P (-c P + C) = (a P + L P C) - (a P + L P (c P)) := by
    rw [map_add, map_neg]
    ring
  rw [e]
  exact (absVal.map_sub _ _).trans_lt (max_lt hC hc)

/-- A sequence whose differences have `|L(f_n - f_m)| ≥ ρ` shows that `{D : |L(D)| < ρ}` has infinite index. -/
theorem not_finiteIndex_ballSubgroup {A : Type*} [AddCommGroup A] (L : A →+ HahnSeries ℝ κ)
    {ρ : ℝ≥0} (hρ : 0 < ρ) (f : ℕ → A) (hf : ∀ n n', n ≠ n' → ρ ≤ absVal (L (f n - f n'))) :
    ¬ (ballSubgroup L hρ).FiniteIndex := by
  intro hfin
  obtain ⟨n, n', hnm, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n => (f n : A ⧸ ballSubgroup L hρ)
  rw [QuotientAddGroup.eq, neg_add_eq_sub] at he
  exact not_lt.2 (hf n' n hnm.symm) he

/-- **Far points.** If `|u_i| > 1` and `|v| ≤ 1`, the elements `E_i^{n+1}` of `J`, with `E_i = Y_i^N - Y_i`, have `|D(u) - D(v)| > 1` for every difference `D` of two of them. -/
theorem exists_separated_of_one_lt {N : ℕ} (hN : 2 ≤ N) {u v : Fin m → HahnSeries ℝ κ} {i : Fin m}
    (hu : 1 < absVal (u i)) (hv : vecAbs v ≤ 1) :
    ∃ f : ℕ → frobIdeal k m N, ∀ n n', n ≠ n' →
      1 < absVal (evalSub (frobIdeal k m N) u v (f n - f n')) := by
  set E : MvPolynomial (Fin m) k := X i ^ N - X i
  have hE : E ∈ frobIdeal k m N := sub_mem_frobIdeal N i
  set a := aeval u E
  set b := aeval v E
  have ha : 1 < absVal a := by
    have hlt : absVal (u i) < absVal (u i ^ N) := by
      rw [map_pow]
      exact lt_self_pow₀ hu (by omega)
    have : a = u i ^ N - u i := by simp [a, E]
    rw [this, Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]
    exact one_lt_pow₀ hu (by omega)
  have hb : absVal b ≤ 1 := absVal_aeval_le_one_of_vecAbs hv E
  have key : ∀ n l : ℕ, l < n → 1 < absVal ((a ^ n - b ^ n) - (a ^ l - b ^ l)) := by
    intro n l hmn
    have hn : 1 < absVal a ^ n := one_lt_pow₀ ha (by omega)
    have hZ : absVal (a ^ l + b ^ n - b ^ l) < absVal (a ^ n) := by
      rw [map_pow]
      refine (absVal.map_sub _ _).trans_lt (max_lt ((absVal.map_add _ _).trans_lt
        (max_lt ?_ ?_)) ?_)
      · rw [map_pow]
        exact pow_lt_pow_right₀ ha hmn
      · rw [map_pow]
        exact (pow_le_one₀ zero_le hb).trans_lt hn
      · rw [map_pow]
        exact (pow_le_one₀ zero_le hb).trans_lt hn
    have e : (a ^ n - b ^ n) - (a ^ l - b ^ l) = a ^ n - (a ^ l + b ^ n - b ^ l) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hZ, map_pow]
    exact hn
  refine ⟨fun n => ⟨E ^ (n + 1), Ideal.pow_mem_of_mem _ hE _ n.succ_pos⟩, fun n n' hnm => ?_⟩
  have hval : ∀ n n' : ℕ, evalSub (frobIdeal k m N) u v
      (⟨E ^ (n + 1), Ideal.pow_mem_of_mem _ hE _ n.succ_pos⟩ -
        ⟨E ^ (n' + 1), Ideal.pow_mem_of_mem _ hE _ n'.succ_pos⟩) =
      (a ^ (n + 1) - b ^ (n + 1)) - (a ^ (n' + 1) - b ^ (n' + 1)) := fun n n' => by
    simp only [map_sub, evalSub, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_pow, a, b]
  rw [hval]
  rcases hnm.lt_or_gt with h | h
  · rw [← neg_sub, Valuation.map_neg]
    exact key _ _ (by omega)
  · exact key _ _ (by omega)

/-- **Large points with a transcendental residue.** If `|u|, |v| ≤ 1` with residues `x` and `y`, and the values `D(x) - D(y)` for `D` in an ideal `I` form an infinite set, there are `f_n ∈ I` with `|D(u) - D(v)| ≥ 1` for every difference `D` of two of them. -/
theorem exists_separated_of_infinite {I : Ideal (MvPolynomial (Fin m) k)}
    {u v : Fin m → HahnSeries ℝ κ} (hu : vecAbs u ≤ 1) (hv : vecAbs v ≤ 1)
    (hinf : ((fun D => aeval (fun i => residue (u i)) D - aeval (fun i => residue (v i)) D) ''
      (I : Set (MvPolynomial (Fin m) k))).Infinite) :
    ∃ f : ℕ → I, ∀ n n', n ≠ n' → 1 ≤ absVal (evalSub I u v (f n - f n')) := by
  set e := hinf.natEmbedding
  have he : ∀ n, ∃ D ∈ I, aeval (fun i => residue (u i)) D - aeval (fun i => residue (v i)) D =
      e n := fun n => (e n).2
  choose D hDI hD using he
  refine ⟨fun n => ⟨D n, hDI n⟩, fun n n' hnm => ?_⟩
  set w := evalSub I u v (⟨D n, hDI n⟩ - ⟨D n', hDI n'⟩)
  have hw : w = (aeval u (D n) - aeval v (D n)) - (aeval u (D n') - aeval v (D n')) := by
    simp only [w, map_sub, evalSub, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : absVal w ≤ 1 := by
    rw [hw]
    have hu1 := absVal_aeval_le_one_of_vecAbs (k := k) hu
    have hv1 := absVal_aeval_le_one_of_vecAbs (k := k) hv
    exact (absVal.map_sub _ _).trans (max_le ((absVal.map_sub _ _).trans (max_le (hu1 _) (hv1 _)))
      ((absVal.map_sub _ _).trans (max_le (hu1 _) (hv1 _))))
  have hr : residue w ≠ 0 := by
    rw [hw, residue_sub, residue_sub, residue_sub, residue_aeval_of_vecAbs_le_one hu,
      residue_aeval_of_vecAbs_le_one hv, residue_aeval_of_vecAbs_le_one hu,
      residue_aeval_of_vecAbs_le_one hv, hD, hD, sub_ne_zero]
    exact fun h => hnm (e.injective (Subtype.ext h))
  exact not_lt.1 fun h => hr ((residue_eq_zero_iff h1).2 h)

/-- **Separating polynomials over a finite field.** Let `k` be finite, `Q ∈ Ω^2` with `|Q_0|, |Q_1| ≤ 1`, `0 < ρ ≤ 1`, and `S` a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`, and `|P_1 - Q_1| ≤ |P_0 - Q_0|` whenever both differences are less than `1`. Then some `q ∈ k[X_0, X_1]` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. -/
theorem exists_separatingPoly_of_finite [Finite k] (Q : Fin 2 → HahnSeries ℝ κ)
    (hQ : vecAbs Q ≤ 1) {ρ : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (S : Finset (Fin 2 → HahnSeries ℝ κ))
    (hS : ∀ P ∈ S, ρ ≤ vecAbs (P - Q))
    (hnear : ∀ P ∈ S, vecAbs (P - Q) < 1 → absVal (P 1 - Q 1) ≤ absVal (P 0 - Q 0)) :
    ∃ q : MvPolynomial (Fin 2) k, ∀ P ∈ S, ρ ≤ absVal (aeval P q - aeval Q q) := by
  classical
  -- The characteristic `p` of `k`, of `κ` and of `Ω`.
  set p := ringChar k
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right
    (CharP.char_ne_zero_of_finite k p)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  -- The finite field `F` generated by the algebraic residue coordinates, with `N` elements.
  set res : (Fin 2 → HahnSeries ℝ κ) → Fin 2 → κ := fun P i => residue (P i)
  set T : Finset κ :=
    ((insert Q S).biUnion fun P => Finset.univ.image (res P)).filter (IsAlgebraic k)
  set F := IntermediateField.adjoin k (T : Set κ)
  have : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin fun z hz =>
    (Finset.mem_filter.1 hz).2.isIntegral
  have : Finite F := Module.finite_of_finite k
  let _ : Fintype F := Fintype.ofFinite F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨n, -, hcard⟩ := FiniteField.card F p
  set N := Fintype.card F
  have hN : 2 ≤ N := hcard ▸ hp.two_le.trans (Nat.le_self_pow n.ne_zero _)
  have hfrob : ∀ a b : HahnSeries ℝ κ, (a - b) ^ N = a ^ N - b ^ N := fun a b => by
    rw [hcard]
    exact sub_pow_char_pow a b n
  have hfrobκ : ∀ a b : κ, (a - b) ^ N = a ^ N - b ^ N := fun a b => by
    rw [hcard]
    exact sub_pow_char_pow a b n
  have hfix : ∀ P ∈ insert Q S, ∀ i, IsAlgebraic k (res P i) → res P i ^ N = res P i :=
    fun P hP i hi => by
      have hz : res P i ∈ F := IntermediateField.subset_adjoin k _ (Finset.mem_coe.2
        (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _
          (Finset.mem_univ i)⟩, hi⟩))
      exact congrArg Subtype.val (FiniteField.pow_card (⟨_, hz⟩ : F))
  -- The kinds of points.
  set near : (Fin 2 → HahnSeries ℝ κ) → Prop := fun P => vecAbs (P - Q) < 1
  set alg : (Fin 2 → HahnSeries ℝ κ) → Prop :=
    fun P => ∀ i, IsAlgebraic k (res P i) ∧ IsAlgebraic k (res Q i)
  have hne : ∀ P, ¬ near P → vecAbs P ≤ 1 → res P ≠ res Q := fun P hn hb he => hn <| by
    have h : ∀ i, absVal ((P - Q) i) < 1 := fun i => by
      have h1 : absVal (P i - Q i) ≤ 1 := (absVal.map_sub _ _).trans
        (max_le ((absVal_le_vecAbs P i).trans hb) ((absVal_le_vecAbs Q i).trans hQ))
      refine (residue_eq_zero_iff h1).1 ?_
      rw [residue_sub]
      exact sub_eq_zero.2 (congrFun he i)
    exact (vecAbs_le_max_fin_two _).trans_lt (max_lt (h 0) (h 1))
  -- The polynomial `G` that separates the residues of the large algebraic points.
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin 2) k, ∀ P ∈ S, ¬ near P → vecAbs P ≤ 1 → alg P →
      aeval (res P) G ≠ aeval (res Q) G := by
    by_cases hQa : ∀ i, IsAlgebraic k (res Q i)
    · obtain ⟨G, hG⟩ := exists_separating_of_isAlgebraic hQa
        ((S.filter fun P => ¬ near P ∧ vecAbs P ≤ 1 ∧ alg P).image res) fun z hz => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨-, hn, hb, ha⟩ := Finset.mem_filter.1 hP
          exact ⟨hne P hn hb, fun i => (ha i).1⟩
      exact ⟨G, fun P hP hn hb ha =>
        hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hn, hb, ha⟩))⟩
    · exact ⟨0, fun P _ _ _ ha => absurd (fun i => (ha i).2) hQa⟩
  set J := frobIdeal k 2 N
  -- Near points and large algebraic points are separated by every `q_C`.
  have hgood : ∀ P ∈ S, (near P ∨ (vecAbs P ≤ 1 ∧ alg P)) → ∀ C : J,
      ρ ≤ absVal (aeval P (sepPoly N G C) - aeval Q (sepPoly N G C)) := by
    rintro P hP (hn | ⟨hb, ha⟩) C
    · exact le_absVal_sepPoly_of_near hN hfrob hQ hρ0 (hS P hP) hn (hnear P hP hn) G C
    · by_cases hn : near P
      · exact le_absVal_sepPoly_of_near hN hfrob hQ hρ0 (hS P hP) hn (hnear P hP hn) G C
      exact hρ1.trans (one_le_absVal_sepPoly_of_residue hb hQ
        (fun i => hfix P (Finset.mem_insert_of_mem hP) i (ha i).1)
        (fun i => hfix Q (Finset.mem_insert_self Q S) i (ha i).2) G C.2 (hG P hP hn hb ha))
  -- Neumann's lemma for the remaining points.
  by_contra hcon
  push Not at hcon
  set L : (Fin 2 → HahnSeries ℝ κ) → J →+ HahnSeries ℝ κ :=
    fun P => evalSub J (fun i => P i ^ N) (fun i => Q i ^ N)
  have hL : ∀ P (C : J), aeval P (sepPoly N G C) - aeval Q (sepPoly N G C) =
      (aeval P (sepPoly N G 0) - aeval Q (sepPoly N G 0)) + L P C := fun P C => by
    simp only [L, evalSub, AddMonoidHom.coe_mk, ZeroHom.coe_mk, aeval_sepPoly, map_add,
      add_zero]
    ring
  obtain ⟨P, hP, hfin⟩ := exists_finiteIndex_ballSubgroup
    (S.filter fun P => ¬ (near P ∨ (vecAbs P ≤ 1 ∧ alg P))) L
    (fun P => aeval P (sepPoly N G 0) - aeval Q (sepPoly N G 0)) hρ0 fun C => by
      obtain ⟨P, hP, hlt⟩ := hcon (sepPoly N G C)
      refine ⟨P, Finset.mem_filter.2 ⟨hP, fun h => not_le.2 hlt (hgood P hP h C)⟩, ?_⟩
      rw [← hL]
      exact hlt
  obtain ⟨-, hbad⟩ := Finset.mem_filter.1 hP
  have hn : ¬ near P := fun h => hbad (Or.inl h)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → J, ∀ n n', n ≠ n' → ρ ≤ absVal (L P (f n - f n')) := by
    by_cases hb : vecAbs P ≤ 1
    · -- A large point with a transcendental residue coordinate.
      obtain ⟨i, hi⟩ : ∃ i, Transcendental k (res P i) ∨ Transcendental k (res Q i) := by
        by_contra h
        push Not at h
        exact hbad (Or.inr ⟨hb, fun i => ⟨not_not.1 (h i).1, not_not.1 (h i).2⟩⟩)
      have hxy : (fun i => res P i ^ N) ≠ fun i => res Q i ^ N := fun he =>
        hne P hn hb <| funext fun j => sub_eq_zero.1 <| (pow_eq_zero_iff (n := N) (by omega)).1 <| by
          rw [hfrobκ]
          exact sub_eq_zero.2 (congrFun he j)
      have hinf := infinite_image_frobIdeal hN hxy
        (hi.imp (fun h => Transcendental.pow h (by omega)) fun h => Transcendental.pow h (by omega))
      have hres : ∀ x : Fin 2 → HahnSeries ℝ κ, vecAbs x ≤ 1 →
          (fun i => residue ((fun i => x i ^ N) i)) = fun i => residue (x i) ^ N :=
        fun x hx => funext fun i => residue_pow ((absVal_le_vecAbs x i).trans hx) N
      rw [← hres P hb, ← hres Q hQ] at hinf
      obtain ⟨f, hf⟩ := exists_separated_of_infinite (vecAbs_pow_le_one hb N)
        (vecAbs_pow_le_one hQ N) hinf
      exact ⟨f, fun n n' h => hρ1.trans (hf n n' h)⟩
    · -- A far point.
      obtain ⟨i, hi⟩ : ∃ i, 1 < absVal (P i) := by
        by_contra h
        push Not at h
        exact hb (vecAbs_le_iff.2 h)
      obtain ⟨f, hf⟩ := exists_separated_of_one_lt (k := k) hN (u := fun i => P i ^ N) (i := i)
        (by rw [map_pow]; exact one_lt_pow₀ hi (by omega)) (vecAbs_pow_le_one hQ N)
      exact ⟨f, fun n n' h => hρ1.trans (hf n n' h).le⟩
  exact not_finiteIndex_ballSubgroup (L P) hρ0 f hf hfin

end Finite

end Singularity.Monomialization
