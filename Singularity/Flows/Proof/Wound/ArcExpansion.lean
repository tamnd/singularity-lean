/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Level.Isometric.TaylorDisplace

/-!
# Flows and expansions on the base field

This file is part of the plan for Statement F (issue #1434), for the arc row of the descent on
levels (Handbook Section 19.3, subsection "The descent on levels"). It proves two facts about the
base field `K'` of level data, with its orthonormal `p`-basis `u`.

* The base bound. A ring map `ψ : K' → K'[[X]]` with constant terms the identity whose
  coefficients `ψ_m(u_i)`, `m > 0`, have absolute value at most `c ≤ 1` satisfies
  `|ψ_m(x)| ≤ c |x|` for all `x` and `m > 0`. The proof is a strong induction on `m`: write
  `x = ∑_e a_e^p u^e`, and use that the coefficients of `ψ(a)^p` are the `p`-th powers of
  those of `ψ(a)` at the multiples of `p`.
* The expansion lemma. The Taylor map `tay'` of `K'` is the Taylor map of the `p`-basis `u`, so
  its coefficients lie in `K'` and it can be pushed along any ring map `κ : K' → Q`. If `κ` is
  isometric and a ring map `θ : K' → Q` into a spherically complete field is `c`-close to `κ`,
  `c < 1`, then `θ(a)` is the value of the pushed Taylor series of `a` at `θ(u) - κ(u)`.

## Main definitions

* `Singularity.Model.LevelData.tayMap`: the Taylor map `tay'` of `K'` pushed along a ring map
  `κ : K' → Q`.

## Main results

* `Singularity.powerSeries_coeff_pow_char`: in characteristic `p` the coefficient of `f^p` at
  `l` is `f_(l/p)^p` if `p` divides `l` and `0` otherwise.
* `Singularity.IsOrthonormalPBasis.valuation_coeff_le_of_coord`: the base bound for a field with
  an orthonormal `p`-basis.
* `Singularity.Model.LevelData.valuation_coeff_le_of_basis` and
  `Singularity.Model.LineFlow.valuation_coeff_ψ_le_of_basis`: the base bound on the base field
  of level data and for the flow of a line flow.
* `Singularity.Model.LevelData.tay'_eq_taylorMap`: `tay'` is the Taylor map of the `p`-basis `u`.
* `Singularity.Model.LevelData.coeff_tay'_mem`: the coefficients of `tay'` lie in `K'`.
* `Singularity.Model.LevelData.hasValueAt_tayMap_of_close` and `valueAt_tayMap_of_close`: the
  expansion lemma.
-/

open MvPowerSeries NNReal Singularity.Polydisc

universe u

noncomputable section

namespace Singularity

section PowChar

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In characteristic `p` the coefficient of `f^p` at `l` is `f_(l/p)^p` if `p` divides `l`, and
`0` otherwise. -/
theorem powerSeries_coeff_pow_char (f : PowerSeries R) (l : ℕ) :
    PowerSeries.coeff l (f ^ p) = if p ∣ l then PowerSeries.coeff (l / p) f ^ p else 0 := by
  rw [← PowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_expand]
  split_ifs <;> simp [frobenius_def, (Fact.out : p.Prime).ne_zero]

end PowChar

section BaseBound

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- Series whose coefficients have absolute value at most `1`, and at most `c ≤ 1` in positive
degrees, are closed under products. -/
theorem valuation_coeff_mul_le_of_le {c : ℝ≥0} {f g : PowerSeries K}
    (hf : ∀ r, v (PowerSeries.coeff r f) ≤ 1 ∧ (0 < r → v (PowerSeries.coeff r f) ≤ c))
    (hg : ∀ r, v (PowerSeries.coeff r g) ≤ 1 ∧ (0 < r → v (PowerSeries.coeff r g) ≤ c))
    (r : ℕ) :
    v (PowerSeries.coeff r (f * g)) ≤ 1 ∧ (0 < r → v (PowerSeries.coeff r (f * g)) ≤ c) := by
  rw [PowerSeries.coeff_mul]
  refine ⟨v.map_sum_le fun q _ => ?_, fun hr => v.map_sum_le fun q hq => ?_⟩
  · rw [map_mul]
    exact (mul_le_mul' (hf q.1).1 (hg q.2).1).trans_eq (one_mul 1)
  · rw [map_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rcases Nat.eq_zero_or_pos q.1 with h1 | h1
    · exact (mul_le_mul' (hf q.1).1 ((hg q.2).2 (by omega))).trans_eq (one_mul c)
    · exact (mul_le_mul' ((hf q.1).2 h1) (hg q.2).1).trans_eq (mul_one c)

/-- Powers of series whose coefficients have absolute value at most `1`, and at most `c` in
positive degrees, are again such series. -/
theorem valuation_coeff_pow_le_of_le {c : ℝ≥0} {f : PowerSeries K}
    (hf : ∀ r, v (PowerSeries.coeff r f) ≤ 1 ∧ (0 < r → v (PowerSeries.coeff r f) ≤ c))
    (n r : ℕ) :
    v (PowerSeries.coeff r (f ^ n)) ≤ 1 ∧ (0 < r → v (PowerSeries.coeff r (f ^ n)) ≤ c) := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · exact ⟨(map_one v).le, fun hr => absurd h hr.ne'⟩
    · rw [map_zero]
      exact ⟨zero_le, fun _ => zero_le⟩
  | succ n ih =>
    rw [pow_succ]
    exact valuation_coeff_mul_le_of_le ih hf r

/-- **The base bound.** Let `x` be an orthonormal `p`-basis of `K` and `ψ : K → K[[X]]` a ring
map with constant terms the identity. If the coefficients `ψ_m(x_i)`, `m > 0`, have absolute value
at most `c ≤ 1`, then `|ψ_m(g)| ≤ c |g|` for all `g` and `m > 0`. -/
theorem IsOrthonormalPBasis.valuation_coeff_le_of_coord (hx : IsOrthonormalPBasis p v x)
    (ψ : K →+* PowerSeries K) (h0 : ∀ g, PowerSeries.constantCoeff (ψ g) = g) {c : ℝ≥0}
    (hc : c ≤ 1) (hu : ∀ i m, 0 < m → v (PowerSeries.coeff m (ψ (x i))) ≤ c) (g : K) {m : ℕ}
    (hm : 0 < m) : v (PowerSeries.coeff m (ψ g)) ≤ c * v g := by
  have hBx : ∀ i r, v (PowerSeries.coeff r (ψ (x i))) ≤ 1 ∧
      (0 < r → v (PowerSeries.coeff r (ψ (x i))) ≤ c) := fun i r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, hx.2 i]
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · exact ⟨(hu i r hr).trans hc, fun _ => hu i r hr⟩
  -- The images of the monomials in `x` have integral coefficients, at most `c` in positive degrees.
  have hBmon : ∀ (α : ι → Fin p) r,
      v (PowerSeries.coeff r (ψ (taylorMonomial x fun l => (α l : ℕ)))) ≤ 1 ∧
        (0 < r → v (PowerSeries.coeff r (ψ (taylorMonomial x fun l => (α l : ℕ)))) ≤ c) := by
    intro α
    rw [taylorMonomial, map_prod]
    refine Finset.prod_induction _ (fun F : PowerSeries K => ∀ r, v (PowerSeries.coeff r F) ≤ 1 ∧
      (0 < r → v (PowerSeries.coeff r F) ≤ c))
      (fun F G hF hG => valuation_coeff_mul_le_of_le hF hG) (fun r => ?_) fun i _ => ?_
    · rw [PowerSeries.coeff_one]
      split_ifs with h
      · exact ⟨(map_one v).le, fun hr => absurd h hr.ne'⟩
      · rw [map_zero]
        exact ⟨zero_le, fun _ => zero_le⟩
    · rw [map_pow]
      exact valuation_coeff_pow_le_of_le (hBx i) _
  have key : ∀ m, 0 < m → ∀ g, v (PowerSeries.coeff m (ψ g)) ≤ c * v g := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm g
      obtain ⟨a, ha⟩ := mem_frobeniusAdjoin.mp (hx.isRingPBasis.mem g)
      have hag : ∀ α, v (a α) ^ p ≤ v g := fun α => by
        have h2 : g = ∑ α, a α ^ p * ∏ i, x i ^ (α i : ℕ) := ha
        rw [h2, hx.valuation_sum a]
        exact Finset.le_sup (f := fun α => v (a α) ^ p) (Finset.mem_univ α)
      conv_lhs => rw [ha]
      rw [map_sum, map_sum]
      refine v.map_sum_le fun α _ => ?_
      rw [map_mul, map_pow, PowerSeries.coeff_mul]
      refine v.map_sum_le fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, powerSeries_coeff_pow_char]
      rcases Nat.eq_zero_or_pos q.1 with h1 | h1
      · simp only [h1, dvd_zero, ↓reduceIte, Nat.zero_div]
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_pow]
        exact (mul_le_mul' (hag α) ((hBmon α q.2).2 (by omega))).trans_eq (mul_comm _ _)
      · split_ifs with hd
        · have hl : q.1 / p < m := (Nat.div_lt_self h1 hp.out.one_lt).trans_le (by omega)
          have hl0 : 0 < q.1 / p := Nat.div_pos (Nat.le_of_dvd h1 hd) hp.out.pos
          rw [map_pow]
          calc v (PowerSeries.coeff (q.1 / p) (ψ (a α))) ^ p *
                v (PowerSeries.coeff q.2 (ψ (taylorMonomial x fun l => (α l : ℕ))))
              ≤ (c * v (a α)) ^ p * 1 :=
                mul_le_mul' (pow_le_pow_left₀ zero_le (ih _ hl hl0 (a α)) p) (hBmon α q.2).1
            _ = c ^ p * v (a α) ^ p := by rw [mul_one, mul_pow]
            _ ≤ c * v g := mul_le_mul' (pow_le_of_le_one zero_le hc hp.out.ne_zero) (hag α)
        · rw [map_zero, zero_mul]
          exact zero_le
  exact key m hm g

end BaseBound

namespace Model

open Hull

section Level

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelData

variable {hj : j ≤ n} {q : QuotientKind} (Y : LevelData p w η t j hj q)

/-- **The base bound on the base field.** A ring map `ψ : K' → K'[[X]]` with constant terms the
identity whose coefficients `ψ_m(u_i)`, `m > 0`, on the orthonormal `p`-basis `u` of `K'` have
absolute value at most `c ≤ 1` satisfies `|ψ_m(x)| ≤ c |x|` for all `x` and `m > 0`. -/
theorem valuation_coeff_le_of_basis [Fact p.Prime] (ψ : Y.T.K' →+* PowerSeries Y.T.K')
    (h0 : ∀ x, PowerSeries.constantCoeff (ψ x) = x) {c : ℝ≥0} (hc : c ≤ 1)
    (hu : ∀ i m, 0 < m → w ((PowerSeries.coeff m (ψ (Y.T.u i)) : Y.T.K') : P) ≤ c)
    (x : Y.T.K') {m : ℕ} (hm : 0 < m) :
    w ((PowerSeries.coeff m (ψ x) : Y.T.K') : P) ≤ c * w x := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  exact Y.T.isOrthonormalPBasis_u.valuation_coeff_le_of_coord ψ h0 hc hu x hm

variable [Fact p.Prime] [CharP P p]

/-- The Taylor map `tay'` of the base field `K'` is the Taylor map of its orthonormal `p`-basis
`u`. -/
theorem tay'_eq_taylorMap :
    Y.tay' = Y.T.isOrthonormalPBasis_u.isRingPBasis.taylorMap Y.T.K'.subtype :=
  Y.T.isOrthonormalPBasis_u.isRingPBasis.eq_taylorMap Y.T.K'.subtype Y.constantCoeff_tay'
    Y.tay'_u

/-- The coefficients of the Taylor map `tay'` of the base field `K'` lie in `K'`. -/
theorem coeff_tay'_mem (x : Y.T.K') (e : Fin j →₀ ℕ) : coeff e (Y.tay' x) ∈ Y.T.K' := by
  rw [Y.tay'_eq_taylorMap, IsRingPBasis.coeff_taylorMap]
  exact SetLike.coe_mem _

/-- The Taylor map `tay'` of the base field `K'` pushed along a ring map `κ : K' → Q`: its
coefficients are the images under `κ` of those of `tay'`. -/
def tayMap {Q : Type*} [CommRing Q] (κ : Y.T.K' →+* Q) : Y.T.K' →+* MvPowerSeries (Fin j) Q :=
  Y.T.isOrthonormalPBasis_u.isRingPBasis.taylorMap κ

/-- The coefficients of the pushed Taylor map are the images of those of `tay'`. -/
@[simp]
theorem coeff_tayMap {Q : Type*} [CommRing Q] (κ : Y.T.K' →+* Q) (a : Y.T.K')
    (e : Fin j →₀ ℕ) : coeff e (Y.tayMap κ a) = κ ⟨coeff e (Y.tay' a), Y.coeff_tay'_mem a e⟩ := by
  rw [tayMap, IsRingPBasis.coeff_taylorMap]
  congr 1
  apply Subtype.ext
  show _ = coeff e (Y.tay' a)
  rw [Y.tay'_eq_taylorMap, IsRingPBasis.coeff_taylorMap]
  rfl

/-- **The expansion lemma.** Let `κ : K' → Q` be an isometric ring map into a spherically complete
field, and `θ : K' → Q` a ring map with `|θ(a) - κ(a)| ≤ c |a|` for all `a` and some `c < 1`.
Then `θ(a)` is the value of the pushed Taylor series `κ_* tay'(a)` at the point
`δ = θ(u) - κ(u)`. -/
theorem hasValueAt_tayMap_of_close {Q : Type*} [Field Q] [CharP Q p] {v : Valuation Q ℝ≥0}
    (hsc : IsSphericallyComplete v) (κ θ : Y.T.K' →+* Q) (hκ : ∀ x, v (κ x) = w x) {c : ℝ≥0}
    (hc : c < 1) (hθ : ∀ x, v (θ x - κ x) ≤ c * w x) (a : Y.T.K') :
    HasValueAt v (fun i => θ (Y.T.u i) - κ (Y.T.u i)) (Y.tayMap κ a) (θ a) := by
  have hV : v.comap κ = w.comap Y.T.K'.subtype :=
    Valuation.ext fun x => hκ x
  have hτ : IsOrthonormalPBasis p (v.comap κ) Y.T.u := by
    rw [hV]
    exact Y.T.isOrthonormalPBasis_u
  exact Y.T.isOrthonormalPBasis_u.isRingPBasis.hasValueAt_taylorMap_of_close hsc κ θ hτ hc
    (fun g => by rw [hκ]; exact hθ g) a

/-- **The expansion lemma, as a value.** Under the hypotheses of
`Singularity.Model.LevelData.hasValueAt_tayMap_of_close`,
`θ(a) = valueAt (θ(u) - κ(u)) (κ_* tay'(a))`. -/
theorem valueAt_tayMap_of_close {Q : Type*} [Field Q] [CharP Q p] {v : Valuation Q ℝ≥0}
    (hsc : IsSphericallyComplete v) (κ θ : Y.T.K' →+* Q) (hκ : ∀ x, v (κ x) = w x) {c : ℝ≥0}
    (hc : c < 1) (hθ : ∀ x, v (θ x - κ x) ≤ c * w x) (a : Y.T.K') :
    valueAt v (fun i => θ (Y.T.u i) - κ (Y.T.u i)) (Y.tayMap κ a) = θ a :=
  (Y.hasValueAt_tayMap_of_close hsc κ θ hκ hc hθ a).valueAt_eq

end LevelData

/-- **The base bound for a line flow.** If the coefficients `ψ_m(u_i)`, `m > 0`, of a line flow
have absolute value at most `c ≤ 1`, then `|ψ_m(x)| ≤ c |x|` for all `x` in the base field and
`m > 0`. -/
theorem LineFlow.valuation_coeff_ψ_le_of_basis [Fact p.Prime] {hj : j + 1 ≤ n}
    {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y) {c : ℝ≥0} (hc : c ≤ 1)
    (hu : ∀ i m, 0 < m → w ((PowerSeries.coeff m (L.ψ (Y.T.u i)) : Y.T.K') : P) ≤ c)
    (x : Y.T.K') {m : ℕ} (hm : 0 < m) :
    w ((PowerSeries.coeff m (L.ψ x) : Y.T.K') : P) ≤ c * w x :=
  Y.valuation_coeff_le_of_basis L.ψ L.constantCoeff_ψ hc hu x hm

end Level

end Model

end Singularity
