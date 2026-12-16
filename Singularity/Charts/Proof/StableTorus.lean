/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StableGenerators

/-!
# Stability of torus and twist flows at a chart

This file proves that a flow acting on a tuple `u` by a polydisc substitution `u_i ↦ u_i (1 + σ_i)` is stable at a chart `C` once the generators of the model of `C` and its monomial coordinates are adapted to the substitution. It is part of item SC-S of the proof of Statement C (Chapter 21 of Volume 10), following comments 7631570608 §2 and 7631591872 §5 of issue #1435.

Let `M` be a `k`-subalgebra of `Ω` and `u = (u_i)_{i ∈ ι}` a tuple in `Ω`. For a polynomial `c` over `Ω` in the variables `Y_i`, write `c(u(1 + Y))` for `c` with `Y_i` replaced by `u_i (1 + Y_i)` (`Charts.expandAt`). Relative to a subring `T` of `Ω`:

* `f` is adapted (`Charts.IsTwistAdapted`) if `f = c(u) / b(u)` with `c`, `b` over `M`, `b(u) ≠ 0`, and every coefficient of `c(u(1 + Y))` and of `b(u(1 + Y))`, divided by `b(u)`, lies in `T`. This is condition (Ad) of comment 7631570608, in the several variable form (Ad-m) of comment 7631591872.
* `f` is log adapted (`Charts.IsTwistLogAdapted`) if `f = c(u) / b(u)` with `c`, `b` over `M`, `c(u), b(u) ≠ 0`, and every coefficient of `c(u(1 + Y))` divided by `c(u)`, and of `b(u(1 + Y))` divided by `b(u)`, lies in `T`.

The main results:

* `Charts.map_div_mem_chartHensel_of_adapted_mv`: (R3) in several variables with coefficients in `H(C, a)`.
* `Charts.IsStableAt.trans`: stability at `C` is closed under composition.
* `Charts.isStableAt_of_twist`: let `h` be an isometric automorphism of `Ω` that fixes `M` and every `a_i`, with `h(u_i) = u_i (1 + σ_i)` and `h⁻¹(u_i) = u_i (1 + σ'_i)` for `σ_i, σ'_i ∈ H(C, a)`. If the model of `C` is `k[S]` with every `s ∈ S` adapted and every `z_j` log adapted, relative to `H(C, a)`, then `h` is stable at `C`.
* `Charts.isStableAt_of_torus` (Proposition A): the special case `σ = a_l e_{i₀}` of a flow `g` with `g(u_{i₀}) = u_{i₀} (1 + a_l)`, `|1 + a_l| = 1`, that fixes the other `u_i`. Here `σ' = ((1 + a_l)⁻¹ - 1) e_{i₀}` is produced inside the proof.

The closure facts (F1) to (F4) of comment 7631570608 §2 are `IsTwistLogAdapted.mul`, `.inv`, `isTwistLogAdapted_of_mem`, `isTwistLogAdapted_X` (F1), `IsTwistLogAdapted.isTwistAdapted` (F2), `IsTwistAdapted.add`, `.neg`, `.mul`, `.inv`, `.mem`, `isTwistAdapted_of_mem` (F3) and `IsTwistAdapted.isTwistLogAdapted` (F4).

## The proofs

If `h` fixes the coefficients of `c` and `h(u_i) = u_i (1 + σ_i)`, then `h(c(u)) = c(u(1 + σ))`, which is `c(u(1 + Y))` evaluated at `Y = σ` (`Charts.map_eval_eq_eval_expandAt`). For an adapted `s = c(u) / b(u)` this reads `h(c(u)) = b(u) P(σ)` and `h(b(u)) = b(u) Q(σ)`, where `P` and `Q` are `c(u(1 + Y))` and `b(u(1 + Y))` divided by `b(u)`, with coefficients in `H(C, a)`. Then (R3) in several variables gives `h(s) ∈ H(C, a)`, and the same with `σ'` gives `h⁻¹(s) ∈ H(C, a)`. For a log adapted `z_j` the same computation gives `h(z_j) / z_j = P(σ) / Q(σ)` with `|Q(σ)| = 1`. Then `Charts.isStableAt_of_generators` applies with no Hensel generators.

## The choices

* The condition (Ad) is stated through the coefficients of `c(u(1 + Y))` rather than through Hasse derivatives. The coefficient of `Y^n` is `u^n ∂^(n) c(u)`, but the statement and the proofs never need that.
* The coefficients are asked to lie in a subring `T`. The theorems take `T = H(C, a)`, which is what the twist step needs. A condition relative to the ring `R` of `C` passes to `H(C, a)` by `IsTwistAdapted.mono`.
* `M` is a `k`-subalgebra, not a subfield. The flow fixing `M` gives `FixesGround k h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- The ring `H(C, a)` as a subring of `Ω`. -/
noncomputable abbrev chartHenselSubring (C : Chart k κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    Subring (HahnSeries ℝ κ) :=
  hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))

theorem coe_chartHenselSubring :
    (chartHenselSubring C a : Set (HahnSeries ℝ κ)) = chartHensel C a :=
  rfl

/-- **Composition.** If `g₁` and `g₂` are stable at `C`, then so is `g₂ ∘ g₁`. -/
theorem IsStableAt.trans {g₁ g₂ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (h₁ : IsStableAt C a g₁)
    (h₂ : IsStableAt C a g₂) : IsStableAt C a (g₁.trans g₂) := by
  refine ⟨?_, fun i => ?_⟩
  · have hcomp : ⇑(g₁.trans g₂) = g₂ ∘ g₁ := rfl
    rw [hcomp, Set.image_comp, h₁.1, h₂.1]
  · rcases eq_or_ne (C.z i) 0 with hz | hz
    · rw [hz, div_zero]
      exact (chartHenselSubring C a).zero_mem
    have hz' : g₂ (C.z i) ≠ 0 := (map_ne_zero g₂).2 hz
    have heq : (g₁.trans g₂) (C.z i) / C.z i =
        g₂ (g₁ (C.z i) / C.z i) * (g₂ (C.z i) / C.z i) := by
      rw [RingEquiv.trans_apply, map_div₀]
      field_simp
    have hmem : g₂ (g₁ (C.z i) / C.z i) ∈ chartHensel C a := by
      rw [← h₂.1]
      exact Set.mem_image_of_mem _ (h₁.2 i)
    rw [heq]
    exact (chartHenselSubring C a).mul_mem hmem (h₂.2 i)

variable {ι : Type*}

/-- The polynomial `c(u(1 + Y))`: the variable `Y_i` of `c` is replaced by `u_i (1 + Y_i)`. -/
noncomputable def expandAt (u : ι → HahnSeries ℝ κ) (c : MvPolynomial ι (HahnSeries ℝ κ)) :
    MvPolynomial ι (HahnSeries ℝ κ) :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.C (u i) * (1 + MvPolynomial.X i)) c

/-- Evaluating `c(u(1 + Y))` at `Y = σ` gives `c(u(1 + σ))`. -/
theorem eval_expandAt (u σ : ι → HahnSeries ℝ κ) (c : MvPolynomial ι (HahnSeries ℝ κ)) :
    MvPolynomial.eval σ (expandAt u c) = MvPolynomial.eval (fun i => u i * (1 + σ i)) c := by
  unfold expandAt
  change MvPolynomial.eval₂Hom (RingHom.id _) σ _ = MvPolynomial.eval₂Hom (RingHom.id _) _ c
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext i
  simp

/-- The constant coefficient of `c(u(1 + Y))` is `c(u)`. -/
theorem coeff_zero_expandAt (u : ι → HahnSeries ℝ κ) (c : MvPolynomial ι (HahnSeries ℝ κ)) :
    (expandAt u c).coeff 0 = MvPolynomial.eval u c := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_expandAt]
  simp

/-- **Taylor evaluation.** If `h` fixes the coefficients of `c` and `h(u_i) = u_i (1 + σ_i)`, then `h(c(u))` is `c(u(1 + Y))` at `Y = σ`. -/
theorem map_eval_eq_eval_expandAt {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {u σ : ι → HahnSeries ℝ κ} (hu : ∀ i, h (u i) = u i * (1 + σ i))
    {c : MvPolynomial ι (HahnSeries ℝ κ)} (hc : ∀ n, h (c.coeff n) = c.coeff n) :
    h (MvPolynomial.eval u c) = MvPolynomial.eval σ (expandAt u c) := by
  have hmap : MvPolynomial.map (h : HahnSeries ℝ κ →+* HahnSeries ℝ κ) c = c := by
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [MvPolynomial.coeff_map]
    exact hc n
  have key : (h : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (MvPolynomial.eval₂ (RingHom.id _) u c) =
      MvPolynomial.eval (fun i => u i * (1 + σ i)) c := by
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id, ← MvPolynomial.eval_map, hmap]
    congr 2
    funext i
    exact hu i
  rw [eval_expandAt]
  exact key

theorem expandAt_C (u : ι → HahnSeries ℝ κ) (x : HahnSeries ℝ κ) :
    expandAt u (MvPolynomial.C x) = MvPolynomial.C x :=
  MvPolynomial.bind₁_C_right _ _

theorem expandAt_X (u : ι → HahnSeries ℝ κ) (i : ι) :
    expandAt u (MvPolynomial.X i) = MvPolynomial.C (u i) * (1 + MvPolynomial.X i) :=
  MvPolynomial.bind₁_X_right _ _

theorem expandAt_add (u : ι → HahnSeries ℝ κ) (c c' : MvPolynomial ι (HahnSeries ℝ κ)) :
    expandAt u (c + c') = expandAt u c + expandAt u c' := by
  simp only [expandAt, map_add]

theorem expandAt_neg (u : ι → HahnSeries ℝ κ) (c : MvPolynomial ι (HahnSeries ℝ κ)) :
    expandAt u (-c) = -expandAt u c := by
  simp only [expandAt, map_neg]

theorem expandAt_mul (u : ι → HahnSeries ℝ κ) (c c' : MvPolynomial ι (HahnSeries ℝ κ)) :
    expandAt u (c * c') = expandAt u c * expandAt u c' := by
  simp only [expandAt, map_mul]

private theorem coeff_mem_mul {S : Subring (HahnSeries ℝ κ)} {p q : MvPolynomial ι (HahnSeries ℝ κ)}
    (hp : ∀ n, p.coeff n ∈ S) (hq : ∀ n, q.coeff n ∈ S) (n : ι →₀ ℕ) : (p * q).coeff n ∈ S := by
  classical
  rw [MvPolynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hp _) (hq _)

private theorem coeff_mem_add {S : Subring (HahnSeries ℝ κ)} {p q : MvPolynomial ι (HahnSeries ℝ κ)}
    (hp : ∀ n, p.coeff n ∈ S) (hq : ∀ n, q.coeff n ∈ S) (n : ι →₀ ℕ) : (p + q).coeff n ∈ S := by
  have h : (p + q).coeff n = p.coeff n + q.coeff n := by simp
  rw [h]
  exact S.add_mem (hp n) (hq n)

private theorem coeff_mem_C {S : Subring (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} (hx : x ∈ S)
    (n : ι →₀ ℕ) : (MvPolynomial.C x : MvPolynomial ι (HahnSeries ℝ κ)).coeff n ∈ S := by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hx
  · exact S.zero_mem

private theorem coeff_mem_one {S : Subring (HahnSeries ℝ κ)} (n : ι →₀ ℕ) :
    (1 : MvPolynomial ι (HahnSeries ℝ κ)).coeff n ∈ S := by
  classical
  rw [MvPolynomial.coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem coeff_mem_X {S : Subring (HahnSeries ℝ κ)} (i : ι) (n : ι →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial ι (HahnSeries ℝ κ)).coeff n ∈ S := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem coeff_div_eq (p : MvPolynomial ι (HahnSeries ℝ κ)) (e : HahnSeries ℝ κ)
    (n : ι →₀ ℕ) : p.coeff n / e = (MvPolynomial.C e⁻¹ * p).coeff n := by
  rw [MvPolynomial.coeff_C_mul, div_eq_inv_mul]

private theorem coeff_div_mem_iff {S : Subring (HahnSeries ℝ κ)}
    {p : MvPolynomial ι (HahnSeries ℝ κ)} {e : HahnSeries ℝ κ} :
    (∀ n, p.coeff n / e ∈ S) ↔ ∀ n, (MvPolynomial.C e⁻¹ * p).coeff n ∈ S := by
  simp only [coeff_div_eq]

private theorem div_eq_div_mul_div (x : HahnSeries ℝ κ) {y : HahnSeries ℝ κ} (z : HahnSeries ℝ κ)
    (hy : y ≠ 0) : x / z = y / z * (x / y) := by
  rw [div_mul_div_comm, mul_comm y x, mul_div_mul_right _ _ hy]

private theorem mul_eval_C_inv_mul {e : HahnSeries ℝ κ} (he : e ≠ 0) (σ : ι → HahnSeries ℝ κ)
    (p : MvPolynomial ι (HahnSeries ℝ κ)) :
    e * MvPolynomial.eval σ (MvPolynomial.C e⁻¹ * p) = MvPolynomial.eval σ p := by
  rw [map_mul, MvPolynomial.eval_C, mul_inv_cancel_left₀ he]

private theorem mul_div_mul_div_div {x y p q : HahnSeries ℝ κ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hq : q ≠ 0) : x * p / (y * q) / (x / y) = p * q⁻¹ := by
  field_simp

variable (k) in
/-- Condition (Ad): `f = c(u) / b(u)` with `c`, `b` over `M`, `b(u) ≠ 0`, and every coefficient of `c(u(1 + Y))` and of `b(u(1 + Y))`, divided by `b(u)`, in `T`. -/
def IsTwistAdapted (M : Subalgebra k (HahnSeries ℝ κ)) (T : Subring (HahnSeries ℝ κ))
    (u : ι → HahnSeries ℝ κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ c b : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧ (∀ n, b.coeff n ∈ M) ∧
    MvPolynomial.eval u b ≠ 0 ∧ f = MvPolynomial.eval u c / MvPolynomial.eval u b ∧
    ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u b ∈ T ∧
      (expandAt u b).coeff n / MvPolynomial.eval u b ∈ T

variable (k) in
/-- The logarithmic form of (Ad), for monomial coordinates: `f = c(u) / b(u)` with `c`, `b` over `M`, `c(u), b(u) ≠ 0`, and every coefficient of `c(u(1 + Y))` divided by `c(u)`, and of `b(u(1 + Y))` divided by `b(u)`, in `T`. -/
def IsTwistLogAdapted (M : Subalgebra k (HahnSeries ℝ κ)) (T : Subring (HahnSeries ℝ κ))
    (u : ι → HahnSeries ℝ κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ c b : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧ (∀ n, b.coeff n ∈ M) ∧
    MvPolynomial.eval u c ≠ 0 ∧ MvPolynomial.eval u b ≠ 0 ∧
    f = MvPolynomial.eval u c / MvPolynomial.eval u b ∧
    ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u c ∈ T ∧
      (expandAt u b).coeff n / MvPolynomial.eval u b ∈ T

variable {M : Subalgebra k (HahnSeries ℝ κ)} {T T' : Subring (HahnSeries ℝ κ)}
  {u : ι → HahnSeries ℝ κ} {f f' : HahnSeries ℝ κ}

theorem IsTwistAdapted.mono (hf : IsTwistAdapted k M T u f) (hT : T ≤ T') :
    IsTwistAdapted k M T' u f := by
  obtain ⟨c, b, hcM, hbM, hb0, hf, hcb⟩ := hf
  exact ⟨c, b, hcM, hbM, hb0, hf, fun n => ⟨hT (hcb n).1, hT (hcb n).2⟩⟩

theorem IsTwistLogAdapted.mono (hf : IsTwistLogAdapted k M T u f) (hT : T ≤ T') :
    IsTwistLogAdapted k M T' u f := by
  obtain ⟨c, b, hcM, hbM, hc0, hb0, hf, hcb⟩ := hf
  exact ⟨c, b, hcM, hbM, hc0, hb0, hf, fun n => ⟨hT (hcb n).1, hT (hcb n).2⟩⟩

/-- (F1) Log adapted elements are closed under products. -/
theorem IsTwistLogAdapted.mul (hf : IsTwistLogAdapted k M T u f)
    (hf' : IsTwistLogAdapted k M T u f') : IsTwistLogAdapted k M T u (f * f') := by
  obtain ⟨c, b, hcM, hbM, hc0, hb0, rfl, hcb⟩ := hf
  obtain ⟨c', b', hcM', hbM', hc0', hb0', rfl, hcb'⟩ := hf'
  have hP := coeff_div_mem_iff.1 fun n => (hcb n).1
  have hQ := coeff_div_mem_iff.1 fun n => (hcb n).2
  have hP' := coeff_div_mem_iff.1 fun n => (hcb' n).1
  have hQ' := coeff_div_mem_iff.1 fun n => (hcb' n).2
  refine ⟨c * c', b * b', coeff_mem_mul (S := M.toSubring) hcM hcM',
    coeff_mem_mul (S := M.toSubring) hbM hbM', ?_, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero hc0 hc0'
  · rw [map_mul]
    exact mul_ne_zero hb0 hb0'
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [coeff_div_eq, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C, mul_mul_mul_comm]
    exact coeff_mem_mul hP hP' n
  · rw [coeff_div_eq, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C, mul_mul_mul_comm]
    exact coeff_mem_mul hQ hQ' n

/-- (F1) Log adapted elements are closed under inverses. -/
theorem IsTwistLogAdapted.inv (hf : IsTwistLogAdapted k M T u f) :
    IsTwistLogAdapted k M T u f⁻¹ := by
  obtain ⟨c, b, hcM, hbM, hc0, hb0, rfl, hcb⟩ := hf
  exact ⟨b, c, hbM, hcM, hb0, hc0, inv_div _ _, fun n => ⟨(hcb n).2, (hcb n).1⟩⟩

/-- (F1) A nonzero element of `M` is log adapted. -/
theorem isTwistLogAdapted_of_mem (hf : f ∈ M) (hf0 : f ≠ 0) : IsTwistLogAdapted k M T u f := by
  refine ⟨MvPolynomial.C f, MvPolynomial.C 1, coeff_mem_C (S := M.toSubring) hf,
    coeff_mem_C (S := M.toSubring) M.one_mem, ?_, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rwa [MvPolynomial.eval_C]
  · rw [MvPolynomial.eval_C]
    exact one_ne_zero
  · rw [MvPolynomial.eval_C, MvPolynomial.eval_C, div_one]
  · rw [expandAt_C, MvPolynomial.eval_C, coeff_div_eq, ← map_mul, inv_mul_cancel₀ hf0]
    exact coeff_mem_C T.one_mem n
  · rw [expandAt_C, MvPolynomial.eval_C, div_one]
    exact coeff_mem_C T.one_mem n

/-- (F1) A nonzero `u_i` is log adapted. -/
theorem isTwistLogAdapted_X {i : ι} (hu : u i ≠ 0) : IsTwistLogAdapted k M T u (u i) := by
  classical
  refine ⟨MvPolynomial.X i, MvPolynomial.C 1, coeff_mem_X (S := M.toSubring) i,
    coeff_mem_C (S := M.toSubring) M.one_mem, ?_, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rwa [MvPolynomial.eval_X]
  · rw [MvPolynomial.eval_C]
    exact one_ne_zero
  · rw [MvPolynomial.eval_X, MvPolynomial.eval_C, div_one]
  · rw [expandAt_X, MvPolynomial.eval_X, MvPolynomial.coeff_C_mul, mul_div_cancel_left₀ _ hu]
    exact coeff_mem_add (fun n => coeff_mem_one n) (coeff_mem_X i) n
  · rw [expandAt_C, MvPolynomial.eval_C, div_one]
    exact coeff_mem_C T.one_mem n

/-- (F2) A log adapted element of `T` is adapted. -/
theorem IsTwistLogAdapted.isTwistAdapted (hf : IsTwistLogAdapted k M T u f) (hfT : f ∈ T) :
    IsTwistAdapted k M T u f := by
  obtain ⟨c, b, hcM, hbM, hc0, hb0, rfl, hcb⟩ := hf
  refine ⟨c, b, hcM, hbM, hb0, rfl, fun n => ⟨?_, (hcb n).2⟩⟩
  rw [div_eq_div_mul_div _ _ hc0]
  exact T.mul_mem hfT (hcb n).1

/-- (F3) An adapted element lies in `T`. -/
theorem IsTwistAdapted.mem (hf : IsTwistAdapted k M T u f) : f ∈ T := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  rw [← coeff_zero_expandAt u c]
  exact (hcb 0).1

/-- (F3) An element of `M` that lies in `T` is adapted. -/
theorem isTwistAdapted_of_mem (hfM : f ∈ M) (hfT : f ∈ T) : IsTwistAdapted k M T u f := by
  refine ⟨MvPolynomial.C f, MvPolynomial.C 1, coeff_mem_C (S := M.toSubring) hfM,
    coeff_mem_C (S := M.toSubring) M.one_mem, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.eval_C]
    exact one_ne_zero
  · rw [MvPolynomial.eval_C, MvPolynomial.eval_C, div_one]
  · rw [expandAt_C, MvPolynomial.eval_C, div_one]
    exact coeff_mem_C hfT n
  · rw [expandAt_C, MvPolynomial.eval_C, div_one]
    exact coeff_mem_C T.one_mem n

/-- (F3) Adapted elements are closed under sums. -/
theorem IsTwistAdapted.add (hf : IsTwistAdapted k M T u f) (hf' : IsTwistAdapted k M T u f') :
    IsTwistAdapted k M T u (f + f') := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  obtain ⟨c', b', hcM', hbM', hb0', rfl, hcb'⟩ := hf'
  have hP := coeff_div_mem_iff.1 fun n => (hcb n).1
  have hQ := coeff_div_mem_iff.1 fun n => (hcb n).2
  have hP' := coeff_div_mem_iff.1 fun n => (hcb' n).1
  have hQ' := coeff_div_mem_iff.1 fun n => (hcb' n).2
  refine ⟨c * b' + c' * b, b * b',
    coeff_mem_add (coeff_mem_mul (S := M.toSubring) hcM hbM')
      (coeff_mem_mul (S := M.toSubring) hcM' hbM),
    coeff_mem_mul (S := M.toSubring) hbM hbM', ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero hb0 hb0'
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb0 hb0']
    ring
  · rw [coeff_div_eq]
    convert coeff_mem_add (coeff_mem_mul hP hQ') (coeff_mem_mul hP' hQ) n using 2
    rw [expandAt_add, expandAt_mul, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C]
    ring
  · rw [coeff_div_eq, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C, mul_mul_mul_comm]
    exact coeff_mem_mul hQ hQ' n

/-- (F3) Adapted elements are closed under negation. -/
theorem IsTwistAdapted.neg (hf : IsTwistAdapted k M T u f) : IsTwistAdapted k M T u (-f) := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  refine ⟨-c, b, fun n => ?_, hbM, hb0, ?_, fun n => ⟨?_, (hcb n).2⟩⟩
  · rw [MvPolynomial.coeff_neg]
    exact M.neg_mem (hcM n)
  · rw [map_neg]
    ring
  · rw [expandAt_neg, MvPolynomial.coeff_neg]
    convert T.neg_mem (hcb n).1 using 1
    ring

/-- (F3) Adapted elements are closed under products. -/
theorem IsTwistAdapted.mul (hf : IsTwistAdapted k M T u f) (hf' : IsTwistAdapted k M T u f') :
    IsTwistAdapted k M T u (f * f') := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  obtain ⟨c', b', hcM', hbM', hb0', rfl, hcb'⟩ := hf'
  have hP := coeff_div_mem_iff.1 fun n => (hcb n).1
  have hQ := coeff_div_mem_iff.1 fun n => (hcb n).2
  have hP' := coeff_div_mem_iff.1 fun n => (hcb' n).1
  have hQ' := coeff_div_mem_iff.1 fun n => (hcb' n).2
  refine ⟨c * c', b * b', coeff_mem_mul (S := M.toSubring) hcM hcM',
    coeff_mem_mul (S := M.toSubring) hbM hbM', ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero hb0 hb0'
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [coeff_div_eq, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C, mul_mul_mul_comm]
    exact coeff_mem_mul hP hP' n
  · rw [coeff_div_eq, expandAt_mul, map_mul (MvPolynomial.eval u), mul_inv,
      map_mul MvPolynomial.C, mul_mul_mul_comm]
    exact coeff_mem_mul hQ hQ' n

/-- (F3) The inverse of an adapted element is adapted when it lies in `T`. -/
theorem IsTwistAdapted.inv (hf : IsTwistAdapted k M T u f) (hf0 : f ≠ 0) (hfT : f⁻¹ ∈ T) :
    IsTwistAdapted k M T u f⁻¹ := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  have hc0 : MvPolynomial.eval u c ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  rw [inv_div] at hfT
  refine ⟨b, c, hbM, hcM, hc0, inv_div _ _, fun n => ⟨?_, ?_⟩⟩
  · rw [div_eq_div_mul_div _ _ hb0]
    exact T.mul_mem hfT (hcb n).2
  · rw [div_eq_div_mul_div _ _ hb0]
    exact T.mul_mem hfT (hcb n).1

/-- (F4) An adapted element whose inverse lies in `T` is log adapted. -/
theorem IsTwistAdapted.isTwistLogAdapted (hf : IsTwistAdapted k M T u f) (hf0 : f ≠ 0)
    (hfT : f⁻¹ ∈ T) : IsTwistLogAdapted k M T u f := by
  obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hf
  have hc0 : MvPolynomial.eval u c ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  rw [inv_div] at hfT
  refine ⟨c, b, hcM, hbM, hc0, hb0, rfl, fun n => ⟨?_, (hcb n).2⟩⟩
  rw [div_eq_div_mul_div _ _ hb0]
  exact T.mul_mem hfT (hcb n).1

variable {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A polynomial with coefficients in `H(C, a)` takes values in `H(C, a)` at the points of `H(C, a)`. -/
theorem eval_mem_chartHensel_mv {P : MvPolynomial ι (HahnSeries ℝ κ)}
    (hP : ∀ n, P.coeff n ∈ chartHensel C a) {σ : ι → HahnSeries ℝ κ}
    (hσ : ∀ i, σ i ∈ chartHensel C a) : MvPolynomial.eval σ P ∈ chartHensel C a := by
  rw [MvPolynomial.eval_eq]
  exact (chartHenselSubring C a).sum_mem fun d _ => (chartHenselSubring C a).mul_mem (hP d)
    ((chartHenselSubring C a).prod_mem fun i _ => (chartHenselSubring C a).pow_mem (hσ i) _)

private theorem absVal_eq_one_of_map_eq_mul (hg : IsIsometric g) {b x : HahnSeries ℝ κ}
    (hb : b ≠ 0) (h : g b = b * x) : absVal x = 1 := by
  have hb' : absVal b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h' := hg b
  rw [h, map_mul] at h'
  exact mul_left_cancel₀ hb' (h'.trans (mul_one _).symm)

/-- **(R3) in several variables, with coefficients in `H(C, a)`.** Let `g` be an isometric automorphism of `Ω`, `σ_i ∈ H(C, a)`, `b ≠ 0`, and `P`, `Q` polynomials with coefficients in `H(C, a)` such that `g(c) = b P(σ)` and `g(b) = b Q(σ)`. Then `g(c / b)` and `g(b) / b` lie in `H(C, a)`. -/
theorem map_div_mem_chartHensel_of_adapted_mv (hg : IsIsometric g) {σ : ι → HahnSeries ℝ κ}
    (hσ : ∀ i, σ i ∈ chartHensel C a) {c b : HahnSeries ℝ κ} (hb : b ≠ 0)
    {P Q : MvPolynomial ι (HahnSeries ℝ κ)} (hP : ∀ n, P.coeff n ∈ chartHensel C a)
    (hQ : ∀ n, Q.coeff n ∈ chartHensel C a) (hc : g c = b * MvPolynomial.eval σ P)
    (hgb : g b = b * MvPolynomial.eval σ Q) :
    g (c / b) ∈ chartHensel C a ∧ g b / b ∈ chartHensel C a := by
  have hPH := eval_mem_chartHensel_mv hP hσ
  have hQH := eval_mem_chartHensel_mv hQ hσ
  have hQ1 := absVal_eq_one_of_map_eq_mul hg hb hgb
  have hgbb : g b / b = MvPolynomial.eval σ Q := by rw [hgb, mul_div_cancel_left₀ _ hb]
  refine ⟨?_, by rw [hgbb]; exact hQH⟩
  rw [map_div₀, hc, hgb, mul_div_mul_left _ _ hb, div_eq_mul_inv]
  exact (chartHenselSubring C a).mul_mem hPH ((isHenselClosed_hensClosure _).1 _ hQH hQ1)

/-- **Stability of a twist.** Let `h` be an isometric automorphism of `Ω` that fixes the `k`-subalgebra `M` and every `a_i`, with `h(u_i) = u_i (1 + σ_i)` and `h⁻¹(u_i) = u_i (1 + σ'_i)` for `σ_i, σ'_i ∈ H(C, a)`. If the model of `C` is `k[S]`, every `s ∈ S` is adapted and every monomial coordinate `z_j` is log adapted, relative to `H(C, a)`, then `h` is stable at `C`. -/
theorem isStableAt_of_twist {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hh : IsIsometric h)
    (ha : ∀ i, h (a i) = a i) (hM : ∀ x ∈ M, h x = x) {σ σ' : ι → HahnSeries ℝ κ}
    (hu : ∀ i, h (u i) = u i * (1 + σ i)) (hu' : ∀ i, h.symm (u i) = u i * (1 + σ' i))
    (hσ : ∀ i, σ i ∈ chartHensel C a) (hσ' : ∀ i, σ' i ∈ chartHensel C a)
    {S : Set (HahnSeries ℝ κ)} (hA : C.model = Algebra.adjoin k S)
    (hS : ∀ s ∈ S, IsTwistAdapted k M (chartHenselSubring C a) u s)
    (hz : ∀ j, IsTwistLogAdapted k M (chartHenselSubring C a) u (C.z j)) :
    IsStableAt C a h := by
  have hk : FixesGround k h := fun c => hM _ (M.algebraMap_mem c)
  have hM' : ∀ x ∈ M, h.symm x = x := fun x hx => (RingEquiv.symm_apply_eq h).2 (hM x hx).symm
  refine isStableAt_of_generators hh ha (Θ := ∅) (by rw [Set.union_empty]; exact hA) hk
    (fun s hs => ?_) (fun θ hθ => absurd hθ (Set.notMem_empty θ))
    (fun θ hθ => absurd hθ (Set.notMem_empty θ)) (fun j => ?_)
  · obtain ⟨c, b, hcM, hbM, hb0, rfl, hcb⟩ := hS s hs
    have hP := coeff_div_mem_iff.1 fun n => (hcb n).1
    have hQ := coeff_div_mem_iff.1 fun n => (hcb n).2
    refine ⟨(map_div_mem_chartHensel_of_adapted_mv hh hσ hb0 hP hQ ?_ ?_).1,
      (map_div_mem_chartHensel_of_adapted_mv hh.symm hσ' hb0 hP hQ ?_ ?_).1⟩
    · rw [mul_eval_C_inv_mul hb0, map_eval_eq_eval_expandAt hu fun n => hM _ (hcM n)]
    · rw [mul_eval_C_inv_mul hb0, map_eval_eq_eval_expandAt hu fun n => hM _ (hbM n)]
    · rw [mul_eval_C_inv_mul hb0, map_eval_eq_eval_expandAt hu' fun n => hM' _ (hcM n)]
    · rw [mul_eval_C_inv_mul hb0, map_eval_eq_eval_expandAt hu' fun n => hM' _ (hbM n)]
  · obtain ⟨c, b, hcM, hbM, hc0, hb0, heq, hcb⟩ := hz j
    have hP := eval_mem_chartHensel_mv (coeff_div_mem_iff.1 fun n => (hcb n).1) hσ
    have hQ := eval_mem_chartHensel_mv (coeff_div_mem_iff.1 fun n => (hcb n).2) hσ
    have hgc := (mul_eval_C_inv_mul hc0 σ (expandAt u c)).trans
      (map_eval_eq_eval_expandAt hu fun n => hM _ (hcM n)).symm
    have hgb := (mul_eval_C_inv_mul hb0 σ (expandAt u b)).trans
      (map_eval_eq_eval_expandAt hu fun n => hM _ (hbM n)).symm
    have hQ1 := absVal_eq_one_of_map_eq_mul hh hb0 hgb.symm
    have hQ0 : MvPolynomial.eval σ (MvPolynomial.C (MvPolynomial.eval u b)⁻¹ * expandAt u b) ≠ 0 :=
      fun h0 => zero_ne_one (by rw [← hQ1, h0, map_zero])
    rw [heq, map_div₀, ← hgc, ← hgb, mul_div_mul_div_div hc0 hb0 hQ0]
    exact (chartHenselSubring C a).mul_mem hP ((isHenselClosed_hensClosure _).1 _ hQ hQ1)

/-- **Proposition A** (comment 7631570608 §2). Let `g` be an isometric automorphism of `Ω` that fixes the `k`-subalgebra `M` and every `a_i`, with `g(u_{i₀}) = u_{i₀} (1 + a_l)`, `|1 + a_l| = 1`, and `g(u_i) = u_i` for `i ≠ i₀`. If the model of `C` is `k[S]`, every `s ∈ S` is adapted and every monomial coordinate `z_j` is log adapted, relative to `H(C, a)`, then `g` is stable at `C`. This is `isStableAt_of_twist` with `σ = a_l e_{i₀}`. -/
theorem isStableAt_of_torus [DecidableEq ι] (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i)
    (hM : ∀ x ∈ M, g x = x) {i₀ : ι} {l : Fin N} (hu : g (u i₀) = u i₀ * (1 + a l))
    (hfix : ∀ i, i ≠ i₀ → g (u i) = u i) (ha1 : absVal (1 + a l) = 1)
    {S : Set (HahnSeries ℝ κ)} (hA : C.model = Algebra.adjoin k S)
    (hS : ∀ s ∈ S, IsTwistAdapted k M (chartHenselSubring C a) u s)
    (hz : ∀ j, IsTwistLogAdapted k M (chartHenselSubring C a) u (C.z j)) :
    IsStableAt C a g := by
  have hal : a l ∈ chartHensel C a :=
    le_hensClosure _ (Subring.subset_closure (Or.inr ⟨l, rfl⟩))
  have h10 : 1 + a l ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha1
    exact zero_ne_one ha1
  have hinv : (1 + a l)⁻¹ ∈ chartHensel C a :=
    (isHenselClosed_hensClosure _).1 _
      ((chartHenselSubring C a).add_mem (chartHenselSubring C a).one_mem hal) ha1
  have he : 1 + ((1 + a l)⁻¹ - 1) = (1 + a l)⁻¹ := by ring
  refine isStableAt_of_twist hg ha hM (σ := Pi.single i₀ (a l))
    (σ' := Pi.single i₀ ((1 + a l)⁻¹ - 1)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) hA hS hz
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same, hu]
    · rw [Pi.single_eq_of_ne hi, add_zero, mul_one, hfix i hi]
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same, he, RingEquiv.symm_apply_eq, map_mul, map_inv₀, hu, map_add, map_one,
        ha l, mul_inv_cancel_right₀ h10]
    · rw [Pi.single_eq_of_ne hi, add_zero, mul_one, RingEquiv.symm_apply_eq, hfix i hi]
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same]
      exact hal
    · rw [Pi.single_eq_of_ne hi]
      exact (chartHenselSubring C a).zero_mem
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same]
      exact (chartHenselSubring C a).sub_mem hinv (chartHenselSubring C a).one_mem
    · rw [Pi.single_eq_of_ne hi]
      exact (chartHenselSubring C a).zero_mem

end Charts

end Singularity
