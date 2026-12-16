/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValuative

/-!
# Auxiliary variables and their log radii for a cube

For log radii `r₀` in the box of `S`, this file gives each `v ∈ S` a fresh auxiliary partner `u_v`, with log radius `c_(u_v) = r₀_v`, so that `⟨n, r₀⟩ = ∑_v n_v c_(u_v)` for every `n ∈ ℤ^S` (item 7d.3 of Statement P, Theorem 7.12, the aux variables of clause (R2)). The partner of `cube n` is `aux (N + 2n) 1` and that of `aux j e` is `aux (N + 2j + 1) (e + 1)`, where `N` exceeds every index `j` with `aux j e ∈ S`. The bound of `u_v` is `N_v + 1`, so `-N_(u_v) < r₀_v`.

## Main definitions

* `LinkFrame.CubeFrame.auxPartner S v`: the partner `u_v` of `v`.
* `LinkFrame.CubeFrame.auxRadii S r₀`: the set `U` of the partners of `S` and the log radii `c`.

## Main results

* `LinkFrame.CubeFrame.auxRadii_spec`: `U` consists of auxiliary variables outside `S`, `c_u ∈ (-N_u, 0)`, `|U| ≤ |S|`, and `⟨n, r₀⟩` is an integer combination of the `c_u`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace LinkFrame.CubeFrame

open Patching

private def auxIndex : Var → ℕ
  | .cube _ => 0
  | .aux j _ => j + 1

private theorem lt_auxShift {S : Finset Var} {j e : ℕ} (h : Var.aux j e ∈ S) :
    j < S.sup auxIndex :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Finset.le_sup (f := auxIndex) h)

/-- The partner `u_v` of `v`: `aux (N + 2n) 1` for `cube n` and `aux (N + 2j + 1) (e + 1)` for `aux j e`. -/
def auxPartner (S : Finset Var) : Var → Var
  | .cube n => .aux (S.sup auxIndex + 2 * n) 1
  | .aux j e => .aux (S.sup auxIndex + 2 * j + 1) (e + 1)

private def auxUnpartner (S : Finset Var) : Var → Var
  | .cube _ => .cube 0
  | .aux j e => if (j - S.sup auxIndex) % 2 = 0 then .cube ((j - S.sup auxIndex) / 2)
      else .aux ((j - S.sup auxIndex) / 2) (e - 1)

private theorem auxUnpartner_auxPartner (S : Finset Var) (v : Var) :
    auxUnpartner S (auxPartner S v) = v := by
  cases v with
  | cube n =>
    simp only [auxPartner, auxUnpartner]
    split_ifs
    · congr 1; omega
    · omega
  | aux j e =>
    simp only [auxPartner, auxUnpartner]
    split_ifs
    · omega
    · congr 1; omega

/-- **The aux variables and their log radii.** The partners `u_v`, `v ∈ S`, with `c_(u_v) = r₀_v`. -/
def auxRadii (S : Finset Var) (r₀ : Var → ℝ) : Finset Var × (Var → ℝ) :=
  (S.map ⟨auxPartner S, Function.LeftInverse.injective (auxUnpartner_auxPartner S)⟩, fun u => r₀ (auxUnpartner S u))

/-- The log radius of the partner `u_v` is `r₀_v`. -/
@[simp]
theorem auxRadii_snd_auxPartner (S : Finset Var) (r₀ : Var → ℝ) (v : Var) :
    (auxRadii S r₀).2 (auxPartner S v) = r₀ v :=
  congrArg r₀ (auxUnpartner_auxPartner S v)

/-- The elements of `U` are the partners of the elements of `S`. -/
theorem mem_auxRadii_fst {S : Finset Var} {r₀ : Var → ℝ} {u : Var} :
    u ∈ (auxRadii S r₀).1 ↔ ∃ v ∈ S, auxPartner S v = u :=
  Finset.mem_map

/-- **The aux radii (item 7d.3).** For `r₀` in the box of `S`, `U` is disjoint from `S` and consists of auxiliary variables, `c_u ∈ (-N_u, 0)` on `U`, `|U| ≤ |S|`, and `⟨n, r₀⟩` is an integer combination of the `c_u`. -/
theorem auxRadii_spec {S : Finset Var} {r₀ : Var → ℝ} (hr₀ : r₀ ∈ cubeBox S) :
    Disjoint S (auxRadii S r₀).1 ∧ (∀ u ∈ (auxRadii S r₀).1, u.IsAux) ∧
      (∀ u ∈ (auxRadii S r₀).1, -u.bound < (auxRadii S r₀).2 u ∧ (auxRadii S r₀).2 u < 0) ∧
      (auxRadii S r₀).1.card ≤ S.card ∧
      ∀ n : S → ℤ, ∃ m : Var → ℤ,
        ∑ v, (n v : ℝ) * r₀ v = ∑ u ∈ (auxRadii S r₀).1, (m u : ℝ) * (auxRadii S r₀).2 u := by
  refine ⟨Finset.disjoint_right.2 fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    (Finset.card_map _).le, fun n => ⟨fun u => if h : auxUnpartner S u ∈ S then n ⟨_, h⟩ else 0,
      ?_⟩⟩
  · obtain ⟨v, -, rfl⟩ := mem_auxRadii_fst.1 hu
    cases v with
    | cube n => exact fun h => by have := lt_auxShift h; omega
    | aux j e => exact fun h => by have := lt_auxShift h; omega
  · obtain ⟨v, -, rfl⟩ := mem_auxRadii_fst.1 hu
    cases v <;> trivial
  · obtain ⟨v, hv, rfl⟩ := mem_auxRadii_fst.1 hu
    have h := hr₀ v hv
    rw [auxRadii_snd_auxPartner]
    cases v <;> simp only [auxPartner, Var.bound] at h ⊢ <;> push_cast at h ⊢ <;>
      exact ⟨by linarith [h.1], h.2⟩
  · dsimp only [auxRadii]
    rw [Finset.sum_map, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [auxUnpartner_auxPartner, v.2]

end LinkFrame.CubeFrame

end Singularity
