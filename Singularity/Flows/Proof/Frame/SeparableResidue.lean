/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Elements of `F[x^(p^N)]` for every `N`

This file is the algebraic half of item F28-2 of the plan for the proof of Statement F (issue #1434). Let `L` be a field of characteristic `p > 0` over a field `F`, and `x_1, ..., x_m ∈ L`. An element `r` of `L` that lies in `F[x_1^(p^N), ..., x_m^(p^N)]` for every `N` is separable algebraic over `F`.

The proof works in an algebraic closure `Ω` of `L`, with the algebraic closure `k` of `F` in `Ω`, which is algebraically closed. The ring `S = k[x]` is a Noetherian domain, and by the theorem of Zariski it has a `k`-algebra map `φ : S → k`.

* Since `k` is perfect, every element of `F[x^(p^N)]` is the `p^N`-th power of an element of `S`. Hence `r - φ(r)` is the `p^N`-th power of an element of `ker φ` for every `N`, so it lies in every power of `ker φ`, and it is `0` by the intersection theorem of Krull. So `r = φ(r)` lies in `k`.
* Each `φ(x_i)` lies in `k`, which is purely inseparable over the separable closure of `F` in `k`. So `φ(x_i)^(p^N)` is separable over `F` for `N` large, and then `r = φ(r)` lies in `F[φ(x)^(p^N)]`, which is separable over `F`.

## Main results

* `Singularity.pow_mem_adjoin_pow`: the `p^N`-th power of an element of `F[x]` lies in `F[x^(p^N)]`.
* `Singularity.isSeparable_of_forall_mem_adjoin_pow`: an element of `F[x^(p^N)]` for every `N` is separable over `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

noncomputable section

namespace Singularity

/-- In characteristic `p`, the `p^N`-th power of an element of `F[x]` lies in `F[x^(p^N)]`. -/
theorem pow_mem_adjoin_pow {F L : Type*} [Field F] [CommRing L] [Algebra F L] {p : ℕ}
    [Fact p.Prime] [CharP L p] {ι : Type*} (x : ι → L) {z : L}
    (hz : z ∈ Algebra.adjoin F (Set.range x)) (N : ℕ) :
    z ^ p ^ N ∈ Algebra.adjoin F (Set.range fun i => x i ^ p ^ N) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap a =>
    rw [← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  | add z z' _ _ h h' =>
    rw [add_pow_char_pow]
    exact add_mem h h'
  | mul z z' _ _ h h' =>
    rw [mul_pow]
    exact mul_mem h h'

/-- Let `L` be a field of characteristic `p > 0` over a field `F`, and `x_i ∈ L` finitely many. An element `r` of `F[x^(p^N)]` for every `N` is separable over `F`. -/
theorem isSeparable_of_forall_mem_adjoin_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [hp : Fact p.Prime] [CharP L p] {ι : Type*} [Finite ι] (x : ι → L) {r : L}
    (hr : ∀ N : ℕ, r ∈ Algebra.adjoin F (Set.range fun i => x i ^ p ^ N)) :
    IsSeparable F r := by
  classical
  have := Fintype.ofFinite ι
  have : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  let Ω := AlgebraicClosure L
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap L Ω).injective p
  let k : IntermediateField F Ω := algebraicClosure F Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : CharP k p := (algebraMap k Ω).charP (algebraMap k Ω).injective p
  let y : ι → Ω := fun i => algebraMap L Ω (x i)
  let S : Subalgebra k Ω := Algebra.adjoin k (Set.range y)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap k S).injective p
  -- The image of `r` lies in `F[y^(p^N)]` for every `N`.
  have hmap : ∀ N : ℕ, algebraMap L Ω r ∈ Algebra.adjoin F (Set.range fun i => y i ^ p ^ N) := by
    intro N
    have h : IsScalarTower.toAlgHom F L Ω r ∈
        (Algebra.adjoin F (Set.range fun i => x i ^ p ^ N)).map (IsScalarTower.toAlgHom F L Ω) :=
      Subalgebra.mem_map.2 ⟨r, hr N, rfl⟩
    rw [← Algebra.adjoin_image, ← Set.range_comp] at h
    simpa [Function.comp_def, y] using h
  -- Every element of `F[y^(p^N)]` is the `p^N`-th power of an element of `S`.
  have hroot : ∀ (N : ℕ) (z : Ω), z ∈ Algebra.adjoin F (Set.range fun i => y i ^ p ^ N) →
      ∃ s ∈ S, s ^ p ^ N = z := by
    intro N z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
    | algebraMap a =>
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F k a)
        (pow_pos hp.out.pos N)
      refine ⟨algebraMap k Ω d, S.algebraMap_mem d, ?_⟩
      rw [← map_pow, hd, ← IsScalarTower.algebraMap_apply]
    | add z z' _ _ h h' =>
      obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨s', hs', rfl⟩ := h'
      exact ⟨s + s', add_mem hs hs', by rw [add_pow_char_pow]⟩
    | mul z z' _ _ h h' =>
      obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨s', hs', rfl⟩ := h'
      exact ⟨s * s', mul_mem hs hs', mul_pow s s' _⟩
  -- A `k`-algebra map `φ : S → k`, by the theorem of Zariski.
  have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType S).1 <| by
    simpa [S, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] using
      Subalgebra.fg_adjoin_finset (R := k) (Finset.univ.image y)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (S ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  have : Algebra.IsIntegral k (S ⧸ m) := Algebra.IsIntegral.of_finite k (S ⧸ m)
  have : Algebra.IsAlgebraic k (S ⧸ m) := Algebra.IsIntegral.isAlgebraic
  let φ : S →ₐ[k] k := (IsAlgClosed.lift : (S ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)
  -- Step 1: the image of `r` is `φ(r) ∈ k`.
  have hrS : algebraMap L Ω r ∈ S := by
    obtain ⟨s, hs, hs'⟩ := hroot 0 _ (hmap 0)
    rw [pow_zero, pow_one] at hs'
    exact hs' ▸ hs
  set c : k := φ ⟨_, hrS⟩ with hc
  have hrc : algebraMap L Ω r = algebraMap k Ω c := by
    have hmem : (⟨_, hrS⟩ - algebraMap k S c : S) ∈ ⨅ n : ℕ, (RingHom.ker φ) ^ n := by
      refine Submodule.mem_iInf _ |>.2 fun n => ?_
      obtain ⟨s, hs, hs'⟩ := hroot n _ (hmap n)
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos n)
      have h1 : (⟨_, hrS⟩ - algebraMap k S c : S) = (⟨s, hs⟩ - algebraMap k S d) ^ p ^ n := by
        rw [sub_pow_char_pow, ← map_pow, hd]
        congr 1
        exact Subtype.ext hs'.symm
      have h2 : (⟨s, hs⟩ - algebraMap k S d : S) ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker]
        have h3 : φ (⟨s, hs⟩ - algebraMap k S d) ^ p ^ n = 0 := by
          rw [← map_pow, ← h1, map_sub, AlgHom.commutes, ← hc, Algebra.algebraMap_self,
            RingHom.id_apply, sub_self]
        exact pow_eq_zero_iff (pow_ne_zero n hp.out.ne_zero) |>.1 h3
      rw [h1]
      exact Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (Ideal.pow_mem_pow h2 _)
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top φ)] at hmem
    have := congrArg Subtype.val (sub_eq_zero.1 hmem)
    simpa using this
  -- Step 2: `c` is separable over `F`.
  let Fs : IntermediateField F k := separableClosure F k
  have : CharP Fs p := (algebraMap Fs k).charP (algebraMap Fs k).injective p
  have hyS : ∀ i, y i ∈ S := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hpow : ∀ i, ∃ n : ℕ, φ ⟨y i, hyS i⟩ ^ p ^ n ∈ Fs := fun i => by
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem Fs p (φ ⟨y i, hyS i⟩)
    exact ⟨n, ha ▸ a.2⟩
  choose n hn using hpow
  set N := Finset.univ.sup n
  have hNi : ∀ i, φ ⟨y i, hyS i⟩ ^ p ^ N ∈ Fs := fun i => by
    obtain ⟨e, he⟩ : ∃ e, N = n i + e :=
      Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
    rw [he, pow_add, pow_mul]
    exact pow_mem (hn i) _
  have hle : Algebra.adjoin F (Set.range fun i => y i ^ p ^ N) ≤ S.restrictScalars F :=
    Algebra.adjoin_le fun z ⟨i, hi⟩ => hi ▸ pow_mem (hyS i) _
  have hsep : ∀ z (hz : z ∈ Algebra.adjoin F (Set.range fun i => y i ^ p ^ N)),
      φ ⟨z, hle hz⟩ ∈ Fs := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have : (⟨y i ^ p ^ N, hle (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ : S) = ⟨y i, hyS i⟩ ^ p ^ N :=
        rfl
      rw [this, map_pow]
      exact hNi i
    | algebraMap a =>
      have : (⟨algebraMap F Ω a, hle (Subalgebra.algebraMap_mem _ a)⟩ : S) =
          algebraMap k S (algebraMap F k a) :=
        Subtype.ext (IsScalarTower.algebraMap_apply F k Ω a)
      rw [this, AlgHom.commutes]
      exact Fs.algebraMap_mem a
    | add z z' hz hz' h h' =>
      have : (⟨z + z', hle (add_mem hz hz')⟩ : S) = ⟨z, hle hz⟩ + ⟨z', hle hz'⟩ := rfl
      rw [this, map_add]
      exact add_mem h h'
    | mul z z' hz hz' h h' =>
      have : (⟨z * z', hle (mul_mem hz hz')⟩ : S) = ⟨z, hle hz⟩ * ⟨z', hle hz'⟩ := rfl
      rw [this, map_mul]
      exact mul_mem h h'
  have hcs : IsSeparable F c := mem_separableClosure_iff.1 (hsep _ (hmap N))
  -- Transport to `r`.
  have e1 := minpoly.algHom_eq (IsScalarTower.toAlgHom F L Ω) (algebraMap L Ω).injective r
  have e2 := minpoly.algHom_eq k.val k.val.injective c
  unfold IsSeparable at hcs ⊢
  rw [← e1, show IsScalarTower.toAlgHom F L Ω r = k.val c from hrc, e2]
  exact hcs

end Singularity
