/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricAffine
import Singularity.Frames.Toric.ProjectiveFan

/-!
# The ideal of a projective subdivision

This file proves the algebraic steps of the proof of Corollary 6.5.4(2) and (3) of Volume 10 (toric resolution in every characteristic). Let `F'` be a fan that subdivides a fan `F`, with a support function `φ` (Definition 6.5.1(2)). For a cone `σ` and a function `h`, let

`I'_σ = ⊕ {k χ^m : m ∈ M, m ≥ h on σ} ⊆ k[S_σ]` (`Singularity.Toric.supportIdeal`).

## Main results

* `Singularity.Toric.mem_supportIdeal_iff`: `f ∈ I'_σ` exactly when all exponents `m` of `f` have `m ≥ h` on `σ`.
* `Singularity.Toric.exists_mem_le_of_subdivides`: Theorem 6.4.5(2), first sentence: every cone of `F` is the union of the cones of `F'` contained in it.
* `Singularity.Toric.exists_supportForm`: there is `d ≥ 1` such that each pair `σ' ⊆ σ` with `σ ∈ F`, `σ' ∈ F'` has an integral form `a ≥ dφ` on `σ` with equality exactly on `σ'`.
* `Singularity.Toric.map_faceHom_supportIdeal`: if `h ≥ 0` is piecewise linear with integral slopes on `σ` and `τ = σ ∩ m^⊥` with `m ∈ S_σ`, then `I'_σ k[S_τ] = I'_τ`, so the ideals glue.
* `Singularity.Toric.exists_supportIdeal`: **Corollary 6.5.4(2)**, the ideal `I'` for `h = dφ`: it contains the characters `χ^{a_{σ'}}`, its order function is `dφ`, it glues along faces, and it is the unit ideal on the cones where `φ = 0`.
* `Singularity.Toric.supportIdeal_starHeight_eq_top`: the input of Corollary 6.5.4(3): for a star subdivision at `v` with the support function `φ_v`, `I'_σ` is the unit ideal on every cone `σ ∌ v`.

## The proof

The forms `m_{σ, σ'} ∈ M_ℚ` of Definition 6.5.1 are finitely many, so one `d ≥ 1` clears all their denominators, and `a_{σ'} = d m_{σ, σ'}` lies in `S_σ` since `φ ≥ 0`. For the gluing, let `w ≥ h` on `τ`. On each piece `⟨s⟩` of `σ` where `h = a` is linear, `w + c m - a` is a linear form, so it is enough to check it at the generators `g ∈ s`: at `g ∈ τ` it is `(w - a)(g) ≥ 0`, and at `g ∉ τ` we have `m(g) ≥ 1`, so `c ≥ |(w - a)(g)|` works. Then `χ^w = χ^{w + c m} (χ^m)^{-c}` lies in `I'_σ k[S_τ]`, since `χ^m` is a unit of `k[S_τ]`.

## Not proved here

The geometric statements of Corollary 6.5.4 need infrastructure the repository lacks: the ideal sheaf on `X_Σ` glued from the ideals `I'_σ` (the toric variety is `Singularity.Fan.toricVariety` and the toric morphism of a subdivision is `Singularity.Fan.subdivisionMorphism`), Proposition 6.4.4(5) to (7) on `X_Σ` (the cone `τ_x` of a point and the log charts), Proposition 6.4.6(2) (the normalized blowup of a monomial ideal is the toric variety of its normal fan, which needs the normality of `k[S_σ]` and the charts of the normalized blowup; Weyl's theorem on duals of rational polyhedral cones is `Singularity.Toric.IsRationalPolyhedral.dual`) and log blowups (Definition 6.5.2). So part 3, the isomorphism `X' ≅ Bl^ν_{I'} X` of part 2 and the rest of part 1 are not formalized. Of part 1, the isomorphism of `f` over `U_σ` for `σ ∈ Σ ∩ Σ'` and `f^{-1}(T) = T` are in `Singularity/Link/ToricSubdivisionIso.lean`, and the properness and birationality of `f`, Theorem 6.4.5(2), are in `Singularity/Link/ToricProper.lean`.
-/

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

section Ideal

variable (k : Type u) [CommRing k]

/-- The ideal `I'_σ = ⊕ {k χ^m : m ∈ M, m ≥ h on σ}` of `k[S_σ]` (Corollary 6.5.4(2)). -/
noncomputable def supportIdeal (σ : PointedCone ℝ (Fin r → ℝ)) (h : (Fin r → ℝ) → ℝ) :
    Ideal (toricRing k σ) :=
  Ideal.span ((fun m : monoid σ => AddMonoidAlgebra.single m (1 : k)) ''
    {m | ∀ u ∈ σ, h u ≤ toReal (m : Fin r → ℤ) ⬝ᵥ u})

variable {k}

theorem single_mem_supportIdeal {σ : PointedCone ℝ (Fin r → ℝ)} {h : (Fin r → ℝ) → ℝ}
    {m : monoid σ} (hm : ∀ u ∈ σ, h u ≤ toReal (m : Fin r → ℤ) ⬝ᵥ u) (c : k) :
    AddMonoidAlgebra.single m c ∈ supportIdeal k σ h := by
  have e : AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m (1 : k) := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hm, rfl⟩)

/-- `f ∈ I'_σ` exactly when every exponent `m` of `f` has `m ≥ h` on `σ`. -/
theorem mem_supportIdeal_iff {σ : PointedCone ℝ (Fin r → ℝ)} {h : (Fin r → ℝ) → ℝ}
    {f : toricRing k σ} :
    f ∈ supportIdeal k σ h ↔ ∀ m ∈ f.coeff.support, ∀ u ∈ σ, h u ≤ toReal (m : Fin r → ℤ) ⬝ᵥ u := by
  classical
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      intro m' hm'
      rw [AddMonoidAlgebra.coeff_single] at hm'
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm')]
      exact hm
    | zero => intro m hm; simp at hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [AddMonoidAlgebra.coeff_add] at hm
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with h' | h'
      exacts [hx m h', hy m h']
    | smul a x _ hx =>
      intro m hm u hu
      rw [smul_eq_mul] at hm
      obtain ⟨y, -, z, hz, rfl⟩ :=
        Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a x hm)
      rw [AddSubmonoid.coe_add, toReal_add, add_dotProduct]
      linarith [y.2 u hu, hx z hz u hu]
  · rw [← AddMonoidAlgebra.sum_coeff_single f]
    exact Ideal.sum_mem _ fun m hm => single_mem_supportIdeal (hf m hm) _

/-- If `h ≤ 0` on `σ`, then `I'_σ` is the unit ideal. -/
theorem supportIdeal_eq_top {σ : PointedCone ℝ (Fin r → ℝ)} {h : (Fin r → ℝ) → ℝ}
    (hh : ∀ u ∈ σ, h u ≤ 0) : supportIdeal k σ h = ⊤ := by
  rw [Ideal.eq_top_iff_one, AddMonoidAlgebra.one_def]
  exact single_mem_supportIdeal (fun u hu => by
    rw [ZeroMemClass.coe_zero, toReal_zero, zero_dotProduct]
    exact hh u hu) 1

/-- `I'_σ` is finitely generated for `k` Noetherian, since then `k[S_σ]` is Noetherian. -/
theorem supportIdeal_fg [IsNoetherianRing k] {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (h : (Fin r → ℝ) → ℝ) : (supportIdeal k σ h).FG := by
  have := isNoetherianRing_toricRing (k := k) hσ
  exact IsNoetherian.noetherian _

end Ideal

section Glue

/-- `h` is piecewise linear on `σ` with integral slopes: finitely many cones `⟨s⟩ ⊆ σ` cover `σ`, and on each of them `h` is a linear form `a ∈ M`. -/
def IsPiecewiseLinear (σ : PointedCone ℝ (Fin r → ℝ)) (h : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ P : Finset (Finset (Fin r → ℤ) × (Fin r → ℤ)),
    (∀ p ∈ P, cone p.1 ≤ σ ∧ ∀ u ∈ cone p.1, h u = toReal p.2 ⬝ᵥ u) ∧
      ∀ u ∈ σ, ∃ p ∈ P, u ∈ cone p.1

/-- Let `h` be piecewise linear on `σ` with integral slopes, and `τ = σ ∩ m^⊥` with `m ∈ S_σ`. If `w ≥ h` on `τ`, then `w + c m ≥ h` on `σ` for some `c ∈ ℕ`. -/
theorem exists_add_nsmul_ge {σ τ : PointedCone ℝ (Fin r → ℝ)} {h : (Fin r → ℝ) → ℝ}
    (hh : IsPiecewiseLinear σ h) {m : Fin r → ℤ} (hm : m ∈ monoid σ)
    (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ toReal m ⬝ᵥ u = 0) {w : Fin r → ℤ}
    (hw : ∀ u ∈ τ, h u ≤ toReal w ⬝ᵥ u) :
    ∃ c : ℕ, ∀ u ∈ σ, h u ≤ toReal (w + c • m) ⬝ᵥ u := by
  obtain ⟨P, hP, hcov⟩ := hh
  refine ⟨∑ p ∈ P, ∑ g ∈ p.1, ((w - p.2) ⬝ᵥ g).natAbs, fun u hu => ?_⟩
  set c := ∑ p ∈ P, ∑ g ∈ p.1, ((w - p.2) ⬝ᵥ g).natAbs
  obtain ⟨p, hp, hup⟩ := hcov u hu
  have hmem : w + c • m - p.2 ∈ monoid (cone p.1) := mem_monoid_cone_iff.2 fun g hg => by
    have hgσ : toReal g ∈ σ := (hP p hp).1 (toReal_mem_cone hg)
    have hmg : 0 ≤ m ⬝ᵥ g := by exact_mod_cast (toReal_dotProduct m g ▸ hm _ hgσ)
    have e : (w + c • m - p.2) ⬝ᵥ g = (w - p.2) ⬝ᵥ g + (c : ℤ) * (m ⬝ᵥ g) := by
      rw [sub_dotProduct, add_dotProduct, sub_dotProduct, smul_dotProduct, nsmul_eq_mul]
      ring
    rw [e]
    rcases hmg.eq_or_lt with h0 | hpos
    · have hgτ : toReal g ∈ τ := (hτ _).2 ⟨hgσ, by rw [toReal_dotProduct, ← h0, Int.cast_zero]⟩
      have hle := hw _ hgτ
      rw [(hP p hp).2 _ (toReal_mem_cone hg), toReal_dotProduct, toReal_dotProduct] at hle
      have hle' : p.2 ⬝ᵥ g ≤ w ⬝ᵥ g := by exact_mod_cast hle
      rw [← h0, mul_zero, add_zero, sub_dotProduct]
      omega
    · have hN : (((w - p.2) ⬝ᵥ g).natAbs : ℤ) ≤ c := by
        have h1 : ((w - p.2) ⬝ᵥ g).natAbs ≤ ∑ g' ∈ p.1, ((w - p.2) ⬝ᵥ g').natAbs :=
          Finset.single_le_sum (f := fun g' => ((w - p.2) ⬝ᵥ g').natAbs)
            (fun _ _ => Nat.zero_le _) hg
        have h2 : ∑ g' ∈ p.1, ((w - p.2) ⬝ᵥ g').natAbs ≤ c :=
          Finset.single_le_sum (f := fun p' : Finset (Fin r → ℤ) × (Fin r → ℤ) =>
            ∑ g' ∈ p'.1, ((w - p'.2) ⬝ᵥ g').natAbs) (fun _ _ => Nat.zero_le _) hp
        exact_mod_cast h1.trans h2
      have habs : -((w - p.2) ⬝ᵥ g) ≤ (((w - p.2) ⬝ᵥ g).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs _
      have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
      nlinarith
  have h1 := hmem u hup
  rw [toReal_sub', sub_dotProduct, ← (hP p hp).2 u hup] at h1
  linarith

variable {k : Type u} [CommRing k]

/-- **Corollary 6.5.4(2)**, the gluing of the ideals: if `h ≥ 0` is piecewise linear with integral slopes on `σ` and `τ = σ ∩ m^⊥` with `m ∈ S_σ`, then `I'_σ k[S_τ] = I'_τ`. Since `U_τ = D(χ^m) ⊆ U_σ`, the ideals `I'_σ` glue to a coherent ideal. -/
theorem map_faceHom_supportIdeal {σ τ : PointedCone ℝ (Fin r → ℝ)} {h : (Fin r → ℝ) → ℝ}
    (hh : IsPiecewiseLinear σ h) (h0 : ∀ u ∈ σ, 0 ≤ h u) (hτ : IsLatticeFace τ σ) :
    (supportIdeal k σ h).map (faceHom k hτ.le) = supportIdeal k τ h := by
  obtain ⟨m, hm, hτm⟩ := id hτ
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, faceHom_single]
    exact single_mem_supportIdeal (k := k) (σ := τ) (fun u hu => hx u (hτ.le hu)) 1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := exists_add_nsmul_ge hh hm hτm hx
    have hxσ : (x : Fin r → ℤ) + c • m ∈ monoid σ := fun u hu => (h0 u hu).trans (hc u hu)
    have hmτ : m ∈ monoid τ := monoid_anti hτ.le hm
    have hnegτ : -m ∈ monoid τ := fun u hu => by
      have hu0 := ((hτm u).1 hu).2
      change 0 ≤ toReal (-m) ⬝ᵥ u
      rw [show toReal (-m) = -toReal m from funext fun i => by simp [toReal], neg_dotProduct, hu0,
        neg_zero]
    have hunit := isUnit_single (k := k) ⟨m, hmτ⟩ hnegτ
    have e : faceHom k hτ.le (AddMonoidAlgebra.single ⟨_, hxσ⟩ (1 : k)) =
        AddMonoidAlgebra.single x (1 : k) * AddMonoidAlgebra.single ⟨m, hmτ⟩ (1 : k) ^ c := by
      rw [faceHom_single, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
        mul_one]
      congr 1
    have hmem := Ideal.mem_map_of_mem (faceHom k hτ.le)
      (single_mem_supportIdeal (k := k) (m := ⟨_, hxσ⟩) hc 1)
    rw [e] at hmem
    exact (Ideal.mul_unit_mem_iff_mem _ (hunit.pow c)).1 hmem

end Glue

section Subdivision

variable {F F' : Set (PointedCone ℝ (Fin r → ℝ))} {φ : (Fin r → ℝ) → ℝ}

/-- Theorem 6.4.5(2), first sentence: if `F'` subdivides `F`, every cone `σ ∈ F` is the union of the cones of `F'` contained in it. A point `u ∈ σ` lies in some `κ ∈ F'`, and `κ ⊆ σ₂` for some `σ₂ ∈ F`; then `κ ∩ σ` is a face of `κ`, so a cone of `F'` inside `σ` containing `u`. -/
theorem exists_mem_le_of_subdivides (hF : IsFan F) (hF' : IsFan F') (hsub : Subdivides F' F)
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) {u : Fin r → ℝ} (hu : u ∈ σ) :
    ∃ σ' ∈ F', σ' ≤ σ ∧ u ∈ σ' := by
  have hu' : u ∈ support F := Set.mem_biUnion hσ hu
  rw [← hsub.2] at hu'
  obtain ⟨κ, hκ, huκ⟩ := Set.mem_iUnion₂.1 hu'
  obtain ⟨σ₂, hσ₂, hκσ₂⟩ := hsub.1 κ hκ
  exact ⟨κ ⊓ σ, hF'.2.2.1 κ hκ _ (isFace_inf_of_le hF hσ hσ₂ hκσ₂), inf_le_right,
    Submodule.mem_inf.2 ⟨huκ, hu⟩⟩

/-- **Corollary 6.5.4(2)**, the choice of `d`: for a support function `φ` of `F'` over `F` there is `d ≥ 1` such that each pair `σ' ⊆ σ`, `σ ∈ F`, `σ' ∈ F'`, has an integral form `a = d m_{σ, σ'}` with `a ≥ dφ` on `σ` and equality exactly on `σ'`. -/
theorem exists_supportForm (hF : IsFan F) (hF' : IsFan F') (hφ : IsSupportFunction F' F φ) :
    ∃ d : ℕ, 0 < d ∧ ∀ σ ∈ F, ∀ σ' ∈ F', σ' ≤ σ → ∃ a : Fin r → ℤ, ∀ u ∈ σ,
      d * φ u ≤ toReal a ⬝ᵥ u ∧ (toReal a ⬝ᵥ u = d * φ u ↔ u ∈ σ') := by
  classical
  have H : ∀ p : PointedCone ℝ (Fin r → ℝ) × PointedCone ℝ (Fin r → ℝ), p.1 ∈ F → p.2 ∈ F' →
      p.2 ≤ p.1 → ∃ m : Fin r → ℚ, ∀ u ∈ p.1, φ u ≤ (fun i => (m i : ℝ)) ⬝ᵥ u ∧
        ((fun i => (m i : ℝ)) ⬝ᵥ u = φ u ↔ u ∈ p.2) :=
    fun p h₁ h₂ h₃ => hφ.2 _ h₁ _ h₂ h₃
  choose! g hg using H
  obtain ⟨d, hd, z, hz⟩ := exists_intCast_eq_nat_mul ((hF.1.prod hF'.1).toFinset ×ˢ Finset.univ)
    fun q : (PointedCone ℝ (Fin r → ℝ) × PointedCone ℝ (Fin r → ℝ)) × Fin r => g q.1 q.2
  refine ⟨d, hd, fun σ hσ σ' hσ' hle => ⟨fun i => z ((σ, σ'), i), fun u hu => ?_⟩⟩
  have hdot : toReal (fun i => z ((σ, σ'), i)) ⬝ᵥ u =
      d * ((fun i => (g (σ, σ') i : ℝ)) ⬝ᵥ u) := by
    simp only [dotProduct, toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzi := hz ((σ, σ'), i)
      (Finset.mem_product.2 ⟨Set.Finite.mem_toFinset _ |>.2 ⟨hσ, hσ'⟩, Finset.mem_univ _⟩)
    have hzi' : (z ((σ, σ'), i) : ℝ) = d * (g (σ, σ') i : ℝ) := by exact_mod_cast hzi
    rw [hzi', mul_assoc]
  obtain ⟨h₁, h₂⟩ := hg (σ, σ') hσ hσ' hle u hu
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [hdot, mul_right_inj' hd'.ne', h₂]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hd'.le, Iff.rfl⟩

variable (k : Type u) [CommRing k]

/-- **Corollary 6.5.4(2)**, the ideal `I'`. Let `F'` be a fan subdividing the fan `F`, with a support function `φ`. There is `d ≥ 1` such that for every `σ ∈ F` the ideal `I'_σ = ⊕ {k χ^m : m ∈ M, m ≥ dφ on σ}` of `k[S_σ]`:
1. contains, for each cone `σ' ⊆ σ` of `F'`, a character `χ^a` with `a = dφ` on `σ` exactly on `σ'`;
2. has order function `dφ`: every exponent of `I'_σ` is `≥ dφ` on `σ` (`mem_supportIdeal_iff`), and for each `u ∈ σ` some `χ^a ∈ I'_σ` has `a(u) = dφ(u)`;
3. glues: `I'_σ k[S_τ] = I'_τ` for a face `τ = σ ∩ m^⊥`, `m ∈ S_σ`;
4. is the unit ideal if `φ = 0` on `σ`. -/
theorem exists_supportIdeal (hF : IsFan F) (hF' : IsFan F') (hsub : Subdivides F' F)
    (hφ : IsSupportFunction F' F φ) :
    ∃ d : ℕ, 0 < d ∧ ∀ σ ∈ F,
      (∀ σ' ∈ F', σ' ≤ σ → ∃ a : monoid σ,
        AddMonoidAlgebra.single a (1 : k) ∈ supportIdeal k σ (fun u => d * φ u) ∧
          ∀ u ∈ σ, (toReal (a : Fin r → ℤ) ⬝ᵥ u = d * φ u ↔ u ∈ σ')) ∧
      (∀ u ∈ σ, ∃ a : monoid σ,
        AddMonoidAlgebra.single a (1 : k) ∈ supportIdeal k σ (fun u => d * φ u) ∧
          toReal (a : Fin r → ℤ) ⬝ᵥ u = d * φ u) ∧
      (∀ τ (hτ : IsLatticeFace τ σ), (supportIdeal k σ (fun u => d * φ u)).map (faceHom k hτ.le) =
        supportIdeal k τ (fun u => d * φ u)) ∧
      ((∀ u ∈ σ, φ u = 0) → supportIdeal k σ (fun u => d * φ u) = ⊤) := by
  classical
  obtain ⟨d, hd, ha⟩ := exists_supportForm hF hF' hφ
  refine ⟨d, hd, fun σ hσ => ?_⟩
  have h0 : ∀ u ∈ σ, 0 ≤ (d : ℝ) * φ u := fun u hu =>
    mul_nonneg (Nat.cast_nonneg d) (hφ.1 u (Set.mem_biUnion hσ hu))
  have hchar : ∀ σ' ∈ F', σ' ≤ σ → ∃ a : monoid σ,
      AddMonoidAlgebra.single a (1 : k) ∈ supportIdeal k σ (fun u => d * φ u) ∧
        ∀ u ∈ σ, (toReal (a : Fin r → ℤ) ⬝ᵥ u = d * φ u ↔ u ∈ σ') := fun σ' hσ' hle => by
    obtain ⟨a, ha⟩ := ha σ hσ σ' hσ' hle
    exact ⟨⟨a, fun u hu => (h0 u hu).trans (ha u hu).1⟩,
      single_mem_supportIdeal (fun u hu => (ha u hu).1) 1, fun u hu => (ha u hu).2⟩
  refine ⟨hchar, fun u hu => ?_, fun τ hτ => map_faceHom_supportIdeal ?_ h0 hτ,
    fun hφ0 => supportIdeal_eq_top fun u hu => by rw [hφ0 u hu, mul_zero]⟩
  · obtain ⟨σ', hσ', hle, huσ'⟩ := exists_mem_le_of_subdivides hF hF' hsub hσ hu
    obtain ⟨a, haI, haσ'⟩ := hchar σ' hσ' hle
    exact ⟨a, haI, (haσ' u hu).2 huσ'⟩
  · have H : ∀ σ' ∈ F', σ' ≤ σ → ∃ q : Finset (Fin r → ℤ) × (Fin r → ℤ), σ' = cone q.1 ∧
        ∀ u ∈ σ', (d : ℝ) * φ u = toReal q.2 ⬝ᵥ u := fun σ' hσ' hle => by
      obtain ⟨s, hs⟩ := (hF'.2.1 σ' hσ').1
      obtain ⟨a, ha⟩ := ha σ hσ σ' hσ' hle
      exact ⟨(s, a), hs, fun u hu => ((ha u (hle hu)).2.2 hu).symm⟩
    choose! Q hQ using H
    refine ⟨(hF'.1.toFinset.filter (· ≤ σ)).image Q, fun p hp => ?_, fun u hu => ?_⟩
    · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hσ'F, hle⟩ := Finset.mem_filter.1 hσ'
      have hσ'F := (Set.Finite.mem_toFinset _).1 hσ'F
      obtain ⟨e, hlin⟩ := hQ σ' hσ'F hle
      exact ⟨e ▸ hle, fun u hu => hlin u (e ▸ hu)⟩
    · obtain ⟨σ', hσ', hle, huσ'⟩ := exists_mem_le_of_subdivides hF hF' hsub hσ hu
      refine ⟨Q σ', Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 hσ', hle⟩), ?_⟩
      rw [← (hQ σ' hσ' hle).1]
      exact huσ'

/-- **Corollary 6.5.4(3)**, the unit ideals: for the star subdivision of a fan `F` at `v`, with the support function `φ_v` (`starSubdivisionProjective`), the ideal `I'_σ` of `dφ_v` is the unit ideal on every cone `σ ∈ F` not containing `v`, since `φ_v = 0` there. -/
theorem supportIdeal_starHeight_eq_top (hF : IsFan F) {σ : PointedCone ℝ (Fin r → ℝ)}
    (hσ : σ ∈ F) {v : Fin r → ℤ} (hv : toReal v ∉ σ) (d : ℕ) :
    supportIdeal k σ (fun u => d * starHeight F (toReal v) u) = ⊤ :=
  supportIdeal_eq_top fun u hu => by rw [starHeight_eq_zero hF hσ hv hu, mul_zero]

end Subdivision

end Toric

end Singularity
