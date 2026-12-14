/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularLocus
import Singularity.Algebra.T6DimensionFormula
import Singularity.Scheme.ToricOrbitIdeal
import Singularity.Scheme.ToricRegular

/-!
# Proposition 6.4.4(6): a regular point of the orbit of `τ` makes `τ` regular

Proposition 6.4.4(6) of Volume 10 of the handbook. Let `τ` be a cone (`Singularity.Toric.IsToricCone`) and `k` a field, and let `I_τ = I_{τ,τ} ⊆ k[S_τ]` be the ideal of the orbit `O(τ)` (`Singularity.Toric.orbitIdeal`). If `k[S_τ]` is regular at a prime `𝔭 ⊇ I_τ`, then `τ` is regular (`Singularity.Toric.isRegular_of_isRegularLocalRing_of_orbitIdeal_le`). On the toric variety this says that a regular point `x` lies in the chart of its smallest cone `τ_x`, and `τ_x` is regular.

## The proof

The book splits `S_τ = Q ⊕ L`, descends regularity along the flat map `k[Q]_{𝔪₀} → O_x` and counts with the fixed point argument. We work at the generic point `P = I_τ` of the orbit instead, which needs no splitting.

* `P` is prime, since `k[S_τ]/P ≅ k[L]` is a domain (`Singularity.Toric.isPrime_orbitIdeal`). As `P ⊆ 𝔭`, the localization theorem of Serre makes `k[S_τ]_P` regular (`Singularity.Algebra.regularLocus_stableUnderGeneralization`).
* Let `ev : k[S_τ] → K` be the map to the fraction field of `k[S_τ]/P`. It kills `χ^m` for `m ∉ L`. Let `F` be a finite set of irreducible elements of `S_τ` that are distinct modulo `L` (`Singularity.Toric.IsIrredSystem`). The function `D : S_τ → K^F` whose `h`-coordinate is `ev(χ^{m - h})` on `h + L` and `0` elsewhere satisfies `D(a + b) = ev(χ^a) D(b) + ev(χ^b) D(a)` (`Singularity.Toric.orbitDerivFun_add`). So it is a derivation of `k[S_τ]` at `ev` (`Singularity.Toric.monoidDeriv_mul_algHom`), and it maps `P` onto `K^F`, by `χ^h ↦ e_h`.
* A derivation at a point `ev : R → K` with kernel `P` that maps `P` onto `K^ι` shows that `P R_P` needs at least `|ι|` generators (`Singularity.Toric.card_le_spanFinrank_of_ringHom`). As `k[S_τ]_P` is regular, this number is `dim k[S_τ]_P = ht P`. So `|F| ≤ ht P`.
* With `n` the rank of `L`, `ht P + n = ht P + dim k[L] ≤ dim k[S_τ] = r` (`Singularity.Toric.height_orbitIdeal_add_le`). So `|F| + n ≤ r`, and the combinatorial half of the converse of part 4 (`Singularity.Toric.isRegular_of_forall_card_add_le`) shows that `τ` is regular.
-/

open scoped Matrix

open IsLocalRing

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

section Tangent

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι]

/-- A derivation at a point bounds the number of generators of the maximal ideal of the local ring at the point from below. Let `ev : R → K` be a map to a field with kernel the prime `p` of a domain `R`, and `δ : R → K^ι` an additive map with `δ(ab) = ev(a) δ(b) + ev(b) δ(a)`. If `δ(p)` contains the unit vectors, then `p R_p` needs at least `|ι|` generators. -/
theorem card_le_spanFinrank_of_ringHom (ev : R →+* K) (p : Ideal R) [p.IsPrime]
    (hp : ∀ f, f ∈ p ↔ ev f = 0) [IsNoetherianRing (Localization.AtPrime p)]
    (δ : R →+ (ι → K)) (hδ : ∀ a b, δ (a * b) = ev a • δ b + ev b • δ a)
    (hsurj : ∀ i, ∃ f ∈ p, δ f = Pi.single i 1) :
    Fintype.card ι ≤ (maximalIdeal (Localization.AtPrime p)).spanFinrank := by
  classical
  set P := Localization.AtPrime p
  obtain ⟨G, hGcard, hGspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal P))
  choose x hx using fun g : P => IsLocalization.surj p.primeCompl g
  set A : Finset R := G.image fun g => (x g).1
  have hGmem : ∀ g ∈ G, g ∈ maximalIdeal P := fun g hg => by
    rw [← hGspan]
    exact Submodule.subset_span hg
  have hAp : ∀ a ∈ A, a ∈ p := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff P p, ← hx g]
    exact Ideal.mul_mem_right _ _ (hGmem g hg)
  have hspan : maximalIdeal P = Ideal.map (algebraMap R P) (Ideal.span (A : Set R)) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [← hGspan]
      refine Submodule.span_le.2 fun g hg => ?_
      have hu := IsLocalization.map_units P (x g).2
      have hg' : g = algebraMap R P (x g).1 * ↑hu.unit⁻¹ := by
        rw [← hx g, mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [hg']
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span
        (Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))))
    · rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff P p a).2 (hAp a ha)
  set W := Submodule.span K ((A.image δ : Finset (ι → K)) : Set (ι → K))
  have hW : ∀ y ∈ Ideal.span (A : Set R), δ y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    | zero => rw [map_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact W.add_mem hy hz
    | smul c y hy' hy =>
      rw [smul_eq_mul, hδ, (hp y).1 ((Ideal.span_le.2 fun a ha => hAp a ha) hy'), zero_smul,
        add_zero]
      exact W.smul_mem _ hy
  have hsingle : ∀ i, Pi.single i 1 ∈ W := by
    intro i
    obtain ⟨f, hf, hfi⟩ := hsurj i
    have hf' : algebraMap R P f ∈ Ideal.map (algebraMap R P) (Ideal.span (A : Set R)) := by
      rw [← hspan]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff P p f).2 hf
    obtain ⟨⟨y, t⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl P).1 hf'
    have hft : f * t = y := IsLocalization.injective P p.primeCompl_le_nonZeroDivisors
      (by rw [map_mul]; exact hyt)
    have ht : ev t ≠ 0 := fun h => t.2 ((hp t).2 h)
    have h1 : δ (y : R) = ev t • δ f := by rw [← hft, hδ, (hp f).1 hf, zero_smul, zero_add]
    rw [← hfi, show δ f = (ev t)⁻¹ • δ y by rw [h1, smul_smul, inv_mul_cancel₀ ht, one_smul]]
    exact W.smul_mem _ (hW y y.2)
  have hWtop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact hsingle i
  calc Fintype.card ι = Module.finrank K (ι → K) := (Module.finrank_fintype_fun_eq_card K).symm
    _ = Module.finrank K W := by rw [hWtop, finrank_top]
    _ ≤ (A.image δ).card := finrank_span_finset_le_card _
    _ ≤ A.card := Finset.card_image_le
    _ ≤ G.card := Finset.card_image_le
    _ = _ := hGcard

end Tangent

section Derivation

variable {k G K : Type*} [Field k] [AddCommMonoid G] [Field K] [Algebra k K] {ι : Type*}

/-- If `D(a + b) = ev(χ^a) D(b) + ev(χ^b) D(a)` for a `k`-algebra map `ev : k[G] → K`, then `χ^g ↦ D(g)` is a derivation of `k[G]` at `ev`. -/
theorem monoidDeriv_mul_algHom (ev : AddMonoidAlgebra k G →ₐ[k] K) (D : G → ι → K)
    (hD : ∀ a b, D (a + b) = ev (AddMonoidAlgebra.single a 1) • D b +
      ev (AddMonoidAlgebra.single b 1) • D a)
    (x y : AddMonoidAlgebra k G) :
    monoidDeriv D (x * y) = ev x • monoidDeriv D y + ev y • monoidDeriv D x := by
  have hsingle : ∀ (a : G) (c : k),
      ev (AddMonoidAlgebra.single a c) = algebraMap k K c * ev (AddMonoidAlgebra.single a 1) :=
    fun a c => by
      rw [← Algebra.smul_def, ← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
  | single a c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', smul_add, add_smul]; abel
    | single b d =>
      rw [AddMonoidAlgebra.single_mul_single, monoidDeriv_single, monoidDeriv_single,
        monoidDeriv_single, hD, hsingle a c, hsingle b d]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Algebra.smul_def, map_mul]
      ring

end Derivation

section Orbit

variable {τ : PointedCone ℝ (Fin r → ℝ)}

theorem toReal_neg (m : Fin r → ℤ) : toReal (-m) = -toReal m := by
  funext i
  simp [toReal]

/-- An element of `S_τ` lies in `L` exactly when it vanishes on `τ`. -/
theorem mem_unitLattice_iff_perp {m : Fin r → ℤ} (hm : m ∈ monoid τ) :
    m ∈ unitLattice τ ↔ ∀ u ∈ τ, toReal m ⬝ᵥ u = 0 := by
  refine ⟨fun h u hu => le_antisymm ?_ (hm u hu), fun h => ⟨hm, fun u hu => ?_⟩⟩
  · have h2 : 0 ≤ toReal (-m) ⬝ᵥ u := h.2 u hu
    rw [toReal_neg, neg_dotProduct] at h2
    linarith
  · rw [toReal_neg, neg_dotProduct, h u hu, neg_zero]

variable (k : Type u) [Field k]

/-- For `m ∈ S_τ \ L`, the character `χ^m` lies in the ideal `I_τ` of the orbit. -/
theorem single_mem_orbitIdeal_of_notMem {m : monoid τ} (hm : (m : Fin r → ℤ) ∉ unitLattice τ)
    (c : k) : AddMonoidAlgebra.single m c ∈ orbitIdeal k τ τ := by
  refine single_mem_orbitIdeal ?_ c
  by_contra h
  push Not at h
  exact hm ((mem_unitLattice_iff_perp m.2).2 h)

/-- The ideal `I_{τ,σ}` is prime for `τ ⊆ σ`, since `k[S_σ]/I_{τ,σ} ≅ k[S_σ ∩ τ^⊥]` is a domain. -/
theorem isPrime_orbitIdeal {σ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    (orbitIdeal k σ τ).IsPrime := by
  have : IsDomain (AddMonoidAlgebra k (perpMonoid σ τ)) := by
    have : UniqueSums (perpMonoid σ τ) := UniqueSums.of_injective_addHom
      (perpMonoid σ τ).subtype.toAddHom (fun _ _ h => Subtype.ext h) inferInstance
    exact NoZeroDivisors.to_isDomain _
  rw [← ker_orbitHom h]
  exact RingHom.ker_isPrime _

/-- The cone `{0}` of `ℝ^n`. Its monoid is all of `ℤ^n`, and its toric ring is the ring of Laurent polynomials in `n` variables. -/
theorem isToricCone_cone_empty (n : ℕ) : IsToricCone (cone (∅ : Finset (Fin n → ℤ))) := by
  have h0 : cone (∅ : Finset (Fin n → ℤ)) = ⊥ := by
    change Submodule.span _ _ = ⊥
    simp
  refine ⟨⟨∅, rfl⟩, fun u hu _ => ?_⟩
  rw [h0] at hu
  exact (Submodule.mem_bot _).1 hu

theorem mem_monoid_cone_empty {n : ℕ} (m : Fin n → ℤ) : m ∈ monoid (cone (∅ : Finset (Fin n → ℤ))) := by
  have h0 : cone (∅ : Finset (Fin n → ℤ)) = ⊥ := by
    change Submodule.span _ _ = ⊥
    simp
  intro u hu
  rw [h0] at hu
  rw [(Submodule.mem_bot _).1 hu, dotProduct_zero]

variable {k}

/-- With `n` the rank of `L`, `ht I_τ + n ≤ r`: the quotient `k[S_τ]/I_τ ≅ k[L]` has dimension `n`, and `k[S_τ]` has dimension `r`. -/
theorem height_orbitIdeal_add_le (hτ : IsToricCone τ) {n : ℕ}
    (l : Module.Basis (Fin n) ℤ (unitLattice τ).toIntSubmodule) [(orbitIdeal k τ τ).IsPrime] :
    ((orbitIdeal k τ τ).height : WithBot ℕ∞) + n ≤ r := by
  -- `S_τ ∩ τ^⊥ = L ≅ ℤ^n`, the monoid of the cone `{0}` of `ℝ^n`
  let e₁ : perpMonoid τ τ ≃+ (unitLattice τ).toIntSubmodule :=
    { toFun := fun m => ⟨m, (mem_unitLattice_iff_perp m.2.1).2 m.2.2⟩
      invFun := fun m => ⟨m, (mem_toIntSubmodule_unitLattice.1 m.2).1,
        (mem_unitLattice_iff_perp (mem_toIntSubmodule_unitLattice.1 m.2).1).1
          (mem_toIntSubmodule_unitLattice.1 m.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e₂ : (Fin n → ℤ) ≃+ monoid (cone (∅ : Finset (Fin n → ℤ))) :=
    { toFun := fun m => ⟨m, mem_monoid_cone_empty m⟩
      invFun := fun m => m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : perpMonoid τ τ ≃+ monoid (cone (∅ : Finset (Fin n → ℤ))) :=
    (e₁.trans l.equivFun.toAddEquiv).trans e₂
  have hdim : ringKrullDim (toricRing k τ ⧸ orbitIdeal k τ τ) = n := by
    rw [ringKrullDim_eq_of_ringEquiv (orbitQuotientEquiv k le_rfl).toRingEquiv,
      ringKrullDim_eq_of_ringEquiv (AddMonoidAlgebra.mapDomainRingEquiv k e),
      ringKrullDim_toricRing k (isToricCone_cone_empty n)]
  have h := Singularity.Algebra.height_add_ringKrullDim_quotient_le (orbitIdeal k τ τ)
  rw [hdim, ringKrullDim_toricRing k hτ] at h
  exact h

variable (k) {K : Type*} [Field K] [Algebra k K]

open Classical in
/-- The value `ev(χ^m)` of a point `ev` of `U_τ` at `m ∈ S_τ`, and `0` for `m ∉ S_τ`. -/
noncomputable def orbitChar (ev : toricRing k τ →ₐ[k] K) (m : Fin r → ℤ) : K :=
  if hm : m ∈ monoid τ then ev (AddMonoidAlgebra.single ⟨m, hm⟩ 1) else 0

variable {k}

theorem orbitChar_of_mem (ev : toricRing k τ →ₐ[k] K) {m : Fin r → ℤ} (hm : m ∈ monoid τ) :
    orbitChar k ev m = ev (AddMonoidAlgebra.single ⟨m, hm⟩ 1) :=
  by simp [orbitChar, hm]

theorem orbitChar_add (ev : toricRing k τ →ₐ[k] K) {a b : Fin r → ℤ} (ha : a ∈ monoid τ)
    (hb : b ∈ monoid τ) : orbitChar k ev (a + b) = orbitChar k ev a * orbitChar k ev b := by
  rw [orbitChar_of_mem ev (add_mem ha hb), orbitChar_of_mem ev ha, orbitChar_of_mem ev hb,
    ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

theorem orbitChar_zero (ev : toricRing k τ →ₐ[k] K) : orbitChar k ev 0 = 1 := by
  rw [orbitChar_of_mem ev (zero_mem _), ← map_one ev, AddMonoidAlgebra.one_def]
  rfl

/-- A point `ev` of the orbit closure `V(I_τ)` kills `χ^m` for `m ∈ S_τ \ L`. -/
theorem orbitChar_eq_zero (ev : toricRing k τ →ₐ[k] K) (hev : ∀ f ∈ orbitIdeal k τ τ, ev f = 0)
    {m : Fin r → ℤ} (hm : m ∈ monoid τ) (hL : m ∉ unitLattice τ) : orbitChar k ev m = 0 := by
  rw [orbitChar_of_mem ev hm]
  exact hev _ (single_mem_orbitIdeal_of_notMem k (m := ⟨m, hm⟩) hL 1)

variable (k) in
open Classical in
/-- The derivation at a point `ev` of `V(I_τ)`. Its coordinate `h ∈ F` is `ev(χ^{m - h})` on `h + L` and `0` elsewhere. -/
noncomputable def orbitDerivFun (ev : toricRing k τ →ₐ[k] K) (F : Finset (Fin r → ℤ))
    (m : monoid τ) : F → K :=
  fun h => if (m : Fin r → ℤ) - h ∈ unitLattice τ then orbitChar k ev ((m : Fin r → ℤ) - h)
    else 0

theorem orbitDerivFun_add (ev : toricRing k τ →ₐ[k] K) (hev : ∀ f ∈ orbitIdeal k τ τ, ev f = 0)
    {F : Finset (Fin r → ℤ)} (hF : IsIrredSystem τ F) (a b : monoid τ) :
    orbitDerivFun k ev F (a + b) =
      ev (AddMonoidAlgebra.single a 1) • orbitDerivFun k ev F b +
        ev (AddMonoidAlgebra.single b 1) • orbitDerivFun k ev F a := by
  classical
  have ea : ev (AddMonoidAlgebra.single a 1) = orbitChar k ev a := (orbitChar_of_mem ev a.2).symm
  have eb : ev (AddMonoidAlgebra.single b 1) = orbitChar k ev b := (orbitChar_of_mem ev b.2).symm
  funext i
  obtain ⟨h, hh⟩ := i
  obtain ⟨-, hhL, hirr⟩ := hF.1 h hh
  simp only [orbitDerivFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoid.coe_add, ea, eb]
  by_cases hs : (a : Fin r → ℤ) + b - h ∈ unitLattice τ
  · have hsplit : (a : Fin r → ℤ) + (b - (a + b - h)) = h := by abel
    have hbS : (b : Fin r → ℤ) - (a + b - h) ∈ monoid τ := by
      rw [sub_eq_add_neg]; exact add_mem b.2 hs.2
    rcases hirr _ a.2 _ hbS hsplit with ha | hb
    · have hb : (b : Fin r → ℤ) ∉ unitLattice τ := fun hb => hhL (by
        rw [show h = (a : Fin r → ℤ) + b - (a + b - h) by abel]
        exact sub_mem (add_mem ha hb) hs)
      have hbh : (b : Fin r → ℤ) - h ∈ unitLattice τ := by
        rw [show (b : Fin r → ℤ) - h = (a + b - h) - a by abel]; exact sub_mem hs ha
      rw [if_pos hs, if_pos hbh, orbitChar_eq_zero ev hev b.2 hb, zero_mul, add_zero,
        ← orbitChar_add ev a.2 hbh.1, add_sub_assoc]
    · have hb' : (b : Fin r → ℤ) ∈ unitLattice τ := by
        rw [show (b : Fin r → ℤ) = (b - (a + b - h)) + (a + b - h) by abel]
        exact add_mem hb hs
      have ha : (a : Fin r → ℤ) ∉ unitLattice τ := fun ha => hhL (by
        rw [show h = (a : Fin r → ℤ) + b - (a + b - h) by abel]
        exact sub_mem (add_mem ha hb') hs)
      have hah : (a : Fin r → ℤ) - h ∈ unitLattice τ := by
        rw [show (a : Fin r → ℤ) - h = (a + b - h) - b by abel]; exact sub_mem hs hb'
      rw [if_pos hs, if_pos hah, orbitChar_eq_zero ev hev a.2 ha, zero_mul, zero_add,
        ← orbitChar_add ev b.2 hah.1, show (a : Fin r → ℤ) + b - h = b + (a - h) by abel]
  · have t1 : orbitChar k ev a * (if (b : Fin r → ℤ) - h ∈ unitLattice τ then
        orbitChar k ev ((b : Fin r → ℤ) - h) else 0) = 0 := by
      by_cases ha : (a : Fin r → ℤ) ∈ unitLattice τ
      · rw [if_neg (fun hbh => hs (by rw [add_sub_assoc]; exact add_mem ha hbh)), mul_zero]
      · rw [orbitChar_eq_zero ev hev a.2 ha, zero_mul]
    have t2 : orbitChar k ev b * (if (a : Fin r → ℤ) - h ∈ unitLattice τ then
        orbitChar k ev ((a : Fin r → ℤ) - h) else 0) = 0 := by
      by_cases hb : (b : Fin r → ℤ) ∈ unitLattice τ
      · rw [if_neg (fun hah => hs (by
          rw [show (a : Fin r → ℤ) + b - h = b + (a - h) by abel]; exact add_mem hb hah)),
          mul_zero]
      · rw [orbitChar_eq_zero ev hev b.2 hb, zero_mul]
    rw [if_neg hs, t1, t2, add_zero]

/-- The derivation `orbitDerivFun` maps `I_τ` onto `K^F`, by `χ^h ↦ e_h`. -/
theorem exists_orbitDeriv_eq_single (ev : toricRing k τ →ₐ[k] K) {F : Finset (Fin r → ℤ)}
    (hF : IsIrredSystem τ F) (i : F) :
    ∃ f ∈ orbitIdeal k τ τ, monoidDeriv (orbitDerivFun k ev F) f = Pi.single i 1 := by
  classical
  obtain ⟨h, hh⟩ := i
  obtain ⟨hhS, hhL, -⟩ := hF.1 h hh
  refine ⟨AddMonoidAlgebra.single ⟨h, hhS⟩ 1, single_mem_orbitIdeal_of_notMem k hhL 1, ?_⟩
  rw [monoidDeriv_single, one_smul]
  funext i
  obtain ⟨h', hh'⟩ := i
  simp only [orbitDerivFun]
  by_cases he : h - h' ∈ unitLattice τ
  · have := hF.2 h hh h' hh' he
    subst this
    rw [if_pos he, sub_self, orbitChar_zero]
    simp
  · have hne : (⟨h', hh'⟩ : F) ≠ ⟨h, hh⟩ := fun e => he (by
      rw [Subtype.mk.injEq] at e
      rw [e, sub_self]
      exact zero_mem _)
    rw [if_neg he, Pi.single_apply, if_neg hne]

variable (k) in
/-- **The count at the generic point of the orbit.** Let `τ` be a cone such that `k[S_τ]` is regular at the prime `I_τ`. If `F` is a finite set of irreducible elements of `S_τ` distinct modulo `L`, and `L` has a basis of `n` elements, then `|F| + n ≤ r`. -/
theorem card_add_le_of_orbitIdeal (hτ : IsToricCone τ) [(orbitIdeal k τ τ).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (orbitIdeal k τ τ))] {n : ℕ}
    (l : Module.Basis (Fin n) ℤ (unitLattice τ).toIntSubmodule) {F : Finset (Fin r → ℤ)}
    (hF : IsIrredSystem τ F) : F.card + n ≤ r := by
  classical
  set P := orbitIdeal k τ τ
  let ev : toricRing k τ →ₐ[k] FractionRing (toricRing k τ ⧸ P) :=
    (IsScalarTower.toAlgHom k (toricRing k τ ⧸ P) (FractionRing (toricRing k τ ⧸ P))).comp
      (Ideal.Quotient.mkₐ k P)
  have hp : ∀ f, f ∈ P ↔ ev f = 0 := fun f => by
    change f ∈ P ↔ algebraMap (toricRing k τ ⧸ P) (FractionRing (toricRing k τ ⧸ P))
      (Ideal.Quotient.mk P f) = 0
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := card_le_spanFinrank_of_ringHom ev.toRingHom P hp
    (monoidDeriv (orbitDerivFun k ev F)).toAddMonoidHom
    (monoidDeriv_mul_algHom ev _ (orbitDerivFun_add ev (fun f hf => (hp f).1 hf) hF))
    (exists_orbitDeriv_eq_single ev hF)
  have h2 : ((maximalIdeal (Localization.AtPrime P)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime P) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h3 := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
  rw [Fintype.card_coe] at h1
  have h4 : ((F.card : ℕ) : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) := by
    rw [← h3, ← h2]
    exact_mod_cast h1
  have key : ((F.card + n : ℕ) : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) := by
    refine le_trans ?_ (height_orbitIdeal_add_le (k := k) hτ l)
    push_cast
    gcongr
  exact_mod_cast key

variable (k)

/-- **Proposition 6.4.4(6)** at the generic point of the orbit: if `k[S_τ]` is regular at the prime `I_τ`, then `τ` is regular. -/
theorem isRegular_of_isRegularLocalRing_orbitIdeal (hτ : IsToricCone τ)
    [(orbitIdeal k τ τ).IsPrime] [IsRegularLocalRing (Localization.AtPrime (orbitIdeal k τ τ))] :
    IsRegular τ :=
  isRegular_of_forall_card_add_le hτ fun _ l _ hF => card_add_le_of_orbitIdeal k hτ l hF

/-- **Proposition 6.4.4(6)** over a field `k`: if `k[S_τ]` is regular at a prime `𝔭 ⊇ I_τ`, that is, at a point of the orbit closure `V(τ)`, then `τ` is regular. -/
theorem isRegular_of_isRegularLocalRing_of_orbitIdeal_le (hτ : IsToricCone τ)
    (p : Ideal (toricRing k τ)) [hp : p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)]
    (hle : orbitIdeal k τ τ ≤ p) : IsRegular τ := by
  have hP := isPrime_orbitIdeal k (le_refl τ)
  have := isNoetherianRing_toricRing (k := k) hτ.1
  have : IsRegularLocalRing (Localization.AtPrime (orbitIdeal k τ τ)) :=
    Singularity.Algebra.regularLocus_stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes ⟨orbitIdeal k τ τ, hP⟩ ⟨p, hp⟩).1 hle)
      (show IsRegularLocalRing (Localization.AtPrime p) from inferInstance)
  exact isRegular_of_isRegularLocalRing_orbitIdeal k hτ

end Orbit

end Toric

end Singularity
