/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.BranchDeltas
import Singularity.Surface.Embedded.GermMeasure
import Singularity.Scheme.CurveBadLocus
import Singularity.Scheme.PointBlowupRegular
import Singularity.Scheme.StalkFiniteType
import Singularity.Scheme.BlowupStratumGowardTransfer
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Logic.Hydra

/-!
# One step of the embedded resolution of curves

Handbook: Volume 4, Theorem 3.1.8, used in Volume 10, Appendix A.7.2(a).

Let `X` be a regular integral variety of dimension `2` over a field and `Z ⊊ X` a closed subset, with its reduced structure. At each point `x` the stalk `J_x` of `Z` has two invariants (`germPair`): the multiset of the positive delta invariants of its branches (`Singularity.Algebra.branchDeltas`) and the invariant `μ` of Steps 3 and 4 (`Singularity.Algebra.germMeasure`). They are compared lexicographically, the multisets in the Dershowitz-Manna order (`GermPairLT`). The measure of `Z` (`sncMeasure`) is the multiset of the pairs at the points of the bad locus, the finitely many points at which `Z` is not snc.

Let `x` be a bad point and `ρ : W ⟶ X` the blowup of `X` at `x`. Then the measure of the preimage of `Z` comes from the measure of `Z` by replacing the pair at `x` by the pairs at the bad points of `W` over `x`, each of them smaller (`cutExpand_sncMeasure`). Away from `x` the blowup is an isomorphism, and the pairs do not change, since both invariants only depend on the local ring up to isomorphism. At a bad point `w` over `x`, the local ring of `W` is the local ring of a chart `R[𝔪/g]` at a maximal ideal over `𝔪` (`germPairLT_of_isLocalization`). If some branch of `J_x` is singular, then the multiset goes down (`Singularity.Algebra.exists_lt_of_mem_branchDeltas_map`). Otherwise every branch of `J_x` is regular, so `J_x` has a germ, the multiset stays empty, and `μ` goes down (`Singularity.Algebra.germMeasure_lt`).

So the measure goes down in the well-founded order `Relation.CutExpand GermPairLT`, and blowing up bad points ends.

## Main definitions

* `Singularity.Algebra.germPair`: the pair of invariants of a curve germ.
* `Singularity.Algebra.GermPairLT`: the lexicographic order on the pairs.
* `Singularity.sncMeasure`: the multiset of the pairs at the bad points.

## Main results

* `Singularity.Algebra.branchDeltas_map_ringEquiv`: the multiset of a curve germ only depends on the local ring up to isomorphism.
* `Singularity.Algebra.germPairLT_of_isLocalization`: the pair goes down at each closed point of the exceptional curve.
* `Singularity.cutExpand_sncMeasure`: the measure goes down under the blowup of a bad point.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Annals of Mathematics 107 (1978), 151 to 207.
* [CJS20] V. Cossart, U. Jannsen, S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, Springer, 2020, Theorem 0.3.
-/

universe u

open IsLocalRing Ideal

namespace Singularity.Algebra

/-! ### The delta invariant up to isomorphism -/

section Transport

variable {A A' : Type*} [CommRing A] [CommRing A'] (e : A ≃+* A')

/-- Let `e : A ≃ A'` be compatible with algebra maps to `K`. An element of `K` integral over `A` is integral over `A'`. -/
theorem isIntegral_of_ringEquiv {K : Type*} [CommRing K] [Algebra A K] [Algebra A' K]
    (h : ∀ a, algebraMap A K a = algebraMap A' K (e a)) {z : K} (hz : IsIntegral A z) :
    IsIntegral A' z := by
  obtain ⟨p, hp, hpz⟩ := hz
  have hc : (algebraMap A' K).comp (e : A →+* A') = algebraMap A K :=
    RingHom.ext fun a => (h a).symm
  exact ⟨p.map (e : A →+* A'), hp.map _, by rw [Polynomial.eval₂_map, hc]; exact hpz⟩

/-- Let `e : A ≃ A'` be compatible with algebra maps to `K`. Then the delta invariant of `A'` in `K` is at most that of `A`. The identity of `K` induces a map of the quotients that is semilinear along `e` and onto. -/
theorem branchDelta_le_of_ringEquiv {K : Type*} [CommRing K] [Algebra A K] [Algebra A' K]
    (h : ∀ a, algebraMap A K a = algebraMap A' K (e a)) :
    branchDelta A' K ≤ branchDelta A K := by
  have h' : ∀ a', algebraMap A' K a' = algebraMap A K (e.symm a') := fun a' => by
    rw [h, e.apply_symm_apply]
  let ι : integralClosure A K →ₛₗ[(e : A →+* A')] integralClosure A' K :=
    { toFun := fun z => ⟨z, isIntegral_of_ringEquiv e h z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a z => Subtype.ext (by
        change a • (z : K) = e a • (z : K)
        rw [Algebra.smul_def, Algebra.smul_def, h]) }
  let N := LinearMap.range (Algebra.linearMap A (integralClosure A K))
  let M := LinearMap.range (Algebra.linearMap A' (integralClosure A' K))
  let π := N.liftQ (M.mkQ.comp ι) (by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨e a, Subtype.ext (h a).symm⟩)
  refine length_le_length_of_forall_isUnit_smul π fun m => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective M m
  exact ⟨1, isUnit_one, Submodule.Quotient.mk ⟨z, isIntegral_of_ringEquiv e.symm h' z.2⟩,
    (one_smul _ _).symm⟩

include e in
/-- The delta invariant of a domain in its fraction field only depends on the domain up to isomorphism. -/
theorem branchDelta_fractionRing_ringEquiv [IsDomain A] [IsDomain A'] :
    branchDelta A' (FractionRing A') = branchDelta A (FractionRing A) := by
  let _ : Algebra A (FractionRing A') :=
    ((algebraMap A' (FractionRing A')).comp (e : A →+* A')).toAlgebra
  have h : ∀ a, algebraMap A (FractionRing A') a = algebraMap A' (FractionRing A') (e a) :=
    fun _ => rfl
  have : IsFractionRing A (FractionRing A') := IsFractionRing.of_ringEquiv_left e h
  rw [← branchDelta_eq_branchDelta_fractionRing A (FractionRing A')]
  refine le_antisymm (branchDelta_le_of_ringEquiv e h)
    (branchDelta_le_of_ringEquiv e.symm fun a' => ?_)
  rw [h, e.apply_symm_apply]

variable [IsLocalRing A] [IsLocalRing A']

/-- The branches of `I` correspond to the branches of its image under an isomorphism. -/
theorem branchPrimes_map_ringEquiv (I : Ideal A) :
    branchPrimes (I.map e) = Ideal.map e '' branchPrimes I := by
  ext P'
  constructor
  · rintro ⟨hP', hIP, hPm⟩
    have hP : (P'.map e.symm).map e = P' := by
      simpa using map_symm_map_ringEquiv e.symm P'
    refine ⟨P'.map e.symm, ⟨map_isPrime_of_equiv e.symm, ?_, fun h => hPm ?_⟩, hP⟩
    · rw [← map_symm_map_ringEquiv e I]
      exact map_mono hIP
    · rw [← hP, h, map_maximalIdeal_ringEquiv]
  · rintro ⟨P, ⟨hP, hIP, hPm⟩, rfl⟩
    refine ⟨map_isPrime_of_equiv e, map_mono hIP, fun h => hPm ?_⟩
    rw [← map_symm_map_ringEquiv e P, h, map_maximalIdeal_ringEquiv]

/-- The multiset of a curve germ only depends on the local ring up to isomorphism. -/
theorem branchDeltas_map_ringEquiv (I : Ideal A) : branchDeltas (I.map e) = branchDeltas I := by
  classical
  have hinj : Function.Injective (Ideal.map e : Ideal A → Ideal A') := fun P P' h => by
    rw [← map_symm_map_ringEquiv e P, h, map_symm_map_ringEquiv]
  unfold branchDeltas
  have hB := branchPrimes_map_ringEquiv e I
  split_ifs with h1 h2 h2
  · have himg : h1.toFinset = h2.toFinset.image (Ideal.map e) := by
      rw [← Set.Finite.toFinset_image _ h2 (hB ▸ h1)]
      exact Set.Finite.toFinset_inj.mpr hB
    rw [himg, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun P hP => ?_
    have hPb := (Set.Finite.mem_toFinset h2).mp (Finset.mem_val.mp hP)
    have := hPb.1
    have : (P.map e).IsPrime := map_isPrime_of_equiv e
    exact branchDelta_fractionRing_ringEquiv (quotientEquiv P (P.map e) e rfl)
  · rw [hB] at h1
    exact absurd (Set.Finite.of_finite_image h1 hinj.injOn) h2
  · rw [hB] at h1
    exact absurd (h2.image _) h1
  · rfl

end Transport

/-! ### The pair of invariants -/

/-- The pair of invariants of a curve germ `J` on a local ring `R`: the multiset of the positive delta invariants of its branches, and the invariant `μ`. -/
noncomputable def germPair (R : Type u) [CommRing R] [IsLocalRing R] (J : Ideal R) :
    Multiset ℕ∞ × ℕ∞ :=
  (branchDeltas J, germMeasure R J)

/-- The order on the pairs: lexicographic, with the Dershowitz-Manna order on the multisets. -/
def GermPairLT : Multiset ℕ∞ × ℕ∞ → Multiset ℕ∞ × ℕ∞ → Prop :=
  Prod.Lex Multiset.IsDershowitzMannaLT (· < ·)

theorem wellFounded_germPairLT : WellFounded GermPairLT :=
  WellFounded.prod_lex Multiset.wellFounded_isDershowitzMannaLT wellFounded_lt

/-- The pair of a curve germ only depends on the local ring up to isomorphism. -/
theorem germPair_map_ringEquiv {R T : Type u} [CommRing R] [IsLocalRing R] [CommRing T]
    [IsLocalRing T] (e : R ≃+* T) (J : Ideal R) : germPair T (J.map e) = germPair R J := by
  unfold germPair
  rw [branchDeltas_map_ringEquiv, germMeasure_map]

/-- In a local ring, if `𝔪` is a minimal prime of a radical ideal `J`, then `J = 𝔪`. -/
theorem eq_maximalIdeal_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsLocalRing R]
    {J : Ideal R} (hJ : J.IsRadical) (hm : maximalIdeal R ∈ J.minimalPrimes) :
    J = maximalIdeal R := by
  have hJtop : J ≠ ⊤ := fun h => (IsMaximal.isPrime' (maximalIdeal R)).ne_top
    (top_le_iff.mp (h ▸ hm.1.2))
  refine le_antisymm (le_maximalIdeal hJtop) ?_
  rw [← hJ.radical, radical_eq_sInf]
  exact le_sInf fun q hq => hm.2 ⟨hq.2, hq.1⟩ (le_maximalIdeal hq.2.ne_top)

/-- **The pair goes down at a point of the exceptional curve.** Let `R` be a regular local ring of dimension `2` essentially of finite type over a field, `g ∈ 𝔪`, `Q` a prime of the chart `R[𝔪/g]` over `𝔪` and `S` the local ring at `Q`, of dimension `2`. Let `J ≠ 0` be a radical ideal that is not snc. Then the pair of the total transform of `J` in `S` is less than the pair of `J`. If some branch of `J` is singular, the multiset goes down. Otherwise all branches of `J` are regular, `J` has a germ or is `𝔪`, the multiset stays empty and `μ` goes down. -/
theorem germPairLT_of_isLocalization (k : Type u) [Field k] {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R] {g : R}
    (Q : Ideal (blowupChart R g)) [Q.IsPrime] {S : Type u} [CommRing S] [IsLocalRing S]
    [Algebra (blowupChart R g) S] [IsLocalization.AtPrime S Q] (hd : ringKrullDim R = 2)
    (hg : g ∈ maximalIdeal R) (hQ : Q.comap (algebraMap R (blowupChart R g)) = maximalIdeal R)
    (hS : ringKrullDim S = 2) {J : Ideal R} (hJ : J.IsRadical) (hJ0 : J ≠ ⊥) (hJs : ¬IsSncAt J) :
    GermPairLT (germPair S (J.map ((algebraMap (blowupChart R g) S).comp
      (algebraMap R (blowupChart R g)))).radical) (germPair R J) := by
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨y, hm⟩ := exists_span_pair_of_notMem_sq hd hg (notMem_maximalIdeal_sq_of_comap Q hQ)
  have : Q.IsMaximal := isMaximal_of_ringKrullDim_eq_two Q hd hm hQ hS
  let _ : Algebra R S :=
    ((algebraMap (blowupChart R g) S).comp (algebraMap R (blowupChart R g))).toAlgebra
  have : IsScalarTower R (blowupChart R g) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgQ : algebraMap R (blowupChart R g) g ∈ Q := by
    rw [← Ideal.mem_comap, hQ]
    exact hg
  have hfin := finite_branchPrimes hd.le hJ0
  have hδ : ∀ P ∈ branchPrimes J, branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) ≠ ⊤ :=
    fun P hP => branchDelta_ne_top_of_mem_branchPrimes k hd hJ0 hP
  have hlt : ∀ z ∈ branchDeltas (J.map (algebraMap R S)), ∃ w ∈ branchDeltas J, z < w :=
    fun z hz => exists_lt_of_mem_branchDeltas_map Q hd hm hgQ hJ0 hδ hz
  unfold germPair
  rw [branchDeltas_radical]
  by_cases hB : branchDeltas J = 0
  · have hB' : branchDeltas (J.map (algebraMap R S)) = 0 :=
      Multiset.eq_zero_of_forall_notMem fun z hz => by
        obtain ⟨w, hw, -⟩ := hlt z hz
        rw [hB] at hw
        exact Multiset.notMem_zero _ hw
    change Prod.Lex _ _ (branchDeltas (J.map (algebraMap R S)), _) _
    rw [hB, hB']
    refine Prod.Lex.right _ (germMeasure_lt Q hd hg hQ hS hJs ?_)
    by_cases hJm : J = maximalIdeal R
    · exact Or.inl hJm
    refine Or.inr (germMeasure_ne_top hd hJ fun P hP => ?_)
    have := hP.1.1
    have hPm : P ≠ maximalIdeal R := fun h => hJm (eq_maximalIdeal_of_mem_minimalPrimes hJ (h ▸ hP))
    have hP0 : P ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ hP.1.2))
    exact exists_eq_span_of_branchDelta_eq_zero hd hPm hP0
      ((branchDeltas_eq_zero_iff hfin).mp hB P ⟨hP.1.1, hP.1.2, hPm⟩)
  · exact Prod.Lex.left _ _ ⟨0, _, _, by rwa [Multiset.empty_eq_zero], (zero_add _).symm,
      (zero_add _).symm, hlt⟩

end Singularity.Algebra

namespace Singularity

open AlgebraicGeometry CategoryTheory TopologicalSpace Singularity.Algebra

/-! ### Replacing one member of a multiset -/

/-- Let `ψ` send the members `b` of `B` with `p b` bijectively onto `A \ {a₀}`, preserving the weights, and let every other member of `B` weigh less than `a₀`. Then the weights of `B` come from the weights of `A` by replacing the weight of `a₀` by smaller ones. -/
theorem cutExpand_map_of_bijOn {α β γ : Type*} {r : γ → γ → Prop} {A : Finset α}
    {B : Finset β} {w : α → γ} {w' : β → γ} {a₀ : α} {p : β → Prop} {ψ : β → α}
    (ha₀ : a₀ ∈ A) (hoff : ∀ b ∈ B, p b → ψ b ∈ A ∧ ψ b ≠ a₀ ∧ w (ψ b) = w' b)
    (hinj : ∀ b ∈ B, ∀ b' ∈ B, p b → p b' → ψ b = ψ b' → b = b')
    (hsurj : ∀ a ∈ A, a ≠ a₀ → ∃ b ∈ B, p b ∧ ψ b = a)
    (hon : ∀ b ∈ B, ¬ p b → r (w' b) (w a₀)) :
    Relation.CutExpand r (B.val.map w') (A.val.map w) := by
  classical
  have hinj' : Set.InjOn ψ (B.filter p : Set β) := fun b hb b' hb' h => by
    rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
    exact hinj b hb.1 b' hb'.1 hb.2 hb'.2 h
  have himg : (B.filter p).image ψ = A.erase a₀ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨b, ⟨hb, hp⟩, rfl⟩
      exact ⟨(hoff b hb hp).2.1, (hoff b hb hp).1⟩
    · rintro ⟨hne, ha⟩
      obtain ⟨b, hb, hp, rfl⟩ := hsurj a ha hne
      exact ⟨b, ⟨hb, hp⟩, rfl⟩
  have e : (B.filter p).val.map w' = (A.erase a₀).val.map w := by
    rw [← himg, Finset.image_val_of_injOn hinj', Multiset.map_map]
    exact Multiset.map_congr rfl fun b hb =>
      (hoff b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).2.2.symm
  refine ⟨(B.filter fun b => ¬ p b).val.map w', w a₀, fun y hy => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hbB, hbp⟩ := Finset.mem_filter.mp hb
    exact hon b hbB hbp
  · have hB : B.val.map w' = (B.filter p).val.map w' + (B.filter fun b => ¬ p b).val.map w' := by
      rw [← Multiset.map_add, Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]
    have hA : A.val.map w = w a₀ ::ₘ (A.erase a₀).val.map w := by
      rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (Finset.mem_val.mpr ha₀)]
    rw [hB, hA, e, ← Multiset.singleton_add]
    abel

/-! ### The measure of a curve on a surface -/

variable {X W : Scheme.{u}}

open Classical in
/-- The measure of a closed subset `Z` of a scheme: the multiset of the pairs of invariants of the stalks of `Z` at the points at which `Z` is not snc, when there are finitely many of them. -/
noncomputable def sncMeasure (Z : Closeds X) : Multiset (Multiset ℕ∞ × ℕ∞) :=
  if h : (sncBadLocus (Scheme.IdealSheafData.vanishingIdeal Z)).Finite then
    h.toFinset.val.map fun x =>
      germPair (X.presheaf.stalk x) (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) x)
  else 0

theorem sncMeasure_eq {Z : Closeds X}
    (h : (sncBadLocus (Scheme.IdealSheafData.vanishingIdeal Z)).Finite) :
    sncMeasure Z = h.toFinset.val.map fun x =>
      germPair (X.presheaf.stalk x) (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) x) := by
  unfold sncMeasure
  split_ifs
  rfl

variable {ρ : W ⟶ X} {J : X.IdealSheafData}

/-- Away from the center of a blowup, the pair of the reduced preimage of `Z` at `w` is the pair of `Z` at `ρ w`. -/
theorem IsBlowup.germPair_preimage_of_notMem [IsLocallyNoetherian X] (hρ : IsBlowup ρ J)
    (Z : Closeds X) {w : W} (hw : ρ w ∉ J.support) :
    germPair (W.presheaf.stalk w)
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (Z.preimage ρ.continuous)) w) =
      germPair (X.presheaf.stalk (ρ w)) (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) (ρ w)) := by
  let e := RingEquiv.ofBijective (ρ.stalkMap w).hom (hρ.bijective_stalkMap_of_notMem hw)
  have he : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (Z.preimage ρ.continuous)) w =
      (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) (ρ w)).map e :=
    hρ.stalkIdeal_vanishingIdeal_preimage_of_notMem Z hw
  rw [he]
  exact germPair_map_ringEquiv e _

/-- A point is outside the support of the ideal of a closed point `x` exactly when it is not `x`. -/
theorem notMem_support_vanishingIdeal_singleton_iff {x y : X} (hx : IsClosed ({x} : Set X)) :
    y ∉ ((Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hx⟩).support : Set X) ↔ y ≠ x := by
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

variable {k : Type u} [Field k]

/-- Let `X` be an integral variety of positive dimension, `Z ⊊ X` a closed subset, `x` a closed point and `ρ` the blowup of `X` at `x`. Then the preimage of `Z` is not all of the blowup. -/
theorem IsBlowup.preimage_ne_univ (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
    (h2 : 0 < topologicalKrullDim X) {Z : Closeds X} (hZ : (Z : Set X) ≠ Set.univ) {x : X}
    (hx : IsClosed ({x} : Set X))
    (hρ : IsBlowup ρ (Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hx⟩)) :
    ((Z.preimage ρ.continuous : Closeds W) : Set W) ≠ Set.univ := by
  have := Reduction.isNoetherian_of_isVariety f
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hZ
  have hdense : Dense ((Z : Set X)ᶜ) := Z.isClosed.isOpen_compl.dense ⟨z, hz⟩
  have hne : ({x}ᶜ : Set X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have hnd : interior (closure ({x} : Set X)) = ∅ := isNowhereDense_singleton hx h2
    rw [h, closure_univ, interior_univ] at hnd
    exact (Set.nonempty_of_mem (Set.mem_univ x)).ne_empty hnd
  obtain ⟨y, hyx, hyZ⟩ := hdense.inter_open_nonempty _ hx.isOpen_compl hne
  obtain ⟨w, hw⟩ := hρ.exists_base_eq_of_notMem
    ((notMem_support_vanishingIdeal_singleton_iff hx).mpr hyx)
  intro h
  have hw' : ρ w ∈ (Z : Set X) := (h ▸ Set.mem_univ w : w ∈ ((Z.preimage ρ.continuous : Closeds W) : Set W))
  rw [hw] at hw'
  exact hyZ hw'

/-- **The pair goes down at the bad points over a blown-up point.** Let `X` be a regular integral variety of dimension `2` over `k`, `Z ⊊ X` a closed subset, `x` a bad point of `Z` and `ρ : W ⟶ X` the blowup of `X` at `x`. Then at each bad point `w` of the preimage of `Z` over `x`, the pair of the preimage is less than the pair of `Z` at `x`. -/
theorem IsBlowup.germPairLT_of_mem_sncBadLocus (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsIntegral X] (hX : IsRegularScheme X) (h2 : topologicalKrullDim X = 2) {Z : Closeds X}
    (hZ : (Z : Set X) ≠ Set.univ) {x : X}
    (hx : x ∈ sncBadLocus (Scheme.IdealSheafData.vanishingIdeal Z))
    (hxc : IsClosed ({x} : Set X))
    (hρ : IsBlowup ρ (Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hxc⟩)) {w : W} (hwx : ρ w = x)
    (hw : w ∈ sncBadLocus (Scheme.IdealSheafData.vanishingIdeal (Z.preimage ρ.continuous))) :
    GermPairLT
      (germPair (W.presheaf.stalk w)
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (Z.preimage ρ.continuous)) w))
      (germPair (X.presheaf.stalk x) (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) x)) := by
  have := Reduction.isNoetherian_of_isVariety f
  obtain ⟨hWv, hWi, hW, hW2, -, -⟩ := hρ.isRegularSurface_of_isClosed_singleton f hX h2 hxc
  have hZ' := hρ.preimage_ne_univ f (by rw [h2]; exact_mod_cast two_pos) hZ hxc
  have hS : ringKrullDim (W.presheaf.stalk w) = 2 :=
    ringKrullDim_stalk_eq_two_of_mem_sncBadLocus hW hW2.le hZ' hw
  have hd : ringKrullDim (X.presheaf.stalk x) = 2 :=
    ringKrullDim_stalk_eq_two_of_mem_sncBadLocus hX h2.le hZ hx
  obtain ⟨g, hg, Q, hQp, fS, hloc, hQ, hcomp⟩ :=
    hρ.exists_isLocalization_stalk_maximalIdeal hxc hwx
  subst hwx
  have := IsVariety.finiteType (f := f)
  have := hX (ρ w)
  let R := X.presheaf.stalk (ρ w)
  let S := W.presheaf.stalk w
  let _ : Algebra k R :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (ρ w) trivial).hom.toAlgebra
  have : Algebra.EssFiniteType k R := essFiniteType_stalk k f (ρ w)
  let Q' : Ideal (blowupChart R g) := Q
  have : Q'.IsPrime := hQp
  let _ : Algebra (blowupChart R g) S := (fS : blowupChart R g →+* S).toAlgebra
  have : IsLocalization.AtPrime S Q' := hloc
  have key : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (Z.preimage ρ.continuous)) w =
      ((stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z) (ρ w)).map
        ((algebraMap (blowupChart R g) S).comp (algebraMap R (blowupChart R g)))).radical := by
    rw [stalkIdeal_vanishingIdeal_preimage, ← hcomp]
    rfl
  rw [key]
  exact germPairLT_of_isLocalization k Q' hd hg hQ hS (isRadical_stalkIdeal_vanishingIdeal Z _)
    (stalkIdeal_vanishingIdeal_ne_bot hZ _) hx

/-- **The measure goes down under the blowup of a bad point.** Let `X` be a regular integral variety of dimension `2` over `k`, `Z ⊊ X` a closed subset, `x` a bad point of `Z` and `ρ : W ⟶ X` the blowup of `X` at `x`. Then the measure of the preimage of `Z` comes from the measure of `Z` by replacing the pair at `x` by smaller pairs, those at the bad points over `x`. -/
theorem IsBlowup.cutExpand_sncMeasure (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
    (hX : IsRegularScheme X) (h2 : topologicalKrullDim X = 2) {Z : Closeds X}
    (hZ : (Z : Set X) ≠ Set.univ) {x : X}
    (hx : x ∈ sncBadLocus (Scheme.IdealSheafData.vanishingIdeal Z))
    (hxc : IsClosed ({x} : Set X))
    (hρ : IsBlowup ρ (Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hxc⟩)) :
    Relation.CutExpand GermPairLT (sncMeasure (Z.preimage ρ.continuous)) (sncMeasure Z) := by
  have := Reduction.isNoetherian_of_isVariety f
  obtain ⟨hWv, hWi, hW, hW2, -, -⟩ := hρ.isRegularSurface_of_isClosed_singleton f hX h2 hxc
  have hZ' := hρ.preimage_ne_univ f (by rw [h2]; exact_mod_cast two_pos) hZ hxc
  have hA := (finite_sncBadLocus f hX h2.le hZ).1
  have hB := (finite_sncBadLocus (ρ ≫ f) hW hW2.le hZ').1
  rw [sncMeasure_eq hA, sncMeasure_eq hB]
  have hsupp := fun y => notMem_support_vanishingIdeal_singleton_iff (y := y) hxc
  refine cutExpand_map_of_bijOn (p := fun w => ρ w ≠ x) (ψ := fun w => ρ w)
    (hA.mem_toFinset.mpr hx) (fun b hb hp => ?_) (fun b _ b' _ hp hp' h => ?_)
    (fun a ha hne => ?_) (fun b hb hp => ?_)
  · have hp' := (hsupp _).mpr hp
    refine ⟨hA.mem_toFinset.mpr ((hρ.mem_sncBadLocus_preimage_iff Z hp').mp
      (hB.mem_toFinset.mp hb)), hp, (hρ.germPair_preimage_of_notMem Z hp').symm⟩
  · exact hρ.injOn_compl_preimage_support ((hsupp _).mpr hp) ((hsupp _).mpr hp') h
  · obtain ⟨b, rfl⟩ := hρ.exists_base_eq_of_notMem ((hsupp a).mpr hne)
    refine ⟨b, hB.mem_toFinset.mpr ((hρ.mem_sncBadLocus_preimage_iff Z ((hsupp _).mpr hne)).mpr
      (hA.mem_toFinset.mp ha)), hne, rfl⟩
  · exact hρ.germPairLT_of_mem_sncBadLocus f hX h2 hZ hx hxc (not_not.mp hp)
      (hB.mem_toFinset.mp hb)

end Singularity
