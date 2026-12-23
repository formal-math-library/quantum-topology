import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.CharacterProjection
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Invariant
import Canon.Lemmas.LambdaLattice.DualShift
import Canon.Subfactor.SmallIndex.Proofs.CrossedProductDual

/-!
# Uniqueness of the standard invariant of the group of order five

An irreducible inclusion of index `5` whose standard invariant has a projection of trace `1 / 5`
in `A 0 2` other than the Jones projection has the standard invariant of the fixed points of any
outer action of the group of order `5` on a factor of type II₁, which is self-dual.

## Main results

* `Subfactor.haveDualStandardInvariants_symm_of_isIrreducible`: irreducible inclusions have the
  dual of the dual as standard invariant.
* `Subfactor.haveIsomorphicStandardInvariants_cyclicFive_of_projection`: the uniqueness.
-/

open scoped ENNReal

universe u v w

namespace Subfactor

open VonNeumannAlgebra Tower StandardInvariantSanity GroupSpin

section Symm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- If the standard invariant of `P ⊆ Q` is dual to that of an irreducible inclusion, that of the
inclusion is dual to it: irreducible inclusions are extremal, so their lattice is tracial. -/
theorem haveDualStandardInvariants_symm_of_isIrreducible (hirr : IsIrreducible N M)
    (h : HaveDualStandardInvariants N M P Q) : HaveDualStandardInvariants P Q N M := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, hd⟩ := h
  obtain ⟨hN, hM, -, hfin⟩ := isIIOneFactor_and_index_ne_top h₁
  obtain ⟨L, hL⟩ := (exists_toCommutingSquareLattice_eq_iff_isExtremal h₁).2
    (hirr.isExtremal hN hM hfin)
  subst hL
  exact ⟨𝔅, 𝔄, j₁, j₂, j₃, j₄, i₁, i₂, i₃, i₄, G₂, _, h₂, h₁, hd.symm_of_tracial⟩

end Symm

section Tower

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R P : VonNeumannAlgebra K} {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In the lattice of a tower of an irreducible inclusion, a projection of the relative commutant
of level `0` in level `2` of trace `τ` has the expectation `τ`. -/
theorem exists_lattice_projection (hJ : IsJonesTower P R T e tr) (hirr : IsIrreducible P R)
    {q : B} (hq : q ∈ relativeCommutant (T 0) (T 2)) (hqp : IsStarProjection q)
    (hne : q ≠ e 1) :
    ∃ (p : relativeCommutantUnion T) (hp : p ∈ (Tower.lattice hJ).alg 0 (1 + 1)),
      IsStarProjection p ∧
        ((Tower.lattice hJ).condR 0 1 ⟨p, hp⟩ : relativeCommutantUnion T) = tr q • 1 ∧
        p ≠ (Tower.lattice hJ).e 1 := by
  let p : relativeCommutantUnion T :=
    ⟨q, Tower.relativeCommutant_le_iSup hJ.isAlgebraic 0 2 hq⟩
  have hp : p ∈ (Tower.lattice hJ).alg 0 (1 + 1) := (Tower.mem_lattice_alg hJ).2 hq
  refine ⟨p, hp, ⟨Subtype.ext hqp.isIdempotentElem.eq, Subtype.ext hqp.isSelfAdjoint.star_eq⟩,
    ?_, fun h => hne (congrArg Subtype.val h)⟩
  have hbot : relativeCommutant P.toStarSubalgebra R.toStarSubalgebra = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨hxR, hxc⟩ := Tower.mem_relativeCommutant_iff.1 hx
    obtain ⟨c, rfl⟩ := hirr.2 x hxR (VonNeumannAlgebra.mem_commutant_iff.2 hxc)
    exact StarSubalgebra.mem_bot.2 ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  have hG := isStandardInvariant_lattice.{u, u} hJ
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1
    ((alg_zero_one_eq_bot hG hbot).le ((Tower.lattice hJ).condR 0 1 ⟨p, hp⟩).2)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h1 := Tower.tr_lattice_condR_mul hJ 0 1 ⟨p, hp⟩ (z := 1) (one_mem _)
  rw [mul_one, mul_one, ← hc] at h1
  change tr (c • (1 : B)) = tr q at h1
  rw [map_smul, hJ.isAlgebraic.tr_one, smul_eq_mul, mul_one] at h1
  rw [← hc, h1]

end Tower

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R P : VonNeumannAlgebra K}
  {α : Multiplicative (ZMod 5) →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- The stabiliser of a point under the translations of five points is trivial. -/
theorem mem_bot_iff_translation_five (g : Multiplicative (ZMod 5)) :
    g ∈ (⊥ : Subgroup (Multiplicative (ZMod 5))) ↔ translation 5 g 0 = 0 := by
  rw [Subgroup.mem_bot, translation_apply, map_zero, add_zero,
    ← (ZMod.finEquiv 5).symm.map_zero, (ZMod.finEquiv 5).symm.injective.eq_iff]
  exact Iff.rfl

/-- The translations of five points are transitive. -/
theorem exists_translation_five_eq (i : Fin 5) : ∃ g, translation 5 g 0 = i :=
  ⟨Multiplicative.ofAdd (ZMod.finEquiv 5 i), by
    rw [translation_apply, map_zero, add_zero, toAdd_ofAdd, RingEquiv.symm_apply_apply]⟩

/-- The fixed points of an outer action of the group of order five have a projection of trace
`1 / 5` in `A 0 2` other than the Jones projection. -/
theorem exists_standardInvariant_projection_cyclicFive (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P) (hQ :
      IsFixedPointAlgebra R α ((⊥ : Subgroup (Multiplicative (ZMod 5))) : Set _) R) :
    IsIrreducible P R ∧ jonesIndex P R = 5 ∧
      ∃ (𝔄 : Type u) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
        (G : CommutingSquareLattice 𝔄) (p : 𝔄) (hp : p ∈ G.alg 0 (1 + 1)),
        IsStandardInvariant P R G ∧ IsStarProjection p ∧
          (G.condR 0 1 ⟨p, hp⟩ : 𝔄) = (5 : ℂ)⁻¹ • 1 ∧ p ≠ G.e 1 := by
  have hirr : IsIrreducible P R := hP.isIrreducible hα hR hQ
  have hidx : jonesIndex P R = 5 := by
    rw [hP.jonesIndex_eq_index hα hR hQ, Subgroup.index_bot, Nat.card_eq_fintype_card]
    simp
  refine ⟨hirr, hidx, ?_⟩
  obtain ⟨τ, hτ⟩ := hR.2.2
  have hJ := isJonesTower mem_bot_iff_translation_five hα hR hτ exists_translation_five_eq hP hQ
  have hG := isStandardInvariant_towerLattice hJ
  obtain ⟨q, hq, hqp, hqt, hqne⟩ := exists_projection_translation (by norm_num) hα hR hP hτ
  obtain ⟨p, hp, hpp, htp, hne⟩ := exists_lattice_projection hJ hirr hq hqp hqne
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, p, hp, hG, hpp, ?_,
    hne⟩
  rw [htp, hqt]
  norm_num

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **Uniqueness of the invariant of the group of order five.** An irreducible inclusion of index
`5` with a projection of trace `1 / 5` in `A 0 2` other than the Jones projection has the
standard invariant of the fixed points of an outer action of the group of order `5`. -/
theorem haveIsomorphicStandardInvariants_cyclicFive_of_projection
    {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) (hirr : IsIrreducible N M)
    (hidx : jonesIndex N M = 5) {p : 𝔄} (hp : p ∈ G.alg 0 (1 + 1)) (hpp : IsStarProjection p)
    (htp : (G.condR 0 1 ⟨p, hp⟩ : 𝔄) = (5 : ℂ)⁻¹ • 1) (hne : p ≠ G.e 1)
    (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α ((⊥ : Subgroup (Multiplicative (ZMod 5))) : Set _) R) :
    HaveIsomorphicStandardInvariants N M P R := by
  obtain ⟨R₁, P₁, α₁, hR₁, hα₁, hP₁, hQ₁, hd⟩ :=
    exists_outerCyclicFive_dual_of_projection hG hirr hidx hp hpp htp hne
  obtain ⟨hirrP, hidxP, 𝔅, _, _, _, _, G', p', hp', hG', hpp', htp', hne'⟩ :=
    exists_standardInvariant_projection_cyclicFive hα hR hP hQ
  obtain ⟨R₂, P₂, α₂, hR₂, hα₂, hP₂, hQ₂, hd'⟩ :=
    exists_outerCyclicFive_dual_of_projection hG' hirrP hidxP hp' hpp' htp' hne'
  have h₁ := GroupSpin.haveIsomorphicStandardInvariants mem_bot_iff_translation_five
    exists_translation_five_eq hα₁ hR₁ hP₁ hQ₁ hα hR hP hQ
  have h₂ := GroupSpin.haveIsomorphicStandardInvariants mem_bot_iff_translation_five
    exists_translation_five_eq hα₂ hR₂ hP₂ hQ₂ hα hR hP hQ
  obtain ⟨A₁, B₁, _, _, _, _, _, _, _, _, L₁, L₁', hL₁, hL₁', hD₁⟩ := hd
  obtain ⟨A₂, B₂, _, _, _, _, _, _, _, _, L₂, L₂', hL₂, hL₂', hD₂⟩ := hd'
  obtain ⟨C₁, D₁, _, _, _, _, _, _, _, _, K₁, K₁', hK₁, hK₁', e₁⟩ := h₁
  obtain ⟨C₂, D₂, _, _, _, _, _, _, _, _, K₂, K₂', hK₂, hK₂', e₂⟩ := h₂
  have hNP : HaveDualStandardInvariants N M P R :=
    ⟨A₁, D₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, L₁, K₁', hL₁, hK₁',
      hD₁.congr (.refl _) ((StandardInvariantSanity.isomorphic hL₁' hK₁).trans e₁)⟩
  have hPP : HaveDualStandardInvariants P R P R :=
    ⟨A₂, D₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, L₂, K₂', hL₂, hK₂',
      hD₂.congr (.refl _) ((StandardInvariantSanity.isomorphic hL₂' hK₂).trans e₂)⟩
  obtain ⟨A, B, _, _, _, _, _, _, _, _, G, G', hG, hG', hD⟩ :=
    haveDualStandardInvariants_symm_of_isIrreducible hirr hNP
  obtain ⟨A', B', _, _, _, _, _, _, _, _, K, K', hK, hK', hD'⟩ := hPP
  exact ⟨B, B', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G', K', hG', hK',
    hD.isomorphic (hD'.congr (StandardInvariantSanity.isomorphic hK hG) (.refl _))⟩

end Subfactor
