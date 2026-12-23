import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.ZeroDimensional
import Canon.Other.Proofs.Lemmas.Skein.ClopenPieces
import Canon.Other.Proofs.Lemmas.Skein.MinusOneEquiv
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Skein modules at `A = -1` of manifolds with finitely many characters

If at no base point the character variety of the fundamental group of a compact oriented
3-manifold has a component of positive dimension, then the skein module at `A = -1` is of finite
dimension. The manifold may be disconnected: it is cut into its components.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open CharacterVariety

/-- An isomorphism of groups carries finite dimension of the character ring along. -/
theorem CharacterVariety.finite_characterRing_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) [Module.Finite ℂ (characterRing G)] : Module.Finite ℂ (characterRing H) := by
  have hmem : ∀ f : characterRing H,
      (representationRingCongr e).symm (f : representationRing H) ∈ characterRing G := fun f => by
    rw [mem_characterRing]
    refine fun A => (representationRingCongr e).injective ?_
    rw [representationRingCongr_conjugationAction, AlgEquiv.apply_symm_apply,
      (mem_characterRing H).1 f.2]
  exact Module.Finite.of_injective
    ((((representationRingCongr e).symm.toAlgHom.comp (characterRing H).val).codRestrict
      (characterRing G) hmem).toLinearMap)
    fun a b h => Subtype.ext ((representationRingCongr e).symm.injective (congrArg Subtype.val h))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Without components of positive dimension in the character varieties of its fundamental groups,
a compact oriented 3-manifold has a skein module at `A = -1` of finite dimension. -/
theorem SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt (hE : Module.finrank ℝ E = 3)
    (o : ManifoldOrientation I M)
    (h : ∀ (x₀ : M), ∀ P ∈ componentIdeals (FundamentalGroup M x₀),
      ¬ 1 ≤ subvarietyDim (FundamentalGroup M x₀) P) :
    Module.Finite ℂ (SkeinModule o ℂ (-1 : ℂˣ)) := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners I
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.2 fun x => isOpen_connectedComponent
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  let U : ConnectedComponents M → TopologicalSpace.Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  refine SkeinModule.finite_of_finite_pieces U (fun x => ⟨ConnectedComponents.mk x, rfl⟩)
    (fun c d hcd => (Set.disjoint_singleton.2 hcd).preimage _) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hcomp : (U (ConnectedComponents.mk x) : Set M) = connectedComponent x :=
    connectedComponents_preimage_singleton
  have hclopen : IsClopen (U (ConnectedComponents.mk x) : Set M) :=
    hcomp ▸ ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : ConnectedSpace (U (ConnectedComponents.mk x)) :=
    isConnected_iff_connectedSpace.1 (hcomp ▸ isConnected_connectedComponent)
  have : CompactSpace (U (ConnectedComponents.mk x)) :=
    isCompact_iff_compactSpace.1 hclopen.isClosed.isCompact
  let x₁ : U (ConnectedComponents.mk x) := ⟨x, rfl⟩
  obtain ⟨e⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen hclopen x₁
  have : PathConnectedSpace (U (ConnectedComponents.mk x)) :=
    have : LocallyPathConnectedSpace (U (ConnectedComponents.mk x)) :=
      locallyPathConnectedSpace_of_modelWithCorners I
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Group.FG (FundamentalGroup M x) := fundamentalGroup_fg_of_isCompact I x
  have := finite_characterRing_of_forall_subvarietyDim_lt (h x)
  have := finite_characterRing_of_mulEquiv (G := FundamentalGroup M x) e.symm
  let oU := o.restrict (U (ConnectedComponents.mk x))
  obtain ⟨-, -, -, -, -, ψ, -⟩ := Skein.exists_characterRingEquiv_atMinusOne hE oU x₁
    (Skein.mk_eq_of_loopRepresents_of_free (Skein.mk_eq_of_curve_eq oU ℂ hE) (by simp) hE)
    (Skein.exists_crossing_relation hE oU ℂ)
  have := Module.Finite.equiv ψ.symm
  obtain ⟨f, -⟩ := SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule
    (o := o.restrict (U (ConnectedComponents.mk x)))
  exact Module.Finite.equiv f

end Canon
