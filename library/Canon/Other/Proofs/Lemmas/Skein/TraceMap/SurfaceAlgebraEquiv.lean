import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product

/-!
# The skein algebra of a surface at `A = -1` and the universal character ring

The projection of a thickened surface identifies the fundamental groups, hence the character
rings. So the isomorphism between the skein module of the thickening and its character ring turns
the trace homomorphism of the skein algebra into an isomorphism of algebras with the universal
character ring of the surface.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon

open CharacterVariety Skein

namespace Skein

/-- The projection of a thickening is an isomorphism of fundamental groups. -/
theorem bijective_mapOfEq_thickeningProjection {F : Type*} [TopologicalSpace F] (x : F) :
    Function.Bijective
      (FundamentalGroup.mapOfEq (thickeningProjection F)
        (thickeningProjection_base (x := x))) := by
  have : ContractibleSpace openUnitInterval :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have hleft : ∀ q : FundamentalGroup (F × openUnitInterval) (x, middleHeight),
      FundamentalGroup.mapOfEq (thickeningProjection F) (thickeningProjection_base (x := x)) q =
        FundamentalGroup.fromPath (Path.Homotopic.projLeft q) := fun q => by
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · rw [hleft, hleft] at h
    rw [← Path.Homotopic.prod_projLeft_projRight a, ← Path.Homotopic.prod_projLeft_projRight b,
      show Path.Homotopic.projLeft a = Path.Homotopic.projLeft b from h,
      Subsingleton.elim (Path.Homotopic.projRight a) (Path.Homotopic.projRight b)]
  · refine ⟨FundamentalGroup.fromPath
      (Path.Homotopic.prod q (.refl middleHeight)), ?_⟩
    rw [hleft]
    exact Path.Homotopic.projLeft_prod ..

end Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [ConnectedSpace F]

/-- The skein algebra of an oriented surface at `A = -1` is the universal character ring of its
fundamental group, a link going to the product of the negated traces of its projected
components. -/
theorem exists_algEquiv_characterRing (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (x : F) :
    ∃ φ : SkeinAlgebra o ℂ (-1) ≃ₐ[ℂ] characterRing (FundamentalGroup F x),
      ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (g : Fin L.numComponents → FundamentalGroup F x),
        (∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) →
          φ (mk o ℂ (-1) L) =
            (-1) ^ L.numComponents * ∏ i, traceElement (FundamentalGroup F x) (g i) := by
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hE₃ : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  obtain ⟨-, -, -, -, -, ψ, -, -, hψ⟩ :=
    exists_characterRingEquiv hE₃ (thickeningOrientation o) (x, middleHeight)
      (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq _ ℂ hE₃) (by simp) hE₃)
      (exists_crossing_relation hE₃ _ ℂ)
  let p : FundamentalGroup (F × openUnitInterval) (x, middleHeight) →* FundamentalGroup F x :=
    FundamentalGroup.mapOfEq (thickeningProjection F) thickeningProjection_base
  let T := representationRingCongr
    (MulEquiv.ofBijective p (bijective_mapOfEq_thickeningProjection x))
  let Φ := traceHom (universalRepresentation (FundamentalGroup F x)) o (S := ℂ)
  have key : ∀ u, Φ u = T (ψ u).1 := fun u => by
    induction u using induction_on with
    | h0 => rw [map_zero, show ψ (0 : SkeinAlgebra o ℂ (-1)) = 0 from map_zero ψ]; simp
    | hadd a b ha hb =>
      rw [map_add, ha, hb, show ψ (a + b) = ψ a + ψ b from map_add ψ a b,
        AddMemClass.coe_add, map_add]
    | hmk c L =>
      obtain ⟨g, hg⟩ := exists_loopRepresents_curve L (x, middleHeight)
      rw [map_smul, show ψ (c • mk o ℂ (-1) L) =
        c • ψ (SkeinModule.mk (thickeningOrientation o) ℂ (-1) L) from map_smul ψ c _,
        hψ L g hg, SetLike.val_smul, map_smul]
      congr 1
      refine (traceForm_mk (thickenedRepresentation (universalRepresentation
        (FundamentalGroup F x))) (thickeningOrientation o) L).trans
          ((linkTrace_eq_prod L g hg).trans ?_)
      refine (Finset.prod_neg (M := representationRing (FundamentalGroup F x)) _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      push_cast
      rw [map_mul, map_pow, map_neg, map_one, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (evalRepresentation_trace _ _).symm
  have hmem : ∀ u, Φ u ∈ characterRing (FundamentalGroup F x) := fun u =>
    (mem_characterRing _).2 fun A => by
      rw [key, ← representationRingCongr_conjugationAction, (mem_characterRing _).1 (ψ u).2]
  have hsymm : ∀ y : characterRing (FundamentalGroup F x),
      T.symm y.1 ∈ characterRing (FundamentalGroup (F × openUnitInterval) (x, middleHeight)) :=
    fun y => (mem_characterRing _).2 fun A => T.injective (by
      rw [representationRingCongr_conjugationAction, T.apply_symm_apply,
        (mem_characterRing _).1 y.2])
  refine ⟨AlgEquiv.ofBijective (Φ.codRestrict _ hmem) ⟨fun u v h => ?_, fun y => ?_⟩,
    fun L g hg => Subtype.ext ?_⟩
  · have h' : Φ u = Φ v := congrArg Subtype.val h
    rw [key, key] at h'
    exact ψ.injective (Subtype.ext (T.injective h'))
  · obtain ⟨u, hu⟩ := ψ.surjective ⟨T.symm y.1, hsymm y⟩
    refine ⟨u, Subtype.ext ((key u).trans ?_)⟩
    rw [hu, T.apply_symm_apply]
  · change Φ (mk o ℂ (-1) L) = _
    rw [traceHom_mk _ o L g hg]
    refine (Finset.prod_neg (M := representationRing (FundamentalGroup F x)) _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl

/-- The skein algebra at `A = -1` of a compact oriented surface with reduced character ring is the
coordinate ring of the character variety, a link going to the signed product of the trace
functions of its projected components. -/
theorem exists_algEquiv_coordinateRing_of_isReduced [CompactSpace F]
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) (x : F)
    [IsReduced (characterRing (FundamentalGroup F x))] :
    ∃ φ : SkeinAlgebra o ℂ (-1) ≃ₐ[ℂ] coordinateRing (FundamentalGroup F x),
      ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (g : Fin L.numComponents → FundamentalGroup F x),
        (∀ i, LoopRepresents (fun t => (L.curve i t).1) (g i)) →
          ∀ χ, (φ (mk o ℂ (-1) L)).1 χ =
            (-1) ^ L.numComponents * ∏ i, traceFunction (FundamentalGroup F x) (g i) χ := by
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : Group.FG (FundamentalGroup F x) := fundamentalGroup_fg I
  obtain ⟨φ, hφ⟩ := exists_algEquiv_characterRing hE o x
  obtain ⟨e, he⟩ := exists_equiv_coordinateRing (G := FundamentalGroup F x)
  refine ⟨φ.trans e, fun L g hg χ => ?_⟩
  rw [AlgEquiv.trans_apply, hφ L g hg, map_mul, map_pow, map_neg, map_one, map_prod]
  simp [← he, Finset.prod_apply]

end SkeinAlgebra

end Canon
