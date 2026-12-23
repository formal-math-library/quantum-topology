/-
A node of a triangulated manifold with the value of Crane and Yetter.
-/
import Canon.Bridge.Proofs.CraneYetter.RealisationEuler
import Canon.Trisection.Proofs.ChainMail.Picture.Numbering
import Canon.Trisection.Proofs.ChainMail.Value

/-!
# The chain mail of a triangulated manifold

A level model of the combinatorial manifold of a triangulation has a numbered picture of rings and
strands, so a node with such a level has the value of Crane and Yetter times
`(dim H) ^ (1 - χ)`.

## Main results

* `HandleCalculus.ChainMail.exists_hasNodeValue_of_levelModel`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff TensorProduct
open Canon (SimpleClass ClosedOrientedManifold IsMorseFunction sphericalDim)
open Canon.CraneYetter (levelSet level)
open CraneYetter.Bridge (combinatorialFourManifold)

namespace HandleCalculus.ChainMail

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]

/-- **The node of the chain mail.**  If for the signs of every fundamental cycle of a
triangulation a node of a Morse function has a level copy that is a level model of the tori of the
triangles, some node has the value of Crane and Yetter times `(dim H) ^ (1 - χ)`. -/
theorem exists_hasNodeValue_of_levelModel {R : H ⊗[ℂ] H} (hR : Hopf.IsUniversalRMatrix ℂ R)
    (hu : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R))
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
    (hφ : ∀ (l : Module.Dual ℂ H) (h : H),
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l * Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
        TensorProduct.lid ℂ H (l.rTensor H R) * h)
    (hK : Hopf.IsPivotalElem ℂ (1 : H))
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hu).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ (X : Manifold.OrientedManifold.{0} (𝓡 4)) [CompactSpace X.carrier] [ConnectedSpace X.carrier]
      (T : TriangulationB X.carrier)
      (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex),
      (∀ oT : T.Orientation 4, Manifold.IsFundamentalCycle X.orientation oT.singularChain →
        ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier) (Y : ClosedOrientedManifold 3)
          (j : Y.carrier → X.carrier)
          (β : levelSet (combinatorialFourManifold T hT oT).toAbstractSimplicialComplex level →
            Y.carrier)
          (torus : (combinatorialFourManifold T hT oT).Simplex 2 → Circle × ℂ → Y.carrier)
          (e : (combinatorialFourManifold T hT oT).Simplex 2 ≃ Fin N.count),
          IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ IsLevelCopy N X.orientation Y j ∧
            IsLevelModel (combinatorialFourManifold T hT oT) Y β torus ∧
            ∀ i t, tangentMap (𝓡 3) (𝓡 4) j
              (torusBand (combinatorialFourManifold T hT oT) torus (e.symm i) t) =
                nodeBand N i t) →
      ∀ c : ℂ, CraneYetter.IsInvariantValue ℂ (Hopf.FDRep.ribbonCategory hu).1.2 X.carrier
          X.orientation T c →
        ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier), IsMorseFunction (𝓡 4) f ∧
          Cerf.IsNodeOf f N ∧
          HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ H))
            (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
              Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)))
            N X.orientation (c * (Module.finrank ℂ H : ℂ) ^
              (1 - AlgebraicTopology.eulerCharacteristic X.carrier)) := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let := abelianFDRep (k := ℂ) (A := H)
  let : RigidCategory (Hopf.FDRep ℂ H) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hu).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro X _ _ T hT hmodel c hc
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hu).1.2
    (Hopf.FDRep.ribbonCategory hu).2
  have := isFusionCategory_fdRep (k := ℂ) (A := H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := H)
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := H)
  have := finite_simpleClass_fdRep (k := ℂ) (A := H)
  have : NeZero (sphericalDim ℂ (Hopf.FDRep ℂ H)) :=
    ⟨(sphericalDim_eq_finrank hu).trans_ne (finrank_ne_zero ℂ H)⟩
  obtain ⟨oT, hoT, rfl⟩ := exists_eq_craneYetterInvariant_of_isInvariantValue (k := ℂ) hT
    (Hopf.FDRep.ribbonCategory hu).2 hc
  obtain ⟨f, N, Y, j, β, torus, e, hf, hN, hj, hmod, htan⟩ := hmodel oT hoT
  have : Nonempty ((combinatorialFourManifold T hT oT).Simplex 4) := by
    obtain ⟨g, hg, -⟩ := mem_iUnion₂.1
      (T.toHomeomorph.symm (Classical.arbitrary X.carrier)).2
    obtain ⟨t, -⟩ := (combinatorialFourManifold T hT oT).exists_simplex_four_superset hg
    exact ⟨t⟩
  obtain ⟨P, T', F, K, eP, eF, hap, hP, hjoin, hlk, hd⟩ :=
    exists_levelModel_numberedPicture hmod e.symm
  refine ⟨f, N, hf, hN, hasNodeValue_of_levelJoin hR hu hv φ hφ hK _ hap (e.trans eP) eF hd hlk
    hf hN ?_ (by simpa using Fintype.card_congr e) hj htan hP hjoin⟩
  exact (CraneYetter.Bridge.eulerCharacteristic_combinatorialFourManifold hT oT).symm.trans
    (Canon.OrientedCombinatorialFourManifold.eulerCharacteristic_eq _)

end HandleCalculus.ChainMail

end
