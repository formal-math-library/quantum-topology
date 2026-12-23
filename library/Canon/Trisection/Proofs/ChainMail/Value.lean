/-
The node of the chain mail has the value of Crane and Yetter.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Counts
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Node
import Canon.Trisection.Dichromatic.Proofs.Assembly
import Canon.Trisection.Proofs.ChainMail.Algebra.StateSum
import Canon.Trisection.Proofs.ChainMail.Algebra.Value

/-!
# The value of the node of the chain mail

Let the level of a node carry the tori of a combinatorial 4-manifold and let surgery on the rings
beside the strands give this level joined to a sphere.  The rings beside the strands have the
invariant of Crane and Yetter times a power of `dim H`, each further pair of discs of the join
multiplies the value of the level by `(dim H) ^ 2` and adds a one-handle, and so the value of the
node is that invariant times `(dim H) ^ (1 - χ)`.

## Main results

* `HandleCalculus.ChainMail.hasNodeValue_of_levelJoin`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff TensorProduct
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold qdim sphericalDim
  craneYetterInvariant)

namespace HandleCalculus.ChainMail

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]

/-- **The value of a level joined to the rings and strands of a word.** -/
theorem hasNodeValue_of_levelJoin {R : H ⊗[ℂ] H} (hR : Hopf.IsUniversalRMatrix ℂ R)
    (hu : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R))
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
    (hφ : ∀ (l : Module.Dual ℂ H) (h : H),
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l * Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
        TensorProduct.lid ℂ H (l.rTensor H R) * h)
    (hK : Hopf.IsPivotalElem ℂ (1 : H))
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))]
    [Finite (SimpleClass (Hopf.FDRep ℂ H))]
    {V : Type} [DecidableEq V] [Fintype V] (M : Canon.OrientedCombinatorialFourManifold V)
    [Nonempty (M.Simplex 4)] {F K : SpatialFramedLink} (hKF : K.IsApart F)
    (eK : M.Simplex 2 ≃ Fin K.numComponents) (eF : M.Simplex 3 ≃ Fin F.numComponents)
    (hd : Canon.SlicedTangle.IsNumberedDiagram (F := K.join F hKF)
      (Canon.CraneYetter.word M (fun σ => Fin.castAdd F.numComponents (eK σ))
        (fun τ => Fin.natAdd K.numComponents (eF τ))))
    (hlk : F.linkingMatrix = 0) :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI := abelianFDRep (k := ℂ) (A := H)
    letI : RigidCategory (Hopf.FDRep ℂ H) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hu).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hu).1.2
      (Hopf.FDRep.ribbonCategory hu).2
    haveI := isFusionCategory_fdRep (k := ℂ) (A := H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := H)
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ [NeZero (sphericalDim ℂ (Hopf.FDRep ℂ H))] {X : Manifold.OrientedManifold.{0} (𝓡 4)}
      [CompactSpace X.carrier] [ConnectedSpace X.carrier] {f : X.carrier → ℝ}
      {N : Cerf.Node X.carrier}, Canon.IsMorseFunction (𝓡 4) f → Cerf.IsNodeOf f N →
      (AlgebraicTopology.eulerCharacteristic X.carrier =
        (Fintype.card (M.Simplex 0) : ℤ) - Fintype.card (M.Simplex 1) +
          Fintype.card (M.Simplex 2) - Fintype.card (M.Simplex 3) + Fintype.card (M.Simplex 4)) →
      Fintype.card (M.Simplex 2) = N.count →
      ∀ {Y P : ClosedOrientedManifold 3} {j : Y.carrier → X.carrier}
        {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
        {T' : Fin N.count → ℝ → TangentBundle (𝓡 3) P.carrier}
        {e : Fin N.count ≃ Fin K.numComponents},
        IsLevelCopy N X.orientation Y j →
        (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) →
        IsPairPresentation P T' F K e → IsSphereJoin (M.Simplex 4) Y T P T' →
        HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ H))
          (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
            Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
              (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] H)))
          N X.orientation (craneYetterInvariant ℂ (Hopf.FDRep ℂ H) M *
            (Module.finrank ℂ H : ℂ) ^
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
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hu).1.2
    (Hopf.FDRep.ribbonCategory hu).2
  have := isFusionCategory_fdRep (k := ℂ) (A := H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := H)
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro _ X _ _ f N hf hN hχ hn2 Y P j T T' e hj hT hP hjoin
  have := isFusionCategory_fdRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent
    (isPremodular_ribbonTwist (k := ℂ) hv) fun Y _ hY => twist_eq_id_of_mugerCenter_double hv hY
  -- some value of the notion
  obtain ⟨zi, hzi⟩ := exists_isInvariant_restrict φ hv hK X
  have hz := hasNodeValue_restrictWeight_of_isInvariant φ hv hK inferInstance hzi f N hf hN
  obtain ⟨eH, ⟨hl, hr, hε⟩, -⟩ := existsUnique_integral ℂ H
  obtain ⟨hlD, -, hεD, -⟩ := double_integral (k := ℂ) hl hε
  have ht := transparentDim_restrict φ hv hK hlD hεD
  rw [map_smul] at ht
  obtain ⟨φ', hφ', htr⟩ := exists_quasitriangular_morphism R hR
  have htr := htr eH hl hr hε
  rw [hφ', ← hφ] at htr
  rw [kirbyDim_fdRep_eq_finrank hK, premodularDim_double_eq (k := ℂ) hv, ht, htr, mul_one]
    at hz ⊢
  set d : ℂ := (Module.finrank ℂ H : ℂ)
  have hd0 : d ≠ 0 := finrank_ne_zero ℂ H
  have hsd : sphericalDim ℂ (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) = d ^ 2 := by
    rw [sphericalDim_eq_finrank hv, Hopf.DrinfeldDouble.finrank_eq_sq, Nat.cast_pow]
  rw [← hsd] at hz ⊢
  have hm : 0 < N.count := by
    rw [← hn2]
    obtain ⟨ξ⟩ := ‹Nonempty (M.Simplex 4)›
    exact Fintype.card_pos_iff.2 ⟨Canon.CraneYetter.arcSimplex ξ 0⟩
  convert hz using 1
  rw [Inclusion.eq_of_levelJoin hp hq hd0 (hsd ▸ pow_ne_zero 2 hd0) hN.isRegular hz hm hj hT hP
    hjoin hlk (n₃ := Fintype.card (M.Simplex 3)) (by rw [Fintype.card_congr eF, Fintype.card_fin])
    ((pairSum_word hR hu hv φ hφ hK M hKF eK eF hd).trans (by rw [hsd])), hχ, ← hn2,
    Nat.card_eq_fintype_card]

end HandleCalculus.ChainMail

end
