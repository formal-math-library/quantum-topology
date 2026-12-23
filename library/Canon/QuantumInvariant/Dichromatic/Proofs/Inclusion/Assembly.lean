/-
The dichromatic invariant of a triangulated manifold from the number of its chain mail.
-/
import Canon.Bridge.Proofs.CraneYetter.RealisationEuler
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Counts
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Node
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Every
import Canon.Trisection.Proofs.ChainMail.Model
import Canon.Trisection.Proofs.ChainMail.Picture.Numbering

/-!
# The dichromatic invariant from the chain mail

A triangulation of class `C¹` gives a node whose level carries the chain mail of the combinatorial
manifold.  If the rings in the Kirby colour of `D` beside its strands in the image of the Kirby
colour of `C` have the number `(dim D) ^ n₃ * (dim C) ^ (n₁ - n₀) * Z`, the dichromatic invariant
of the manifold is `Z * (dim C) ^ (1 - χ)`.

## Main results

* `HandleCalculus.Inclusion.invariant_eq_of_pairSum`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold sphericalDim)
open CraneYetter.Bridge (combinatorialFourManifold)

namespace HandleCalculus.Inclusion

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [TensorCat.IsSphericalFusion k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RigidCategory D]
  [Canon.IsFusionCategory k D] [Canon.HasScalarEnd_o k (𝟙_ D)] [Fintype (SimpleClass D)]
  [∀ s : SimpleClass D, Canon.HasScalarEnd_o k s.rep]
  {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]

/-- **The invariant from the number of the chain mail.**  If the chain mail of the combinatorial
manifold of a triangulation of class `C¹`, with the signs of a fundamental cycle, has the number
`(dim D) ^ n₃ * (dim C) ^ (n₁ - n₀) * Z`, every value of the invariant is
`Z * (dim C) ^ (1 - χ)`. -/
theorem invariant_eq_of_pairSum (hD : TensorCat.IsPremodular k θ)
    (hθ : ∀ Y : D, Simple Y → TensorCat.mugerCenter D Y → θ.hom.app Y = 𝟙 Y) :
    letI := TensorCat.toOtherRibbonCategory θ hD.2
    TensorCat.premodularDim k θ * Dichromatic.transparentDim k θ F = sphericalDim k D →
    Dichromatic.kirbyDim k C ≠ 0 → sphericalDim k D ≠ 0 →
    ∀ {X : Manifold.OrientedManifold.{0} (𝓡 4)} [CompactSpace X.carrier] [ConnectedSpace X.carrier]
      {T : TriangulationB X.carrier}, T.IsOfClass (𝓡 4) 1 →
      ∀ (hM : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
        {oT : T.Orientation 4}, Manifold.IsFundamentalCycle X.orientation oT.singularChain →
      ∀ {Z : k},
        (∀ {R K : SpatialFramedLink} (hap : K.IsApart R)
          (eK : (combinatorialFourManifold T hM oT).Simplex 2 ≃ Fin K.numComponents)
          (eR : (combinatorialFourManifold T hM oT).Simplex 3 ≃ Fin R.numComponents),
          Canon.SlicedTangle.IsNumberedDiagram (F := K.join R hap)
              (Canon.CraneYetter.word (combinatorialFourManifold T hM oT)
                (fun σ => Fin.castAdd R.numComponents (eK σ))
                (fun τ => Fin.natAdd K.numComponents (eR τ))) →
            pairSum k R K (fun _ a =>
                Dichromatic.imageKirbyColour k F (TensorCat.otherSimpleClassEquiv a)) =
              sphericalDim k D ^ Fintype.card ((combinatorialFourManifold T hM oT).Simplex 3) *
                Dichromatic.kirbyDim k C ^
                  ((Fintype.card ((combinatorialFourManifold T hM oT).Simplex 1) : ℤ) -
                    Fintype.card ((combinatorialFourManifold T hM oT).Simplex 0)) * Z) →
        ∀ {z : k}, Dichromatic.IsInvariant k θ F X.carrier X.orientation z →
          z = Z * Dichromatic.kirbyDim k C ^
            (1 - AlgebraicTopology.eulerCharacteristic X.carrier) := by
  classical
  let _ := TensorCat.toOtherRibbonCategory θ hD.2
  intro hr hc hd X _ _ T hT hM oT hoT Z hword z hz
  obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent hD hθ
  set M := combinatorialFourManifold T hM oT with hMdef
  obtain ⟨f, N, Y, j, β, torus, e, hf, hN, hreg, hj, hmod, htan⟩ :=
    ChainMail.exists_levelModel T hT hM oT hoT
  have hnode := hasNodeValue_of_isInvariant hD hz hf hN
  rw [hr] at hnode
  have : Nonempty (M.Simplex 4) := by
    obtain ⟨g, hg, -⟩ := mem_iUnion₂.1
      (T.toHomeomorph.symm (Classical.arbitrary X.carrier)).2
    obtain ⟨t, -⟩ := M.exists_simplex_four_superset hg
    exact ⟨t⟩
  obtain ⟨P, T', R, K, eP, eR, hap, hP, hjoin, hlk, hnum⟩ :=
    ChainMail.exists_levelModel_numberedPicture hmod e.symm
  have hn2 : Fintype.card (M.Simplex 2) = N.count := by simpa using Fintype.card_congr e
  have hm : 0 < N.count := by
    rw [← hn2]
    obtain ⟨ξ⟩ := ‹Nonempty (M.Simplex 4)›
    exact Fintype.card_pos_iff.2 ⟨Canon.CraneYetter.arcSimplex ξ 0⟩
  rw [eq_of_levelJoin hp hq hc hd hreg hnode hm hj htan hP hjoin hlk
      (by rw [Fintype.card_congr eR, Fintype.card_fin]) (hword hap (e.trans eP) eR hnum),
    ← CraneYetter.Bridge.eulerCharacteristic_combinatorialFourManifold hM oT,
    Canon.OrientedCombinatorialFourManifold.eulerCharacteristic_eq, ← hn2,
    Nat.card_eq_fintype_card]

end HandleCalculus.Inclusion

end
