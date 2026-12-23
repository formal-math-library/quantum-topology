/-
The four-dimensional field theory of a modular category is invertible and is the anomaly of the
Witten–Reshetikhin–Turaev theory: statement.
-/
import Canon.Bordism.Higher.BoundedManifold
import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.DBrane
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.DefectTQFT.RT.Theory
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.ExtendedSingular
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleTheory
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.SingularCompHom
import Canon.Manifold.OrientedBoundary
import Canon.FurtherNotions.AnomalousTheory
import Canon.PrTensor.RightRegular
import Canon.PrTensor.Scalar
import Canon.ReshetikhinTuraev.PairInvariant
import Canon.TensorCat.Modular
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Category.TopCat.Yoneda
import Canon.FurtherNotions.CoherentPresentation

/-!
# The anomaly theory of the Witten–Reshetikhin–Turaev theory

A modular category is a braided fusion category, so an object of the Morita 4-category `BrFus`
of braided fusion categories, which is fully dualizable; by the cobordism hypothesis it is the
value at the point of a 4-framed fully extended field theory, the framed field theory of the
category.  With the ribbon structure this theory is expected to descend to an oriented theory.

* `ReshetikhinTuraev.exists_isInvertibleTheory_isDBrane_isPairInvariant`: for the modular
  categories with a chosen square root `D` of the dimension, the assertion of Freed–Teleman and
  of Walker that the framed field theory is invertible and that, if it has an oriented descent,
  one is invertible and carries a boundary condition, a field theory relative to it, whose
  anomalous theory is the Witten–Reshetikhin–Turaev theory, normalised by `D`, and whose values on
  the compact oriented 4-manifolds with boundary are the Witten–Reshetikhin–Turaev invariants of
  the pairs of the boundary 3-manifold and the class of the 4-manifold.

The frame of the statement is that of the conjecture on the Crane–Yetter invariants
(`Canon.CraneYetter.Statements`).  The 4-category `BrFus` enters as a sub-4-category
`PrTensor.SubBrTens` of `BrTens` with `PrTensor.SubBrTens.IsBrFus`, through its presentations
`PrTensor.BrTensPresentation`: a model is a symmetric monoidal complete 4-fold Segal space with
a presentation as that sub-4-category.  A presentation names the cells of the model by those of
`BrFus`, the objects and the scalars alike.  The claims on the framed field theory are made for
every presentation of every model.  The claims on the numbers are made for every coherent
presentation (`Supplements.CoherentPresentation`), whose names compose as the functors and
transformations of `BrFus` do, that is strict at the unit
(`PrTensor.BrTensPresentation.IsStrictAtUnit`), so that scalars can be read.  For other names they
fail: an automorphism of `k`, applied to the names of the 4-morphisms alone, changes the numbers.

A modular category enters through its ind-completion, and the oriented bordisms as the bordisms with
a `(Y, ζ)`-structure for a classifying pair of the inclusion of `SO(4)` in `O(4)`
(`Bundle.IsClassifyingReduction`): the statement says that there is such a pair and makes its claims
for all of them.  An oriented descent of a framed field theory `Z₀` is a field theory on the
oriented bordisms that is a field theory of a homotopy fixed point of `SO(4)` whose underlying
framed field theory is in the path component of `Z₀`
(`HigherBord.PBordStrGamma.IsTheoryOfFixedPoint`, by the map of the cobordism hypothesis for
oriented manifolds, and `HigherCat.homotopyFixedPoints.forget`).  A field theory relative to an
oriented theory `Z` is given as a boundary condition for `Z` (`HigherBord.IsDBrane`), a symmetric
monoidal functor on the bordisms with coloured boundary whose restriction is `Z` up to equivalence.
Its arrow at the point (`HigherBord.HasBoundaryArrow`) is the modular category as a module over
itself (`PrTensor.CentralAlg.IsRightRegular`).  The 3-dimensional field theory on the boundary is
its anomalous theory (`FurtherNotions.anomalousTheory`), which lives on surfaces with a filling and on
bordisms with a bounding 4-manifold.  The Witten–Reshetikhin–Turaev theory lives on surfaces with a
Lagrangian subspace and on bordisms with an integer, which a filling and the signature of a bounding
4-manifold give (`FurtherNotions.FilledSurface.decorated`, `FurtherNotions.FilledCobordism.decorated`).  The
number that the boundary condition assigns to a pair is its value on the 4-manifold with its
boundary coloured, a scalar in the sense of `PrTensor.BrTensPresentation.IsScalarValue`, which reads
the scalars as the 4-fold loops at the unit object of the model.
-/

namespace ReshetikhinTuraev

open CategoryTheory Simplicial Opposite HigherCat
open scoped Manifold ContDiff

/-- **The four-dimensional field theory of a modular category is invertible and is the anomaly
of the Witten–Reshetikhin–Turaev theory** (Freed–Teleman, Walker; Brochier, Jordan and Snyder,
Section 1.5.4).  Let `k` be an algebraically closed field of characteristic zero.  The Morita
4-category `BrFus` of braided fusion categories exists as a sub-4-category of `BrTens`.  The
inclusion of `SO(4)` in `O(4)` has a classifying pair: a CW complex `Y` with a vector bundle `E`
of rank 4 with inner product and a weakly contractible principal `SO(4)`-bundle `P` over `Y`
mapping equivariantly to the orthonormal frames of `E`.

Let `S` be a sub-4-category of `BrTens` that is `BrFus`.  Then `S` has a model: a symmetric
monoidal complete 4-fold Segal space with a coherent presentation as `S`
(`Supplements.CoherentPresentation`), and one that is strict at the unit
(`PrTensor.BrTensPresentation.IsStrictAtUnit`).  Let `B` be any model and `C` a modular category
over `k` with twist `θ`.  The ind-completion of `C` exists as a braided tensor category in the
presentable setting: there are such a category `X` and a braided `k`-linear functor from `C` to `X`
that exhibits `X` as the ind-completion of `C`.  Every such `X` is an object of `S`, and:

* For every presentation `Q` of `B` as `S`, coherent or not, the object that `Q` assigns to `X` is a
  fully dualizable object of `B` (`HigherCat.IsFullyDualizable`), and some 4-framed fully extended
  field theory with values in `B` has a value at the point equivalent to it.  Every such theory, a
  framed field theory of `C`, is an invertible field theory: its values at all objects and at all
  morphisms of the framed bordism category are invertible
  (`HigherCat.symmMonoidalFun.IsInvertibleTheory`).
* Let `Q` be a coherent presentation of `B` as `S` that is strict at the unit, `D` a square root of
  the dimension of `C`, the normalisation of the Witten–Reshetikhin–Turaev theory of `C`, `Z₀` a
  framed field theory of `C` for the object that `Q` assigns to `X`, and `Y`, `E`, `P` a
  classifying pair of the inclusion of `SO(4)` in `O(4)`.  An oriented descent of `Z₀` is a
  field theory on the bordisms with an orientation, in the form of a `(Y, ζ)`-structure, whose
  homotopy fixed point of `SO(4)`, given by restriction along the frames of `P`, has its underlying
  framed field theory in the path component of `Z₀`.
  Under the hypothesis that `Z₀` has an oriented descent, it has an oriented descent `Z` that is
  invertible and has a boundary condition `Zb`, a field theory relative to `Z` on the bordisms
  with coloured boundary (`HigherBord.IsDBrane`), with three properties.
  First, `C` is on the boundary: at the frame of every point of `P`, the boundary condition `Zb` has
  as its arrow from the unit to its value at the point (`HigherBord.HasBoundaryArrow`) the
  1-morphism that `Q` assigns to a central algebra from the vector spaces to `X` that is `X` as a
  module over itself (`PrTensor.CentralAlg.IsRightRegular`).
  Second, the theory of `Zb` on the boundary is the Witten–Reshetikhin–Turaev theory: for some
  Reshetikhin–Turaev theory `R` of `C`, `θ` and `D` (`DefectTQFT.RTTheory`) the anomalous theory of
  `Zb` (`FurtherNotions.anomalousTheory`) is naturally isomorphic to `R`, read on surfaces with a
  filling and on bordisms with a bounding 4-manifold through the Lagrangian subspace of the filling
  and the signature of the 4-manifold.
  Third, let `W` be a compact oriented 4-manifold with boundary, and `M` a closed oriented
  3-manifold that is the oriented boundary of `W` by a map `j`.  Then the pair `(M, [W])` has
  a Witten–Reshetikhin–Turaev invariant `z` for `C`, `θ` and `D`
  (`ReshetikhinTuraev.IsPairInvariant`); the manifold `W` with its boundary coloured is a
  4-morphism of the bordisms with coloured boundary
  (`HigherBord.PBordStrBdryGamma.IsOrientedManifold`); and the value of `Zb` at every such
  4-morphism `p` is the scalar `z`: the 4-morphism `p` is closed, and `Zb` sends it to the
  4-dimensional endomorphism of the unit object of `B` that the presentation `Q` assigns to
  `z`.

The numbers are claimed for all coherent presentations and not for every one: an automorphism of
`k`, applied to the labels of the 4-morphisms alone, changes the numbers.

That an oriented descent exists is the hypothesis of the second part: the source expects the
ribbon structure to give one and builds none.  The framed theory leaves a descent free up
to a product with an invertible oriented theory with trivial underlying framed theory, such as
`W ↦ ν ^ χ(W)` or `W ↦ μ ^ σ(W)`, and such a product changes the numbers of the pairs for
general `ν` and `μ`.  So `Z` is the descent among these that is normalised as the anomaly of
the theory with root `D`.  The Witten–Reshetikhin–Turaev theory as a
theory relative to `Z` is the boundary condition `Zb`, an anomalous theory with anomaly `Z`.
It is compared with the Witten–Reshetikhin–Turaev theory as a whole, on surfaces and bordisms
without ribbons, and, as in the source, through the numbers of the pairs `(M, [W])`.
The scalar value asks the presentation `Q` to take its unit and the identities of the unit
from the unit part of `B` on the nose, which is why `Q` is strict at the unit.

Catalogue: qt-prop-the-4d-tft-of-a-modular-category-is-invertible-and-is-the-wr

Convention: C has a root D of its dimension. (2) is read as in BJS §1.5.4: Z upgrades to a relative theory, the theory of C on the boundary. Twists ν^χ μ^σ of an assumed descent and field automorphisms on labels change numbers: (2), (3) are claimed for one descent normalised by D and coherent labellings.
First proved or stated (we believe): Walker (2006), TQFTs [early incomplete draft]; Freed (2012), 4-3-2 8-7-6 [lecture, joint work with Teleman]; Brochier, Jordan, Safronov, Snyder (2021), Invertible braided tensor categories [framed invertibility]. -/
theorem exists_isInvertibleTheory_isDBrane_isPairInvariant (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] :
    let V := EuclideanSpace ℝ (Fin 4)
    let G := Matrix.rotationGroup 4
    let ι := Matrix.rotationGroup.inclusion 4
    (∃ S : PrTensor.SubBrTens k, S.IsBrFus) ∧
      (∃ (Y P : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
          (_ : Topology.CWComplex (Set.univ : Set Y)) (_ : TopologicalSpace P)
          (_ : MulAction G P) (_ : ContinuousSMul G P) (E : Y → Type)
          (_ : ∀ y, NormedAddCommGroup (E y)) (_ : ∀ y, InnerProductSpace ℝ (E y))
          (_ : TopologicalSpace (Bundle.TotalSpace V E)) (_ : FiberBundle V E)
          (_ : VectorBundle ℝ V E) (_ : IsContinuousRiemannianBundle V E)
          (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace),
          Bundle.IsClassifyingReduction (ι : G →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ) ∧
      ∀ S : PrTensor.SubBrTens k, S.IsBrFus →
        (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4)
          (Q : Supplements.CoherentPresentation S B), IsSymmetricMonoidalComplete B ∧
          PrTensor.BrTensPresentation.IsStrictAtUnit Q.toBrTensPresentation) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4) (C : Type 1) [Category.{0} C]
          [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
          [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), TensorCat.IsModular k θ →
          (∃ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
            (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
          ∀ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided] [I.Additive]
            [I.Linear k], PrTensor.IsIndCompletion I →
          ∃ hX : S.obj X,
          let F := symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B
          let IsFramedTheory : PrTensor.BrTensPresentation S B → F.Obj → Prop := fun Q Z₀ =>
            IsEquivalentObj (B.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z₀) (Q.obj ⟨X, hX⟩)
          (∀ Q : PrTensor.BrTensPresentation S B,
            IsFullyDualizable B (Q.obj ⟨X, hX⟩) ∧ (∃ Z₀, IsFramedTheory Q Z₀) ∧
              ∀ Z₀, IsFramedTheory Q Z₀ → symmMonoidalFun.IsInvertibleTheory Z₀) ∧
          ∀ Q : Supplements.CoherentPresentation S B,
            let L := Q.toBrTensPresentation
            ∀ (hQ : PrTensor.BrTensPresentation.IsStrictAtUnit L) (D : k),
            D ^ 2 = TensorCat.premodularDim k θ → ∀ Z₀, IsFramedTheory L Z₀ →
            ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y]
              [Topology.CWComplex (Set.univ : Set Y)] [TopologicalSpace P] [MulAction G P]
              [ContinuousSMul G P] (E : Y → Type) [∀ y, NormedAddCommGroup (E y)]
              [∀ y, InnerProductSpace ℝ (E y)] [TopologicalSpace (Bundle.TotalSpace V E)]
              [FiberBundle V E] [VectorBundle ℝ V E] [IsContinuousRiemannianBundle V E]
              (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace)
              (hφ : Bundle.IsClassifyingReduction
                (ι : G →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ),
              letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 4 B ι
              let Bord := HigherBord.PBordStrBdryGamma V E 4 4
              let FourMorphism :=
                ((Bord.obj (1 : ℕ)).obj (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌
              let T := (symmMonoidalFun (HigherBord.PBordStrGamma V E 4 4) B).Obj
              let IsDescent : T → Prop := fun Z =>
                ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
                    F.core) _⦋0⦌,
                  HigherBord.PBordStrGamma.IsTheoryOfFixedPoint ι E hφ Z h ∧
                    SSet.mapπ₀ (homotopyFixedPoints.forget _ _) (SSet.π₀.mk h) =
                      SSet.π₀.mk (X := F.core) Z₀
              (∃ Z', IsDescent Z') →
                ∃ Z : T, IsDescent Z ∧ symmMonoidalFun.IsInvertibleTheory Z ∧
                  ∃ Zb : (symmMonoidalFun Bord B).Obj,
                    HigherBord.IsDBrane Zb Z ∧
                    (∀ q : P, ∃ (A : PrTensor.CentralAlg (PrTensor.BrTensCat.vect k) X)
                      (hA : S.one A), A.IsRightRegular ∧ HigherBord.HasBoundaryArrow (n := 3) Zb _
                        (φ q).snd (L.one (X := ⟨_, S.obj_vect⟩) (Y := ⟨X, hX⟩) ⟨A, hA⟩)) ∧
                    (∃ (R : DefectTQFT.RTTheory k θ D)
                      (α : ∀ N, (FurtherNotions.anomalousTheory hφ hQ Zb).1.obj N ≅
                        R.obj (N.decorated C)),
                      ∀ N₀ N₁ (f : N₀ ⟶ N₁) (W : FurtherNotions.FilledCobordism f),
                        (FurtherNotions.anomalousTheory hφ hQ Zb).1.map f ≫ (α N₁).hom =
                          (α N₀).hom ≫ R.map (W.decorated C)) ∧
                    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
                      [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
                      [CompactSpace W] (oW : Manifold.Orientation (𝓡∂ 4) W)
                      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
                      [CompactSpace M] (oM : Manifold.Orientation (𝓡 3) M) (j : M → W),
                      oM.IsBoundary j oW →
                        ∃ z : k, IsPairInvariant k θ D oM j oW z ∧
                          (∃ p : FourMorphism,
                            HigherBord.PBordStrBdryGamma.IsOrientedManifold pr φ p W oW) ∧
                          ∀ p : FourMorphism,
                            HigherBord.PBordStrBdryGamma.IsOrientedManifold pr φ p W oW →
                              PrTensor.BrTensPresentation.IsScalarValue _ hQ Zb p z :=
  sorry

end ReshetikhinTuraev
