/-
Values of the nodes of a handle decomposition.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue

/-!
# Values of nodes

The value of a node of an oriented four-manifold is that of its level with the framed attaching
circles of the 2-handles, with one weight on every circle, normalised by a factor for every circle
and a factor for every 1-handle, these being counted by the nullity of the linking matrix.

## Main definitions

* `HandleCalculus.HasNodeValue`: a node has the value.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The number of 1-handles read on a surgery link of the level: the nullity of its linking
matrix. -/
def oneHandleCount (F : SpatialFramedLink) : ℕ :=
  F.numComponents - (F.sigmaPos + F.sigmaNeg)

/-- The two indices of a link add up to at most the number of its components. -/
theorem sigmaPos_add_sigmaNeg_le (F : SpatialFramedLink) :
    F.sigmaPos + F.sigmaNeg ≤ F.numComponents :=
  ((Canon.IntegralForm.sigPos_add_sigPos_neg_eq_rank F.isSymm_linkingMatrix).trans_le
    (Matrix.rank_le_card_width _)).trans_eq (Fintype.card_fin _)

/-- A link with zero linking matrix has no positive and no negative index. -/
theorem sigmaPos_add_sigmaNeg_eq_zero {F : SpatialFramedLink} (h : F.linkingMatrix = 0) :
    F.sigmaPos + F.sigmaNeg = 0 :=
  (Canon.IntegralForm.sigPos_add_sigPos_neg_eq_rank F.isSymm_linkingMatrix).trans
    (by rw [h, Matrix.rank_zero])

/-- The node `N` of `(M, o)` has the value `z` for the weight `u` on the circles and the factors
`c` of a circle beyond the 1-handles and `r` of a 1-handle: the value of the level with the
circles, divided by `c ^ (count - n) * r ^ n` for `n` 1-handles, is `z`. -/
def HasNodeValue (u : SimpleClass C → k) (c r : k) (N : Cerf.Node M)
    (o : Manifold.Orientation (𝓡 4) M) (z : k) : Prop :=
  ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M)
    (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier) (F K : SpatialFramedLink)
    (e : Fin N.count ≃ Fin K.numComponents),
    IsLevelCopy N o Y j ∧ (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) ∧
      IsPairPresentation Y T F K e ∧
      z = pairValue k F K (fun _ => u) /
        (c ^ ((N.count : ℤ) - oneHandleCount F) * r ^ oneHandleCount F)

end HandleCalculus

end
