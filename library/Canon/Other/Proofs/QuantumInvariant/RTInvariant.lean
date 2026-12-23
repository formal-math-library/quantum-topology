import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# The Reshetikhin–Turaev invariant of closed oriented three-manifolds

A sliced diagram of a surgery link, its strands labelled by the components, is evaluated in a
ribbon category for every colouring of the components by simple objects; the weighted sum, with
the signature correction, is the value of the Reshetikhin–Turaev invariant at that presentation.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

/-- The labels `0, …, m - 1` on the strands of a closed sliced diagram are those of the components
of the link drawn by it: this link has `m` components and every label occurs on some strand. As
labels are constant along strands, components and labels then correspond one to one. -/
def SlicedTangle.IsComponentLabelled {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []) : Prop :=
  d.linkDiagram.numComponents = m ∧ ∀ i : Fin m, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i

section Weighted

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Finite (SimpleClass C)]

/-- The weighted sum of a closed diagram labelled by the components of its link: over all colourings
of these components by classes of simple objects, the product of the dimensions of the chosen
objects times the scalar to which the coloured diagram evaluates.


-/
noncomputable def colouringSum {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] [])
    (_hd : d.IsComponentLabelled) : k :=
  ∑ f : Fin m → SimpleClass C, (∏ i, qdim k (f i).rep) *
    endScalar k (X := 𝟙_ C)
      (d.eval (fun i => (f i).rep) (SlicedTangle.noCouponMap fun i => (f i).rep))

end Weighted

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)]

/-- The number that the Reshetikhin–Turaev formula gives to a framed link `L` and a diagram of
it labelled by its `m` components: the weighted sum, times `D ^ (-m - 1)`, times `(p⁻ / D) ^ σ`,
where `σ` is the signature of the linking matrix of `L` and `p⁻` the Gauss sum of the inverse
twists. -/
noncomputable def reshetikhinTuraevFormula [IsFusionCategory k C] (D : k)
    (L : SpatialFramedLink) {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] [])
    (hd : d.IsComponentLabelled) : k :=
  (D ^ (m + 1))⁻¹ * (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
    colouringSum k C d hd

/-- The Reshetikhin–Turaev invariant of a modular category `C` with a square root `D` of its
dimension, as a relation between a closed oriented three-manifold and a number: for some surgery
presentation of the manifold by a framed link and some diagram of that link labelled by its
components, the number is the value of the formula at the signature of the linking matrix.


-/
def IsReshetikhinTuraevValue [IsModularCategory k C] (D : k) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) (x : k) : Prop :=
  D ^ 2 = sphericalDim k C ∧
    ∃ (L : SpatialFramedLink) (m : ℕ)
      (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] [])
      (hd : d.IsComponentLabelled),
      L.IsSurgeryPresentation o ∧ d.linkDiagram.RepresentsFramed L ∧
      x = reshetikhinTuraevFormula k C D L d hd

end Canon
