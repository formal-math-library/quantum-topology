/-
The product notation for the convolution of kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.KernelTransform

/-!
# The convolution product of kernels

Kernels `K` on `X × Y` and `L` on `Y × Z` have the convolution `L * K` on `X × Z`, in which `K` is
applied first.
-/

open CategoryTheory AlgebraicGeometry FurtherTheory EquivariantSheaf

noncomputable section

namespace StatementNotions.KernelProduct

/-- `D(X)` is a full subcategory of the derived category of coherent sheaves. -/
instance {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] :
    Category (BoundedDerived X) :=
  inferInstanceAs (Category (bounded X).FullSubcategory)

/-- The product `L * K` of kernels is their convolution. -/
instance {ι P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Z : GradedRingDiagram Q}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z] :
    HMul (BoundedDerived (Y.prod Z)) (BoundedDerived (X.prod Y)) (BoundedDerived (X.prod Z)) :=
  ⟨fun L K => (convolve L).obj K⟩

end StatementNotions.KernelProduct

end
