/-
Tests for the convolution product of kernels.
-/
import Canon.Lemmas.StatementNotions.CautisKamnitzer.TangleKernelModules
import Canon.StatementNotions.KernelProduct

/-!
# Tests for the convolution product of kernels

The product is associative, the kernel of the identity is a unit for it, and the transform of a
product is the composite of the transforms, that of the right factor first.
-/

namespace StatementNotions.KernelProductSanity

open CategoryTheory AlgebraicGeometry FurtherTheory EquivariantSheaf

variable {ι κ P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] [Preorder P] [Preorder Q]

theorem nonempty_mul_assoc_iso {X : GradedRingDiagram P}
    {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Z : GradedRingDiagram {s : Finset κ // s.Nonempty}} {W : GradedRingDiagram Q}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothProjective Z] [IsSmoothVariety W]
    (K : BoundedDerived (X.prod Y)) (L : BoundedDerived (Y.prod Z))
    (M : BoundedDerived (Z.prod W)) : Nonempty (M * (L * K) ≅ M * L * K) :=
  ⟨convolveAssocIso K L M⟩

theorem nonempty_transform_mul_iso {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram {s : Finset κ // s.Nonempty}} {Z : GradedRingDiagram Q}
    [IsSmoothProjective X] [IsSmoothProjective Y] [IsSmoothVariety Z]
    (K : BoundedDerived (X.prod Y)) (L : BoundedDerived (Y.prod Z)) :
    Nonempty (transform (L * K) ≅ transform K ⋙ transform L) :=
  ⟨transformConvolveIso K L⟩

theorem nonempty_diagonalKernel_mul_iso {N a n : ℕ} {s : ℤ} {w : Fin 2 → ℤ} {ha : a ≤ N}
    (hn : n ≤ N) (K : BoundedDerived ((CautisKamnitzer.chartDiagram ha (-2 * s) w).prod
      (CautisKamnitzer.chartDiagram hn (-2 * s) w))) :
    Nonempty (TangleKernel.diagonalKernel s w hn * K ≅ K) :=
  CautisKamnitzer.nonempty_convolve_diagonalKernel_iso hn K

end StatementNotions.KernelProductSanity
