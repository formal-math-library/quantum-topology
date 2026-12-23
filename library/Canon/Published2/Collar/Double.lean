/-
The double of a compact oriented manifold with boundary.
-/
import Canon.Published2.Collar.GluedManifold

/-!
# The double of a manifold with boundary

Two copies of a compact manifold with boundary, glued along the boundary by the identity, form a
closed manifold, the double.  The double of an oriented manifold `A` is oriented as `A ∪ (-A)`.

## Main definition

* `Published2.Collar.double ha`: the double of the manifold with interior `A` and boundary collar
  `a`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Collar

variable {E₁ H₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {oF : Manifold.Orientation J₁ F} {n : ℕ}
  {A : Type} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] {oA : Manifold.Orientation (𝓡 n) A}

omit [T2Space A] in
/-- A collar of the boundary is one for the reversed orientations. -/
private theorem isBoundaryCollar_neg {a : F × ℝ → A} (ha : IsBoundaryCollar oF oA a) :
    IsBoundaryCollar (-oF) (-oA) a := by
  refine ⟨isCollarOfEnd_iff.2 ⟨(isCollarOfEnd_iff.1 ha.1).1, ?_⟩, ha.2⟩
  rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.preserves_neg_neg_iff.2 (isCollarOfEnd_iff.1 ha.1).2

/-- The **double** of a compact oriented manifold with boundary `F`, given by its interior `A` and a
collar `a` of its boundary: the closed oriented manifold `A ∪ (-A)` obtained from two copies of it,
the second one with the opposite orientation, by gluing them along `F` by the identity.

See more: turaev-surgery-formula-torsions-sw p.18 ; freedman-walker-wang p.10
Convention: the manifold is given without its boundary; the first copy keeps its orientation. -/
def double {a : F × ℝ → A} (ha : IsBoundaryCollar oF oA a) : BordismB.ClosedOrientedManifold n :=
  gluedManifold ha (isBoundaryCollar_neg ha) (Diffeomorph.refl J₁ F ∞)
    (Manifold.Orientation.reverses_neg_iff.2 (Manifold.Orientation.preserves_diffeomorph_refl oF))

end Published2.Collar
