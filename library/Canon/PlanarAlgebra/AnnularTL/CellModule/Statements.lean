import Canon.PlanarAlgebra.AnnularTL.CellModule
import Canon.PlanarAlgebra.AnnularTL.Representation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statement: irreducible annular Temperley–Lieb representations and cell modules
-/

universe u

namespace AnnularTL

/-- **Irreducible annular Temperley–Lieb representations are quotients of Graham–Lehrer cell
modules.** Let `δ > 2` or `δ = 2cos(π/r)` with `r ≥ 3`, let `V` be an irreducible
finite-dimensional Hilbert representation of the unshaded annular category with `2m` points at
the object `m`, and let `k` be the least object with nonzero space. There are `z ≠ 0` and a
nonzero vector `ξ` at `k` such that for every `m ≥ k` the rule `D ↦ V(D) ξ` defines a surjective
map from the cell module `W_{2k,z}(2m)` to the space at `m` that commutes with the actions of the
affine Temperley–Lieb algebra.

Catalogue: qt-thm-w-irreducible-annular-temperleylieb-representation
First proved or stated (we believe): Graham, Lehrer (1998), The representation theory of affine Temperley–Lieb algebras; Jones (2001), The annular structure of subfactors. -/
theorem exists_cellModule_surjection (δ : ℝ)
    (hδ : 2 < δ ∨ ∃ r : ℕ, 3 ≤ r ∧ δ = 2 * Real.cos (Real.pi / r))
    (V : UnshadedRep.{u} δ)
    (hfin : V.IsFiniteDimensional) (hirr : V.IsIrreducible)
    (k : ℕ) (hk : V.HasLowestWeight k) :
    ∃ (z : ℂˣ) (ξ : V.space k), ξ ≠ 0 ∧ ∀ m, k ≤ m →
      ∃ f : CellModule (2 * k) z (2 * m) →ₗ[ℂ] V.space m,
        (∀ D : CellDiagram (2 * k) (2 * m),
          f (CellModule.classOf z D) = V.map ⟨D.diagram, trivial⟩ ξ) ∧
        Function.Surjective f ∧
        ∀ (a : AffineTL δ (2 * m)) (w : CellModule (2 * k) z (2 * m)),
          f (CellModule.rep δ (2 * k) z (2 * m) a w) = V.affineRep m a (f w) :=
  sorry

end AnnularTL
