import Canon.Skein.Surface.DehnThurston
import Mathlib.Analysis.Convex.Contractible

noncomputable section

namespace SkeinSurfaceDehnThurston.PlaneWidening

open Set
open scoped Manifold

/-- A pants decomposition of the plane `ℂ` (model `𝓘(ℝ, ℂ)`): the empty family
(`ι = Empty`), maximal because `ℂ` is contractible, so every loop in it is nullhomotopic and no
admissible family has a curve. The plane is a surface of finite type (a sphere less one point)
that is not compact, so not the closed surface of genus `g > 1` that the source assumes.
DEGENERATE: the family is empty. A witness with a curve needs the field `maximal` on a surface
with essential loops; none is given here.
See more: fkl-dimension-trace, §3.6, unnumbered (pdf p. 12).
Catalogue: qt-def-pants-decomposition-2. -/
def planePantsDecomposition : PantsDecomposition 𝓘(ℝ, ℂ) ℂ where
  ι := Empty
  toFun := Empty.elim
  injective := fun p _ _ ↦ p.1.elim
  mem_interior := fun k ↦ k.elim
  not_nullhomotopic := fun k ↦ k.elim
  not_boundaryParallel := fun k ↦ k.elim
  not_peripheral := fun k ↦ k.elim
  not_isotopic := fun k ↦ k.elim
  maximal := fun L hL _ _ ↦ by
    have hnull : ∀ γ : C(Circle, ℂ), γ.Nullhomotopic := fun γ ↦ by
      simpa using (id_nullhomotopic ℂ).comp_left γ
    have : IsEmpty L.ι := ⟨fun k ↦ (hL k).1 (hnull _)⟩
    simp

/-- The type of pants decompositions of the plane is nonempty, and the plane is a
surface without boundary: `ℂ` has real dimension `2` and its boundary for `𝓘(ℝ, ℂ)` is empty.
See more: fkl-dimension-trace, §3.6, unnumbered (pdf p. 12).
Catalogue: qt-def-pants-decomposition-2. -/
theorem plane_surface_without_boundary :
    Nonempty (PantsDecomposition 𝓘(ℝ, ℂ) ℂ) ∧ Module.finrank ℝ ℂ = 2 ∧
      (𝓘(ℝ, ℂ)).boundary ℂ = ∅ :=
  ⟨⟨planePantsDecomposition⟩, Complex.finrank_real_complex,
    ModelWithCorners.Boundaryless.boundary_eq_empty⟩

/-- The assumption that the source makes and the declaration drops fails of the plane: `ℂ` is not
closed, closedness being an empty boundary with a compact surface; it is the compactness that
fails (`ℂ` is not compact).
See more: fkl-dimension-trace, §3.6, unnumbered (pdf p. 12).
Catalogue: qt-def-pants-decomposition-2. -/
theorem not_closed_plane : ¬(CompactSpace ℂ ∧ (𝓘(ℝ, ℂ)).boundary ℂ = ∅) :=
  fun h ↦ not_compactSpace_iff.2 inferInstance h.1

/-- The pants decomposition of the plane has no curve, so its number of curves is `3g - 3` for no
genus `g > 1`: it is no sequence `P = (P₁, …, P_{3g-3})` of the print.
See more: fkl-dimension-trace, §3.6, unnumbered (pdf p. 12).
Catalogue: qt-def-pants-decomposition-2. -/
theorem card_planePantsDecomposition_ne (g : ℕ) (hg : 1 < g) :
    Nat.card planePantsDecomposition.ι ≠ 3 * g - 3 := by
  have h0 : Nat.card planePantsDecomposition.ι = 0 := by
    show Nat.card Empty = 0
    simp
  omega

end SkeinSurfaceDehnThurston.PlaneWidening
