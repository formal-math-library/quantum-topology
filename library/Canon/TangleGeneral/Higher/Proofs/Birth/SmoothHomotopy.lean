import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.TangleGeneral.Generation.Proofs.SmoothPart

/-!
# Homotopies between maps of families read smoothly

A continuous deformation of points which, at every smooth time, keeps families read smoothly
gives homotopic maps of the families read smoothly.  The time of a member of a cylinder is the
affine function of the values at the vertices.

## Main results

* `TangleGeneral.Higher.mk_eq_of_deformation`: the homotopy.
-/

open CategoryTheory Opposite HigherBord HigherCat
open HigherTangle.Bridge (cylinderMap ι₀_cylinderMap ι₁_cylinderMap)
open TangleGeneral.Generation (smoothPart)

noncomputable section

namespace TangleGeneral.Higher

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {q : C(X, E)} {r : C(Y, F)}

/-- The point of a member of a family read smoothly. -/
def smoothPoint {L : SimplexCategoryᵒᵖ} (x : (smoothPart q : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, X) :=
  x.1

/-- Members read smoothly with the same points are equal. -/
theorem smoothPoint_ext {L : SimplexCategoryᵒᵖ} {x y : (smoothPart q : SSet.{0}).obj L}
    (h : ∀ s, smoothPoint x s = smoothPoint y s) : x = y :=
  Subtype.ext (ContinuousMap.ext h)

/-- Faces take points at the image parameters. -/
theorem smoothPoint_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (x : (smoothPart q : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len) :
    smoothPoint ((smoothPart q : SSet.{0}).map φ x) s =
      smoothPoint x (ExtSimplex.map φ.unop.toOrderHom s) :=
  rfl

/-- A time given at the vertices. -/
def vertexTime {l : ℕ} (w : Fin (l + 1) → ℝ) : C(ExtSimplex l, ℝ) :=
  ⟨ExtSimplex.affine w, (ExtSimplex.isSmooth_affine w).continuous⟩

/-- **Maps of families read smoothly which are the ends of a deformation are homotopic**, when
the deformation at smooth times keeps families read smoothly. -/
theorem mk_eq_of_deformation (H : C(ℝ × X, Y))
    (hH : ∀ {l : ℕ} (x : C(ExtSimplex l, X)) (w : ExtSimplex l → ℝ),
      ExtSimplex.IsSmooth (fun s ↦ q (x s)) → ExtSimplex.IsSmooth w →
        ExtSimplex.IsSmooth fun s ↦ r (H (w s, x s)))
    (f g : (smoothPart q : SSet.{0}) ⟶ (smoothPart r : SSet.{0}))
    (hf : ∀ (L : SimplexCategoryᵒᵖ) (x : (smoothPart q : SSet.{0}).obj L) (s),
      smoothPoint (f.app L x) s = H (0, smoothPoint x s))
    (hg : ∀ (L : SimplexCategoryᵒᵖ) (x : (smoothPart q : SSet.{0}).obj L) (s),
      smoothPoint (g.app L x) s = H (1, smoothPoint x s)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  let G : ∀ L, (smoothPart q : SSet.{0}).obj L → (Fin (L.unop.len + 1) → ℝ) →
      (smoothPart r : SSet.{0}).obj L := fun L x w ↦
    ⟨(H.comp ((vertexTime w).prodMk (smoothPoint x)) : C(ExtSimplex L.unop.len, Y)),
      hH (smoothPoint x) (ExtSimplex.affine w) x.2 (ExtSimplex.isSmooth_affine w)⟩
  have hG : ∀ L x w s, smoothPoint (G L x w) s = H (ExtSimplex.affine w s, smoothPoint x s) :=
    fun _ _ _ _ ↦ rfl
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (x : (smoothPart q : SSet.{0}).obj L)
      (w : Fin (L.unop.len + 1) → ℝ), (smoothPart r : SSet.{0}).map φ (G L x w) =
        G L' ((smoothPart q : SSet.{0}).map φ x) (w ∘ φ.unop.toOrderHom) := by
    intro L L' φ x w
    refine smoothPoint_ext fun s ↦ ?_
    rw [smoothPoint_map, hG, hG, smoothPoint_map, ExtSimplex.affine_map]
  refine HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap G hn
      h₀ := ι₀_cylinderMap G hn fun L x ↦ smoothPoint_ext fun s ↦ ?_
      h₁ := ι₁_cylinderMap G hn fun L x ↦ smoothPoint_ext fun s ↦ ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  · rw [hG, ExtSimplex.affine_zero]
    exact (hf L x s).symm
  · rw [hG, ExtSimplex.affine_one]
    exact (hg L x s).symm

end TangleGeneral.Higher

end
