import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueMorphisms
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas

/-!
# The frame of gluing along the first direction

Gluing is done on points with two added top elements, the shared vertex and the new one. Renaming
these as the last two points of `[a + 1]` loses nothing. The rows of two planes which agree over
the shared vertex glue to Morita collages with exactly these restrictions, and a plane with Morita
rows whose two restrictions are Morita is Morita as soon as universality of columns passes
through the shared vertex.

## Main results

* `Plane.exists_glued_rows`: the rows of a glued plane.
* `Plane.isMorita_of_sides`: the Morita condition of a glued plane.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' I : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder I]

namespace Plane

variable {f : P' →o P} {f' : P →o P'} {e : Q' →o Q} {e' : Q →o Q'}

/-- Restriction along monotone maps with one-sided inverses is undone by these. -/
theorem restrict_restrict_of_comp_eq_id (hf : f.comp f' = OrderHom.id)
    (he : e.comp e' = OrderHom.id) (A : Plane k P Q) :
    (A.restrict f e).restrict f' e' = A := by
  rw [restrict_restrict, hf, he]
  rfl

/-- The junction of a plane on a chain with a last point, as a plane on one point. -/
abbrev atTop (B : Plane k (WithTop I) Q) : Plane k PUnit.{1} Q :=
  B.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) OrderHom.id

/-- The first point of a plane on two points, as a plane on one point. -/
abbrev atFirst (K : Plane k (WithTop PUnit.{1}) Q) : Plane k PUnit.{1} Q :=
  K.restrict (OrderHom.const PUnit.{1} ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) OrderHom.id

/-- The rows of two Morita planes agreeing over the shared point glue to Morita collages. -/
theorem exists_glued_rows {B : Plane k (WithTop I) Q} (hB : B.IsMorita)
    {K : Plane k (WithTop PUnit.{1}) Q} (hK : K.IsMorita) (h : K.atFirst = B.atTop) :
    ∃ R : ∀ p q : Q, p ≤ q → Collage k (WithTop (WithTop I)),
      ∀ p q g, (R p q g).IsMoritaDiagram ∧ (R p q g).restrict (Tail.oldPoints I) = B.row p q g ∧
        (R p q g).restrict (Tail.lastPoints I) = K.row p q g := by
  choose R hR using fun p q g ↦ Collage.exists_glue (hB.row p q g) (hK.row p q g)
    (congrArg (fun A : Plane k PUnit.{1} Q ↦ A.row p q g) h)
  exact ⟨R, hR⟩

/-- A plane on a chain with two added last points is Morita if its rows and its restrictions to
both sides are, and columns through the shared point stay universal. -/
theorem isMorita_of_sides {A : Plane k (WithTop (WithTop I)) Q}
    (hrow : ∀ p q g, (A.row p q g).IsMoritaDiagram)
    (hold : (A.restrict (Tail.oldPoints I) OrderHom.id).IsMorita)
    (hlast : (A.restrict (Tail.lastPoints I) OrderHom.id).IsMorita)
    (through : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l),
      (A.col i j h).IsMoritaDiagram → (A.col j l h').IsMoritaDiagram →
        (A.col j j le_rfl).IsMoritaDiagram → (A.col i l (h.trans h')).IsMoritaDiagram) :
    A.IsMorita where
  row := hrow
  col i j h := by
    have hJ : (A.col (((⊤ : WithTop I) : WithTop (WithTop I))) ⊤ le_top).IsMoritaDiagram :=
      hlast.col ((PUnit.unit : PUnit.{1}) : WithTop PUnit) ⊤ le_top
    exact match i, j, h with
      | some x, some y, h => hold.col x y (WithTop.coe_le_coe.1 h)
      | some x, none, _ =>
        through (WithTop.coe_le_coe.2 le_top) le_top (hold.col x ⊤ le_top) hJ (hold.col ⊤ ⊤ le_rfl)
      | none, none, _ => hlast.col ⊤ ⊤ le_rfl
      | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- The renaming of a plane on two added top elements to `[a + 1]`. -/
abbrev ofSpine {a : ℕ} (A : Plane k (WithTop (WithTop (Fin a))) Q) : Plane k (Fin (a + 2)) Q :=
  A.restrict (spinePoints a) OrderHom.id

/-- The front of a renamed plane is the renamed side of the old points. -/
theorem restrict_frontPoints_ofSpine {a : ℕ} (A : Plane k (WithTop (WithTop (Fin a))) Q) :
    A.ofSpine.restrict (frontPoints a) OrderHom.id =
      (A.restrict (Tail.oldPoints (Fin a)) OrderHom.id).restrict (topLast a) OrderHom.id := by
  have e : (spinePoints a).comp (frontPoints a) =
      (Tail.oldPoints (Fin a)).comp (topLast a) := by
    ext i : 2
    change (topLast a).withTopMap (topLast (a + 1) i.castSucc) = _
    rw [topLast_castSucc]
    rfl
  rw [ofSpine, restrict_restrict, restrict_restrict, e]

/-- The last edge of a renamed plane is the renamed side of the last points. -/
theorem restrict_backPoints_ofSpine {a : ℕ} (A : Plane k (WithTop (WithTop (Fin a))) Q) :
    A.ofSpine.restrict (backPoints a) OrderHom.id =
      (A.restrict (Tail.lastPoints (Fin a)) OrderHom.id).restrict edgePoints OrderHom.id := by
  have e : (spinePoints a).comp (backPoints a) =
      (Tail.lastPoints (Fin a)).comp edgePoints := by
    ext i : 2
    fin_cases i
    · change (topLast a).withTopMap (topLast (a + 1) (Fin.last a).castSucc) = _
      rw [topLast_castSucc]
      exact congrArg WithTop.some (topLast_last a)
    · change (topLast a).withTopMap (topLast (a + 1) (Fin.last (a + 1))) = _
      rw [topLast_last]
      rfl
  rw [ofSpine, restrict_restrict, restrict_restrict, e]

/-- Planes on `[a]` and `[1]` which agree at the shared vertex agree after renaming. -/
theorem atFirst_eq_atTop {a : ℕ} {x : Plane k (Fin (a + 1)) Q} {y : Plane k (Fin 2) Q}
    (h : x.restrict (lastVertexPoint a) OrderHom.id =
      y.restrict firstVertexPoint OrderHom.id) :
    (y.restrict ofEdgePoints OrderHom.id).atFirst =
      (x.restrict (ofTopLast a) OrderHom.id).atTop :=
  (congrArg (fun A : Plane k (Fin 1) Q ↦
    A.restrict (OrderHom.const PUnit.{1} (0 : Fin 1)) OrderHom.id) h).symm

/-- A gluing over two added top elements, renamed, has the given front and last edge. -/
theorem ofSpine_sides {a : ℕ} {x : Plane k (Fin (a + 1)) Q} {y : Plane k (Fin 2) Q}
    {A : Plane k (WithTop (WithTop (Fin a))) Q}
    (hx : A.restrict (Tail.oldPoints (Fin a)) OrderHom.id = x.restrict (ofTopLast a) OrderHom.id)
    (hy : A.restrict (Tail.lastPoints (Fin a)) OrderHom.id =
      y.restrict ofEdgePoints OrderHom.id) :
    A.ofSpine.restrict (frontPoints a) OrderHom.id = x ∧
      A.ofSpine.restrict (backPoints a) OrderHom.id = y :=
  ⟨by rw [restrict_frontPoints_ofSpine, hx,
      restrict_restrict_of_comp_eq_id (ofTopLast_comp_topLast a) rfl],
    by rw [restrict_backPoints_ofSpine, hy,
      restrict_restrict_of_comp_eq_id ofEdgePoints_comp_edgePoints rfl]⟩

end Plane

end BraidedDualizability.BrTensModel

end
