import Canon.Lemmas.HigherCat.VertexPower
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Powers of a line over the vertices of the first direction

A diagram in two directions restricts to the indices at `⦋0⦌` in the first direction, a line of
spaces.  The restriction has a right adjoint: at an index it is the power, by the vertices of the
entry in the first direction, of the line at the entry in the second.

## Main definitions

* `TangleGeneral.Values.lineIndex`: the indices at `⦋0⦌` in the first direction.
* `TangleGeneral.Values.linePowers`: the right adjoint of restriction to them, with
  `lineAdjunction`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- The indices at `⦋0⦌` in the first direction. -/
def lineIndex : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj b i := match i with
    | 0 => ⦋0⦌
    | 1 => b
  map f i := match i with
    | 0 => 𝟙 _
    | 1 => f
  map_id b := funext fun i ↦ by fin_cases i <;> rfl
  map_comp f g := funext fun i ↦ by
    fin_cases i
    · exact (Category.id_comp _).symm
    · rfl

/-- The map into an index from its second entry at a vertex of its first. -/
def lineVertex (K : Fin 2 → SimplexCategory) (v : Fin ((K 0).len + 1)) :
    lineIndex.obj (K 1) ⟶ K := fun i ↦ match i with
  | 0 => SimplexCategory.const ⦋0⦌ (K 0) v
  | 1 => 𝟙 _

/-- The vertices of the first direction are natural in the index. -/
theorem lineVertex_comp {K L : Fin 2 → SimplexCategory} (f : K ⟶ L) (v : Fin ((K 0).len + 1)) :
    lineVertex K v ≫ f = lineIndex.map (f 1) ≫ lineVertex L ((f 0).toOrderHom v) := by
  funext i
  fin_cases i
  · exact (SimplexCategory.const_comp _ _ _).trans (Category.id_comp _).symm
  · exact (Category.id_comp (f 1)).trans (Category.comp_id (f 1)).symm

/-- At an index at `⦋0⦌` in the first direction the vertex is the identity. -/
theorem lineVertex_line (b : SimplexCategory) (v : Fin 1) :
    lineVertex (lineIndex.obj b) v = 𝟙 _ := by
  funext i
  fin_cases i
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rfl

/-- Restriction of diagrams in two directions to the line at `⦋0⦌` in the first. -/
abbrev lineRestriction : Local.Diagram 2 ⥤ SimplicialObject SSet.{0} :=
  (Functor.whiskeringLeft _ _ _).obj lineIndex.op

/-- The powers of a line by the vertices of the first direction, as a diagram in two directions. -/
def linePowers : SimplicialObject SSet.{0} ⥤ Local.Diagram 2 where
  obj A :=
    { obj := fun K ↦ (vertexPower.obj (op (K.unop 0))).obj (A.obj (op (K.unop 1)))
      map := fun {K L} f ↦ (vertexPower.map (f.unop 0).op).app _ ≫
        (vertexPower.obj (op (L.unop 0))).map (A.map (f.unop 1).op)
      map_id := fun K ↦ vertexPower.hom_ext fun v ↦
        congrArg (vertexPower.π (op (K.unop 0)) _ v ≫ ·) (A.map_id _)
      map_comp := fun {K L M} f g ↦ vertexPower.hom_ext fun v ↦
        congrArg (vertexPower.π (op (K.unop 0)) _ ((f.unop 0).toOrderHom
          ((g.unop 0).toOrderHom v)) ≫ ·) (A.map_comp (f.unop 1).op (g.unop 1).op) }
  map {A B} φ :=
    { app := fun K ↦ (vertexPower.obj (op (K.unop 0))).map (φ.app (op (K.unop 1)))
      naturality := fun K L f ↦ vertexPower.hom_ext fun v ↦
        congrArg (vertexPower.π (op (K.unop 0)) _ ((f.unop 0).toOrderHom v) ≫ ·)
          (φ.naturality (f.unop 1).op) }

/-- A diagram maps to the powers of its line by its vertices in the first direction. -/
def lineUnit : 𝟭 (Local.Diagram 2) ⟶ lineRestriction ⋙ linePowers where
  app X :=
    { app := fun K ↦ vertexPower.lift _ fun v ↦ X.map (lineVertex K.unop v).op
      naturality := fun K L f ↦ vertexPower.hom_ext fun v ↦ by
        change X.map f ≫ X.map (lineVertex L.unop v).op =
          X.map (lineVertex K.unop ((f.unop 0).toOrderHom v)).op ≫
            X.map (lineIndex.map (f.unop 1)).op
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Quiver.Hom.unop_inj (lineVertex_comp f.unop v)) }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun K ↦ vertexPower.hom_ext fun v ↦ ?_)
    exact (φ.naturality (lineVertex K.unop v).op).symm

/-- The line of the powers of a line maps back to it by the single vertex. -/
def lineCounit : linePowers ⋙ lineRestriction ⟶ 𝟭 (SimplicialObject SSet.{0}) where
  app A :=
    { app := fun b ↦ vertexPower.π (op ⦋0⦌) (A.obj b) 0
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The powers over the vertices of the first direction are right adjoint to restriction to the
line. -/
def lineAdjunction : lineRestriction ⊣ linePowers where
  unit := lineUnit
  counit := lineCounit
  left_triangle_components X := by
    refine NatTrans.ext (funext fun b ↦ ?_)
    exact (congrArg (fun m ↦ X.map m.op) (lineVertex_line b.unop 0)).trans (X.map_id _)
  right_triangle_components A := by
    refine NatTrans.ext (funext fun K ↦ vertexPower.hom_ext fun v ↦ ?_)
    change vertexPower.π (op (K.unop 0)) (A.obj (op (K.unop 1)))
      ((SimplexCategory.const ⦋0⦌ (K.unop 0) v).toOrderHom 0) ≫ A.map (𝟙 _).op = _
    rw [op_id, A.map_id, Category.comp_id]
    rfl

end TangleGeneral.Values
