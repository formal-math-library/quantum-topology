import Canon.Published2.LongManifold.BoundedCuts
import Canon.Published2.LongManifold.Cuts.Sanity
import Canon.Published2.LongManifold.Levels

/-!
# Tests for the simplicial space of long manifolds with cuts

The line with its cuts is straight, the parabola with its cuts is not. The simplicial space is the
nerve of a sheaf of posets: a chain of cuts of the same manifolds is the same as a family with all
these cuts. Faces omit cuts, in the direction of the cuts, and restrict the family, in the direction
of the parameter.
-/

namespace Published2.LongManifold.LevelsSanity

open Bundle CategoryTheory CobordismProgram CutsSanity HigherBord Opposite Simplicial
  StructuredFamilySanity

noncomputable section

/-- The line with its cuts is straight, the parabola with its cuts is not. -/
theorem mem_straightCutsLevel {p : ℕ} (l : ℕ) (c : Fin (p + 1) → ℝ) (hc : Monotone c) :
    (show (longCutsLevel (Fin 1 → ℝ) (R 1) 1 p) _⦋l⦌ from lineCuts l c hc) ∈
        (straightCutsLevel (Fin 1 → ℝ) (R 1) 1 p).obj (op ⦋l⦌) ∧
      (show (longCutsLevel (Fin 1 → ℝ) (R 1) 1 1) _⦋1⦌ from cupCuts) ∉
        (straightCutsLevel (Fin 1 → ℝ) (R 1) 1 1).obj (op ⦋1⦌) :=
  isStraight_lineCuts c hc

section General

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p : ℕ}

/-- The operators of the simplicial set pull the families back. -/
theorem longCutsLevel_map {l m : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌) (W : LongCuts F E d p l) :
    (longCutsLevel F E d p).map f.op W = W.spatial f.toOrderHom :=
  rfl

/-- The simplicial space is the nerve of the sheaf of posets of long manifolds with one cut: a
simplex is determined by its vertices, which can be the elements of any chain. -/
theorem exists_vertices_iff {l : ℕ} (c : Fin (p + 1) → LongCuts F E d 0 l) :
    (∃! W : ((longCuts F E d).obj (op ⦋p⦌)) _⦋l⦌, ∀ i,
      ((longCuts F E d).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op).app (op ⦋l⦌) W = c i) ↔
        ∀ i j, i ≤ j → Precedes (c i) (c j) :=
  exists_reindex_iff c

/-- A simplex is straight when its vertices are. -/
theorem isStraight_iff {l : ℕ} (W : LongCuts F E d p l) :
    W ∈ (straightCutsLevel F E d p).obj (op ⦋l⦌) ↔ ∀ i : Fin (p + 1),
      ((longCuts F E d).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op).app (op ⦋l⦌) W ∈
        (straightCutsLevel F E d 0).obj (op ⦋l⦌) :=
  ⟨fun h i _ => h i, fun h i => h i 0⟩

variable (F E d) in
/-- The straight long manifolds are a simplicial subspace. -/
def inclusion : straightCuts F E d ⟶ longCuts F E d where
  app P := (straightCutsLevel F E d P.unop.len).ι
  naturality _ _ _ := rfl

/-- The families of objects of the cobordism category are vertices of the simplicial space of
straight long manifolds. -/
theorem exists_vertex_eq_cylinder {l : ℕ} (A : CobObj F E d l) :
    ∃ W : ((straightCuts F E d).obj (op ⦋0⦌)) _⦋l⦌,
      W.1.graph = A.cylinder ∧ W.1.cut 0 = A.time := by
  obtain ⟨W, h, h', hW⟩ := exists_isStraight_cylinder A
  exact ⟨⟨W, hW⟩, h, h'⟩

variable (F E d p) in
/-- The long manifolds in `ℝ^N × ℝ` form a simplicial subset. -/
def ofBounded (N : ℕ) : boundedCutsLevel F E d N p ⟶ longCutsLevel F E d p where
  app _ := TypeCat.ofHom BoundedCuts.toLongCuts
  naturality _ _ _ := rfl

/-- Different families in `ℝ^N × ℝ` are different families in `ℝ^∞ × ℝ`. -/
theorem ofBounded_injective (N l : ℕ) :
    Function.Injective ((ofBounded F E d p N).app (op ⦋l⦌)) := fun _ _ h =>
  BoundedCuts.ext (congrArg LongCuts.graph h) (congrArg LongCuts.cut h)

end General

/-- The faces of the line with three cuts omit one of them. -/
theorem face_lineCuts (l : ℕ) (i : Fin 3) :
    ((longCuts (Fin 1 → ℝ) (R 1) 1).δ i).app (op ⦋l⦌)
      (lineCuts l (fun j : Fin 3 => (j : ℝ)) fun _ _ h => Nat.cast_le.2 h) =
      lineCuts l (fun j : Fin 2 => ((i.succAbove j : Fin 3) : ℝ)) fun _ _ h =>
        Nat.cast_le.2 (i.strictMono_succAbove.monotone h) :=
  rfl

/-- The faces of the straight line with three cuts omit one of them. -/
theorem face_straight (l : ℕ) (i : Fin 3) :
    (((straightCuts (Fin 1 → ℝ) (R 1) 1).δ i).app (op ⦋l⦌)
      ⟨lineCuts l (fun j : Fin 3 => (j : ℝ)) fun _ _ h => Nat.cast_le.2 h,
        (isStraight_lineCuts _ _).1⟩).1 =
      lineCuts l (fun j : Fin 2 => ((i.succAbove j : Fin 3) : ℝ)) fun _ _ h =>
        Nat.cast_le.2 (i.strictMono_succAbove.monotone h) :=
  rfl

/-- The faces in the direction of the parameter restrict the family to the faces of the simplex: the
ends of a path of manifolds with a cut can be different. -/
theorem exists_face_ne : ∃ W : (longCutsLevel ℝ (Trivial Unit ℝ) 1 0) _⦋1⦌,
    (longCutsLevel ℝ (Trivial Unit ℝ) 1 0).δ 0 W ≠
      (longCutsLevel ℝ (Trivial Unit ℝ) 1 0).δ 1 W := by
  let W : LongCuts ℝ (Trivial Unit ℝ) 1 0 1 :=
    ⟨∅, .empty _, fun _ s => s.1 0, fun _ => ⟨_, contDiff_apply ℝ ℝ 0, fun _ => rfl⟩,
      fun _ _ _ _ => le_rfl, fun _ _ => by simp, fun _ _ h => h.elim⟩
  refine ⟨W, fun h => ?_⟩
  have h1 : (W.spatial ⇑(SimplexCategory.δ (0 : Fin 2)).toOrderHom).cut 0 (ExtSimplex.vertex 0) =
      (W.spatial ⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom).cut 0 (ExtSimplex.vertex 0) :=
    congrArg (fun V : LongCuts ℝ (Trivial Unit ℝ) 1 0 0 => V.cut 0 (ExtSimplex.vertex 0)) h
  change (ExtSimplex.map _ (ExtSimplex.vertex 0)).1 0 =
    (ExtSimplex.map _ (ExtSimplex.vertex 0)).1 0 at h1
  rw [ExtSimplex.map_vertex, ExtSimplex.map_vertex] at h1
  exact zero_ne_one h1

/-- The face `i` of an edge is the other vertex. -/
theorem succAbove_eq_rev (i : Fin 2) (j : Fin 1) : i.succAbove j = i.rev := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The faces of a path of long manifolds are its ends, each opposite to the omitted vertex. -/
theorem face_path (W : LongCuts ℝ (Trivial Unit ℝ) 1 0 1) (i : Fin 2) :
    (longCutsLevel ℝ (Trivial Unit ℝ) 1 0).δ i W = W.spatial fun _ => i.rev :=
  congrArg W.spatial (funext (succAbove_eq_rev i))

/-- The faces of a long manifold with two cuts forget one cut and keep the other. -/
theorem face_pair (W : LongCuts ℝ (Trivial Unit ℝ) 1 1 0) (i : Fin 2) :
    ((longCuts ℝ (Trivial Unit ℝ) 1).δ i).app (op ⦋0⦌) W = W.reindex (OrderHom.const _ i.rev) :=
  congrArg W.reindex (OrderHom.ext _ _ (funext (succAbove_eq_rev i)))

/-- The faces of a straight long manifold with two cuts forget one cut and keep the other. -/
theorem face_straightPair (W : ((straightCuts ℝ (Trivial Unit ℝ) 1).obj (op ⦋1⦌)) _⦋0⦌)
    (i : Fin 2) : (((straightCuts ℝ (Trivial Unit ℝ) 1).δ i).app (op ⦋0⦌) W).1 =
      LongCuts.reindex (OrderHom.const _ i.rev) W.1 :=
  congrArg (LongCuts.reindex · W.1) (OrderHom.ext _ _ (funext (succAbove_eq_rev i)))

/-- A long manifold that is a product near its first cut need not be straight. -/
theorem exists_notMem_straightCutsLevel : ∃ W : LongCuts ℝ (Trivial Unit ℝ) 1 1 0,
    IsCylindricalAt W.graph (W.cut 0) ∧
      W ∉ (straightCutsLevel ℝ (Trivial Unit ℝ) 1 1).obj (op ⦋0⦌) :=
  exists_isCylindricalAt_not_isStraight

end

end Published2.LongManifold.LevelsSanity
