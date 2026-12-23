import Canon.Published2.LongManifold.BoundedCuts
import Canon.Published2.LongManifold.Cuts.Sanity

/-!
# Tests for the simplicial space of long manifolds with cuts in one Euclidean space

The line lies in `ℝ^0 × ℝ`, the parabola in `ℝ^1 × ℝ` and not in `ℝ^0 × ℝ`. A single long manifold
lies in `ℝ^N × ℝ` for some `N`. Faces omit cuts and degeneracies repeat them, in the direction of
the cuts, and restrict the family, in the direction of the parameter.
-/

namespace Published2.LongManifold.BoundedCutsSanity

open Bundle CategoryTheory CobordismProgram CutsSanity HigherBord Opposite Simplicial
  StructuredFamilySanity

noncomputable section

/-- The line with its cuts lies in `ℝ^0 × ℝ`. -/
def boundedLine {p : ℕ} (l : ℕ) (c : Fin (p + 1) → ℝ) (hc : Monotone c) :
    BoundedCuts (Fin 1 → ℝ) (R 1) 1 0 p l where
  toLongCuts := lineCuts l c hc
  coordinate_eq_zero _ hz i _ := congrFun hz.1 i

/-- In `ℝ^1 × ℝ` there is one coordinate beside the time. -/
theorem coordinate_eq_zero (W : BoundedCuts ℝ (Trivial Unit ℝ) 1 1 0 0) :
    ∀ z ∈ W.graph, ∀ i ≠ 0, z.1.1.1 i = 0 :=
  fun z hz i hi => W.coordinate_eq_zero z hz i (Nat.one_le_iff_ne_zero.2 hi)

/-- The parabola with its cuts lies in `ℝ^N × ℝ` exactly for `N ≥ 1`. -/
theorem exists_cupCuts_iff (N : ℕ) :
    (∃ W : BoundedCuts (Fin 1 → ℝ) (R 1) 1 N 1 1, W.toLongCuts = cupCuts) ↔ 1 ≤ N := by
  constructor
  · rintro ⟨W, hW⟩
    by_contra! h
    have := W.coordinate_eq_zero ((((extendZero 1 fun _ => 1), (fun _ => 1), ExtSimplex.vertex 0),
      (extendZero 1 fun _ => 0, fun _ => 0)), pt fun _ => 0)
      (hW ▸ ⟨1, 0, rfl, by simp [graphTime], rfl, by simp, rfl⟩) 0 (by omega)
    simp [extendZero] at this
  · intro h
    refine ⟨⟨cupCuts, ?_⟩, rfl⟩
    rintro z ⟨u, v, h1, -⟩ i hi
    rw [h1, extendZero, dif_neg (by omega)]

section General

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d N p : ℕ}

/-- A single long manifold with cuts lies in `ℝ^N × ℝ` for some `N`. -/
theorem exists_toLongCuts_eq (W : LongCuts F E d p 0) :
    ∃ (N : ℕ) (V : BoundedCuts F E d N p 0), V.toLongCuts = W := by
  obtain ⟨U, -, hs, r, M, f, -, -, hG⟩ := W.isFamily (ExtSimplex.vertex 0)
  refine ⟨r, ⟨W, fun z hz i hi => ?_⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hG.ge ⟨hz, show z.1.1.2.2 ∈ U by rwa [ExtSimplex.eq_vertex_zero z.1.1.2.2]⟩
  exact dif_neg (not_lt.2 hi)

/-- The operators of the simplicial set pull the families back. -/
theorem boundedCutsLevel_map {l m : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌)
    (W : BoundedCuts F E d N p l) :
    ((boundedCutsLevel F E d N p).map f.op W : BoundedCuts F E d N p m).toLongCuts =
      W.spatial f.toOrderHom :=
  rfl

end General

/-- The faces in the direction of the parameter restrict the family to the faces of the simplex:
the ends of a path of manifolds with a cut can be different. -/
theorem exists_face_ne : ∃ W : (boundedCutsLevel ℝ (Trivial Unit ℝ) 1 0 0) _⦋1⦌,
    (boundedCutsLevel ℝ (Trivial Unit ℝ) 1 0 0).δ 0 W ≠
      (boundedCutsLevel ℝ (Trivial Unit ℝ) 1 0 0).δ 1 W := by
  let W : BoundedCuts ℝ (Trivial Unit ℝ) 1 0 0 1 :=
    ⟨⟨∅, .empty _, fun _ s => s.1 0, fun _ => ⟨_, contDiff_apply ℝ ℝ 0, fun _ => rfl⟩,
      fun _ _ _ _ => le_rfl, fun _ _ => by simp, fun _ _ h => h.elim⟩, fun _ h => h.elim⟩
  refine ⟨W, fun h => ?_⟩
  have h1 : (W.spatial ⇑(SimplexCategory.δ (0 : Fin 2)).toOrderHom).cut 0 (ExtSimplex.vertex 0) =
      (W.spatial ⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom).cut 0 (ExtSimplex.vertex 0) :=
    congrArg (fun V : BoundedCuts ℝ (Trivial Unit ℝ) 1 0 0 0 => V.cut 0 (ExtSimplex.vertex 0)) h
  change (ExtSimplex.map _ (ExtSimplex.vertex 0)).1 0 =
    (ExtSimplex.map _ (ExtSimplex.vertex 0)).1 0 at h1
  rw [ExtSimplex.map_vertex, ExtSimplex.map_vertex] at h1
  exact zero_ne_one h1

/-- The faces in the direction of the cuts omit one of them. -/
theorem face_boundedLine (l : ℕ) (i : Fin 3) :
    ((boundedCuts (Fin 1 → ℝ) (R 1) 1 0).map
        (Quiver.Hom.op fun _ => SimplexCategory.δ i :
          op (fun _ : Fin 1 => ⦋2⦌) ⟶ op fun _ : Fin 1 => ⦋1⦌)).app (op ⦋l⦌)
      (boundedLine l (fun j : Fin 3 => (j : ℝ)) fun _ _ h => Nat.cast_le.2 h) =
      boundedLine l (fun j : Fin 2 => ((i.succAbove j : Fin 3) : ℝ)) fun _ _ h =>
        Nat.cast_le.2 (i.strictMono_succAbove.monotone h) :=
  rfl

/-- The two cuts of a manifold can be different, so that the two faces of a simplex in the
direction of the cuts are. -/
theorem exists_face_cut_ne :
    ∃ W : ((boundedCuts ℝ (Trivial Unit ℝ) 1 0).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      ((boundedCuts ℝ (Trivial Unit ℝ) 1 0).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) W ≠
        ((boundedCuts ℝ (Trivial Unit ℝ) 1 0).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
          op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) W := by
  let W : BoundedCuts ℝ (Trivial Unit ℝ) 1 0 1 0 :=
    ⟨⟨∅, .empty _, fun i _ => (i : ℝ), fun i => ⟨_, contDiff_const, fun _ => rfl⟩,
      fun _ _ h _ => Nat.cast_le.2 h, fun _ _ => isOpen_const, fun _ _ h => h.elim⟩,
      fun _ h => h.elim⟩
  refine ⟨W, fun h => ?_⟩
  have h0 : (((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) : Fin 2) : ℕ) = 1 := rfl
  have h1 : (((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) : Fin 2) : ℕ) = 0 := rfl
  have h2 : ((((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) : Fin 2) : ℕ) : ℝ) =
      (((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) : Fin 2) : ℕ) := congrArg
    (fun V : BoundedCuts ℝ (Trivial Unit ℝ) 1 0 0 0 => V.cut 0 (ExtSimplex.vertex 0)) h
  rw [h0, h1] at h2
  norm_num at h2

end

end Published2.LongManifold.BoundedCutsSanity
