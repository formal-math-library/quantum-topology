import Canon.Lemmas.Links3.PolyhedralGluing.BoundaryMate
import Canon.Lemmas.Links3.PolyhedralGluing.OneCrossing
import Canon.Lemmas.Links3.PolyhedralGluing.Theta
import Canon.Lemmas.Links3.Surface.FlagCount
import Canon.Published3.PolyhedralGluing.Boundary
import Canon.Published3.Surface.FlagSurfaceBoundary

/-!
# Tests for the boundary of a gluing of polyhedra

The boundary has no boundary, and two of its faces meet in an edge of the manifold.  The boundary of
a ball is a sphere, that of a solid torus is a torus, and a closed manifold has none.
-/

namespace Published3.PolyhedralGluing.BoundarySanity

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-! ### Properties -/

/-- **The boundary has no boundary.** -/
theorem boundary_boundary : G.boundary.boundary = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => Bool.not_ne_self x.2 (congrArg Prod.snd hx)

/-- **Edges of the boundary.** Two faces that meet in an edge of the boundary have sides on one edge
of the manifold, and these are the only sides on it that are not glued. -/
theorem switch_two (x : {d // G.glue d = d} × Bool) (d : D) (hd : G.glue d = d) :
    (∃ s ∈ Subgroup.closure {G.flip, G.glue}, s x.1 = d) ↔
      d = x.1 ∨ d = (G.boundary.switch 2 x).1 := by
  constructor
  · intro hs
    by_cases h : d = x.1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (boundaryMate_eq (e := ⟨d, hd⟩)
        (fun e => h (congrArg Subtype.val e)) hs)).symm
  · rintro (rfl | rfl)
    exacts [⟨1, one_mem _, rfl⟩, exists_eq_boundaryMate x.1]

/-- A closed manifold has no boundary. -/
theorem isEmpty_of_closed (h : ∀ d, G.glue d ≠ d) (k : Fin 3) : IsEmpty (G.boundary.Cell k) :=
  ⟨by rintro ⟨x⟩; exact h x.1 x.1.2⟩

/-! ### Examples -/

/-- The boundary of a **ball** with three edges between two poles is a sphere. -/
theorem eulerChar_ball : Theta.ball.boundary.eulerChar = 2 := by
  let s : Fin 3 → {d // Theta.ball.glue d = d} × Bool → {d // Theta.ball.glue d = d} × Bool
    | 0, (d, b) => (d, !b)
    | 1, (d, true) => (⟨Theta.ball.next d, rfl⟩, false)
    | 1, (d, false) => (⟨Theta.ball.next.symm d, rfl⟩, true)
    | 2, (d, b) => (⟨Theta.ball.flip d, rfl⟩, !b)
  have hs : ∀ k x, Theta.ball.boundary.switch k x = s k x
    | 0, _ => rfl
    | 1, (_, true) => rfl
    | 1, (_, false) => rfl
    | 2, (d, b) => Prod.ext (boundaryMate_of_flip rfl) rfl
  have h₀ := FlagSurface.card_cell_of_turn hs (k := 0) 1 2 (by decide) (by decide) (by decide)
    (fun x => xor x.1.1.2 x.2) (fun v => (⟨(0, true), rfl⟩, !v)) (by decide) (by decide) 6
    (by decide)
  have h₁ := FlagSurface.card_cell_of_turn hs (k := 1) 0 2 (by decide) (by decide) (by decide)
    (fun x => x.1.1.1) (fun v => (⟨(v, true), rfl⟩, true)) (by decide) (by decide) 6 (by decide)
  have h₂ := FlagSurface.card_cell_of_turn hs (k := 2) 0 1 (by decide) (by decide) (by decide)
    (fun x => if x.1.1.2 then x.1.1.1 else x.1.1.1 - 1) (fun v => (⟨(v, true), rfl⟩, true))
    (by decide) (by decide) 6 (by decide)
  rw [FlagSurface.eulerChar, h₀, h₁, h₂]
  simp

/-- The boundary of a **solid torus** is glued from one square and has the Euler characteristic
zero. -/
theorem eulerChar_solidTorus : solidTorus.boundary.eulerChar = 0 := by
  have hg : ∀ d : {d // solidTorus.glue d = d}, ∃ e, e = (![0, 1, 4, 5, 2, 3] : Fin 6 → Fin 6) d ∧
      solidTorus.glue e = e ∧ (e = solidTorus.flip d ∨
        e = solidTorus.flip (solidTorus.glue (solidTorus.flip d)) ∧
          solidTorus.glue (solidTorus.flip d) ≠ solidTorus.flip d) := by
    decide
  let s : Fin 3 → {d // solidTorus.glue d = d} × Bool → {d // solidTorus.glue d = d} × Bool
    | 0, (d, b) => (d, !b)
    | 1, (d, true) => (⟨solidTorus.next d, by revert d; decide⟩, false)
    | 1, (d, false) => (⟨solidTorus.next.symm d, by revert d; decide⟩, true)
    | 2, (d, b) => (⟨(![0, 1, 4, 5, 2, 3] : Fin 6 → Fin 6) d, by revert d; decide⟩, !b)
  have hs : ∀ k x, solidTorus.boundary.switch k x = s k x
    | 0, _ => rfl
    | 1, (_, true) => rfl
    | 1, (_, false) => rfl
    | 2, (d, b) => by
      refine Prod.ext (Subtype.ext ?_) rfl
      obtain ⟨e, he, h, rfl | ⟨rfl, h'⟩⟩ := hg d
      · exact (congrArg Subtype.val (boundaryMate_of_flip h)).trans he
      · exact (congrArg Subtype.val (boundaryMate_of_glue h' h)).trans he
  have h₀ := FlagSurface.card_cell_of_turn hs (k := 0) 1 2 (by decide) (by decide) (by decide)
    (fun _ => ()) (fun _ => (⟨2, by decide⟩, true)) (by decide) (by decide) 8 (by decide)
  have h₁ := FlagSurface.card_cell_of_turn hs (k := 1) 0 2 (by decide) (by decide) (by decide)
    (fun x => x.1.1.1 % 2 == 0) (fun v => (⟨if v then 2 else 3, by revert v; decide⟩, true))
    (by decide) (by decide) 8 (by decide)
  have h₂ := FlagSurface.card_cell_of_turn hs (k := 2) 0 1 (by decide) (by decide) (by decide)
    (fun _ => ()) (fun _ => (⟨2, by decide⟩, true)) (by decide) (by decide) 8 (by decide)
  rw [FlagSurface.eulerChar, h₀, h₁, h₂]
  simp

end Published3.PolyhedralGluing.BoundarySanity
