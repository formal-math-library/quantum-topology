import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.Pinched
import Canon.Lemmas.Links3.PolyhedralGluing.Theta
import Canon.Lemmas.Links3.Surface.DiscComponents
import Canon.Lemmas.Links3.Surface.FlagCount
import Canon.Published3.PolyhedralGluing.SurfaceFlags
import Canon.Published3.PolyhedralGluing.Vertex
import Canon.Published3.PolyhedralGluing.VertexLink

/-!
# Tests for the vertex links in a gluing of polyhedra

The links are the surface that cuts off all corners, with one component for every vertex.  They are
discs when no face is glued and when two balls are glued along a disc; they are no discs in a closed
manifold and where two opposite faces at a vertex are glued.
-/

namespace Published3.PolyhedralGluing.VertexLinkSanity

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-! ### The links as a surface that cuts off the corners -/

/-- **Comparison.** The surface `vertexLink` cuts off all corners; it crosses every side near its
start and near its end.  The links are this surface, glued from the discs that cut off the corners.
-/
theorem crossing_switch (crossing : D × Bool → Crossing G.vertexLink.count)
    (hc : ∀ x, crossing x = ⟨x.1, if x.2 then (1 : Fin 2) else (0 : Fin 2)⟩) :
    Function.Bijective crossing ∧
      ∀ k x, crossing (G.links.switch k x) = G.vertexLink.toFlagSurface.switch k (crossing x) := by
  refine ⟨⟨fun x y h => ?_, fun p => ?_⟩, fun k x => ?_⟩
  · rw [hc, hc] at h
    have h₁ : x.1 = y.1 := congrArg Sigma.fst h
    have h₂ := congrArg (fun p : Crossing G.vertexLink.count => p.2.1) h
    obtain ⟨d, b⟩ := x
    obtain ⟨e, c⟩ := y
    refine Prod.ext h₁ ?_
    cases b <;> cases c <;> first | rfl | cases h₂
  · obtain ⟨d, i⟩ := p
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
      revert i
      exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)
    exacts [⟨(d, false), hc _⟩, ⟨(d, true), hc _⟩]
  · obtain ⟨d, b⟩ := x
    rw [hc, hc]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · cases b <;> rfl
    · cases b <;> rfl
    · by_cases h : G.glue d = d
      · rw [show G.links.switch 2 (d, b) = (d, b) from if_pos h]
        exact (if_pos h).symm
      · rw [show G.links.switch 2 (d, b) = (G.glue d, !b) from if_neg h]
        refine Eq.trans ?_ (if_neg h).symm
        cases b <;> rfl

/-- **The components** of the links are the vertices: two corners are cut off by polygons of one
link when their vertices are the same in the glued space. -/
theorem mem_component_iff (d e : D) :
    (e, false) ∈ G.links.component (d, false) ↔ G.vertexOf d = G.vertexOf e := by
  have hflip : ∀ d, G.vertexOf (G.next (G.flip d)) = G.vertexOf d := fun d =>
    (Quotient.sound (s := G.startSetoid) (.rel d _ (Or.inl rfl))).symm
  have hglue : ∀ {d}, G.glue d ≠ d → G.vertexOf (G.next (G.glue d)) = G.vertexOf d := fun h =>
    (Quotient.sound (s := G.startSetoid) (.rel _ _ (Or.inr ⟨h, rfl⟩))).symm
  constructor
  · let f : D × Bool → G.Vertex := fun x => G.vertexOf (if x.2 then G.next x.1 else x.1)
    have hf : ∀ k x, f (G.links.switch k x) = f x
      | 0, (_, true) => rfl
      | 0, (d, false) => congrArg G.vertexOf (G.next.apply_symm_apply d)
      | 1, (d, false) => hflip d
      | 1, (d, true) => by
        have := hflip (G.flip d)
        rw [G.flip_flip] at this
        exact this.symm
      | 2, (d, b) => by
        by_cases h : G.glue d = d
        · exact congrArg f (if_pos h)
        · refine (congrArg f (if_neg h)).trans ?_
          cases b
          · exact hglue h
          · have := hglue (d := G.glue d) (by rwa [G.glue_glue, ne_comm])
            rw [G.glue_glue] at this
            exact this.symm
    exact fun h => (FlagSurface.component_subset (A := {x | f x = f (d, false)}) rfl
      (fun k x hx => (hf k x).trans hx) h).symm
  · intro h
    have hstep : ∀ x y, y ∈ G.links.component x → G.links.component y = G.links.component x :=
      fun x y h => FlagSurface.component_eq _ ⟨x, rfl⟩ h
    have hs : ∀ k x, G.links.switch k x ∈ G.links.component x := fun k x =>
      FlagSurface.switch_mem_component_iff.2 (MulAction.mem_orbit_self x)
    have hcomp : G.links.component (d, false) = G.links.component (e, false) := by
      refine Setoid.eqvGen_le (s := Setoid.ker fun d => G.links.component (d, false)) ?_
        (Quotient.exact h)
      rintro d _ (rfl | ⟨h, rfl⟩)
      · exact ((hstep _ _ (hs 0 _)).trans (hstep _ _ (hs 1 (d, false)))).symm
      · have h₂ := hs 2 (d, false)
        rw [show G.links.switch 2 (d, false) = (G.glue d, true) from if_neg h] at h₂
        exact ((hstep _ _ (hs 0 _)).trans (hstep _ _ h₂)).symm
    rw [hcomp]
    exact MulAction.mem_orbit_self _

/-! ### Discs -/

variable {G}

/-- A flag of the links is on the boundary when its face is not glued. -/
private theorem mem_boundary_iff {x : D × Bool} : x ∈ G.links.boundary ↔ G.glue x.1 = x.1 := by
  refine ⟨fun h => by_contra fun h' => ?_, fun h => if_pos h⟩
  exact h' (congrArg Prod.fst ((if_neg h' : G.links.switch 2 x = (G.glue x.1, !x.2)).symm.trans h))

/-- **The count.** The links are discs when each of them has a side in a face that is not glued and
their number is their Euler characteristic. -/
theorem hasDiscLinks_iff : G.HasDiscLinks ↔ (∀ x, ∃ y ∈ G.links.component x, G.glue y.1 = y.1) ∧
    G.links.eulerChar = (Set.range G.links.component).ncard := by
  simp only [← mem_boundary_iff]
  exact G.links.forall_isDisc_iff

/-- When no face is glued, all links are polygons. -/
theorem hasDiscLinks_of_glue_eq (h : ∀ d, G.glue d = d) : G.HasDiscLinks := fun x =>
  (G.links.isDisc_restrict_component_iff x).2
    ⟨⟨x, MulAction.mem_orbit_self x, mem_boundary_iff.2 (h x.1)⟩,
      FlagSurface.eulerChar_of_polygon (fun y => Subtype.ext (if_pos (h y.1.1)))
        (FlagSurface.component_restrict _ x ⟨x, MulAction.mem_orbit_self x⟩)⟩

/-- Example: the links of the poles of a ball with three edges between them are triangles. -/
theorem hasDiscLinks_theta : Theta.ball.HasDiscLinks :=
  hasDiscLinks_of_glue_eq fun _ => rfl

/-- In a closed manifold no link is a disc. -/
theorem not_hasDiscLinks [Nonempty D] (h : ∀ d, G.glue d ≠ d) : ¬ G.HasDiscLinks := fun hG =>
  have ⟨y, _, hy⟩ := (hasDiscLinks_iff.1 hG).1 (Classical.arbitrary D, true)
  h y.1 hy

/-! ### Explicit gluings -/

/-- The switches of the links as a function with which one can compute. -/
private def switch [DecidableEq D] (G : PolyhedralGluing D) : Fin 3 → D × Bool → D × Bool
  | 0, (d, true) => (G.next d, false)
  | 0, (d, false) => (G.next.symm d, true)
  | 1, (d, b) => (G.flip d, !b)
  | 2, (d, b) => if G.glue d = d then (d, b) else (G.glue d, !b)

private theorem links_switch [DecidableEq D] : ∀ k x, G.links.switch k x = switch G k x
  | 0, (_, true) => rfl
  | 0, (_, false) => rfl
  | 1, _ => rfl
  | 2, (d, b) => by
    by_cases h : G.glue d = d
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm

open Pinched in
/-- Value: the links in a ball with four faces of which two opposite ones are glued have four
vertices, six edges and two faces. -/
theorem eulerChar_links_pinched : gluing.links.eulerChar = 0 := by
  have h₀ := FlagSurface.card_cell_of_turn (links_switch (G := gluing)) (k := 0) 1 2 (by decide)
    (by decide) (by decide) (fun x => (x.1.1 == 0 || x.1.1 == 3, xor x.1.2 x.2))
    (fun v => ((if v.1 then 0 else 1, true), !v.2)) (by decide) (by decide) 4 (by decide)
  have h₁ := FlagSurface.card_cell_of_turn (links_switch (G := gluing)) (k := 1) 0 2 (by decide)
    (by decide) (by decide)
    (fun x => ((![0, 1, 0, 2] : Fin 4 → Fin 3) (if x.1.2 then x.1.1 else x.1.1 - 1), xor x.1.2 x.2))
    (fun v => (((![0, 1, 3] : Fin 3 → Fin 4) v.1, true), !v.2)) (by decide) (by decide) 4
    (by decide)
  have h₂ := FlagSurface.card_cell_of_turn (links_switch (G := gluing)) (k := 2) 0 1 (by decide)
    (by decide) (by decide) (fun x => xor x.1.2 x.2) (fun v => ((0, true), !v)) (by decide)
    (by decide) 4 (by decide)
  rw [FlagSurface.eulerChar, h₀, h₁, h₂]
  simp

/-- Example: where two opposite faces at a vertex are glued, the link of the vertex is an annulus,
no disc, although every vertex is on the boundary. -/
theorem not_hasDiscLinks_pinched : ¬ Pinched.gluing.HasDiscLinks := fun h => by
  have h₁ := (hasDiscLinks_iff.1 h).2
  rw [eulerChar_links_pinched, eq_comm, Nat.cast_eq_zero, Set.ncard_eq_zero] at h₁
  exact (Set.range_nonempty _).ne_empty h₁

/-- Example: when two balls are glued along a disc that has one vertex on its boundary, the link of
this vertex is a disc, glued from two polygons with two sides. -/
theorem hasDiscLinks_twoBalls : twoBalls.HasDiscLinks := by
  have hx : twoBalls.links.component ((true, true), true) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨e₀, e₁, e₂, rfl⟩ : ∃ e₀ e₁ e₂ : Fin 2, y = (switch twoBalls 0)^[e₀]
        ((switch twoBalls 1)^[e₁] ((switch twoBalls 2)^[e₂] ((true, true), true))) := by
      revert y
      decide
    have h : ∀ (k : Fin 3) (n : ℕ) x, x ∈ twoBalls.links.component ((true, true), true) →
        (switch twoBalls k)^[n] x ∈ twoBalls.links.component ((true, true), true) := by
      intro k n x hx
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← links_switch]
        exact FlagSurface.switch_mem_component_iff.2 ih
    exact h _ _ _ (h _ _ _ (h _ _ _ (MulAction.mem_orbit_self _)))
  have h₀ := FlagSurface.card_cell_of_turn (links_switch (G := twoBalls)) (k := 0) 1 2 (by decide)
    (by decide) (by decide) (fun x => xor x.1.1 (xor x.1.2 x.2)) (fun v => ((true, true), v))
    (by decide) (by decide) 4 (by decide)
  have h₁ := FlagSurface.card_cell_of_turn (links_switch (G := twoBalls)) (k := 1) 0 2 (by decide)
    (by decide) (by decide) (fun x => if x.1.1 then (0 : Fin 3) else if x.1.2 then 1 else 2)
    (fun v => ((v = 0, v ≠ 2), true)) (by decide) (by decide) 4 (by decide)
  have h₂ := FlagSurface.card_cell_of_turn (links_switch (G := twoBalls)) (k := 2) 0 1 (by decide)
    (by decide) (by decide) (fun x => x.1.2) (fun v => ((true, v), true)) (by decide) (by decide) 4
    (by decide)
  refine hasDiscLinks_iff.2 ⟨fun x => ⟨((false, true), true), ?_, by decide⟩, ?_⟩
  · rw [FlagSurface.component_eq _ ⟨_, rfl⟩ (hx.ge (Set.mem_univ x)), hx]
    exact Set.mem_univ _
  · rw [FlagSurface.ncard_range_component _ hx, FlagSurface.eulerChar, h₀, h₁, h₂]
    simp

end Published3.PolyhedralGluing.VertexLinkSanity
