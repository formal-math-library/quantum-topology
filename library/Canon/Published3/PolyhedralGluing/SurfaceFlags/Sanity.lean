import Canon.Lemmas.Links3.PolyhedralGluing.OneCrossing
import Canon.Lemmas.Links3.PolyhedralGluing.Sphere
import Canon.Lemmas.Links3.Surface.FlagCount
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Published3.PolyhedralGluing.SurfaceFlags
import Canon.Published3.PolyhedralGluing.Weight
import Canon.Published3.Surface.FlagSurfaceBoundary

/-!
# Tests for surfaces in a gluing of polyhedra as surfaces given by flags

The faces are the discs in which the surface meets the polyhedra, and the boundary lies in the faces
that are not glued.  The examples are the meridian disc of a solid torus, a sphere in the
three-sphere and the projective plane in the lens space `L(2, 1)`.
-/

namespace Published3.PolyhedralGluing.SurfaceFlagsSanity

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-! ### Faces and boundary -/

/-- **The faces are the discs** in which the surface meets the polyhedra. -/
theorem faces (S : G.Surface) :
    ∃ e : S.toFlagSurface.Cell 2 ≃ S.Disc, ∀ p, e (S.toFlagSurface.cellOf 2 p) = S.disc p := by
  have hr : (fun a b => ∃ j ≠ (2 : Fin 3), b = S.toFlagSurface.switch j a) = fun a b =>
      b = S.arc a ∨ b = a.reverse G.flip S.count_flip := by
    ext a b
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]
  have h : ∀ p q, S.toFlagSurface.cellOf 2 p = S.toFlagSurface.cellOf 2 q ↔
      S.disc p = S.disc q := fun p q =>
    FlagSurface.cellOf_eq_iff.trans (hr ▸ Quot.eq.symm)
  refine ⟨.ofBijective (Quotient.lift S.disc fun p q hpq => (h p q).1 (Quotient.sound hpq))
    ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨p⟩ ⟨q⟩ hpq
    exact (h p q).2 hpq
  · rintro ⟨p⟩
    exact ⟨S.toFlagSurface.cellOf 2 p, rfl⟩

/-- **The boundary** of the surface lies in the faces that are not glued. -/
theorem mem_boundary_iff (S : G.Surface) (p : Crossing S.count) :
    p ∈ S.toFlagSurface.boundary ↔ G.glue p.1 = p.1 := by
  refine ⟨fun h => by_contra fun h' => h' ?_, fun h => if_pos h⟩
  exact (congrArg Sigma.fst
    ((if_neg h' : S.toFlagSurface.switch 2 p = p.reverse G.glue S.count_glue).symm.trans h) :)

/-! ### Examples -/

/-- The switches as functions with which one can compute. -/
private def switch [DecidableEq D] (S : G.Surface) : Fin 3 → Crossing S.count → Crossing S.count
  | 0, p => S.arc p
  | 1, p => p.reverse G.flip S.count_flip
  | 2, p => if G.glue p.1 = p.1 then p else p.reverse G.glue S.count_glue

private theorem switch_eq [DecidableEq D] (S : G.Surface) :
    ∀ k p, S.toFlagSurface.switch k p = switch S k p
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, p => by
    by_cases h : G.glue p.1 = p.1
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm

/-- The meridian disc of a solid torus is a **disc**. -/
theorem isDisc_meridianDisc : meridianDisc.toFlagSurface.IsDisc := by
  have h : ∀ p : Crossing meridianDisc.count, meridianDisc.toFlagSurface.switch 2 p = p := fun p =>
    (switch_eq _ 2 p).trans (by revert p; decide)
  let p : Crossing meridianDisc.count := ⟨3, 0, by decide⟩
  have hp : meridianDisc.toFlagSurface.component p = Set.univ := Set.eq_univ_of_forall fun q => by
    obtain rfl | rfl : q = p ∨ q = meridianDisc.toFlagSurface.switch 0 p := by
      revert q
      decide
    exacts [MulAction.mem_orbit_self _,
      FlagSurface.switch_mem_component_iff.2 (MulAction.mem_orbit_self _)]
  exact ⟨⟨p, h p, hp⟩, FlagSurface.eulerChar_of_polygon h hp⟩

/-- The **sphere** in the three-sphere is glued from one disc with two sides. -/
theorem eulerChar_equator : Sphere.equator.toFlagSurface.eulerChar = 2 := by
  have h₀ := FlagSurface.card_cell_of_turn (switch_eq Sphere.equator) (k := 0) 1 2 (by decide)
    (by decide) (by decide) (fun p => xor p.1 (p.2.1 == 0)) (fun v => ⟨v, (1 : Fin 2)⟩) (by decide)
    (by decide) 2 (by decide)
  have h₁ := FlagSurface.card_cell_of_turn (switch_eq Sphere.equator) (k := 1) 0 2 (by decide)
    (by decide) (by decide) (fun _ => ()) (fun _ => ⟨true, (0 : Fin 2)⟩) (by decide) (by decide) 2
    (by decide)
  have h₂ := FlagSurface.card_cell_of_turn (switch_eq Sphere.equator) (k := 2) 0 1 (by decide)
    (by decide) (by decide) (fun _ => ()) (fun _ => ⟨true, (0 : Fin 2)⟩) (by decide) (by decide) 2
    (by decide)
  rw [FlagSurface.eulerChar, h₀, h₁, h₂]
  simp

/-- The **projective plane** in the lens space `L(2, 1)` has no boundary and the Euler
characteristic one. -/
theorem eulerChar_projectivePlane : projectivePlane.toFlagSurface.eulerChar = 1 ∧
    projectivePlane.toFlagSurface.boundary = ∅ := by
  have h₀ := FlagSurface.card_cell_of_turn (switch_eq projectivePlane) (k := 0) 1 2 (by decide)
    (by decide) (by decide) (fun _ => ()) (fun _ => ⟨(0, true), (0 : Fin 1)⟩) (by decide)
    (by decide) 4 (by decide)
  have h₁ := FlagSurface.card_cell_of_turn (switch_eq projectivePlane) (k := 1) 0 2 (by decide)
    (by decide) (by decide) (fun _ => ()) (fun _ => ⟨(0, true), (0 : Fin 1)⟩) (by decide)
    (by decide) 4 (by decide)
  have h₂ := FlagSurface.card_cell_of_turn (switch_eq projectivePlane) (k := 2) 0 1 (by decide)
    (by decide) (by decide) (fun _ => ()) (fun _ => ⟨(0, true), (0 : Fin 1)⟩) (by decide)
    (by decide) 4 (by decide)
  refine ⟨by rw [FlagSurface.eulerChar, h₀, h₁, h₂]; simp,
    Set.eq_empty_of_forall_notMem fun p hp => ?_⟩
  have := (mem_boundary_iff _ p).1 hp
  revert this
  generalize p.1 = d
  revert d
  decide

end Published3.PolyhedralGluing.SurfaceFlagsSanity
