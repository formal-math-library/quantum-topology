import Canon.Published2.MarkedSurfaces.BasicDisk
import Canon.FactorizationHomology.MarkedPointSurface.Sanity

/-!
# Tests of the basic discs of marked surfaces

* Both discs are planes; the first one has its origin marked and no other point, the second one has
  no marked point.
* The unmarked disc embeds in the marked one, beside the marked point; the marked disc does not
  embed in the unmarked one, so they are not isomorphic.
* Every interior point of a marked surface lies in an embedded basic disc, the marked one exactly
  when the point is marked.
* The marked surfaces that are disjoint unions of discs are those covered by disjoint basic discs.
-/

namespace Published2.MarkedSurfaces.BasicDisk.Sanity

noncomputable section

universe u

open CategoryTheory FactorizationHomology MarkedPointSurface

/-- The basic discs are planes. -/
theorem surface_basicDisk (m : Bool) :
    (basicDisk.{u} m).surface = FactorizationHomology.Surface.plane false := by
  cases m <;> rfl

/-- The origin is the only marked point of the marked disc. -/
theorem mem_marks_basicDisk_true (p : (basicDisk.{u} true).surface) :
    p ∈ (basicDisk.{u} true).marks ↔ p = ModelDisk.ofPlane 0 :=
  Finset.mem_singleton

/-- The unmarked disc has no marked point. -/
theorem marks_basicDisk_false : (basicDisk.{u} false).marks = ∅ := rfl

/-- The marked disc is the marked plane of the library. -/
theorem basicDisk_true : basicDisk.{u} true = markedPlane := rfl

/-- The unmarked disc is the plane without marked point. -/
theorem basicDisk_false : basicDisk.{u} false = plane := rfl

/-- The marked disc does not embed in the unmarked one. -/
theorem isEmpty_hom : IsEmpty (basicDisk.{u} true ⟶ basicDisk false) :=
  MarkedPointSurfaceSanity.isEmpty_markedPlane_hom_plane

/-- The unmarked disc embeds in the marked one, beside the marked point. -/
theorem nonempty_hom : Nonempty (basicDisk.{u} false ⟶ basicDisk true) :=
  ⟨FactorizationHomology.Surface.planeProd IncreasingMap.exp IncreasingMap.id, fun p =>
    iff_of_false (fun h => (Real.exp_pos (ModelDisk.toPlane p 0)).ne'
      (congrArg (ModelDisk.toPlane · 0) (Finset.mem_singleton.1 h))) (Finset.notMem_empty _)⟩

/-- The two discs are not isomorphic. -/
theorem isEmpty_iso : IsEmpty (basicDisk.{u} true ≅ basicDisk false) :=
  ⟨fun e => isEmpty_hom.false e.hom⟩

/-- **A basis.**  Every interior point of a marked surface lies in an embedded basic disc, the
marked one exactly when the point is marked. -/
theorem exists_hom (X : MarkedPointSurface.{u}) (p : X.surface)
    (hp : ¬ X.surface.corners.IsBoundaryPoint p) :
    ∃ (m : Bool) (f : basicDisk m ⟶ X), (m = true ↔ p ∈ X.marks) ∧
      p ∈ Set.range (forget.map f) := by
  classical
  obtain ⟨f, hf, hd⟩ := FactorizationHomology.Surface.exists_hom_planes_origin X.surface
    (insert p X.marks) fun q hq =>
      (Finset.mem_insert.1 hq).elim (fun h => h ▸ hp) (X.not_isBoundaryPoint q)
  have hp' := Finset.mem_insert_self p X.marks
  have key (x : FactorizationHomology.Surface.plane.{u} false)
      (hx : FactorizationHomology.Surface.Hom.toContinuousMap (f ⟨p, hp'⟩) x ∈ X.marks) :
      x = ModelDisk.ofPlane 0 ∧ p ∈ X.marks := by
    have h : FactorizationHomology.Surface.Hom.toContinuousMap (f ⟨p, hp'⟩) x = p := by
      by_contra h
      exact Set.disjoint_left.1 (hd fun e => h (congrArg Subtype.val e).symm) ⟨x, rfl⟩
        ⟨ModelDisk.ofPlane 0, hf ⟨_, Finset.mem_insert_of_mem hx⟩⟩
    exact ⟨FactorizationHomology.Surface.Hom.injective (f ⟨p, hp'⟩) (h.trans (hf ⟨p, hp'⟩).symm),
      h ▸ hx⟩
  by_cases h : p ∈ X.marks
  · exact ⟨true, ⟨f ⟨p, hp'⟩, fun x => ⟨fun hx => Finset.mem_singleton.2 (key x hx).1, fun hx => by
      rw [Finset.mem_singleton.1 hx]
      exact (hf ⟨p, hp'⟩).symm ▸ h⟩⟩, iff_of_true rfl h, ModelDisk.ofPlane 0, hf ⟨p, hp'⟩⟩
  · exact ⟨false, ⟨f ⟨p, hp'⟩, fun x => iff_of_false (fun hx => h (key x hx).2)
      (Finset.notMem_empty x)⟩, iff_of_false Bool.false_ne_true h, ModelDisk.ofPlane 0,
      hf ⟨p, hp'⟩⟩

/-- A marked surface is a disjoint union of discs, each with at most one marked point, exactly when
it is covered by disjoint basic discs. -/
theorem isDiskUnion_iff (X : MarkedPointSurface.{u}) :
    IsDiskUnion X ↔ ∃ (k : ℕ) (m : Fin k → Bool) (φ : ∀ a, basicDisk (m a) ⟶ X),
      Pairwise (Function.onFun Disjoint fun a => Set.range (forget.map (φ a))) ∧
        ⋃ a, Set.range (forget.map (φ a)) = Set.univ := by
  classical
  constructor
  · rintro ⟨k, P, φ, hP, h⟩
    have hP' (a : Fin k) : ∃ m, P a = basicDisk m :=
      (hP a).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    choose m hm using hP'
    obtain rfl : P = fun a => basicDisk (m a) := funext hm
    exact ⟨k, m, φ, h⟩
  · rintro ⟨k, m, φ, h⟩
    refine ⟨k, fun a => basicDisk (m a), φ, fun a => ?_, h⟩
    change basicDisk (m a) = plane ∨ basicDisk (m a) = markedPlane
    cases m a
    · exact Or.inl rfl
    · exact Or.inr rfl

end

end Published2.MarkedSurfaces.BasicDisk.Sanity
