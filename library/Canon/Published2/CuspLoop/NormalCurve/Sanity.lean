/-
Tests for `Canon.Published2.CuspLoop.NormalCurve`.
-/
import Canon.KnotResurgence.PeripheralCurve.Sanity
import Canon.Published2.CuspLoop.NormalCurve

/-!
# Tests for normal curves

* A cusp loop has a normal curve exactly when it has a simple realisation, as used for peripheral
  curves.
* In the figure-eight knot complement the short meridian has a normal curve, and the same meridian
  run through twice has none.
* The circle around the end of an edge has a normal curve, although it bounds a disc.
* The curve closes up: it leaves the last triangle at the point where it enters the first one.
-/

namespace Published2.CuspLoop.NormalCurveSanity

open TuraevViro GluedTetrahedra Published2.CuspLoop PeripheralCurveSanity FigureEightCusp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.CuspLoop}

/-- A loop has a normal curve exactly when it has a simple realisation. -/
theorem nonempty_normalCurve_iff :
    Nonempty (NormalCurve L) ↔ ∃ (x : M) (γ : Path x x), L.IsSimpleRealization γ :=
  ⟨fun ⟨C⟩ => ⟨C.start, C.path, C.injOn_path, C.entry, C.exit, C.path_eq⟩,
    fun ⟨x, γ, hγ, a, b, h⟩ => ⟨⟨x, γ, hγ, a, b, h⟩⟩⟩

/-- The short meridian of the figure-eight knot has a normal curve. -/
theorem nonempty_shortLoop : Nonempty (NormalCurve shortLoop) :=
  nonempty_normalCurve_iff.2 isPeripheralCurve_meridians.1.1

/-- The same meridian run through twice has no normal curve. -/
theorem isEmpty_twice : IsEmpty (NormalCurve shortLoop.twice) := by
  refine ⟨fun C => not_isPeripheralCurve_twice.2.2 ⟨nonempty_normalCurve_iff.1 ⟨C⟩, ?_⟩⟩
  exact not_isPeripheralCurve_twice.1

/-- The circle around the end of an edge has a normal curve. -/
theorem nonempty_valenceOneLoop : Nonempty (NormalCurve valenceOneLoop) :=
  nonempty_normalCurve_iff.2 not_isPeripheralCurve_valenceOneLoop.2.1

/-- The curve closes up: it leaves the last triangle where it enters the first one. -/
theorem closes_up (C : NormalCurve L) :
    T.homeo (Quot.mk _ ⟨(L.step (Fin.last L.n)).1,
        ⟨CuspLoop.chordPoint (L.step (Fin.last L.n)).2 (C.entry (Fin.last L.n))
          (C.exit (Fin.last L.n)) 1, CuspLoop.chordPoint_mem _ _ _ 1 _⟩⟩) =
      T.homeo (Quot.mk _ ⟨(L.step 0).1,
        ⟨CuspLoop.chordPoint (L.step 0).2 (C.entry 0) (C.exit 0) 0,
          CuspLoop.chordPoint_mem _ _ _ 0 _⟩⟩) := by
  have hn : (L.n + 1 : ℝ) ≠ 0 := by positivity
  rw [← C.path_eq, ← C.path_eq]
  simp [hn]

end Published2.CuspLoop.NormalCurveSanity
