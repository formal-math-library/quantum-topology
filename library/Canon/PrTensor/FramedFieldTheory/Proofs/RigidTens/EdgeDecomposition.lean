/-
Arrows of constant simplicial spaces.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.HigherCat.Duals.Witnesses.PicardPaths

/-!
# Arrows of constant simplicial spaces

An arrow of the constant simplicial space on a Kan complex is that of a path.

* `BraidedDualizability.FFT.exists_pathSpaceArrow_eq`: arrows of constant spaces are those of paths.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.HoPoint

variable {L : SSet.{u}} [SSet.KanComplex L]

/-- An arrow of a constant simplicial space is that of a path. -/
theorem exists_pathSpaceArrow_eq (g : HoArrow (constSimplicialSpace L)) :
    ∃ Q : (pathSpace L) _⦋0⦌, pathSpaceArrow Q = g := by
  obtain ⟨x, y, e⟩ := g
  obtain ⟨u, hs, h₀, h₁⟩ := exists_arrow_pathSpace e
  have hx : (pathSpace.ev L 0).app (op ⦋0⦌) u.tgt = x := congrArg HoArrow.tgt h₀
  refine ⟨u.tgt, ?_⟩
  have := (existsUnique_arrow_from_const u.tgt).unique
    (existsUnique_arrow_from_const u.tgt).exists.choose_spec
    ⟨by rw [hx]; exact hs, rfl, by rw [hx]; exact h₀⟩
  rw [pathSpaceArrow, this]
  exact h₁

end BraidedDualizability.FFT

end
