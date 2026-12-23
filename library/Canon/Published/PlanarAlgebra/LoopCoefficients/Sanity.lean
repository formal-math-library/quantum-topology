/-
Tests for the coefficients of an element of a subfactor planar algebra at the loops of a graph.
-/
import Canon.Lemmas.Links.PlanarAlgebra.LoopCoefficients
import Canon.Lemmas.Links.PlanarAlgebra.PathBasisCoefficients
import Canon.Lemmas.Links.PlanarAlgebra.WeightedScalar
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Canon.Published.PlanarAlgebra.LoopCoefficients

/-!
# Tests for the coefficients of an element of a subfactor planar algebra at the loops of a graph

* Example: for two vertices joined by two edges there is an edge basis for which the coefficients of
  every function on loops are its values.
* Values: the empty diagram and one strand have the coefficients that they have in the graph planar
  algebra with the weights of the edge basis.
-/

noncomputable section

namespace Published.PlanarAlgebra

namespace LoopCoefficientsSanity

open ShadedPlanar BipartiteMultigraph

universe u v

/-- Example. The planar algebra of two vertices joined by two edges is a subfactor planar algebra
and has an edge basis for which the map to the graph planar algebra is the identity. -/
theorem exists_edgeBasis_loopCoeff_eq_self :
    ∃ (h : IsSubfactor ((dipole 2).planarAlgebra 1 fun _ => one_pos) 2)
      (B : EdgeBasis ((dipole 2).planarAlgebra 1 fun _ => one_pos) (dipole 2)),
      ∀ (c : Colour) (x : (dipole 2).Loop c → ℂ), B.loopCoeff h c x = x := by
  classical
  let ξ : Bool → List (dipole 2).Dart := fun v => bif v then [⟨false, true, ⟨0, two_pos⟩⟩] else []
  have hξ : ∀ v, IsPath false (ξ v) v := by
    rintro (_ | _)
    · rfl
    · exact ⟨rfl, rfl⟩
  have huniq : ∀ v, (dipole 2).side v = false → v = false := fun v h => h
  exact ⟨segmentOperations_isSubfactor,
    LoopFunction.pathBasis segment_pos segment_eigen rfl huniq hξ, fun c x =>
      LoopFunction.loopCoeff_pathBasis segment_pos segment_eigen rfl huniq hξ
        segmentOperations_isSubfactor x⟩

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} (h : IsSubfactor O δ) {V : Type v} [Fintype V] {G : BipartiteMultigraph V}
  (B : EdgeBasis O G)

/-- Value. All coefficients of the empty diagram are one. -/
theorem loopCoeff_empty (s : Bool) : B.loopCoeff h (s, 0) (O.empty s) = 1 :=
  B.loopCoeff_empty h s

/-- Value. One strand has the coefficients of one strand in the graph planar algebra, for the
weights of the edge basis. -/
theorem loopCoeff_unit (s : Bool) :
    B.loopCoeff h (s, 1) (O.unit s 1) = (G.planarAlgebra B.weight (B.weight_pos h)).unit s 1 :=
  B.loopCoeff_unit h s

end LoopCoefficientsSanity

end Published.PlanarAlgebra

end
