import Canon.RepresentationTheory.GeometricLanglands.Satake.Spherical
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.Opens

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.SemilatticeInf TopologicalSpace

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Spherical

variable (X : Type) [TopologicalSpace X]

/-- The inclusion `ren : Opens X ⥤ Set X`. -/
def opensRen : Opens X ⥤ Set X := (Opens.gc (α := X)).monotone_l.functor

/-- `ren` is fully faithful with right adjoint the interior. -/
instance opensRen_coreflective : Coreflective (opensRen X) where
  map_surjective {U V} f := ⟨homOfLE (show (U : Set X) ⊆ V from f.le), rfl⟩
  map_injective _ := Subsingleton.elim _ _
  R := (Opens.gc (α := X)).monotone_u.functor
  adj := (Opens.gc (α := X)).adjunction

/-- `non-ren = interior` is monoidal for `∩`. -/
instance opensRen_coreflector_monoidal : (coreflector (opensRen X)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (Opens.ext (interior_univ (X := X)).symm)
      μIso := fun s t => eqToIso (Opens.ext (interior_inter (s := s) (t := t)).symm)
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

/-- The open sets of `ℝ` as a monoidal colocalization of all subsets of `ℝ` (`⊗ = ∩`):
`ren` the inclusion, `non-ren` the interior. -/
def opensRealColocalization : MonoidalColocalization (Opens ℝ) (Set ℝ) where
  ren := opensRen ℝ

/-- `ren` is not essentially surjective: `{0} ⊆ ℝ` is not open, so the colocalization of
`opensRealColocalization` is proper. -/
theorem opensRealColocalization_proper :
    ¬ ∃ U : Opens ℝ, opensRealColocalization.ren.obj U = ({0} : Set ℝ) := by
  rintro ⟨U, hU⟩
  have h : IsOpen ({0} : Set ℝ) := hU ▸ U.isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp h
  have h2 : ε / 2 = 0 := hball (ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  linarith

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Spherical
