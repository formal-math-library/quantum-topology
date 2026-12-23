import Canon.Skein.CharacterVariety.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homotopy.Contractible

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.CharacterVarietyWidening

/-- For a group `G` with one element, every element of `Rep_n^R(G)` is a scalar: the structure
map `R → Rep_n^R(G)` is onto.

See more: Takenov, small surfaces, Introduction, prose.
Catalogue: qt-def-sl2-c-character-variety. -/
theorem algebraMap_surjective_of_subsingleton (R : Type*) [CommRing R] (n : ℕ) (G : Type*)
    [Group G] [Subsingleton G] :
    Function.Surjective (algebraMap R (SLRepRing R n G)) := by
  have hid : (Algebra.ofId R (SLRepRing R n G)).comp (SLRepRing.lift 1) = AlgHom.id R _ := by
    refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x => ?_)
    obtain ⟨g, i, j⟩ := x
    obtain rfl : g = 1 := Subsingleton.elim _ _
    change algebraMap R _ (SLRepRing.lift (1 : G →* SL(n, R))
      ((universalRep R n G 1 : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j)) =
      (universalRep R n G 1 : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j
    have hl : SLRepRing.lift (1 : G →* SL(n, R))
        ((universalRep R n G 1 : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
        ((1 : G →* SL(n, R)) 1 : Matrix (Fin n) (Fin n) R) i j :=
      aeval_X (R := R)
        (fun y : G × Fin n × Fin n => ((1 : G →* SL(n, R)) y.1 : Matrix (Fin n) (Fin n) R)
          y.2.1 y.2.2) (1, i, j)
    rw [hl, map_one, map_one]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  exact fun x => ⟨SLRepRing.lift 1 x, DFunLike.congr_fun hid x⟩

/-- For a group `G` with one element, the SL₂(ℂ) character variety `X(G)` has at most one point.

See more: Takenov, small surfaces, Introduction, prose.
Catalogue: qt-def-sl2-c-character-variety. -/
theorem sl2CharacterVariety_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    Subsingleton (sl2CharacterVariety G) := by
  have hsurj : ∀ x : characterRing ℂ 2 G, ∃ c : ℂ, algebraMap ℂ _ c = x := fun x => by
    obtain ⟨c, hc⟩ := algebraMap_surjective_of_subsingleton ℂ 2 G x.1
    exact ⟨c, Subtype.ext hc⟩
  have hbot : ∀ M : sl2CharacterVariety G, M.asIdeal = ⊥ := fun M => by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hx ((IsUnit.mk0 c hc).map _)) M.isMaximal.ne_top
  exact ⟨fun M M' => MaximalSpectrum.ext (by rw [hbot, hbot])⟩

/-- The declaration at an instance outside the sources: the SL₂(ℂ) character variety of the
one-point space is the single point `[1]`, the class of the trivial representation of its
trivial fundamental group. Degenerate: a one-point set.
See more: Takenov, small surfaces, Introduction, prose.
Catalogue: qt-def-sl2-c-character-variety. -/
theorem sl2CharacterVarietyOfSpace_punit_eq (x : sl2CharacterVarietyOfSpace PUnit.{1}) :
    x = sl2CharacterVariety.mk 1 :=
  (sl2CharacterVariety_subsingleton _).elim _ _

/-- The sources' assumption fails at that instance: the one-point space is not a surface without
boundary, for
it has no atlas of charts to the plane `ℝ²` (an open set of the plane is never a single point).
See more: Takenov, small surfaces, Introduction, prose.
Catalogue: qt-def-sl2-c-character-variety. -/
theorem not_nonempty_chartedSpace_plane_punit :
    ¬ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) PUnit.{1}) := by
  rintro ⟨hc⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) PUnit.unit
  have ht : e.target = {e PUnit.unit} := by
    ext y
    constructor
    · intro hy
      exact (e.right_inv hy).symm.trans (congrArg e (Subsingleton.elim _ _))
    · rintro rfl
      exact mem_chart_target _ _
  exact not_isOpen_singleton (e PUnit.unit) (ht ▸ e.open_target)

end Skein.CharacterVarietyWidening

end
