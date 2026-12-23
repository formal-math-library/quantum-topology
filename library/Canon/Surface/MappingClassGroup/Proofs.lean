/-
Proof of finite presentability of the mapping class group in genus two.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Surface.CutSystem.Action.Proofs.FinitelyPresented
import Canon.Surface.MappingClassGroup.Statements

/-!
# The mapping class group of genus two is finitely presented

The finite presentability of the group of homeomorphism classes is carried to the group of
diffeomorphism classes.

## Main results

* `Surface.isFinitelyPresented_mod_genus_two_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The mapping class group of a closed oriented surface of genus two is finitely presented.

Route: McCool's.  The group of homeomorphism classes is finitely presented
(`Surface.HomeoMod.isFinitelyPresented_proved`): it is a quotient of the stabiliser of the class of
a word in a free group by a finitely generated kernel (`Surface.exists_classStabilizer_hom`), and
such stabilisers are finitely presented (`FreeGroup.isFinitelyPresented_classStabilizer`).  By
`Surface.ClosedOriented.bijective_toHomeoMod` it is the group of diffeomorphism classes.

Departure: Birman and Hilden lift Magnus' presentation for the sphere with six marked points along
the hyperelliptic involution.  Their theorem on the classes that lift, Magnus' presentation, the
lifting of half twists to Dehn twists and the generators of Humphries are not used, and no explicit
presentation is found. -/
theorem isFinitelyPresented_mod_genus_two_proved (Sg : ClosedOriented S 2) :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))),
      Nonempty (Mod Sg.orientation (∅ : Set S) ≃*
        PresentedGroup (R : Set (FreeGroup (Fin n)))) := by
  have := HomeoMod.isFinitelyPresented_proved Sg (by norm_num)
  obtain ⟨n, R, hR, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup
    (G := HomeoMod Sg.orientation (∅ : Set S))
  refine ⟨n, hR.toFinset, ?_⟩
  rw [hR.coe_toFinset]
  exact ⟨(MulEquiv.ofBijective _ (Sg.bijective_toHomeoMod (by norm_num))).trans e⟩

end Surface
