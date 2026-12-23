/-
Proof that every mapping class in genus two commutes with the hyperelliptic involution.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.GenusTwoTop
import Canon.Lemmas.Surface.SymmetricMappingClass
import Canon.Surface.SymmetricMappingClass.Proofs.OrbitMap
import Canon.Surface.SymmetricMappingClass.Statements

/-!
# The hyperelliptic involution in genus two: proof

In genus two every mapping class has a symmetric representative.

## Main results

* `Surface.symmetricMod_eq_top_of_genus_two_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- In genus two every mapping class has a representative commuting with the hyperelliptic
involution.

Route: the argument of Margalit and Winarski that Humphries' twists are symmetric:
`Canon.StandardSurface.exists_symmetricChain` gives Humphries curves on the standard surface whose
twists are homotopic to homeomorphisms that commute with its half turn, these twists generate by
`DehnLickorish.eq_top_of_system`, and so `Canon.StandardSurface.exists_commute_homotopic` gives
symmetric representatives up to homotopy.
Departures: a given involution is carried to the half turn by the uniqueness of the branched
covering, `BirmanHilden.exists_homeomorph_intertwining`, and homotopy gives equality of classes by
`ClosedOriented.homeoMod_mk_eq_mk_of_homotopic`; Birman and Hilden's central extension of the
mapping class group of the sphere with six points, to which the survey refers, is not used. -/
theorem symmetricMod_eq_top_of_genus_two_proved (Sg : ClosedOriented S 2)
    {ι : homeoGroup Sg.orientation (∅ : Set S)}
    (hι : IsHyperellipticHomeomorph Sg.orientation 2 ι) :
    (∃ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q) ∧
      (∀ c : HomeoMod Sg.orientation (∅ : Set S),
          c * QuotientGroup.mk ι = QuotientGroup.mk ι * c) ∧
        (∀ c : HomeoMod Sg.orientation (∅ : Set S),
          ∃ φ : homeoGroup Sg.orientation (∅ : Set S), Commute φ ι ∧ QuotientGroup.mk φ = c) ∧
        ∀ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q →
            symmetricMod Sg.orientation (∅ : Set S) q = ⊤ := by
  refine ⟨exists_isOrbitMap_sphere Sg hι, fun c => ?_,
    BirmanHilden.exists_commute_of_genus_two Sg hι, fun q hq => eq_top_iff.2 fun c _ => ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := BirmanHilden.exists_commute_of_genus_two Sg hι c
    exact congrArg QuotientGroup.mk hφ.eq
  · obtain ⟨φ, hφ, rfl⟩ := BirmanHilden.exists_commute_of_genus_two Sg hι c
    exact Subgroup.mem_map_of_mem _
      ((fibrePreserving_eq_centralizer (hq.apply_eq_iff_of_involutive hι.1)).ge
        (Subgroup.mem_centralizer_singleton_iff.2 hφ))

end Surface
