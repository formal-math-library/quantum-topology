/-
Statements of the Birman–Hilden theorems for the hyperelliptic involution.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.HyperellipticHomeomorph
import Canon.Surface.SymmetricMappingClass
import Canon.Manifold.Orientation.Sphere
import Canon.Topology.OrbitMap

/-!
# The Birman–Hilden theorems: statements
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The Birman–Hilden theorem for a hyperelliptic involution `ι` in genus `g ≥ 2`.  The sphere is
the quotient `S/⟨ι⟩`.  For an orbit map `q` onto the sphere the fixed points give `2 g + 2` marked
points there, the symmetric mapping class group consists of the classes with a representative
commuting with `ι`, and sending such a representative to the map it induces on the sphere gives a
surjective homomorphism from that group whose kernel is the subgroup of order two of the class of
`ι`; so the quotient by it is the mapping class group of the marked sphere.

Catalogue: qt-thm-w-birmanhilden-theorem-for-the-hyperelliptic-invol
First proved or stated (we believe): Birman, Hilden (1971), On the mapping class groups of closed surfaces as covering spaces. -/
theorem exists_symmetricMod_hom_sphere {g : ℕ} (hg : 2 ≤ g) (Sg : ClosedOriented S g)
    {ι : homeoGroup Sg.orientation (∅ : Set S)} (hι : IsHyperellipticHomeomorph Sg.orientation g ι) :
    (∃ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q) ∧
      ∀ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q →
          (q '' Function.fixedPoints (ι : S ≃ₜ S)).ncard = 2 * g + 2 ∧
            (∀ c, c ∈ symmetricMod Sg.orientation (∅ : Set S) q ↔
              ∃ f : homeoGroup Sg.orientation (∅ : Set S),
                Commute f ι ∧ QuotientGroup.mk f = c) ∧
            ∃ Φ : symmetricMod Sg.orientation (∅ : Set S) q →*
                HomeoMod (Manifold.sphereOrientation 2) (q '' Function.fixedPoints (ι : S ≃ₜ S)),
              (∀ (f : homeoGroup Sg.orientation (∅ : Set S))
                  (hf : (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) ∈
                    symmetricMod Sg.orientation (∅ : Set S) q),
                  Commute f ι → ∃ h : homeoGroup (Manifold.sphereOrientation 2)
                      (q '' Function.fixedPoints (ι : S ≃ₜ S)),
                    (∀ x, (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ _) (q x) =
                        q ((f : S ≃ₜ S) x)) ∧
                      Φ ⟨QuotientGroup.mk f, hf⟩ = QuotientGroup.mk h) ∧
                Function.Surjective Φ ∧
                Φ.ker.map (symmetricMod Sg.orientation (∅ : Set S) q).subtype =
                  Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod Sg.orientation (∅ : Set S)) ∧
                orderOf (QuotientGroup.mk ι : HomeoMod Sg.orientation (∅ : Set S)) = 2 ∧
                ∃ _ : ((Subgroup.zpowers
                      (QuotientGroup.mk ι : HomeoMod Sg.orientation (∅ : Set S))).subgroupOf
                    (symmetricMod Sg.orientation (∅ : Set S) q)).Normal,
                  Nonempty ((symmetricMod Sg.orientation (∅ : Set S) q ⧸ (Subgroup.zpowers
                      (QuotientGroup.mk ι : HomeoMod Sg.orientation (∅ : Set S))).subgroupOf
                    (symmetricMod Sg.orientation (∅ : Set S) q)) ≃*
                      HomeoMod (Manifold.sphereOrientation 2)
                        (q '' Function.fixedPoints (ι : S ≃ₜ S))) := sorry

/-- In genus two every mapping class commutes with the class of a hyperelliptic involution `ι`
and has a representative commuting with `ι`.  The sphere is the quotient `S/⟨ι⟩`, and the
symmetric mapping class group of an orbit map onto the sphere is the whole mapping class group.

Catalogue: qt-thm-w-genus-two-mapping-classes-all-commute-with-the-h
First proved or stated (we believe): Bergau, Mennicke (1960), Über topologische Abbildungen der Brezelfläche vom Geschlecht 2; Birman, Hilden (1971), On the mapping class groups of closed surfaces as covering spaces. -/
theorem symmetricMod_eq_top_of_genus_two (Sg : ClosedOriented S 2)
    {ι : homeoGroup Sg.orientation (∅ : Set S)} (hι : IsHyperellipticHomeomorph Sg.orientation 2 ι) :
    (∃ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q) ∧
      (∀ c : HomeoMod Sg.orientation (∅ : Set S),
          c * QuotientGroup.mk ι = QuotientGroup.mk ι * c) ∧
        (∀ c : HomeoMod Sg.orientation (∅ : Set S),
          ∃ φ : homeoGroup Sg.orientation (∅ : Set S), Commute φ ι ∧ QuotientGroup.mk φ = c) ∧
        ∀ q : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          Homeomorph.IsOrbitMap (ι : S ≃ₜ S) q →
            symmetricMod Sg.orientation (∅ : Set S) q = ⊤ := sorry

end Surface
