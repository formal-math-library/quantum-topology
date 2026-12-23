/-
Proof of the theorem of Birman and Hilden for the hyperelliptic involution.
-/
import Canon.Lemmas.Surface.BirmanHilden.Symmetric
import Canon.Lemmas.Surface.SymmetricMappingClass
import Canon.Surface.SymmetricMappingClass.Proofs.OrbitMap
import Canon.Surface.SymmetricMappingClass.Statements

/-!
# The theorem of Birman and Hilden: proof

The orbit map of a hyperelliptic involution is a double covering of the sphere branched at
`2 g + 2` points, so symmetric homeomorphisms descend and homeomorphisms of the marked sphere lift.

## Main results

* `Surface.exists_symmetricMod_hom_sphere_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The Birman–Hilden theorem for a hyperelliptic involution.

Route: the page quotes the theorem of Birman and Hilden, which
`BirmanHilden.exists_symmetricMod_hom` proves from the branched covering of
`BirmanHilden.exists_isBranchedOver`.  Symmetric maps descend by `BirmanHilden.exists_descend`,
maps of the marked sphere lift by `BirmanHilden.exists_centralizer_lift`, the deck class is not
trivial by `BirmanHilden.not_isotopicThrough_deck`.  As in the proof of Birman and Hilden, a
symmetric map isotopic to the identity fixes a branch point of the surface, whose track is
null-homotopic (`BirmanHilden.eq_and_mk_eq_refl_of_symmetric`), so the isotopy can fix it too
(`BirmanHilden.isotopicThrough_fixing_of_symmetric`).  Departure: they go on to the other branch
points and then apply the theorem on unbranched coverings, which needs the uniqueness of roots in
the fundamental group.  Here one point is enough for the descent of isotopies,
`BirmanHilden.mk_eq_one_of_descend`: the descended map is isotopic to a product of half-twists
(`Braid.SphereMotion.exists_wordSphere_isotopic`) that acts by a conjugation on the free product of
groups of order two (`BirmanHilden.exists_conj_of_fixing`), and such a product is isotopic to the
identity on the marked sphere (`BirmanHilden.isotopicThrough_wordSphere_one`). -/
theorem exists_symmetricMod_hom_sphere_proved {g : ℕ} (hg : 2 ≤ g) (Sg : ClosedOriented S g)
    {ι : homeoGroup Sg.orientation (∅ : Set S)}
    (hι : IsHyperellipticHomeomorph Sg.orientation g ι) :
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
                        (q '' Function.fixedPoints (ι : S ≃ₜ S))) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨q₀, hq₀, hfib₀⟩ := BirmanHilden.exists_isBranchedOver Sg hι
  refine ⟨exists_isOrbitMap_sphere Sg hι, fun q hq => ?_⟩
  have hfib := hq.apply_eq_iff_of_involutive hι.1
  obtain ⟨hcard, h⟩ := BirmanHilden.exists_symmetricMod_hom (n := 2 * g + 1) (by omega) ⟨g, rfl⟩
    hq₀ hfib₀ hq.isQuotientMap.surjective hfib
  refine ⟨hcard, fun c => ?_, h⟩
  rw [symmetricMod_eq_map_centralizer hfib, Subgroup.mem_map]
  exact exists_congr fun f => and_congr Subgroup.mem_centralizer_singleton_iff Iff.rfl

end Surface
