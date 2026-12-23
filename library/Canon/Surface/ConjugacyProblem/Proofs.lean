/-
Proof of the decidability of conjugacy in mapping class groups of surfaces.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Algorithm
import Canon.Surface.ConjugacyProblem.Proofs.Double.Exists
import Canon.Surface.ConjugacyProblem.Proofs.Double.Reads
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Main
import Canon.Surface.ConjugacyProblem.Proofs.Model.Family
import Canon.Surface.ConjugacyProblem.Proofs.Small
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Bound
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.ConjBound
import Canon.Surface.ConjugacyProblem.Statements

/-!
# The conjugacy problem in mapping class groups

Every mapping class of a listed surface is that of an encoded homeomorphism, and conjugacy of the
classes of two encoded homeomorphisms is decided by a search over short states.

## Main results

* `Surface.exists_algorithm_isConj_mappingClass_proved`: Hemion's theorem.
-/

open Homeomorph NormalSurfaces.Conjugacy

namespace Surface

/-- **Hemion's theorem**: mapping classes of a listed surface have encoded representatives and
their conjugacy is decidable.

Route: this departs from Hemion's ordering of systems of curves; no Nielsen-Thurston theory, no
hyperbolic metric and no generators of the mapping class group are used.  Representatives: a cell
system is straightened, the map is coned and its vertices rounded to rational points
(`exists_isEncodingOf_mk_eq`).  Reduction to closed surfaces: a certificate of the double is found
by an unbounded search which halts (`exists_checksDouble_of_isListedSurface`); by it, an invariant
multicurve on the double and Dehn-Nielsen-Baer (`Surface.toOuterMulAut_surjective_proved`) classes
are outer automorphisms of a surface group (`readsConjugacy_of_checksDouble`), whose word problem
is decided by residual finiteness (`exists_computable_isOne`).  Decision: conjugators in the
surface group are bounded by counting walls of a tiling in genus two and cyclic coverings
(`exists_conjugatorBound`); multicurves are short in a marking given by pants decompositions
(`MarkedSurface.exists_marking`); two states with short data are joined by a chain of short steps
with a computable bound (`exists_connectBound_of_isSmallOuter`), found by shortest curves, twists
and band sums along invariant multicurves (`Toolkit.joined`, `MarkedSurface.twistLaws`,
`exists_isSmallOuter_of_inter`), so a search in a finite graph answers
(`exists_partrec_isConj_mappingClass`).  The sphere, disc, torus and annulus are settled apart
(`exists_partrec_smallCases`). -/
theorem exists_algorithm_isConj_mappingClass_proved :
    (∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c) →
      ConnectedSpace (Manifold3.tetrahedraSpace c) →
      Nonempty (TopManifold.Orientation 2 (Manifold3.tetrahedraSpace c)) →
      ∀ h : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c, ∃ e f,
        PLEncoding.IsEncodingOf c e f ∧ MappingClassGroup.mk f = MappingClassGroup.mk h) ∧
    ∃ A : (ℕ × List (List ℕ)) × (List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
        (List (List ℕ) × List (List ℕ) × List (List ℕ)) →. Bool, Partrec A ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c) →
        ConnectedSpace (Manifold3.tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 2 (Manifold3.tetrahedraSpace c)) →
        ∀ ef eg, ∀ f g : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c,
          PLEncoding.IsEncodingOf c ef f → PLEncoding.IsEncodingOf c eg g →
          ∃ b : Bool, b ∈ A (c, ef, eg) ∧
            (b = true ↔ IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g)) := by
  refine ⟨fun c hM _ _ h => exists_isEncodingOf_mk_eq hM h, ?_⟩
  obtain ⟨L, b, hL, hb, hsmallOuter⟩ := exists_isSmallOuter_of_inter
  obtain ⟨Φ, hΦ, hconnect⟩ := exists_connectBound_of_isSmallOuter hL hb hsmallOuter
  obtain ⟨β, hβ, hbound⟩ := exists_conjugatorBound
  obtain ⟨A, hA, hA'⟩ := exists_computable_isOne
  obtain ⟨Q, hQ, hsmall⟩ := exists_partrec_smallCases hA' hA
  obtain ⟨R, hR, hRspec⟩ := exists_partrec_isConj_mappingClass hΦ hβ hconnect hbound hA
    (fun c hc => exists_checksDouble_of_isListedSurface hA' hc)
    (fun c z hc hz h => readsConjugacy_of_checksDouble hA' hc hz h) hQ hsmall
  exact ⟨R, hR, fun c h₁ h₂ h₃ => hRspec c ⟨h₁, h₂, h₃⟩⟩

end Surface
