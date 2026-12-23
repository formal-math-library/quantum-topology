/-
The annular grading filters the Khovanov complex, standard form: statement.
-/
import Canon.StandardForms.AnnularFiltration
import Canon.Khovanov.AnnularHomology

/-!
# The annular filtration and its associated graded complex

For every diagram on the annulus and every sign assignment the Khovanov differential is filtered,
its grading-preserving part is the differential of the associated graded complex, and the annular
grading is the intersection number of the directed circles with the arc from `X` to infinity.
-/

namespace StandardForms.AnnularFiltration

open Diagram KhovanovB

/-- **The annular grading filters the Khovanov complex, standard form.**  Let `(A, o)` be an
oriented diagram on the annulus with its arc `γ` from `X` to infinity, let `σ` be a sign
assignment of its cube of resolutions, `d` the Khovanov differential over `ℤ` with these signs
and `∂₀` its part preserving the annular grading.  The chains are the direct sum of their parts
of tridegree `(i, q, k)`; `d` squares to zero, maps every `F_m` into itself and raises `i` by one
keeping `q`; `∂₀` has tridegree `(1, 0, 0)` and squares to zero, and `∂₋ = d - ∂₀` strictly
lowers `k`.  The chains with `∂₀` are isomorphic to the associated graded complex of `F`, the part
of tridegree `(i, q, m)`, which lies in `F_m`, going to the classes of its chains in `F_m /
F_(m-1)`.  Finally, for every generator the circles can be directed as its labels say, on every
circle that `γ` meets, and however this is done `k` is the intersection number of `γ` with them.

Catalogue: qt-thm-w-std-the-annular-grading-filters-the-khovanov-complex

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.9

Convention: A ranges over all codes of annular diagrams with their arcs, so in particular over the diagrams of all oriented annular links and all arcs missing the crossings; a circle that the arc does not meet may be directed either way, which adds nothing to the intersection number.
-/
theorem signedAnnularDifferential_associatedGraded (A : AnnularPD) (o : A.toPD.Orientation)
    (σ : (Fin A.toPD.numCrossings → Bool) → Fin A.toPD.numCrossings → ℤ)
    (hσ : IsSignAssignment A.toPD σ) :
    let d := signedDifferential ℤ A.toPD σ
    let d₀ := signedAnnularDifferential ℤ A σ
    let C := annularPiece ℤ A o
    let F := annularFiltration ℤ A
    DirectSum.IsInternal (fun t : ℤ × ℤ × ℤ => C t.1 t.2.1 t.2.2) ∧
      d ∘ₗ d = 0 ∧ d₀ ∘ₗ d₀ = 0 ∧
      (∀ i q k, ∀ f ∈ C i q k,
        d f ∈ (⨆ k' ≤ k, C (i + 1) q k') ∧
          d₀ f ∈ C (i + 1) q k ∧
          d f - d₀ f ∈ ⨆ k' < k, C (i + 1) q k') ∧
      (∀ m, ∀ f ∈ F m, d f - d₀ f ∈ F (m - 1)) ∧
      (∃ hd : ∀ m, ∀ f ∈ F m, d f ∈ F m,
        ∃ e : (EnhancedState A.toPD → ℤ) ≃ₗ[ℤ] associatedGraded ℤ A,
          (∀ i q m, ∀ f ∈ C i q m, ∃ hf : f ∈ F m,
            e f = DirectSum.of (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m
              (Submodule.Quotient.mk ⟨f, hf⟩)) ∧
          ∀ f, e (d₀ f) = associatedGradedMap ℤ A d hd (e f)) ∧
      ∀ x : EnhancedState A.toPD,
        (∃ r : (Fin A.toPD.numCrossings × ZMod 4) ⊕ (Fin A.toPD.loops × Bool) → Bool,
          IsLabelOrientation A x r) ∧
        ∀ r : (Fin A.toPD.numCrossings × ZMod 4) ⊕ (Fin A.toPD.loops × Bool) → Bool,
          IsLabelOrientation A x r → intersectionNumber A r = kDegree A x :=
  sorry

end StandardForms.AnnularFiltration
