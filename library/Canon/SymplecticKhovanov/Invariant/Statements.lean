/-
Symplectic Khovanov cohomology: statements of its invariance and of its comparison.
-/
import Canon.Braid.Closure
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.SymplecticKhovanov.Invariant.GradedCohomology
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Data
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.Algebra.DirectSum.Module

/-!
# The theorems of Seidel–Smith and Abouzaid–Smith

Symplectic Khovanov cohomology is an invariant of oriented links, and in characteristic zero it
is Khovanov homology with the bigrading collapsed to `i - j`.  The fibres of the slice have the form
of an asymptotically homogeneous potential in the first theorem, and the form induced from the
matrices in the second.
-/

open scoped Manifold DirectSum ContDiff
open Set Metric Braid
open HeegaardFloer (CoherentOrientation)

namespace SymplecticKhovanov

section

open KahlerPotential

/-- **Seidel–Smith: symplectic Khovanov cohomology is an invariant of oriented links.** For `n ≥ 1`
the regular values of the adjoint quotient on the slice are the configurations of `2n` distinct
points with sum zero, and the fibres over them are smooth of dimension `2n`.  The slice has the
Kähler form `-ddᶜψ` of an asymptotically homogeneous potential `ψ = slicePotential n φ`, any one
with an exponent `α > n`; there are such potentials for each `α > n`.  Rescaled transport along
loops of centred configurations gives every class of loops an exact symplectomorphism of the fibre,
unique up to Hamiltonian isotopy, and is multiplicative; at increasing real points each braid has
loops and each loop represents one braid.  There the nested matching has Lagrangians, which are
compact, exact, diffeomorphic to a product of `n` two-spheres and Hamiltonian isotopic to each
other, and every braid on `n` strands has data for its cohomology, whose second Lagrangian is
isotopic to the monodromy image of the first, whose intersection points each have one degree, whose
differential squares to zero and which have a cohomology over every commutative ring.  Braids whose
closures are isotopic as oriented links, with any numbering of the components, have isomorphic
cohomology in each degree, whatever the potentials and the data: over the field with two elements,
where strips count without signs, and over every commutative ring.  The source states it for the
integers, as an isomorphism of graded abelian groups.

Catalogue: qt-thm-w-seidelsmith-symplectic-khovanov-cohomology-is-a
First proved or stated (we believe): Seidel, Smith (2004), A link invariant from the symplectic geometry of nilpotent slices. -/
theorem seidelSmith_isLinkInvariant :
    (∀ n : ℕ, 1 ≤ n →
      (∀ μ : Fin (2 * n) → ℂ, ∑ k, μ k = 0 →
        ((∀ y ∈ fibre n μ, Function.Surjective (fderiv ℂ (adjointQuotient n) y)) ↔
          Function.Injective μ) ∧
        (Function.Injective μ → (fibre n μ).Nonempty ∧
          HigherBord.IsSubmanifold (4 * n) (fibre n μ) ∧
          ∀ y ∈ fibre n μ,
            Module.finrank ℂ
              (LinearMap.ker (fderiv ℂ (adjointQuotient n) y).toLinearMap) = 2 * n)) ∧
      (∀ c : Fin (2 * n - 1) → ℂ, ∃ μ : Fin (2 * n) → ℂ,
        ∑ k, μ k = 0 ∧ adjointQuotient n ⁻¹' {c} = fibre n μ) ∧
      (∀ α : ℝ, n < α → ∃ φ, IsSlicePotential n α φ) ∧
      ∀ (α : ℝ) (φ : ℕ → ℂ → ℝ), IsSlicePotential n α φ →
      (∀ μ : Fin (2 * n) → ℂ, Function.Injective μ → ∑ k, μ k = 0 →
        ∀ a, IsConfigurationOf μ a →
        (∀ p : Path a a,
          ∃ (γ : ℝ → Fin (2 * n) → ℂ) (q : Path a a) (Φ : Slice n → Slice n),
            IsCentredLoop μ γ ∧ IsTraceOf γ q ∧ q.Homotopic p ∧
              KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ) ∧
        (∀ γ, IsCentredLoop μ γ →
          ∃ Φ, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ) ∧
        (∀ (γ γ' : ℝ → Fin (2 * n) → ℂ) (p p' : Path a a) (Φ Φ' : Slice n → Slice n),
          IsCentredLoop μ γ → IsCentredLoop μ γ' → IsTraceOf γ p → IsTraceOf γ' p' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          p.Homotopic p' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) Φ Φ') ∧
        (∀ (γ γ' γ'' : ℝ → Fin (2 * n) → ℂ) (p p' p'' : Path a a)
          (Φ Φ' Φ'' : Slice n → Slice n),
          IsCentredLoop μ γ → IsCentredLoop μ γ' → IsCentredLoop μ γ'' →
          IsTraceOf γ p → IsTraceOf γ' p' → IsTraceOf γ'' p'' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ'' s)) Φ'' →
          p''.Homotopic (p.trans p') →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) (Φ' ∘ Φ) Φ'')) ∧
      ∀ t : Fin (2 * n) → ℝ, StrictMono t → ∑ k, t k = 0 →
        (∀ β : BraidGroup (2 * n), ∃ γ, IsBraidLoop t β γ) ∧
        (∀ γ, IsCentredLoop (fun k => (t k : ℂ)) γ → ∃! β, IsBraidLoop t β γ) ∧
        (∀ (β : BraidGroup (2 * n)) γ γ' Φ Φ', IsBraidLoop t β γ → IsBraidLoop t β γ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n fun k => (t k : ℂ)) Φ Φ') ∧
        (∀ (β β' : BraidGroup (2 * n)) γ γ' γ'' Φ Φ' Φ'',
          IsBraidLoop t β γ → IsBraidLoop t β' γ' → IsBraidLoop t (β * β') γ'' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ'' s)) Φ'' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n fun k => (t k : ℂ)) (Φ ∘ Φ')
            Φ'') ∧
        (∃ L, KahlerPotential.IsNestedMatchingLagrangian φ n t L) ∧
        (∀ L, KahlerPotential.IsNestedMatchingLagrangian φ n t L →
          IsCompactExactLagrangian (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L ∧
          IsSpherePower n L ∧
          ∀ L', KahlerPotential.IsNestedMatchingLagrangian φ n t L' →
            AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L L') ∧
        ∀ β : BraidGroup n,
          (∃ D : KahlerPotential.InvariantData φ n β, D.points = t) ∧
          ∀ (D : KahlerPotential.InvariantData φ n β), D.points = t →
            (∀ x, ∃! k, D.floer.HasDegree x k) ∧
            D.floer.differential ∘ₗ D.floer.differential = 0 ∧
            (∀ (R : Type) [CommRing R], ∃ V, D.IsCohomologyOver R V) ∧
            ∀ Φ, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (D.loop s)) Φ →
              AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (t k : ℂ))
                ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
                (Φ '' D.lagrangian)) ∧
    ∀ (n n' : ℕ), 1 ≤ n → 1 ≤ n' → ∀ (α α' : ℝ) (φ φ' : ℕ → ℂ → ℝ),
      IsSlicePotential n α φ → IsSlicePotential n' α' φ' →
      ∀ (β : BraidGroup n) (β' : BraidGroup n') (m : ℕ)
      (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure β K → IsClosure β' K' → K.Equivalent K' →
      ∀ (D : KahlerPotential.InvariantData φ n β) (D' : KahlerPotential.InvariantData φ' n' β')
        (k : ℤ),
        Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) ∧
        ∀ (R : Type) [CommRing R] (V V' : ℤ → ModuleCat R),
          D.IsCohomologyOver R V → D'.IsCohomologyOver R V' → Nonempty (V k ≃ₗ[R] V' k) := sorry

end

open EmbeddedKahler

/-- **Abouzaid–Smith: symplectic Khovanov cohomology agrees with Khovanov homology in
characteristic zero.**  An oriented link in the three-sphere, not empty, is the closure of a
braid on `n ≥ 1` strands.  Such a braid has data for its cohomology at all increasing real points
with sum zero: in a smooth fibre, a compact exact Lagrangian diffeomorphic to a product of `n`
two-spheres and a monodromy carrying it, up to isotopy, to the second Lagrangian.  Each
intersection point of the data has one degree.  Over every field the data have a cohomology, and
the signed count of strips for every coherent system of orientations is a differential.  Up to
isomorphism the cohomology depends only on the oriented link, not on the data and the system; in
characteristic zero its part of degree `k` is the sum of the Khovanov homology groups of bidegrees
`(i, i - k)`, computed from any diagram of the link, and diagrams exist.

The left-handed trefoil shows that the conventions of the two sides fit: its cohomology is the one
that Seidel and Smith find by geometry, and with the other sign of the quantum degrees, of the
crossings or of both it would not be Khovanov's
(`SymplecticKhovanov.cohomology_leftTrefoil`).

Catalogue: qt-thm-w-abouzaidsmith-symplectic-khovanov-cohomology-agr
First proved or stated (we believe): Abouzaid, Smith (2015), Khovanov homology from Floer cohomology. -/
theorem abouzaidSmith_khovanov_charZero {c : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) :
    (1 ≤ c → ∃ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n ∧ IsClosure β L ∧ K.IsotopicB L.toSphere) ∧
    (∃ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K) ∧
    ∀ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n → IsClosure β L → K.IsotopicB L.toSphere →
      (∀ t : Fin (2 * n) → ℝ, StrictMono t → ∑ k, t k = 0 →
        ∃ D : InvariantData n β, D.points = t) ∧
      (∀ D : InvariantData n β,
        HigherBord.IsSubmanifold (4 * n) (fibre n fun k => (D.points k : ℂ)) ∧
        IsCompactExactLagrangian (fibre n fun k => (D.points k : ℂ)) D.lagrangian ∧
        IsSpherePower n D.lagrangian ∧
        (∀ x, ∃! k, D.floer.HasDegree x k) ∧
        ∃ Φ, IsMonodromy (fun s => fibre n (D.loop s)) Φ ∧
          AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ))
            ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
            (Φ '' D.lagrangian)) ∧
      ∀ (F : Type) [Field F],
        (∀ D : InvariantData n β, (∃ V, D.IsCohomologyOver F V) ∧
          ∀ o : CoherentOrientation ({(D.floer.J ·)} : Set _) (D.floer.ι ⁻¹' D.lagrangian)
              (D.floer.ι ⁻¹' (D.floer.flow 1 ''
                ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian))),
            D.floer.differentialOver F o ∘ₗ D.floer.differentialOver F o = 0) ∧
        (∀ (n' : ℕ) (β' : BraidGroup n')
          (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
          1 ≤ n' → IsClosure β' L' → K.IsotopicB L'.toSphere →
          ∀ (D : InvariantData n β) (D' : InvariantData n' β') (V V' : ℤ → ModuleCat F),
            D.IsCohomologyOver F V → D'.IsCohomologyOver F V' →
              ∀ k, Nonempty (V k ≃ₗ[F] V' k)) ∧
        (CharZero F → ∀ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K →
          ∀ (D : InvariantData n β) (V : ℤ → ModuleCat F), D.IsCohomologyOver F V → ∀ k,
            Nonempty (V k ≃ₗ[F] ⨁ i : ℤ, KhovanovB.homology F P oP i (i - k))) := sorry

end SymplecticKhovanov
