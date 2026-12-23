/-
The link-splitting spectral sequence of Batson and Seed over a commutative ring: statement.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Homology.PageInftyModule
import Canon.Homology.SpectralSequence
import Canon.Khovanov.BatsonSeed
import Canon.StandardForms.BatsonSeed
import Canon.StandardForms.SplitAlong
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The link-splitting spectral sequence over a commutative ring

For a diagram of a link, a sign assignment and weights of the components in a commutative ring,
the deformed Khovanov complex gives a spectral sequence from Khovanov homology.  When differences
of different weights are invertible it ends at the Khovanov homology of the split union of the
sublinks of equal weight.
-/

open scoped Manifold DirectSum
open Metric

namespace StandardForms.BatsonSeed

open Diagram FilteredComplex KhovanovB

universe u

/-- **The Batson–Seed link-splitting spectral sequence, standard form.**  Let `K` be a link of the
3-sphere with `n` components, `R` a commutative ring and `w` any weights of the components in `R`.
Numbered diagrams `(D, o, e)` of `K` exist, the bigraded Khovanov homology over `R` is the same
for all diagrams, each diagram has sign assignments, and for each of these:

* the chains are a finitely generated module, the deformed differential `d` squares to zero and
  preserves the finite decreasing filtration `G p`, the step `-p` of the quantum filtration;
* the graded piece of index `p` is the Khovanov chains of quantum degree `n - 2 p`, with
  Khovanov's differential, by the projection to that degree;
* the page `E₁` is `Kh(K; R)` with its bigrading: the `p`-th term is the sum of the groups of
  quantum degree `n - 2 p`, the class of a cycle of bidegree `(i, j)` going to its class in
  bidegree `(i, j)`, and the terms together are all the groups;
* the sequence degenerates at a finite page, and its limit page is the associated graded module
  of the homology `H` of `d` for the induced filtration;
* if the difference of any two different weights is a unit, then split unions of the sublinks
  `K^(r)` of equal weight and their diagrams exist, and for every one of them `H` is isomorphic
  as an `R`-module to its Khovanov homology over `R`.

Catalogue: qt-thm-w-std-batsonseed-link-splitting-spectral-sequence -/
theorem batsonSeed_spectralSequence_standard {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      (∀ (D₁ : PD) (o₁ : D₁.Orientation) (D₂ : PD) (o₂ : D₂.Orientation),
        D₁.IsDiagramOfSphere o₁ K → D₂.IsDiagramOfSphere o₂ K →
          ∀ i j, Nonempty (homology R D₁ o₁ i j ≃ₗ[R] homology R D₂ o₂ i j)) ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          Module.Finite R (EnhancedState D → R) ∧
          (let d := batsonSeedDifferential R D s (fun a => w (e a))
           let G := fun p => batsonSeedFiltration R D o (-p)
           let nPos : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card
           let nNeg : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
           ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, G p = ⊤) ∧ ∀ p ≥ p₁, G p = ⊥) ∧
            (∀ p : ℤ, quantumGrading R D o ((n : ℤ) - 2 * p) ≤ G p ∧
              ∃ φ : (↥(G p) ⧸ (G (p + 1)).submoduleOf (G p)) ≃ₗ[R]
                ↥(quantumGrading R D o ((n : ℤ) - 2 * p)),
              (∀ (x : ↥(G p)) (y : ↥(quantumGrading R D o ((n : ℤ) - 2 * p))),
                (x : EnhancedState D → R) = y → φ (Submodule.Quotient.mk x) = y) ∧
              ∀ x y : ↥(G p), (y : EnhancedState D → R) = d x →
                (φ (Submodule.Quotient.mk y) : EnhancedState D → R) =
                  differential R D (φ (Submodule.Quotient.mk x) : EnhancedState D → R)) ∧
            (∀ p : ℤ, ∃ φ : page d d G G G 1 p ≃ₗ[R]
                ⨁ i : ℤ, homology R D o i ((n : ℤ) - 2 * p),
              ∀ (i : ℤ) (y : ↥(LinearMap.ker (differential R D) ⊓
                  bracketPiece R D (i + nNeg) ((n : ℤ) - 2 * p - nPos + 2 * nNeg))),
                ∃ (hy : (y : EnhancedState D → R) ∈ G p) (hdy : d y ∈ G (p + 1)),
                  φ (pageClass d d G G G 1 p y hy hdy) =
                    DirectSum.lof R ℤ (fun i => homology R D o i ((n : ℤ) - 2 * p)) i
                      (Submodule.Quotient.mk y)) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[R]
              ⨁ ij : ℤ × ℤ, homology R D o ij.1 ij.2) ∧
            (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
              pageDifferential d d d G G G G hd hd r p = 0 ∧
                Nonempty (page d d G G G r p ≃ₗ[R] pageInfty d d G G G p)) ∧
            Converges d d G G G ∧
            ((∀ a b : Fin n, w a ≠ w b → IsUnit (w a - w b)) →
              (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                IsSplitUnionOfSublinks K w K' ∧ D'.IsDiagramOfSphere o' K') ∧
              ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                IsSplitUnionOfSublinks K w K' → D'.IsDiagramOfSphere o' K' →
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[R] ⨁ ij : ℤ × ℤ, homology R D' o' ij.1 ij.2))) := sorry

end StandardForms.BatsonSeed
