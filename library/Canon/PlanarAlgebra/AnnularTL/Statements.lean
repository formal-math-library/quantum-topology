import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.FurtherNotions.AffineHilbertRep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statements: Hilbert representations of the shaded annular Temperley–Lieb category
-/

universe u v

namespace AnnularTL

/-- **Irreducible Hilbert annular Temperley–Lieb modules for `δ > 2`** (Jones). Let `V` be an
irreducible finite-dimensional Hilbert representation of the shaded category `ATL(δ)`, `δ > 2`,
of lowest weight `k`.

The shaded diagrams contain the radial ones and are closed under gluing and reflection, so that
`ATL(δ)` is a category with involution.

* (a) If `k ≥ 1`, the space at `[k]` is one-dimensional and the rotation `ρ_k` acts on it by some
  `ω` with `ω ^ k = 1`, and the space at `[k + 1]` has dimension `2k + 2`, one for each place of
  a cap; two such representations are isomorphic iff their values of `ω` agree.
* (b) If `k = 0`, the double loop acts on the spaces at `0⁺` and `0⁻` as one scalar `t ≥ 0`; two
  such representations are isomorphic iff they have the same `t` and, when `t = 0`, the same
  empty objects with nonzero spaces.

Catalogue: qt-thm-w-jones-irreducible-hilbert-annular-temperleylieb
First proved or stated (we believe): Jones (2001), The annular structure of subfactors. -/
theorem irreducible_classification_of_two_lt (δ : ℝ) (hδ : 2 < δ) :
    ((∀ x : ShadedObj, Diagram.IsShaded x x (Diagram.rotation x.size 0)) ∧
      (∀ (x y z : ShadedObj) (E : Diagram y.size z.size) (D : Diagram x.size y.size),
        Diagram.IsShaded y z E → Diagram.IsShaded x y D → Diagram.IsShaded x z (E.comp D)) ∧
      ∀ (x y : ShadedObj) (D : Diagram x.size y.size),
        Diagram.IsShaded x y D → Diagram.IsShaded y x D.adjoint) ∧
    (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ,
      V.IsFiniteDimensional → V.IsIrreducible →
      (∀ k : ℕ+, V.HasLowestWeight k →
        Module.finrank ℂ (V.space (.marked k)) = 1 ∧
          (∃ ω : ℂ, ω ^ (k : ℕ) = 1 ∧
            V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _) ∧
          Module.finrank ℂ (V.space (.marked (k + 1))) = 2 * ((k : ℕ) + 1)) ∧
      (V.HasLowestWeight 0 →
        ∃ t : ℝ, 0 ≤ t ∧
          ∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _)) ∧
    ∀ (V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ)
      (W : HilbertRep.{v} ShadedObj.size Diagram.IsShaded δ),
      V.IsFiniteDimensional → V.IsIrreducible → W.IsFiniteDimensional → W.IsIrreducible →
      (∀ (k : ℕ+) (ω ω' : ℂ), V.HasLowestWeight k → W.HasLowestWeight k →
        V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _ →
        W.map (ShadedDiagram.rho k) = ω' • ContinuousLinearMap.id ℂ _ →
        (V.UnitarilyEquivalent W ↔ ω = ω')) ∧
      ∀ t t' : ℝ, V.HasLowestWeight 0 → W.HasLowestWeight 0 →
        (∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _) →
        (∀ s, W.map (ShadedDiagram.doubleLoop s) = (t' : ℂ) • ContinuousLinearMap.id ℂ _) →
        (V.UnitarilyEquivalent W ↔ t = t' ∧
          (t = 0 → ∀ s, Nontrivial (V.space (.empty s)) ↔ Nontrivial (W.space (.empty s)))) :=
  sorry

/-- **Hilbert representations of annular Temperley–Lieb at `δ = 2cos(π/n)`** (Jones–Reznikoff).
The shaded diagrams form a category with involution, as they contain the radial ones and are
closed under gluing and reflection. Let `n ≥ 3` and `V` an irreducible Hilbert representation of
lowest weight `k`. If `k > 0` the lowest weight vectors form a line, on which the rotation acts by
some `ω` with `ω ^ k = 1`. If `k = 0` the spaces at `0₊`, `0₋` have dimension at most one, the
double loop acts on them by one scalar `t ≥ 0`, both are nonzero if `t > 0`, and exactly one is
nonzero if `t = 0`. So each irreducible has exactly one valid invariant; irreducibles with the same
invariant are unitarily equivalent and conversely; the invariant of every irreducible, in whatever
universe its spaces lie, has a lowest weight module with a positive semidefinite invariant form;
and each invariant with such a form arises from exactly one irreducible.

Here isotopies may turn the circles of the annulus, so that whole turns act trivially. The last two
parts say the same of the affine category, where isotopies fix both circles: an irreducible Hilbert
representation is determined by its invariant, in which `ω` may be any scalar of modulus one such
that the cell modules `W_{2k,z}` of Graham and Lehrer, `z ^ 2 = ω`, carry a positive semidefinite
invariant form; those with `ω ^ k = 1`, and those of lowest weight zero, are the representations in
which whole turns act trivially.

Catalogue: qt-thm-w-jonesreznikoff-classification-of-hilbert-represe

First proved or stated (we believe): Jones (2001), The annular structure of subfactors [annular category: invariants and positivity criterion]; Jones, Reznikoff (2006), Hilbert space representations of the annular Temperley–Lieb algebra [affine category].
See more: jones-annular-structure-subfactors p.24
Convention: isotopies may turn the two circles, so `ω ^ k = 1`; the last two parts hold the circles fixed: there `ω` is any scalar whose lowest weight module has a positive semidefinite invariant form, and the irreducible is the quotient by the kernel of the form, as on the cited page. -/
theorem irreducible_classification_root_of_unity (n : ℕ) (hn : 3 ≤ n) (δ : ℝ)
    (hδ : δ = 2 * Real.cos (Real.pi / n)) :
    ((∀ x : ShadedObj, Diagram.IsShaded x x (Diagram.rotation x.size 0)) ∧
      (∀ (x y z : ShadedObj) (E : Diagram y.size z.size) (D : Diagram x.size y.size),
        Diagram.IsShaded y z E → Diagram.IsShaded x y D → Diagram.IsShaded x z (E.comp D)) ∧
      ∀ (x y : ShadedObj) (D : Diagram x.size y.size),
        Diagram.IsShaded x y D → Diagram.IsShaded y x D.adjoint) ∧
    (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, V.IsIrreducible →
      (∀ k : ℕ+, V.HasLowestWeight k →
        Module.finrank ℂ (V.lowestWeightVectors (.marked k)) = 1 ∧
          ∃ ω : ℂ, ω ^ (k : ℕ) = 1 ∧
            ∀ v ∈ V.lowestWeightVectors (.marked k), V.map (ShadedDiagram.rho k) v = ω • v) ∧
      (V.HasLowestWeight 0 →
        (∀ s, Module.rank ℂ (V.space (.empty s)) ≤ 1) ∧
          ∃ t : ℝ, 0 ≤ t ∧
            (∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _) ∧
            (0 < t → ∀ s, Nontrivial (V.space (.empty s))) ∧
            (t = 0 → ∃! s, Nontrivial (V.space (.empty s)))) ∧
      ∃! inv : Invariant, inv.IsValid ∧ V.HasInvariant inv) ∧
    (∀ (V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ)
      (W : HilbertRep.{v} ShadedObj.size Diagram.IsShaded δ), V.IsIrreducible → W.IsIrreducible →
      ∀ inv inv' : Invariant, inv.IsValid → V.HasInvariant inv →
        inv'.IsValid → W.HasInvariant inv' → (V.UnitarilyEquivalent W ↔ inv = inv')) ∧
    (∀ inv : Invariant, inv.IsValid →
      (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, V.IsIrreducible →
          V.HasInvariant inv → inv.CarriesPositiveForm δ) ∧
        (inv.CarriesPositiveForm δ →
          ∃ V : HilbertRep.{0} ShadedObj.size Diagram.IsShaded δ,
            V.IsIrreducible ∧ V.HasInvariant inv ∧
              ∀ W : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, W.IsIrreducible →
                W.HasInvariant inv → V.UnitarilyEquivalent W)) ∧
    (∀ V : FurtherNotions.AffineHilbertRep.{u} δ, V.IsIrreducible →
      (∃! inv : Invariant, V.HasInvariant inv) ∧
      ∀ inv : Invariant, V.HasInvariant inv →
        (inv.IsValid ↔ ∀ (x y : ShadedObj) (D D' : {D // Diagram.IsShaded x y D}),
          D.1.LooselyEquivalent D'.1 → V.map D = V.map D') ∧
        (∀ (k : ℕ+) (ω : ℂ), inv = .rotation k ω →
          Module.finrank ℂ (V.space (.marked k)) = 1 ∧ ‖ω‖ = 1 ∧
            ∃ z : ℂˣ, (z : ℂ) ^ 2 = ω ∧ FurtherNotions.CarriesPositiveCellForm (2 * k) z δ) ∧
        ∀ W : FurtherNotions.AffineHilbertRep.{v} δ, W.IsIrreducible →
          (V.UnitarilyEquivalent W ↔ W.HasInvariant inv)) ∧
    ∀ (k : ℕ+) (z : ℂˣ), FurtherNotions.CarriesPositiveCellForm (2 * k) z δ →
      ∃ V : FurtherNotions.AffineHilbertRep.{0} δ,
        V.IsIrreducible ∧ V.HasInvariant (.rotation k ((z : ℂ) ^ 2)) :=
  sorry

end AnnularTL
