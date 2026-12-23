/-
The invariant of integral homology spheres given by the core subalgebra `X_h` of the quantum
group over `ℂ⟦√h⟧`: statement.
-/
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm
import Canon.Hadic.BottomTangleInvariant
import Canon.Diagram.BottomClosure
import Canon.Kirby.Surgery
import Canon.Manifold3.HomologySphere
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The invariant `J_M` of Habiro and Lê: statement

Let `𝔤` be a finite-dimensional simple complex Lie algebra and `U_√h` its quantum group over
`ℂ⟦√h⟧`, a topological ribbon Hopf algebra.  Habiro and Lê show that the submodule `X_h` of
`U_√h` is a core subalgebra, and that the twist forms of a core subalgebra turn the universal
invariant of bottom tangles into an invariant of integral homology spheres.  The statement of
this file puts the two together.

A bottom tangle is given by a sliced diagram, and a surgery presentation of a manifold by such a
diagram with zero linking matrix, signs for its components and a framed link in the 3-sphere which
is the closure of the tangle; the surgery is done along this link with the signs as framings.
-/

open scoped Manifold ContDiff
open PowerSeries Metric

namespace QuantumGroup

namespace UhSqrt

/-- **The invariant `J_M` of integral homology spheres from the core subalgebra `X_h`** (Habiro
and Lê).  Let `C` be the Cartan datum of a finite-dimensional simple complex Lie algebra and `w`
a longest reduced word.  In the quantum group `U_√h` over `ℂ⟦X⟧`, `X = √h`, take the coproduct
`Δ`, the antipode `S`, the universal R-matrix `R` along `w` and the balanced element
`g = K_(-2ρ)`.  Then there is a subalgebra `B` of `U_√h` such that:

* the underlying submodule of `B` is `X_h`, formed along `w`, and `X_h` is the same for every
  longest reduced word;
* `B` is a core subalgebra of `U_√h`;
* there are linear forms `T₊` and `T₋` on `B` which, for every presentation
  `c = ∑ c'(i) ⊗ c''(i)` of the clasp element by two topological bases of `B` tending to `0`, are
  the twist forms of `B`, and the only ones: the pairings with the ribbon element
  `r = ∑ S(R₁) g R₂` and with its inverse `r⁻¹ = ∑ R₂ g R₁`;
* for every bottom tangle with `n` components and zero linking matrix, drawn by a sliced word
  `d`, the universal invariant `J_T` lies in `B^{⊗̂ n}`, the range of the map of completed tensor
  powers induced by the inclusion of `B`;
* the element `(T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ)(J_T)` of `ℂ⟦X⟧` depends only on the manifold: let `(M, o)` and
  `(M', o')` be oriented integral homology spheres related by an orientation-preserving
  diffeomorphism, obtained by surgery on the 3-sphere along the closures `K` and `K'` of bottom
  tangles with zero linking matrix, drawn by `d` and `d'`, the framings of the `i`-th components
  being changed to the signs `ε i` and `ε' i`; then for every element `z` of `B^{⊗̂ n}` with image
  `J_T` and every element `z'` of `B^{⊗̂ n'}` with image `J_T'`, the forms `T_ε₁ ⊗̂ ⋯ ⊗̂ T_εₙ` and
  `T_ε'₁ ⊗̂ ⋯ ⊗̂ T_ε'ₙ'` take the same value on `z` and on `z'`;
* every oriented integral homology sphere has such a presentation: it is obtained by surgery
  along the closure of a bottom tangle with zero linking matrix, for some signs of the
  components. So the value is an invariant of all integral homology spheres.

Catalogue: qt-cor-habiro-le-unified-quantum-invariant-of-integral-homology-sph
First proved or stated (we believe): Habiro, Le (2016), Unified quantum invariants for integral homology spheres associated with simple Lie algebras. -/
theorem exists_isCoreSubalgebra_and_twistForm_invariant {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (w : List I) (hw : C.IsLongestWord w) :
    let t : ℂ⟦X⟧ := (2⁻¹ : ℚ) • (X : ℂ⟦X⟧)
    let S : UhSqrt ℂ C →ₗ[ℂ⟦X⟧] UhSqrt ℂ C := UhB.antipode ℂ C t
    let R : Hadic.completedTensor ℂ (UhSqrt ℂ C) (UhSqrt ℂ C) := UhB.rMatrixOp ℂ C t hC.1 w
    let g : UhSqrt ℂ C := (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)
    ∃ B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C),
      Subalgebra.toSubmodule B = coreSubmodule ℂ C w ∧
      (∀ w' : List I, C.IsLongestWord w' → coreSubmodule ℂ C w' = coreSubmodule ℂ C w) ∧
      ∃ (hB : Hadic.IsCoreSubalgebra ℂ (UhB.comul ℂ C t) S R g B) (Tp Tm : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧),
        (∀ {ι : Type} (c' c'' : ι → B),
          Hadic.IsClaspPresentation ℂ S R B c' c'' →
          ∀ T : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧,
            (Hadic.IsTwistForm ℂ hB c' c'' 1 T ↔ T = Tp) ∧
              (Hadic.IsTwistForm ℂ hB c' c'' (-1) T ↔ T = Tm)) ∧
        (∀ (n : ℕ) (d : List (List Diagram.Elementary)),
          Diagram.Sliced.IsBottomTangle d n → Diagram.Sliced.bottomLinkingMatrix d n = 0 →
          Hadic.bottomTangleInvariant ℂ S R g d n ∈
            LinearMap.range (Hadic.completedPowerMap ℂ n B.val.toLinearMap)) ∧
        (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
          (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
          [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M'),
          Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          Manifold3.IsIntegralHomologySphere (𝓡 3) M' → o.Diffeomorphic o' →
          ∀ (n n' : ℕ) (d d' : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
            (ε' : Fin n' → ℤˣ)
            (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
            (K' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'),
            Diagram.Sliced.IsBottomTangle d n → Diagram.Sliced.bottomLinkingMatrix d n = 0 →
            Diagram.Sliced.IsClosureLink d n K →
            Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o →
            Diagram.Sliced.IsBottomTangle d' n' →
            Diagram.Sliced.bottomLinkingMatrix d' n' = 0 →
            Diagram.Sliced.IsClosureLink d' n' K' →
            Kirby.IsSurgery { toLink := K'.toLink, framing := fun i => (ε' i : ℤ) } M' o' →
            ∀ (z : Hadic.completedPower ℂ B n) (z' : Hadic.completedPower ℂ B n'),
              Hadic.completedPowerMap ℂ n B.val.toLinearMap z =
                Hadic.bottomTangleInvariant ℂ S R g d n →
              Hadic.completedPowerMap ℂ n' B.val.toLinearMap z' =
                Hadic.bottomTangleInvariant ℂ S R g d' n' →
              Hadic.completedPowerForm ℂ (fun i => if ε i = 1 then Tp else Tm) z =
                Hadic.completedPowerForm ℂ (fun i => if ε' i = 1 then Tp else Tm) z') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          ∃ (n : ℕ) (d : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
            (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            Diagram.Sliced.IsBottomTangle d n ∧ Diagram.Sliced.bottomLinkingMatrix d n = 0 ∧
            Diagram.Sliced.IsClosureLink d n K ∧
            Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o :=
  sorry

end UhSqrt

end QuantumGroup
