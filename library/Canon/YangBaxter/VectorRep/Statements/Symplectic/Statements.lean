/-
The Kauffman polynomial and the quantum invariant of the symplectic series: statement.
-/
import Canon.Braid.BlackboardClosure
import Canon.Diagram.Blackboard
import Canon.Diagram.FramedDiagram
import Canon.Diagram.Linking
import Canon.Diagram.Presents
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Knot.Framed
import Canon.LinkPoly.Kauffman
import Canon.QuantumInvariant.LinkValue
import Canon.YangBaxter.VectorRep
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# The Kauffman polynomial and the quantum invariant of `sp_{2N}`: statement

The quantum invariant of framed links given by the vector representation of the quantum group of
the symplectic Lie algebra `sp_{2N}` is a value of the Kauffman polynomial: it is the Dubrovnik
form of the polynomial at `a = -q ^ (2 N + 1)`, `z = q - q⁻¹`, up to the quantum dimension and a
sign.

The quantum invariant is the one of the quantum group itself, computed from its universal
R-matrix, for a parameter `q` that is no root of unity.  It is also the state sum of a matrix with
a closed formula, which makes sense for every complex `q`; that matrix is shown to be the braiding
of the vector representation.
-/

open scoped Kronecker Manifold

open LaurentPolynomial

namespace YangBaxter

/-- The Reshetikhin–Turaev invariant of the vector representation of the quantum group of the
symplectic Lie algebra `sp_{2N}` is a value of the Kauffman polynomial in its Dubrovnik form.

The Dubrovnik form of Kauffman's invariant of regular isotopy in the variables `a` and `z`
exists: there is a function on unoriented link diagrams with its defining properties.  The
Kauffman polynomial `F` exists likewise, as a function on oriented link diagrams.  For every
function `Λ` with the defining properties of the Dubrovnik form the following hold.

1. Let `N ≥ 1`, let `s` be a unit of a field that is not a root of unity, for instance a variable,
   and let `q = s ^ 2`, the exponent being the index of the Cartan datum of `sp_{2N}`.  Let `L` be
   a framed link in the 3-sphere with `m ≥ 1` components and `(P, o)` a diagram of `L` whose
   blackboard framing is the framing of `L`.  Then the quantum invariant of `L` for the quantum
   group of `sp_{2N}` with parameter `q`, every component being coloured by the vector
   representation, the irreducible module whose highest weight is the first fundamental weight,
   has one and only one value, and this value `RT_N (L)` is

   `(-1) ^ (m + c) (1 + (a - a⁻¹) / z) Λ (P)` at `a = -q ^ (2 N + 1)`, `z = q - q⁻¹`,

   where `c` is the number of crossings of `P`.
2. For the same `N`, `s` and `q`, the braiding that the universal R-matrix gives on the tensor
   square of the vector representation has the matrix `vectorBraiding (-1) (2 N) q` in a suitable
   basis.  Its eigenvalues are `q`, `-q⁻¹` and `-q ^ (-2 N - 1)`; for `N = 1` the second one does
   not occur.
3. The state sum of this matrix obeys the formula for all complex `q` with `q ≠ 0` and
   `q - q⁻¹ ≠ 0`, roots of unity among them: if `(P, o)` is the code of a plane diagram whose
   blackboard framing presents a framed link `L` in `ℝ³` with `m ≥ 1` components, and `w` is a
   braid word whose closed braid, with its blackboard framing, is `L`, then the state sum on `w`
   is the expression of part 1.
4. Let `(P, o)` be a diagram of an oriented link with `m ≥ 1` components in the 3-sphere, and `e`
   its writhe.  The defining properties of the Dubrovnik form determine the value `Λ (P)`.  It
   carries the same information as the value `F (P, o)` of the Kauffman polynomial: for all `a`
   and `z`, `a ^ (-e) Λ (P)` at `(a, z)` is `(-1) ^ (m + 1) F (P, o)` at `(i a, -i z)`.

Catalogue: qt-thm-newst-074
Convention: `q = s ^ 2` in a field, `s` no root of unity; part 3: links in `ℝ³`, `q` complex, `q - q⁻¹ ≠ 0` the unit `z`; a framed link is a parametrized link with integers or a normal field, so it has a direction, which plays no role; positive crossing: eigenvalues `q`, `-q⁻¹`, `-q ^ (-2 N - 1)`.
First proved or stated (we believe): Turaev (1988), The Yang–Baxter equation and invariants of links [link with sp_{2N} invariants]; Reshetikhin, Turaev (1990), Ribbon graphs and their invariants derived from quantum groups [the quantum invariant]; Kauffman (1990), An invariant of regular isotopy [existence of the polynomial]. -/
theorem vectorFramedInvariant_symplectic_eq_dubrovnik :
    (∃ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ) ∧
    (∃ K : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) K) ∧
    ∀ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ →
      (∀ (N : ℕ) (F : Type*) [Field F] (s q : Fˣ), 1 ≤ N → ¬ IsOfFinOrder s →
        s ^ (ClassicalSeries.C.cartanDatum N).index = q →
        (∀ a z : Fˣ, (a : F) = -(q : F) ^ (2 * N + 1) → (z : F) = (q : F) - (q : F)⁻¹ →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (P : Diagram.PD) (o : P.Orientation) (x : F), 1 ≤ m →
            P.IsFramedDiagramOfSphere o (fun c => P.linking o c c) L →
            (QuantumInvariant.IsLinkValue (ClassicalSeries.C.cartanDatum N) s L
                (fun _ i => if (i : ℕ) = 0 then 1 else 0) x ↔
              x = (-1) ^ (m + P.numCrossings) * (1 + ((a : F) - (a : F)⁻¹) / (z : F)) *
                eval₂ (eval₂ (Int.castRingHom F) z) a (Λ P))) ∧
        ∃ (π : QuantumGroup.Uq F (s ^ (ClassicalSeries.C.cartanDatum N).index)
              (QuantumGroup.RootDatum.rootLattice (ClassicalSeries.C.cartanDatum N)) →ₐ[F]
              Matrix (Fin (2 * N)) (Fin (2 * N)) F) (g : Matrix (Fin (2 * N)) (Fin (2 * N)) F),
          ClassicalSeries.C.IsVectorRepresentation N _ π ∧ IsUnit g ∧
            ∀ w, (ClassicalSeries.C.cartanDatum N).IsLongestWord w →
              QuantumGroup.braiding (ClassicalSeries.C.cartanDatum N) s π π w * g ⊗ₖ g =
                g ⊗ₖ g * vectorBraiding (-1) (2 * N) (q : F) ∧
              ∀ x : F,
                x ∈ spectrum F
                    (QuantumGroup.braiding (ClassicalSeries.C.cartanDatum N) s π π w) ↔
                  x = q ∨ N ≠ 1 ∧ x = -(q : F)⁻¹ ∨ x = -((q : F) ^ (2 * N + 1))⁻¹) ∧
      (∀ (N : ℕ) (q a z : ℂˣ), 1 ≤ N → (a : ℂ) = -(q : ℂ) ^ (2 * N + 1) →
        (z : ℂ) = (q : ℂ) - (q : ℂ)⁻¹ →
        ∀ (m : ℕ) (L K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
          (P : Diagram.PD) (o : P.Orientation) (D : Diagram.PlaneDiagram m)
          (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          1 ≤ m → P.Presents o D → D.IsBlackboardProjectionOf K → K.Equivalent L →
          Braid.IsBlackboardClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
          vectorFramedInvariant (-1) (2 * N) (q : ℂ) n w =
            (-1) ^ (m + P.numCrossings) * (1 + ((a : ℂ) - (a : ℂ)⁻¹) / (z : ℂ)) *
              eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P)) ∧
      ∀ (m : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (P : Diagram.PD) (o : P.Orientation), 1 ≤ m → P.IsDiagramOfSphere o L →
        (∀ Λ' : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
          LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ' → Λ' P = Λ P) ∧
        ∀ K : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
          LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) K →
          ∀ a z a' z' : ℂˣ, (a' : ℂ) = Complex.I * a → (z' : ℂ) = -Complex.I * z →
            (a : ℂ) ^ (-P.writhe o) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P) =
              (-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z') a' (K ⟨P, o⟩) :=
  sorry

end YangBaxter
