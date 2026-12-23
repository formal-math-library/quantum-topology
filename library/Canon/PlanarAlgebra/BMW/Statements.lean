/-
Jones, Planar algebras I, Example 2.4: the planar algebra BMW and the algebras of Birman,
Murakami and Wenzl.
-/
import Canon.PlanarAlgebra.BMW.LinkDiagram
import Canon.PlanarAlgebra.Presented
import Canon.PlanarAlgebra.Basic
import Canon.BMW.Algebra
import Canon.LinkPoly.Kauffman
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras

The statement of Example 2.4 of Jones's Planar algebras I, for the planar algebra presented by
the labels `R`, `Q`, the relations `PlanarAlgebraB.BMW.relations` and the value of a closed
string.
-/

namespace PlanarAlgebraB

namespace BMW

/-- For non-zero complex numbers `a` and `x`, let `S` be the relations (i) to (v) of BMW
together with the relation that a closed string is `(a + a⁻¹) / x - 1` times the empty tangle,
let `P n` be the `n`-th algebra of the planar algebra with labels `R`, `Q` and relations `S`,
and `W n` the Birman–Murakami–Wenzl algebra on `n` strands with the same parameters.

* There is exactly one algebra homomorphism `P n → W n` that takes `R`, placed on the strings
  `i` and `i + 1`, to the generator `g i` when `i` is even and to its inverse when `i` is odd,
  and `Q`, placed likewise, to the inverse of `g i` when `i` is even and to `g i` when `i` is
  odd; it is bijective.  Every `P n` is finite-dimensional, of dimension at most
  `1 · 3 · 5 ⋯ (2 n - 1)`.
* The algebras `P n` are those that the relations (i) to (v) alone give in an increasing union:
  on at least one string a combination of tangles is zero in `P n` exactly when it is a
  consequence of (i) to (v), and a combination of closed networks is zero in `P 0` exactly when,
  with a string added on its right, it is a consequence of (i) to (v).
* The quotient maps present the `P n`, with the maps adding a string on the right, as a general
  planar algebra; it is a planar algebra when `a + a⁻¹ ≠ x`, and the two spaces of closed
  networks, with unshaded and with shaded outer region, are one-dimensional.
* There is a function `Λ` on link diagrams that is Kauffman's invariant of regular isotopy with
  parameters `a` and `x` such that every non-empty closed network has a link diagram and its
  partition function is `(a + a⁻¹) / x - 1`, the value of a closed string, times `Λ` of any of
  its link diagrams.

Catalogue: qt-prop-bmw-is-planar-and-realizes-the-birman-wenzl-murakami-algebra
Convention: the source's algebras form an increasing union (Definition 1.26), each in the next by a string added on the right; there (i)–(v) make a closed string δ = (a + a⁻¹)/x - 1, and imposing this gives the levels of that union; planarity is asserted for δ ≠ 0, as Definition 1.22 asks for non-zero loops.
First proved or stated (we believe): Morton, Wassermann (1989), A basis for the Birman–Wenzl algebra [made public in 2010]. -/
theorem presented_bijective_bmwAlgebra (a x : ℂˣ) :
    let S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)) :=
      insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)
    (∀ n : ℕ,
      (∃! φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) ∧
      (∀ φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, (∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) → Function.Bijective φ) ∧
      Module.Finite ℂ (Presented ℂ S n) ∧
      Module.finrank ℂ (Presented ℂ S n) ≤ Nat.doubleFactorial (2 * n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : MonoidAlgebra ℂ (TangleB Label false n n),
      Presented.mk ℂ S n y = 0 ↔ Presented.mk ℂ (relations a (x : ℂ)) n y = 0) ∧
    (∀ y : MonoidAlgebra ℂ (TangleB Label false 0 0),
      Presented.mk ℂ S 0 y = 0 ↔
        Presented.incl ℂ (relations a (x : ℂ)) 0 (Presented.mk ℂ (relations a (x : ℂ)) 0 y) = 0) ∧
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ S k) (Presented.incl ℂ S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk ℂ S k) ∧
      ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x → Φ.IsPlanar) ∧
      Module.finrank ℂ (Presented ℂ S 0) = 1 ∧
      Module.finrank ℂ (Φ.straight 1 1) = 1 ∧
      ∃ Λ : Diagram.PD → ℂ, LinkPoly.IsKauffmanLambda a (x : ℂ) Λ ∧
        ∀ (s : Bool) (T : TangleB Label s 0 0), T ≠ 1 →
          (linkDiagrams T).Nonempty ∧ ∀ D ∈ linkDiagrams T,
            Φ.partitionFunction s (MonoidAlgebra.of ℂ _ T) =
              (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1) * Λ D :=
  sorry

end BMW

end PlanarAlgebraB
