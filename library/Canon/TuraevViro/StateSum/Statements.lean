/-
The Turaev–Viro state sums in terms of quantum 6j-symbols.
-/
import Canon.TuraevViro.StateSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-!
# The Turaev–Viro state sums written with quantum `6j`-symbols

The state sums `TV_r` and `TV'_r` of a triangulation, defined with the trihedral and tetrahedral
coefficients of Kauffman and Lins, are equal to the state sums of Turaev and Viro with the face
symbols and the quantum `6j`-symbols as weights.
-/

namespace TuraevViro

/-- Let `r ≥ 3` and let `A` be a primitive `4r`-th root of unity, or for odd `r` a primitive
`2r`-th root of unity.  For every triangulation `T` of a space `M`, ideal or not,
`TV_r(T) = η_r^(2|V|) ∑_{c ∈ A_r} ∏_e |e|_c ∏_f |f|_c ∏_Δ |Δ|_c`, the weights being those of the
`6j`-symbol form; and for odd `r` the same holds for `TV'_r`, with `η'_r` and the colourings with
even values.

Catalogue: qt-prop-turaev-viro-state-sum-via-quantum-6j-symbols
First proved or stated (we believe): Turaev, Viro (1992), State sum invariants of 3-manifolds and quantum 6j-symbols; Detcherry, Kalfagianni, Yang (2018), Turaev-Viro invariants, colored Jones polynomials and volume (simplified weights and odd-r version). -/
theorem turaevViro_eq_sum_sixJ (r : ℕ) (hr : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot A (4 * r) ∨ Odd r ∧ IsPrimitiveRoot A (2 * r))
    {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) :
    (T.turaevViro r A =
        ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
          ∑ c ∈ T.admissibleColourings r,
            (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
              (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t) ∧
      (Odd r →
        T.turaevViroSO3 r A =
          ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
            ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
              (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
                (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t) := sorry

end TuraevViro
