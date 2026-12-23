/-
The coordinate change isomorphisms between the fraction algebras on the inner edges of the
triangulations of a marked surface.
-/
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# The coordinate changes of the quantum Teichmüller space of a marked surface

For a marked surface, Lê attaches to every triangulation its Chekhov–Fock algebra, a quantum
torus over the ground ring with a basis variable for every inner edge, and recalls the theorem of
Chekhov–Fock and Liu: the skew fields of fractions of these algebras are related by a family of
change of coordinate isomorphisms, compatible with composition, which is given on a flip by the
quantum flip map.  A triangulation is given here with an indexing of its edges, which the source
does not carry: its other indexings are identified with it edge by edge.

The marked surface is a topological space `S`, given with its universal cover `p : E → S`, and its
triangulations are recorded on its Farey set: the cyclically ordered set `C` of the lifts of the
marked points to the boundary of the universal cover, each with the filter `cusp c` of its
neighbourhoods in `E`, with the action of the fundamental group `G`.
-/

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- **Change of coordinates for the quantum Teichmüller space of a marked surface** (Chekhov–Fock,
Liu; Lê, §1.3).  Let `S` be a marked surface, `p : E → S` its universal cover and `C` its Farey set,
the lifts of the marked points with their neighbourhood filters `cusp`, with the action of the
fundamental group `G`; let `n` be a natural number, `R` a commutative domain and `q` a unit of `R`.
The Chekhov–Fock algebra `Y⁽²⁾(Δ)` of a triangulation has a basis variable `Y i` for every inner
edge `i` and none for the boundary edges (Lê, §6.1; with a variable for every edge it would be the
algebra of Bonahon–Wong and Liu, Remark 6.3).  There is a family of isomorphisms of `R`-algebras
`Θ T T'`, from the skew field of fractions of the Chekhov–Fock algebra of `T'` onto that of `T`,
indexed by the ordered pairs of triangulations of `S` with edges indexed by `Fin n`, such that:

* `Θ T T` is the identity;
* `Θ T T'' = Θ T T' ∘ Θ T' T''` for any three triangulations;
* if `α` is a permutation of the indices, then `Θ T (T.reindex α)` sends the generator `Y i` of
  the re-indexed triangulation, whose edge `i` is the edge `α i` of `T`, to the generator
  `Y (α i)` of `T`: the triangulations of Lê carry no indexing of their edges, and this is his
  identity rule for one triangulation with two indexings of its edges;
* if `T'` is obtained from `T` by the flip of the inner edge `i`, inside a square `v₁ v₂ v₃ v₄`
  with diagonal `v₂ v₄` no two adjacent sides of which are the same edge, then `Θ T T'` sends
  `Y i` to `(Y i)⁻¹` and, for every other inner edge `h`, with `s = T.adjacency h i` and
  `κ = q ^ 2`, it sends `Y h` to `(1 + κ Y i) (1 + κ ^ 3 Y i) ⋯ (1 + κ ^ (2 s - 1) Y i) Y h` if
  `s ≥ 0` and to `((1 + κ (Y i)⁻¹) (1 + κ ^ 3 (Y i)⁻¹) ⋯ (1 + κ ^ (2 |s| - 1) (Y i)⁻¹))⁻¹ Y h` if
  `s < 0`.

The basis variables satisfy `Y h * Y i = q ^ (-4 * Q h i) • (Y i * Y h)` with the face matrix
`Q = -σ`, `σ = T.adjacency`, that is, `Y h * Y i = κ ^ (2 * σ h i) • (Y i * Y h)` for `κ = q ^ 2`.

Catalogue: qt-thm-chekhov-fock-change-of-coordinates-for-quantum-teichm-ller-t
Convention: a triangulation of the marked surface `S` is a term of `FareySet.IdealTriangulation G p cusp (Fin n)`, `p : E → S` the universal cover and `cusp` the neighbourhood filters of the lifted marked points; `Y⁽²⁾(Δ)` of Lê, §6.1, has a variable for each inner edge, none for boundary edges, with `Y_h Y_i = q^(-4 Q_hi) Y_i Y_h`, `Q = -σ`, so `κ = q ^ 2`; two indexings of a triangulation are matched edge by edge.
First proved or stated (we believe): Fock (1997), Dual Teichmüller spaces; Chekhov, Fock (1999), Quantum Teichmüller space; Liu (2009), The quantum Teichmüller space as a noncommutative algebraic object. -/
theorem exists_innerCoordinateChange (n : ℕ) (R : Type*) [CommRing R] [IsDomain R] (q : Rˣ) :
    ∃ Θ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.MarkedFractionAlgebra R q ≃ₐ[R] T.MarkedFractionAlgebra R q,
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (x : T.MarkedFractionAlgebra R q), Θ T T x = x) ∧
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.MarkedFractionAlgebra R q),
        Θ T T'' x = Θ T T' (Θ T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n)
        (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i),
        Θ T (T.reindex α) ((T.reindex α).markedFractionGen q i hi') =
          T.markedFractionGen q (α i) hi) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (v₁ v₂ v₃ v₄ : C)
        (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) → T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) →
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) → T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) →
        Θ T T' (T'.markedFractionGen q i hi') = (T.markedFractionGen q i hi)⁻¹ ∧
        ∀ (h : Fin n) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h), h ≠ i →
          (0 ≤ T.adjacency h i → Θ T T' (T'.markedFractionGen q h hh') =
            ((List.range (T.adjacency h i).toNat).map
              fun k : ℕ => 1 + ((q : R) ^ 2) ^ (2 * k + 1) • T.markedFractionGen q i hi).prod *
                T.markedFractionGen q h hh) ∧
          (T.adjacency h i < 0 → Θ T T' (T'.markedFractionGen q h hh') =
            (((List.range (-T.adjacency h i).toNat).map
              fun k : ℕ => 1 + ((q : R) ^ 2) ^ (2 * k + 1) •
                (T.markedFractionGen q i hi)⁻¹).prod)⁻¹ * T.markedFractionGen q h hh) :=
  sorry

end QuantumTeichmuller
