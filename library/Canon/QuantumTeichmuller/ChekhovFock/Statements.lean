/-
The coordinate change isomorphisms of Chekhov and Fock between the fraction algebras of the
Chekhov–Fock algebras of the ideal triangulations of a surface.
-/
import Canon.QuantumTeichmuller.ChekhovFock

/-!
# The Chekhov–Fock coordinate changes

The quantum Teichmüller space of a punctured surface is built from the skew fields of fractions
of the Chekhov–Fock algebras of its ideal triangulations, glued by coordinate change
isomorphisms.  This file states the theorem of Chekhov and Fock (see also Kashaev, Liu) that
these isomorphisms exist, in the forms given by Hiatt, by Bonahon and Wong, and by Bonahon and
Liu, who add that the family is unique.

The surface is a topological space `S`, given with its universal cover `p : E → S`, and its ideal
triangulations are recorded on its Farey set: the cyclically ordered set `C` of the cusps of `E`,
each cusp `c` with the filter `cusp c` of its neighbourhoods in `E`, with the action of the
fundamental group `G`.  The isotopy classes of ideal triangulations of `S` with edges indexed by
`Fin n` are the terms of `FareySet.IdealTriangulation G p cusp (Fin n)`.
-/

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- **Chekhov–Fock coordinate change isomorphisms** (Hiatt, Theorem 9).  Let `S` be a punctured
surface, `p : E → S` its universal cover and `C` its Farey set, the cusps of `E` with their
neighbourhood filters `cusp`, with the action of the fundamental group `G`; let `n` be a natural
number and `q` a non-zero complex number.  To every ordered pair `T`, `T'` of ideal triangulations
of `S` with edges indexed by `Fin n` one can attach an isomorphism of algebras `Φ T T'` from the
skew field of fractions of the Chekhov–Fock algebra of `T'` onto that of `T`, in such a way that:

1. `Φ T T' ∘ Φ T' T'' = Φ T T''` for any three triangulations;
2. if `T' = T.reindex α` is obtained by re-indexing the edges by a permutation `α`, then
   `Φ T T'` sends the generator `X i` to the generator `X (α i)`;
3. if `T'` is obtained from `T` by a diagonal exchange in the edge `i`, inside a square
   `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` no two adjacent sides of which are the same edge, then
   `Φ T T'` sends `X i` to `(X i)⁻¹` and, for every other index `h`, with `s = T.adjacency h i`,
   it sends `X h` to `(1 + q X i) (1 + q ^ 3 X i) ⋯ (1 + q ^ (2 s - 1) X i) X h` if `s ≥ 0` and
   to `((1 + q (X i)⁻¹) (1 + q ^ 3 (X i)⁻¹) ⋯ (1 + q ^ (2 |s| - 1) (X i)⁻¹))⁻¹ X h` if `s < 0`.

Catalogue: qt-thm-chekhov-fock-coordinate-change-isomorphisms-2
Convention: an ideal triangulation of the surface `S` with indexed edges, up to isotopy, is a term of `FareySet.IdealTriangulation G p cusp (Fin n)`: `p : E → S` is the universal cover, `C` the Farey set of `S`, the cyclically ordered cusps of `E` with neighbourhood filters `cusp`, and `G` the fundamental group.
First proved or stated (we believe): Fock (1997), Dual Teichmüller spaces; Chekhov, Fock (1999), Quantum Teichmüller space; Liu (2009), The quantum Teichmüller space as a noncommutative algebraic object [exponential version]. -/
theorem exists_coordinateChange_comp_reindex_flip (n : ℕ) (q : ℂˣ) :
    ∃ Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) → T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) →
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) → T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) →
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        ∀ h : Fin n, h ≠ i →
          (0 ≤ T.adjacency h i → Φ T T' (T'.fractionGen q h) =
            ((List.range (T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • T.fractionGen q i).prod *
                T.fractionGen q h) ∧
          (T.adjacency h i < 0 → Φ T T' (T'.fractionGen q h) =
            (((List.range (-T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • (T.fractionGen q i)⁻¹).prod)⁻¹ *
                T.fractionGen q h) :=
  sorry

/-- **Chekhov–Fock–Kashaev coordinate change isomorphisms** (Bonahon–Wong, Theorem 5).  Let `S` be a
punctured surface, possibly with boundary, `p : E → S` its universal cover and `C` its Farey set,
the cusps of `E` with their neighbourhood filters `cusp`, with the action of the fundamental group
`G`; let `n` be a natural number and `q` a non-zero complex number.  There is a family of
isomorphisms of algebras `Φ T T'`, from the skew field of fractions of the Chekhov–Fock algebra of
`T'` onto that of `T`, indexed by the ordered pairs of ideal triangulations of `S` with edges
indexed by `Fin n`, such that `Φ T T'' = Φ T T' ∘ Φ T' T''` for any three triangulations and such
that, if `T'` is obtained from `T` by a diagonal exchange in the edge `i`, inside a square
`v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` no two adjacent sides of which are the same edge, then `Φ T T'`
sends `X i` to `(X i)⁻¹` and, for every other index `h`, with `s = T.adjacency h i`, it sends `X h`
to `(1 + q X i) (1 + q ^ 3 X i) ⋯ (1 + q ^ (2 s - 1) X i) X h` if `s ≥ 0` and to
`((1 + q (X i)⁻¹) (1 + q ^ 3 (X i)⁻¹) ⋯ (1 + q ^ (2 |s| - 1) (X i)⁻¹))⁻¹ X h` if `s < 0`.

The family of the source is indexed by the pairs of ideal triangulations, whose edges are
numbered only for notation.  Here a triangulation comes with the numbering of its edges, and
the family matches two numberings of one triangulation edge by edge: `Φ T (T.reindex α)` sends
the generator `X i` of `T.reindex α` to the generator `X (α i)` of `T`.

Catalogue: qt-thm-chekhov-fock-kashaev-coordinate-change-isomorphisms
Convention: an ideal triangulation of the surface `S` is a term of `FareySet.IdealTriangulation G p cusp (Fin n)`, `p : E → S` the universal cover, `C` the Farey set of `S` (cusps of `E`, filters `cusp`), `G` the fundamental group; boundary arcs are pairs of neighbours in `C`; the source numbers edges only for notation, so two numberings of one triangulation are matched edge by edge.
First proved or stated (we believe): Fock (1997), Dual Teichmüller spaces; Chekhov, Fock (1999), Quantum Teichmüller space; Kashaev (1998), Quantization of Teichmüller spaces and the quantum dilogarithm. -/
theorem exists_coordinateChange_comp_flip (n : ℕ) (q : ℂˣ) :
    ∃ Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T'' x = Φ T T' (Φ T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) → T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) →
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) → T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) →
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        ∀ h : Fin n, h ≠ i →
          (0 ≤ T.adjacency h i → Φ T T' (T'.fractionGen q h) =
            ((List.range (T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • T.fractionGen q i).prod *
                T.fractionGen q h) ∧
          (T.adjacency h i < 0 → Φ T T' (T'.fractionGen q h) =
            (((List.range (-T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • (T.fractionGen q i)⁻¹).prod)⁻¹ *
                T.fractionGen q h) :=
  sorry

/-- **The Chekhov–Fock quantum coordinate changes** (Bonahon–Liu, Theorem 23).  Let `S` be a
punctured surface, `p : E → S` its universal cover and `C` its Farey set, the cusps of `E` with
their neighbourhood filters `cusp`, with the action of the fundamental group `G`; let `n` be a
natural number and `q` a non-zero complex number.  There is a unique family of isomorphisms of
algebras `Φ T T'`, from the skew field of fractions of the Chekhov–Fock algebra of `T'` onto that of
`T`, indexed by the ordered pairs of ideal triangulations of `S` with edges indexed by `Fin n`, such
that:

* (a) `Φ T T'' = Φ T T' ∘ Φ T' T''` for any three triangulations;
* (b) if `T' = T.reindex α`, then `Φ T T'` sends the generator `X i` to `X (α i)`;
* (c) if `T'` is obtained from `T` by a diagonal exchange in the edge `i`, inside the square
  `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄`, whose sides `v₂ v₃`, `v₁ v₂`, `v₄ v₁`, `v₃ v₄` are the
  edges `j`, `k`, `l`, `m`, then `Φ T T'` fixes `X h` for `h` not among `i`, `j`, `k`, `l`, `m`,
  sends `X i` to `(X i)⁻¹`, and is given on the other generators by:
  * when `j`, `k`, `l`, `m` are distinct: `X j ↦ (1 + q X i) X j`,
    `X k ↦ (1 + q (X i)⁻¹)⁻¹ X k`, `X l ↦ (1 + q X i) X l`, `X m ↦ (1 + q (X i)⁻¹)⁻¹ X m`;
  * when `j = l` and `k ≠ m`: `X j ↦ (1 + q X i) (1 + q ^ 3 X i) X j`,
    `X k ↦ (1 + q (X i)⁻¹)⁻¹ X k`, `X m ↦ (1 + q (X i)⁻¹)⁻¹ X m`;
  * when `j = k` and `l ≠ m`: `X j ↦ X i X j`, `X l ↦ (1 + q X i) X l`,
    `X m ↦ (1 + q (X i)⁻¹)⁻¹ X m`;
  * when `j = l` and `k = m`: `X j ↦ (1 + q X i) (1 + q ^ 3 X i) X j`,
    `X k ↦ (1 + q (X i)⁻¹)⁻¹ (1 + q ^ 3 (X i)⁻¹)⁻¹ X k`;
  * when `j = k` and `l = m`: `X j ↦ X i X j`, `X l ↦ X i X l`.

The sides `j` and `l` are those that precede the diagonal counterclockwise around its end points
`v₂` and `v₄`, so that `X i * X j = q ^ (-2) • (X j * X i)` when the four sides are distinct.

Catalogue: qt-thm-chekhov-fock-quantum-coordinate-change-quantum-ptolemy-flip
Convention: an ideal triangulation of the surface `S` is a term of `FareySet.IdealTriangulation G p cusp (Fin n)`, `p : E → S` the universal cover and `cusp` the neighbourhood filters of its cusps; the sides `j`, `k`, `l`, `m` of the square are named so that `X i * X j = q ^ (-2) • (X j * X i)` if distinct: they are `v₂ v₃`, `v₁ v₂`, `v₄ v₁`, `v₃ v₄`, the diagonal being `v₂ v₄`.
First proved or stated (we believe): Fock (1997), Dual Teichmüller spaces; Chekhov, Fock (1999), Quantum Teichmüller space; Liu (2009), The quantum Teichmüller space as a noncommutative algebraic object. -/
theorem existsUnique_coordinateChange (n : ℕ) (q : ℂˣ) :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T'' x = Φ T T' (Φ T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i j k l m : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₂, v₃) = some j → T.label s(v₁, v₂) = some k →
        T.label s(v₄, v₁) = some l → T.label s(v₃, v₄) = some m →
        (∀ h : Fin n, h ≠ i → h ≠ j → h ≠ k → h ≠ l → h ≠ m →
          Φ T T' (T'.fractionGen q h) = T.fractionGen q h) ∧
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        (j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
          Φ T T' (T'.fractionGen q l) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q l ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = l → k ≠ m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * (1 + (q : ℂ) ^ 3 • T.fractionGen q i) *
              T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = k → l ≠ m →
          Φ T T' (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q l) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q l ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = l → k = m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * (1 + (q : ℂ) ^ 3 • T.fractionGen q i) *
              T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ *
              (1 + (q : ℂ) ^ 3 • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k) ∧
        (j = k → l = m →
          Φ T T' (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q l) = T.fractionGen q i * T.fractionGen q l) :=
  sorry

end QuantumTeichmuller
