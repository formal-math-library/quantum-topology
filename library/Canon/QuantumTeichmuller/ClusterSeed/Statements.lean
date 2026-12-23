/-
The quantum cluster variety of Fock and Goncharov for PGL₂ is the quantum Teichmüller space of
Chekhov and Fock.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.QuantumXMutation
import Canon.QuantumTeichmuller.ClusterSeed
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# The quantum cluster variety of a surface and the quantum Teichmüller space

Fock and Goncharov quantize the cluster variety of framed `PGL₂`-local systems on a surface: a
seed is an ideal triangulation, its quantum torus has a generator for every inner edge, and a
flip is sent to the quantum mutation between the skew fields of fractions.  They assert that the
result is equivalent to the quantum Teichmüller space of Chekhov and Fock.  This file states the
equivalence: the quantum tori are identified with the Chekhov–Fock algebras, generator to
generator, the flips are mutations of seeds, and the quantum mutations become the Chekhov–Fock
coordinate changes, compatibly with the mapping classes.
-/

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- **Chekhov–Fock quantization of Teichmüller space** (Fock–Goncharov, §1.5 vi, the case `m = 2`,
in which the seeds are the ideal triangulations of the surface).  Let `S` be a surface, `p : E → S`
its universal cover and `C` its Farey set, the cusps of `E` with their neighbourhood filters `cusp`,
with the action of the fundamental group `G`; let `n` be a natural number, `R` a commutative domain
and `q` a unit of `R`.  For an ideal triangulation `T` of `S` with edges indexed by `Fin n`, the
cluster seed of `T` is indexed by the inner edges of `T`: its exchange matrix `ε` is
`T.exchangeMatrix` restricted to the inner edges, its multipliers are `1`, and its quantum torus,
the quantum torus of the exchange form `T.exchangeForm` on the lattice of integer weights on the
inner edges, has a generator `X i` for every inner edge `i`, with
`X i * X j = q ^ (2 * ε i j) • (X j * X i)`.  There are isomorphisms `J T` from the skew field of
fractions of this quantum torus onto the fraction algebra of the Chekhov–Fock algebra on the inner
edges of `T` with parameter `q⁻¹`, a family `Θ` of Chekhov–Fock coordinate changes, and isomorphisms
`A φ T` from the fraction algebra of `T` onto that of its image `T.map φ` under a mapping class `φ`,
such that:

* `J T` sends the cluster coordinate `X i` of every inner edge to the generator `Y i`;
* if `T'` is obtained from `T` by the flip of an edge `i` that is a side of no self-folded
  triangle of `T` or of `T'`, then `i` is an inner edge, `T` and `T'` have the same inner edges,
  so that the cluster coordinates of the two seeds are indexed alike, the exchange matrix of
  `T'` is the mutation of that of `T` in the direction `i`, and the isomorphism
  `(J T)⁻¹ ∘ Θ T T' ∘ J T'` is the quantum mutation in the direction `i`, with `q_i = q`, from
  the skew field of fractions of the quantum torus of the seed of `T'`, with its cluster
  coordinates, onto that of the seed of `T`;
* `A φ T` sends the generator `Y i` of `T` to the generator `Y i` of `T.map φ`, and
  `Θ (T.map φ) (T'.map φ) ∘ A φ T' = A φ T ∘ Θ T T'`.

The family `Θ`, with its identities and its composition (`IsCoordinateChange`), is the functor on
the groupoid of flips.

Catalogue: qt-prop-chekhov-fock-quantization-of-teichm-ller-space
Convention: the case `m = 2`, the source's second sentence; its first applies the paper's quantization of cluster varieties to every `m`. A triangulation is a term of `FareySet.IdealTriangulation G p cusp (Fin n)`; the exchange matrix is `ε = -σ`, `σ` Bonahon and Wong's, so the Chekhov–Fock parameter is `q⁻¹`.
First proved or stated (we believe): Fock, Goncharov (2009), Cluster ensembles, quantization and the dilogarithm. -/
theorem exists_quantumXMutation_eq_coordinateChange (n : ℕ) (R : Type*) [CommRing R]
    [IsDomain R] (q : Rˣ) :
    ∃ (J : ∀ T : IdealTriangulation G p cusp (Fin n),
        Skein.QuantumTorus.FractionField R q T.exchangeForm ≃ₐ[R] T.InnerFractionAlgebra R q⁻¹)
      (Θ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.InnerFractionAlgebra R q⁻¹ ≃ₐ[R] T.InnerFractionAlgebra R q⁻¹)
      (A : ∀ (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp (Fin n)),
        T.InnerFractionAlgebra R q⁻¹ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R q⁻¹),
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (hi : T.IsInnerEdge i),
        J T (T.xGen q i) = T.innerFractionGen q⁻¹ i hi) ∧
      IsCoordinateChange q⁻¹ Θ ∧
      (∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n), T.IsFlip T' i →
        (∀ a b c : C, T.IsSelfFoldedTriangle a b c →
          T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i) →
        (∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
          T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) →
        ∃ hi : T.IsInnerEdge i, (∀ h : Fin n, T'.IsInnerEdge h ↔ T.IsInnerEdge h) ∧
          T'.exchangeMatrix = Cluster.matrixMutation id T.exchangeMatrix i ∧
          Cluster.IsQuantumXMutation 1 q 1 (T.exchangeMatrix.submatrix Subtype.val Subtype.val)
            ⟨i, hi⟩ q (fun h : {h : Fin n // T.IsInnerEdge h} => T.xGen q h)
            (fun h : {h : Fin n // T.IsInnerEdge h} => T'.xGen q h)
            ((J T').trans ((Θ T T').trans (J T).symm))) ∧
      (∀ (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp (Fin n)) (i : Fin n)
        (hi : T.IsInnerEdge i) (hi' : (T.map φ).IsInnerEdge i),
        A φ T (T.innerFractionGen q⁻¹ i hi) = (T.map φ).innerFractionGen q⁻¹ i hi') ∧
      ∀ (φ : orderNormalizer G C) (T T' : IdealTriangulation G p cusp (Fin n))
        (x : T'.InnerFractionAlgebra R q⁻¹),
        Θ (T.map φ) (T'.map φ) (A φ T' x) = A φ T (Θ T T' x) :=
  sorry

end QuantumTeichmuller
