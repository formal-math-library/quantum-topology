/-
Proof that the quantum cluster variety of Fock and Goncharov for a surface is the quantum
Teichmüller space of Chekhov and Fock.
-/
import Canon.QuantumTeichmuller.ClusterSeed.Statements
import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction

/-!
# Proof of the equivalence of the quantum cluster variety and the quantum Teichmüller space

The isomorphism of a triangulation is `FareySet.IdealTriangulation.seedEquiv`: the quantum torus
of the cluster seed and the Chekhov–Fock algebra on the inner edges with the inverse parameter
have the same monomials. The coordinate changes are the family of
`FareySet.IdealTriangulation.existsUnique_innerCoordinateChange`; on a flip they are the quantum
mutation by `FareySet.IdealTriangulation.isQuantumXMutation_of_flip`, and the exchange matrix
mutates by `FareySet.IdealTriangulation.IsFlip.exchangeMatrix_eq`. The mapping classes act by
`FareySet.IdealTriangulation.innerSymmEquiv`, and the coordinate changes commute with them by
`FareySet.IdealTriangulation.innerCoordinateChange_smul`.
-/

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- The quantum tori of the cluster seeds of the ideal triangulations of a surface are identified
with the Chekhov–Fock algebras on the inner edges, the flips are mutations of seeds, and the
quantum mutations become the Chekhov–Fock coordinate changes, compatibly with the mapping
classes.

Route: Fock and Goncharov state the equivalence without proof. If no ideal triangulation has its
edges indexed by `Fin n`, the three families are empty and every clause holds vacuously; otherwise
the action has the laws of a deck action by `FareySet.IdealTriangulation.isFareyAction`, and the
construction is as follows. The isomorphism `J T` is `FareySet.IdealTriangulation.seedEquiv`: the
exchange form of the seed is minus the form of the adjacency matrix on the inner edges
(`FareySet.IdealTriangulation.exchangeForm_apply`), and the quantum torus of minus a form with
parameter `q` is that of the form with parameter `q⁻¹`
(`Skein.QuantumTorus.FractionField.invParamEquiv`); it sends cluster coordinates to generators by
`FareySet.IdealTriangulation.seedEquiv_xGen`. The family `Θ` is the one of
`FareySet.IdealTriangulation.existsUnique_innerCoordinateChange`, the theorem of Chekhov–Fock in the
form of Lê; it is a family of coordinate changes by
`FareySet.IdealTriangulation.isCoordinateChange_of_innerFlipHom`. For a flip in an edge that is a
side of no self-folded triangle, before or after, no two adjacent sides of the square of the flip
are lifts of one edge
(`FareySet.IdealTriangulation.IsFlip.label_ne_of_forall_isSelfFoldedTriangle`): the exchange matrix
mutates by `FareySet.IdealTriangulation.IsFlip.exchangeMatrix_eq`, the coordinate change is given by
the formula of Chekhov and Fock in the adjacency numbers alone
(`FareySet.IdealTriangulation.IsCoordinateChange.apply_of_forall_isSelfFoldedTriangle`), the cluster
coordinates of the inner edges of either seed are the generators of the basis weights of the inner
edges, on which the exchange form takes the entries of the exchange matrix, so that they are the
cluster coordinates of a seed with multipliers `1`
(`FareySet.IdealTriangulation.isSeedCoordinates_xGen`), and the conjugate of the coordinate change
is the quantum mutation by `FareySet.IdealTriangulation.isQuantumXMutation_of_flip`: both are given
by the quantum dilogarithm products, and the inversion of the parameter turns the one into the
other (`Skein.dilogFactor_inv_param`). The isomorphism `A φ T` is
`FareySet.IdealTriangulation.innerSymmEquiv`: a symmetry of the Farey set preserves the adjacency
matrix (`FareySet.IdealTriangulation.adjacency_smul`); it sends generators to generators by
`FareySet.IdealTriangulation.innerSymmEquiv_innerFractionGen`, and commutes with the coordinate
changes by `FareySet.IdealTriangulation.innerCoordinateChange_smul`, from the uniqueness of the
family. Departures: the surface is given by its universal cover and its Farey set and the seeds
by their exchange matrices, as stated in the theorem; the Chekhov–Fock parameter is `q⁻¹`. -/
theorem exists_quantumXMutation_eq_coordinateChange_proved (n : ℕ) (R : Type*) [CommRing R]
    [IsDomain R] (q : Rˣ) :
    ∃ (J : ∀ T : IdealTriangulation G p cusp (Fin n),
        Skein.QuantumTorus.FractionField R q T.exchangeForm ≃ₐ[R]
          T.InnerFractionAlgebra R q⁻¹)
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
        Θ (T.map φ) (T'.map φ) (A φ T' x) = A φ T (Θ T T' x) := by
  rcases isEmpty_or_nonempty (IdealTriangulation G p cusp (Fin n)) with hT | ⟨⟨T₀⟩⟩
  · exact ⟨fun T => isEmptyElim T, fun T => isEmptyElim T, fun _ T => isEmptyElim T,
      fun T => isEmptyElim T,
      ⟨fun T => isEmptyElim T, fun T => isEmptyElim T, fun T => isEmptyElim T,
        fun T => isEmptyElim T⟩,
      fun T => isEmptyElim T, fun _ T => isEmptyElim T, fun _ T => isEmptyElim T⟩
  have := T₀.isFareyAction
  obtain ⟨Θ, ⟨hcomp, hflip, hre⟩, huniq⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := Fin n) (R := R) q⁻¹
  have hcc : IsCoordinateChange q⁻¹ Θ := isCoordinateChange_of_innerFlipHom q⁻¹ Θ hcomp hflip hre
  refine ⟨fun T => T.seedEquiv q, Θ, fun φ T => innerSymmEquiv q⁻¹ φ T,
    fun T i hi => T.seedEquiv_xGen q i hi, hcc, fun T T' i hf hs hs' => ?_,
    fun φ T i hi hi' => innerSymmEquiv_innerFractionGen q⁻¹ φ T i hi hi',
    fun φ T T' x => innerCoordinateChange_smul q⁻¹ φ hcomp hflip hre huniq T T' x⟩
  have hi := hf.isInnerEdge
  have hi' := hf.symm.isInnerEdge
  have hin : ∀ h : Fin n, T'.IsInnerEdge h ↔ T.IsInnerEdge h := fun h =>
    (hf.isInnerEdge_iff h).symm
  obtain ⟨h1, h2⟩ := hcc.apply_of_forall_isSelfFoldedTriangle hi hi' hf hs hs'
  have hε := hf.exchangeMatrix_eq hs hs'
  exact ⟨hi, hin, hε, isQuantumXMutation_of_flip q hi hi' hin hε (Θ T T') h1 h2⟩

end QuantumTeichmuller
