import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.QuantumSixJ
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The Turaev–Viro state sums

The weights of a coloured triangulation and the state sums `TV_r` and `TV'_r` of Turaev–Viro
invariants, in the spin network normalisation of Detcherry–Kalfagianni–Yang.
-/

namespace Canon

/-- The normalising constant `η_r = (q - q⁻¹) / √(-2r)`, where `q = A²`.


-/
noncomputable def turaevViroEta (r : ℕ) (q : ℂˣ) : ℂ :=
  ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) / (Complex.I * (Real.sqrt (2 * r) : ℂ))

/-- The normalising constant `η'_r = (q - q⁻¹) / √(-r)` of the `SO(3)` invariant, `q = A²`.


-/
noncomputable def so3TuraevViroEta (r : ℕ) (q : ℂˣ) : ℂ :=
  ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) / (Complex.I * (Real.sqrt r : ℂ))

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M) {K : Type*} [Field K] (q : Kˣ)
    (c : T.Edge → ℕ)

/-- The weight `|e|_c` of an edge in a coloured triangulation.


-/
def edgeWeight (e : T.Edge) : K := colorWeight q (c e)

/-- The trihedral weight of a face in a coloured triangulation: `θ` of the colours of its three
edges.

-/
def thetaWeight : T.Face → K :=
  Quot.lift
    (fun f => thetaCoefficient q (c (T.faceEdge f 0)) (c (T.faceEdge f 1)) (c (T.faceEdge f 2)))
    fun f g h => by
      obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
      subst h
      simp only [hπ]
      exact thetaCoefficient_comp_perm q (fun l => c (T.faceEdge (T.partner f) l)) π

/-- The tetrahedral weight of a tetrahedron in a coloured triangulation.


-/
def tetrahedralWeight (t : T.Tetrahedron) : K :=
  tetrahedralCoefficient q (c (T.edge t 0 1)) (c (T.edge t 0 2))
    (c (T.edge t 1 2)) (c (T.edge t 2 3)) (c (T.edge t 1 3)) (c (T.edge t 0 3))

/-- The weight `|f|_c` of a face in the formalism of quantum 6j-symbols.

-/
def sixJFaceWeight : T.Face → K :=
  Quot.lift
    (fun f => triangleWeight q (c (T.faceEdge f 0)) (c (T.faceEdge f 1)) (c (T.faceEdge f 2)))
    fun f g h => by
      obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
      subst h
      simp only [hπ]
      exact triangleWeight_comp_perm q (fun l => c (T.faceEdge (T.partner f) l)) π

/-- The weight `|Δ|_c` of a tetrahedron in the formalism of quantum 6j-symbols: the symbol of the
colours of its edges `01, 02, 12, 23, 13, 03`, vertices numbered from `0`.

-/
def sixJTetrahedronWeight (t : T.Tetrahedron) : K :=
  quantumSixJ q (c (T.edge t 0 1)) (c (T.edge t 0 2))
    (c (T.edge t 1 2)) (c (T.edge t 2 3)) (c (T.edge t 1 3)) (c (T.edge t 0 3))

/-- The product of edge and tetrahedral weights divided by the product of face weights. -/
noncomputable def spinNetworkTerm : K :=
  (∏ e, T.edgeWeight q c e) * (∏ t, T.tetrahedralWeight q c t) / ∏ f, T.thetaWeight q c f

/-- The `r`-th Turaev–Viro state sum of the triangulation `T` at `q`.


-/
noncomputable def turaevViroSum (r : ℕ) (q : ℂˣ) : ℂ :=
  turaevViroEta r q ^ (2 * T.numInteriorVertices) *
    ∑ c ∈ T.admissibleColorings r, T.spinNetworkTerm q c

/-- The `SO(3)` Turaev–Viro state sum of the triangulation `T` at `q`.


-/
noncomputable def so3TuraevViroSum (r : ℕ) (q : ℂˣ) : ℂ :=
  so3TuraevViroEta r q ^ (2 * T.numInteriorVertices) *
    ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c

end GluedTriangulation

end Canon
