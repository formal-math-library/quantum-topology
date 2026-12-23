/-
The functions on the quantum moduli space of a punctured surface.
-/
import Canon.Lemmas.Published5.SeedLaurent
import Canon.QuantumTeichmuller.MappingClassOperator
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The functions on the quantum moduli space of a surface

The quantum moduli space of framed `PGL₂`-local systems on a punctured surface is glued from the
quantum tori of the seeds of its cluster atlas.  These are the seeds of the non-degenerate ideal
triangulations and those that arise from them by mutations.  A function on the quantum moduli space
is an element that is a Laurent polynomial in the coordinates of every seed.

## Main definitions

* `Published5.QuantumFunctions G p cusp ι`: the ring of these functions.
* `Published5.QuantumFunctions.conj`: the conjugation of the quantum moduli space.
-/

noncomputable section

open FareySet
open scoped LaurentPolynomial

namespace Published5

/-- The parameter `q` of the quantum coordinates, a formal variable. -/
def formalParameter : ℤ[T;T⁻¹]ˣ := unitOfInvertible (LaurentPolynomial.T 1)

variable {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  (p : E → S) (cusp : C → Filter E) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The elements of the quantum Teichmüller space that are Laurent polynomials in the coordinates of
every seed: the seeds are those of the non-degenerate ideal triangulations `T` and those to which
sequences `ks` of mutations lead from them. -/
def universallyLaurent : Subring (quantumTeichmullerSpace G p cusp ι formalParameter) where
  carrier := {A | ∀ (T : NondegenerateTriangulation G p cusp ι) ks,
    A.1 T.1 ∈ seedLaurent formalParameter T.1 ks}
  one_mem' _ _ := one_mem _
  mul_mem' hA hB T ks := mul_mem (hA T ks) (hB T ks)
  zero_mem' _ _ := zero_mem _
  add_mem' hA hB T ks := add_mem (hA T ks) (hB T ks)
  neg_mem' hA T ks := neg_mem (hA T ks)

/-- The ring of *functions on the quantum moduli space* of a surface: the elements of the quantum
Teichmüller space that are Laurent polynomials in the coordinates of every seed of the cluster
atlas, with integral coefficients and a formal parameter `q`. The value at one triangulation without
self-folded triangles identifies them with the elements of its skew field of fractions that are
Laurent polynomials in the coordinates of every seed of its mutation class
(`Published5.QuantumFunctions.exists_ringEquiv`).

See more: fock-goncharov-moduli-local-systems p.189 ; fock-goncharov-cluster-ensembles p.43 ; fock-goncharov-quantum-dilogarithm p.2 ; fock-goncharov-quantum-dilogarithm p.10
Convention: for PGL₂; the seeds are those of the non-degenerate ideal triangulations and all their mutations. A family of elements of the charts that the coordinate changes identify is an element of the quantum Teichmüller space. Without such a triangulation there are no seeds, and all elements are functions. In full: PGL₂ is the group PSL₂ of p.189, and the charts are the seeds. -/
def QuantumFunctions : Type _ := universallyLaurent G p cusp ι

set_option backward.inferInstanceAs.wrap.data false in
instance : Ring (QuantumFunctions G p cusp ι) :=
  inferInstanceAs (Ring (universallyLaurent G p cusp ι))

variable {G p cusp ι}

/-- The *conjugation* of the quantum moduli space: the antiautomorphism of the algebra glued from
the fraction fields of the quantum tori that fixes the coordinates of every seed and sends `q` to
`q⁻¹`.  It takes functions to functions.

See more: fock-goncharov-quantum-dilogarithm p.8
Convention: this is the ∗ of the quantum tori and of their fraction fields, on the whole quantum Teichmüller space and so on the functions, which it preserves. -/
def QuantumFunctions.conj (A : quantumTeichmullerSpace G p cusp ι formalParameter) :
    quantumTeichmullerSpace G p cusp ι formalParameter :=
  ⟨fun T => MulOpposite.unop (innerConj (κ := formalParameter)
    (σ := LaurentPolynomial.invert.toRingHom) LaurentPolynomial.involutive_invert
    (LaurentPolynomial.invert_T 1) T (A.1 T)), innerConj_mem _ _ A⟩

end Published5

end
