import Canon.Skein.Cluster.QuantumEnsemble.Torus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


noncomputable section

open MeasureTheory LinearMap.BilinForm

namespace ClusterAlgebra

variable (I : Type) [Fintype I]

def positiveATorus : Set (I → ℝ) :=
  {A | ∀ a, 0 < A a}

def positiveATorusMeasure : Measure (I → ℝ) :=
  ((volume : Measure (I → ℝ)).map fun a b => Real.exp (a b)).restrict (positiveATorus I)

abbrev positiveATorusL2 : Type :=
  Lp ℂ 2 (positiveATorusMeasure I)

end ClusterAlgebra

namespace LinearMap.BilinForm.QuantumTorus

variable (R : Type) [CommRing R] {E : Type} [AddCommGroup E] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E)

def positivePart : Subsemiring (QuantumTorus R ω B) :=
  Subsemiring.closure (Set.range (monomial R ω B) ∪ Set.range fun n : ℤ => algebraMap R _ ↑(ω ^ n))

end LinearMap.BilinForm.QuantumTorus

namespace ClusterAlgebra

namespace Feed

variable {I : Type} [Fintype I] [DecidableEq I]

def positiveDoubleFunctions (i : Feed I) : Subsemiring (DoubleFunctionField I) :=
  ⨅ p ∈ i.dCoordinateSystems, Subsemiring.closure (Set.range p.2.1 ∪
    Set.range (fun a => (p.2.1 a)⁻¹) ∪ Set.range p.2.2 ∪ Set.range fun a => (p.2.2 a)⁻¹)

variable {R : Type} [CommRing R] {t : Rˣ}

/-- The subalgebra `L'_q` of the quantum torus of a feed: the Laurent polynomials whose image under
the automorphism `µ♯_k` is a Laurent polynomial as well. The mutation at `k` is `µ♯_k ∘ µ'_k`, where
`µ'_k` is an isomorphism of quantum tori. So `L'_q` consists of the `µ'_k(G)` for those Laurent
polynomials `G` of the mutated feed which the mutation takes to Laurent polynomials.
See more: Fock–Goncharov, *The quantum dilogarithm and representations of quantum cluster varieties*,
proof of Theorem 5.6, p. 37.
Catalogue: qt-def-the-space-l-q-of-laurent-q-polynomials-with-laurent-mutation. -/
def QuantumDoubleMutation.laurentSubalgebra {i : Feed I} {k : I}
    {F : SkewFractionField R (i.doubleQuantumTorus R t)}
    {F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)}
    (m : QuantumDoubleMutation R t i k F F') : Subalgebra R (i.doubleQuantumTorus R t) :=
  (F.ι.range.comap m.sharp.toAlgHom).comap F.ι

end Feed

end ClusterAlgebra
