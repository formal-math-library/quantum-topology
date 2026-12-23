import Canon.Subfactor.EvenPart
import Canon.Subfactor.IsSubfactor
import Canon.Subfactor.PimsnerPopa
import Canon.TensorCat.Basic

/-!
# Subfactors of finite depth

For a subfactor `N ⊆ M` of finite index, the bimodule `M` over `N` generates a tensor category
of bimodules over `N`, the even part of the subfactor. The subfactor has finite depth when this
category is a fusion category.

The factors may be of any type. Finite index is therefore asked in the form that needs no trace:
some conditional expectation of `M` onto `N` has finite index, `Subfactor.kosakiIndex`. When `M`
has a trace, as a factor of type II₁ does, this is the finiteness of the index `[M : N]` of
Jones, `VonNeumannAlgebra.jonesIndex`; that the two agree there is a theorem, proved with the
tests.

## Main definition

* `Subfactor.IsFiniteDepthSubfactor N M`: `N ⊆ M` is a subfactor of finite index that has finite
  depth.

For factors of type II₁ this is the finiteness of the principal graph
(`Subfactor.IsFiniteDepth`); that the two agree is a theorem, proved with the tests.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pair `N`, `M` of von Neumann algebras on the Hilbert space `H` is a subfactor of finite
depth: `N ⊆ M` is a subfactor, it has finite index, and the tensor category of the bimodules over
`N` that the bimodule `M` generates is a fusion category over `ℂ`.

Finite index means that some conditional expectation `E` of `M` onto `N` has finite index; the
index of an expectation is `Subfactor.kosakiIndex`, and no trace enters, so that the factors may
be of any type. When `M` has a trace this is the finiteness of the index `[M : N]` of Jones.

The category is `Subfactor.EvenBimod` of `N` seen as a subalgebra of the algebra `M`, the
category underlying `Subfactor.EvenPart`: its objects are the bimodules over `N` obtained from
`M` and the unit bimodule `N` by tensor products over `N`, finite direct sums and direct
summands, and its morphisms are all the bimodule maps between them.

See more: egno-tensor-categories p.210
Convention: subfactor and finite index, the source's standing hypotheses, are part of the notion. Factors may be of any type: finite index means that a conditional expectation of M onto N has finite index, which for M with a trace is Jones's index being finite. Bimodules are algebraic. -/
def IsFiniteDepthSubfactor (N M : VonNeumannAlgebra H) : Prop :=
  IsSubfactor N M ∧
    (∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤) ∧
    TensorCat.IsFusion ℂ (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))

end Subfactor
