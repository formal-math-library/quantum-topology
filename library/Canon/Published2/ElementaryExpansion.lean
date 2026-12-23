/-
Elementary expansions of based chain complexes.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

/-!
# Elementary expansions of based chain complexes

An elementary expansion of a based chain complex `C` adjoins pairs of new basis elements in
consecutive degrees, the boundary of the upper element of a pair being the lower one, and there are
finitely many pairs.  In other words it is the direct sum of `C` and a simple chain complex, that
is, a finite direct sum of elementary chain complexes `E(R^{r m}, m + 1)`.

## Main definitions

* `Published2.ElementaryExpansion.expand C r`: the chain complex with `r m` new pairs in the degrees
  `m + 1` and `m`.
* `Published2.ElementaryExpansion.basis`: its basis.
-/

open CategoryTheory

noncomputable section

namespace Published2.ElementaryExpansion

universe u

variable {R : Type u} [Ring R]

/-- The number of upper elements in degree `m`, if `r m` is the number of lower elements. -/
abbrev upper (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => r m

/-- The **elementary expansion** of a chain complex `C` of `R`-modules by `r m` pairs of basis
elements in the degrees `m + 1` and `m`, for finitely many `m`.  This is the direct sum of `C` and
the simple chain complex `⨁ E(R^{r m}, m + 1)`: in degree `m` it consists of the triples of a chain
of `C`, a combination of upper elements and a combination of lower elements, with the differential
`∂ (x, a, b) = (∂ x, 0, a)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.349.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Section 4.4, Definition 4.16; Lück, A Basic
Introduction to Surgery Theory, Chapter 2, before Definition 2.17
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.350.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 8.11
See more: standard notion (Mnev, Lecture notes on torsions, arXiv:1406.3705, Section 4.4, Definition 4.16;
Lück, A Basic Introduction to Surgery Theory, Chapter 2, before Definition 2.17, elementary
expansions of based complexes)
Convention: all degrees are `≥ 0`. -/
def expand (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : ℕ →₀ ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of R (C.X m × (Fin (upper r m) → R) × (Fin (r m) → R)))
    (fun m => ModuleCat.ofHom ((C.d (m + 1) m).hom.prodMap
      (LinearMap.inr R (Fin (upper r m) → R) (Fin (r m) → R) ∘ₗ
        LinearMap.fst R (Fin (upper r (m + 1)) → R) (Fin (r (m + 1)) → R))))
    fun m => ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
      (congrArg (fun f => f.hom x.1) (C.d_comp_d (m + 2) (m + 1) m)) rfl)

/-- The **basis** of the elementary expansion of a based chain complex: in every degree the basis
elements of `C`, followed by the upper and the lower elements of the new pairs.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.349.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Section 4.4, Definition 4.16; Lück, A Basic
Introduction to Surgery Theory, Chapter 2, before Definition 2.17
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.350.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 8.11 -/
def basis {C : ChainComplex (ModuleCat.{u} R) ℕ} {ι : ℕ → Type*}
    (c : ∀ m, Module.Basis (ι m) R (C.X m)) (r : ℕ →₀ ℕ) (m : ℕ) :
    Module.Basis (ι m ⊕ Fin (upper r m) ⊕ Fin (r m)) R ((expand C r).X m) :=
  (c m).prod ((Pi.basisFun R _).prod (Pi.basisFun R _))

end Published2.ElementaryExpansion
