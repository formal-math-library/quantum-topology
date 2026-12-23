import Canon.RingTheory.Filtration.LeadingTerm
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

universe u v w

namespace Module.Basis

variable {ι : Type u} {R : Type v} {A : Type w} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A basis `b = {bᵢ : i ∈ ι}` of the `R`-algebra `A` is compatibly ordered (with respect to the
distinguished unit `v = q^{1/2}` of `R`) if the index set `ι` is a monoid with a total order such
that `i ≤ i'` and `j ≤ j'` imply `i + j ≤ i' + j'`, and `bᵢ bⱼ •= b_{i+j}` for all `i, j`, where
`x •= y` means `x = q^{k/2} y` for some integer `k` (possibly negative). The order and the monoid
structure of `ι` are its `LinearOrder` and `AddMonoid` instances.
The relation `•=` (the source's §4.1, p. 17) is written out in the field `mul_eq`; over a ring it
is `PowAssociated v` of `Canon.Skein.Quantum.Integer`, which this module does not import.
The source's `R` is a commutative ring with a distinguished invertible `q^{1/2}`; here `R` is any
commutative semiring, `A` any semiring, `v` any unit of `R`, and `ι` need not be commutative.
Not claimed here: the compatibility is the weak one the source prints, so `i < i'` need not give
`i + j < i' + j`, and the source's Lemma 4.5 (`A` is a domain when `R` is) fails as we read it at this
generality: the basis `{single i 1}` of `ℚ[ℕ∞]` is compatibly ordered and `b_⊤ (b_0 - b_⊤) = 0`.
See more: Lê, Triangular decomposition of skein algebras, §4.2, proof of Proposition 4.4 (p. 20).
Catalogue: qt-def-compatibly-ordered-basis-of-an-algebra. -/
structure IsCompatiblyOrdered [AddMonoid ι] [LinearOrder ι] (v : Rˣ) (b : Basis ι R A) :
    Prop where
  /-- `i ≤ i'` and `j ≤ j'` imply `i + j ≤ i' + j'`. -/
  add_le_add : ∀ {i i' j j' : ι}, i ≤ i' → j ≤ j' → i + j ≤ i' + j'
  /-- `bᵢ bⱼ = v ^ k • b_{i+j}` for some `k ∈ ℤ`. -/
  mul_eq : ∀ i j : ι, ∃ k : ℤ, b i * b j = ((v ^ k : Rˣ) : R) • b (i + j)

end Module.Basis

section FreeGeneratingSet

variable (K : Type u) {F : Type v} [Field K] [Field F] [Algebra K F]

/-- A subset `s` of the field `F` is a free generating set of `F` over `K` if it is a
transcendence basis of `F` over `K` and generates `F` as a field over `K`, i.e.
`K(s) = F`. The source takes `K = ℚ` and `F` a field of rational functions over `ℚ`; the
definition is stated for any field extension `F / K`.
Not claimed here: `s` need not be finite. The source's `x̃ = {x₁, …, x_m}` is finite, which is
automatic for its `F` (of transcendence degree `m` over `ℚ`) and is not asked of a general `F`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Remark 2.2 (p. 4).
Catalogue: qt-def-free-generating-set. -/
def IsFreeGeneratingSet (s : Set F) : Prop :=
  IsTranscendenceBasis K ((↑) : s → F) ∧ IntermediateField.adjoin K s = ⊤

end FreeGeneratingSet

namespace GradedAlgebra

variable {L : Type u} {L' : Type v} {R : Type w} {A : Type*} [AddCommGroup L] [AddCommGroup L']
  [CommSemiring R] [Semiring A] [Algebra R A]

/-- The family of submodules indexed by `L'` induced from a family `𝒜 : L → Submodule R A` of
submodules of the `R`-algebra `A` by a morphism `f : L → L'` of abelian groups: the piece over
`l'` is the span of the pieces `𝒜 l` with `f l = l'`, so that an element of `𝒜 l` lies in the
piece over `f l` (the source's `deg_{L'}(x) := f(deg_L(x))`). Pieces over `l'` outside the image
of `f` are `0`. It is meant for an `L`-grading `𝒜` of `A`, where it is the source's induced
`L'`-grading.
Not claimed here: `𝒜` is any family, and nothing asserts that the result is a grading. The source's `A` is a quantum cluster algebra `A_q` with a
compatible `L`-grading; here `A` is any algebra over a commutative semiring.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
def inducedGrading (f : L →+ L') (𝒜 : L → Submodule R A) (l' : L') : Submodule R A :=
  ⨆ (l : L) (_ : f l = l'), 𝒜 l

/-- The piece over `l'` of the induced family is the supremum of the pieces `𝒜 l` with
`f l = l'`: the definition of `inducedGrading`, unfolded.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
@[simp]
theorem inducedGrading_apply (f : L →+ L') (𝒜 : L → Submodule R A) (l' : L') :
    inducedGrading f 𝒜 l' = ⨆ (l : L) (_ : f l = l'), 𝒜 l :=
  rfl

end GradedAlgebra
