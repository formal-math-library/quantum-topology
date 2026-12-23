import Canon.RingTheory.Center.Extension
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.QuotSMulTop

universe u v

namespace Algebra

variable (K : Type u) (A : Type v) [Field K] [CommRing A] [Algebra K A]

/-- A finite-dimensional commutative `K`-algebra `A` is an annihilator algebra if it is
indecomposable under direct sum (its only idempotents are `0` and `1`) and its nilradical
`N(A)` is nonzero; an indecomposable algebra with `N(A) = 0` is instead a field extension of `K`.
The source states this within commutative Frobenius algebras; the Frobenius condition is not part
of the predicate and is assumed separately where it is used.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §3,
unnumbered (p. 576).
Catalogue: qt-def-annihilator-algebra. -/
def IsAnnihilatorAlgebra : Prop :=
  Module.Finite K A ∧ (∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) ∧ nilradical A ≠ ⊥

end Algebra

namespace Ring

/-- The socle `S = ann(N)` of a commutative Artinian ring `A`: the annihilator of its nilradical
`N(A)`. For Artinian rings (in particular finite-dimensional algebras over a field, the
generality of the sources) this is the sum of the minimal ideals of `A`; outside Artinian rings
`ann(N)` is not the socle (for `ℤ` it is `ℤ`, the socle is `0`), hence the hypothesis.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §3,
unnumbered (p. 576).
See more: Juhász, Defining and classifying TQFTs via surgery, §7, unnumbered (before
Proposition 7.2).
See more: Sawin, Direct sum decompositions and indecomposable TQFTs, §3, unnumbered.
Catalogue: qt-def-socle-of-an-algebra. -/
def socle (A : Type u) [CommRing A] [IsArtinianRing A] : Ideal A :=
  (nilradical A).annihilator

end Ring

namespace AlgebraicGeometry.Scheme

open CategoryTheory

/-- The reduction `X_red` of a scheme `X`, as a scheme over `X`: the closed subscheme cut out by
the nilradical ideal sheaf of `X`, together with its canonical closed immersion `X_red → X`.
It has the same underlying points as `X`, and for affine `X = Spec R` its ring of global sections
is `R/√0`.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds, §5.1,
unnumbered.
Catalogue: qt-def-reduction-of-a-scheme. -/
noncomputable def reduction (X : Scheme.{u}) : Over X :=
  Over.mk X.nilradical.subschemeι

end AlgebraicGeometry.Scheme

namespace AdjoinRoot

open _root_.Polynomial

variable (p : ℕ)

/-- The reduction `π_p : ℤ[q] → ℤ/pZ`, `q ↦ 1`, of the cyclotomic ring `ℤ[q] = ℤ[X]/(Φ_p)` at a
prime `p`; it is well defined since `Φ_p(1) = p`, and it is surjective with kernel `(1 - q)`.
See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4.3, Remark 5.
Catalogue: qt-def-cyclotomic-ring-reduction-modulo-1-q. -/
noncomputable def cyclotomicReductionHom [Fact p.Prime] :
    AdjoinRoot (cyclotomic p ℤ) →+* ZMod p :=
  lift (Int.castRingHom (ZMod p)) 1 (by
    rw [eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime, ZMod.natCast_self])

/-- The reduction `π_p(M) = M/(1 - q)M` of a module `M` over the cyclotomic ring
`ℤ[q] = ℤ[X]/(Φ_p)` modulo the ideal `(1 - q)`; for `p` prime it is an `𝔽_p`-vector space.
See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §4.3, Remark 5.
Catalogue: qt-def-cyclotomic-ring-reduction-modulo-1-q. -/
abbrev CyclotomicReduction (M : Type v) [AddCommGroup M]
    [Module (AdjoinRoot (cyclotomic p ℤ)) M] : Type v :=
  QuotSMulTop (1 - root (cyclotomic p ℤ)) M

end AdjoinRoot
