/-
Poisson algebras as classical limits of noncommutative algebras.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Regular.SMul
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Classical limits

Let `A` be an algebra over `S`, let `h : S`, and suppose that `π : A → C` identifies the
commutative ring `C` with `A / h A`.  Then all commutators of `A` are multiples of `h`.  If `A`
has no `h`-torsion they can be divided by `h`, and the Poisson algebra `C` is the classical limit
of `A` when its bracket is the class of a commutator divided by `h` and `A` embeds in its `h`-adic
completion.

## Main definition

* `PoissonAlgebra.IsClassicalLimit P f π h`: the Poisson algebra `(C, P)` is the classical limit
  of `A` at `h` along `π`, the scalars being reduced by `f`.
-/

namespace PoissonAlgebra

variable {R S C A : Type*} [CommRing R] [CommRing C] [Algebra R C] [CommRing S] [Ring A]
  [Algebra S A]

/-- The Poisson algebra `(C, P)` over `R` is the classical limit of the `S`-algebra `A` at `h`
along `π`, with `f : S →+* R` on the scalars: multiplication by `h` is injective on `A`, only `0`
is divisible by every power of `h` in `A`, `π` maps `A` onto `C` with kernel `h A`, on scalars it is
`f`, and whenever `a b - b a = h z` the bracket of `π a` and `π b` is `π z`.  As `z` is then unique,
this is the class of `(a b - b a) / h`.

Over the formal power series in `h` with coefficients in a field this says that `A` embeds in its
`h`-adic completion and that the completion, which is topologically free, is a quantization of
`(C, P)`.

See more: roger-yang-skein-algebra-arcs p.13; roger-yang-skein-algebra-arcs p.2; ben-zvi-sakellaridis-venkatesh-relative p.187
Convention: p.13's quantization apart from topological freeness, of which it keeps no `h`-torsion (all that dividing by `h` needs; as flatness in BSV) and, which BSV do not ask, that only `0` is divisible by every power of `h`, but not completeness; for any rings `S`, `R`, any `h : S`, `f : S →+* R`; its case: `ℂ[[h]]`, `ℂ`, constant coefficient, `π` its iso after the projection to `A / h A`. -/
def IsClassicalLimit (P : PoissonAlgebra R C) (f : S →+* R) (π : A →+* C) (h : S) : Prop :=
  Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∃ b, a = h • b) ∧
    (∀ r, π (algebraMap S A r) = algebraMap R C (f r)) ∧ IsSMulRegular A h ∧
    IsHausdorff (Ideal.span {h}) A ∧
    ∀ a b z : A, a * b - b * a = h • z → P.bracket (π a) (π b) = π z

end PoissonAlgebra
