/-
The arc algebras of a commutative Frobenius algebra.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Laws
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The arc algebras of a commutative Frobenius algebra

Let `A` be a commutative Frobenius algebra over `R` and `F_A` its two-dimensional theory.  The arc
algebra of a finite family of one-dimensional cobordisms `a`, each of them made of arcs that pair
the points of `P` with those of `Q`, is the direct sum of the modules `F_A(W(b)a)` over the pairs of
members.  For all the pairings of `n` plus points with `n` minus points it is Khovanov's algebra
`Aⁿ`, and for the crossingless matchings it is `H_Aⁿ`.

## Main definitions

* `Published2.ArcAlgebra R A m`: the arc algebra of the family `m`, an `R`-algebra.
* `Published2.ArcAlgebra.trace R A m`: its trace.
-/

open scoped TensorProduct

noncomputable section

namespace Published2

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {P Q ι : Type*} (m : ι → (P ≃ Q))

namespace ArcAlgebra

/-- The families `x` of elements `x b a` of the modules `F_A(W(b)a)`, for the pairs `b`, `a` of
members of the family `m`; a type of its own, so that the product of the arc algebra is not confused
with the pointwise one. -/
def Components : Type _ :=
  ∀ b a : ι, Summand R A (m b) (m a)

instance : AddCommGroup (Components R A m) :=
  inferInstanceAs (AddCommGroup (∀ b a : ι, Summand R A (m b) (m a)))

instance : Module R (Components R A m) :=
  inferInstanceAs (Module R (∀ b a : ι, Summand R A (m b) (m a)))

variable [Coalgebra R A] [FrobeniusAlgebra R A] [Finite P] [Fintype ι]

open scoped Classical in
/-- The ring structure of an arc algebra: the component of `x * y` in `F_A(W(c)a)` is the sum over
`b` of the products of `x c b` and `y b a`, and the unit has the components `1 ⊗ ⋯ ⊗ 1` in the
modules `F_A(W(a)a)` and zero elsewhere. -/
abbrev ring : Ring (Components R A m) where
  __ := (inferInstance : AddCommGroup (Components R A m))
  mul x y := fun c a => ∑ b, mulSummand R A (m c) (m b) (m a) (x c b) (y b a)
  one := fun c => Pi.single c 1
  left_distrib x y z := funext fun c => funext fun a => (Finset.sum_congr rfl fun b _ =>
    map_add (mulSummand R A (m c) (m b) (m a) (x c b)) (y b a) (z b a)).trans Finset.sum_add_distrib
  right_distrib x y z := funext fun c => funext fun a => (Finset.sum_congr rfl fun b _ =>
    LinearMap.map_add₂ (mulSummand R A (m c) (m b) (m a)) (x c b) (y c b) (z b a)).trans
      Finset.sum_add_distrib
  zero_mul x := funext fun c => funext fun a => Finset.sum_eq_zero fun b _ =>
    LinearMap.map_zero₂ (mulSummand R A (m c) (m b) (m a)) (x b a)
  mul_zero x := funext fun c => funext fun a => Finset.sum_eq_zero fun b _ =>
    map_zero (mulSummand R A (m c) (m b) (m a) (x c b))
  mul_assoc x y z := funext fun d => funext fun a => by
    have h1 : ∀ b, mulSummand R A (m d) (m b) (m a)
        (∑ c, mulSummand R A (m d) (m c) (m b) (x d c) (y c b)) (z b a) =
        ∑ c, mulSummand R A (m d) (m c) (m a) (x d c)
          (mulSummand R A (m c) (m b) (m a) (y c b) (z b a)) := fun b => by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun c _ => mulSummand_mulSummand R A _ _ _ _ _ _ _
    refine (Finset.sum_congr rfl fun b _ => h1 b).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun c _ =>
      (map_sum (mulSummand R A (m d) (m c) (m a) (x d c)) _ _).symm
  one_mul x := funext fun c => funext fun a => by
    refine (Finset.sum_eq_single c (fun b _ h => ?_) fun h => absurd (Finset.mem_univ c) h).trans ?_
    · exact (congrArg (fun e => mulSummand R A (m c) (m b) (m a) e (x b a))
        (Pi.single_eq_of_ne h 1)).trans (LinearMap.map_zero₂ (mulSummand R A (m c) (m b) (m a)) _)
    · exact (congrArg (fun e => mulSummand R A (m c) (m c) (m a) e (x c a))
        (Pi.single_eq_same c 1)).trans (one_mulSummand R A _ _ _)
  mul_one x := funext fun c => funext fun a => by
    refine (Finset.sum_eq_single a (fun b _ h => ?_) fun h => absurd (Finset.mem_univ a) h).trans ?_
    · exact (congrArg (mulSummand R A (m c) (m b) (m a) (x c b))
        (Pi.single_eq_of_ne h.symm 1)).trans (map_zero _)
    · exact (congrArg (mulSummand R A (m c) (m a) (m a) (x c a))
        (Pi.single_eq_same a 1)).trans (mulSummand_one R A _ _ _)

end ArcAlgebra

variable [Coalgebra R A] [FrobeniusAlgebra R A] [Finite P] [Fintype ι]

/-- The arc algebra of the commutative Frobenius algebra `A` for a finite family `m` of
one-dimensional cobordisms made of arcs: the `R`-algebra that is the direct sum, over the pairs `b`,
`a` of members of the family, of the modules `F_A(W(b)a)`.

The product `F_A(W(c)b) ⊗ F_A(W(b)a) → F_A(W(c)a)` is the map of the surface that contracts
`b W(b)`, and the product of `F_A(W(c)b')` and `F_A(W(b)a)` is zero for different members `b'` and
`b`.  The unit is the sum over the members `a` of `1 ⊗ ⋯ ⊗ 1` in `F_A(W(a)a)`.

The algebra `Aⁿ` is the case of all pairings of `n` plus points with `n` minus points, where `m` is
the identity, and `H_Aⁿ` is that of the crossingless matchings.

See more: khovanov-functor-valued-tangles p.64
See more: khovanov-functor-valued-tangles p.71
Convention: an element is the family of its components, the one in `F_A(W(b)a)` with the index `b` before `a`. -/
def ArcAlgebra : AlgCat R :=
  letI := ArcAlgebra.ring R A m
  letI : Algebra R (ArcAlgebra.Components R A m) := Algebra.ofModule
    (fun r x y => funext fun c => funext fun a => (Finset.sum_congr rfl fun b _ =>
      LinearMap.map_smul₂ (ArcAlgebra.mulSummand R A (m c) (m b) (m a)) r (x c b) (y b a)).trans
        Finset.smul_sum.symm)
    fun r x y => funext fun c => funext fun a => (Finset.sum_congr rfl fun b _ =>
      map_smul (ArcAlgebra.mulSummand R A (m c) (m b) (m a) (x c b)) r (y b a)).trans
        Finset.smul_sum.symm
  AlgCat.of R (ArcAlgebra.Components R A m)

/-- The trace of an arc algebra: it is zero on `F_A(W(b)a)` for different members `b` and `a` of the
family, and it is the tensor power of the trace of `A` on `F_A(W(a)a)`, a tensor power of `A`.

See more: khovanov-functor-valued-tangles p.65
See more: khovanov-functor-valued-tangles p.72 -/
def ArcAlgebra.trace : ArcAlgebra R A m →ₗ[R] R where
  toFun x := ∑ a, FrobeniusAlgebra.counitPow (Coalgebra.counit : A →ₗ[R] R) _ (x a a)
  map_add' x y := (Finset.sum_congr rfl fun a _ => map_add _ (x a a) (y a a)).trans
    Finset.sum_add_distrib
  map_smul' r x := (Finset.sum_congr rfl fun a _ => map_smul _ r (x a a)).trans
    Finset.smul_sum.symm

end Published2
