import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The universal construction

A set `B` of states and a set `A` of tests with a scalar pairing give a module: the formal
combinations of states modulo those that pair to zero with every test. For the cobordisms from
the empty surface to a surface and those back to it, paired by an invariant of closed manifolds,
this is the universal construction of a topological quantum field theory.

## Main definitions

* `Canon.universalSpace Z`, with `universalSpace.vector`;
* `Canon.universalSpace.map`: the linear map induced by a map of states adjoint to one of tests.
-/

noncomputable section

namespace Canon

universe u v w

variable {k : Type u} [CommRing k] {A : Type v} {B : Type w} (Z : A → B → k)

/-- The module of the universal construction: the formal combinations of the states modulo the
right kernel of the pairing, the combinations whose pairing with every test is zero.


-/
abbrev universalSpace : Type (max u w) :=
  (B →₀ k) ⧸ LinearMap.ker (Finsupp.linearCombination k fun b a ↦ Z a b)

namespace universalSpace

variable {Z}

/-- The vector of a state: the class of the combination with the single coefficient one. -/
def vector (Z : A → B → k) (b : B) : universalSpace Z :=
  Submodule.Quotient.mk (Finsupp.single b 1)

lemma mk_eq_zero_iff {x : B →₀ k} :
    (Submodule.Quotient.mk x : universalSpace Z) = 0 ↔
      ∀ a, Finsupp.linearCombination k (fun b a ↦ Z a b) x a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, funext_iff]
  rfl

/-- The value of a vector on a test. -/
def evaluate (a : A) : universalSpace Z →ₗ[k] k :=
  Submodule.liftQ _ ((LinearMap.proj a).comp (Finsupp.linearCombination k fun b a ↦ Z a b))
    fun x hx ↦ by simp_all

@[simp]
lemma evaluate_vector (a : A) (b : B) : evaluate a (vector Z b) = Z a b := by
  show Finsupp.linearCombination k (fun b a ↦ Z a b) (Finsupp.single b 1) a = Z a b
  simp

/-- Two vectors with the same value on every test are equal. -/
lemma ext_evaluate {x y : universalSpace Z} (h : ∀ a, evaluate a x = evaluate a y) : x = y := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
  intro a
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  exact h a

/-- The vectors of states span. -/
lemma span_vector : Submodule.span k (Set.range (vector Z)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single b c =>
    rw [← mul_one c, ← Finsupp.smul_single', Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩)

variable {A' : Type v} {B' : Type w} {Z' : A' → B' → k}

/-- The linear map that a map `f` of states induces when every test of the target pulls back
along it to a test of the source: the vector of `b` goes to the vector of `f b`. -/
def map (f : B → B') (h : ∀ a', ∃ a, ∀ b, Z' a' (f b) = Z a b) :
    universalSpace Z →ₗ[k] universalSpace Z' :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k f) fun x hx ↦ by
    refine LinearMap.mem_ker.2 (funext fun a' ↦ ?_)
    obtain ⟨a, ha⟩ := h a'
    have key : (LinearMap.proj a').comp
        ((Finsupp.linearCombination k fun b a ↦ Z' a b).comp (Finsupp.lmapDomain k k f)) =
        (LinearMap.proj a).comp (Finsupp.linearCombination k fun b a ↦ Z a b) :=
      Finsupp.lhom_ext fun b c ↦ by simp [ha]
    exact (LinearMap.congr_fun key x).trans (congrFun (LinearMap.mem_ker.1 hx) a)

@[simp]
lemma map_vector (f : B → B') (h : ∀ a', ∃ a, ∀ b, Z' a' (f b) = Z a b) (b : B) :
    map f h (vector Z b) = vector Z' (f b) := by
  show Submodule.Quotient.mk (Finsupp.mapDomain f (Finsupp.single b 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

end universalSpace

end Canon
