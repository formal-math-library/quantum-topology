import Canon.Published3.Topology.BasicConstruction
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The extended action on the basic construction of a Coxeter group

Let `(W, S)` be a Coxeter system and `X` a space with a family of subspaces `X_s`, `s ∈ S`, its
mirrors.  The basic construction `U(W, X)` is made of copies `wX` of `X`, the chambers, one for
every element `w` of `W`; the copies `wX` and `wsX` are glued along the mirror `X_s`.  A group of
symmetries of `X` that permutes the mirrors acts on it together with `W`.

## Main definition

* `Published2.Coxeter.extendedAction`: the action on `U(W, X)` of `W` extended by a group that acts
  on `X` and permutes the mirrors.
-/

open scoped Pointwise

namespace Published2.Coxeter

open Published3

variable {S X W : Type*} [Group W] {M : CoxeterMatrix S} {cs : CoxeterSystem M W}
  {mirror : S → Set X} {G : Type*} [Group G] [MulAction G S] [MulAction G X] {φ : G →* MulAut W}

/-- The extended group keeps the gluing of the chambers. -/
private theorem act_gluing (hφ : ∀ (g : G) (s : S), φ g (cs.simple s) = cs.simple (g • s))
    (hm : ∀ (g : G) (s : S), g • mirror s = mirror (g • s)) (a : W ⋊[φ] G) (p q : W × X)
    (h : basicConstructionSetoid cs.simple mirror p q) :
    basicConstructionSetoid cs.simple mirror (a.left * φ a.right p.1, a.right • p.2)
      (a.left * φ a.right q.1, a.right • q.2) := by
  refine ⟨congrArg (a.right • ·) h.1, ?_⟩
  have hle : (Subgroup.closure (cs.simple '' {s | p.2 ∈ mirror s})).map (φ a.right).toMonoidHom ≤
      Subgroup.closure (cs.simple '' {s | a.right • p.2 ∈ mirror s}) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine Subgroup.subset_closure ⟨a.right • s, ?_, (hφ _ s).symm⟩
    exact (hm a.right s).subset (Set.smul_mem_smul_set hs)
  have := hle ⟨_, h.2, rfl⟩
  simpa [mul_assoc] using this

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- The action by homeomorphisms, on the basic construction `U(W, X)` of a Coxeter system `(W, S)`
and a space `X` with mirrors `X_s`, of the Coxeter group `W` and of its **extension** `W ⋊ G` by a
group `G` of symmetries of the mirrored space.  Here `G` acts on `X` by homeomorphisms and permutes
the mirrors, `g X_s = X_{gs}`, and it acts on `W` by the automorphisms that permute the generators
in the same way.  The element `(v, g)` sends the class of `(w, x)` to the class of `(v g(w), g x)`;
an element `v` of `W` sends it to the class of `(v w, x)`.

See more: standard textbooks -/
def extendedAction (hφ : ∀ (g : G) (s : S), φ g (cs.simple s) = cs.simple (g • s))
    (hm : ∀ (g : G) (s : S), g • mirror s = mirror (g • s)) :
    W ⋊[φ] G →*
      (BasicConstruction cs.simple mirror ≃ₜ BasicConstruction cs.simple mirror) :=
  let act (a : W ⋊[φ] G) : BasicConstruction cs.simple mirror →
      BasicConstruction cs.simple mirror :=
    Quotient.map (fun p : W × X => (a.left * φ a.right p.1, a.right • p.2)) (act_gluing hφ hm a)
  have mul (a b : W ⋊[φ] G) (u : BasicConstruction cs.simple mirror) :
      act (a * b) u = act a (act b u) :=
    Quotient.inductionOn u fun p => congrArg (Quotient.mk _) (by simp [mul_assoc, mul_smul])
  have one (u : BasicConstruction cs.simple mirror) : act 1 u = u :=
    Quotient.inductionOn u fun p => congrArg (Quotient.mk _) (by simp)
  have cont (a : W ⋊[φ] G) : Continuous (act a) :=
    BasicConstruction.continuous_of_mk fun w =>
      (BasicConstruction.continuous_mk (a.left * φ a.right w)).comp (continuous_const_smul a.right)
  { toFun a :=
      { toFun := act a
        invFun := act a⁻¹
        left_inv u := by rw [← mul, inv_mul_cancel, one]
        right_inv u := by rw [← mul, mul_inv_cancel, one]
        continuous_toFun := cont a
        continuous_invFun := cont a⁻¹ }
    map_one' := Homeomorph.ext one
    map_mul' a b := Homeomorph.ext (mul a b) }

end Published2.Coxeter
