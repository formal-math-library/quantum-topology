/-
Examples of actions of a group on a monoidal category.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End

/-!
# Examples of group actions on monoidal categories

* `TensorCat.GroupAction.trivial G C`: the trivial action of `G` on `C`, by identity functors.
  Its functors are additive and linear when `C` is.
* `TensorCat.GroupAction.ofMulAut φ`: a group `G` acting on a monoid `M` by automorphisms,
  through `φ : G →* MulAut M`, acts on the discrete monoidal category of `M`, whose objects
  are the elements of `M` and whose tensor product is the multiplication.
* `TensorCat.GroupAction.conj G`: the action of `G` on its own discrete monoidal category by
  conjugation.
* `TensorCat.GroupAction.ofCocycle c hc h`: an action in which every element acts by the
  identity functor is a family `c` of monoidal automorphisms of the identity functor, indexed
  by pairs of elements of `G`, that satisfies the identity of a 2-cocycle.
* `TensorCat.GroupAction.twist z hz`: the action of the group with two elements given by one
  monoidal automorphism `z` of the identity functor.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

namespace GroupAction

section Trivial

/-- The trivial action of `G` on `C`: every element acts by the identity functor, and the
isomorphisms `γ g h` are identities. -/
def trivial (G : Type w) [Group G] (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    GroupAction G C where
  F _ := 𝟭 C
  monoidal _ := inferInstance
  isEquivalence _ := inferInstance
  γ _ _ := Functor.leftUnitor (𝟭 C)
  γ_monoidal _ _ := inferInstance
  assoc _ _ _ _ := by simp

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance trivial_additive [Preadditive C] (g : G) : ((trivial G C).F g).Additive :=
  inferInstanceAs (𝟭 C).Additive

instance trivial_linear (k : Type w') [Semiring k] [Preadditive C] [Linear k C] (g : G) :
    ((trivial G C).F g).Linear k :=
  inferInstanceAs ((𝟭 C).Linear k)

end Trivial

section Discrete

variable {G : Type w} [Group G] {M : Type u} [Monoid M]

/-- The action of `G` on the discrete monoidal category of the monoid `M` given by a
homomorphism `φ` from `G` to the group of automorphisms of `M`: the element `g` acts on objects
by `φ g`. -/
def ofMulAut (φ : G →* MulAut M) : GroupAction G (Discrete M) where
  F g := Discrete.monoidalFunctor (φ g).toMonoidHom
  monoidal _ := inferInstance
  isEquivalence g := (Discrete.equivalence (φ g).toEquiv).isEquivalence_functor
  γ g h := Discrete.natIso fun m => Discrete.eqToIso
    (show φ g (φ h m.as) = φ (g * h) m.as by rw [map_mul, MulAut.mul_apply])
  γ_monoidal _ _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  assoc _ _ _ _ := Subsingleton.elim _ _

variable (G) in
/-- The action of a group on its own discrete monoidal category by conjugation: `g` sends the
object `h` to `g * h * g⁻¹`. -/
def conj : GroupAction G (Discrete G) :=
  ofMulAut MulAut.conj

end Discrete

section Cocycle

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action by identity functors whose composition isomorphisms are given by a family `c`
of monoidal automorphisms of the identity functor satisfying the cocycle identity
`c g h ≫ c (g * h) k = c h k ≫ c g (h * k)`. -/
def ofCocycle (c : G → G → (𝟭 C ≅ 𝟭 C)) (hc : ∀ g h, NatTrans.IsMonoidal (c g h).hom)
    (h : ∀ g h k, c g h ≪≫ c (g * h) k = c h k ≪≫ c g (h * k)) : GroupAction G C where
  F _ := 𝟭 C
  monoidal _ := inferInstance
  isEquivalence _ := inferInstance
  γ g h := Functor.leftUnitor (𝟭 C) ≪≫ c g h
  γ_monoidal g h := by
    have := hc g h
    rw [Iso.trans_hom]
    infer_instance
  assoc g h' k X := by
    have := congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app X) (h g h' k)
    simpa using this

/-- The action of the group with two elements (the permutations of `Bool`) by identity
functors, twisted by a monoidal automorphism `z` of the identity functor: the composition
isomorphism of the pair formed by the transposition and itself is `z`, all others are
identities. -/
def twist (z : 𝟭 C ≅ 𝟭 C) (hz : NatTrans.IsMonoidal z.hom) : GroupAction (Equiv.Perm Bool) C :=
  ofCocycle (fun g h => if g = 1 ∨ h = 1 then Iso.refl _ else z)
    (fun g h => by
      by_cases hh : g = 1 ∨ h = 1
      · simp only [hh, if_true]
        exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))
      · simpa only [hh, if_false] using hz)
    (fun g h k => by
      have key : ∀ x : Equiv.Perm Bool, x = 1 ∨ x = Equiv.swap true false := by decide
      have hne : Equiv.swap true false ≠ (1 : Equiv.Perm Bool) := by decide
      have hsq : Equiv.swap true false * Equiv.swap true false = (1 : Equiv.Perm Bool) := by
        decide
      rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
        rcases key k with rfl | rfl <;> simp [hne, hsq])

end Cocycle

end GroupAction

end TensorCat
