import Canon.StandardForms.AnySize.Algebras.Proofs.Balanced
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat

/-!
# Chains of bimodules

A chain of `p` composable bimodules over a field `k` is an upper triangular linear category on
the objects `0, …, p`: algebras on the diagonal, bimodules above it, and compositions that are
universal balanced pairings.  The carriers are arbitrary vector spaces of the universe of `k`, so
the chains form a category in the next universe, contravariant in monotone maps of vertices
strictly.

## Main definitions

* `StandardForms.AnySize.Algebras.Chain k p`: the chains, with the maps that are bijective on the
  diagonal as morphisms.
* `StandardForms.AnySize.Algebras.Chain.restrict θ`: restriction along a monotone map of vertices.
* `StandardForms.AnySize.Algebras.chainFunctor k`: the simplicial category of chains.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace StandardForms.AnySize.Algebras

variable (k : Type u) [Field k]

variable {k} in
/-- A vector together with the space in which it lies, so that vectors of equal spaces can be
compared. -/
abbrev vec {V : ModuleCat.{u} k} (x : V) : Σ V : ModuleCat.{u} k, V := ⟨V, x⟩

variable {k} in
/-- Vectors of one space are equal when they are so together with that space. -/
theorem vec_injective {V : ModuleCat.{u} k} {x y : V} (h : vec x = vec y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

variable {k} in
/-- The isomorphism of equal spaces. -/
def spaceCast {V W : ModuleCat.{u} k} (h : V = W) : V ≃ₗ[k] W :=
  h ▸ LinearEquiv.refl k V

variable {k} in
/-- The isomorphism of equal spaces keeps the vectors. -/
theorem vec_spaceCast {V W : ModuleCat.{u} k} (h : V = W) (x : V) :
    vec (spaceCast h x) = vec x := by
  subst h
  rfl

/-- A chain of `p` composable bimodules: carriers `car i j` for `i ≤ j ≤ p`, units, and
associative unital compositions, each a universal balanced pairing over the algebra in the
middle. -/
structure Chain (p : ℕ) where
  /-- The carrier of the morphisms from `i` to `j`. -/
  car : ∀ i j : Fin (p + 1), i ≤ j → ModuleCat.{u} k
  /-- The unit of the algebra at a vertex. -/
  one : ∀ i, car i i le_rfl
  /-- Composition. -/
  comp : ∀ {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l),
    car i j hij →ₗ[k] car j l hjl →ₗ[k] car i l (hij.trans hjl)
  /-- The unit is neutral on the left. -/
  one_comp : ∀ {i j} (hij : i ≤ j) (x : car i j hij), comp le_rfl hij (one i) x = x
  /-- The unit is neutral on the right. -/
  comp_one : ∀ {i j} (hij : i ≤ j) (x : car i j hij), comp hij le_rfl x (one j) = x
  /-- Composition is associative. -/
  assoc : ∀ {i j l m} (hij : i ≤ j) (hjl : j ≤ l) (hlm : l ≤ m) (x : car i j hij)
    (y : car j l hjl) (z : car l m hlm),
    comp (hij.trans hjl) hlm (comp hij hjl x y) z = comp hij (hjl.trans hlm) x (comp hjl hlm y z)
  /-- Composition is the relative tensor product over the algebra in the middle. -/
  balanced : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l),
    IsBalanced (k := k) (M := car i j hij) (A := car j j le_rfl) (N := car j l hjl)
      (L := car i l (hij.trans hjl)) (comp hij le_rfl) (comp le_rfl hjl) (comp hij hjl)

variable {k}

namespace Chain

variable {p q : ℕ}

/-- A map of chains: linear maps on all carriers that respect units and composition and are
bijective on the algebras.  They are placed in the universe of the chains. -/
@[ext]
structure Hom (C D : Chain k p) : Type (u + 1) where
  /-- The maps of the carriers. -/
  app : ∀ {i j} (hij : i ≤ j), C.car i j hij →ₗ[k] D.car i j hij
  /-- Units go to units. -/
  map_one : ∀ i, app le_rfl (C.one i) = D.one i
  /-- Composites go to composites. -/
  map_comp : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l) (x : C.car i j hij) (y : C.car j l hjl),
    app (hij.trans hjl) (C.comp hij hjl x y) = D.comp hij hjl (app hij x) (app hjl y)
  /-- The maps of algebras are bijective. -/
  bijective : ∀ i, Function.Bijective (app (le_refl i))

/-- The identity map of a chain. -/
protected def Hom.id (C : Chain k p) : Hom C C where
  app _ := LinearMap.id
  map_one _ := rfl
  map_comp _ _ _ _ := rfl
  bijective _ := Function.bijective_id

/-- The composite of two maps of chains. -/
protected def Hom.comp {C D E : Chain k p} (f : Hom C D) (g : Hom D E) : Hom C E where
  app hij := g.app hij ∘ₗ f.app hij
  map_one i := (congrArg (g.app le_rfl) (f.map_one i)).trans (g.map_one i)
  map_comp hij hjl x y := (congrArg (g.app _) (f.map_comp hij hjl x y)).trans
    (g.map_comp hij hjl _ _)
  bijective i := (g.bijective i).comp (f.bijective i)

instance : Category (Chain k p) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Two maps of chains with the same components are equal. -/
theorem hom_ext {C D : Chain k p} {f g : C ⟶ D}
    (h : ∀ i j (hij : i ≤ j) (x : C.car i j hij), Hom.app f hij x = Hom.app g hij x) : f = g :=
  Hom.ext (funext fun i => funext fun j => funext fun hij => LinearMap.ext (h i j hij))

/-- The component of an identity is the identity. -/
@[simp]
theorem id_app (C : Chain k p) {i j} (hij : i ≤ j) : Hom.app (𝟙 C) hij = LinearMap.id := rfl

/-- The component of a composite is the composite of the components. -/
@[simp]
theorem comp_app {C D E : Chain k p} (f : C ⟶ D) (g : D ⟶ E) {i j} (hij : i ≤ j) :
    Hom.app (f ≫ g) hij = Hom.app g hij ∘ₗ Hom.app f hij := rfl

/-- Restriction of chains along a monotone map of vertices. -/
def restrict (θ : Fin (q + 1) →o Fin (p + 1)) : Chain k p ⥤ Chain k q where
  obj C :=
    { car := fun i j h => C.car (θ i) (θ j) (θ.monotone h)
      one := fun i => C.one (θ i)
      comp := fun hij hjl => C.comp (θ.monotone hij) (θ.monotone hjl)
      one_comp := fun hij => C.one_comp (θ.monotone hij)
      comp_one := fun hij => C.comp_one (θ.monotone hij)
      assoc := fun hij hjl hlm => C.assoc (θ.monotone hij) (θ.monotone hjl) (θ.monotone hlm)
      balanced := fun hij hjl => C.balanced (θ.monotone hij) (θ.monotone hjl) }
  map f :=
    { app := fun hij => f.app (θ.monotone hij)
      map_one := fun i => f.map_one (θ i)
      map_comp := fun hij hjl => f.map_comp (θ.monotone hij) (θ.monotone hjl)
      bijective := fun i => f.bijective (θ i) }

end Chain

variable (k)

/-- The chains as a simplicial category. -/
def chainFunctor : SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj p := Cat.of (Chain k p.unop.len)
  map θ := (Chain.restrict θ.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end StandardForms.AnySize.Algebras
