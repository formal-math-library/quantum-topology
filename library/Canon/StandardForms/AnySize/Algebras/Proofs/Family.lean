import Canon.StandardForms.AnySize.Algebras.Proofs.Chain
import Canon.HigherCat.Gamma

/-!
# Families of chains of bimodules indexed by finite sets of labels

The value at `⟨m⟩` of the Morita `Γ`-category: a chain for every set of labels avoiding the base
point and, for every partition of a set into two, a product of the two chains that exhibits the
chain of the union as their tensor product over `k`.  Pointed maps act by preimages, so both the
labels and the vertices act strictly.

## Main definitions

* `StandardForms.AnySize.Algebras.Labels m`: sets of labels of `⟨m⟩`.
* `StandardForms.AnySize.Algebras.Family k m p`: the families.
* `StandardForms.AnySize.Algebras.familyFunctor k`: their functor on `Γ` to simplicial categories.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

/-- A set of labels of `⟨m⟩`: a predicate on `{0, …, m}` false at the base point. -/
def Labels (m : ℕ) : Type := {s : Fin (m + 1) → Prop // ¬ s 0}

namespace Labels

variable {m m' : ℕ}

/-- The empty set of labels. -/
def empty (m : ℕ) : Labels m := ⟨fun _ => False, id⟩

/-- The set of the label `β + 1`. -/
def single (β : Fin m) : Labels m :=
  ⟨fun i => i = β.succ, fun h => Fin.succ_ne_zero β h.symm⟩

/-- `U` is the disjoint union of `S` and `T`. -/
def IsPartition (S T U : Labels m) : Prop :=
  (∀ i, ¬ (S.1 i ∧ T.1 i)) ∧ ∀ i, U.1 i ↔ S.1 i ∨ T.1 i

/-- The preimage of a set of labels under a map preserving base points. -/
def preimage (f : Fin (m + 1) → Fin (m' + 1)) (hf : f 0 = 0) (S : Labels m') : Labels m :=
  ⟨fun i => S.1 (f i), fun h => S.2 (congrArg S.1 hf ▸ h)⟩

/-- Partitions pull back to partitions. -/
theorem IsPartition.preimage {f : Fin (m + 1) → Fin (m' + 1)} (hf : f 0 = 0)
    {S T U : Labels m'} (h : IsPartition S T U) :
    IsPartition (Labels.preimage f hf S) (Labels.preimage f hf T) (Labels.preimage f hf U) :=
  ⟨fun i => h.1 (f i), fun i => h.2 (f i)⟩

/-- The two summands of a partition can be exchanged. -/
theorem IsPartition.symm {S T U : Labels m} (h : IsPartition S T U) : IsPartition T S U :=
  ⟨fun i hi => h.1 i hi.symm, fun i => (h.2 i).trans or_comm⟩

/-- A set is the union of itself and the empty set. -/
theorem isPartition_empty (S : Labels m) : IsPartition S (empty m) S :=
  ⟨fun _ h => h.2, fun _ => ⟨Or.inl, fun h => h.elim id False.elim⟩⟩

end Labels

open Labels

variable (k : Type u) [Field k]

/-- A family of chains over the sets of labels of `⟨m⟩`, with the tensor products over `k`. -/
structure Family (m p : ℕ) where
  /-- The chain of a set of labels. -/
  chain : Labels m → Chain k p
  /-- The product along a partition. -/
  mul : ∀ {S T U}, IsPartition S T U → ∀ {i j} (hij : i ≤ j),
    (chain S).car i j hij →ₗ[k] (chain T).car i j hij →ₗ[k] (chain U).car i j hij
  /-- The product is commutative. -/
  mul_comm : ∀ {S T U} (h : IsPartition S T U) {i j} (hij : i ≤ j) x y,
    mul h hij x y = mul h.symm hij y x
  /-- The product is associative. -/
  mul_assoc : ∀ {S T R ST TR U} (hST : IsPartition S T ST) (hTR : IsPartition T R TR)
    (h₁ : IsPartition ST R U) (h₂ : IsPartition S TR U) {i j} (hij : i ≤ j) x y z,
    mul h₁ hij (mul hST hij x y) z = mul h₂ hij x (mul hTR hij y z)
  /-- The product commutes with composition. -/
  interchange : ∀ {S T U} (h : IsPartition S T U) {i j l} (hij : i ≤ j) (hjl : j ≤ l)
    x y x' y',
    (chain U).comp hij hjl (mul h hij x y) (mul h hjl x' y') =
      mul h (hij.trans hjl) ((chain S).comp hij hjl x x') ((chain T).comp hij hjl y y')
  /-- The product of units is the unit. -/
  mul_one : ∀ {S T U} (h : IsPartition S T U) i,
    mul h le_rfl ((chain S).one i) ((chain T).one i) = (chain U).one i
  /-- The product is the tensor product over `k`. -/
  bijective : ∀ {S T U} (h : IsPartition S T U) {i j} (hij : i ≤ j),
    Function.Bijective (TensorProduct.lift (mul h hij))
  /-- The generator of the value at the empty set. -/
  gen : ∀ {i j} (hij : i ≤ j), (chain (empty m)).car i j hij
  /-- The generators are units for the product. -/
  mul_gen : ∀ {S} {i j} (hij : i ≤ j) (x : (chain S).car i j hij),
    mul (isPartition_empty S) hij x (gen hij) = x
  /-- The generators compose to generators. -/
  comp_gen : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l),
    (chain (empty m)).comp hij hjl (gen hij) (gen hjl) = gen (hij.trans hjl)
  /-- The generators on the diagonal are the units. -/
  gen_self : ∀ i, gen (le_refl i) = (chain (empty m)).one i
  /-- The value at the empty set is free on the generator. -/
  gen_bijective : ∀ {i j} (hij : i ≤ j), Function.Bijective fun c : k => c • gen hij

variable {k}

namespace Family

variable {m m' p q : ℕ}

/-- A map of families: maps of the chains that respect products and generators. -/
@[ext]
structure Hom (F G : Family k m p) where
  /-- The maps of chains. -/
  app : ∀ S, F.chain S ⟶ G.chain S
  /-- Products go to products. -/
  map_mul : ∀ {S T U} (h : IsPartition S T U) {i j} (hij : i ≤ j) x y,
    Chain.Hom.app (app U) hij (F.mul h hij x y) =
      G.mul h hij (Chain.Hom.app (app S) hij x) (Chain.Hom.app (app T) hij y)
  /-- Generators go to generators. -/
  map_gen : ∀ {i j} (hij : i ≤ j), Chain.Hom.app (app (empty m)) hij (F.gen hij) = G.gen hij

instance : Category (Family k m p) where
  Hom := Hom
  id F :=
    { app := fun S => 𝟙 (F.chain S)
      map_mul := fun _ _ _ _ _ _ => rfl
      map_gen := fun _ => rfl }
  comp f g :=
    { app := fun S => f.app S ≫ g.app S
      map_mul := fun h _ _ hij x y =>
        (congrArg (Chain.Hom.app (g.app _) hij) (f.map_mul h hij x y)).trans (g.map_mul h hij _ _)
      map_gen := fun hij =>
        (congrArg (Chain.Hom.app (g.app _) hij) (f.map_gen hij)).trans (g.map_gen hij) }

/-- Two maps of families with the same maps of chains are equal. -/
theorem hom_ext {F G : Family k m p} {f g : F ⟶ G} (h : ∀ S, Hom.app f S = Hom.app g S) : f = g :=
  Hom.ext (funext h)

/-- Restriction along a monotone map of vertices and a map of labels preserving base points. -/
def pull (θ : Fin (q + 1) →o Fin (p + 1)) (f : Fin (m + 1) → Fin (m' + 1)) (hf : f 0 = 0) :
    Family k m p ⥤ Family k m' q where
  obj F :=
    { chain := fun S => (Chain.restrict θ).obj (F.chain (Labels.preimage f hf S))
      mul := fun h _ _ hij => F.mul (h.preimage hf) (θ.monotone hij)
      mul_comm := fun h _ _ hij => F.mul_comm (h.preimage hf) (θ.monotone hij)
      mul_assoc := fun hST hTR h₁ h₂ _ _ hij => F.mul_assoc (hST.preimage hf) (hTR.preimage hf)
        (h₁.preimage hf) (h₂.preimage hf) (θ.monotone hij)
      interchange := fun h _ _ _ hij hjl => F.interchange (h.preimage hf) (θ.monotone hij)
        (θ.monotone hjl)
      mul_one := fun h i => F.mul_one (h.preimage hf) (θ i)
      bijective := fun h _ _ hij => F.bijective (h.preimage hf) (θ.monotone hij)
      gen := fun hij => F.gen (θ.monotone hij)
      mul_gen := fun hij => F.mul_gen (θ.monotone hij)
      comp_gen := fun hij hjl => F.comp_gen (θ.monotone hij) (θ.monotone hjl)
      gen_self := fun i => F.gen_self (θ i)
      gen_bijective := fun hij => F.gen_bijective (θ.monotone hij) }
  map φ :=
    { app := fun S => (Chain.restrict θ).map (φ.app (Labels.preimage f hf S))
      map_mul := fun h _ _ hij => φ.map_mul (h.preimage hf) (θ.monotone hij)
      map_gen := fun hij => φ.map_gen (θ.monotone hij) }

end Family

variable (k)

/-- The families as a functor on `Γ` to simplicial categories: a pointed map acts by preimages,
a monotone map of vertices by restriction. -/
def familyFunctor : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj m :=
    { obj := fun p => Cat.of (Family k m p.unop.len)
      map := fun θ => (Family.pull θ.unop.toOrderHom id rfl).toCatHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => (Family.pull OrderHom.id g.hom.toFun g.hom.map_point).toCatHom
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end StandardForms.AnySize.Algebras
