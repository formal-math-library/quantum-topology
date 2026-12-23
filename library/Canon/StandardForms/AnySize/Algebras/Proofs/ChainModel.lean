import Canon.StandardForms.AnySize.Algebras.Proofs.Chain
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# Chains from models, and their isomorphisms

A model of a chain has carriers above and below the diagonal; linear isomorphisms of those above
with given spaces turn it into a chain.  A map of chains is an isomorphism as soon as
all its components are bijective, so a chain can be moved along isomorphisms of its carriers, and
in particular so that its vertices become any prescribed isomorphic ones.

## Main definitions and results

* `StandardForms.AnySize.Algebras.ChainModel.toChain`: the chain of a model and a choice of
  carriers, and `StandardForms.AnySize.Algebras.ChainModel.chain`: the one on its own carriers.
* `StandardForms.AnySize.Algebras.Chain.isoMk`: isomorphisms of chains from linear isomorphisms.
* `StandardForms.AnySize.Algebras.Chain.isIso_of_bijective`: bijective maps are isomorphisms, so
  every map of chains without arrows is one.
* `StandardForms.AnySize.Algebras.Chain.exists_transport`: change of carriers.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace StandardForms.AnySize.Algebras

variable (k : Type u) [Field k] (p : ℕ)

/-- An upper triangular linear category on `0, …, p` with arbitrary vector spaces as carriers and
universal balanced compositions. -/
structure ChainModel where
  /-- The carriers. -/
  V : Fin (p + 1) → Fin (p + 1) → Type u
  /-- The additive group structures. -/
  [addCommGroup : ∀ i j, AddCommGroup (V i j)]
  /-- The module structures. -/
  [module : ∀ i j, Module k (V i j)]
  /-- The units. -/
  one : ∀ i, V i i
  /-- Composition. -/
  comp : ∀ {i j l}, i ≤ j → j ≤ l → (V i j →ₗ[k] V j l →ₗ[k] V i l)
  /-- The unit is neutral on the left. -/
  one_comp : ∀ {i j} (hij : i ≤ j) (x : V i j), comp le_rfl hij (one i) x = x
  /-- The unit is neutral on the right. -/
  comp_one : ∀ {i j} (hij : i ≤ j) (x : V i j), comp hij le_rfl x (one j) = x
  /-- Composition is associative. -/
  assoc : ∀ {i j l m} (hij : i ≤ j) (hjl : j ≤ l) (hlm : l ≤ m) (x : V i j) (y : V j l)
    (z : V l m),
    comp (hij.trans hjl) hlm (comp hij hjl x y) z = comp hij (hjl.trans hlm) x (comp hjl hlm y z)
  /-- Composition is the relative tensor product over the algebra in the middle. -/
  balanced : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l),
    IsBalanced (k := k) (M := V i j) (A := V j j) (N := V j l) (L := V i l)
      (comp hij le_rfl) (comp le_rfl hjl) (comp hij hjl)

/-- The group structure of a carrier of a model. -/
instance {k : Type u} [Field k] {p : ℕ} (M : ChainModel k p) (i j : Fin (p + 1)) :
    AddCommGroup (M.V i j) :=
  M.addCommGroup i j

/-- The scalars of a carrier of a model. -/
instance {k : Type u} [Field k] {p : ℕ} (M : ChainModel k p) (i j : Fin (p + 1)) :
    Module k (M.V i j) :=
  M.module i j

variable {k p}

/-- The chain of a model whose carriers are identified with given spaces. -/
def ChainModel.toChain (M : ChainModel k p)
    (car : ∀ i j : Fin (p + 1), i ≤ j → ModuleCat.{u} k)
    (e : ∀ i j (hij : i ≤ j), M.V i j ≃ₗ[k] car i j hij) : Chain k p where
  car := car
  one i := e i i le_rfl (M.one i)
  comp {i j l} hij hjl :=
    ((M.comp hij hjl).compl₁₂ (e i j hij).symm.toLinearMap (e j l hjl).symm.toLinearMap).compr₂
      (e i l (hij.trans hjl)).toLinearMap
  one_comp hij x := by simp [M.one_comp]
  comp_one hij x := by simp [M.comp_one]
  assoc hij hjl hlm x y z := by simp [M.assoc hij hjl hlm]
  balanced {i j l} hij hjl :=
    (M.balanced hij hjl).congr (e i j hij) (e j j le_rfl) (e j l hjl)
      (e i l (hij.trans hjl)) (fun _ _ => by simp) (fun _ _ => by simp) fun _ _ => by simp

/-- The chain of a model, on the carriers of the model. -/
def ChainModel.chain (M : ChainModel k p) : Chain k p :=
  M.toChain (fun i j _ => ModuleCat.of k (M.V i j)) fun _ _ _ => LinearEquiv.refl k _

namespace Chain

/-- A module is that of the maps into it from a true proposition. -/
def constEquiv {P : Prop} (h : P) (X : ModuleCat.{u} k) :
    X ≃ₗ[k] (PLift P → X) where
  toFun x _ := x
  invFun f := f ⟨h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A chain as a model, with the carrier zero below the diagonal. -/
def toModel (C : Chain k p) : ChainModel k p where
  V i j := ∀ h : PLift (i ≤ j), C.car i j h.down
  one i _ := C.one i
  comp {i j l} hij hjl :=
    LinearMap.mk₂ k (fun x y _ => C.comp hij hjl (x ⟨hij⟩) (y ⟨hjl⟩))
      (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => by simp)
      (fun _ _ _ => funext fun _ => by simp) fun _ _ _ => funext fun _ => by simp
  one_comp hij x := funext fun _ => C.one_comp hij (x ⟨hij⟩)
  comp_one hij x := funext fun _ => C.comp_one hij (x ⟨hij⟩)
  assoc hij hjl hlm x y z := funext fun _ => C.assoc hij hjl hlm (x ⟨hij⟩) (y ⟨hjl⟩) (z ⟨hlm⟩)
  balanced {i j l} hij hjl := by
    exact (C.balanced hij hjl).congr (constEquiv hij _) (constEquiv le_rfl _) (constEquiv hjl _)
      (constEquiv (hij.trans hjl) _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- A carrier as that of the model of the chain. -/
def toModelEquiv (C : Chain k p) {i j : Fin (p + 1)} (h : i ≤ j) :
    C.toModel.V i j ≃ₗ[k] C.car i j h :=
  (constEquiv h (C.car i j h)).symm

/-- Linear isomorphisms of all carriers that respect units and composition form an isomorphism
of chains. -/
def isoMk {C D : Chain k p} (e : ∀ {i j} (hij : i ≤ j), C.car i j hij ≃ₗ[k] D.car i j hij)
    (map_one : ∀ i, e le_rfl (C.one i) = D.one i)
    (map_comp : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l) x y,
      e (hij.trans hjl) (C.comp hij hjl x y) = D.comp hij hjl (e hij x) (e hjl y)) : C ≅ D where
  hom :=
    { app := fun hij => (e hij).toLinearMap
      map_one := map_one
      map_comp := map_comp
      bijective := fun _ => (e le_rfl).bijective }
  inv :=
    { app := fun hij => (e hij).symm.toLinearMap
      map_one := fun i => (e le_rfl).injective (by simp [map_one])
      map_comp := fun hij hjl x y => (e (hij.trans hjl)).injective (by simp [map_comp hij hjl])
      bijective := fun _ => (e le_rfl).symm.bijective }
  hom_inv_id := hom_ext fun _ _ hij x => (e hij).symm_apply_apply x
  inv_hom_id := hom_ext fun _ _ hij x => (e hij).apply_symm_apply x

/-- A map of chains with bijective components is an isomorphism. -/
theorem isIso_of_bijective {C D : Chain k p} (f : C ⟶ D)
    (hf : ∀ i j (hij : i ≤ j), Function.Bijective (Hom.app f hij)) : IsIso f :=
  (isoMk (fun {i j} hij => LinearEquiv.ofBijective (Hom.app f hij) (hf i j hij))
    f.map_one f.map_comp).isIso_hom

/-- The components of an isomorphism of chains are linear isomorphisms. -/
def isoApp {C D : Chain k p} (e : C ≅ D) {i j : Fin (p + 1)} (hij : i ≤ j) :
    C.car i j hij ≃ₗ[k] D.car i j hij :=
  LinearEquiv.ofLinearMap (Hom.app e.hom hij) (Hom.app e.inv hij)
    (by rw [← comp_app, e.inv_hom_id, id_app]) (by rw [← comp_app, e.hom_inv_id, id_app])

/-- The component isomorphism is the component of the map. -/
@[simp]
theorem isoApp_apply {C D : Chain k p} (e : C ≅ D) {i j : Fin (p + 1)} (hij : i ≤ j)
    (x : C.car i j hij) : isoApp e hij x = Hom.app e.hom hij x :=
  rfl

/-- All arrows between chains without arrows are invertible. -/
theorem isIso_of_zero {C D : Chain k 0} (f : C ⟶ D) : IsIso f :=
  isIso_of_bijective f fun i j hij => by
    obtain rfl : j = i := Fin.eq_zero j |>.trans (Fin.eq_zero i).symm
    exact f.bijective j

/-- Chains with the same carriers, units and compositions are equal. -/
theorem ext_of_vectors {C D : Chain k p} (hcar : C.car = D.car)
    (hone : ∀ i, vec (C.one i) = vec (D.one i))
    (hcomp : ∀ {i j l} (hij : i ≤ j) (hjl : j ≤ l) (x : C.car i j hij) (y : C.car j l hjl)
      (x' : D.car i j hij) (y' : D.car j l hjl), vec x = vec x' → vec y = vec y' →
        vec (C.comp hij hjl x y) = vec (D.comp hij hjl x' y')) : C = D := by
  obtain ⟨car, one, comp, _, _, _, _⟩ := C
  obtain ⟨car', one', comp', _, _, _, _⟩ := D
  cases hcar
  have h₁ : one = one' := funext fun i => vec_injective (hone i)
  have h₂ : @comp = @comp' := by
    funext i j l hij hjl
    exact LinearMap.ext₂ fun x y => vec_injective (hcomp hij hjl x y x y rfl rfl)
  cases h₁
  cases h₂
  rfl

/-- Change of carriers: a chain is isomorphic to one on any carriers isomorphic to its own, by
an isomorphism with the given components. -/
theorem exists_transport (C : Chain k p)
    (car : ∀ i j : Fin (p + 1), i ≤ j → ModuleCat.{u} k)
    (e : ∀ i j (hij : i ≤ j), C.car i j hij ≃ₗ[k] car i j hij) :
    ∃ (D : Chain k p) (φ : C ≅ D), D.car = car ∧ ∀ i j (hij : i ≤ j) (x : C.car i j hij),
      vec (Hom.app φ.hom hij x) = vec (e i j hij x) := by
  refine ⟨C.toModel.toChain car fun i j hij => (C.toModelEquiv hij).trans (e i j hij),
    isoMk (fun {i j} hij => e i j hij) (fun _ => rfl) (fun {i j l} hij hjl x y => ?_),
    rfl, fun _ _ _ _ => rfl⟩
  change e i l _ (C.comp hij hjl x y) = e i l _ (C.comp hij hjl
    ((e i j hij).symm (e i j hij x)) ((e j l hjl).symm (e j l hjl y)))
  simp

end Chain

end StandardForms.AnySize.Algebras
