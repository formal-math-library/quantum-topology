import Canon.StandardForms.AnySize.Algebras.Proofs.Chain
import Canon.Morita.Bicategory

/-!
# The algebras and bimodules inside a chain

The carrier at a vertex of a chain is an algebra, a carrier between two vertices a bimodule over
their algebras, and a map of chains is an isomorphism of the algebras at every vertex.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Chain.vertexAlg C i`: the algebra at a vertex.
* `StandardForms.AnySize.Algebras.Chain.edgeBimodule C h`: the bimodule between two vertices.
* `StandardForms.AnySize.Algebras.Chain.Hom.vertexEquiv`: maps of chains are isomorphisms of
  algebras at the vertices.
-/

universe u

open CategoryTheory MulOpposite Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [Field k] {p : ℕ}

namespace Chain

variable (C : Chain k p)

/-- The ring structure at a vertex of a chain: composition. -/
abbrev vertexRing (i : Fin (p + 1)) : Ring (C.car i i le_rfl) :=
  { (inferInstance : AddCommGroup (C.car i i le_rfl)) with
    mul := fun a b => C.comp le_rfl le_rfl a b
    one := C.one i
    mul_assoc := fun a b c => C.assoc le_rfl le_rfl le_rfl a b c
    one_mul := C.one_comp le_rfl
    mul_one := C.comp_one le_rfl
    left_distrib := fun a b c => map_add (C.comp le_rfl le_rfl a) b c
    right_distrib := fun a b c => LinearMap.congr_fun (map_add (C.comp le_rfl le_rfl) a b) c
    zero_mul := fun a => LinearMap.congr_fun (map_zero (C.comp le_rfl le_rfl)) a
    mul_zero := fun a => map_zero (C.comp le_rfl le_rfl a) }

/-- The algebra at a vertex of a chain. -/
def vertexAlg (i : Fin (p + 1)) : Alg2 k :=
  letI := C.vertexRing i
  letI : Algebra k (C.car i i le_rfl) := Algebra.ofModule
    (fun r a b => LinearMap.congr_fun (map_smul (C.comp le_rfl le_rfl) r a) b)
    (fun r a b => map_smul (C.comp le_rfl le_rfl a) r b)
  ⟨C.car i i le_rfl⟩

/-- The structure of bimodule of a carrier over the algebras at its two ends. -/
def edgeAction {i j : Fin (p + 1)} (hij : i ≤ j) :
    Bimodule k (C.vertexAlg i).carrier (C.vertexAlg j).carrier (C.car i j hij) where
  lsmul := AlgHom.ofLinearMap (C.comp le_rfl hij) (LinearMap.ext (C.one_comp hij))
    fun a b => LinearMap.ext fun x => C.assoc le_rfl le_rfl hij a b x
  rsmul := AlgHom.ofLinearMap
    { toFun := fun b => (C.comp hij le_rfl).flip b.unop
      map_add' := fun a b => map_add (C.comp hij le_rfl).flip a.unop b.unop
      map_smul' := fun r a => map_smul (C.comp hij le_rfl).flip r a.unop }
    (LinearMap.ext (C.comp_one hij))
    fun a b => LinearMap.ext fun x => (C.assoc hij le_rfl le_rfl x b.unop a.unop).symm
  lsmul_rsmul a b x := (C.assoc le_rfl hij le_rfl a x b.unop).symm

/-- The bimodule between two vertices of a chain. -/
abbrev edgeBimodule {i j : Fin (p + 1)} (hij : i ≤ j) : C.vertexAlg i ⟶ C.vertexAlg j :=
  BimoduleCat.of (C.edgeAction hij)

variable {C} {D : Chain k p}

/-- A map of chains is an isomorphism of the algebras at every vertex. -/
def Hom.vertexEquiv (f : C ⟶ D) (i : Fin (p + 1)) :
    (C.vertexAlg i).carrier ≃ₐ[k] (D.vertexAlg i).carrier :=
  AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective (Hom.app f (le_refl i)) (f.bijective i))
    (f.map_one i) fun a b => f.map_comp le_rfl le_rfl a b

end Chain

end StandardForms.AnySize.Algebras
