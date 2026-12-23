/-
The monoidal category of representations of a quasi-bialgebra.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.Links2.QuasiHopf.Coherence
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The monoidal category of representations of a quasi-bialgebra

The finite-dimensional representations of a quasi-bialgebra over a field form a monoidal category.
Its associativity constraint is the action of the associator of the quasi-bialgebra. The same
category with this product is `Published2.QuasiHopf.Rep Q`, in `Canon.Lemmas.Links2.QuasiHopf.Rep`,
and its duals are in `Canon.Published2.QuasiHopf.Rigid`.

## Main definition

* `Published2.QuasiHopf.monoidalCategory Q`: the monoidal category of representations.
-/

open CategoryTheory TensorProduct

universe u v

namespace Published2.QuasiHopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- The **monoidal category of representations** of a quasi-bialgebra `Q` on an algebra `H` over a
field `k`. The objects are the representations of `H` on finite-dimensional vector spaces. The
tensor product is the one of vector spaces, on which `H` acts through the comultiplication, and the
unit is `k`, on which `H` acts through the counit. The associativity constraint is the action of the
associator of `Q`, followed by moving the brackets, and the unit isomorphisms are those of vector
spaces.

See more: egno-tensor-categories p.128 -/
@[instance_reducible]
noncomputable def monoidalCategory (Q : Hopf.QuasiBialgebra k H) :
    MonoidalCategory (Hopf.FDRep k H) where
  tensorObj M N := ⟨M.V ⊗[k] N.V, tensorRep Q M.ρ N.ρ⟩
  tensorUnit := ⟨k, (Algebra.lmul k k).comp Q.counit⟩
  tensorHom f g := ⟨TensorProduct.map f.1 g.1, map_isRepHom Q f.2 g.2⟩
  whiskerLeft M _ _ g := ⟨TensorProduct.map LinearMap.id g.1, map_isRepHom Q (𝟙 M : M ⟶ M).2 g.2⟩
  whiskerRight f N := ⟨TensorProduct.map f.1 LinearMap.id, map_isRepHom Q f.2 (𝟙 N : N ⟶ N).2⟩
  associator M N P :=
    Hopf.FDRep.isoOfLinearEquiv (assoc Q M.ρ N.ρ P.ρ) (assoc_isRepHom Q M.ρ N.ρ P.ρ)
  leftUnitor M := Hopf.FDRep.isoOfLinearEquiv (TensorProduct.lid k M.V) fun a =>
    (lid_comp_outerRep Q.counit M.ρ (Q.comul a)).trans (by rw [Q.counit_comul])
  rightUnitor M := Hopf.FDRep.isoOfLinearEquiv (TensorProduct.rid k M.V) fun a =>
    (rid_comp_outerRep Q.counit M.ρ (Q.comul a)).trans (by rw [Q.comul_counit])
  tensorHom_def _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  id_tensorHom_id _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_comp_tensorHom _ _ _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerLeft_id _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  id_whiskerRight _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associator_naturality f g h := Hopf.FDRep.hom_ext (assoc_naturality Q f.2 g.2 h.2)
  leftUnitor_naturality f :=
    Hopf.FDRep.hom_ext (TensorProduct.ext' fun c v => (map_smul f.1 c v).symm)
  rightUnitor_naturality f :=
    Hopf.FDRep.hom_ext (TensorProduct.ext' fun v c => (map_smul f.1 c v).symm)
  pentagon M N P R := Hopf.FDRep.hom_ext (pentagon Q M.ρ N.ρ P.ρ R.ρ)
  triangle M N := Hopf.FDRep.hom_ext (triangle Q M.ρ N.ρ)

end Published2.QuasiHopf
