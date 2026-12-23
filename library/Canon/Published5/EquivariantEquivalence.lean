/-
Quasi-coherent sheaves on the quotient stack of a representation variety as equivariant modules.
-/
import Canon.Lemmas.Published5.SheafEquivalence

/-!
# Sheaves on the quotient stack of a representation variety

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The
quasi-coherent sheaves on the quotient stack `[Hom(Γ, G) / G]` are the equivariant modules on the
representation variety `Hom(Γ, G)`.

## Main definitions

* `Published5.EquivariantModule.equivalenceQCoh`: the equivalence of categories.
-/

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

noncomputable section

namespace Published5.EquivariantModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- The map from the equivariant module of the sheaf of an equivariant module `M` to `M`: a section
of the sheaf over the point of the universal homomorphism, which is an invariant element of the
pullback of `M` to the trivial torsor, goes to its value at the unit section of the torsor. -/
def counit : toSheaf ⋙ ofSheaf ⟶ 𝟭 (EquivariantModule k H Γ) where
  app M :=
    ⟨{ toFun := fun n => unitEval M n.1
       map_add' := (counitApp M).map_add
       map_smul' := (counitApp M).map_smul }, coact_counitApp M⟩
  naturality _ _ α := Subtype.ext (LinearMap.ext (counitApp_map α))

instance isIso_counit : IsIso (counit (k := k) (H := H) (Γ := Γ)) :=
  have (M : EquivariantModule k H Γ) : IsIso (counit.app M) :=
    isIso_of_bijective _ (bijective_counitApp M)
  NatIso.isIso_of_isIso_app _

/-- The **equivalence** between the equivariant modules on the representation variety `Hom(Γ, G)`
and the quasi-coherent sheaves on the quotient stack `[Hom(Γ, G) / G]`.  An equivariant module `M`
goes to its sheaf (`toSheaf`), whose sections over a point of the quotient stack are the invariant
elements of the pullback of `M` to the torsor of the point.  A sheaf goes to its pullback along the
projection from `Hom(Γ, G)` to the quotient stack (`ofSheaf`).  The pullback of the sheaf of `M` is
identified with `M` by the values of the sections at the unit section of the trivial torsor
(`counit`).

See more: bzbj-integrating-quantum-groups p.10; bzbj-integrating-quantum-groups p.49
Convention: Γ is any group, where the source has the fundamental group of a surface; G is any affine group scheme over k. -/
def equivalenceQCoh : EquivariantModule k H Γ ≌ (HomQuotientStack k H Γ).QCoh :=
  let i : toSheaf ⋙ ofSheaf ≅ 𝟭 (EquivariantModule k H Γ) := asIso counit
  toSheaf.asEquivalence.changeInverse
    (Iso.isoInverseComp (G := toSheaf.asEquivalence) i ≪≫ Functor.rightUnitor _).symm

end Published5.EquivariantModule
