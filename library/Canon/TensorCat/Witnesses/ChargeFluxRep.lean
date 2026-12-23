import Canon.Lemmas.TensorCat.ToricRep

/-!
# Charges and fluxes of the toric code, spelled out

The braided monoidal category of complex representations of the group `ℤˣ × ℤˣ` of two signs,
with the braiding `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`, and the objects, algebras and
modules in it that serve as examples in tests:

* `TensorCat.ChargeFluxRep`: the category.  The charge operator of an object is the action of
  `(-1, 1)`, the flux operator is the action of `(1, -1)`.
* `TensorCat.ChargeFluxRep.e`, `TensorCat.ChargeFluxRep.m`: the electric and the magnetic
  line.
* `TensorCat.ChargeFluxRep.permAlg φ`: the algebra `ℂ × ℂ` of functions on two points, which
  the group elements with `φ g = -1` exchange; `chargeAlg` (`𝟙 ⊕ e`), `fermionAlg` (`𝟙 ⊕ f`)
  and `trivAlg` (`𝟙 ⊕ 𝟙`) are the three cases used.
* `TensorCat.ChargeFluxRep.dualAlg`: the dual numbers with a nilpotent of charge `-1`.
* `TensorCat.ChargeFluxRep.fluxMod`, `TensorCat.ChargeFluxRep.fluxAct`: the algebra
  `chargeAlg` with flux `-1`, as a right module over `chargeAlg`.

Every definition is given by its formula.  The laws are those of the same objects in
`Canon/Lemmas/TensorCat/ToricRep.lean`, where their properties are proved.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- The charges and fluxes of the toric code: the category of complex representations of the
group `ℤˣ × ℤˣ`, with the braiding defined below. -/
def ChargeFluxRep : Type 1 :=
  Rep.{0} ℂ (ℤˣ × ℤˣ)

namespace ChargeFluxRep

instance : Category ChargeFluxRep :=
  inferInstanceAs (Category (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : Preadditive ChargeFluxRep :=
  inferInstanceAs (Preadditive (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : Linear ℂ ChargeFluxRep :=
  inferInstanceAs (Linear ℂ (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalCategory ChargeFluxRep :=
  inferInstanceAs (MonoidalCategory (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalPreadditive ChargeFluxRep :=
  inferInstanceAs (MonoidalPreadditive (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalLinear ℂ ChargeFluxRep :=
  inferInstanceAs (MonoidalLinear ℂ (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : HasCoequalizers ChargeFluxRep :=
  inferInstanceAs (HasCoequalizers (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance (X : ChargeFluxRep) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  rep_preservesColimits_tensorLeft X

instance (X : ChargeFluxRep) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  rep_preservesColimits_tensorRight X

/-- The charge operator of an object: the action of the group element `(-1, 1)`. -/
def charge (X : ChargeFluxRep) : X ⟶ X :=
  Rep.applyAsHom (k := ℂ) (G := ℤˣ × ℤˣ) X (-1, 1)

/-- The flux operator of an object: the action of the group element `(1, -1)`. -/
def flux (X : ChargeFluxRep) : X ⟶ X :=
  Rep.applyAsHom (k := ℂ) (G := ℤˣ × ℤˣ) X (1, -1)

/-- The exchange `x ⊗ y ↦ y ⊗ x` of the two factors: the symmetric braiding of
representations. -/
def swap (X Y : ChargeFluxRep) : X ⊗ Y ≅ Y ⊗ X :=
  BraidedCategory.braiding (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) X Y

/-- The sign operator `(1 + c ⊗ 1 + 1 ⊗ f - c ⊗ f) / 2` of two objects, for the charge operator
`c` of the first and the flux operator `f` of the second: it is `-1` on the tensor product of
the part of charge `-1` of the first object and the part of flux `-1` of the second, and `1` on
the three other parts. -/
def sign (X Y : ChargeFluxRep) : X ⊗ Y ⟶ X ⊗ Y :=
  (2⁻¹ : ℂ) • (𝟙 (X ⊗ Y) + charge X ▷ Y + X ◁ flux Y - charge X ▷ Y ≫ X ◁ flux Y)

/-- The braiding of the toric code, `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`: the sign operator
followed by the exchange of the two factors. -/
def braiding (X Y : ChargeFluxRep) : X ⊗ Y ≅ Y ⊗ X where
  hom := sign X Y ≫ (swap X Y).hom
  inv := (swap X Y).inv ≫ sign X Y
  hom_inv_id := (ToricRep.braiding X Y).hom_inv_id
  inv_hom_id := (ToricRep.braiding X Y).inv_hom_id

instance : BraidedCategory ChargeFluxRep where
  braiding := braiding
  braiding_naturality_right := ToricRep.braiding_naturality_right
  braiding_naturality_left := ToricRep.braiding_naturality_left
  hexagon_forward := ToricRep.hexagon_forward
  hexagon_reverse := ToricRep.hexagon_reverse

/-- The electric line `e`: the complex line on which a group element `g` acts by its first
sign `g.1`, so that the charge is `-1` and the flux is trivial. -/
def e : ChargeFluxRep :=
  Rep.of (X := ℂ) ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.fst ℤˣ ℤˣ)))

/-- The magnetic line `m`: the complex line on which a group element `g` acts by its second
sign `g.2`, so that the charge is trivial and the flux is `-1`. -/
def m : ChargeFluxRep :=
  Rep.of (X := ℂ) ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.snd ℤˣ ℤˣ)))

/-- The representation on `ℂ × ℂ` in which the group elements `g` with `φ g = -1` exchange the
two coordinates and the others act trivially, for a sign character `φ`. -/
def permRep (φ : ℤˣ × ℤˣ →* ℤˣ) : Representation ℂ (ℤˣ × ℤˣ) (ℂ × ℂ) where
  toFun g := if φ g = 1 then 1 else (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap
  map_one' := map_one (ToricRep.permRep φ)
  map_mul' := map_mul (ToricRep.permRep φ)

/-- The algebra `ℂ × ℂ` of functions on two points, which the group elements `g` with
`φ g = -1` exchange, as an object of the toric code. -/
def permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) : ChargeFluxRep :=
  Rep.of (permRep φ)

/-- The algebra structure of `permAlg φ`: the unit is the inclusion of the scalars `c ↦ (c, c)`
and the multiplication is the coordinatewise multiplication of `ℂ × ℂ`. -/
instance (φ : ℤˣ × ℤˣ →* ℤˣ) : MonObj (permAlg φ) where
  one := Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    (σ := permRep φ) ⟨Algebra.linearMap ℂ (ℂ × ℂ),
      (repOne (ToricRep.permRep φ) (ToricRep.permRep_one φ)).hom.isIntertwining'⟩
  mul := Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := (permRep φ).tprod (permRep φ))
    (σ := permRep φ) ⟨LinearMap.mul' ℂ (ℂ × ℂ),
      (repMul (ToricRep.permRep φ) (ToricRep.permRep φ) (ToricRep.permRep φ)
        (ToricRep.permRep_mul φ)).hom.isIntertwining'⟩
  one_mul := MonObj.one_mul (ToricRep.permAlg φ)
  mul_one := MonObj.mul_one (ToricRep.permAlg φ)
  mul_assoc := MonObj.mul_assoc (ToricRep.permAlg φ)

/-- The algebra `𝟙 ⊕ e`: the functions on two points exchanged by the group elements of first
sign `-1`.  Its charge operator exchanges the two points and its flux is trivial. -/
abbrev chargeAlg : ChargeFluxRep :=
  permAlg (MonoidHom.fst ℤˣ ℤˣ)

/-- The algebra `𝟙 ⊕ f` of the fermion: the functions on two points exchanged by the group
elements whose two signs differ.  Its charge operator and its flux operator both exchange the
two points. -/
abbrev fermionAlg : ChargeFluxRep :=
  permAlg (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)

/-- The algebra `𝟙 ⊕ 𝟙`: the functions on two points with trivial action. -/
abbrev trivAlg : ChargeFluxRep :=
  permAlg 1

instance : IsCommMonObj chargeAlg :=
  ⟨(ToricRep.isCommMonObj_permAlg (MonoidHom.fst ℤˣ ℤˣ) rfl).mul_comm⟩

instance : IsCommMonObj trivAlg :=
  ⟨(ToricRep.isCommMonObj_permAlg 1 rfl).mul_comm⟩

/-- The representation on `ℂ × ℂ` in which the group elements of first sign `-1` exchange the
two coordinates and a group element `g` acts in addition by its second sign `g.2`. -/
def fluxRep : Representation ℂ (ℤˣ × ℤˣ) (ℂ × ℂ) where
  toFun g := (((g.2 : ℤ) : ℂ)) • permRep (MonoidHom.fst ℤˣ ℤˣ) g
  map_one' := map_one ToricRep.fluxRep
  map_mul' := map_mul ToricRep.fluxRep

/-- The algebra `chargeAlg` with flux `-1`, as an object: the object `m ⊗ (𝟙 ⊕ e)`. -/
def fluxMod : ChargeFluxRep :=
  Rep.of fluxRep

/-- The right action of the algebra `chargeAlg` on `fluxMod` by multiplication in `ℂ × ℂ`. -/
def fluxAct : fluxMod ⊗ chargeAlg ⟶ fluxMod :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := fluxRep.tprod (permRep (MonoidHom.fst ℤˣ ℤˣ)))
    (σ := fluxRep) ⟨LinearMap.mul' ℂ (ℂ × ℂ),
      (repMul ToricRep.chargeRep ToricRep.fluxRep ToricRep.fluxRep
        ToricRep.fluxRep_mul).hom.isIntertwining'⟩

/-- The representation on the dual numbers `ℂ[ε]` in which the group elements of first sign
`-1` act by `a + b ε ↦ a - b ε` and the others act trivially. -/
def dualRep : Representation ℂ (ℤˣ × ℤˣ) (DualNumber ℂ) where
  toFun g := if g.1 = 1 then 1 else
    (TrivSqZeroExt.map (-LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toLinearMap
  map_one' := map_one ToricRep.dualRep
  map_mul' := map_mul ToricRep.dualRep

/-- The dual numbers `ℂ[ε]/(ε²)` with `ε` of charge `-1` and trivial flux: the object `𝟙 ⊕ e`
with the multiplication in which `e` squares to zero. -/
def dualAlg : ChargeFluxRep :=
  Rep.of dualRep

/-- The algebra structure of `dualAlg`: the unit is the inclusion of the scalars and the
multiplication is that of the dual numbers. -/
instance : MonObj dualAlg where
  one := Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    (σ := dualRep) ⟨Algebra.linearMap ℂ (DualNumber ℂ),
      (repOne ToricRep.dualRep ToricRep.dualRep_one).hom.isIntertwining'⟩
  mul := Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := dualRep.tprod dualRep)
    (σ := dualRep) ⟨LinearMap.mul' ℂ (DualNumber ℂ),
      (repMul ToricRep.dualRep ToricRep.dualRep ToricRep.dualRep
        ToricRep.dualRep_mul).hom.isIntertwining'⟩
  one_mul := MonObj.one_mul ToricRep.dualAlg
  mul_one := MonObj.mul_one ToricRep.dualAlg
  mul_assoc := MonObj.mul_assoc ToricRep.dualAlg

instance : IsCommMonObj dualAlg :=
  ⟨(inferInstance : IsCommMonObj ToricRep.dualAlg).mul_comm⟩

end ChargeFluxRep

end TensorCat
