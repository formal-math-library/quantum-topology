/-
The multiplication opposite of a central algebra, a central algebra over the same two braided
tensor categories in the other order.
-/
import Canon.Lemmas.Links5.ReverseCenter
import Canon.PrTensor.Central
import Canon.PrTensor.MultiplicationOpposite

/-!
# The multiplication opposite of a central algebra

In the Morita theory of braided tensor categories Brochier, Jordan and Snyder take the
multiplication opposite `C^mop` for the left and for the right adjoint of an `A`–`B`-central algebra
`C`. It is a `B`–`A`-central algebra: its central functor is the composite

`B ⊠ A^bop ⟶ (A ⊠ B^bop)^bop ⟶ Z(C)^bop ⟶ Z(C^mop)`

of the exchange of the two factors, the central functor of `C` and the braided tensor equivalence
`(z, β) ↦ (z, β⁻¹)`, where `Z` is the Drinfeld centre and `^bop` stands for the inverse braiding.

That equivalence keeps the tensor product of central objects only up to a braiding. The braiding of
`Z(C)` and its inverse both make it a braided tensor functor, and they give two central algebras.
For the identity 1-morphism of a braided tensor category the first one is again an identity
1-morphism exactly if the category has a twist.

* `Published5.centerMulOppositeBraided C`: the braided tensor equivalence `(z, β) ↦ (z, β⁻¹)`.
* `Published5.mulOppositeAlg C`: the opposite formed with the braiding of `Z(C)`.
* `Published5.mulOppositeInvAlg C`: the opposite formed with the inverse of that braiding.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- The functor from the Drinfeld centre of a tensor category `C` to the Drinfeld centre of its
multiplication opposite `C^mop` that sends `z` with the half-braiding `β` to `z` with the inverse
half-braiding `β⁻¹`, and a morphism to itself. -/
def centerMulOpposite.functor (C : TensCat k) :
    Center C.carrier ⥤ Center C.mulOpposite.carrier where
  obj z := ⟨C.toMulOpposite.obj z.1,
    { β := fun x => (z.2.β x).symm
      monoidal := fun x y => Published5Lemmas.halfBraiding_tensor_inv z.2 y x
      naturality := fun f => Published5Lemmas.halfBraiding_naturality_inv z.2 f }⟩
  map f := ⟨f.f, Published5Lemmas.center_comm_inv f⟩

/-- The equivalence of categories `(z, β) ↦ (z, β⁻¹)` from the Drinfeld centre of a tensor category
`C` to the Drinfeld centre of its multiplication opposite `C^mop`. Its inverse is given by the same
formula. -/
def centerMulOpposite (C : TensCat k) : Center C.carrier ≌ Center C.mulOpposite.carrier where
  functor := centerMulOpposite.functor C
  inverse := centerMulOpposite.functor C.mulOpposite
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

/-- The braided tensor equivalence `(z, β) ↦ (z, β⁻¹)` from `Z(C)^bop`, the Drinfeld centre of a
tensor category `C` with the inverse braiding, to `Z(C^mop)`, the Drinfeld centre of the
multiplication opposite. Its tensor comparison at `z` and `w` is the braiding `w ⊗ z ⟶ z ⊗ w` of the
Drinfeld centre of `C`.

Convention: the source leaves the tensor comparison unnamed; it is the braiding of `Z(C)` here. The equivalence is read from `Z(C)^bop` to `Z(C^mop)`, as the source's functor for `C^mop` in place of `C`. Half-braidings are morphisms `z ⊗ x ⟶ x ⊗ z`, as in Mathlib's centre.

See more: brochier-jordan-snyder-dualizability p.28 -/
@[instance_reducible]
noncomputable def centerMulOppositeBraided (C : TensCat k) :
    @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.mulOpposite.carrier) _ _ _ (centerMulOpposite C).functor :=
  @Functor.Braided.mk _ _ _ (reverseBraiding (Center C.carrier)) _ _ _ _ _
    (Published5Lemmas.reverseCenterMonoidal C.carrier inferInstance) (fun z w =>
      Center.ext _ _ ((congrArg (fun g => g.f) (β_ w z).hom_inv_id).trans
        (z.2.β w.1).inv_hom_id.symm))

/-- The same equivalence from `Z(C)^bop` to `Z(C^mop)`, with the inverse of the braiding of the
Drinfeld centre of `C` as tensor comparison. -/
@[instance_reducible]
noncomputable def centerMulOppositeInvBraided (C : TensCat k) :
    @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.mulOpposite.carrier) _ _ _ (centerMulOpposite C).functor :=
  @Functor.Braided.mk _ _ _ (reverseBraiding (Center C.carrier)) _ _ _ _ _
    (Published5Lemmas.reverseCenterMonoidal C.carrier (reverseBraiding _)) (fun z w =>
      Center.ext _ _ (congrArg (· ≫ _) ((Iso.hom_comp_eq_id (z.2.β w.1)).1
        (congrArg (fun g => g.f) (Center.braiding z w).hom_inv_id))))

variable {A B : BrTensCat k}

/-- The `B`–`A`-central algebra that an `A`–`B`-central algebra `C` and a braided tensor structure
on the equivalence `(z, β) ↦ (z, β⁻¹)` from `Z(C)^bop` to `Z(C^mop)` give: its tensor category is
`C^mop` and its central functor is the composite

`B ⊠ A^bop ⟶ (A ⊠ B^bop)^bop ⟶ Z(C)^bop ⟶ Z(C^mop)`

of the exchange of the two factors, the central functor of `C` and the equivalence. -/
noncomputable def mulOppositeAlg.induced (C : CentralAlg A B)
    (G : @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.toTensCat.mulOpposite.carrier) _ _ _ (centerMulOpposite C.toTensCat).functor) :
    CentralAlg B A where
  toTensCat := C.toTensCat.mulOpposite
  functor := CategoryTheory.Prod.swap B.carrier A.carrier ⋙ C.functor ⋙
    (centerMulOpposite C.toTensCat).functor
  monoidal :=
    let _ := Published5Lemmas.swapMonoidal B.carrier A.carrier
    inferInstance
  isProdBraided := Published5Lemmas.isProdBraided_swap_comp (A := A.carrier) (B := B.carrier)
    C.functor C.isProdBraided (centerMulOpposite C.toTensCat).functor
  isCocontinuousBilinear := ⟨C.isCocontinuousBilinear.2, C.isCocontinuousBilinear.1⟩

/-- The multiplication opposite of an `A`–`B`-central algebra `C` with central functor `F`: the
`B`–`A`-central algebra whose tensor category is the multiplication opposite `C^mop` and whose
central structure is induced from that of `C` by the braided tensor equivalence
`(z, β) ↦ (z, β⁻¹)` from `Z(C)^bop` to `Z(C^mop)`. So its central functor sends `(b, a)` to the
object `F (a ⊠ b)` with the inverse of its half-braiding.

Convention: the source leaves the tensor comparison of the equivalence unnamed; it is the braiding of `Z(C)` here. The choice of the inverse braiding is `Published5.mulOppositeInvAlg`; the two agree for symmetric braidings.

See more: brochier-jordan-snyder-dualizability p.59
See more: brochier-jordan-snyder-dualizability p.28 -/
noncomputable def mulOppositeAlg (C : CentralAlg A B) : CentralAlg B A :=
  mulOppositeAlg.induced C (centerMulOppositeBraided C.toTensCat)

/-- The multiplication opposite of an `A`–`B`-central algebra `C` formed with the inverse braiding:
the `B`–`A`-central algebra whose tensor category is the multiplication opposite `C^mop` and whose
central structure is induced from that of `C` by the equivalence `(z, β) ↦ (z, β⁻¹)` from `Z(C)^bop`
to `Z(C^mop)`, with the inverse of the braiding of `Z(C)` as tensor comparison.

Convention: the source leaves the tensor comparison of the equivalence unnamed, and the braiding of `Z(C)` and its inverse both make it a braided tensor equivalence; this is the choice of the inverse braiding.

See more: brochier-jordan-snyder-dualizability p.59
See more: brochier-jordan-snyder-dualizability p.28 -/
noncomputable def mulOppositeInvAlg (C : CentralAlg A B) : CentralAlg B A :=
  mulOppositeAlg.induced C (centerMulOppositeInvBraided C.toTensCat)

end Published5
