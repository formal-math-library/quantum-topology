/-
The opposite of a central algebra.
-/
import Canon.Lemmas.Links2.CentreReverse
import Canon.PrTensor.Central

/-!
# The opposite of a central algebra

The multiplication opposite `C^mop` of a tensor category `C` has the same Drinfeld centre as `C`,
with the half-braidings inverted and the braiding reversed. So an `A`–`B`-central algebra `C` has an
opposite, the `B`–`A`-central algebra `C^mop`. Brochier, Jordan and Snyder use it as the adjoint of
`C` in the Morita theory of braided tensor categories.

The functor `Z(C) ⥤ Z(C^mop)` reverses the order of tensor products. In `A` and `B` the order is
restored by the inverse braidings or by the braidings. So there are two opposites, and they are
inverse to each other.

## Main definitions

* `Published2.CentralOpposite.centre C`: the functor `(z, β) ↦ (z, β⁻¹)` from `Z(C)` to `Z(C^mop)`.
* `Published2.CentralOpposite.opposite C`: the opposite of the central algebra `C`, through the
  inverse braidings of `A` and `B`.
* `Published2.CentralOpposite.inverseOpposite C`: the same, through the braidings of `A` and `B`.
-/

universe v₁ u₁ u

namespace Published2.CentralOpposite

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k]

section Centre

variable (C : TensCat k)

/-- The functor from the Drinfeld centre of a tensor category `C` to the Drinfeld centre of its
multiplication opposite `C^mop` that inverts the half-braidings: it sends an object `z` with
half-braiding `z ⊗ x ≅ x ⊗ z` to `z` with the inverse `x ⊗ z ≅ z ⊗ x`, and is the identity on
morphisms.

See more: brochier-jordan-snyder-dualizability p.28 -/
def centre : Center C.carrier ⥤ Center C.mulOpposite.carrier where
  obj Z := ⟨Z.1,
    { β := fun U => (Z.2.β U).symm
      monoidal := fun U V => halfBraiding_inv_tensor Z.2 U V
      naturality := fun f => halfBraiding_inv_naturality Z.2 f }⟩
  map f := ⟨f.f, fun U => hom_comm_inv f U⟩

variable {C}

/-- An isomorphism `w ⊗ z ≅ y` in the Drinfeld centre of `C` is one from the tensor product of `z`
and `w` to `y` in the Drinfeld centre of `C^mop`. -/
noncomputable def tensorIso {Z W Y : Center C.carrier} (e : W ⊗ Z ≅ Y) :
    (centre C).obj Z ⊗ (centre C).obj W ≅ (centre C).obj Y :=
  let f : (centre C).obj Z ⊗ (centre C).obj W ⟶ (centre C).obj Y :=
    ⟨e.hom.f, fun U => (hom_comm_inv e.hom U).trans
      (congrArg (· ≫ e.hom.f ▷ (show C.carrier from U)) (tensor_β_inv Z W U))⟩
  haveI : IsIso f.f := (inferInstance : IsIso ((Center.forget C.carrier).map e.hom))
  Center.isoMk f

/-- An isomorphism from the unit object to `y` in the Drinfeld centre of `C` is one in the Drinfeld
centre of `C^mop`. -/
noncomputable def unitIso {Y : Center C.carrier} (e : 𝟙_ (Center C.carrier) ≅ Y) :
    𝟙_ (Center C.mulOpposite.carrier) ≅ (centre C).obj Y :=
  let f : 𝟙_ (Center C.mulOpposite.carrier) ⟶ (centre C).obj Y :=
    ⟨e.hom.f, fun U => (hom_comm_inv e.hom U).trans
      (congrArg (· ≫ e.hom.f ▷ (show C.carrier from U)) (unit_β_inv (D := C.carrier) U))⟩
  haveI : IsIso f.f := (inferInstance : IsIso ((Center.forget C.carrier).map e.hom))
  Center.isoMk f

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

/-- For a monoidal functor `F` from `P` to the Drinfeld centre of `C`, the monoidal structure of
`F ⋙ centre C` given by a braiding of `P`. The tensor product of the images of `x` and `y` is
`F y ⊗ F x`, and the structure morphism is `F y ⊗ F x ≅ F (y ⊗ x) ≅ F (x ⊗ y)`. -/
@[instance_reducible]
noncomputable def centreMonoidal (F : P ⥤ Center C.carrier) [F.Monoidal] (b : BraidedCategory P) :
    (F ⋙ centre C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso (Functor.Monoidal.εIso F)
      μIso := fun x y => tensorIso (Functor.Monoidal.μIso F y x ≪≫ F.mapIso (b.braiding y x))
      μIso_hom_natural_left := fun {x x'} f y => by
        have h : F.obj y ◁ F.map f ≫ μ F y x' ≫ F.map (b.braiding y x').hom =
            (μ F y x ≫ F.map (b.braiding y x).hom) ≫ F.map (f ▷ y) := by
          rw [μ_natural_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
            b.braiding_naturality_right]
        have h' := congrArg Center.Hom.f h
        exact Center.ext _ _ h'
      μIso_hom_natural_right := fun {x x'} y f => by
        have h : F.map f ▷ F.obj y ≫ μ F x' y ≫ F.map (b.braiding x' y).hom =
            (μ F x y ≫ F.map (b.braiding x y).hom) ≫ F.map (y ◁ f) := by
          rw [μ_natural_left_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
            b.braiding_naturality_left]
        have h' := congrArg Center.Hom.f h
        exact Center.ext _ _ h'
      associativity := fun x y z => by
        have h := congrArg Center.Hom.f (μ_braiding_associativity F x y z)
        rw [Center.comp_f (α_ (F.obj z) (F.obj y) (F.obj x)).inv, Center.associator_inv_f] at h
        exact Center.ext _ _ h
      left_unitality := fun x => by
        have h : (ρ_ (F.obj x)).hom = F.obj x ◁ ε F ≫
            (μ F x (𝟙_ P) ≫ F.map (b.braiding x (𝟙_ P)).hom) ≫ F.map (λ_ x).hom := by
          rw [Category.assoc, ← F.map_comp, braiding_leftUnitor,
            Functor.LaxMonoidal.right_unitality]
        have h' := congrArg Center.Hom.f h
        exact Center.ext _ _ h'
      right_unitality := fun x => by
        have h : (λ_ (F.obj x)).hom = ε F ▷ F.obj x ≫
            (μ F (𝟙_ P) x ≫ F.map (b.braiding (𝟙_ P) x).hom) ≫ F.map (ρ_ x).hom := by
          rw [Category.assoc, ← F.map_comp, braiding_rightUnitor,
            Functor.LaxMonoidal.left_unitality]
        have h' := congrArg Center.Hom.f h
        exact Center.ext _ _ h' }

/-- If `F` is braided for a braiding `q` of `P`, then `F ⋙ centre C` is braided for the reverse of
`q`, with the monoidal structure given by any braiding `b` of `P` that commutes with `q`. -/
private theorem μ_comp_map_braiding_inv (F : P ⥤ Center C.carrier) [F.Monoidal]
    (q b : BraidedCategory P)
    (hF : ∀ x y, μ F x y ≫ F.map (q.braiding x y).hom =
      (Center.braiding (F.obj x) (F.obj y)).hom ≫ μ F y x)
    (hb : ∀ x y, (b.braiding y x).hom ≫ (q.braiding y x).inv =
      (q.braiding x y).inv ≫ (b.braiding x y).hom) (x y : P) :
    letI := centreMonoidal F b
    μ (F ⋙ centre C) x y ≫ (F ⋙ centre C).map (q.braiding y x).inv =
      (β_ ((F ⋙ centre C).obj x) ((F ⋙ centre C).obj y)).hom ≫ μ (F ⋙ centre C) y x := by
  have hF' : μ F y x ≫ F.map (q.braiding x y).inv =
      (Center.braiding (F.obj x) (F.obj y)).inv ≫ μ F x y := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hF, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have h := congrArg Center.Hom.f <|
    show (μ F y x ≫ F.map (b.braiding y x).hom) ≫ F.map (q.braiding y x).inv =
      (Center.braiding (F.obj x) (F.obj y)).inv ≫ μ F x y ≫ F.map (b.braiding x y).hom by
      rw [← reassoc_of% hF', Category.assoc, ← F.map_comp, ← F.map_comp, hb]
  rw [Center.comp_f (Center.braiding _ _).inv, braiding_inv_f] at h
  exact Center.ext _ _ h

end Centre

variable {A B : BrTensCat k} (C : CentralAlg A B)

/-- The central functor of the opposite of a central algebra `C` with central functor `F`: it sends
`(b, a)` to `F (a, b)` with the inverse half-braiding. -/
def centralFunctor : B.carrier × A.bop.carrier ⥤ Center C.toTensCat.mulOpposite.carrier :=
  CategoryTheory.Prod.swap B.carrier A.carrier ⋙ C.functor ⋙ centre C.toTensCat

/-- The monoidal structure of `centralFunctor C` given by a braiding of `A` and a braiding of `B`:
its structure morphism is `F (a', b') ⊗ F (a, b) ≅ F (a' ⊗ a, b' ⊗ b) ≅ F (a ⊗ a', b ⊗ b')`. -/
@[instance_reducible]
noncomputable def centralFunctorMonoidal (a : BraidedCategory A.carrier)
    (b : BraidedCategory B.carrier) : (centralFunctor C).Monoidal :=
  letI := centreMonoidal C.functor (prodBraiding a b)
  swapMonoidal (C.functor ⋙ centre C.toTensCat)

/-- The central functor of the opposite is braided, for braidings of `A` and `B` that commute with
the given ones. -/
private theorem isProdBraided (a : BraidedCategory A.carrier) (b : BraidedCategory B.carrier)
    (ha : ∀ y y', (a.braiding y' y).hom ≫ (A.braided.braiding y' y).inv =
      (A.braided.braiding y y').inv ≫ (a.braiding y y').hom)
    (hb : ∀ x x', (b.braiding x' x).hom ≫ (B.braided.braiding x x').hom =
      (B.braided.braiding x' x).hom ≫ (b.braiding x x').hom) :
    @TensorCat.IsProdBraided B.carrier _ _ B.braided A.bop.carrier _ _ A.bop.braided _ _ _ _
      (centralFunctor C) (centralFunctorMonoidal C a b) :=
  fun X X' Y Y' => μ_comp_map_braiding_inv C.functor (prodBraiding A.braided B.bop.braided)
    (prodBraiding a b) (fun x y => C.isProdBraided x.1 y.1 x.2 y.2)
    (fun x y => Prod.ext (ha x.1 y.1) (hb x.2 y.2)) (Y, X) (Y', X')

/-- The central functor of the opposite is cocontinuous and linear in each variable. -/
private theorem isCocontinuousBilinear : IsCocontinuousBilinear k
    (Functor.curry.obj (centralFunctor C ⋙ Center.forget C.toTensCat.mulOpposite.carrier)) :=
  ⟨C.isCocontinuousBilinear.2, C.isCocontinuousBilinear.1⟩

/-- The opposite of an `A`–`B`-central algebra `C` with central functor `F`: the `B`–`A`-central
algebra `C^mop`, the tensor category `C` with the tensor product in the other order. Its central
functor sends `(b, a)` to `F (a, b)` with the inverse half-braiding. Its tensorators are those of
`F`, from `F (a', b') ⊗ F (a, b)` to `F (a' ⊗ a, b' ⊗ b)`, followed by the images under `F` of the
inverse braidings `a' ⊗ a ≅ a ⊗ a'` and `b' ⊗ b ≅ b ⊗ b'` of `A` and `B`.

Convention: the source leaves the tensorators open. They are chosen with the same sign for `A` and for `B`, so that the opposite of the identity 1-morphism of `A` is the identity 1-morphism.

See more: brochier-jordan-snyder-dualizability p.59 -/
noncomputable def opposite : CentralAlg B A where
  toTensCat := C.toTensCat.mulOpposite
  functor := centralFunctor C
  monoidal := centralFunctorMonoidal C A.bop.braided B.bop.braided
  isProdBraided := isProdBraided C _ _ (fun _ _ => rfl) fun x x' =>
    (B.braided.braiding x x').inv_hom_id.trans (B.braided.braiding x' x).hom_inv_id.symm
  isCocontinuousBilinear := isCocontinuousBilinear C

/-- The inverse opposite of an `A`–`B`-central algebra `C` with central functor `F`: the opposite of
`C` with the braidings `a' ⊗ a ≅ a ⊗ a'` and `b' ⊗ b ≅ b ⊗ b'` of `A` and `B` in place of the
inverse braidings. It is the central algebra with opposite `C`.

See more: brochier-jordan-snyder-dualizability p.59 -/
noncomputable def inverseOpposite : CentralAlg B A where
  toTensCat := C.toTensCat.mulOpposite
  functor := centralFunctor C
  monoidal := centralFunctorMonoidal C A.braided B.braided
  isProdBraided := isProdBraided C _ _ (fun y y' =>
    (A.braided.braiding y' y).hom_inv_id.trans (A.braided.braiding y y').inv_hom_id.symm)
      fun _ _ => rfl
  isCocontinuousBilinear := isCocontinuousBilinear C

end Published2.CentralOpposite
