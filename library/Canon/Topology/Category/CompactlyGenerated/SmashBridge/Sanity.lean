import Canon.Topology.Category.CompactlyGenerated.SmashBridge

universe u

namespace KTopStar.SmashBridgeSanity

open CategoryTheory Limits KTop Topology OnePoint KTopStar.Bridge

/-- Row: the smash bridge sends `[a, b]` to `a ∧ b`. -/
theorem smashIso_hom_mk (A B : Obj.{u}) (a : A.right) (b : B.right) :
    (smashIso A B).hom.right (smk a b) = Quotient.mk (kSet A B) (a, b) := rfl

/-- Row: the inverse bridge sends `a ∧ b` to `[a, b]`. -/
theorem smashIso_inv_mk (A B : Obj.{u}) (a : A.right) (b : B.right) :
    (smashIso A B).inv.right (Quotient.mk (kSet A B) (a, b)) = smk a b := rfl

/-- Row: the smash bridge sends the base point to the base point. -/
theorem smashIso_hom_base (A B : Obj.{u}) :
    (smashIso A B).hom.right (base (smash A B)) =
      Quotient.mk (kSet A B) (base A, base B) := rfl

/-- Row: in the library's `S⁰ ∧ S⁰`, `1 ∧ 1` is not the base point: the two pairs are distinct
and `(1, 1)` is off the wedge. -/
theorem kSmash_S0_one_ne_base :
    Quotient.mk (kSet S0.{u} S0.{u}) (s0one, s0one) ≠
      Quotient.mk (kSet S0.{u} S0.{u}) (base S0, base S0) := fun h ↦ by
  have hne : s0one.{u} ≠ base S0.{u} := fun e ↦
    coe_ne_infty (PUnit.unit : PUnit.{u + 1}) (congrArg (fromK (T := OnePoint PUnit.{u + 1})) e)
  rcases Quotient.exact h with h' | ⟨h₁ | h₁, _⟩
  · exact hne (congrArg Prod.fst h')
  · exact hne h₁
  · exact hne h₁

/-- Row: the bridge to `BasedObject KTop` keeps the space. -/
theorem basedEquiv_right (A : Obj.{u}) : (basedEquiv.functor.obj A).right = A.right := rfl

/-- Row: the inverse bridge from `BasedObject KTop` keeps the space. -/
theorem basedEquiv_inverse_right (X : BasedObject KTop.{u}) :
    (basedEquiv.inverse.obj X).right = X.right := rfl

/-- Row, the pin: `⊤_ KTop ⟶ Pt` in `basedEquiv` is the unique map into `Pt`. -/
theorem basedEquiv_pin_hom : terminalIsoPt.{u}.hom = ptIsTerminal.from (⊤_ KTop.{u}) := rfl

/-- Row, the pin: `Pt ⟶ ⊤_ KTop` in `basedEquiv` is `terminal.from Pt`. -/
theorem basedEquiv_pin_inv : terminalIsoPt.{u}.inv = terminal.from Pt.{u} := rfl

/-- Row, the direction: `basedEquiv` goes from `Under Pt` to `Under (⊤_ KTop)`, sending the
base map `Pt ⟶ A` to `⊤_ KTop ⟶ Pt ⟶ A`. -/
theorem basedEquiv_dir (A : Obj.{u}) :
    (basedEquiv.functor.obj A).hom = ptIsTerminal.from (⊤_ KTop.{u}) ≫ A.hom := rfl

/-- Row, the direction back: a based object `⊤_ KTop ⟶ X` goes to `Pt ⟶ ⊤_ KTop ⟶ X`. -/
theorem basedEquiv_dir_inv (X : BasedObject KTop.{u}) :
    (basedEquiv.inverse.obj X).hom = terminal.from Pt.{u} ≫ X.hom := rfl

/-- Row: on the point, the base of the carried object is the base of `A`, at every point of
`⊤_ KTop`. -/
theorem basedEquiv_base (A : Obj.{u}) (t : (⊤_ KTop.{u} : KTop.{u})) :
    ap (basedEquiv.functor.obj A).hom t = base A := rfl

/-- Row: the bridge to `PointedCGWHTop` keeps the base point. -/
theorem pointedEquiv_base (A : TObj.{u}) :
    (pointedEquiv.functor.obj A).hom.hom.hom.hom PUnit.unit = base A.obj := rfl

/-- Row: the round trip `T_* → PointedCGWHTop → T_*` is the identity on objects. -/
theorem pointedEquiv_round_trip (A : TObj.{u}) :
    pointedEquiv.inverse.obj (pointedEquiv.functor.obj A) = A := rfl

/-- Row: the round trip `PointedCGWHTop → T_* → PointedCGWHTop` is the identity on objects. -/
theorem pointedEquiv_round_trip' (X : PointedCGWHTop.{u, u}) :
    pointedEquiv.functor.obj (pointedEquiv.inverse.obj X) = X := rfl

end KTopStar.SmashBridgeSanity
