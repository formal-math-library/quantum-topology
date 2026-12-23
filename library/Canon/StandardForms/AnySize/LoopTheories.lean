import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismSingularities.Structured.LoopTheories

/-!
# Framed theories with values in a looping, for targets of any size

The framed bordisms and those with free boundary are small, while the target of a field theory may
lie in any universe `w`.  This file lifts the bordisms, with the actions of the orthogonal groups on
their framings, and gives there the spaces of theories with values in the `k`-fold looping at the
unit of the target, restriction to empty free boundary, and the values at the framed point and at
the half-interval.

## Main definitions

* `StandardForms.AnySize.liftedFramedLoopTheories k d e C`: the framed theories, with the action of
  `O(d + 1)`.
* `StandardForms.AnySize.liftedBoundaryLoopTheories k d e C`: those with free boundary, with the
  action of `O(d)`.
* `StandardForms.AnySize.liftedLoopTheoriesRestriction k d e C`: restriction to empty free boundary.
* `StandardForms.AnySize.liftedEvalLoopPoint k d e C`,
  `StandardForms.AnySize.liftedEvalLoopHalfInterval k d e C`: the values at the framed point and at
  the half-interval.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

variable {n : ℕ}

section Theories

variable {G : SSet.{0}} [GrpObj G]
  (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)

/-- The values of a small diagram with an action of a group, lifted to the universe `w`. -/
abbrev liftDiagram : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
  F ⋙ Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0}

/-- The lifted group acts on the lifted values as the small group does on the small ones. -/
instance liftDiagram.modObj (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj (liftSSet.{w} G) ((liftDiagram.{w} F).obj x) :=
  liftSSet.modObj G (F.obj x).X

/-- The lifted structure maps of a diagram with an action are equivariant. -/
instance liftDiagram.isModHom (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    IsModHom (liftSSet.{w} G) ((liftDiagram.{w} F).map f) :=
  liftSSet.isModHom_map (F.map f).hom

/-- The homotopy coherent maps to `C` out of the lift of a small diagram with an action of a group,
with the action of the lifted group by `(g • Z) M = Z (g⁻¹ • M)`. -/
noncomputable def liftedTheories (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    Mod SSet.{w} (liftSSet.{w} G) :=
  letI := coherentNat.modObj (liftSSet.{w} G) (liftDiagram.{w} F) (Functor.uncurry.obj C)
  ⟨coherentNat (liftDiagram.{w} F) (Functor.uncurry.obj C)⟩

end Theories

/-- The lift of a map `β` from a pointed cell to a small diagram: it sends a simplex of the pointed
cell, which is the same set in every universe, to the lift of its image under `β`. -/
noncomputable def liftCell {c : Fin n → SimplexCategory} {B : UnitPart c}
    {P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (β : pointedCellDiagram.{0} B ⟶ P) :
    pointedCellDiagram.{w} B ⟶ P ⋙ SSet.uliftFunctor.{w, 0} where
  app x :=
    { app := fun Δ => ↾fun s : ULift.{w} ((pointedCell B).obj x) =>
        ULift.up ((β.app x).app Δ (ULift.up s.down : ULift.{0} ((pointedCell B).obj x)))
      naturality := fun Δ Δ' θ => by
        ext s
        exact congrArg ULift.up (NatTrans.naturality_apply (β.app x) θ
          (ULift.up s.down : ULift.{0} ((pointedCell B).obj x))) }
  naturality x y f := by
    ext Δ s
    exact congrArg ULift.up (congrArg (fun φ => φ.app Δ
      (ULift.up s.down : ULift.{0} ((pointedCell B).obj x))) (β.naturality f))

variable (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The space of framed theories of dimension `d + 1 = n - k` with values in the `k`-fold looping
at the unit of a `Γ`-object `C` of any universe, with its action of `O(d + 1)`: the homotopy
coherent maps to `C` out of the lift of the product of the framed bordisms with the `k`-cube, at the
unit on its boundary, on which the group acts through the framings by `(g • Z) M = Z (g⁻¹ • M)`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: framed (d+1)-theories in Ω^k C with p.44's action of O(d+1) (k: source's k−1); written adjointly out of bordisms × k-cube, boundary at the unit; small bordisms and group lifted to the universe of C; C any Γ-object, a default: the derived space where its levels are Kan. -/
noncomputable def liftedFramedLoopTheories : Mod SSet.{w} (liftSSet.{w} (orthogonalSing (d + 1))) :=
  liftedTheories (framedSuspensionOf k d e (PBordFrGamma.mod (d + 1) (d + 1))) C

/-- The space of framed theories of dimension `d + 1 = n - k` with free boundary and values in the
`k`-fold looping at the unit of a `Γ`-object `C` of any universe, with its action of `O(d)`: the
homotopy coherent maps to `C` out of the lift of the product with the `k`-cube, at the unit on its
boundary, of the framed bordisms with a collared free boundary, on which the group acts through the
framings of both strata.  In the cobordism hypothesis with singularities it takes the place of the
arrows out of the unit, as `liftedFramedLoopTheories` takes that of the objects.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: functors on the framed manifolds with boundary of Example 4.3.22 with values in Ω^k C, written adjointly; O(d) acts through framings as on p.44, inward vector fixed; small bordisms and group lifted to the universe of C; C any Γ-object, a default: the derived space where its levels are Kan. -/
noncomputable def liftedBoundaryLoopTheories : Mod SSet.{w} (liftSSet.{w} (orthogonalSing d)) :=
  liftedTheories (boundarySuspension k d e) C

/-- `O(d)` acts on the framed theories through the matrices that fix the last vector. -/
noncomputable instance liftedFramedLoopTheoriesModObj :
    ModObj (liftSSet.{w} (orthogonalSing d)) (liftedFramedLoopTheories k d e C).X :=
  (liftedTheories (framedSuspension k d e) C).mod

/-- Restriction of theories with free boundary to the manifolds with empty free boundary, for a
target of any universe.

See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: restriction along the lift of the functor that takes a framed manifold as one with empty boundary, halfIntervalEndModInclusion; theories with values in a looping, written adjointly. -/
noncomputable def liftedLoopTheoriesRestriction :
    (liftedBoundaryLoopTheories k d e C).X ⟶ (liftedFramedLoopTheories k d e C).X :=
  coherentNat.precomp (Functor.whiskerRight (cubeProductModMap (orthogonalSing d) k e
    (Functor.uncurry.map (halfIntervalEndModInclusion d)))
      (Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0})) _

/-- Restriction commutes with the actions of `O(d)`. -/
instance isModHom_liftedLoopTheoriesRestriction :
    IsModHom (liftSSet.{w} (orthogonalSing d)) (liftedLoopTheoriesRestriction k d e C) := by
  refine (isModHom_iff_smulApp (liftSSet.{w} (orthogonalSing d)) _ _ _).2
    fun c g φ => Subtype.ext ?_
  let t : liftDiagram.{w} (framedSuspension k d e) ⟶ liftDiagram.{w} (boundarySuspension k d e) :=
    Functor.whiskerRight (cubeProductModMap (orthogonalSing d) k e
      (Functor.uncurry.map (halfIntervalEndModInclusion d)))
        (Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0})
  have : ∀ x, IsModHom (liftSSet.{w} (orthogonalSing d)) (t.app x) :=
    fun x => liftSSet.isModHom_map (Mod.Hom.hom _)
  exact CoherentFamily.translate_precomp (liftSSet.{w} (orthogonalSing d)) t
    (SSet.yonedaEquiv.symm g) φ.1

/-- The value of a framed theory at the standard framed point, an object of the looping, for a
target of any universe.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: Z ↦ Z(∗) for theories with values in Ω^k C, onto its space of objects, the closed k-morphisms of C; the lifted point with its standard framing, suspended to such a morphism; the map on spaces of objects alone. -/
noncomputable def liftedEvalLoopPoint :
    (liftedFramedLoopTheories k d e C).X ⟶ loopObjects ⟨k, by omega⟩ C :=
  coherentNat.precomp (liftCell.{w} (cubeProductCell (orthogonalSing d) k e
    (Functor.uncurry.obj (framedBlockMod d)) (PBordFrGamma.point (d + 1)))) _

/-- The value of a theory with free boundary at the half-interval, an arrow out of the unit of the
looping, for a target of any universe.

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the arrow 1 → C of Example 4.3.22 as the value at the lifted half-interval, the cone on halfIntervalEnd, a 1-morphism out of the unit to its end, whose framing is (∂₁, …, ∂_d, ∂₀), the standard one cyclically reordered; theories with values in a looping. -/
noncomputable def liftedEvalLoopHalfInterval :
    (liftedBoundaryLoopTheories k d e C).X ⟶ loopUnitArrows ⟨k, by omega⟩ C :=
  coherentNat.precomp (liftCell.{w} (halfIntervalSuspensionCell k d e)) _

end StandardForms.AnySize
