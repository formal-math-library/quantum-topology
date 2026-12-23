import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismLow.DimensionOne
import Canon.Lemmas.StandardForms.AnySize.PathArrows
import Canon.StandardForms.AnySize.DiscPairs

/-!
# Calabi–Yau objects, in any universe

Let `C` be a symmetric monoidal complete 2-fold Segal space in any universe.  A Calabi–Yau object of
`C` is a dualizable object `X` with a 2-morphism `η : dim X ⟶ 1` that is equivariant for the
rotations and the counit of an adjunction between the two halves of `dim X`.  The object is given
with the one-dimensional theory `Z₀` whose value at the point it is, and `dim X` is the value of
`Z₀` on the circle, so such an object is a pair `(Z₀, η)`.

## Main definitions

* `StandardForms.AnySize.IsCounitArrow Y hY t e`: the 2-morphism `e` is the counit of an adjunction.
* `StandardForms.AnySize.IsCounitOnDiscs hC Z₀ η`: on the round discs `η` is the counit of an
  adjunction of the values of `Z₀` on the two halves of the boundary circle.
* `StandardForms.AnySize.calabiYauSpace hE hC`: the space of Calabi–Yau objects.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

namespace StandardForms.AnySize

noncomputable section

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

section Counit

variable (Y : NUpleSimplicialSpace.{w} (1 + 1))

/-- A 4-simplex `ω` of the full sub-(∞,2)-category on two objects presents an adjunction with unit
`η` and counit `ε`. Write `ω_{ab}` for the edges of `ω`. The 1-morphism `ω_{12}` is left adjoint to
`ω_{23}`, and the edges `ω_{34}` and `ω_{01}` are second copies of the two, identified with them by
`T` and its inverse `T'`. The unit goes from the identity `ω_{11}` to the composite `ω_{13}`, and the
counit from the composite `ω_{02}` to the identity `ω_{22}`; `η'` and `ε'` are the two between the
copies. The other four 2-morphisms are whiskerings, and the last two conditions are the triangle
identities.

The objects are labels and have no loops. So the 2-morphisms fix their ends, whiskering is an
operation, and the condition says exactly that `η` and `ε` satisfy the two triangle identities
(`StandardForms.AnySize.isAdjunctionOn_iff`).

See more: lurie-classification-tft-cobordism-hypothesis p.39
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: an adjunction in the homotopy 2-category, for two chosen objects; the composites of 1-morphisms are supplied by a 4-simplex, whose edges repeat the two 1-morphisms up to invertible 2-morphisms. -/
def IsAdjunctionOn (a : ULift.{w} (Fin 2) → Y.Obj)
    (ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow ((onObjects Y a) _⦋1⦌)) : Prop :=
  let B := onObjects Y a
  ∃ (T T' : HoArrow (B _⦋2⦌)) (η' ε' lη εl ηr rε : HoArrow (B _⦋1⦌)),
    T.src = triangleOf B ω 0 1 2 ∧ T.tgt = triangleOf B ω 2 3 4 ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    η.src = edgeOf B ω 1 1 ∧ η.tgt = edgeOf B ω 1 3 ∧
    ε.src = edgeOf B ω 0 2 ∧ ε.tgt = edgeOf B ω 2 2 ∧
    HoArrow.IsComposite (((T'.map (B.δ 0)).map (B.δ 1)).map (B.σ 0)) η η' ∧
    HoArrow.IsComposite (T'.map (B.δ 1)) ε ε' ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 0 1 1) (triangleOf B ω 0 1 3)
      (HoArrow.id (edgeOf B ω 0 1)) η ηr ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 0 2 3) (triangleOf B ω 2 2 3)
      ε (HoArrow.id (edgeOf B ω 2 3)) rε ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 3 3 4) (triangleOf B ω 1 3 4)
      η' (HoArrow.id (edgeOf B ω 3 4)) lη ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 1 2 4) (triangleOf B ω 1 2 2)
      (HoArrow.id (edgeOf B ω 1 2)) ε' εl ∧
    (∃ z : HoArrow (B _⦋1⦌), HoArrow.IsComposite lη εl z ∧
      HoArrow.IsComposite (T.map (B.δ 0)) z (HoArrow.id (edgeOf B ω 1 2))) ∧
    ∃ z : HoArrow (B _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
      HoArrow.IsComposite z (T'.map (B.δ 2)) (HoArrow.id (edgeOf B ω 0 1))

/-- The 2-morphism `e` of a 2-fold Segal space `Y` of any universe is the counit of an adjunction of
the composable pair of 1-morphisms of the triangle `t`, the second being left adjoint to the first:
it goes from the composite that `t` gives to the identity at the last vertex of `t`, and there are
an adjunction in the full sub-(∞,2)-category on two objects, with ends fixed, and an isomorphism `W`
of its triangle with `t` which carries its counit to `e`, the identity at the target being moved by
`W` itself.

See more: lurie-classification-tft-cobordism-hypothesis p.39
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: a counit as in Definition 2.3.6, the unit existential; the homotopy 2-category of a complete 2-fold Segal space is read in `onObjects` on two objects, ends fixed; the counit starts at the first arrow followed by the second; e is compared through an isomorphism of composable pairs. -/
def IsCounitArrow (_hY : IsCompleteNFoldSegal Y) (t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (e : HoArrow (pairLevels Y _⦋1⦌)) : Prop :=
  e.tgt = edgeOf (pairLevels Y) t 2 2 ∧
    ∃ (a : ULift.{w} (Fin 2) → Y.Obj) (ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((onObjects Y a) _⦋1⦌)) (W : HoArrow (pairLevels Y _⦋2⦌))
      (v : HoArrow (pairLevels Y _⦋1⦌)),
      IsAdjunctionOn Y a ω η ε ∧ W.IsIso ∧
      W.src = (((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf (onObjects Y a) ω 0 1 2) ∧
      W.tgt = t ∧ HoArrow.IsComposite (W.map ((pairLevels Y).δ 1)) e v ∧
      HoArrow.IsComposite (ε.map ((onObjects.forget Y a).app (op ⦋1⦌)))
        (W.map ((pairLevels Y).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) v

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}

/-- The 2-morphism `η : dim X ⟶ 1` is the counit of an adjunction between `ev` and `coev`, with `ev`
left adjoint, for the object `X` of a theory `Z₀` on 0- and 1-manifolds and a family `η` over the
round discs.  On every disc whose boundary circle is cut into two halves, the values of `Z₀` on the
halves are `coev` followed by `ev`; `η` starts at the value of `Z₀` on the circle, so it can be read
as a 2-morphism `v` out of their composite; and `v`, followed by an invertible 2-morphism `q` from
the value on the empty 1-manifold to the identity of the unit, is the counit of an adjunction of the
two.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: Definition 4.2.6 (2), η : ev ∘ coev → 1 as the counit for an adjunction between ev and coev, asked on every disc and every pair of half circles that make up its boundary; the choice of q is harmless, as automorphisms of the identity of 1 carry counits to counits. -/
def IsCounitOnDiscs (hC : IsSymmetricMonoidalComplete C)
    (Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌)
    (η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌) : Prop :=
  let Y := C.obj (1 : ℕ)
  let c : Ends × UnitalArrowShape := (none, ⟨(1, none), Or.inl rfl⟩)
  ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌), IsCircleCut E k T →
    let halves := (Y.map (relabelLow ⦋2⦌).op).app _
      ((symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (op fun _ => ⦋2⦌) (ULift.up T)).app _ Z₀)
    let cut := pathHoArrow (pairLevels Y _⦋1⦌)
      (pathMap ((evalEdge (F := objectsDiagram (liftGamma.{w} (oneDimensional E)))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
        (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
            (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
        (withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋2⦌))
          (ULift.up T))).app _ Z₀) ≫ Y.map (relabelLow ⦋1⦌).op)
    let source := pathHoArrow (pairLevels Y _⦋1⦌)
      (pathMap ((evalEdge
        (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (liftSSet.{w} (roundDiscs E : SSet.{0})))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        (Prod.mkHom (Limits.WidePushoutShape.Hom.init 0) (𝟙 _) : c ⟶ (some 0, c.2))
          (ULift.up k)).app _ η) ≫ Y.map (relabelLow ⦋1⦌).op)
    let disc : HoArrow (pairLevels Y _⦋1⦌) := HoArrow.ofEdge ((Y.map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (liftSSet.{w} (roundDiscs E : SSet.{0})))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) c (ULift.up k)).app _ η))
    ∃ u v q e : HoArrow (pairLevels Y _⦋1⦌), HoArrow.IsComposite u source cut ∧
      HoArrow.IsComposite u disc v ∧ q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow Y (hC.2 (1 : ℕ)) halves e

/-- The space of Calabi–Yau objects of a symmetric monoidal `(∞,2)`-category `C` of any universe.
Such an object is a dualizable object `X` with a 2-morphism `η : dim X ⟶ 1` that is equivariant for
the rotations and the counit of an adjunction between the two halves of `dim X`.

The object is given with the theory `Z₀` on oriented 0- and 1-manifolds whose value at the point it
is; these manifolds are the levels `(k, 0)` of the noncompact part of the surfaces.  The 2-morphism
`η` is a family over the space of round discs, the classifying space of the rotations: over each
disc, and along each path of discs, it goes from the value of `Z₀` on the boundary circle, which is
`dim X`, to its value on the empty 1-manifold.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.54
See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: Definition 4.2.6, where X comes with the theory Z₀ that it determines (pp. 92, 95), which holds dim X = Z₀(S¹) and its rotations; equivariant 2-morphisms are families over BSO(2), as in Remark 3.1.9 and on p.92; E is any model of the bundle of BSO(2); q carries Z₀(∅) to 1. -/
def calabiYauSpace [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (_hE : IsOrientationBundle 2 E) (hC : IsSymmetricMonoidalComplete C) :
    (calabiYauData E C).Subcomplex where
  obj Δ := {s | (∀ j, (boundaryValues E C j).app Δ s.1 = (cellEnds C _ j).app Δ s.2) ∧
    ∀ i : ⦋0⦌ ⟶ Δ.unop,
      let Z₀ := ((calabiYauData E C).map i.op s).1
      let η := ((calabiYauData E C).map i.op s).2
      (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)),
        CobordismLow.IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1
          ((liftedEvalOrientedPoint E C p b).app _ Z₀)) ∧ IsCounitOnDiscs hC Z₀ η}
  map {Δ Δ'} f s hs := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have h := congrArg ((arrowFamilies C _).map f) (hs.1 j)
      rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
    · have h := hs.2 (i ≫ f.unop)
      rwa [op_comp, Functor.map_comp] at h

end Counit

end

end StandardForms.AnySize
