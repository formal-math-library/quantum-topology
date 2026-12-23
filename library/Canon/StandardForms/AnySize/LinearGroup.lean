import Canon.Bordism.Higher.LinearAction
import Canon.Bordism.Higher.ShapeEvaluation
import Canon.CobordismLurie.AnyUniverse

/-!
# The general linear group and the shape of the structures, for targets of any size

The framed bordisms, the general linear group and the shape of the `(X, E)`-structures are small,
while the target of a field theory may lie in any universe `w`. This file lifts them to that
universe and gives there the action of the general linear group on the framed field theories and
the comparison map of its cobordism hypothesis, which restricts a field theory on bordisms with an
`(X, E)`-structure to the framed bordisms, along every structure of the shape.

## Main definitions

* `StandardForms.AnySize.liftedLinearAction n C`: the action of `GL(n, ℝ)` on the space of lifted
  framed theories.
* `StandardForms.AnySize.liftedShapePairing n E`: the pairing of the lifted framed bordisms with the
  lifted shape of the `(X, E)`-structures.
* `StandardForms.AnySize.liftedEvalShape n E C`: the comparison map out of the space of lifted
  `(X, E)`-theories.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherBord TangentialType CobordismLurie

namespace StandardForms.AnySize

/-- The action of the general linear group `GL(n, ℝ)` on the space of theories on the lifted
framed bordisms, with values in a `Γ`-object `C` of any universe: the lift of a simplex `g` of the
group sends a theory `Z` to `M ↦ Z (g⁻¹ • M)`, the group changing the framings of `M`. Along the
inclusion of the orthogonal group it is `CobordismLurie.liftedFramedAction`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
See more: freed-cobordism-hypothesis p.27
Convention: GL(n, ℝ) acts on the left through its lifted singular simplicial group on extended simplices, in place of O(n) (Freed, footnote 9); theories are functors out of the uncompleted lifted bordisms and form level zero of the functor space; C is any Γ-object. -/
noncomputable abbrev liftedLinearAction (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w}
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  symmMonoidalFun.modObj
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (op (zeroIndex n))

/-- The general linear group acts on the space of lifted framed theories. -/
noncomputable instance liftedLinearAction.instCore (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w}
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  liftedLinearAction n C

/-- The lift of a homomorphism of small simplicial groups by Mathlib's lifting functor is a
homomorphism of the lifted groups. -/
instance isMonHom_uliftFunctor_map {G H : SSet.{0}} [GrpObj G] [GrpObj H] (φ : G ⟶ H)
    [IsMonHom φ] :
    IsMonHom (M := liftSSet.{w} G) (N := liftSSet.{w} H) (SSet.uliftFunctor.{w, 0}.map φ) :=
  liftSSet.isMonHom_map φ

section Shape

variable (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The pairing of the lifted framed bordisms with the lifted left derived shape `LB∫ S` of the
presheaf `S` of `(X, E)`-structures into the lifted `(X, E)`-bordisms: a simplex of framed bordisms
and a simplex of the shape go to the same bordisms, over each parameter mapped to the base point of
the structure that the simplex gives to a point, with the framing followed by the isomorphism of
that structure. On the frames of `E` it is `CobordismLurie.liftedFrame`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
Convention: the structure of Remark 2.4.19 on a point, not the equivalence; extended to every framed bordism, parameter, simplex of the shape (a model of the frames, GP 4.1.29) to restrict functors. A structure on a trivial family over U is read at the origin and a chosen point of U; all choices are homotopic. -/
noncomputable def liftedShapePairing (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K ⊗
        liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X ⟶
      ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).obj K :=
  liftSSet.pairing (PBordFrGamma.shapePairing n E m K)

/-- The lifted pairing commutes with the simplicial structure maps. -/
theorem liftedShapePairing_map (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ)
    (g : K ⟶ K') :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).map g ▷ _ ≫ liftedShapePairing n E m K' =
      liftedShapePairing n E m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).map g := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f => f.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrGamma.shapePairing_map (E := E) m g))

/-- The lifted pairing commutes with the maps induced by pointed maps. -/
theorem liftedShapePairing_app (m m' : SegalGamma) (f : m ⟶ m')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).map f).app K ▷ _ ≫ liftedShapePairing n E m' K =
      liftedShapePairing n E m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f).app K := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f' => f'.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrGamma.shapePairing_app (E := E) f K))

/-- The lifted pairing does not change when the general linear group acts on both arguments. -/
theorem liftedShapePairing_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c)
    (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c)
    (z : (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X).obj c) :
    (liftedShapePairing n E m K).app c (smulApp _ _ g x, smulApp _ _ g z) =
      (liftedShapePairing n E m K).app c (x, z) :=
  congrArg ULift.up
    (PBordFrGamma.shapePairing_smulApp m K c (ULift.down g) (ULift.down x) (ULift.down z))

/-- The restriction of lifted theories along the structures of the lifted shape is equivariant. -/
theorem range_curry_liftedShapePairing_le (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    Subfunctor.range (MonoidalClosed.curry ((β_ _ _).hom ≫
      symmMonoidalFun.pair (liftedShapePairing n E) (liftedShapePairing_map n E)
        (liftedShapePairing_app n E) C)) ≤
      equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ))) _
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core := by
  rintro k _ ⟨T, rfl⟩ c b g z
  exact symmMonoidalFun.pair_smulApp
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (liftedShapePairing n E) (liftedShapePairing_map n E) (liftedShapePairing_app n E)
    (liftedShapePairing_smulApp n E) C c _ g z

variable {n} in
/-- The restriction of lifted theories along the structures of the lifted shape is natural in the
type of structure: restricting first along a map of bundles amounts to following the structures
with it. -/
theorem curry_liftedShapePairing_naturality {ξ η : TangentialType n} (φ : ξ ⟶ η)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun.precomp (A := liftGamma.{w} ((bordisms n).obj ξ))
        (A' := liftGamma.{w} ((bordisms n).obj η))
        (Functor.whiskerRight ((bordisms n).map φ) _) C).app _ ≫
        MonoidalClosed.curry ((β_ _ _).hom ≫ symmMonoidalFun.pair (liftedShapePairing n ξ.bundle.E)
          (liftedShapePairing_map n _) (liftedShapePairing_app n _) C) =
      MonoidalClosed.curry ((β_ _ _).hom ≫ symmMonoidalFun.pair (liftedShapePairing n η.bundle.E)
          (liftedShapePairing_map n _) (liftedShapePairing_app n _) C) ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map
          ((borelHomotopyColimit CartesianSpaceᵒᵖ _).map ((structures n).map φ)).hom)).app _ := by
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext z
  have h := NatTrans.naturality_apply
    ((symmMonoidalFun.precomp (A := liftGamma.{w} ((bordisms n).obj ξ))
      (A' := liftGamma.{w} ((bordisms n).obj η))
      (Functor.whiskerRight ((bordisms n).map φ) _) C).app (op (zeroIndex n))) b T
  have h' := symmMonoidalFun.pair_precomp (A' := liftGamma.{w} ((bordisms n).obj ξ))
    (A'' := liftGamma.{w} ((bordisms n).obj η)) (liftedShapePairing n ξ.bundle.E)
    (liftedShapePairing_map n _) (liftedShapePairing_app n _) (liftedShapePairing n η.bundle.E)
    (liftedShapePairing_map n _) (liftedShapePairing_app n _)
    (Functor.whiskerRight ((bordisms n).map φ) _)
    (SSet.uliftFunctor.{w, 0}.map
      ((borelHomotopyColimit CartesianSpaceᵒᵖ _).map ((structures n).map φ)).hom)
    (fun _ _ _ x r => congrArg ULift.up (StableStrTuple.postcomp_postcomp
      (isFibrewiseIso_shapeTotal r.down) (isFibrewiseIso φ _) x.down)) C
    ((symmMonoidalFun (liftGamma.{w} ((bordisms n).obj η)) C).core.map b T) z
  exact (congrArg (fun t => (symmMonoidalFun.pair (liftedShapePairing n ξ.bundle.E)
    (liftedShapePairing_map n _) (liftedShapePairing_app n _) C).app c (t, z)) h.symm).trans h'

/-- The comparison map of the cobordism hypothesis for the general linear group, for a target `C`
in any universe: from the space of theories on the lifted bordisms with an `(X, E)`-structure to
the space of maps, equivariant for the lifted general linear group, from the lifted left derived
shape `LB∫ S` of the presheaf `S` of `(X, E)`-structures to the space of lifted framed theories. It
is natural in the structures: it is the component at `(X, E)` of a natural transformation on the
category of spaces with a vector bundle of rank `n` and maps of bundles that are isomorphisms on the
fibres.

A simplex `z` of `LB∫ S` gives a family of structures on a point, as for
`HigherBord.PBordStrGamma.evalShape`, and a theory `T` goes to the map that sends the lift of `z`
to the framed theories `M ↦ T (M, z)`: over every parameter the framed bordism `M` is sent to the
point of `X` of the structure and its framing is followed by the isomorphism of the structure. A
simplex of theories gives the same formula parameter by parameter. On the frames of `E` this is
`CobordismLurie.liftedEvalFrames`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the map of Prop. 4.1.28, not the equivalence, made strict. C×_d: the framed theories (p.30), for Lurie's C~. Homotopy fixed points: equivariant maps, LB∫(S) being free; restrict to structured trivial families, read at chosen chain points (others: homotopic maps). C: any Γ-object, the rest lifted. -/
noncomputable def liftedEvalShape (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
      (equivariantHom
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
          (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X)
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet :=
  SSet.Subcomplex.lift
    (NatTrans.app
      (F := ({ obj ξ := (symmMonoidalFun (liftGamma.{w} ((bordisms n).obj ξ.unop)) C).core
               map φ := (symmMonoidalFun.precomp
                 (Functor.whiskerRight ((bordisms n).map φ.unop) _) C).app _ } :
        (TangentialType n)ᵒᵖ ⥤ SSet.{w}))
      (G := (structures n ⋙ borelHomotopyColimit CartesianSpaceᵒᵖ _ ⋙ Mod.forget _ ⋙
          SSet.uliftFunctor.{w, 0}).op ⋙
        (@MonoidalClosed.internalHom SSet.{w} _ _ FunctorToTypes.monoidalClosed).flip.obj
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core)
      { app ξ := (MonoidalClosed.curry ((β_ _ _).hom ≫
          symmMonoidalFun.pair (liftedShapePairing n ξ.unop.bundle.E)
            (liftedShapePairing_map n _) (liftedShapePairing_app n _) C) :)
        naturality _ _ φ := curry_liftedShapePairing_naturality φ.unop C } (op ⟨X, ⟨E⟩⟩))
    (range_curry_liftedShapePairing_le n E C)

end Shape

end StandardForms.AnySize
