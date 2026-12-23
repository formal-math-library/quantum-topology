import Canon.CobordismProgram.HalfDualizable

/-!
# The full sub-(∞,2)-category on a family of objects

Let `X` be a 2-fold Segal space, in any universe, and `x` a family of its objects.  The full
sub-(∞,2)-category on the family has one object for each index, its label, and the 1-morphisms
and 2-morphisms of `X` between the objects with these labels.  Its space of objects has no loops,
so that adjunctions in it are adjunctions of `X` with fixed ends.  For two objects of a small
2-fold Segal space it is `CobordismProgram.twoObjects`.

## Main definitions

* `StandardForms.AnySize.onObjects X x`: the full sub-(∞,2)-category on a family of objects.
* `StandardForms.AnySize.onObjects.forget X x`: the map to the levels of `X` that forgets the
  labels.
* `StandardForms.AnySize.labelledArrow X x i j f`: an arrow between two objects of the family as
  a 1-morphism of the full sub-(∞,2)-category.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram (hom_truncIndex_ext levelRelabel)

namespace StandardForms.AnySize

noncomputable section

variable (X : NUpleSimplicialSpace.{w} 2)

/-- The structure map of a composite of morphisms of multi-indices. -/
theorem mapOp_comp {K K' K'' : Fin 2 → SimplexCategory} (f : K ⟶ K') (g : K' ⟶ K'') :
    X.map (f ≫ g).op = X.map g.op ≫ X.map f.op :=
  X.map_comp g.op f.op

/-- An object of the truncation as an object. -/
def ofTruncObj (x : ((truncation 1 1).obj X).Obj) : X.Obj :=
  (X.map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))).app (op ⦋0⦌) x

section Family

variable {ι : Type w}

/-- The objects of a family, as a map from the discrete diagram on its indices to the levels of `X`
with first index `0`. -/
def labelPoints (x : ι → X.Obj) :
    NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type w)).obj ι) ⟶
      ((splitFirst 1).obj X).obj (op ⦋0⦌) where
  app k :=
    { app := fun d => ↾fun i =>
        (X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (x i))
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun i => ?_
        exact Functor.map_comp_apply (X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop))))
          (SimplexCategory.const d.unop ⦋0⦌ 0).op θ _ }
  naturality k k' φ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun i => ?_)
    have h : toZero ((consFunctor 1).obj (⦋0⦌, k'.unop)) =
        (consFunctor 1).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor 1).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    let y := (X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (x i)
    let ψ := ((consFunctor 1).map ((𝟙 ⦋0⦌, φ.unop) :
        ((⦋0⦌, k'.unop) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, k.unop))).op
    show (X.obj (op ((consFunctor 1).obj (⦋0⦌, k'.unop)))).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, k'.unop))).op).app (op ⦋0⦌) (x i)) =
      (X.map ψ).app d ((X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op y)
    rw [h, op_comp, X.map_comp]
    exact (congrArg (fun t => (ConcreteCategory.hom t) y)
      ((X.map ψ).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)).symm

/-- The full sub-(∞,2)-category of `X` on a family `x` of objects, as a bisimplicial space: in the
bidegree `(a, b)` the homotopy fibre product of the vertex map `X_{a,b} ⟶ (X_{0,b})^{a+1}` with
the `(a+1)`-fold power of the set of indices.  A point is a point of `X_{a,b}` with an index for
each vertex and a path from that vertex to the object with this index.

See more: standard textbooks
Convention: the objects are the indices of the family, so that the 2-fold Segal space is not complete: two indices of equivalent or equal objects stay two objects; the paths are taken in the levels, which are Kan complexes for 2-fold Segal spaces, and for other levels the formula is a default. -/
def onObjects (x : ι → X.Obj) : SimplicialObject (SimplicialObject SSet.{w}) :=
  Functor.curry.obj (hoPullbackFunctor
      (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X)))
      (Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x)))) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- The bisimplicial space whose level at `(a, b)` is the level `(a, b)` of `X`. -/
abbrev pairLevels : SimplicialObject (SimplicialObject SSet.{w}) :=
  (splitFirst 1).obj X ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- The map that forgets the labels of the vertices and the paths to them. -/
def onObjects.forget (x : ι → X.Obj) : onObjects X x ⟶ pairLevels X :=
  Functor.whiskerRight
    (Functor.curry.map (hoPullbackFunctor.fst _ _) ≫ (Functor.currying.unitIso.app _).inv) _

/-- The objects of the truncation as the level `(0, 0)`, paired: the values at the two vertices
of an arrow. -/
def pairVertices :
    ((((truncation 1 1).obj X).curry.obj (op ⦋0⦌) :
          (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) ⊗
        ((truncation 1 1).obj X).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 0)) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) where
  app d := ↾fun q v => ![(X.map (levelRelabel ⦋0⦌).op).app d q.1,
    (X.map (levelRelabel ⦋0⦌).op).app d q.2] v
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_
    have h := fun z => congrArg (fun t => (ConcreteCategory.hom t) z)
      ((X.map (levelRelabel ⦋0⦌).op).naturality θ)
    revert v
    exact Fin.forall_fin_two.2 ⟨h q.1, h q.2⟩

/-- An arrow of the truncation from the object with index `i` to the one with index `j`, as a
1-morphism of the full sub-(∞,2)-category on the family: the same arrow with the same paths. -/
def labelledArrow (x : ι → ((truncation 1 1).obj X).Obj) (i j : ι)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((onObjects X fun p => ofTruncObj X (x p)) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (hoPullback.map (X.map (levelRelabel ⦋1⦌).op)
    ({ app := fun d => ↾fun _ v => ![i, j] v
       naturality := fun d d' θ => rfl } :
      (Δ[0] : SSet.{w}) ⟶ (vertexPower.obj (op ⦋1⦌)).obj
        ((SimplicialObject.const (Type w)).obj ι))
    (pairVertices X)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_)
      have h : ∀ u : Fin 2,
          levelRelabel ⦋0⦌ ≫ (appendZeroFunctor 1 1).map ((consFunctor 0).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ u, 𝟙 _) :
              ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
                (⦋1⦌, zeroIndex 0))) =
          (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ u, 𝟙 _) :
              ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
                (⦋1⦌, zeroIndex 1)) ≫ levelRelabel ⦋1⦌ := fun u =>
        funext (Fin.forall_fin_two.2
          ⟨(show 𝟙 (⦋0⦌ : SimplexCategory) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ u =
              SimplexCategory.const ⦋0⦌ ⦋1⦌ u ≫ 𝟙 ⦋1⦌ by simp),
            Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _⟩)
      have h' := fun u => congrArg (fun t => (ConcreteCategory.hom (t.app d)) z)
        (((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) (h u))).trans
          (mapOp_comp X _ _))
      revert v
      exact Fin.forall_fin_two.2 ⟨h' 0, h' 1⟩)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_)
      have h := fun p : ι => congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (x p))
        (((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) (hom_truncIndex_ext
          (levelRelabel ⦋0⦌ ≫ (appendZeroFunctor 1 1).map
            (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
          (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫
            fun j => SimplexCategory.const ⦋0⦌ _ 0)))).trans (mapOp_comp X _ _))
      have h' := fun p : ι => Eq.trans
        (congrArg (fun t => (ConcreteCategory.hom t)
            ((X.map ((appendZeroFunctor 1 1).map
              (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op).app (op ⦋0⦌) (x p)))
          ((X.map (levelRelabel ⦋0⦌).op).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op))
        (congrArg ((X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op) (h p))
      revert v
      exact Fin.forall_fin_two.2 ⟨h' i, h' j⟩)).app (op ⦋0⦌) f

end Family

end

end StandardForms.AnySize
