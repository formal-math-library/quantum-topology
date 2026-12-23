import Canon.Published3.HigherCat.ChangeOfObjects
import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# Tests for the change of objects

The objects of the change of objects of `A` along `g` are the points of `Q`.  When the levels of `A`
are sets, its arrows are the arrows of `A` with a point of `Q` over each end.

For two objects of a 2-uple simplicial space it is the full sub-(∞,2)-category on them, and for the
space of all objects the underlying 2-fold Segal space.
-/

namespace Published3

namespace ChangeOfObjectsSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable {n : ℕ} (A : NUpleSimplicialSpace.{u} (n + 1)) {Q : SSet.{u}} (g : Q ⟶ A.core)
  (a : SimplexCategory) (k : Fin n → SimplexCategory)

/-- The map sending a point of `A_{a, k}` to its `a + 1` vertices in the first direction. -/
noncomputable abbrev vertices : A.obj (op ((consFunctor n).obj (a, k))) ⟶
    (vertexPower.obj (op a)).obj (A.obj (op ((consFunctor n).obj (⦋0⦌, k)))) :=
  (((vertexMaps n).app A.curry).app (op a)).app (op k)

/-- The map sending a family of points of `Q` to the degenerate images of its members. -/
noncomputable abbrev images : (vertexPower.obj (op a)).obj Q ⟶
    (vertexPower.obj (op a)).obj (A.obj (op ((consFunctor n).obj (⦋0⦌, k)))) :=
  (vertexPower.obj (op a)).map (g ≫ A.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op)

/-- A point of the change of objects is a point of `A_{a, k}` with a point of `Q` for each vertex in
the first direction and paths from the vertices to the images of these points. -/
theorem changeOfObjects_obj : (changeOfObjects A g).obj (op ((consFunctor n).obj (a, k))) =
    hoPullback (vertices A a k) (images A g a k) :=
  rfl

/-- The objects of the change of objects are the points of `Q`. -/
theorem isWeakEquivalence_objects :
    IsWeakEquivalence (hoPullback.snd (vertices A ⦋0⦌ k) (images A g ⦋0⦌ k) ≫
      vertexPower.π (op ⦋0⦌) Q 0) := by
  have : IsIso (vertices A ⦋0⦌ k) := isIso_vertexMaps_app_app_zero A.curry (op k)
  have : IsIso (vertexPower.π (op ⦋0⦌) Q 0) := isIso_vertexPower_π_zero Q
  exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp (isWeakEquivalence_of_isIso _)

section Discrete

variable (V : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u) {S : Type u}
  (γ : S → V.obj (op (zeroIndex (n + 1))))

/-- When the levels of `A` are sets, a point of the change of objects at `(a, k)` is an element of
the level of `A` with elements of `Q` whose images are its vertices. -/
theorem nonempty_point_equiv :
    Nonempty (((changeOfObjects (V ⋙ discrete) (discrete.map (↾γ))).obj
        (op ((consFunctor n).obj (a, k)))) _⦋0⦌ ≃
      {p : V.obj (op ((consFunctor n).obj (a, k))) × (Fin (a.len + 1) → S) //
        ∀ v, V.map ((consFunctor n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v) (𝟙 k))).op p.1 =
          V.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op (γ (p.2 v))}) := by
  let f := vertices (V ⋙ discrete) a k
  let g := images (V ⋙ discrete) (discrete.map (↾γ)) a k
  have hZ : HasConstantPaths ((vertexPower.obj (op a)).obj
      ((V ⋙ discrete).obj (op ((consFunctor n).obj (⦋0⦌, k))))) :=
    hasConstantPaths_vertexPower_obj (hasConstantPaths_discrete _) _
  refine ⟨Equiv.ofBijective (fun p => ⟨((hoPullback.fst f g).app (op ⦋0⦌) p,
    (hoPullback.snd f g).app (op ⦋0⦌) p), ?_⟩) ⟨fun p q h => ?_, ?_⟩⟩
  · exact fun v => congrFun (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) p)
      (hZ.hoPullback_condition f g)) v
  · exact hoPullback.vertex_ext_of_hasConstantPaths (f := f) (g := g) hZ
      (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.1.2) h)
  · rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨p, hx, hy⟩ := hoPullback.exists_app_fst_eq_and_app_snd_eq f g x y (funext h)
    exact ⟨p, Subtype.ext (Prod.ext hx hy)⟩

/-- Replacing the object of the point by two objects gives four arrows, one for each pair of
objects. -/
theorem nonempty_arrow_equiv :
    Nonempty (((changeOfObjects (n := 0) ((Functor.const _).obj PUnit.{1} ⋙ discrete)
      (discrete.map (↾fun _ : Fin 2 => PUnit.unit))).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌ ≃ (Fin 2 → Fin 2)) := by
  obtain ⟨e⟩ := nonempty_point_equiv (n := 0) ⦋1⦌ (zeroIndex 0) ((Functor.const _).obj PUnit.{1})
    fun _ : Fin 2 => PUnit.unit
  exact ⟨e.trans
    ⟨fun p => p.1.2, fun s => ⟨(PUnit.unit, s), fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩

end Discrete

/-- For two objects, the change of objects along them is the full sub-(∞,2)-category on the two. -/
theorem twoObjects_obj_obj (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj)
    (a b : SimplexCategory) : ((CobordismProgram.twoObjects X x).obj (op a)).obj (op b) =
      (changeOfObjects X (discreteVertexMap (X := X.core) x)).obj
        (op ((consFunctor 1).obj (a, fun _ => b))) := by
  have h : CobordismProgram.labelPoints X x =
      degenerateImages X (discreteVertexMap (X := X.core) x) :=
    NatTrans.ext (funext fun k => NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun i => (NatTrans.naturality_apply
        (X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op)
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (x i)).symm))
  show hoPullback _ (((vertexPowers 1).map (CobordismProgram.labelPoints X x)).app _ |>.app _) = _
  rw [h]
  rfl

/-- The lowest level of a 2-uple simplicial space, with its index split, as its space of objects. -/
abbrev toCore (X : NUpleSimplicialSpace.{u} 2) :
    X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) ⟶ X.core :=
  X.map (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
    zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1)))

/-- Along the space of all objects, the change of objects of a 2-uple simplicial space is its
underlying 2-fold Segal space. -/
theorem underlyingSegal_two_obj_obj (X : NUpleSimplicialSpace.{u} 2) (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory) :
    ((underlyingSegal 2).obj X).obj (op ((consFunctor 1).obj (a, k))) =
      (changeOfObjects X (toCore X)).obj (op ((consFunctor 1).obj (a, k))) := by
  have h : toCore X ≫ X.map (toZero ((consFunctor 1).obj (⦋0⦌, k))).op =
      (X.curry _⦋0⦌).map (toZero k).op := by
    refine (X.map_comp _ _).symm.trans (congrArg (fun f => X.map (Quiver.Hom.op f)) ?_)
    exact funext (Fin.forall_fin_two.2 ⟨Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
      Subsingleton.elim (α := k 0 ⟶ ⦋0⦌) _ _⟩)
  exact congrArg (fun f => hoPullback (vertices X a k) ((vertexPower.obj (op a)).map f)) h.symm

end ChangeOfObjectsSanity

end Published3
