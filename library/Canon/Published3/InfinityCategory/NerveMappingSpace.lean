/-
The right mapping spaces of the coherent nerve of a simplicial category.
-/
import Canon.Lemmas.Links3.InfinityCat.NerveMappingSpace
import Canon.Published3.InfinityCategory.LastVertex

/-!
# The mapping spaces of a coherent nerve

An `n`-simplex of a right mapping space of the coherent nerve of a simplicial category `C` is a
simplicial functor to `C` that is constant on the first `n + 1` of `n + 2` objects.  It is given by
its values on the paths to the last object, which form a map from the twisted simplex to the
simplicial set of maps in `C`.

## Main definitions

* `Published3.coherentNerve.rightMappingSpaceIso`: the right mapping space of the coherent nerve
  consists of the maps from the twisted simplices to the simplicial set of maps.
* `Published3.coherentNerve.toRightMappingSpace`: the comparison map from the simplicial set of maps
  to the right mapping space.
-/

universe v u

namespace Published3.coherentNerve

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityFoundations PartialOrder
open Links Links.ConstantBase

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : SimplexCategory}
  {x y : (SimplicialNerve C) _⦋0⦌}

/-- The path from `0` to `n + 1` through the elements of a non-empty subset of `{0, …, n}`. -/
def pathThrough (n : SimplexCategory) : NonemptyFiniteChains (ULift.{v} (Fin (n.len + 1))) ⥤
    ((SimplicialThickening.mk ⟨0⟩ : SimplicialThickening (ULift.{v} (Fin (n.len + 2)))) ⟶
      SimplicialThickening.mk ⟨Fin.last (n.len + 1)⟩) where
  obj I :=
    { I := {⟨0⟩, ⟨Fin.last (n.len + 1)⟩} ∪ ULift.map Fin.castSucc '' I.finset
      left := .inl (.inl rfl)
      right := .inl (.inr rfl)
      left_le := fun i _ => Fin.zero_le i.down
      le_right := fun i _ => Fin.le_last i.down }
  map h := ⟨⟨⟨Set.union_subset_union_right _ (Set.image_mono (leOfHom h))⟩⟩⟩

/-- The map from the subdivision of `Δ[n]` to the simplicial set of maps that is given by an
`n`-simplex of the right mapping space: it takes the values of the simplicial functor on the chains
of paths through chains of subsets. -/
noncomputable def subdivisionMap (s : (rightMappingSpace x y).obj (op n)) :
    SimplexCategory.sd.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩) :=
  nerveMap (pathThrough n) ≫ (rightCone s).map ⟨⟨0⟩⟩ ⟨⟨Fin.last (n.len + 1)⟩⟩ ≫
    eqToHom (congrArg₂ sHom (obj_zero (rightCone_face s)) (obj_last (rightCone_last s)))

/-- The values of the simplicial functor of a simplex of the right mapping space. -/
theorem mk_subdivisionMap (s : (rightMappingSpace x y).obj (op n)) {d}
    (σ : (SimplexCategory.sd.{v}.obj n).obj d) :
    (⟨_, _, (subdivisionMap s).app d σ⟩ : Σ X Y : C, (sHom X Y).obj d) =
      value (rightCone s) (σ ⋙ pathThrough n) :=
  mk_eqToHom (obj_zero (rightCone_face s)) (obj_last (rightCone_last s)) _

private theorem isThrough {d} (σ : (SimplexCategory.sd.{v}.obj n).obj d) :
    IsThrough σ (σ ⋙ pathThrough n) :=
  fun _ _ => Iff.rfl

/-- The map `Q^n ⟶ Map(x, y)` that is given by an `n`-simplex of the right mapping space. -/
noncomputable def twistedMap (s : (rightMappingSpace x y).obj (op n)) :
    twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩) :=
  twistedSimplex.desc (subdivisionMap s) fun _ σ τ h => eq_of_mk_eq ((mk_subdivisionMap s σ).trans
    ((value_eq_of_agreeAbove s h (isThrough σ) (isThrough τ)).trans (mk_subdivisionMap s τ).symm))

/-- The isomorphism `Hom^R(x, y) ≅ Sing_Q Map(x, y)` for two vertices `x` and `y` of the coherent
nerve of a simplicial category `C`.  The `n`-simplices of `Sing_Q Map(x, y)` are the maps from `Q^n`
to the simplicial set of maps from `x` to `y` in `C`.

See more: lurie-htt p.96 -/
noncomputable def rightMappingSpaceIso (x y : (SimplicialNerve C) _⦋0⦌) : rightMappingSpace x y ≅
    (Presheaf.restrictedULiftYoneda.{u} twistedSimplex.{v}).obj
      (sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)) :=
  NatIso.ofComponents (fun _ => ((Equiv.ofBijective twistedMap (bijective_of_value isThrough
    fun s _ σ => mk_subdivisionMap s σ)).trans Equiv.ulift.symm).toIso) fun θ => by
      ext s
      refine ULift.ext _ _ (SSet.hom_ext fun d => ?_)
      ext ⟨σ⟩
      exact eq_of_mk_eq ((mk_subdivisionMap _ σ).trans ((value_map θ.unop s (isThrough σ)
        (isThrough _)).trans (mk_subdivisionMap s ((SimplexCategory.sd.map θ.unop).app d σ)).symm))

/-- The map `K ⟶ Sing_Q K` that sends a simplex `Δ[n] ⟶ K` to its composite with the last vertex map
`Q^n ⟶ Δ[n]`. -/
noncomputable def precompLastVertex (K : SSet.{v}) : SSet.uliftFunctor.{u, v}.obj K ⟶
    (Presheaf.restrictedULiftYoneda.{u} twistedSimplex.{v}).obj K where
  app n := ↾fun f => ⟨twistedSimplex.lastVertex.app n.unop ≫ SSet.yonedaEquiv.symm f.down⟩
  naturality n m θ := by
    ext f
    refine ULift.ext _ _ ?_
    refine (congrArg (twistedSimplex.lastVertex.app m.unop ≫ ·)
      (stdSimplex_map_comp_symm θ.unop f.down).symm).trans ?_
    exact (twistedSimplex.lastVertex.naturality_assoc θ.unop (SSet.yonedaEquiv.symm f.down)).symm

/-- The canonical map `Map(x, y) ⟶ Hom^R(x, y)` for two vertices `x` and `y` of the coherent nerve
of a simplicial category `C`.  Under the isomorphism `Hom^R(x, y) ≅ Sing_Q Map(x, y)` a simplex
`Δ[n] ⟶ Map(x, y)` goes to its composite with the last vertex map `Q^n ⟶ Δ[n]`.

See more: lurie-htt p.91 ; lurie-htt p.95 -/
noncomputable def toRightMappingSpace (x y : (SimplicialNerve C) _⦋0⦌) :
    SSet.uliftFunctor.{u, v}.obj (sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)) ⟶ rightMappingSpace x y :=
  precompLastVertex _ ≫ (rightMappingSpaceIso x y).inv

end Published3.coherentNerve
