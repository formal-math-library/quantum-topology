import Canon.Lemmas.FurtherNotions.LittleCubes.Comparison
import Canon.Published2.OperadicNerve.Underlying

/-!
# Tests for the simplicial set underlying an operadic nerve

* Values: on objects, on maps, and on chains of composable operations.
* The objects of the fibre over `⟨1⟩` are the colours; a sequence without members is none of them.
* Example: for the ∞-operad of little cubes the underlying simplicial set is the homotopy coherent
  nerve of the rectilinear embeddings of one cube in itself.
-/

namespace Published2.OperadicNerve.UnderlyingSanity

universe u v

open CategoryTheory Simplicial SimplicialCategory InfinityCat Opposite
open FurtherNotions FurtherNotions.SimplicialOperad

variable {O : SimplicialColoredOperad.{u, v}}

/-! ### Its values -/

/-- A colour goes to the sequence with this one member. -/
theorem underlyingIso_hom_app_obj {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (Underlying O)).obj d) (a : ULift.{v} (Fin (d.unop.len + 1))) :
    (((underlyingIso O).hom.app d T).1.obj ⟨a⟩ : Operators O) = ⟨1, fun _ => T.obj ⟨a⟩⟩ :=
  rfl

/-- An operation with one input goes to the map of sequences made of this operation. -/
theorem mul_underlyingIso_hom_app_map {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (Underlying O)).obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
    {d' : SimplexCategoryᵒᵖ} (s : (CoherentNerve.Chains a b).obj d') :
    (show atDim (singleObj (T.obj ⟨a⟩)) d' ⟶ atDim (singleObj (T.obj ⟨b⟩)) d' from
      (((underlyingIso O).hom.app d T).1.map ⟨a⟩ ⟨b⟩).app d' s).mul (0 : Fin 1) =
        (O.level d').relabel (fibreEquiv 0) ((T.map ⟨a⟩ ⟨b⟩).app d' s) :=
  rfl

/-- On chains of composable operations the isomorphism is the map of the ordinary nerves. -/
theorem ofNerve_comp_underlyingIso_hom :
    CoherentNerve.ofNerve (Underlying O) ≫ (underlyingIso O).hom ≫
        (underlying (operadicNerveProj O)).ι =
      nerveMap (CoherentNerve.underlying (single O)) ≫ CoherentNerve.ofNerve (Operators O) :=
  CoherentNerve.ofNerve_comp_mapOfEnriched _

/-! ### The objects of the fibre -/

/-- Every object of the fibre is the sequence of exactly one colour. -/
theorem existsUnique_colour (x : (underlying (operadicNerveProj O) : SSet.{max u v}) _⦋0⦌) :
    ∃! X : O.Color, (x.1.obj ⟨⟨0⟩⟩ : Operators O) = ⟨1, fun _ => X⟩ := by
  obtain ⟨T, rfl⟩ := ((isIso_iff_bijective
    ((underlyingIso O).hom.app (op ⦋0⦌))).1 inferInstance).2 x
  exact ⟨T.obj ⟨⟨0⟩⟩, rfl, fun X h => (congrFun (eq_of_heq (ColoredOperad.Tensor.mk.inj h).2)
    (0 : Fin 1)).symm⟩

/-- A sequence without members is no object of the fibre. -/
theorem notMem_underlying_of_len_eq_zero {x : (operadicNerve O) _⦋0⦌}
    (h : (x.obj ⟨⟨0⟩⟩ : Operators O).len = 0) :
    x ∉ (underlying (operadicNerveProj O)).obj (op ⦋0⦌) := fun hx => by
  obtain ⟨X, hX, -⟩ := existsUnique_colour ⟨x, hx⟩
  exact absurd (h.symm.trans (congrArg ColoredOperad.Tensor.len hX)) zero_ne_one

/-! ### The little cubes -/

/-- Example.  The simplicial set underlying the ∞-operad of little cubes is the homotopy coherent
nerve of the rectilinear embeddings of one cube in itself. -/
theorem nonempty_littleCubes (k : ℕ) :
    Nonempty (SimplicialNerve (Underlying (LittleCubes.operad k)) ≅
      (underlying (LittleCubesOperad.proj k) : SSet.{0})) := by
  refine ⟨underlyingIso _ ≪≫ NatIso.ofComponents (fun d => (Equiv.subtypeEquiv
    ((LittleCubes.nerveIso k).app d).toEquiv fun x => ?_).toIso) fun f => ?_⟩
  · exact iff_of_eq (congrArg (fun φ : _ ⟶ NFin.{0} =>
      φ.app d x ∈ (SSet.Subcomplex.ofSimplex (NFin.pt 1)).obj d)
        (LittleCubes.nerveIso_hom_comp_proj k).symm)
  · exact ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (NatTrans.naturality_apply (LittleCubes.nerveIso k).hom f x.1)

end Published2.OperadicNerve.UnderlyingSanity
