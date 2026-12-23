import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.Lemmas.Links2.OrdinalSumReversal

/-!
# The opposite of a slice

The opposite of a join of simplicial sets is the join of the opposites in the other order.  So the
opposite of the slice under a diagram is the slice over the opposite diagram.

## Main definitions

* `Published2.InfinityCat.sliceUnderOpIso`: the isomorphism `(C_{p/})ᵒᵖ ≅ (Cᵒᵖ)_{/pᵒᵖ}`.
* `Published2.InfinityCat.sliceUnderVertexOpIso`: the isomorphism `(C_{x/})ᵒᵖ ≅ (Cᵒᵖ)_{/x}`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AugmentedSimplexCategory SSet
open Published2.OrdinalSum

namespace Published2.InfinityCat

variable {L L' C : SSet.{u}} {p : L ⟶ C} {q : L' ⟶ C.op}

/-- **The opposite of a slice** is a slice of the opposite: `(C_{p/})ᵒᵖ ≅ (Cᵒᵖ)_{/q}` for a diagram
`p : L ⟶ C` and its opposite `q : L' ⟶ Cᵒᵖ`, where `e` identifies `L'` with `Lᵒᵖ`.  A simplex of the
slice under `p` is a map `L ⋆ Δ[n] ⟶ C` that is `p` on `L`; read backwards it is a map
`Δ[n] ⋆ L' ⟶ Cᵒᵖ` that is `q` on `L'`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.119.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Remark
2.4.13(i); Lurie, Higher Topos Theory, arXiv:math/0608040, 1.2.9; Lurie, Kerodon, Remark 5.5.2.4 -/
noncomputable def sliceUnderOpIso (e : L' ≅ L.op) (h : e.hom ≫ opFunctor.map p = q) :
    (sliceUnder p).op ≅ sliceOver q :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun s := ⟨{
        app b := ↾fun σ ↦ reverse C b.unop (inclusion.obj n.unop)
          ((opObjEquiv s).1.app b (ofOp e b σ))
        naturality b c f := by
          refine ConcreteCategory.hom_ext _ _ fun σ ↦
            Eq.trans ?_ (map_whiskerLeft_reverse C f.unop _ _).symm
          refine congrArg (reverse C c.unop (inclusion.obj n.unop)) ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (opObjEquiv s).1 (revHom f.unop).op _)
          exact congrArg _ (ofOp_map e f σ) }, fun b σ ↦ (map_inr_reverse C _).trans
        ((congrArg (augOp C b.unop) ((opObjEquiv s).2 b _)).trans (augOp_ofOp e h b σ))⟩
      invFun t := opObjEquiv.symm ⟨{
        app b := ↾fun σ ↦ (reverse C b.unop (inclusion.obj n.unop)).symm
          (t.1.app b ((ofOp e b).symm σ))
        naturality b c f := by
          refine ConcreteCategory.hom_ext _ _ fun σ ↦
            Eq.trans ?_ (map_whiskerLeft_reverse_symm C f.unop _ _).symm
          refine congrArg (reverse C c.unop (inclusion.obj n.unop)).symm ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply t.1 (revHom f.unop).op _)
          exact congrArg _ (ofOp_symm_map e f σ) }, fun b σ ↦ by
        refine (augOp C b.unop).injective ((augOp_map_inl_reverse_symm C _).trans
          ((t.2 b _).trans ((augOp_ofOp e h b _).symm.trans ?_)))
        exact congrArg (fun σ ↦ augOp C b.unop ((trivAugmentationPresheafMap p).app b σ))
          (Equiv.apply_symm_apply _ _)⟩
      left_inv s := Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (Equiv.symm_apply_apply _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))))
      right_inv t := Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (Equiv.apply_symm_apply _ _).trans (congrArg _ (Equiv.symm_apply_apply _ _)))) })
    fun {_ _} θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (NatTrans.ext (funext fun b ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦
        (map_whiskerRight_reverse C b.unop (inclusion.map θ.unop) _).symm))

/-- **The opposite of the slice under an object** `x` of `C` is the slice over `x` in the opposite:
`(C_{x/})ᵒᵖ ≅ (Cᵒᵖ)_{/x}`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.119.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Remark
2.4.13(i); Lurie, Higher Topos Theory, arXiv:math/0608040, 1.2.9; Lurie, Kerodon, Remark 5.5.2.4
See more: lurie-htt p.61 -/
noncomputable def sliceUnderVertexOpIso (x : C _⦋0⦌) :
    (sliceUnderVertex x).op ≅ sliceOverVertex (opObjEquiv.symm x : C.op _⦋0⦌) :=
  sliceUnderOpIso (stdSimplex.isTerminalObj₀.uniqueUpToIso
    (stdSimplex.isTerminalObj₀.isTerminalObj opEquivalence.{u}.functor _)) <| by
    ext n s
    exact congrArg (fun f : n.unop ⟶ ⦋0⦌ ↦ opObjEquiv.symm (C.map f.op x)) (Subsingleton.elim _ _)

end Published2.InfinityCat
