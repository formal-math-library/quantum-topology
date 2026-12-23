import Canon.Export.Higher.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The fibres of a relative nerve

The nerve of `I` relative to a diagram `F : I ⥤ SSet` maps to the nerve of `I`. Its fibre over an
object `C` is the value `F C`.

## Main definitions

* `Published2.relativeNerveOfValue F C`: the map from the value `F C` to the relative nerve.
* `Published2.relativeNerveFibreIso F C`: the isomorphism of the fibre over `C` with `F C`.
-/

universe u

open CategoryTheory Simplicial Opposite Export Limits

namespace Published2

variable {I : Type u} [SmallCategory I]

/-- The map from the value `F C` of a diagram to the nerve of `I` relative to `F`, whose image is
the fibre over the object `C`. An `n`-simplex `x` of `F C` goes to the constant chain `C ⟶ ⋯ ⟶ C`,
with the restriction of `x` along `θ` in the place of every `θ : [k] ⟶ [n]`.

See more: lurie-htt p.214 -/
noncomputable def relativeNerveOfValue (F : I ⥤ SSet.{u}) (C : I) : F.obj C ⟶ relativeNerve F where
  app n := ↾fun x ↦
    { chain := (Functor.const _).obj C
      family := fun _ θ ↦ (F.obj C).map θ.op x
      compat := fun k l ψ θ ↦ by
        change (F.map (𝟙 C)).app (op l) _ = _
        rw [F.map_id]
        exact ConcreteCategory.congr_hom ((F.obj C).map_comp θ.op ψ.op) x }
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      exact (ConcreteCategory.congr_hom ((F.obj C).map_comp φ θ.op) x).symm

private theorem isPullback (F : I ⥤ SSet.{u}) (C : I) :
    IsPullback (relativeNerveOfValue F C) (SSet.stdSimplex.isTerminalObj₀.from (F.obj C))
      (relativeNerve.proj F) (SSet.yonedaEquiv.symm (nerveEquiv.symm C)) := by
  refine .of_forall_isPullback_app fun n ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro x y ⟨h, -⟩
    injection h with _ h
    simpa using congrFun (congrFun h n.unop) (𝟙 _)
  · rintro ⟨c, f, hf⟩ v h
    change c = (Functor.const _).obj C at h
    subst h
    refine ⟨f n.unop (𝟙 _), RelativeNerveSimplex.ext ?_ ?_, ?_⟩
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      refine (hf n.unop k θ (𝟙 _)).symm.trans ?_
      change (F.map (𝟙 C)).app (op k) _ = _
      rw [F.map_id]
      exact eq_of_heq (congr_arg_heq (f k) (Category.comp_id θ))
    · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- The isomorphism of the fibre of the relative nerve `N_F(I) ⟶ N(I)` over an object `C` of `I`
with the value `F C`.

See more: lurie-htt p.214
Convention: the fibre is the pullback along the vertex `C`. -/
noncomputable def relativeNerveFibreIso (F : I ⥤ SSet.{u}) (C : I) :
    pullback (relativeNerve.proj F) (SSet.yonedaEquiv.symm (nerveEquiv.symm C)) ≅ F.obj C :=
  (isPullback F C).isoPullback.symm

end Published2
