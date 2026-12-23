/-
Based weak Hausdorff k-spaces are closed symmetric monoidal under the smash product.
-/
import Canon.Topology.Category.CompactlyGenerated.SmashWH
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The based mapping space as internal hom

The pointed exponential law makes the based mapping space `F_*(A, -)` right adjoint to `A ∧ -`
on based k-spaces.  The mapping space into a weak Hausdorff space is weak Hausdorff, so the
adjunction restricts to the category `TObj` of based weak Hausdorff k-spaces.

## Main statements

* `KTopStar.pointedExpLaw`: the exponential law for based k-spaces.
* `KTopStar.wh_of_jointly_injective`: a k-space which maps injectively, jointly, into weak
  Hausdorff k-spaces is weak Hausdorff.
* `KTopStar.isWH_fStar`: `F_*(A, C)` is weak Hausdorff when `C` is.
-/

universe u

open CategoryTheory MonoidalCategory KTop Topology

noncomputable section

namespace KTopStar

/-- The pointed exponential law holds in based k-spaces: currying a based map out of a smash
product gives a continuous map into the based mapping space, and uncurrying is continuous. -/
theorem pointedExpLaw : PointedExpLaw.{u} := by
  refine ⟨fun {A B C} φ => ?_, fun {A B C} ψ => ?_⟩
  ·
    have hc := (curryK (A := A.right) (B := B.right) (smashQuot A B ≫ φ.right)).hom.hom.continuous
    have hs : Continuous fun b : B.right =>
        (⟨ap (curryK (A := A.right) (B := B.right) (smashQuot A B ≫ φ.right)) b,
          (congrArg (ap φ.right) (smk_base_left b)).trans (ap_base φ)⟩ :
          {v : Map A.right C.right // fn v (base A) = base C}) :=
      hc.subtype_mk _
    exact continuous_toK_comp _ hs
  ·
    have hv : Continuous fun v : FStarK A C => (fromK v).1 :=
      continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv
    let ψ' : B.right ⟶ Map A.right C.right := ψ.right ≫ KTop.mk _ hv
    exact continuous_quot_lift _ (uncurryK (A := A.right) ψ').hom.hom.continuous

/-- A k-space with a family of maps into weak Hausdorff k-spaces that separates its points is
weak Hausdorff. -/
theorem wh_of_jointly_injective {X : KTop.{u}} {ι : Sort*} {C : ι → KTop.{u}}
    (hC : ∀ i, WeakHausdorffSpace.{u} (C i)) (f : ∀ i, X ⟶ C i)
    (hf : ∀ x y, (∀ i, ap (f i) x = ap (f i) y) → x = y) : WeakHausdorffSpace.{u} X := by
  refine wh_of_isClosed_diag X ?_
  have e : diag X = ⋂ i, {z : Pr X X | ap (f i) (fromP z).1 = ap (f i) (fromP z).2} :=
    Set.ext fun z => ⟨fun h => Set.mem_iInter.2 fun i => congrArg (ap (f i)) h,
      fun h => hf _ _ fun i => Set.mem_iInter.1 h i⟩
  rw [e]
  refine isClosed_iInter fun i => ?_
  have : WeakHausdorffSpace.{u} (C i) := hC i
  exact (isClosed_diag_of_wh (C i)).preimage
    (plift (pfst X X ≫ f i) (psnd X X ≫ f i)).hom.hom.continuous

/-- The evaluation of a map of k-spaces at a point is continuous in the map. -/
theorem continuous_fn_apply {A C : KTop.{u}} (a : A) : Continuous fun v : Map A C => fn v a :=
  (plift (mk (fun _ => a) continuous_const) (𝟙 (Map A C)) ≫
    uncurryK (𝟙 (Map A C))).hom.hom.continuous

/-- The based mapping space into a weak Hausdorff space is weak Hausdorff. -/
theorem isWH_fStar (A : Obj.{u}) {C : Obj.{u}} (hC : IsWH C) : IsWH (FStar A C) :=
  wh_of_jointly_injective (X := FStarK A C) (fun _ => hC)
    (fun a => mk (fun v => fn (fromK v).1 a) ((continuous_fn_apply a).comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)))
    fun _ _ h => (WithGeneratedByTopology.equiv (X := KTest.{u})).injective
      (Subtype.ext (map_ext h))

attribute [local instance] instMonoidal

/-- Based k-spaces are monoidal closed: the based mapping space is the internal hom. -/
@[instance_reducible] def monoidalClosed : MonoidalClosed Obj.{u} where
  closed A :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft A) (G_obj := FStar A)
        (pHomEquiv pointedExpLaw A) fun _ _ _ f φ => pHomEquiv_naturality pointedExpLaw f φ
      adj := Adjunction.adjunctionOfEquivRight (F := tensorLeft A) (G_obj := FStar A)
        (pHomEquiv pointedExpLaw A) fun _ _ _ f φ => pHomEquiv_naturality pointedExpLaw f φ }

attribute [local instance] monoidalClosed

instance isMonoidalClosed_isWH : IsWH.{u}.IsMonoidalClosed where
  prop_ihom A _ _ hC := isWH_fStar A hC

end KTopStar
