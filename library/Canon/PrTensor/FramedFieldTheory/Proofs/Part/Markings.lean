/-
The coverings given by functors on simplices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Covering
import Mathlib.CategoryTheory.Elements

/-!
# Markings of simplices

For a diagram `Z` of simplicial sets and a functor `F` on all their simplices, a marked simplex is
a simplex with an element of `F` at it. When `F` turns operators into bijections the marked
simplices form, naturally in the diagram, a covering of `Z`.

## Main definitions and results

* `BraidedDualizability.FramedPart.markings`, `markingsProj`, `isCovering_markingsProj`.
* `existsUnique_markings`: families of maps jointly bijective on markings.
-/

universe u v w

open CategoryTheory Opposite Simplicial HigherCat

namespace BraidedDualizability.FramedPart

variable {J : Type w} [Category.{v} J] (Z : J ⥤ SSet.{u})

/-- The simplices of a diagram of simplicial sets. -/
abbrev simplices : J × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.uncurry.obj Z

variable (F : (simplices Z).Elements ⥤ Type u)

/-- The markings of a simplex. -/
abbrev Marks (x : J × SimplexCategoryᵒᵖ) (z : (simplices Z).obj x) : Type u :=
  F.obj ⟨x, z⟩

variable {Z}

/-- A marking moved along a map. -/
def moveMark {x y : J × SimplexCategoryᵒᵖ} (φ : x ⟶ y) {z : (simplices Z).obj x}
    {z' : (simplices Z).obj y} (h : (simplices Z).map φ z = z') :
    Marks Z F x z → Marks Z F y z' :=
  F.map (CategoryOfElements.homMk ⟨x, z⟩ ⟨y, z'⟩ φ h)

/-- A marking moved along one map to two equal simplices is the same marked simplex. -/
theorem sigma_moveMark {x y : J × SimplexCategoryᵒᵖ} {φ φ' : x ⟶ y} (e : φ = φ')
    {z : (simplices Z).obj x} {a b : (simplices Z).obj y} (ha : (simplices Z).map φ z = a)
    (hb : (simplices Z).map φ' z = b) (u : Marks Z F x z) :
    (⟨a, moveMark F φ ha u⟩ : Σ z', Marks Z F y z') = ⟨b, moveMark F φ' hb u⟩ := by
  subst e ha hb
  rfl

/-- Markings moved along two maps in turn are moved along the composite. -/
theorem moveMark_comp {x y y' : J × SimplexCategoryᵒᵖ} (φ : x ⟶ y) (ψ : y ⟶ y')
    {z : (simplices Z).obj x} {a : (simplices Z).obj y} {b : (simplices Z).obj y'}
    (ha : (simplices Z).map φ z = a) (hb : (simplices Z).map ψ a = b) (u : Marks Z F x z) :
    moveMark F ψ hb (moveMark F φ ha u) =
      moveMark F (φ ≫ ψ) (by rw [Functor.map_comp_apply, ha, hb]) u :=
  (Functor.map_comp_apply F _ _ u).symm

/-- The marked simplices, in all dimensions at once. -/
def markedSimplices : J × SimplexCategoryᵒᵖ ⥤ Type u where
  obj x := Σ z : (simplices Z).obj x, Marks Z F x z
  map φ := ↾fun p ↦ ⟨(simplices Z).map φ p.1, moveMark F φ rfl p.2⟩
  map_id x := ConcreteCategory.hom_ext _ _ fun ⟨z, u⟩ ↦ by
    refine (sigma_moveMark F rfl rfl (Functor.map_id_apply (simplices Z) x z) u).trans ?_
    exact congrArg (Sigma.mk z) (Functor.map_id_apply F _ u)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun ⟨z, u⟩ ↦ by
    refine (sigma_moveMark F rfl rfl (Functor.map_comp_apply (simplices Z) φ ψ z) u).trans ?_
    exact congrArg (Sigma.mk _) (moveMark_comp F φ ψ rfl rfl u).symm

/-- The simplicial sets of marked simplices. -/
def markings : J ⥤ SSet.{u} :=
  Functor.curry.obj (markedSimplices F)

/-- The map forgetting markings. -/
def markingsProj : markings F ⟶ Z :=
  Functor.curry.map
    ({ app := fun _ ↦ ↾fun p ↦ p.1
       naturality := fun _ _ _ ↦ rfl } : markedSimplices F ⟶ simplices Z) ≫
    (Functor.currying.unitIso.app Z).inv

/-- Operators carry markings bijectively. -/
def IsTransported : Prop :=
  ∀ (j : J) ⦃d d' : SimplexCategoryᵒᵖ⦄ (θ : d ⟶ d') (z : (simplices Z).obj (j, d)),
    Function.Bijective (moveMark F (Prod.mkHom (𝟙 j) θ) (z := z) rfl)

variable {F}

/-- Transported markings form a covering. -/
theorem isCovering_markingsProj (hF : IsTransported F) (j : J) :
    IsCovering ((markingsProj F).app j) := by
  intro d d' θ z ⟨z', u'⟩ hx
  have hz : (simplices Z).map (Prod.mkHom (𝟙 j) θ) z = z' := by
    refine Eq.trans ?_ (show z' = (Z.obj j).map θ z from hx).symm
    exact congrArg (fun t ↦ (Z.obj j).map θ t)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id j) d) z)
  subst hz
  obtain ⟨u, hu⟩ := (hF j θ z).2 u'
  refine ⟨⟨z, u⟩, ⟨rfl, ?_⟩, fun ⟨w, t⟩ ⟨ht, ht'⟩ ↦ ?_⟩
  · exact congrArg (Sigma.mk _) hu
  · obtain rfl : w = z := ht
    exact congrArg (Sigma.mk w)
      ((hF j θ w).1 ((eq_of_heq (Sigma.mk.inj_iff.1 ht').2).trans hu.symm))

/-- Maps out of `j` that are jointly bijective on the markings of vertices give unique marked
vertices with given marked images. -/
theorem existsUnique_markings {j : J} {ι : Type*} {tgt : ι → J} (f : ∀ i, j ⟶ tgt i)
    (hf : ∀ z : (simplices Z).obj (j, op ⦋0⦌), Function.Bijective fun u i ↦
      moveMark F (Prod.mkHom (f i) (𝟙 (op ⦋0⦌))) (z := z) rfl u)
    (z : (Z.obj j) _⦋0⦌) (x : ∀ i, ((markings F).obj (tgt i)) _⦋0⦌)
    (hx : ∀ i, ((markingsProj F).app (tgt i)).app _ (x i) = (Z.map (f i)).app _ z) :
    ∃! s, ((markingsProj F).app j).app _ s = z ∧ ∀ i, ((markings F).map (f i)).app _ s = x i := by
  have he : ∀ i, (x i).1 = (simplices Z).map (Prod.mkHom (f i) (𝟙 (op ⦋0⦌))) z := fun i ↦
    (show (x i).1 = (Z.map (f i)).app _ z from hx i).trans
      (ConcreteCategory.congr_hom ((Z.obj (tgt i)).map_id (op ⦋0⦌)) _).symm
  have hc : ∀ i, ∃ u, (⟨_, u⟩ : Σ z', Marks Z F (tgt i, op ⦋0⦌) z') = x i ∧
      ∀ u', (⟨(simplices Z).map (Prod.mkHom (f i) (𝟙 _)) z, u'⟩ : Σ z', Marks Z F _ z') = x i →
        u' = u := fun i ↦ by
    have h := he i
    generalize x i = p at h ⊢
    obtain ⟨a, u⟩ := p
    obtain rfl : a = _ := h
    exact ⟨u, rfl, fun u' h' ↦ eq_of_heq (Sigma.mk.inj_iff.1 h').2⟩
  choose u hu hu' using hc
  obtain ⟨v, hv⟩ := (hf z).2 u
  refine ⟨⟨z, v⟩, ⟨rfl, fun i ↦ (congrArg (Sigma.mk _) (congrFun hv i)).trans (hu i)⟩,
    fun ⟨w, t⟩ ⟨ht, ht'⟩ ↦ ?_⟩
  obtain rfl : w = z := ht
  exact congrArg (Sigma.mk w) ((hf w).1 (funext fun i ↦
    (hu' i _ (ht' i)).trans (congrFun hv i).symm))

end BraidedDualizability.FramedPart
