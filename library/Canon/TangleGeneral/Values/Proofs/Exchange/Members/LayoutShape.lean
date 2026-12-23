import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ParameterPath
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.SolidShapes
import Canon.TangleGeneral.Values.Proofs.Exchange.Slice
import Canon.TangleGeneral.Values.Proofs.Classes

/-!
# Maps out of shapes of the plane by values of layouts

At an edge of the first direction a layout gives, along fixed maps into the vertices of the other
two directions, intervals over a configuration of the plane.  Admissible parts over the faces of a
set make these allowed models on its shape, and the map out of the shape at a parameter has the
values of the sheet there.  Maps of diagrams act on theories of models and on these maps.

## Main definitions

* `TangleGeneral.Values.ModelTheory.comp`: values followed by a map.
* `TangleGeneral.Values.MemberLayout.shapeGrid`: the intervals over a configuration.

## Main results

* `TangleGeneral.Values.MemberLayout.isShapeModel_of_isPiece`: admissible parts give a shape.
* `TangleGeneral.Values.MemberLayout.pairValue_memberMap`: **its values are those of the sheet.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open CobordismGeneral.Exchange
open CobordismGeneral.Values (consIndex)
open CobordismLow.DimensionTwo.DualPart (imageAt cellIndex)
open CobordismLow.Local (pairIndex)
open Canon (mapSpace)
open CobordismLow

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z Z' : Local.Diagram 3}

/-- **Values followed by a map.** -/
def ModelTheory.comp (τ : ModelTheory Z) (φ : Z ⟶ Z') : ModelTheory Z' where
  Allowed := τ.Allowed
  allowed_reindex := τ.allowed_reindex
  allowed_of_avoids := τ.allowed_of_avoids
  value h ha := τ.value h ha ≫ φ.app _
  value_map h ha θ := by
    rw [Category.assoc, ← φ.naturality, ← Category.assoc, τ.value_map]
  value_congr_along h ha h' ha' a b hlo hhi hq _ v := by
    rw [← Category.assoc, ← Category.assoc, τ.value_congr_along h ha h' ha' a b hlo hhi hq v]

/-- The entries of a level over an edge of the first direction are those of the plane. -/
theorem tripleVec_edge (a b : ℕ) :
    tripleVec ⦋1⦌ ⦋a⦌ ⦋b⦌ = (consIndex (.mk 1) 2).obj (cellIndex a b) :=
  Functor.congr_obj CobordismGeneral.Exchange.cellIndexFunctor_sectR_replace (⦋a⦌, ⦋b⦌)

/-- The level over an edge is read in the plane by changing the index. -/
theorem tripleSlice_hom_app (a b : ℕ) :
    ((tripleSlice Z).hom.app (op ⦋a⦌)).app (op ⦋b⦌) =
      Z.map (eqToHom (tripleVec_edge a b).symm).op := by
  simp only [tripleSlice, Functor.mapIso_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.curry, eqToIso.inv, NatIso.op_hom, Iso.symm_hom,
    NatTrans.op_app, eqToHom_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rfl

namespace MemberLayout

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A' G' B' : ℕ} in
/-- **Parts with the same intervals and functions at two parameters** have equal values. -/
theorem value_eq_of_agree {L : MemberLayout E A' G' B'} {A G B : ℕ} {L' : MemberLayout F A G B}
    {τ : ModelTheory Z} {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋A'⦌} {g : ⦋b⦌ ⟶ ⦋G'⦌} {k : ⦋e⦌ ⟶ ⦋B'⦌}
    {f' : ⦋a⦌ ⟶ ⦋A⦌} {g' : ⦋b⦌ ⟶ ⦋G⦌} {k' : ⦋e⦌ ⟶ ⦋B⦌} {p : E} {p' : F}
    (h : (L.toSheet τ p).IsPiece f g k) (h' : (L'.toSheet τ p').IsPiece f' g' k')
    (hlo : ∀ r y, (L.part f g k).lo r y p = (L'.part f' g' k').lo r y p')
    (hhi : ∀ r y, (L.part f g k).hi r y p = (L'.part f' g' k').hi r y p')
    (hh : ∀ z, L.height (z, p) = L'.height (z, p')) :
    (L.toSheet τ p).value h = (L'.toSheet τ p').value h' :=
  τ.value_congr_along h.isModel h.allowed h'.isModel h'.allowed
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ hlo r y) (fun r y _ ↦ hhi r y) (fun z _ ↦ hh z) fun _ : Fin 1 ↦ (0 : ℝ)

variable {A G B : ℕ} (L : MemberLayout E A G B) (f : ⦋1⦌ ⟶ ⦋A⦌) (χ₀ : ⦋3⦌ ⟶ ⦋G⦌)
  (χ₁ : ⦋2⦌ ⟶ ⦋B⦌)

/-- The plane of a configuration among the vertices of a layout. -/
def configurationIncl : (consIndex (.mk 1) 2).obj pairIndex ⟶ tripleVec ⦋A⦌ ⦋G⦌ ⦋B⦌ :=
  Fin.cases f (Fin.cases χ₀ (Fin.cases χ₁ finZeroElim))

/-- The intervals of a layout over a configuration. -/
abbrev shapeGrid : SolidGrid E ((consIndex (.mk 1) 2).obj pairIndex) :=
  L.grid.reindex (configurationIncl f χ₀ χ₁)

/-- The intervals over a face with given vertices are those of a part. -/
theorem shapeGrid_pairMap {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    (L.shapeGrid f χ₀ χ₁).reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop) =
      (L.part f (α ≫ χ₀) (β ≫ χ₁)).reindex (eqToHom (tripleVec_edge a b).symm) := by
  have heq : ∀ {x y : Fin 3 → SimplexCategory} (h : x = y) (r : Fin 3),
      (eqToHom h : x ⟶ y) r = eqToHom (congrFun h r) := fun {x y} h r ↦ by
    subst h
    rfl
  have hm : (consIndex (.mk 1) 2).map (pairMap α β).unop ≫ configurationIncl f χ₀ χ₁ =
      eqToHom (tripleVec_edge a b).symm ≫ tripleMap f (α ≫ χ₀) (β ≫ χ₁) := funext fun r ↦ by
    rw [Pi.comp_apply, Pi.comp_apply, heq]
    fin_cases r
    · exact rfl
    · exact (Category.id_comp (α ≫ χ₀)).symm
    · exact (Category.id_comp (β ≫ χ₁)).symm
  exact (show _ = L.grid.reindex _ from rfl).trans (congrArg L.grid.reindex hm)

variable {L f χ₀ χ₁} {τ : ModelTheory Z} (p : E) {s : Faces pairIndex}

/-- **Admissible parts over the faces** make a layout admissible over the shape. -/
theorem isShapeModel_of_isPiece
    (h : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), labelledFace (pairMap α β) ∈ s →
      L.IsPiece τ f (α ≫ χ₀) (β ≫ χ₁)) :
    IsShapeModel τ (consIndex (.mk 1) 2) s (L.shapeGrid f χ₀ χ₁) L.height := by
  intro J z hz
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (DimensionTwo.DualPart.cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), z = pairMap α β :=
    ⟨z.unop 0, z.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  rw [L.shapeGrid_pairMap]
  exact ⟨(h α β hz).isModel.reindex _, τ.allowed_reindex (h α β hz).allowed _⟩

/-- **The values on the faces are those of the sheet.** -/
theorem pairValue_memberMap
    (h : IsShapeModel τ (consIndex (.mk 1) 2) s (L.shapeGrid f χ₀ χ₁) L.height) {a b : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (hs : labelledFace (pairMap α β) ∈ s)
    (hp : (L.toSheet τ p).IsPiece f (α ≫ χ₀) (β ≫ χ₁)) :
    pairValue (mapSpace.ofHom (h.memberMap p)) α β hs =
      imageAt (tripleSlice Z).hom (SSet.yonedaEquiv ((L.toSheet τ p).value hp)) := by
  have hv : (τ.value (h _ hs).1 (h _ hs).2).app (op ⦋0⦌) (fun _ : Fin 1 ↦ p) =
      SSet.yonedaEquiv ((SSet.codiscSimplex fun _ : Fin 1 ↦ p) ≫
        τ.value (h _ hs).1 (h _ hs).2) := rfl
  refine hv.trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
  refine congrArg SSet.yonedaEquiv ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (tripleSlice_hom_app a b)).symm
  exact (ModelTheory.value_eq (L.shapeGrid_pairMap f χ₀ χ₁ α β) _ _ _ _).trans
    (τ.value_map hp.isModel hp.allowed _).symm

end MemberLayout

end TangleGeneral.Values
