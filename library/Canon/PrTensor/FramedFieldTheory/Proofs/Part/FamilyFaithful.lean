/-
Marked edges with equal morphisms are the ends of marked paths.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFamilies
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathValues

/-!
# Marked families of edges up to paths

In a bisimplicial space with complete rows, two marked families of edges over the point with the
same edges to their vertices and the same morphism of pointed objects are the ends of a marked
family over the interval with constant edges to its vertices. This is the faithfulness of the
functor to pointed objects.

## Main results

* `BraidedDualizability.FFT.exists_markedPath_of_valueArrow_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

section HEq

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {a b c a' b' c' : MarkedBicat h}

/-- Images of equal pointings are equal. -/
theorem mapPointing_congr (F : MarkMap h h') {p : MarkedArr h a b} {q : MarkedArr h a c}
    {f : MarkedArr h b c} {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'}
    {f' : MarkedArr h b' c'} {π : Pointing p q f} {π' : Pointing p' q' f'} (ha : a = a')
    (hb : b = b') (hc : c = c') (hp : HEq p p') (hq : HEq q q') (hf : HEq f f')
    (hπ : HEq π π') : HEq (mapPointing F π) (mapPointing F π') := by
  subst ha hb hc
  cases hp; cases hq; cases hf; cases hπ
  rfl

/-- A pointing between equal data is a pointing. -/
theorem exists_pointing_heq {p : MarkedArr h a b} {q : MarkedArr h a c} {f : MarkedArr h b c}
    {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'} {f' : MarkedArr h b' c'} (ha : a = a')
    (hb : b = b') (hc : c = c') (hp : HEq p p') (hq : HEq q q') (hf : HEq f f')
    (π : Pointing p q f) : ∃ π' : Pointing p' q' f', HEq π' π := by
  subst ha hb hc
  cases hp; cases hq; cases hf
  exact ⟨π, HEq.rfl⟩

/-- Equal chains have equal points and 1-morphisms. -/
theorem chain_components_heq {n : ℕ} {C C' : ChainData h n} (e : C = C') :
    (∀ i, HEq (C.point i) (C'.point i)) ∧
      ∀ i j hij, HEq (C.arr i j hij) (C'.arr i j hij) := by
  subst e
  exact ⟨fun _ => HEq.rfl, fun _ _ _ => HEq.rfl⟩

/-- The pointings of a marking transported along an equality of chains. -/
theorem transportMarking_pointing {n : ℕ} {C C' : ChainData h n} (e : C = C') (y : C.Marking)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    HEq ((PointedChain.transportMarking e y).pointing i j hij) (y.pointing i j hij) := by
  subst e
  rfl

/-- The image along a map equal to a composite is the image of the image. -/
theorem heq_mapPointing_comp {W'' : SimplicialObject (SimplicialObject SSet.{u})} {S'' : Type u}
    {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h'' : IsMarked σ''} {F : MarkMap h h'}
    {G : MarkMap h' h''} {H : MarkMap h h''} (e : markMapComp F G = H) {p : MarkedArr h a b}
    {q : MarkedArr h a c} {f : MarkedArr h b c} (π : Pointing p q f) :
    HEq (mapPointing H π) (mapPointing G (mapPointing F π)) := by
  subst e
  exact heq_of_eq (mapPointing_markMapComp _ _ _)

/-- A map with a left inverse on marks returns pointings. -/
theorem heq_mapPointing_back {F : MarkMap h h'} {G : MarkMap h' h}
    (e : markMapComp F G = markMapId h) {p : MarkedArr h a b} {q : MarkedArr h a c}
    {f : MarkedArr h b c} (π : Pointing p q f) :
    HEq (mapPointing G (mapPointing F π)) π :=
  (heq_of_eq (mapPointing_markMapComp _ _ π).symm).trans (mapPointing_heq e π)

end HEq

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- Evaluation at the point followed by constant families is the map along the operator to the
point. -/
theorem markMapComp_eval_const (d : ℕ) (κ : ⦋d⦌ ⟶ ⦋0⦌) :
    markMapComp (evalMarkMap hY hc pointVertexZero) (constMarkMap hY hc d) =
      operatorMarkMap hY hc κ := by
  have h : powerEval Y pointVertexZero ≫ powerConst (Δ[d] : SSet.{u}) Y =
      SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map κ) := by
    rw [powerEval_comp_powerConst,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.map κ)
        (SSet.stdSimplex.isTerminalObj₀.from _)]
    simp [SimplexFamily.spaceMap, powerMap, powerRestrict]
  refine FamilyObj.markMap_ext ((Bridge.pinnedMap_comp _ _).trans (congrArg pinnedMap h))
    (funext fun x => ?_)
  exact congrArg (fun t => mapPoint t x) h

/-- An operator from the point followed by evaluation at it is evaluation at its image. -/
theorem markMapComp_operator_eval {d : ℕ} (κ : ⦋0⦌ ⟶ ⦋d⦌) :
    markMapComp (operatorMarkMap hY hc κ) (evalMarkMap hY hc pointVertexZero) =
      evalMarkMap hY hc ((SSet.stdSimplex.map κ).app (op ⦋0⦌) pointVertexZero) := by
  have h := (spaceMap_comp_powerEval (𝟙 Y) (SSet.stdSimplex.map κ) pointVertexZero).trans
    (Category.comp_id _)
  refine FamilyObj.markMap_ext ((Bridge.pinnedMap_comp _ _).trans (congrArg pinnedMap h))
    (funext fun x => ?_)
  exact congrArg (fun t => mapPoint t x) h

section Arrows

variable {a : MarkedBicat (isMarked_pinned hY hc)} {P Q P' Q' : PointedObj a}

/-- Equal arrows of pointed objects are the ends of a pointed path. -/
theorem exists_pointedPath_of_arrow_eq (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a))
    {g : MarkedArr (isMarked_pinned hY hc) P.obj Q.obj} {π : Pointing P.point Q.point g}
    {g' : MarkedArr (isMarked_pinned hY hc) P'.obj Q'.obj} {π₁ : Pointing P'.point Q'.point g'}
    (e : Arrow.mk (PointedObj.homMk g π) = Arrow.mk (PointedObj.homMk g' π₁)) :
    ∃ (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
      (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj P.obj) ((constMarkMap hY hc 1).obj Q.obj))
      (π' : Pointing ((constMarkMap hY hc 1).arr P.point) ((constMarkMap hY hc 1).arr Q.point) k),
      intervalVertex 0 ≫ R = SSet.const g.edge ∧ intervalVertex 1 ≫ R = SSet.const g'.edge ∧
        k.edge = pathPoint R ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π') π ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π') π₁ := by
  obtain rfl : P = P' := congrArg Comma.left e
  obtain rfl : Q = Q' := congrArg Comma.right e
  exact exists_pointedPath_of_homMk_eq hcomp (Arrow.mk_injective _ _ e)

/-- Two markings with equal values are the ends of a pointed path. -/
theorem exists_pointedPath_of_valueArrow_eq {W : SimplicialObject (SimplicialObject SSet.{u})}
    {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ}
    (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a)) (F : MarkMap h (isMarked_pinned hY hc))
    {C C' : ChainData h n} {y : C.Marking} {y' : C'.Marking} (ha : F.obj C.base = a)
    (ha' : F.obj C'.base = a) {i j : Fin (n + 1)} (hij : i ≤ j)
    (e : y.valueArrow F ha hij = y'.valueArrow F ha' hij) :
    ∃ (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
      (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj (F.obj (C.obj i)))
        ((constMarkMap hY hc 1).obj (F.obj (C.obj j))))
      (π' : Pointing ((constMarkMap hY hc 1).arr (F.arr (C.point i)))
        ((constMarkMap hY hc 1).arr (F.arr (C.point j))) k),
      intervalVertex 0 ≫ R = SSet.const (F.arr (C.arr i j hij)).edge ∧
        intervalVertex 1 ≫ R = SSet.const (F.arr (C'.arr i j hij)).edge ∧
        k.edge = pathPoint R ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π')
          (mapPointing F (y.pointing i j hij)) ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π')
          (mapPointing F (y'.pointing i j hij)) := by
  subst ha
  exact exists_pointedPath_of_arrow_eq hcomp (P' := mapPointedObj F ha' (C'.pointedObj i))
    (Q' := mapPointedObj F ha' (C'.pointedObj j))
    (P := mapPointedObj F rfl (C.pointedObj i)) (Q := mapPointedObj F rfl (C.pointedObj j)) e

end Arrows

variable {e : levelPoint Y 0}

/-- The value of the edge of a family over the point. -/
theorem mapPoint_powerEval_edge (A : SimplexFamily Y e Δ[0] 1) :
    mapPoint (pinnedMap (powerEval Y pointVertexZero))
        (edgeOf (pinned (powerSpace (Δ[0] : SSet.{u}) Y))
          (A.pointed (powerMarked hY hc 0)).simplex 0 1) =
      valuePoint A.simplex A.target A.path A.path_zero A.path_one :=
  (congrArg (mapPoint (pinnedMap (powerEval Y pointVertexZero))) (edgeOf_self _)).trans
    (mapPoint_powerEval_pinnedPowerPoint A.simplex A.target A.path A.path_zero A.path_one)

/-- The first end of the interval. -/
theorem map_δ_one_eq : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = intervalVertex.{u} 0 :=
  SSet.stdSimplex.δ_one_eq_const

/-- The second end of the interval. -/
theorem map_δ_zero_eq :
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = intervalVertex.{u} 1 :=
  SSet.stdSimplex.δ_zero_eq_const

/-- **A path of pinned edges with the marks of the values of a family is a family over the
interval with constant edges to its vertices.** -/
theorem exists_family_of_path (A₀ : SimplexFamily Y e Δ[0] 1)
    (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
    (hR₀ : intervalVertex 0 ≫ R =
      SSet.const (valuePoint A₀.simplex A₀.target A₀.path A₀.path_zero A₀.path_one)) :
    ∃ B : SimplexFamily Y e Δ[1] 1,
      (∀ v, B.edge v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.edge v ∧
        B.start v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.start v) ∧
      (∀ h : IsMarked (pinnedMark (powerSpace (Δ[1] : SSet.{u}) Y)),
        edgeOf (pinned (powerSpace (Δ[1] : SSet.{u}) Y)) (B.pointed h).simplex 0 1 =
          pathPoint R) ∧
      ∀ (i : Fin 2) (κ : ⦋0⦌ ⟶ ⦋1⦌), SSet.stdSimplex.map κ = intervalVertex.{u} i →
        ∀ A : SimplexFamily Y e Δ[0] 1, (∀ v, A₀.edge v = A.edge v) →
        (∀ v, A₀.start v = A.start v) → intervalVertex i ≫ R =
          SSet.const (valuePoint A.simplex A.target A.path A.path_zero A.path_one) →
        B.IsImage A (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _) := by
  let σ₀ : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.σ 0)
  have hm : ∀ v, pathMarks R v = SSet.yonedaEquiv (A₀.target v) := fun v => by
    have hstart' : R.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        valuePoint A₀.simplex A₀.target A₀.path A₀.path_zero A₀.path_one :=
      ((congrArg (R.app (op ⦋0⦌)) (SSet.yonedaEquiv_const _)).symm.trans
        (SSet.yonedaEquiv_comp _ _).symm).trans
          ((congrArg SSet.yonedaEquiv hR₀).trans (SSet.yonedaEquiv_const _))
    exact (congrArg (fun x => marksOf x v) hstart').trans
      ((valuePoint_components A₀.simplex A₀.target A₀.path A₀.path_zero A₀.path_one).2.1 v)
  have hq : ∀ v, (SSet.const (pathMarks R v) : Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌) = σ₀ ≫ A₀.target v :=
    fun v => (congrArg SSet.const (hm v)).trans ((SSet.comp_const σ₀ _).symm.trans
      (congrArg (σ₀ ≫ ·) (eq_const_yonedaEquiv (A₀.target v)).symm))
  let γ : ∀ _ : Fin 2, ((Δ[1] : SSet.{u}) ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)) := fun v =>
    R ≫ pinsApp (op ⦋1⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋1⦌) _ v)
  have hz : ∀ v, (R ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫ vertexMap Y v =
      γ v ≫ pathSpace.ev _ 0 := fun v => by
    simp only [γ, Category.assoc, pathSpace.map_ev, pinsApp_ev_zero_assoc]
    exact congrArg (fun t => R ≫ _ ≫ t) (vertexPower.lift_π
      (fun w => (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ w).op).app (op ⦋0⦌)) v).symm
  have hγ : ∀ v, (SSet.const (pathMarks R v) : Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌) =
      γ v ≫ pathSpace.ev _ 1 := fun v => by
    simp only [γ, Category.assoc, pathSpace.map_ev, pinsApp_ev_one_assoc]
    refine Eq.trans ?_ (congrArg (fun t => R ≫ marksApp _ _ ≫ t) (vertexPower.map_π _ _)).symm
    have := comp_marksApp_eq_const R (𝟙 _) v
    rw [Category.id_comp] at this
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((Category.assoc _ _ _).trans this)))).symm
    exact (congrArg SSet.const (pointsMap_app_zero _ _).symm).trans (SSet.const_comp _ _).symm
  let B : SimplexFamily Y e Δ[1] 1 :=
    { simplex := R ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)
      edge := fun v => σ₀ ≫ A₀.edge v
      path := γ
      start := fun v => σ₀ ≫ A₀.start v
      path_zero := hz
      path_one := fun v => (Category.assoc _ _ _).trans ((hq v).symm.trans (hγ v))
      start_zero := fun v => by rw [Category.assoc, Category.assoc, A₀.start_zero]
      start_one := fun v => by rw [Category.assoc, ← A₀.start_one, SSet.comp_const] }
  refine ⟨B, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun i κ hκ A hedge' hstart' hR => ?_⟩
  · refine (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).trans
      ((pinnedPowerPoint_congr (h₀ := B.path_zero) (h₁ := B.path_one) (h₀' := hz) (h₁' := hγ) rfl
        (funext fun v => ?_) rfl).trans (pathPoint_eq_pinnedPowerPoint R hz hγ).symm)
    exact ((Category.assoc _ _ _).trans (hq v).symm)
  have hc' := valuePoint_components A.simplex A.target A.path A.path_zero A.path_one
  have hid : ∀ {Z : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ Z),
      SSet.stdSimplex.map κ ≫ σ₀ ≫ f = f := fun f => by
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ σ₀) (𝟙 _),
      Category.id_comp]
  refine ⟨rfl, ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hκ]
    simp only [B, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
      reassoc_of% hR]
    exact hc'.1
  · simp only [B, NatTrans.id_app, Category.comp_id]
    exact (hid _).trans (hedge' v)
  · rw [hκ]
    simp only [B, γ, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id,
      reassoc_of% hR]
    exact hc'.2.2 v
  · simp only [B, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (hid _).trans (hstart' v)

/-- **A marking of a family over the interval restricts at an end to the marking with the value
of its pointing there.** -/
theorem mapMarking_eq_of_mapPointing_eval {B : SimplexFamily Y e Δ[1] 1}
    {A : SimplexFamily Y e Δ[0] 1} {i : Fin 2} {κ : ⦋0⦌ ⟶ ⦋1⦌}
    (hκ : SSet.stdSimplex.map κ = intervalVertex.{u} i)
    (hA : B.IsImage A (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _))
    (y : (FamilyObj.toChainObj (familyObj hY hc B)).data.Marking)
    (yA : (FamilyObj.toChainObj (familyObj hY hc A)).data.Marking)
    (hπ : HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i))
        (y.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))
      (mapPointing (evalMarkMap hY hc pointVertexZero)
        (yA.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))) :
    PointedChain.Hom.mapMarking (FamilyObj.toChain.map (X := familyObj hY hc B)
      (Y := familyObj hY hc A) ⟨𝟙 Y, _, 𝟙 _, hA⟩) y = yA := by
  let E := evalMarkMap hY hc pointVertexZero
  let F := (FamilyObj.toChain.map (X := familyObj hY hc B) (Y := familyObj hY hc A)
    ⟨𝟙 Y, _, 𝟙 _, hA⟩)
  let z := PointedChain.Hom.mapMarking F y
  let C := (FamilyObj.toChainObj (familyObj hY hc A)).data
  have himg : (FamilyObj.toChainObj (familyObj hY hc B)).data.image F.map F.index = C := F.image_eq
  have hz₂ : HEq (mapPointing E (z.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))
      (mapPointing E (mapPointing (operatorMarkMap hY hc κ)
        (y.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))) :=
    mapPointing_congr E (congrArg ChainData.base himg).symm
      (congrArg (fun C => ChainData.obj C (0 : Fin 2)) himg).symm
      (congrArg (fun C => ChainData.obj C (1 : Fin 2)) himg).symm
      ((chain_components_heq himg).1 (0 : Fin 2)).symm
      ((chain_components_heq himg).1 (1 : Fin 2)).symm
      ((chain_components_heq himg).2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)).symm
      (transportMarking_pointing F.image_eq _ 0 1 _)
  have hev : markMapComp (operatorMarkMap hY hc κ) E =
      evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i) := by
    refine (markMapComp_operator_eval κ).trans ?_
    rw [hκ]
    exact congrArg (evalMarkMap hY hc) (const_app_vertex _ _)
  have hz₃ : HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i))
        (y.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))
      (mapPointing E (mapPointing (operatorMarkMap hY hc κ)
        (y.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))) :=
    heq_mapPointing_comp hev _
  have hC₀ : markMapComp E (constMarkMap hY hc 0) = markMapId _ :=
    (markMapComp_eval_const 0 (𝟙 _)).trans (operatorMarkMap_id 0)
  have hback : ∀ {a b c : MarkedBicat (powerMarked hY hc 0)} {p : MarkedArr _ a b}
      {q : MarkedArr _ a c} {f : MarkedArr _ b c} (π : Pointing p q f),
      HEq (mapPointing (constMarkMap hY hc 0) (mapPointing E π)) π :=
    heq_mapPointing_back hC₀
  have key : z.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) =
      yA.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) :=
    eq_of_heq ((hback _).symm.trans ((heq_of_eq (congrArg (mapPointing (constMarkMap hY hc 0))
      (eq_of_heq (hz₂.trans (hz₃.symm.trans hπ))))).trans (hback _)))
  refine ChainData.Marking.ext (funext fun i' => funext fun j' => funext fun hij' => ?_)
  have ends : ∀ {p q : Fin 2}, p ≤ q → p ≠ q → p = 0 ∧ q = 1 := by decide
  by_cases hij : i' = j'
  · subst hij
    exact (z.pointing_unit i').trans (yA.pointing_unit i').symm
  · obtain ⟨rfl, rfl⟩ := ends hij' hij
    exact key

/-- **A pointing over a path is a marking of the family of the path.** -/
theorem exists_marking_of_pointedPath {A₀ : SimplexFamily Y e Δ[0] 1}
    {B : SimplexFamily Y e Δ[1] 1}
    (hB : ∀ v, B.edge v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.edge v ∧
      B.start v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.start v)
    (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
      ((constMarkMap hY hc 1).obj ((evalMarkMap hY hc pointVertexZero).obj
        ((FamilyObj.toChainObj (familyObj hY hc A₀)).data.obj (0 : Fin 2))))
      ((constMarkMap hY hc 1).obj ((evalMarkMap hY hc pointVertexZero).obj
        ((FamilyObj.toChainObj (familyObj hY hc A₀)).data.obj (1 : Fin 2)))))
    (hk : ((FamilyObj.toChainObj (familyObj hY hc B)).data.arr (0 : Fin 2) (1 : Fin 2)
      (Fin.zero_le _)).edge = k.edge)
    (π' : Pointing
      ((constMarkMap hY hc 1).arr ((evalMarkMap hY hc pointVertexZero).arr
        ((FamilyObj.toChainObj (familyObj hY hc A₀)).data.point (0 : Fin 2))))
      ((constMarkMap hY hc 1).arr ((evalMarkMap hY hc pointVertexZero).arr
        ((FamilyObj.toChainObj (familyObj hY hc A₀)).data.point (1 : Fin 2)))) k) :
    ∃ y : (FamilyObj.toChainObj (familyObj hY hc B)).data.Marking, ∀ i : Fin 2,
      HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i))
          (y.pointing (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)))
        (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i)) π') := by
  let E := evalMarkMap hY hc pointVertexZero
  let C₀ := (FamilyObj.toChainObj (familyObj hY hc A₀)).data
  let CB := (FamilyObj.toChainObj (familyObj hY hc B)).data
  have hσ : ∀ v, (⟨CB.obj v, CB.point v⟩ : PointedObj (baseObj hY hc e 1)) =
      (mapPointed (operatorMarkMap hY hc (SimplexCategory.σ (0 : Fin 1)))
        (operatorMarkMap_obj_baseObj (e := e) _)).obj ⟨C₀.obj v, C₀.point v⟩ := fun v =>
    (SimplexFamily.pointedObj_chain_comap A₀ B (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)))
      v v (hB v).1 (hB v).2).symm
  have hCE := markMapComp_eval_const (hY := hY) (hc := hc) 1 (SimplexCategory.σ (0 : Fin 1))
  have hobjB : ∀ v, (constMarkMap hY hc 1).obj (E.obj (C₀.obj v)) = CB.obj v := fun v =>
    (congrArg (fun F : MarkMap _ _ => F.obj (C₀.obj v)) hCE).trans
      (congrArg PointedObj.obj (hσ v)).symm
  have hbaseB : (constMarkMap hY hc 1).obj (E.obj C₀.base) = CB.base :=
    (congrArg (fun F : MarkMap _ _ => F.obj C₀.base) hCE).trans
      (operatorMarkMap_obj_baseObj (e := e) _)
  have hpointB : ∀ v, HEq ((constMarkMap hY hc 1).arr (E.arr (C₀.point v))) (CB.point v) :=
    fun v => markedArr_heq hbaseB (hobjB v)
      ((congrArg (fun F : MarkMap _ _ => mapPoint F.space (C₀.point v).edge) hCE).trans
        (congrArg (fun P : PointedObj (baseObj hY hc e 1) => P.point.edge) (hσ v)).symm)
  have hk' : HEq k (CB.arr (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)) :=
    markedArr_heq (hobjB 0) (hobjB 1) hk.symm
  obtain ⟨π'', hπ''⟩ := exists_pointing_heq hbaseB (hobjB 0) (hobjB 1) (hpointB 0) (hpointB 1)
    hk' π'
  obtain ⟨y, hy⟩ := (PointedSimplex.isCoherent_chain
    (B.pointed (powerMarked hY hc 1))).exists_marking_pointing π''
  exact ⟨y, fun i => mapPointing_congr _ hbaseB.symm (hobjB 0).symm (hobjB 1).symm
    (hpointB 0).symm (hpointB 1).symm hk'.symm ((heq_of_eq hy).trans hπ'')⟩

variable {A₀ A₁ : SimplexFamily Y e Δ[0] 1}
  {y₀ : (FamilyObj.toChainObj (familyObj hY hc A₀)).data.Marking}
  {y₁ : (FamilyObj.toChainObj (familyObj hY hc A₁)).data.Marking}

/-- **Marked families of edges with the same morphism are the ends of a marked path with constant
edges to its vertices.** -/
theorem exists_markedPath_of_valueArrow_eq (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a))
    (hedge : ∀ v, A₀.edge v = A₁.edge v) (hstart : ∀ v, A₀.start v = A₁.start v)
    {a : MarkedBicat (isMarked_pinned hY hc)}
    (hb₀ : (evalMarkMap hY hc pointVertexZero).obj
      (FamilyObj.toChainObj (familyObj hY hc A₀)).data.base = a)
    (hb₁ : (evalMarkMap hY hc pointVertexZero).obj
      (FamilyObj.toChainObj (familyObj hY hc A₁)).data.base = a)
    (he : y₀.valueArrow (evalMarkMap hY hc pointVertexZero) hb₀ (Fin.zero_le (1 : Fin 2)) =
      y₁.valueArrow (evalMarkMap hY hc pointVertexZero) hb₁ (Fin.zero_le (1 : Fin 2))) :
    ∃ B : SimplexFamily Y e Δ[1] 1,
      (∀ v, B.edge v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.edge v ∧
        B.start v = SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ A₀.start v) ∧
      ∃ (h₀ : B.IsImage A₀ (𝟙 Y) (SSet.stdSimplex.map (SimplexCategory.δ 1)) (𝟙 _))
        (h₁ : B.IsImage A₁ (𝟙 Y) (SSet.stdSimplex.map (SimplexCategory.δ 0)) (𝟙 _))
        (y : (FamilyObj.toChainObj (familyObj hY hc B)).data.Marking),
        PointedChain.Hom.mapMarking (FamilyObj.toChain.map (X := familyObj hY hc B)
          (Y := familyObj hY hc A₀) ⟨𝟙 Y, _, 𝟙 _, h₀⟩) y = y₀ ∧
        PointedChain.Hom.mapMarking (FamilyObj.toChain.map (X := familyObj hY hc B)
          (Y := familyObj hY hc A₁) ⟨𝟙 Y, _, 𝟙 _, h₁⟩) y = y₁ := by
  let E := evalMarkMap hY hc pointVertexZero
  let C₀ := (FamilyObj.toChainObj (familyObj hY hc A₀)).data
  let C₁ := (FamilyObj.toChainObj (familyObj hY hc A₁)).data
  obtain ⟨R, k, π', hR₀, hR₁, hk, hπ₀, hπ₁⟩ :=
    exists_pointedPath_of_valueArrow_eq hcomp E hb₀ hb₁ (Fin.zero_le (1 : Fin 2)) he
  have hg₀ : (E.arr (C₀.arr 0 1 (Fin.zero_le _))).edge =
      valuePoint A₀.simplex A₀.target A₀.path A₀.path_zero A₀.path_one :=
    mapPoint_powerEval_edge (hY := hY) (hc := hc) A₀
  have hg₁ : (E.arr (C₁.arr 0 1 (Fin.zero_le _))).edge =
      valuePoint A₁.simplex A₁.target A₁.path A₁.path_zero A₁.path_one :=
    mapPoint_powerEval_edge (hY := hY) (hc := hc) A₁
  replace hR₀ := hR₀.trans (congrArg SSet.const hg₀)
  replace hR₁ := hR₁.trans (congrArg SSet.const hg₁)
  obtain ⟨B, hB, hBsimplex, hI⟩ := exists_family_of_path A₀ R hR₀
  have h₀ := hI 0 _ map_δ_one_eq A₀ (fun _ => rfl) (fun _ => rfl) hR₀
  have h₁ := hI 1 _ map_δ_zero_eq A₁ hedge hstart hR₁
  obtain ⟨y, hy⟩ := exists_marking_of_pointedPath hB k ((hBsimplex _).trans hk.symm) π'
  exact ⟨B, hB, h₀, h₁, y,
    mapMarking_eq_of_mapPointing_eval map_δ_one_eq h₀ y y₀ ((hy 0).trans hπ₀),
    mapMarking_eq_of_mapPointing_eval map_δ_zero_eq h₁ y y₁ ((hy 1).trans hπ₁)⟩

end BraidedDualizability.FFT

end
