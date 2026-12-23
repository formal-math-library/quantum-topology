/-
Pinned cells lifted along parts of changes of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges

/-!
# Pinned cells lifted along parts of changes of objects

A pinned cell whose cell and whose marks lie in a union of components comes from it. Along a map
cartesian over the vertices, pinned cells with equal images and equal marks lie in one component.
So a class of arrows between images, lifted along such a map, comes from a part as soon as the
cell of its lift lies in it.

## Main results

* `BraidedDualizability.FramedPart.exists_pinned_of_componentInclusion`: cells of the part.
* `BraidedDualizability.FramedPart.π₀_mk_eq_of_pinnedMap_eq`: uniqueness of pinned lifts.
* `BraidedDualizability.FramedPart.exists_map₂_eq_of_lifts_mem`: fullness read on the lifts.
* `BraidedDualizability.FramedPart.exists_repointed_square`: squares of a change of objects.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

noncomputable section

namespace BraidedDualizability.FramedPart

variable {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A pinned cell whose cell and marks come from a component inclusion comes from it. -/
theorem exists_pinned_of_componentInclusion {φ : Y' ⟶ Y}
    (hφ : ∀ a b, IsComponentInclusion ((φ.app a).app b)) {a b : SimplexCategoryᵒᵖ}
    (K : (((pinned Y).obj a).obj b) _⦋0⦌)
    (h₁ : (((pinnedι Y).app a).app b).app (op ⦋0⦌) K ∈
      Set.range (((φ.app a).app b).app (op ⦋0⦌)))
    (m : Fin (a.unop.len + 1) → levelPoint Y' 0)
    (h₂ : (marksApp a b).app (op ⦋0⦌) K = fun v => mapPoint φ (m v)) :
    ∃ K', (((pinnedMap φ).app a).app b).app (op ⦋0⦌) K' = K := by
  have hd : IsComponentInclusion
      (((vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌)))).app a).app b) :=
    isComponentInclusion_vertexPower_map
      (isComponentInclusion_discrete_map ((hφ _ _).injective _)) _
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback (hφ a b) hd
    (isComponentInclusion_vertexPower_map (hφ (op ⦋0⦌) b) a)
    (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality φ))
    (SSet.yonedaEquiv.symm K)
    (fun s => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ s).symm ▸ h₁)
    (fun s => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ s).symm ▸ ⟨m, h₂.symm⟩)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

/-- **Pinned lifts are unique up to paths.** Along a map cartesian over the vertices pinned cells
with equal images and equal marks lie in one component. -/
theorem π₀_mk_eq_of_pinnedMap_eq {ψ : Y' ⟶ Y} (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hY' : ∀ a, IsSegalSpace (Y'.obj a)) {a b : SimplexCategoryᵒᵖ}
    (hψ : IsHomotopyPullback ((ψ.app a).app b) (((vertexLeg Y').app a).app b)
      (((vertexLeg Y).app a).app b) (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b))
    {K K' : (((pinned Y').obj a).obj b) _⦋0⦌}
    (h₁ : (((pinnedMap ψ).app a).app b).app (op ⦋0⦌) K =
      (((pinnedMap ψ).app a).app b).app (op ⦋0⦌) K')
    (h₂ : (marksApp a b).app (op ⦋0⦌) K = (marksApp a b).app (op ⦋0⦌) K') :
    SSet.π₀.mk K = SSet.π₀.mk K' := by
  have h := isHomotopyPullback_pinnedMap_of_cartesian hY hY' a b hψ
  have := (isSegalSpace_pinned_row hY a).kanComplex_obj b
  have := (isSegalSpace_pinned_row hY' a).kanComplex_obj b
  have := (isSegalSpace_marksRow Y a).kanComplex_obj b
  have := (isSegalSpace_marksRow Y' a).kanComplex_obj b
  refine h.isWeakEquivalence_lift.bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ K).trans (Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ K').symm))
  refine SSet.yonedaEquiv.symm.injective ?_
  have e : ∀ {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌),
      SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x) = (SSet.const x : Δ[0] ⟶ _) ≫ f := fun f x =>
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((congrArg (f.app (op ⦋0⦌)) (SSet.yonedaEquiv_const x).symm).trans
        (SSet.yonedaEquiv_comp _ f).symm))
  rw [e, e, hoPullback.comp_lift, hoPullback.comp_lift]
  exact hoPullback.lift_congr _
    ((SSet.const_comp _ _).trans ((congrArg SSet.const h₁).trans (SSet.const_comp _ _).symm))
    ((SSet.const_comp _ _).trans ((congrArg SSet.const h₂).trans (SSet.const_comp _ _).symm))

/-- The marks of a pinned cell, as a map out of the point. -/
theorem const_comp_marksApp_iff {a b : SimplexCategoryᵒᵖ}
    (K : (((pinned Y).obj a).obj b) _⦋0⦌) (m : Fin (a.unop.len + 1) → levelPoint Y 0) :
    (SSet.const K : Δ[0] ⟶ _) ≫ marksApp a b = vertexPower.lift a (fun w =>
        (SSet.const (m w) : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj b)) ↔
      (marksApp a b).app (op ⦋0⦌) K = m := by
  constructor
  · intro h
    have e := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at e
    exact e.trans (funext fun w => rfl)
  · rintro rfl
    refine (SSet.const_comp _ _).trans (vertexPower.hom_ext fun w => ?_)
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (vertexPower.lift_π (a := a)
      (fun w => (SSet.const ((marksApp a b).app (op ⦋0⦌) K w) :
        Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj b)) w).symm)
    rfl

/-- The marks of the image of a pinned cell. -/
theorem marksApp_pinnedMap (ψ : Y' ⟶ Y) {a b : SimplexCategoryᵒᵖ}
    (K : (((pinned Y').obj a).obj b) _⦋0⦌) :
    (marksApp a b).app (op ⦋0⦌) ((((pinnedMap ψ).app a).app b).app (op ⦋0⦌) K) =
      fun w => mapPoint ψ (((marksApp a b).app (op ⦋0⦌) K) w) :=
  congrArg (fun f => f.app (op ⦋0⦌) K) (hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ))
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)))

section Marks

variable {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- Cells between pinned edges keep the marks. -/
theorem marksOf_eq_of_cell {z z' : levelPoint (pinned Y) 1}
    (c : (isMarked_pinned hr hc).isPinned.Cell z z') : marksOf z = marksOf z' := by
  obtain ⟨c₀, c₁⟩ := markOf_eq_of_cell (h := isMarked_pinned hr hc) c
  funext w
  fin_cases w
  · exact (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) z 0).symm.trans
      (c₀.trans (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) z' 0))
  · exact (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) z 0).symm.trans
      (c₁.trans (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) z' 0))

/-- **A class of arrows between pinned edges is a pinned square between isomorphisms**, with the
marks of its ends. -/
theorem exists_square_between_isos {p q : HoPoint ((isMarked_pinned hr hc).isPinned.segal 1)}
    (f : p ⟶ q) :
    ∃ (E : (((pinned Y).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌)
      (s t : HoPoint ((isMarked_pinned hr hc).isPinned.segal 1))
      (hs : edgeSource _ E = s.point) (ht : edgeTarget _ E = t.point) (i : p ≅ s) (j : t ≅ q),
      SSet.π₀.mk E = (HoPoint.arrow f).edgeClass ∧
        f = i.hom ≫ HoPoint.edgeHom E hs ht ≫ j.hom ∧
        (marksApp (op ⦋1⦌) (op ⦋1⦌)).app (op ⦋0⦌) E = marksOf p.point ∧
        marksOf s.point = marksOf p.point ∧ marksOf t.point = marksOf p.point := by
  obtain ⟨E, s, t, hs, ht, i, j, hi, hj, hE, hf⟩ := FFT.exists_edge_between_isos f
  have es : marksOf s.point = marksOf p.point :=
    (marksOf_eq_of_cell (hr := hr) (hc := hc) (z := p.point) (z' := s.point) i).symm
  refine ⟨E, s, t, hs, ht, @asIso _ _ _ _ i hi, @asIso _ _ _ _ j hj, hE, hf, ?_, es,
    (marksOf_eq_of_cell (hr := hr) (hc := hc) (z := s.point) (z' := t.point)
      (HoPoint.edgeHom E hs ht)).symm.trans es⟩
  refine Eq.trans ?_ ((congrArg (fun z => marksOf z) hs).trans es)
  have e := congrArg (fun g => g.app (op ⦋0⦌) E)
    (((marksLeg Y).app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  refine Eq.trans ?_ (Eq.trans e.symm ?_)
  · exact funext fun _ => rfl
  · rfl

end Marks

/-- A class of arrows between images comes from one when the cell of every lift of it along the
second map lies in the part. -/
theorem exists_mapπ₀_eq_of_lifts_mem {ι : Y'' ⟶ Y'} {ψ : Y' ⟶ Y}
    (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (hψ : FullOnCells ψ)
    {x y : levelPoint (pinned Y'') 1} (hxy : marksOf x = marksOf y)
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌))
      (mapPoint (pinnedMap (ι ≫ ψ)) x) (mapPoint (pinnedMap (ι ≫ ψ)) y)))
    (hk : ∀ m : SSet.π₀ (mapSpace ((pinned Y').obj (op ⦋1⦌))
        (mapPoint (pinnedMap ι) x) (mapPoint (pinnedMap ι) y)),
      HoArrow.map ((pinnedMap ψ).app (op ⦋1⦌)) (⟨_, _, m⟩ : HoArrow _) = ⟨_, _, k⟩ →
        underlyingCell m ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ c, SSet.mapπ₀ (mapSpace.map ((pinnedMap (ι ≫ ψ)).app (op ⦋1⦌)) x y) c = k := by
  have hxy' : marksOf (mapPoint (pinnedMap ι) x) = marksOf (mapPoint (pinnedMap ι) y) :=
    funext fun v => (marksOf_mapPoint x v).trans
      ((congrArg (mapPoint ι) (congrFun hxy v)).trans (marksOf_mapPoint y v).symm)
  suffices ∀ t : pinned Y'' ⟶ pinned Y, pinnedMap ι ≫ pinnedMap ψ = t →
      ∀ k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌)) (mapPoint t x) (mapPoint t y)),
      (∀ m : SSet.π₀ (mapSpace ((pinned Y').obj (op ⦋1⦌))
          (mapPoint (pinnedMap ι) x) (mapPoint (pinnedMap ι) y)),
        HoArrow.map ((pinnedMap ψ).app (op ⦋1⦌)) (⟨_, _, m⟩ : HoArrow _) = ⟨_, _, k⟩ →
          underlyingCell m ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))) →
      ∃ c, SSet.mapπ₀ (mapSpace.map (t.app (op ⦋1⦌)) x y) c = k from
    this _ (Bridge.pinnedMap_comp ι ψ) k hk
  rintro _ rfl k hk
  obtain ⟨m, rfl⟩ := hψ _ _ hxy' k
  obtain ⟨c, rfl⟩ := exists_mapπ₀_eq_of_componentInclusion hι m (hk m rfl)
  refine ⟨c, ?_⟩
  rw [← SSet.mapπ₀_comp_apply, mapSpace.map_comp]
  rfl

section Map₂

variable {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr'' : ∀ a, IsSegalSpace (Y''.obj a)}
  {hc'' : ∀ b, IsSegalSpace (Y'' ⋙ (evaluation _ _).obj b)}
  {a b : MarkedBicat (isMarked_pinned hr'' hc'')}

/-- **Fullness read on the lifts.** A 2-morphism between images is an image when the cell of
every lift of it along the second map lies in the part. -/
theorem exists_map₂_eq_of_lifts_mem {ι : Y'' ⟶ Y'} {ψ : Y' ⟶ Y}
    (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (hψ : FullOnCells ψ) {f g : a ⟶ b}
    (θ : (pinnedMarkMap (ι ≫ ψ) hr'' hc'' hr hc).pseudofunctor.map f ⟶
      (pinnedMarkMap (ι ≫ ψ) hr'' hc'' hr hc).pseudofunctor.map g)
    (hθ : ∀ m : SSet.π₀ (mapSpace ((pinned Y').obj (op ⦋1⦌))
        (mapPoint (pinnedMap ι) f.edge) (mapPoint (pinnedMap ι) g.edge)),
      HoArrow.map ((pinnedMap ψ).app (op ⦋1⦌)) (⟨_, _, m⟩ : HoArrow _) = HoPoint.arrow θ →
        underlyingCell m ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ η : f ⟶ g, (pinnedMarkMap (ι ≫ ψ) hr'' hc'' hr hc).pseudofunctor.map₂ η = θ :=
  exists_mapπ₀_eq_of_lifts_mem hι hψ
    ((marksOf_edge hr'' hc'' f).trans (marksOf_edge hr'' hc'' g).symm) θ hθ

end Map₂

section Repointed

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)} {j : J}

/-- **Squares of a change of objects.** A class of arrows between pinned edges at the vertices of
new objects has in its component a square with exactly these objects, and its image is the
reading of this square between isomorphisms. -/
theorem exists_repointed_square [SSet.KanComplex (Q.obj j)] (hA : IsNUpleSegal (A.obj j))
    {hr' : ∀ a, IsSegalSpace ((((repointed A g).obj j).cells 1).obj a)}
    {hc' : ∀ b, IsSegalSpace ((((repointed A g).obj j).cells 1) ⋙ (evaluation _ _).obj b)}
    {hr : ∀ a, IsSegalSpace (((A.obj j).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (((A.obj j).cells 1) ⋙ (evaluation _ _).obj b)}
    {x y : HoPoint ((isMarked_pinned hr' hc').isPinned.segal 1)} (m : x ⟶ y)
    {q : Fin 2 → (Q.obj j) _⦋0⦌} (hu : ∀ l, marksOf x.point l = objectVertex g j (q l)) :
    ∃ (w : (((repointed A g).obj j).obj (op (cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌)
      (s t : HoPoint ((isMarked_pinned hr hc).isPinned.segal 1)) (μ₀ : s ⟶ t)
      (i : (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app
        (op ⦋1⦌))).obj x ≅ s)
      (i' : t ≅ (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app
        (op ⦋1⦌))).obj y),
      SSet.π₀.mk w = underlyingCell (x := x.point) (y := y.point) m ∧
        (∀ l, repointedObject w l = q l) ∧
        HoPoint.arrow μ₀ = HoArrow.ofEdge (repointedPin w) ∧
        (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app
          (op ⦋1⦌))).map m = i.hom ≫ μ₀ ≫ i'.hom ∧
        (∀ l, marksOf s.point l = objectMark g j (q l)) ∧
        ∀ l, marksOf t.point l = objectMark g j (q l) := by
  let ψ := Bridge.cellsMap 1 ((repointedι A g).app j)
  obtain ⟨E, s, t, hs, ht, i, i', hE, hm, hmE₀, hms₀, hmt₀⟩ :=
    exists_square_between_isos (hr := hr') (hc := hc') m
  have hmE := hmE₀.trans (funext hu)
  let E' := (((pinnedMap ψ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) E
  have e₁ : ∀ l, mapPoint ψ (objectVertex g j (q l)) = objectMark g j (q l) := fun l =>
    mapPoint_objectVertex g j (q l)
  have e₂ := marksApp_pinnedMap ψ E
  rw [hmE] at e₂
  have hmE' := e₂.trans (funext e₁)
  obtain ⟨w, hw, hq⟩ := exists_repointed_of_pin E' q ((const_comp_marksApp_iff E' _).2 hmE')
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := exists_repointedEdge w
  have hK : SSet.π₀.mk K = SSet.π₀.mk E := by
    refine π₀_mk_eq_of_pinnedMap_eq hr hr' (isHomotopyPullback_cellsMap_repointedι
      (fun K => hA.kanComplex_obj 0 K.unop) (op ⦋1⦌)) (hK₃.trans hw) ?_
    exact ((const_comp_marksApp_iff K _).1 hK₂).trans
      ((funext fun l => congrArg (objectVertex g j) (hq l)).trans hmE.symm)
  let F : HoPoint ((isMarked_pinned hr' hc').isPinned.segal 1) ⥤
      HoPoint ((isMarked_pinned hr hc).isPinned.segal 1) :=
    HoPoint.map ((pinnedMap ψ).app (op ⦋1⦌))
  have hmarks : ∀ z : HoPoint ((isMarked_pinned hr' hc').isPinned.segal 1),
      marksOf z.point = marksOf x.point → ∀ l,
        marksOf (F.obj z).point l = objectMark g j (q l) := fun z hz l =>
    (marksOf_mapPoint z.point l).trans ((congrArg (mapPoint ψ)
      ((congrFun hz l).trans (hu l))).trans (mapPoint_objectVertex _ _ _))
  refine ⟨w, F.obj s, F.obj t, F.map (HoPoint.edgeHom E hs ht), F.mapIso i, F.mapIso i', ?_, hq,
    ?_, ?_, hmarks s hms₀, hmarks t hmt₀⟩
  · refine Eq.trans ?_ (congrArg (SSet.mapπ₀
      (((pinnedι (((repointed A g).obj j).cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))) hE)
    exact Eq.trans ((congrArg SSet.π₀.mk hK₁).symm.trans (SSet.mapπ₀_mk _ K).symm)
      (congrArg (SSet.mapπ₀ _) hK)
  · refine (HoPoint.arrow_map _ _).trans ?_
    rw [HoPoint.arrow_edgeHom, HoArrow.map_ofEdge, hw]
  · refine (congrArg F.map hm).trans ?_
    rw [Functor.map_comp, Functor.map_comp]
    rfl

end Repointed

end BraidedDualizability.FramedPart

end
