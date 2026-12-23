/-
Classes of the pins of the cells of a change of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ObjectPaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFibre

/-!
# Classes of pins

Over a change of objects the image of the edge of a cell is, between the paths to the images of
the new objects, the class of the 1-morphism of its pin. A path of objects with constant new
object is carried to an identity between these paths. So along a Segal space over the first
direction with constant new objects every morphism is carried to the class of the pin of an edge
in its component.

* `BraidedDualizability.FramedPart.exists_markedHom_edge_eq`: pins are arrows.
* `BraidedDualizability.FramedPart.map_edgeHom_comp_objectPathIso`: edges of cells.
* `BraidedDualizability.FramedPart.map_comp_objectPathIso_of_constant`: morphisms.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.HoPoint HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (pathImage pathClass arrow_pathClass
  pathClass_natural arrow_pathImage pathImage_comp arrow_comp_congr line
  lineMap hoPointsMap)

namespace BraidedDualizability.FramedPart

open Reading

/-- A path with constant marks is carried to an identity between the paths to the marks. -/
theorem map_comp_of_mark_constant {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {hZ' : IsSegalSpace Z'} (φ : Z ⟶ Z') {Q : SSet.{u}} [SSet.KanComplex Q]
    [SSet.KanComplex (Z' _⦋0⦌)] (μ : Z _⦋0⦌ ⟶ Q) (τ : Q ⟶ Z' _⦋0⦌)
    (P : Z _⦋0⦌ ⟶ pathSpace (Z' _⦋0⦌)) (h₀ : P ≫ pathSpace.ev _ 0 = φ.app (op ⦋0⦌))
    (h₁ : P ≫ pathSpace.ev _ 1 = μ ≫ τ) {s t : HoPoint hZ} {R : Δ[1] ⟶ Z _⦋0⦌}
    {r : s ⟶ t} (hr : arrow r = (pathArrow R).map (constMap Z))
    (hRs : pathEnd R 0 = s.point) (hRt : pathEnd R 1 = t.point) {q : Q _⦋0⦌}
    (hR : R ≫ μ = SSet.const q) {x : HoPoint hZ'}
    (u : (HoPoint.map (hZ' := hZ') φ).obj s ⟶ x) (v : (HoPoint.map (hZ' := hZ') φ).obj t ⟶ x)
    (hu : arrow u = (pathSpaceArrow (P.app (op ⦋0⦌) s.point)).map (constMap Z'))
    (hv : arrow v = (pathSpaceArrow (P.app (op ⦋0⦌) t.point)).map (constMap Z')) :
    (HoPoint.map φ).map r ≫ v = u := by
  have := hZ.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  let hQ : IsSegalSpace (constSimplicialSpace Q) := isSegalSpace_const _
  let a : HoPoint hK := ⟨s.point⟩
  let b : HoPoint hK := ⟨t.point⟩
  obtain ⟨f, hf⟩ := exists_arrow_eq (p := a) (q := b) (pathArrow R) hRs hRt
  have hend : ∀ i, μ.app (op ⦋0⦌) (pathEnd R i) = q := fun i =>
    ((SSet.yonedaEquiv_comp _ μ).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))).trans
      ((congrArg (fun k => SSet.yonedaEquiv (intervalVertex i ≫ k)) hR).trans
        ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)))
  have hab : (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).obj a =
      (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).obj b := by
    refine congrArg HoPoint.mk ?_
    change μ.app (op ⦋0⦌) s.point = μ.app (op ⦋0⦌) t.point
    rw [← hRs, ← hRt, hend, hend]
  have hfμ : (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).map f = eqToHom hab := by
    refine arrow_injective (((arrow_map _ _).trans ?_).trans (arrow_eqToHom _).symm)
    rw [hf, pathArrow_map, hR, FFT.pathArrow_const]
    exact congrArg HoArrow.id ((hend 0).symm.trans (congrArg _ hRs))
  have hτ : pathImage hZ' (μ ≫ τ) f = eqToHom (congrArg (fun p : HoPoint hQ =>
      (⟨τ.app (op ⦋0⦌) p.point⟩ : HoPoint hZ')) hab) := by
    refine (pathImage_comp (hK' := hQ) μ τ f).trans ?_
    rw [hfμ]
    simp [FramedPointing.pathImage, eqToHom_map]
    rfl
  refine arrow_injective ((arrow_comp_congr (f' := pathImage hZ' (φ.app (op ⦋0⦌)) f)
    (g' := pathClass hZ' P h₀ h₁ b) ?_ (hv.trans (arrow_pathClass P h₀ h₁ b).symm)).trans ?_)
  · rw [arrow_pathImage, arrow_map, hr, hf, HoArrow.map_map, constMap_naturality]
  · rw [← pathClass_natural, hτ]
    refine Eq.trans ?_ ((arrow_pathClass (hZ := hZ') P h₀ h₁ a).trans hu.symm)
    exact (congrArg arrow (Category.id_comp _).symm).trans
      (arrow_eqToHom_comp_comp_eqToHom rfl _ (pathClass hZ' P h₀ h₁ a))

variable {n : ℕ}

/-- A 1-morphism between the marks of two objects has the edge of the image of an arrow. -/
theorem exists_markedHom_edge_eq {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (f : markedObj hX x ⟶ markedObj hX y) :
    ∃ g : (X.homSpace x y).Obj, ((markedHom hX x y).obj (hoCat.mk g)).edge = f.edge := by
  have he : (SSet.const f.edge : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) (op ⦋0⦌) =
      (marksPoint X (a := 1) ![levelObject x, levelObject y]).app (op ⦋0⦌) := by
    refine Eq.trans ?_ (lift_const_eq_marksPoint (b := op ⦋0⦌) _ _ fun _ => rfl)
    refine vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      rw [Category.assoc, vertexPower.lift_π, ← vertexApp_marksApp, ← Category.assoc,
        SSet.const_comp]
    · refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) (levelMap_ends f.edge).1).trans
        ((SSet.const_comp _ _).trans ?_)
      exact congrArg SSet.const f.start_eq
    · refine (congrArg (fun t => (SSet.const t : Δ[0] ⟶ _) ≫ _) (levelMap_ends f.edge).2).trans
        ((SSet.const_comp _ _).trans ?_)
      exact congrArg SSet.const f.end_eq
  obtain ⟨w, hw⟩ := exists_pinHom_eq (x := x) (y := y) (b := op ⦋0⦌) f.edge he
  obtain ⟨g, hg⟩ := objZero_surjective (X.homSpace x y) w
  exact ⟨g, (congrArg (fun s => ((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌) s) hg).trans hw⟩

section Morphisms

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hT : IsSymmetricMonoidalComplete T)
  {m : ℕ} [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

/-- **The class of a 1-morphism is its cell between the paths of its pins.** -/
theorem edgeHom_comp_markedClass {x y : (T.obj m).Obj} {a b : levelHomotopyBicat (hT.2 m).1.1}
    (hx : markedObj (hT.2 m) x = a) (hy : markedObj (hT.2 m) y = b) (f : a ⟶ b)
    {s t : gammaLevel (hoPointsDiagram hT.1) m}
    (hs : edgeSource _ ((lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _) f.edge)) =
      s.point)
    (ht : edgeTarget _ ((lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _) f.edge)) =
      t.point)
    {u : s ⟶ (hoPointsFunctor hT m).obj (hoCat.mk x)}
    {w : t ⟶ (hoPointsFunctor hT m).obj (hoCat.mk y)}
    (hu : arrow u = (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
      (startOf f.edge))).map (constMap _))
    (hw : arrow w = (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
      (endOf f.edge))).map (constMap _)) :
    HoPoint.edgeHom _ hs ht ≫ w =
      u ≫ (hoPointsFunctor hT m).map (markedClass (hT.2 m) hx hy f) := by
  subst hx hy
  obtain ⟨g, hg⟩ := exists_markedHom_edge_eq (hT.2 m) f
  obtain rfl := FFT.markedArr_ext hg
  rw [markedClass_eq_homMk (hT.2 m) rfl rfl rfl (Iso.refl _)]
  exact edgeHom_comp_markedHom hT g hs ht hu hw

variable {Q : SegalGamma ⥤ SSet.{u}} {g : Q ⟶ T ⋙ objectSpace (n + 1)}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ repointed T g)
  (hx : ∀ (j : levelPoint ((T.obj m).cells 1) 0), levelObject (markObj (T.obj m) j) = j)

/-- The image of the edge of a cell, between the paths of its ends, is the class of its pin. -/
theorem map_edgeHom_comp_objectPathIso
    (z : ((D.obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    {a b : levelHomotopyBicat (hT.2 m).1.1}
    (ha : markedObj (hT.2 m) (objectEnd g ι (lineEnd z 0)) = a)
    (hb : markedObj (hT.2 m) (objectEnd g ι (lineEnd z 1)) = b) (f : a ⟶ b)
    (hf : f.edge = repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z)) :
    (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).map
        (HoPoint.edgeHom (p := (⟨lineEnd z 0⟩ : gammaLevel (hoPointsDiagram hD) m))
            (q := ⟨lineEnd z 1⟩)
          ((lineCell (D.obj m) 1).app (op ⦋0⦌) z) (lineCell_ends z 0) (lineCell_ends z 1)) ≫
        (objectPathIso hT g hD ι hx (lineEnd z 1)).hom =
      (objectPathIso hT g hD ι hx (lineEnd z 0)).hom ≫
        (hoPointsFunctor hT m).map (markedClass (hT.2 m) ha hb f) := by
  let G := gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m
  let e := (lineCell (D.obj m) 1).app (op ⦋0⦌) z
  let e' := (lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _) f.edge)
  have he : ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋1⦌)).app (op ⦋0⦌) e = e' :=
    (lineMap_lineCell ι z).trans (congrArg (fun q => (lineCell (T.obj m) 1).app (op ⦋0⦌)
      (mapPoint (pinnedι _) q)) hf.symm)
  have hends : ∀ v : Fin 2, ((line T (m : SegalGamma)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e' =
        (G.obj ⟨lineEnd z v⟩).point := fun v =>
    (congrArg _ he.symm).trans ((congrArg (fun f => f.app (op ⦋0⦌) e)
      ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm.trans
      (congrArg (fun q => ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋0⦌)).app
        (op ⦋0⦌) q) (lineCell_ends z v)))
  have hpath : ∀ v : Fin 2, arrow (objectPathIso hT g hD ι hx (lineEnd z v)).hom =
      (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) f.edge))).map (constMap _) := fun v =>
    (arrow_objectPathIso hT g hD ι hx _).trans (congrArg
      (fun R => (pathSpaceArrow R).map (constMap _))
      ((lineMarkPins_lineEnd ι z v).trans (congrArg (fun q => (linePins (T.obj m)).app (op ⦋0⦌)
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) q)) hf.symm)))
  have h₀ := hpath 0
  have h₁ := hpath 1
  rw [(levelMap_ends _).1] at h₀
  rw [(levelMap_ends _).2] at h₁
  refine Eq.trans (congrArg (· ≫ _) (arrow_injective ?_))
    (edgeHom_comp_markedClass hT ha hb f (hends 0) (hends 1) h₀ h₁)
  exact (arrow_map _ _).trans ((congrArg (HoArrow.map _) (arrow_edgeHom e _ _)).trans
    ((HoArrow.map_ofEdge _ e).trans ((congrArg HoArrow.ofEdge he).trans
      (arrow_edgeHom e' _ _).symm)))

/-- **Morphisms with constant new objects.** Along a Segal space over the first direction on
whose paths of objects the new object is constant, the image of a morphism is the class of every
1-morphism isomorphic to the pin of an edge in its component. -/
theorem map_comp_objectPathIso_of_constant [SSet.KanComplex (Q.obj m)]
    {W : SimplicialObject SSet.{u}} {hW : IsSegalSpace W}
    (j : W ⟶ line D (m : SegalGamma))
    (hj : ∀ R : Δ[1] ⟶ W _⦋0⦌, ∃ q, R ≫ j.app (op ⦋0⦌) ≫
      (lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMark g (m : SegalGamma) = SSet.const q)
    {p q : HoPoint hW} (c : p ⟶ q) {a b : levelHomotopyBicat (hT.2 m).1.1}
    (ha : markedObj (hT.2 m) (objectEnd g ι ((j.app (op ⦋0⦌)).app (op ⦋0⦌) p.point)) = a)
    (hb : markedObj (hT.2 m) (objectEnd g ι ((j.app (op ⦋0⦌)).app (op ⦋0⦌) q.point)) = b)
    (f : a ⟶ b)
    (hf : ∀ (e : (W _⦋1⦌) _⦋0⦌) (z : ((D.obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌),
      SSet.π₀.mk e = (arrow c).edgeClass →
      (lineCell (D.obj m) 1).app (op ⦋0⦌) z = (j.app (op ⦋1⦌)).app (op ⦋0⦌) e →
      ∃ f' : a ⟶ b, f'.edge =
          repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) ∧
        Nonempty (f ≅ f')) :
    (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).map
        ((HoPoint.map (hZ' := isSegalSpace_firstSlice hD m) j).map c) ≫
        (objectPathIso hT g hD ι hx _).hom =
      (objectPathIso hT g hD ι hx _).hom ≫
        (hoPointsFunctor hT m).map (markedClass (hT.2 m) ha hb f) := by
  let hL := isSegalSpace_firstSlice hD m
  let G := gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m
  let J := HoPoint.map (hZ := hW) (hZ' := hL) j
  let μ := (lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMark g (m : SegalGamma)
  obtain ⟨e, s, t, hs, ht, v, w, P, R, hP₀, hP₁, hR₀, hR₁, hv, hw, hvi, -, he, hc⟩ :=
    FFT.exists_edge_conj_paths c
  obtain ⟨z, hz⟩ : ∃ z, (lineCell (D.obj m) 1).app (op ⦋0⦌) z =
      (j.app (op ⦋1⦌)).app (op ⦋0⦌) e :=
    ⟨(inv (lineCell (D.obj m) 1)).app (op ⦋0⦌) ((j.app (op ⦋1⦌)).app (op ⦋0⦌) e),
      congrArg (fun f => f.app (op ⦋0⦌) ((j.app (op ⦋1⦌)).app (op ⦋0⦌) e))
        (IsIso.inv_hom_id (lineCell (D.obj m) 1))⟩
  obtain ⟨f', hf', ⟨i⟩⟩ := hf e z he hz
  rw [markedClass_congr (hT.2 m) ha hb i]
  have hend : ∀ v : Fin 2, lineEnd z v = (j.app (op ⦋0⦌)).app (op ⦋0⦌)
      (![s, t] v).point := fun v => by
    refine (lineCell_ends z v).symm.trans ((congrArg _ hz).trans ?_)
    refine (congrArg (fun f => f.app (op ⦋0⦌) e)
      (j.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm.trans
        (congrArg ((j.app (op ⦋0⦌)).app (op ⦋0⦌)) ?_)
    fin_cases v
    · exact hs
    · exact ht
  have hsp : ∀ {r p : HoPoint hW} (v : r ⟶ p) (P : Δ[1] ⟶ W _⦋0⦌),
      arrow v = (pathArrow P).map (constMap W) → intervalVertex 0 ≫ P = SSet.const r.point →
      intervalVertex 1 ≫ P = SSet.const p.point →
      ∃ hm : objectEnd g ι (J.obj r).point = objectEnd g ι (J.obj p).point,
        G.map (J.map v) ≫ (objectPathIso hT g hD ι hx _).hom =
          (objectPathIso hT g hD ι hx _).hom ≫ eqToHom (congrArg
            (fun o => (hoPointsFunctor hT m).obj (hoCat.mk o)) hm) := by
    intro r p v P hv h₀ h₁
    obtain ⟨q₀, hq₀⟩ := hj P
    have hends : ∀ (i : Fin 2) (r : HoPoint hW), intervalVertex i ≫ P = SSet.const r.point →
        pathEnd (P ≫ j.app (op ⦋0⦌)) i = (J.obj r).point ∧
          objectNew g ι (J.obj r).point = q₀ := fun i r h => by
      have e₁ : pathEnd (P ≫ j.app (op ⦋0⦌)) i = (J.obj r).point :=
        (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
      refine ⟨e₁, ?_⟩
      have e₂ := congrArg (intervalVertex i ≫ ·) hq₀
      simp only [reassoc_of% h, SSet.comp_const, SSet.const_comp] at e₂
      exact eq_of_const_eq e₂
    obtain ⟨hr, hr'⟩ := hends 0 r h₀
    obtain ⟨hp, hp'⟩ := hends 1 p h₁
    have hm : objectEnd g ι (J.obj r).point = objectEnd g ι (J.obj p).point :=
      congrArg (fun q => markObj (T.obj m) (objectMark g (m : SegalGamma) q)) (hr'.trans hp'.symm)
    refine ⟨hm, ?_⟩
    refine map_comp_of_mark_constant (hZ' := isSegalSpace_firstSlice hT.1 m)
      (lineMap (ι ≫ repointedι T g) (m : SegalGamma)) μ
      (objectMarkMap g (m : SegalGamma) ≫ lineCell (T.obj m) 0)
      ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMarkPins g (m : SegalGamma))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lineMarkPins_ev_zero g (m : SegalGamma))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (lineMarkPins_ev_one g (m : SegalGamma))).trans (Category.assoc _ _ _).symm))
      (r := J.map v) ?_ hr hp (q := q₀) ((Category.assoc _ _ _).trans hq₀) _ _ ?_
      (arrow_objectPathIso hT g hD ι hx _)
    · rw [arrow_map, hv, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
    · have key : ∀ {A B C : gammaLevel (hoPointsDiagram hT.1) m} (u : A ⟶ B) (h : B = C),
          arrow (u ≫ eqToHom h) = arrow u := by
        rintro A B C u rfl
        exact congrArg arrow (Category.comp_id u)
      exact (key _ _).trans (arrow_objectPathIso hT g hD ι hx _)
  obtain ⟨hms, hv'⟩ := hsp v P hv hP₀ hP₁
  obtain ⟨hmt, hw'⟩ := hsp w R hw hR₀ hR₁
  have hz₀ := hend 0
  have hz₁ := hend 1
  have ha' : markedObj (hT.2 m) (objectEnd g ι (lineEnd z 0)) = a := by
    rw [hz₀]; exact (congrArg (markedObj (hT.2 m)) hms).trans ha
  have hb' : markedObj (hT.2 m) (objectEnd g ι (lineEnd z 1)) = b := by
    rw [hz₁]; exact (congrArg (markedObj (hT.2 m)) hmt).trans hb
  have key := map_edgeHom_comp_objectPathIso hT hD ι hx z ha' hb' f' hf'
  have hedge : ∀ {x y : gammaLevel (hoPointsDiagram hD) m} (ex : x.point = lineEnd z 0)
      (ey : y.point = lineEnd z 1) (d : x ⟶ y)
      (hd : arrow d = HoArrow.ofEdge ((lineCell (D.obj m) 1).app (op ⦋0⦌) z))
      {hxa : markedObj (hT.2 m) (objectEnd g ι x.point) = a}
      {hyb : markedObj (hT.2 m) (objectEnd g ι y.point) = b},
      G.map d ≫ (objectPathIso hT g hD ι hx y.point).hom =
        (objectPathIso hT g hD ι hx x.point).hom ≫
          (hoPointsFunctor hT m).map (markedClass (hT.2 m) hxa hyb f') := by
    rintro ⟨x⟩ ⟨y⟩ ex ey d hd hxa hyb
    subst ex ey
    obtain rfl : d = HoPoint.edgeHom _ (lineCell_ends z 0) (lineCell_ends z 1) :=
      arrow_injective (hd.trans (arrow_edgeHom _ _ _).symm)
    exact key
  have hJe : arrow (J.map (HoPoint.edgeHom e hs ht)) =
      HoArrow.ofEdge ((lineCell (D.obj m) 1).app (op ⦋0⦌) z) := by
    rw [arrow_map, arrow_edgeHom, HoArrow.map_ofEdge, hz]
  have hmid := hedge (x := J.obj s) (y := J.obj t) hz₀.symm hz₁.symm _ hJe
    (hxa := (congrArg (markedObj (hT.2 m)) hms).trans ha)
    (hyb := (congrArg (markedObj (hT.2 m)) hmt).trans hb)
  have hvJ : IsIso (J.map v) := Functor.map_isIso J v
  have : IsIso (G.map (J.map v)) := @Functor.map_isIso _ _ _ _ _ _ G (J.map v) hvJ
  refine (cancel_epi (G.map (J.map v))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((G.map_comp _ _).symm.trans
    ((congrArg G.map ((J.map_comp v c).symm.trans ((congrArg J.map hc).trans
      (J.map_comp _ _)))).trans (G.map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (G.map _ ≫ ·) hw').trans ?_)
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans ?_)).trans
    (Eq.trans (congrArg (· ≫ _) hv'.symm) (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  rw [← eqToHom_map (hoPointsFunctor hT m) (congrArg hoCat.mk hmt),
    ← eqToHom_map (hoPointsFunctor hT m) (congrArg hoCat.mk hms)]
  refine ((hoPointsFunctor hT m).map_comp _ _).symm.trans
    ((congrArg (hoPointsFunctor hT m).map ?_).trans ((hoPointsFunctor hT m).map_comp _ _))
  have key : ∀ {x x' y y' : (T.obj m).Obj} (e₀ : x = x') (e₁ : y = y')
      {h₀ : markedObj (hT.2 m) x = a} {h₁ : markedObj (hT.2 m) y = b}
      {h₀' : markedObj (hT.2 m) x' = a} {h₁' : markedObj (hT.2 m) y' = b},
      markedClass (hT.2 m) h₀ h₁ f' ≫ eqToHom (congrArg hoCat.mk e₁) =
        eqToHom (congrArg hoCat.mk e₀) ≫ markedClass (hT.2 m) h₀' h₁' f' := by
    rintro x x' y y' rfl rfl h₀ h₁ h₀' h₁'
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact key hms hmt

end Morphisms

end BraidedDualizability.FramedPart

end
