/-
Arrows of a complete space in the first direction and their pins.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Points
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality

/-!
# Arrows of a complete space, between the paths of their pins

The cells of the shape of 1-morphisms are the edges of the first direction. The pins of such a
cell are paths of its ends to objects, so isomorphisms of the homotopy category on points. The
class of an arrow between two objects is the class of the cell of its pinned 1-morphism between
the two pins.

* `BraidedDualizability.FramedPart.lineCell`: cells as simplices of the first direction.
* `BraidedDualizability.FramedPart.linePins`: the paths of the pins there.
* `BraidedDualizability.FramedPart.edgeHom_comp_markedHom`: the class of an arrow.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.HoPoint HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

open Reading

/-- An edge with two paths from its ends is the edge moved along them. -/
theorem edgeHom_comp_of_pathPoint {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    {p q s t : HoPoint hZ} {f : p ⟶ q} (e : (Z _⦋1⦌) _⦋0⦌) {P Q : Δ[1] ⟶ Z _⦋0⦌}
    (hP₀ : intervalVertex 0 ≫ P = SSet.const (edgeSource Z e))
    (hP₁ : intervalVertex 1 ≫ P = SSet.const p.point)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const (edgeTarget Z e))
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q.point)
    (hf : arrow f = ⟨p.point, q.point,
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Z e P Q hP₀ hP₁ hQ₀ hQ₁))⟩)
    (hs : edgeSource Z e = s.point) (ht : edgeTarget Z e = t.point) {u : s ⟶ p} {w : t ⟶ q}
    (hu : arrow u = (pathArrow P).map (constMap Z))
    (hw : arrow w = (pathArrow Q).map (constMap Z)) :
    edgeHom e hs ht ≫ w = u ≫ f := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  obtain rfl : edgeSource Z e = s := hs
  obtain rfl : edgeTarget Z e = t := ht
  have hc : ∀ (x : (Z _⦋0⦌) _⦋0⦌) i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  let g : (⟨edgeSource Z e⟩ : HoPoint hZ) ⟶ ⟨edgeTarget Z e⟩ := edgeHom e rfl rfl
  have hf' : f = mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ g :=
    arrow_injective (hf.trans (congrArg (fun c => (⟨p.point, q.point, c⟩ : HoArrow Z))
      (mapSpace.pathEquiv_mk_ofEdge Z e P Q hP₀ hP₁ hQ₀ hQ₁).symm))
  have hfix : mapSpace.pathEquiv Z (SSet.const (edgeSource Z e)) (SSet.const (edgeTarget Z e))
      (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) g = g :=
    Bridge.pathEquiv_mk_point Z (SSet.const e) (SSet.comp_const _ _) (SSet.comp_const _ _)
      rfl rfl rfl rfl _ _ (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm
      (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1)
  have kl := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z e)) P Q
    (hc _ 0) (hc _ 1) hP₀ hP₁ hQ₀ hQ₁ _ g _).1 (isComposite_idPoint_left Z (hZ.1 0) _))
  have kr := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z e))
    (SSet.const (edgeTarget Z e)) Q (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) hQ₀ hQ₁ g _ _).1
      (isComposite_idPoint_right Z (hZ.1 0) _))
  rw [hfix] at kr
  rw [FFT.eq_pathEquiv_of_arrow_eq P hP₀ hP₁ u hu, FFT.eq_pathEquiv_of_arrow_eq Q hQ₀ hQ₁ w hw,
    hf']
  exact kr.trans kl.symm

/-- The arrow of a path, in any universe, is that of its point of the space of paths. -/
theorem pathSpaceArrow_of_path {K : SSet.{v}} [SSet.KanComplex K] (S : Δ[1] ⟶ K) :
    pathSpaceArrow (SSet.yonedaEquiv (pathSpace.ofHom S)) = pathArrow S := by
  have hconst : ∀ c : K _⦋0⦌, pathArrow (SSet.const c : Δ[1] ⟶ K) = HoArrow.id c := by
    intro c
    have key : ∀ (x y : K _⦋0⦌) (_ : x = c) (_ : y = c) (h₀ : intervalVertex 0 ≫
          (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
        (h₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
        (k₀ : intervalVertex 0 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const x)
        (k₁ : intervalVertex 1 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const y),
        (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) x
          (SSet.const x) (SSet.const c) h₀ h₁ k₀ k₁))⟩ : HoArrow (constSimplicialSpace K)) =
            HoArrow.id c := by
      rintro x y rfl rfl h₀ h₁ k₀ k₁
      exact mk_pathPoint_eq_id _ _ _ h₀ h₁
    have e : ∀ i, pathEnd (SSet.const c : Δ[1] ⟶ K) i = c := fun i =>
      (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)
    exact key _ _ (e 0) (e 1) _ _ _ _
  let Γ : Δ[1] ⟶ pathSpace K := MonoidalClosed.curry (intervalMin ≫ S)
  let Q := SSet.yonedaEquiv (pathSpace.ofHom S)
  have hev₀ : (pathSpace.ev K 0).app (op ⦋0⦌) Q = pathEnd S 0 :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (pathSpace.ofHom_ev S 0))
  have h₀ : Γ ≫ pathSpace.ev K 0 = SSet.const (pathEnd S 0) := by
    rw [curry_comp_ev, reassoc_of% lift_const_zero_id_intervalMin,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (pathEnd S 0),
      ← eq_const_yonedaEquiv, ← Category.assoc, SSet.comp_const]
  have h₁ : Γ ≫ pathSpace.ev K 1 = S := by
    rw [curry_comp_ev, reassoc_of% lift_const_one_id_intervalMin]
  have e : pathArrow Γ = (existsUnique_arrow_from_const Q).exists.choose := by
    refine (existsUnique_arrow_from_const Q).unique ⟨?_,
      congrArg SSet.yonedaEquiv (pathSpace.vertex_one_comp_curry_intervalMin S), ?_⟩
      (existsUnique_arrow_from_const Q).exists.choose_spec
    · rw [hev₀]
      exact (congrArg SSet.yonedaEquiv (pathSpace.vertex_zero_comp_curry_intervalMin S)).trans
        (SSet.yonedaEquiv_comp _ _)
    · rw [pathArrow_map, h₀, hconst, hev₀]
  rw [pathSpaceArrow, ← e, pathArrow_map, h₁]

/-- The arrow of a path of a point of the space of paths is invertible. -/
theorem isIso_of_arrow_eq_pathSpaceArrow {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    [SSet.KanComplex (Z _⦋0⦌)] {p q : HoPoint hZ} {f : p ⟶ q} (R : (pathSpace (Z _⦋0⦌)) _⦋0⦌)
    (hf : arrow f = (pathSpaceArrow R).map (constMap Z)) : IsIso f := by
  refine IsPath.isIso ⟨pathSpaceArrow R, ?_, ?_, hf.symm⟩
  · exact (congrArg (·.src) hf).trans (constMap_app_zero_apply Z _) |>.symm
  · exact (congrArg (·.tgt) hf).trans (constMap_app_zero_apply Z _) |>.symm

/-- The cell of a restricted point of a homotopy fibre product of diagrams. -/
theorem path_map_hoPullbackFunctor_fst {I : Type*} [Category I] {F G H : I ⥤ SSet.{v}} (f : F ⟶ H)
    (g : G ⟶ H) {i i' : I} (φ : i ⟶ i') (x : (hoPullback (f.app i) (g.app i)) _⦋0⦌) :
    (hoPullback.fst (f.app i') (g.app i')).app (op ⦋0⦌)
        (((hoPullbackFunctor f g).map φ).app (op ⦋0⦌) x) =
      (F.map φ).app (op ⦋0⦌) ((hoPullback.fst (f.app i) (g.app i)).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (hoPullback.map_fst (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm
      (g.naturality φ).symm)

/-- The path of a point with an edge and two paths. -/
theorem yoneda_comp_path {Z : SimplicialObject SSet.{v}} {x y : (Z _⦋0⦌) _⦋0⦌}
    (e : (Z _⦋1⦌) _⦋0⦌) (P Q : Δ[1] ⟶ Z _⦋0⦌)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const (edgeSource Z e))
    (hP₁ : intervalVertex 1 ≫ P = SSet.const x)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const (edgeTarget Z e))
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const y) :
    (hoPullback.path _ _).app (op ⦋0⦌)
        (SSet.yonedaEquiv (mapSpace.pathPoint Z e P Q hP₀ hP₁ hQ₀ hQ₁)) =
      SSet.yonedaEquiv (pathSpace.ofHom (lift P Q)) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.mk_path _ _ _ _ _))

variable {n : ℕ}

/-- The index of the first direction is that of the cells with no second entry. -/
theorem lineIndex_eq (n : ℕ) (a : SimplexCategory) :
    (sliceFunctor 0 (zeroIndex (n + 2))).obj a = cellIndex n a ⦋0⦌ :=
  funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

/-- Maps into the index of cells with no second entry are determined by their first entry. -/
theorem hom_cellIndex_zero_ext {K : Fin (n + 2) → SimplexCategory} {a : SimplexCategory}
    {f g : K ⟶ cellIndex n a ⦋0⦌} (h : f 0 = g 0) : f = g :=
  funext fun i => Fin.cases h
    (fun j => Fin.cases (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)
      (fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) j) i

variable (X : NUpleSimplicialSpace.{v} (n + 2))

/-- A cell with no second entry, in the first direction. -/
def lineCell (a : ℕ) : ((X.cells 1) _⦋a⦌) _⦋0⦌ ⟶ (X.slice 0 (zeroIndex (n + 2))) _⦋a⦌ :=
  X.map (eqToHom (lineIndex_eq n ⦋a⦌)).op

/-- The cells in the first direction commute with simplicial operators. -/
theorem lineCell_naturality {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    ((X.cells 1).map θ.op).app (op ⦋0⦌) ≫ lineCell X b =
      lineCell X a ≫ (X.slice 0 (zeroIndex (n + 2))).map θ.op := by
  refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
  refine congrArg (fun f => X.map (Quiver.Hom.op f)) (hom_cellIndex_zero_ext ?_)
  change (eqToHom (lineIndex_eq n ⦋b⦌)) 0 ≫ θ = θ ≫ (eqToHom (lineIndex_eq n ⦋a⦌)) 0
  simp only [CategoryTheory.Functor.eqToHom_proj]
  exact (Category.id_comp θ).trans (Category.comp_id θ).symm

/-- The paths of pins, in the first direction. -/
def linePins : ((pinned (X.cells 1)) _⦋0⦌) _⦋0⦌ ⟶
    pathSpace ((X.slice 0 (zeroIndex (n + 2))) _⦋0⦌) :=
  pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map
    (vertexPower.π (op ⦋0⦌) (((X.cells 1) _⦋0⦌) _⦋0⦌) (0 : Fin 1) ≫ lineCell X 0)

variable {X}

/-- The path of the pin of a vertex of a pinned cell. -/
theorem levelMap_comp_linePins {a : ℕ} (v : Fin (a + 1)) :
    vertexApp (pinned (X.cells 1)) (op ⦋a⦌) (op ⦋0⦌) v ≫ linePins X =
      pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map
        (vertexPower.π (op ⦋a⦌) (((X.cells 1) _⦋0⦌) _⦋0⦌) v ≫ lineCell X 0) := by
  rw [linePins, (ihom Δ[1]).map_comp, (ihom Δ[1]).map_comp, reassoc_of% vertexApp_pinsApp]

section Class

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 2)} (hT : IsSymmetricMonoidalComplete T)
  {m : ℕ} [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

omit [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)] in
/-- The objects under the arrows and between them, in the first direction. -/
theorem toZero_comp_lineCell (a : ℕ) :
    ((T.obj m).curry.obj (op ⦋a⦌)).map (toZero ((onePlace n).obj ⦋0⦌)).op ≫
        (cellsLevel (T.obj m) (op ⦋a⦌)).app (op ⦋0⦌) ≫ lineCell (T.obj m) a =
      (eqToHom (slice_zero_zeroIndex (T.obj m)).symm).app (op ⦋a⦌) := by
  have h : (sliceFunctor (0 : Fin (n + 2)) (zeroIndex (n + 2))).obj ⦋a⦌ =
      (consFunctor (n + 1)).obj (⦋a⦌, zeroIndex (n + 1)) :=
    congrArg (fun F : SimplexCategory ⥤ (Fin (n + 2) → SimplexCategory) => F.obj ⦋a⦌)
      sliceFunctor_zero_zeroIndex
  refine Eq.trans (b := (T.obj m).map (eqToHom h).op) ?_ ?_
  · refine (congrArg (_ ≫ ·) ((T.obj m).map_comp _ _).symm).trans
      (((T.obj m).map_comp _ _).symm.trans
      (congrArg (fun f => (T.obj m).map (Quiver.Hom.op f)) ?_))
    refine funext fun i => Fin.cases ?_ (fun j => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) i
    show ((eqToHom (lineIndex_eq n ⦋a⦌)) 0 ≫ 𝟙 ⦋a⦌) ≫ 𝟙 ⦋a⦌ = (eqToHom h) 0
    simp only [CategoryTheory.Functor.eqToHom_proj, Category.comp_id]
    rfl
  · rw [eqToHom_app, eqToHom_op, eqToHom_map]
    rfl

omit [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)] in
/-- The components of the pinned edge of an arrow between two objects. -/
theorem lineCell_and_linePins_pinHom (x y : (T.obj m).Obj)
    (z : (((T.obj m).homSpace x y).obj (op (zeroIndex (n + 1)))) _⦋0⦌) :
    let p := ((pinHom (T.obj m) x y).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((T.obj m).homSpace x y).map (toZero ((onePlace n).obj ⦋0⦌)).op).app (op ⦋0⦌) z)
    (lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _) p) =
        ((eqToHom (slice_zero_zeroIndex (T.obj m)).symm).app (op ⦋1⦌)).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) z) ∧
      ∀ v : Fin 2, (linePins (T.obj m)).app (op ⦋0⦌)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) p) =
        ((ihom Δ[1]).map ((![fst _ _, snd _ _] : Fin 2 → _) v ≫
          (eqToHom (slice_zero_zeroIndex (T.obj m)).symm).app (op ⦋0⦌))).app (op ⦋0⦌)
            ((hoPullback.path _ _).app (op ⦋0⦌) z) := by
  let X := T.obj m
  let t₀ := toZero ((onePlace n).obj ⦋0⦌)
  refine ⟨?_, fun v => ?_⟩
  · refine Eq.trans (b := (lineCell X 1).app (op ⦋0⦌)
      (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((X.curry.obj (op ⦋1⦌)).map t₀.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) z))))
      ?_ (congrFun (congrArg (fun f : (X.curry.obj (op ⦋1⦌)).obj (op (zeroIndex (n + 1))) ⟶
        (X.slice 0 (zeroIndex (n + 2))) _⦋1⦌ => (fun q => f.app (op ⦋0⦌) q))
          (toZero_comp_lineCell (T := T) (m := m) 1)) _)
    refine congrArg ((lineCell X 1).app (op ⦋0⦌)) ?_
    refine ((congrArg (fun f => f.app (op ⦋0⦌)
        (((X.homSpace x y).map t₀.op).app (op ⦋0⦌) z)) (hoPullback.map_fst _ _ _
      (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X x y)))) :).trans ?_
    exact congrArg (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
      (path_map_hoPullbackFunctor_fst _ _ t₀.op z)
  · let R := (hoPullback.path _ _).app (op ⦋0⦌) z
    let Ce := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    let π := vertexPower.π (op ⦋1⦌) (((X.cells 1) _⦋0⦌) _⦋0⦌) v ≫ lineCell X 0
    let H := (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map t₀.op
    let W := (X.homSpace x y).map t₀.op
    refine (congrArg (fun f => f.app (op ⦋0⦌) (((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌)
      (W.app (op ⦋0⦌) z))) (levelMap_comp_linePins (X := X) v) :).trans ?_
    refine (congrArg (((ihom Δ[1]).map π).app (op ⦋0⦌))
      ((congrArg (fun f => f.app (op ⦋0⦌) (W.app (op ⦋0⦌) z)) (hoPullback.map_path _ _ _
        (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X))
        (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X x y))) :).trans
          (congrArg (((ihom Δ[1]).map ((endsBack X).app (op ⦋0⦌))).app (op ⦋0⦌))
            (path_map_hoPullbackFunctor _ _ t₀.op z)))).trans ?_
    refine Eq.trans (b := ((ihom Δ[1]).map (H ≫ (endsBack X).app (op ⦋0⦌) ≫ π)).app (op ⦋0⦌)
      ((hoPullback.path _ _).app (op ⦋0⦌) z)) ?_ ?_
    · rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      rfl
    · refine congrArg (fun f => ((ihom Δ[1]).map f).app (op ⦋0⦌) _) ?_
      refine (congrArg (H ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ lineCell X 0) (vertexPower.lift_π (a := op ⦋1⦌) _ v)))).trans ?_
      rw [← toZero_comp_lineCell (T := T) (m := m) 0]
      fin_cases v <;> rfl

/-- **The class of an arrow is its cell between the paths of its pins.** -/
theorem edgeHom_comp_markedHom {x y : (T.obj m).Obj} (g : ((T.obj m).homSpace x y).Obj)
    {s t : gammaLevel (hoPointsDiagram hT.1) m}
    (hs : edgeSource _ ((lineCell (T.obj m) 1).app (op ⦋0⦌)
      (mapPoint (pinnedι _) ((markedHom (hT.2 m) x y).obj (hoCat.mk g)).edge)) = s.point)
    (ht : edgeTarget _ ((lineCell (T.obj m) 1).app (op ⦋0⦌)
      (mapPoint (pinnedι _) ((markedHom (hT.2 m) x y).obj (hoCat.mk g)).edge)) = t.point)
    {u : s ⟶ (hoPointsFunctor hT m).obj (hoCat.mk x)}
    {w : t ⟶ (hoPointsFunctor hT m).obj (hoCat.mk y)}
    (hu : arrow u = (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
      (startOf ((markedHom (hT.2 m) x y).obj (hoCat.mk g)).edge))).map (constMap _))
    (hw : arrow w = (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
      (endOf ((markedHom (hT.2 m) x y).obj (hoCat.mk g)).edge))).map (constMap _)) :
    edgeHom _ hs ht ≫ w = u ≫ (hoPointsFunctor hT m).map (hoCat.homMk g) := by
  let X := T.obj m
  let p := ((markedHom (hT.2 m) x y).obj (hoCat.mk g)).edge
  let Ψ := eqToHom (slice_zero_zeroIndex X).symm
  let k : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌ := g
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, hk⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm k)
  have hk' : k = SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice e P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hk
  have hpin : p = ((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((X.homSpace x y).map (toZero ((onePlace n).obj ⦋0⦌)).op).app (op ⦋0⦌) k) :=
    edge_markedHom (hT.2 m) g
  obtain ⟨hfst, hpath⟩ := lineCell_and_linePins_pinHom (T := T) (m := m) x y k
  have hc : (lineCell X 1).app (op ⦋0⦌) (mapPoint (pinnedι _) p) =
      (Ψ.app (op ⦋1⦌)).app (op ⦋0⦌) e := by
    rw [hpin]
    refine hfst.trans (congrArg ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) ?_)
    rw [hk']
    exact ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _))).trans (SSet.yonedaEquiv_const e)
  have hv : ∀ v : Fin 2, (linePins X).app (op ⦋0⦌) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) p) =
      SSet.yonedaEquiv (pathSpace.ofHom ((![P, Q] : Fin 2 → _) v ≫ Ψ.app (op ⦋0⦌))) := by
    intro v
    rw [hpin]
    refine (hpath v).trans ?_
    rw [hk']
    refine (congrArg (((ihom Δ[1]).map ((![fst _ _, snd _ _] : Fin 2 → _) v ≫
      Ψ.app (op ⦋0⦌))).app (op ⦋0⦌)) (yoneda_comp_path e P Q hP₀ hP₁ hQ₀ hQ₁)).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    fin_cases v
    · exact lift_fst_assoc _ _ _
    · exact lift_snd_assoc _ _ _
  have harr : arrow ((hoPointsFunctor hT m).map (hoCat.homMk g)) =
      (HoArrow.map Ψ ⟨X.objZero x, X.objZero y, SSet.π₀.mk (SSet.yonedaEquiv
        (mapSpace.pathPoint X.zeroSlice e P Q hP₀ hP₁ hQ₀ hQ₁))⟩) := by
    refine (arrow_map _ _).trans (congrArg (HoArrow.map Ψ) ?_)
    rw [toPoints_map_homMk, ← hk']
    rfl
  have hends : ∀ (i : Fin 2) {R : Δ[1] ⟶ X.zeroSlice _⦋0⦌} {z : (X.zeroSlice _⦋0⦌) _⦋0⦌},
      intervalVertex i ≫ R = SSet.const z →
        intervalVertex i ≫ R ≫ Ψ.app (op ⦋0⦌) = SSet.const ((Ψ.app (op ⦋0⦌)).app (op ⦋0⦌) z) :=
    fun i R z h => by rw [reassoc_of% h, SSet.const_comp]
  have hend' : ∀ (i : Fin 2), (Ψ.app (op ⦋0⦌)).app (op ⦋0⦌)
      ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e) =
        ((X.slice 0 (zeroIndex (n + 2))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
          ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌) e) := fun i =>
    congrArg (fun f => f.app (op ⦋0⦌) e) (Ψ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  have hP := pathSpaceArrow_of_path (P ≫ Ψ.app (op ⦋0⦌))
  have hQ := pathSpaceArrow_of_path (Q ≫ Ψ.app (op ⦋0⦌))
  have h₀ := (levelMap_ends p).1
  have h₁ := (levelMap_ends p).2
  have hv₀ := hv 0
  have hv₁ := hv 1
  simp only [Matrix.cons_val_zero] at hv₀
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv₁
  rw [h₀] at hv₀
  rw [h₁] at hv₁
  have key : ∀ {e' : ((X.slice 0 (zeroIndex (n + 2))) _⦋1⦌) _⦋0⦌}
      (_ : e' = (Ψ.app (op ⦋1⦌)).app (op ⦋0⦌) e) (hs' : edgeSource _ e' = s.point)
      (ht' : edgeTarget _ e' = t.point),
      edgeHom e' hs' ht' ≫ w = u ≫ (hoPointsFunctor hT m).map (hoCat.homMk g) := by
    rintro _ rfl hs' ht'
    refine edgeHom_comp_of_pathPoint _ ((hends 0 hP₀).trans (congrArg SSet.const (hend' 0)))
      (hends 1 hP₁) ((hends 0 hQ₀).trans (congrArg SSet.const (hend' 1))) (hends 1 hQ₁)
      (harr.trans ?_) hs' ht' ?_ ?_
    · exact HoArrow.map_mk_pathPoint Ψ rfl rfl _ _ _ _ _ _ _
    · rw [← hv₀] at hP
      exact hu.trans (congrArg (HoArrow.map (constMap _)) hP)
    · rw [← hv₁] at hQ
      exact hw.trans (congrArg (HoArrow.map (constMap _)) hQ)
  exact key hc hs ht

end Class

end BraidedDualizability.FramedPart

end
