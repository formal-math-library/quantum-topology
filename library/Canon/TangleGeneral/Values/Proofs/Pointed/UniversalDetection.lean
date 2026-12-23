import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreOverContractible
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions
import Canon.TangleGeneral.Values.Proofs.Cap.Seam
import Canon.TangleGeneral.Values.Proofs.Pointed.Bottom
import Canon.TangleGeneral.Values.Proofs.Pointed.Plane
import Canon.TangleGeneral.Values.Proofs.Pointed.Projections
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange.Square

/-!
# Universal caps of the based plane are those of the plane

A plane of based loops is the fibre of the plane of the target over its two ends, and each end has
its degenerate loop.  Universal caps of the plane with given left sides form a contractible space,
so those over the base object lie in one component of the fibre.  Hence a based cap is universal as
soon as it is universal in the plane, although based maps remember loops of objects.

## Main definitions

* `TangleGeneral.Values.basedPlaneIncl j X x`: the based plane in the plane.

## Main results

* `TangleGeneral.Values.mk_mem_capClasses_of_fibre`
* `TangleGeneral.Values.mk_mem_capClasses_basedPlane_iff`: **universal caps of the based plane.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner cornerLeft)
open CobordismGeneral.Values (componentsImage consIndex)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

/-- **One component of a fibre.**  If a fibration, on a connected space over it, factors through a
contractible Kan complex, the points of that space over one point of it lie in one component of
the fibre. -/
theorem mk_eq_of_factor {K P B M : SSet.{0}} [SSet.KanComplex M]
    (hM : Canon.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from M))
    (p : P ⟶ B) [Fibration p] (g : K ⟶ P) (q : K ⟶ M) (r : M ⟶ B) (w : g ≫ p = q ≫ r)
    {k k' : K _⦋0⦌} (hk : SSet.π₀.mk k = SSet.π₀.mk k') {m : M _⦋0⦌}
    (hm : q.app _ k = m) (hm' : q.app _ k' = m) {b : B _⦋0⦌} {F : SSet.{0}} {i : F ⟶ P}
    (sq : IsPullback i (SSet.stdSimplex.isTerminalObj₀.from F) p (SSet.const b))
    {y y' : F _⦋0⦌} (hy : i.app _ y = g.app _ k) (hy' : i.app _ y' = g.app _ k') :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  have := Canon.fibration_pullback_snd p r
  have hb : r.app _ m = b := by
    have h₁ : SSet.const (X := Δ[0]) (r.app _ m) = SSet.const b := by
      have e := congrArg (SSet.const (X := Δ[0]) y ≫ ·) sq.w
      rwa [← Category.assoc, SSet.const_comp, hy, SSet.const_comp, ← NatTrans.comp_app_apply, w,
        NatTrans.comp_app_apply, hm, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from F) (𝟙 _),
        Category.id_comp] at e
    exact ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)))
  let g' : Δ[0] ⟶ M := SSet.const m
  let j : pullback (pullback.snd p r) g' ⟶ pullback p r := pullback.fst _ _
  have hj : Canon.IsWeakEquivalence j := by
    refine Canon.isWeakEquivalence_of_isPullback_const hM (p := pullback.snd p r) (x := m) ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
      (pullback.snd _ g')]
    exact IsPullback.of_hasPullback _ g'
  let u : K ⟶ pullback p r := pullback.lift g q w
  let o : pullback (pullback.snd p r) g' ⟶ F := sq.lift (j ≫ pullback.fst p r)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pullback.condition, pullback.condition_assoc]
      simp [g', hb])
  have hz : ∀ {l : K _⦋0⦌} {z : F _⦋0⦌}, q.app _ l = m → i.app _ z = g.app _ l →
      ∃ v, j.app _ v = u.app _ l ∧ o.app _ v = z := fun {l z} hl hz ↦ by
    let v : Δ[0] ⟶ pullback (pullback.snd p r) g' := pullback.lift (SSet.const (u.app _ l)) (𝟙 _)
      (by simp [u, g', ← NatTrans.comp_app_apply, pullback.lift_snd, hl])
    refine ⟨SSet.yonedaEquiv v, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    · refine (SSet.yonedaEquiv_comp v o).symm.trans (SSet.yonedaEquiv.symm.injective ?_)
      rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
      refine sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, sq.lift_fst, pullback.lift_fst_assoc, SSet.const_comp,
        SSet.const_comp, hz, ← NatTrans.comp_app_apply, pullback.lift_fst]
  obtain ⟨v, hv, rfl⟩ := hz hm hy
  obtain ⟨v', hv', rfl⟩ := hz hm' hy'
  have e : SSet.π₀.mk v = SSet.π₀.mk v' := hj.bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv, hv', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hk])
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

variable {F P E : Local.Diagram 2}

/-- A pair of maps out of parameters into mapping spaces, as one map into that of the product. -/
def pairMaps {K : SSet.{0}} {W A B : Local.Diagram 2} (a : K ⟶ mapSpace W A)
    (b : K ⟶ mapSpace W B) : K ⟶ mapSpace W (A ⊗ B) where
  app l := ↾fun z ↦ lift (a.app l z) (b.app l z)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    CartesianMonoidalCategory.hom_ext _ _
      ((CartesianMonoidalCategory.lift_fst _ _).trans ((NatTrans.naturality_apply a f z).trans
        ((congrArg (Functor.whiskerLeft W
          ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map f.unop)) ≫ ·)
          (CartesianMonoidalCategory.lift_fst _ _).symm).trans (Category.assoc _ _ _).symm)))
      ((CartesianMonoidalCategory.lift_snd _ _).trans ((NatTrans.naturality_apply b f z).trans
        ((congrArg (Functor.whiskerLeft W
          ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map f.unop)) ≫ ·)
          (CartesianMonoidalCategory.lift_snd _ _).symm).trans (Category.assoc _ _ _).symm)))

/-- Pairs of composites are composition with a pair. -/
theorem pairMaps_postcomp {K : SSet.{0}} {W A B B' : Local.Diagram 2} (g : K ⟶ mapSpace W A)
    (a : A ⟶ B) (b : A ⟶ B') :
    pairMaps (g ≫ mapSpace.postcomp W a) (g ≫ mapSpace.postcomp W b) =
      g ≫ mapSpace.postcomp W (lift a b) :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    change lift (CategoryStruct.comp (g.app l z) a) (CategoryStruct.comp (g.app l z) b) =
      CategoryStruct.comp (g.app l z) (lift a b)
    exact (CartesianMonoidalCategory.comp_lift _ _ _).symm

/-- Maps into the point are unique. -/
theorem mapPoint_subsingleton {W : Local.Diagram 2} {l : SimplexCategoryᵒᵖ}
    (a b : (mapSpace W ((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0])).obj l) : a = b :=
  NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Maps into the point form a point. -/
def mapPointIso (W : Local.Diagram 2) :
    mapSpace W ((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0]) ≅ Δ[0] where
  hom := SSet.stdSimplex.isTerminalObj₀.from _
  inv := SSet.const
    { app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ mapPoint_subsingleton _ _
  inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The universal caps of a plane with given left sides. -/
abbrev capsOver (hP : IsPlane P) (o : (mapSpace (shape cornerLeft).toDiagram P) _⦋0⦌) : SSet.{0} :=
  pullback (SSet.const (X := Δ[0]) o)
    ((componentsSubcomplex _ (capClasses hP)).ι ≫
      mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P)

/-- They are contractible when they exist and the plane has adjointable edges. -/
theorem isWeakEquivalence_capsOver (hP : IsPlane P)
    (hadj : ∀ f, CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 P) f)
    (o : (mapSpace (shape cornerLeft).toDiagram P) _⦋0⦌)
    (ho : SSet.π₀.mk o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P) '' capClasses hP) :
    Fibration (pullback.fst (SSet.const (X := Δ[0]) o)
        ((componentsSubcomplex _ (capClasses hP)).ι ≫
          mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P)) ∧
      Canon.IsWeakEquivalence
        (SSet.stdSimplex.isTerminalObj₀.from (capsOver hP o)) := by
  have := Canon.mapSpace.kanComplex hP.fibrant (X := (shape cornerLeft).toDiagram)
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerLeft_le_pairCorner) hP.fibrant
  have := Canon.fibration_componentsSubcomplex_ι
    (mapSpace (shape pairCorner).toDiagram P) (capClasses hP)
  refine ⟨Canon.fibration_pullback_fst _ _, ?_⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (pullback.fst _ _)]
  exact CobordismLow.Local.isWeakEquivalence_pullback_fst_of_componentsLift _ _
    (fun z ↦ by rwa [const_app_vertex]) _ (isWeakEquivalence_capClasses_left hP hadj)

/-- A map of planes carries the universal caps over left sides to those over their image. -/
def capsOverMap {hP : IsPlane P} {hE : IsPlane E} (φ : P ⟶ E)
    (o : (mapSpace (shape cornerLeft).toDiagram P) _⦋0⦌)
    (o' : (mapSpace (shape cornerLeft).toDiagram E) _⦋0⦌)
    (h : (mapSpace.postcomp _ φ).app _ o = o') : capsOver hP o ⟶ capsOver hE o' :=
  pullback.map _ _ _ _ (𝟙 _)
    (componentsLift (capClasses hE)
      ((componentsSubcomplex _ (capClasses hP)).ι ≫ mapSpace.postcomp _ φ) fun z ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact π₀_mk_postcomp_mem_capClasses φ hE
          (Canon.π₀_mk_mem_of_componentsSubcomplex _ z))
    (mapSpace.postcomp _ φ) (by rw [Category.id_comp, SSet.const_comp, h])
    (by rw [Category.assoc, mapSpace_precomp_postcomp, Canon.componentsLift_ι_assoc, Category.assoc])

variable {ι : F ⟶ P} {p : P ⟶ E} {t : F ⟶ (Functor.const _).obj Δ[0]}
  {pt : (Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ E} {e₀ e₁ : E ⟶ P}
  {r : P ⊗ P ⟶ E}

/-- **Universal caps of a fibre.**  Let a plane be the fibre of a plane with adjointable edges
over a point of a retract of its square.  A cap of the fibre over left sides under a universal one
is universal as soon as it is universal in the plane. -/
theorem mk_mem_capClasses_of_fibre (hF : IsPlane F) (hP : IsPlane P)
    (hadj : ∀ f, CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 P) f)
    (sq : IsPullback ι t p pt) (hp : Fibration (mapSpace.postcomp (shape pairCorner).toDiagram p))
    (hr : lift (p ≫ e₀) (p ≫ e₁) ≫ r = p)
    (y : (mapSpace (shape pairCorner).toDiagram F) _⦋0⦌)
    (hleft : SSet.π₀.mk ((mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F).app _ y) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F) '' capClasses hF)
    (hy : SSet.π₀.mk ((mapSpace.postcomp _ ι).app _ y) ∈ capClasses hP) :
    SSet.π₀.mk y ∈ capClasses hF := by
  have := Canon.mapSpace.kanComplex hF.fibrant (X := (shape cornerLeft).toDiagram)
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerLeft_le_pairCorner) hF.fibrant
  obtain ⟨c, hc, hcy⟩ := hleft
  obtain ⟨y₁, rfl, hy₁⟩ := DimensionOne.exists_mk_eq_and_app_eq _ c hcy
  suffices h : SSet.π₀.mk y = SSet.π₀.mk y₁ by rwa [h]
  let o := (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P).app _
    ((mapSpace.postcomp _ ι).app _ y)
  have hK := isWeakEquivalence_capsOver hP hadj o ⟨_, hy, SSet.mapπ₀_mk _ _⟩
  let φ : Fin 2 → (P ⟶ P) := ![p ≫ e₀, p ≫ e₁]
  let o' : Fin 2 → _ := fun v ↦ (mapSpace.postcomp (shape cornerLeft).toDiagram (φ v)).app _ o
  have hK' : ∀ v, Fibration (pullback.fst (SSet.const (X := Δ[0]) (o' v))
      ((componentsSubcomplex _ (capClasses hP)).ι ≫
        mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P)) ∧ _ := fun v ↦
    isWeakEquivalence_capsOver hP hadj (o' v) ⟨_, π₀_mk_postcomp_mem_capClasses (φ v) hP hy, by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← mapSpace_precomp_postcomp,
        NatTrans.comp_app_apply]⟩
  have := (hK' 0).1
  have := (hK' 1).1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  have : SSet.KanComplex (capsOver hP (o' 0)) := isFibrant_of_fibration (pullback.fst _ _)
  have : SSet.KanComplex (capsOver hP (o' 1)) := isFibrant_of_fibration (pullback.fst _ _)
  let g : capsOver hP o ⟶ mapSpace (shape pairCorner).toDiagram P :=
    pullback.snd _ _ ≫ (componentsSubcomplex _ (capClasses hP)).ι
  let m : ∀ v, capsOver hP o ⟶ capsOver hP (o' v) := fun v ↦ capsOverMap (φ v) o (o' v) rfl
  let q : capsOver hP o ⟶ capsOver hP (o' 0) ⊗ capsOver hP (o' 1) := lift (m 0) (m 1)
  let g' : ∀ v, capsOver hP (o' v) ⟶ mapSpace (shape pairCorner).toDiagram P := fun v ↦
    pullback.snd _ _ ≫ (componentsSubcomplex _ (capClasses hP)).ι
  have hm : ∀ v, m v ≫ g' v = g ≫ mapSpace.postcomp _ (φ v) := fun v ↦ by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    rw [Category.assoc, Canon.componentsLift_ι, Category.assoc]
  have hM : Canon.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (capsOver hP (o' 0) ⊗ capsOver hP (o' 1))) := by
    have : IsIso (fst (capsOver hP (o' 0)) (Δ[0] : SSet.{0})) :=
      ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _), CartesianMonoidalCategory.hom_ext _ _
        (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
      ((capsOver hP (o' 0) ◁ SSet.stdSimplex.isTerminalObj₀.from (capsOver hP (o' 1))) ≫
        fst _ _ ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
    exact ((hK' 1).2.whiskerLeft _).comp ((Canon.IsWeakEquivalence.of_isIso _).comp (hK' 0).2)
  have := HigherCat.kanComplex_tensor (capsOver hP (o' 0)) (capsOver hP (o' 1))
  let z : ∀ w : (mapSpace (shape pairCorner).toDiagram F) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.postcomp _ ι).app _ w) ∈ capClasses hP →
      (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F).app _ w =
        (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F).app _ y →
      ∃ k : (capsOver hP o) _⦋0⦌, g.app _ k = (mapSpace.postcomp _ ι).app _ w := fun w hw e ↦ by
    let w' : Δ[0] ⟶ componentsSubcomplex _ (capClasses hP) :=
      componentsLift _ (SSet.const ((mapSpace.postcomp _ ι).app _ w)) fun _ ↦ by
        rwa [const_app_vertex]
    refine ⟨SSet.yonedaEquiv (pullback.lift (f := SSet.const (X := Δ[0]) o) (𝟙 _) w' ?_), ?_⟩
    · rw [Category.id_comp, Canon.componentsLift_ι_assoc, SSet.const_comp]
      refine congrArg SSet.const ?_
      simp only [o, ← NatTrans.comp_app_apply, ← mapSpace_precomp_postcomp]
      simp only [NatTrans.comp_app_apply, e]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd_assoc, Canon.componentsLift_ι,
        SSet.yonedaEquiv_const]
  obtain ⟨k, hk⟩ := z y hy rfl
  obtain ⟨k₁, hk₁⟩ := z y₁ (by
    rw [← SSet.mapπ₀_mk]
    exact π₀_mk_postcomp_mem_capClasses ι hP hc) hy₁
  have hfac : g ≫ mapSpace.postcomp _ p =
      q ≫ pairMaps (fst _ _ ≫ g' 0) (snd _ _ ≫ g' 1) ≫ mapSpace.postcomp _ r := by
    have h : q ≫ pairMaps (fst _ _ ≫ g' 0) (snd _ _ ≫ g' 1) =
        pairMaps (g ≫ mapSpace.postcomp _ (φ 0)) (g ≫ mapSpace.postcomp _ (φ 1)) := by
      rw [← hm 0, ← hm 1]
      rfl
    rw [reassoc_of% h, reassoc_of% (pairMaps_postcomp g (φ 0) (φ 1)),
      ← Canon.mapSpace.postcomp_comp]
    exact congrArg (g ≫ mapSpace.postcomp _ ·) hr.symm
  have hone : ∀ w w' : (mapSpace (shape pairCorner).toDiagram F) _⦋0⦌,
      ∀ k k' : (capsOver hP o) _⦋0⦌, g.app _ k = (mapSpace.postcomp _ ι).app _ w →
      g.app _ k' = (mapSpace.postcomp _ ι).app _ w' → ∀ v, (m v).app _ k = (m v).app _ k' := by
    intro w w' k k' hw hw' v
    have hι : ι ≫ φ v = t ≫ pt ≫ ![e₀, e₁] v := by
      fin_cases v <;> simp [φ, sq.w_assoc]
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    refine (cancel_mono (componentsSubcomplex _ (capClasses hP)).ι).1 ?_
    simp only [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    refine congrArg SSet.const ?_
    have e : ∀ (w : (mapSpace (shape pairCorner).toDiagram F) _⦋0⦌) (k : (capsOver hP o) _⦋0⦌),
        g.app _ k = (mapSpace.postcomp _ ι).app _ w → (g' v).app _ ((m v).app _ k) =
          (mapSpace.postcomp _ (pt ≫ ![e₀, e₁] v)).app _ ((mapSpace.postcomp _ t).app _ w) := by
      intro w k hw
      rw [← NatTrans.comp_app_apply, hm, NatTrans.comp_app_apply, hw, ← NatTrans.comp_app_apply,
        ← Canon.mapSpace.postcomp_comp, hι, Canon.mapSpace.postcomp_comp, NatTrans.comp_app_apply]
    refine (e w k hw).trans ((congrArg _ ?_).trans (e w' k' hw').symm)
    exact mapPoint_subsingleton _ _
  let c : (mapSpace (shape pairCorner).toDiagram
      ((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0])) _⦋0⦌ :=
    (mapPointIso _).inv.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hpt : (mapPointIso _).inv ≫ mapSpace.postcomp (shape pairCorner).toDiagram pt =
      SSet.const (X := Δ[0]) ((mapSpace.postcomp _ pt).app _ c) := by
    rw [← SSet.const_comp]
    refine congrArg (· ≫ _) (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
    exact mapPoint_subsingleton _ _
  refine mk_eq_of_factor hM (mapSpace.postcomp _ p) g q _ hfac (k := k) (k' := k₁) ?_
    (m := q.app _ k) rfl ?_ (b := (mapSpace.postcomp _ pt).app _ c) ?_ hk.symm hk₁.symm
  · exact hK.2.bijective_mapπ₀.1 (Subsingleton.elim _ _)
  · exact Prod.ext (hone y y₁ k k₁ hk hk₁ 0).symm (hone y y₁ k k₁ hk hk₁ 1).symm
  · refine (Canon.mapSpace.isPullback_postcomp sq _).of_iso (Iso.refl _) (Iso.refl _)
      (mapPointIso _) (Iso.refl _) (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      ?_
    rw [← hpt, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]

/-! ### The based plane -/

/-- Composition with the plane of an injective fibration is a Kan fibration. -/
theorem fibration_postcomp_plane {j : ℕ} {C C' : Local.Diagram (j + 2)} {f : C ⟶ C'}
    (hf : Canon.IsInjectiveFibration f) (W : Local.Diagram 2) :
    Fibration (mapSpace.postcomp W (Functor.whiskerLeft (planeIndex j).op f)) := by
  have := hf.fibration_postcomp ((cube j).obj W)
  rw [show mapSpace.postcomp W (Functor.whiskerLeft (planeIndex j).op f) = (cubeMaps j W C).inv ≫
      mapSpace.postcomp _ f ≫ (cubeMaps j W C').hom by
    rw [cubeMaps_postcomp, Iso.inv_hom_id_assoc]]
  infer_instance

/-- A product of retracts is a retract. -/
theorem lift_retract {Q A B Q' : Local.Diagram 2} (p : Q ⟶ A ⊗ B) (e : A ⟶ Q') (e' : B ⟶ Q')
    (d : Q' ⟶ A) (d' : Q' ⟶ B) (h : e ≫ d = 𝟙 A) (h' : e' ≫ d' = 𝟙 B) :
    lift (p ≫ fst A B ≫ e) (p ≫ snd A B ≫ e') ≫ lift (fst _ _ ≫ d) (snd _ _ ≫ d') = p :=
  CartesianMonoidalCategory.hom_ext _ _
    (by simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst_assoc, h, Category.comp_id])
    (by simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc, h', Category.comp_id])

/-- Maps of planes keep left sides under universal caps. -/
theorem mk_mem_image_postcomp (φ : F ⟶ P) (hF : IsPlane F) (hP : IsPlane P)
    (y : (mapSpace (shape pairCorner).toDiagram F) _⦋0⦌)
    (hy : SSet.π₀.mk ((mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F).app _ y) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) F) '' capClasses hF) :
    SSet.π₀.mk ((mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P).app _
        ((mapSpace.postcomp _ φ).app _ y)) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) P) '' capClasses hP := by
  obtain ⟨c, hc, hcy⟩ := hy
  refine ⟨SSet.mapπ₀ (mapSpace.postcomp _ φ) c, π₀_mk_postcomp_mem_capClasses φ hP hc, ?_⟩
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hcy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← mapSpace_precomp_postcomp,
    NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, hcy, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    mapSpace_precomp_postcomp, NatTrans.comp_app_apply]

/-- The degenerate edges of the first direction. -/
abbrev degenerateMap {n : ℕ} (X : Local.Diagram (n + 1)) :
    (consIndex ⦋0⦌ n).op ⋙ X ⟶ (consIndex ⦋1⦌ n).op ⋙ X :=
  Functor.whiskerRight (NatTrans.op (Functor.whiskerRight
    ({ app := fun K ↦ ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 K) :
          ((⦋1⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, K))
       naturality := fun _ _ _ ↦ Prod.ext
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) } :
      Prod.sectR ⦋1⦌ (Fin n → SimplexCategory) ⟶ Prod.sectR ⦋0⦌ (Fin n → SimplexCategory))
    (consFunctor n))) X

/-- A degenerate edge has its vertex at both ends. -/
theorem degenerateMap_endMap {n : ℕ} (X : Local.Diagram (n + 1)) (v : Fin 2) :
    degenerateMap X ≫ endMap X v = 𝟙 _ := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  change X.map _ ≫ X.map _ = _
  rw [← X.map_comp]
  refine Eq.trans ?_ (X.map_id _)
  refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  induction i using Fin.cases with
  | zero => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  | succ i => exact Category.comp_id (𝟙 (K.unop i))

/-- **The based plane in the plane.** -/
def basedPlaneIncl (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    basedPlane j X x ⟶ plane j X :=
  match j, X, x with
  | 0, X, _ => 𝟙 X
  | j + 1, X, x => basedPlaneIncl j (loopFibre X x) (loopPoint X x) ≫
      Functor.whiskerLeft (planeIndex j).op (loopSub X x).ι

/-- **A based cap is universal as soon as it is universal in the plane**, over left sides under
a universal one. -/
theorem mk_mem_capClasses_basedPlane (j : ℕ) {X : Local.Diagram (j + 2)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1)))
    (hA : ∀ f, CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 (plane j X)) f)
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hleft : SSet.π₀.mk
        ((mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (basedPlane j X x)).app _ y) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) _) ''
        capClasses (isPlane_basedPlane j x hf hS hC))
    (hy : SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) ∈
      capClasses (isPlane_plane hf hS hC)) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) := by
  induction j with
  | zero =>
    rwa [show mapSpace.postcomp _ (basedPlaneIncl 0 X x) = 𝟙 _ from
      Canon.mapSpace.postcomp_id _ _] at hy
  | succ j ih =>
    have hfL := isInjectivelyFibrant_loopFibre X x hf
    have hSL := isNFoldSegal_loopFibre x hf hS
    have hCL : SatisfiesCSS (loopFibre X x) (Fin.last (j + 1)) := satisfiesCSS_loopFibre x hf hC
    have hAL := isAdjointable_plane_loopFibre x hf hS hC hA
    have hP := isPlane_plane (j := j + 1) hf hS hC
    let incl := basedPlaneIncl j (loopFibre X x) (loopPoint X x)
    refine ih (loopPoint X x) hfL hSL hCL hAL y hleft ?_
    let y' := (mapSpace.postcomp _ incl).app _ y
    let p : plane (j + 1) X ⟶ plane j ((consIndex ⦋0⦌ (j + 2)).op ⋙ X) ⊗
        plane j ((consIndex ⦋0⦌ (j + 2)).op ⋙ X) :=
      Functor.whiskerLeft (planeIndex j).op (endsMap X)
    have hp : Fibration (mapSpace.postcomp (shape pairCorner).toDiagram p) :=
      fibration_postcomp_plane (isInjectiveFibration_endsMap hf) _
    have sq := (isPullback_loopFibre X x).map
      ((Functor.whiskeringLeft _ _ SSet.{0}).obj (planeIndex j).op)
    let e := Functor.whiskerLeft (planeIndex j).op (degenerateMap X)
    refine mk_mem_capClasses_of_fibre (isPlane_plane hfL hSL hCL) hP hA (p := p) sq hp
      (e₀ := fst _ _ ≫ e) (e₁ := snd _ _ ≫ e)
      (r := lift (fst _ _ ≫ Functor.whiskerLeft (planeIndex j).op (endMap X 0))
        (snd _ _ ≫ Functor.whiskerLeft (planeIndex j).op (endMap X 1))) ?_ y' ?_ ?_
    · refine lift_retract p e e _ _ ?_ ?_ <;>
        exact (Functor.whiskerLeft_comp _ _ _).symm.trans
          ((congrArg _ (degenerateMap_endMap X _)).trans (Functor.whiskerLeft_id' _))
    · exact mk_mem_image_postcomp incl _ _ y hleft
    · change SSet.π₀.mk ((mapSpace.postcomp _ incl ≫ mapSpace.postcomp _
        (Functor.whiskerLeft (planeIndex j).op (loopSub X x).ι)).app _ y) ∈ _
      rw [← Canon.mapSpace.postcomp_comp]
      exact hy

/-- **Universal caps of the based plane are those of the plane**, over left sides under a
universal one. -/
theorem mk_mem_capClasses_basedPlane_iff (j : ℕ) {X : Local.Diagram (j + 2)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1)))
    (hA : ∀ f, CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 (plane j X)) f)
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hleft : SSet.π₀.mk
        ((mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (basedPlane j X x)).app _ y) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) _) ''
        capClasses (isPlane_basedPlane j x hf hS hC)) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) ↔
      SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) ∈
        capClasses (isPlane_plane hf hS hC) :=
  ⟨fun h ↦ (SSet.mapπ₀_mk _ y) ▸ π₀_mk_postcomp_mem_capClasses _ _ h,
    mk_mem_capClasses_basedPlane j x hf hS hC hA y hleft⟩

/-- **Based universal caps are the based caps which are universal in the plane.** -/
theorem mk_mem_capClasses_iff_of_based (j : ℕ) {X : Local.Diagram (j + 2)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1)))
    (hA : ∀ f, CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 (plane j X)) f)
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap cornerBase_le_pairCorner) (basedPlane j X x)).app _ y =
      constVertex (shape cornerBase).toDiagram (basedPoint j X x)) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) ↔
      SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) ∈
        capClasses (isPlane_plane hf hS hC) := by
  refine mk_mem_capClasses_basedPlane_iff j x hf hS hC hA y ?_
  obtain ⟨z, hz⟩ := isIdleEdge_bottom_of_based (y := basedPoint j X x) (o := (mapSpace.precomp
      (shapeMap cornerLeft_le_pairCorner) (basedPlane j X x)).app _ y) cornerBase_le_left (by
    rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_comp]
    exact hy)
  exact mem_image_capClasses_left _ (isAdjointable_basedPlane j x hf hS hC hA) _ hz

end TangleGeneral.Values
