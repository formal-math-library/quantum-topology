import Canon.TangleGeneral.Assembly.Proofs.BandReceiver
import Canon.TangleGeneral.Assembly.Proofs.BandSlices
import Canon.TangleGeneral.Assembly.Proofs.StepRegularBand
import Canon.TangleGeneral.Descent.Proofs.Fibration
import Canon.TangleGeneral.Glued.Proofs.SingularOverRestriction

/-!
# Reading configurations on their band is a fibration

The tangles labelled over the simplices of planes have faces which meet over the empty tangles,
as the configurations have.  When they meet the faces of the members only in theirs, reading
configurations as theories over planes is restriction along the members, over the maps constant on
the empty tangles: it is a Kan fibration.

## Main definitions

* `TangleGeneral.Descent.planeLabels k`: the tangles labelled over the simplices of planes.

## Main results

* `TangleGeneral.Descent.meetsOver_membersBase`: their faces meet over the empty tangles.
* `TangleGeneral.fibration_bandValue`: **reading on the band is a fibration.**
* `TangleGeneral.fibration_bandValue_bandMembersAlong`: it is one on spaces over a band times the
  parameters.
* `TangleGeneral.fibration_toBandValues`: so it is after a comparison which is a fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Local (Diagram Sub IsLocal IsTarget prism tensorFst)
open TangleGeneral.Glued
open TangleGeneral.Descent (affineMap)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Descent

variable {r e n : ℕ} {E : SSet.{0}} (k : E ⟶ planeSimplices r e n)

/-- The tangles labelled over the simplices of planes of the simplices of a space. -/
def planeLabels : (Functor.Elements E)ᵒᵖ ⥤ Diagram (e + n) where
  obj s := Labelled (pathStart (planesAlong (k.app s.unop.1 s.unop.2)))
  map g := Labelled.map (pathMap (affineMap g.unop.1.unop) (planesAlong_of_map g.unop.1
    ((NatTrans.naturality_apply k g.unop.1 _).symm.trans (congrArg (k.app _) g.unop.2))))
      fun _ ↦ rfl
  map_id _ := diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦
    Subtype.ext (Prod.ext (stdSimplex.map_id_apply _) rfl)
  map_comp f g := labelled_affine_comp f.unop.1.unop g.unop.1.unop _ _ _

/-- The empty tangles among them. -/
def planeBase : (Functor.const _).obj (HigherBord.IntN (e + n)) ⟶ planeLabels k where
  app s := emptyLabelled (pathStart (planesAlong (k.app s.unop.1 s.unop.2)))
  naturality _ _ _ := (Category.id_comp _).trans (emptyLabelled_map _ fun _ ↦ rfl).symm

/-- The planes along a face. -/
theorem planesAlong_face {m : ℕ} (s : E _⦋m + 1⦌) (i : Fin (m + 2))
    (x : stdSimplex ℝ (Fin (m + 1))) :
    planesAlong (k.app _ s) (affineMap (δ i) x) = planesAlong (k.app _ (E.δ i s)) x :=
  planesAlong_of_map (δ i).op
    (show (planeSimplices r e n).map (δ i).op (k.app _ s) = k.app _ (E.δ i s) from
      (NatTrans.naturality_apply k (δ i).op s).symm) x

/-- A face of a simplex, on labels. -/
theorem planeLabels_map_face {m : ℕ} (s : E _⦋m + 1⦌) (i : Fin (m + 2)) :
    (planeLabels k).map (face s i) =
      Labelled.map (pathMap (affineMap (δ i)) (planesAlong_face k s i)) fun _ ↦ rfl :=
  rfl

/-- A point of a simplex off a face comes from the face. -/
theorem affineMap_δ_invFun {m : ℕ} (i : Fin (m + 2)) {x : stdSimplex ℝ (Fin (m + 2))}
    (h : x i = 0) :
    affineMap (δ i) (stdSimplex.map (Function.invFun i.succAbove) x) = x :=
  congrArg Prod.fst (simplexFace_faceRetraction (B := PUnit) i (x := (x, PUnit.unit)) h)

omit k in
/-- A tangle labelled over a simplex whose image on a graph over it lies in a face of the band
comes from that face. -/
theorem exists_face_of_graph {m : ℕ} (i : Fin (m + 2)) {B : Type} [TopologicalSpace B]
    {a : C(stdSimplex ℝ (Fin (m + 2)), Planes r e n)}
    {a' : C(stdSimplex ℝ (Fin (m + 1)), Planes r e n)}
    (ha : ∀ x, a (affineMap (δ i) x) = a' x) {π : C(stdSimplex ℝ (Fin (m + 2)) × B, Planes r e n)}
    {π' : C(stdSimplex ℝ (Fin (m + 1)) × B, Planes r e n)}
    (hi : ∀ x, π (simplexFace B i x) = π' x)
    (g : C(stdSimplex ℝ (Fin (m + 2)), stdSimplex ℝ (Fin (m + 2)) × B)) (hg : ∀ x, π (g x) = a x)
    (hg₁ : ∀ x, (g x).1 = x) {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Labelled (pathStart a)).obj K).obj l) (σ' : ((Labelled (pathStart π')).obj K).obj l)
    (h : ((Labelled.map (a := pathStart π') (a' := pathStart π) (pathMap (simplexFace B i) hi)
        fun _ ↦ rfl).app K).app l σ' =
      ((Labelled.map (a := pathStart a) (a' := pathStart π) (pathMap g hg)
        fun _ ↦ rfl).app K).app l σ) :
    ∃ z, ((Labelled.map (a := pathStart a') (a' := pathStart a) (pathMap (affineMap (δ i)) ha)
      fun _ ↦ rfl).app K).app l z = σ := by
  refine exists_map_pathMap_eq (affineMap (δ i)) ha
    (ContinuousMap.mk _ (stdSimplex.continuous_map (Function.invFun i.succAbove))) σ fun w ↦
      affineMap_δ_invFun i ?_
  have hw : w.1.1 ∈ fibre σ'.M w.1.2 := by
    rw [show σ'.M = σ.M from (congrArg (fun τ ↦ τ.M) h :)]
    exact w.2
  have hl := (congrArg (fun v ↦ v.1.1.1) (LabelledSimplex.label_eq h w.1 hw w.2) :)
  refine (congrArg (fun x : stdSimplex ℝ (Fin (m + 2)) ↦ x i)
    ((hg₁ _).symm.trans hl.symm)).trans ?_
  exact SingularKan.map_succAbove_apply_self i _

/-- **The faces of the simplices of planes meet over the empty tangles.** -/
theorem meetsOver_membersBase : MeetsOver (membersBase k) := by
  refine meetsOver_baseOver (planeBase k) (fun x ↦ ?_) (fun m s i ↦ ?_) (fun m s i K l y ↦ ?_)
    (fun m i j hij s s' h₁ h₂ K l y y' h ↦ ?_) fun m s i ↦ ?_
  · exact (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
      (mono_iff_injective _).2 fun _ _ e ↦ (congrArg (fun σ ↦ σ.I) e :)
  · rw [planeLabels_map_face]
    exact mono_map_of_injective _ _
      (injective_pathMap _ _ (injective_stdSimplexMap Fin.succAbove_right_injective))
  · rw [planeLabels_map_face]
    rintro ⟨I, hI⟩
    exact ⟨I, emptyLabelled_eq_of_map _ _ y I hI.symm⟩
  · refine exists_map_pathMap_of_square _ (planesAlong_face k s i.castSucc) _
      (planesAlong_face k s j.succ) (injective_stdSimplexMap Fin.succAbove_right_injective) _
      (planesAlong_of_map (δ j).op ((NatTrans.naturality_apply k (δ j).op _).symm.trans
        (congrArg (k.app _) h₁))) _
      (planesAlong_of_map (δ i).op ((NatTrans.naturality_apply k (δ i).op _).symm.trans
        (congrArg (k.app _) h₂)))
      (fun w ↦ congrArg Prod.fst (simplexFace_comm (B := PUnit) hij (w, PUnit.unit)).symm)
      (ContinuousMap.mk _ (stdSimplex.continuous_map (Function.invFun j.succAbove)))
      (fun z z' e' ↦ affineMap_δ_invFun j ?_) y y' h
    have h2 := congrArg (fun x : stdSimplex ℝ (Fin (m + 3)) ↦ x j.succ)
      (show stdSimplex.map i.castSucc.succAbove z = stdSimplex.map j.succ.succAbove z' from e')
    simp only [SingularKan.map_succAbove_apply_self] at h2
    rwa [← Fin.succAbove_castSucc_of_le _ _ hij,
      SingularKan.map_succAbove_apply_succAbove] at h2
  · refine IsLocal.of_comp_left (Local.isLocal_tensorFst _ m) ?_
    have hk : (planeSimplices r e n).map (δ i).op (k.app _ s) = k.app _ (E.δ i s) :=
      (NatTrans.naturality_apply k (δ i).op s).symm
    have hact : IsLocal (act (δ i).op hk) := Local.isLocal_of_levelwise fun K ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_act (δ i) hk K)
    have he : act (δ i).op hk ≫ tensorFst _ Δ[m + 1] =
        tensorFst _ Δ[m] ≫ (planeLabels k).map (face s i) := rfl
    exact he ▸ hact.comp (Local.isLocal_tensorFst _ (m + 1))

end Descent

open Descent (planeMembers membersBase)

variable {r e n : ℕ} {T E : SSet.{0}} {Z : Diagram (e + n)}
  (c : HigherBord.IntN (e + n) ⟶ Z) {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n)}
  (α : elementDegree T ⋙ prism (HigherBord.IntN (e + n)) ⟶ P) (q : E ⟶ T)
  (k : E ⟶ Descent.planeSimplices r e n)

/-- The configurations over the band are maps out of the members over it. -/
abbrev overBandMembers : overBand c α q ⟶ singOver (comapMembers q P) Z :=
  (isPullback_singOverComap q P Z).lift
    (pullback.fst (configurationsLabel c α) q ≫ pullback.fst (singOverValue Z α) _)
    (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)

/-- The simplex of planes of a theory over a simplex is that of the simplex. -/
theorem base_fst {L : SimplexCategoryᵒᵖ} (z : (pullback (Descent.proj r c) k).obj L) :
    ((pullback.fst (Descent.proj r c) k).app L z).base =
      k.app L ((pullback.snd (Descent.proj r c) k).app L z) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := Descent.proj r c) (g := k)) L) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

/-- The maps of theories over equal simplices are read along operators. -/
theorem read_mapAt {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (u : Descent.Simplex (r := r) c L)
    (u' : Descent.Simplex (r := r) c L') (s : E.obj L) (s' : E.obj L') (hu : u.base = k.app L s)
    (hu' : u'.base = k.app L' s') (e : u' = Descent.Simplex.pull θ u) (hs : E.map θ s = s') :
    (⟨s', u'.mapAt hu'⟩ : OverSimplex (planeMembers k) Z L') =
      (singOver (planeMembers k) Z).map θ ⟨s, u.mapAt hu⟩ := by
  subst hs
  refine OverSimplex.ext' rfl ((OverSimplex.read_id _ _).trans ?_)
  exact (Descent.Simplex.mapAt_pull θ u e hu hu' (NatTrans.naturality_apply k θ s).symm).symm

omit k in
/-- The map of a theory given by a map is that map. -/
theorem mapAt_of_eq {L : SimplexCategoryᵒᵖ} {u v : Descent.Simplex (r := r) c L} (e : u = v)
    (h : u.base = v.base) : u.mapAt h = v.map := by
  subst e
  exact (congrArg (· ≫ u.map) (Descent.act_id _ _)).trans (Category.id_comp _)

/-- A theory over the planes of a simplex, as a map out of its member. -/
def planeTheory : pullback (Descent.proj r c) k ⟶ singOver (planeMembers k) Z where
  app L := ↾fun z ↦ ⟨(pullback.snd (Descent.proj r c) k).app L z,
    ((pullback.fst (Descent.proj r c) k).app L z).mapAt (base_fst c k z)⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z ↦
    read_mapAt c k θ _ _ _ _ (base_fst c k z) (base_fst c k ((pullback _ k).map θ z))
      (NatTrans.naturality_apply (pullback.fst (Descent.proj r c) k) θ z)
      (NatTrans.naturality_apply (pullback.snd (Descent.proj r c) k) θ z).symm

/-- **The theories over the planes** are the maps out of the members which are `c` on the empty
tangles. -/
theorem isPullback_planeTheory :
    IsPullback (SSet.stdSimplex.isTerminalObj₀.from _) (planeTheory c k)
      (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) (singOverValue Z (membersBase k)) := by
  refine IsPullback.of_forall_isPullback_app fun L ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun z ↦
      (((pullback.fst (Descent.proj r c) k).app L z).emptyAlong_mapAt (base_fst c k z)).symm
  · intro z z' h
    refine ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback (Descent.proj r c) k).map
      ((evaluation _ _).obj L))).2.1 _ _ ⟨?_, (congrArg OverSimplex.base h.2 :)⟩
    have hb := (congrArg OverSimplex.base h.2 :)
    have key : ∀ {u u' : Descent.Simplex (r := r) c L} {s s' : E.obj L} (hu : u.base = k.app L s)
        (hu' : u'.base = k.app L s'), (⟨s, u.mapAt hu⟩ : OverSimplex (planeMembers k) Z L) =
          ⟨s', u'.mapAt hu'⟩ → u = u' := by
      intro u u' s s' hu hu' e'
      obtain rfl : s = s' := congrArg OverSimplex.base e'
      have e'' : u.mapAt hu = u'.mapAt hu' := eq_of_heq (OverSimplex.mk.inj e').2
      obtain ⟨b, f, hf⟩ := u
      obtain ⟨b', f', hf'⟩ := u'
      obtain rfl : b = k.app L s := hu
      obtain rfl : b' = k.app L s := hu'
      simp only [Descent.Simplex.mapAt, Descent.act_id, Category.id_comp] at e''
      subst e''
      rfl
    exact key _ _ h.2
  · rintro _ ⟨s, M⟩ h
    obtain ⟨z, hz₁, hz₂⟩ := ((Types.isPullback_iff _ _ _ _).1
      ((IsPullback.of_hasPullback (Descent.proj r c) k).map ((evaluation _ _).obj L))).2.2
        (⟨k.app L s, M, h.symm⟩ : Descent.Simplex (r := r) c L) s rfl
    refine ⟨z, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _), ?_⟩
    have key : ∀ (u : Descent.Simplex (r := r) c L) (s' : E.obj L) (hu : u.base = k.app L s'),
        u = ⟨k.app L s, M, h.symm⟩ → s' = s →
          (⟨s', u.mapAt hu⟩ : OverSimplex (planeMembers k) Z L) = ⟨s, M⟩ := by
      rintro _ s' hu rfl rfl
      exact congrArg (fun m ↦ (⟨s', m⟩ : OverSimplex (planeMembers k) Z L))
        ((congrArg (· ≫ M) (Descent.act_id _ _)).trans (Category.id_comp M))
    exact key _ _ (base_fst c k z) hz₁ hz₂

variable (φ : planeMembers k ⟶ comapMembers q P)
  (hφ : ∀ s, (membersBase k).app s ≫ φ.app s = α.app ((CategoryOfElements.map q).op.obj s))

/-- Reading on the band is restriction along the members. -/
theorem overBandMembers_restrict :
    overBandMembers c α q ≫ singOverRestrict φ Z =
      bandValue c α q k φ hφ ≫ planeTheory c k := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let w := (overBandMembers c α q).app L z
  have hw₁ : (singOverComap q P Z).app L w = overBandConf c α q z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((isPullback_singOverComap q P Z).lift_fst _ _ _) L) z
  have hw₂ : OverSimplex.base w = (pullback.snd (configurationsLabel c α) q).app L z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((isPullback_singOverComap q P Z).lift_snd
      (pullback.fst (configurationsLabel c α) q ≫ pullback.fst (singOverValue Z α) _)
      (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)) L) z :)
  have hv₁ : (pullback.fst (Descent.proj r c) k).app L ((bandValue c α q k φ hφ).app L z) =
      bandSimplex c α q k φ hφ z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := Descent.proj r c) (g := k) (bandHom c α q k φ hφ)
      (pullback.snd _ _) (by ext L z; rfl)) L) z :)
  have hv₂ : (pullback.snd (Descent.proj r c) k).app L ((bandValue c α q k φ hφ).app L z) =
      (pullback.snd (configurationsLabel c α) q).app L z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (bandValue_snd c α q k φ hφ) L) z
  have key : ∀ (x : OverSimplex (comapMembers q P) Z L) (y : OverSimplex P Z L) (s : E.obj L)
      (hy : T.map (𝟙 L) y.base = q.app L s) (u : Descent.Simplex (r := r) c L)
      (hu : u.base = k.app L s), (⟨q.app L x.base, x.map⟩ : OverSimplex P Z L) = y → x.base = s →
      u.mapAt hu = φ.app (element s) ≫ y.read (𝟙 L) hy →
      (singOverRestrict φ Z).app L x = (⟨s, u.mapAt hu⟩ : OverSimplex (planeMembers k) Z L) := by
    rintro x _ s hy u hu rfl rfl e'
    refine OverSimplex.ext' rfl ((OverSimplex.read_id _ _).trans ?_)
    rw [e', OverSimplex.read_id]
    rfl
  let u := (pullback.fst (Descent.proj r c) k).app L ((bandValue c α q k φ hφ).app L z)
  refine (key w _ _ ((T.map_id_apply L _).trans (base_overBand c α q z)) u
    ((base_fst c k _).trans (congrArg (k.app L) hv₂)) hw₁ hw₂ ?_).trans ?_
  · exact mapAt_of_eq c hv₁ _
  · have key' : ∀ (s s' : E.obj L) (hs : u.base = k.app L s) (hs' : u.base = k.app L s'),
        s = s' → (⟨s, u.mapAt hs⟩ : OverSimplex (planeMembers k) Z L) = ⟨s', u.mapAt hs'⟩ := by
      rintro s _ hs hs' rfl
      rfl
    exact key' _ _ _ (base_fst c k _) hv₂.symm

/-- **Reading configurations on their band is a fibration**, when the tangles labelled over planes
meet the faces of the members in theirs. -/
theorem fibration_bandValue (hZ : IsTarget Z) (hα : MeetsOver α)
    (h : RestrictsOver (membersBase k) (Functor.whiskerLeft (CategoryOfElements.map q).op α) φ) :
    Fibration (bandValue c α q k φ hφ) := by
  have := h.fibration (Descent.meetsOver_membersBase k) hα.comap hZ
  have hv : singOverRestrict φ Z ≫ singOverValue Z (membersBase k) =
      singOverComap q P Z ≫ singOverValue Z α :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun (x : OverSimplex _ Z L) ↦
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.map) (hφ (element x.base)))
  let conf := IsPullback.of_hasPullback (singOverValue Z α)
    (SSet.const (X := Δ[0]) (mapSpace.ofHom c))
  have top : IsPullback (pullback.fst (configurationsLabel c α) q) (overBandMembers c α q)
      (pullback.fst (singOverValue Z α) _) (singOverComap q P Z) := by
    refine IsPullback.of_bot ?_ ((isPullback_singOverComap q P Z).lift_fst _ _ _).symm
      (isPullback_singOverComap q P Z)
    rw [(isPullback_singOverComap q P Z).lift_snd]
    exact IsPullback.of_hasPullback _ _
  have big : IsPullback (bandValue c α q k φ hφ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
      (overBandMembers c α q) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))
      (singOverRestrict φ Z ≫ singOverValue Z (membersBase k)) := by
    refine (top.paste_horiz conf.flip).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans hv).symm
  exact HigherCat.fibration_of_isPullback
    (IsPullback.of_right big (overBandMembers_restrict c α q k φ hφ).symm
      (isPullback_planeTheory c k)).flip

/-- Reading after a comparison of configurations which is a fibration is one too. -/
theorem fibration_toBandValues {Conf : SSet.{0}} {label : Conf ⟶ T}
    (g : Conf ⟶ configurationsOver c α) (hg : g ≫ configurationsLabel c α = label) [Fibration g]
    [Fibration (bandValue c α q k φ hφ)] : Fibration (toBandValues c α q k φ hφ g hg) := by
  have sq : IsPullback (pullback.fst label q) (toOverBand c α q g hg) g
      (pullback.fst (configurationsLabel c α) q) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback (configurationsLabel c α) q)
    rw [hg, toOverBand, pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback label q
  have : Fibration (toOverBand c α q g hg) := HigherCat.fibration_of_isPullback sq
  exact inferInstanceAs (Fibration (_ ≫ _))

section Band

variable {S : Type} [TopologicalSpace S] {B : Type} [TopologicalSpace B]
  (p : T ⟶ Descent.singularSpace S) (π : C(S × B, Descent.Planes r e n)) {X : Type}
  [TopologicalSpace X] (πX : C(X, Descent.Planes r e n)) (b : C(S × B, X))
  (hb : ∀ z, πX (b z) = π z)

/-- A tangle over a simplex of the band in a face of the band comes from that face. -/
theorem mem_range_face_bandMembers {m : ℕ} (s : (Descent.singularSpace B ⊗ T) _⦋m + 1⦌)
    (i : Fin (m + 2)) {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : (((planeMembers (bandPlaneSimplices p πX b)).obj (element s)).obj K).obj l)
    (h : (Sub.range ((comapMembers (snd (Descent.singularSpace B) T)
      (prismedOver (bandLabels p π))).map (face s i))).Mem
        ((((bandMembers p π πX b hb).app (element s)).app K).app l y)) :
    (Sub.range ((planeMembers (bandPlaneSimplices p πX b)).map (face s i))).Mem y := by
  obtain ⟨y, t⟩ := y
  obtain ⟨⟨y', t'⟩, e'⟩ := h
  have ha := Descent.planesAlong_face (bandPlaneSimplices p πX b) s i
  have hi := bandPlanes_affine p π (δ i).op
    (show T.map (δ i).op s.2 = (SimplicialObject.δ (Descent.singularSpace B ⊗ T) i s).2 from rfl)
  have hy := (congrArg Prod.fst e' :)
  obtain ⟨z, hz⟩ := Descent.exists_face_of_graph i ha hi
    ((ContinuousMap.id _).prodMk ((TopCat.of B).toSSetObjEquiv _ s.1))
    (fun _ ↦ (hb _).symm) (fun _ ↦ rfl) y y' hy
  exact ⟨(z, t'), Prod.ext hz (congrArg Prod.snd e' :)⟩

/-- **The tangles labelled over the simplices of the band meet its faces in theirs.** -/
theorem restrictsOver_bandMembers :
    RestrictsOver (membersBase (bandPlaneSimplices p πX b))
      (Functor.whiskerLeft (CategoryOfElements.map (snd (Descent.singularSpace B) T)).op
        (baseOver (bandBase p π))) (bandMembers p π πX b hb) where
  comp x := membersBase_bandMembers p π πX b hb x
  mono x := by
    have : Mono (Labelled.map (a := pathStart _) (a' := pathStart _) (pathMap
        (π' := bandPlanes p π x.unop.2.2)
        (π := Descent.planesAlong ((bandPlaneSimplices p πX b).app x.unop.1 x.unop.2))
        ((ContinuousMap.id _).prodMk ((TopCat.of B).toSSetObjEquiv x.unop.1 x.unop.2.1))
        fun _ ↦ (hb _).symm) fun _ ↦ rfl) :=
      mono_map_of_injective _ _ (injective_pathMap _ _ fun _ _ h ↦ congrArg Prod.fst h)
    exact @Local.mono_whiskerRight _ _ _ _ _ this _
  mem_range m s K l := fun ⟨y, t⟩ ⟨⟨I, u⟩, e'⟩ ↦
    ⟨(I, t), Prod.ext (emptyLabelled_eq_of_map
      (pathMap (π' := bandPlanes p π s.2) ((ContinuousMap.id _).prodMk
        ((TopCat.of B).toSSetObjEquiv _ s.1)) fun _ ↦ (hb _).symm)
      (fun _ ↦ rfl) y I (congrArg Prod.fst e' :).symm) rfl⟩
  mem_face m s i K l := fun y hy ↦ Or.inr (mem_range_face_bandMembers p π πX b hb s i y hy)

/-- **Configurations on a space over the band are read by a fibration.** -/
theorem fibration_bandValue_bandMembersAlong {E' : SSet.{0}}
    (u : E' ⟶ Descent.singularSpace B ⊗ T) {p' : E' ⟶ T}
    (hp : p' = u ≫ snd (Descent.singularSpace B) T) {ψ : E' ⟶ Descent.singularSpace X}
    (hψ : ψ = u ≫ bandSimplices p b) (hZ : IsTarget Z) :
    Fibration (bandValue c (baseOver (bandBase p π)) p' (ψ ≫ Descent.singPlanes πX)
      (bandMembersAlong p π πX b hb u hp hψ)
      (membersBase_bandMembersAlong p π πX b hb u hp hψ)) := by
  subst hp hψ
  refine fibration_bandValue c _ _ _ _ _ hZ (meetsOver_bandBase p π) ?_
  have e : bandMembersAlong p π πX b hb u rfl rfl =
      Functor.whiskerLeft (CategoryOfElements.map u).op (bandMembers p π πX b hb) :=
    NatTrans.ext (funext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _))
  rw [e]
  exact (restrictsOver_bandMembers p π πX b hb).comap u

end Band

end TangleGeneral
