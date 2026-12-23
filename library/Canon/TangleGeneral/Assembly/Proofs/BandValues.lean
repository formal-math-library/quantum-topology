import Canon.TangleGeneral.Descent.Proofs.Reading
import Canon.TangleGeneral.Glued.Proofs.SingularOver
import Canon.TangleGeneral.Glued.Proofs.Twisted.Evaluation
import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections

/-!
# Configurations read on their band

Let configurations over parameters `T` be maps out of the members of a family, which restrict to a
given map on the empty tangles, and let the simplices of a space `E` over `T` give simplices of
planes whose labelled tangles sit naturally in the members over them.  Then configurations over a
simplex of `E` are theories over its simplex of planes, and for members mapping to tangles
labelled in a space over the planes the configurations of a theory are its values.

## Main definitions

* `TangleGeneral.Descent.planeMembers k`: the tangles labelled over the simplices of `k`.
* `TangleGeneral.bandValue`: configurations over `T` as theories over the planes of `E`.

## Main results

* `TangleGeneral.fibreSection_bandValue`: the band values of a theory are its values.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (singOver singOverLabel singOverValue element elementMap elementDegree
  sectionSpace sectionSpaceι sectionSpaceMap sectionSpaceRestrict prismMap)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Descent

variable {r e n : ℕ} {E : SSet.{0}} (k : E ⟶ planeSimplices r e n)

/-- The tangles labelled over the simplices of planes of the simplices of a space. -/
def planeMembers : (Functor.Elements E)ᵒᵖ ⥤ Diagram (e + n) where
  obj s := simplexLabels (k.app s.unop.1 s.unop.2)
  map g := act g.unop.1
    ((NatTrans.naturality_apply k g.unop.1 _).symm.trans (congrArg (k.app _) g.unop.2))
  map_id _ := act_id _ _
  map_comp _ _ := (act_comp _ _ _ _ _).symm

/-- The empty tangles among them. -/
def membersBase : elementDegree E ⋙ prism (HigherBord.IntN (e + n)) ⟶ planeMembers k where
  app s := emptyAlong r e n (k.app s.unop.1 s.unop.2)
  naturality _ _ g := (emptyAlong_act g.unop.1
    ((NatTrans.naturality_apply k g.unop.1 _).symm.trans (congrArg (k.app _) g.unop.2))).symm

end Descent

open Descent (planeMembers membersBase)

variable {r e n : ℕ} {T E : SSet.{0}} {Z : Diagram (e + n)}
  (c : HigherBord.IntN (e + n) ⟶ Z) {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n)}
  (α : elementDegree T ⋙ prism (HigherBord.IntN (e + n)) ⟶ P) (q : E ⟶ T)
  (k : E ⟶ Descent.planeSimplices r e n)
  (φ : planeMembers k ⟶ (CategoryOfElements.map q).op ⋙ P)
  (hφ : ∀ s, (membersBase k).app s ≫ φ.app s = α.app ((CategoryOfElements.map q).op.obj s))

/-- The configurations which are `c` on the empty tangles. -/
abbrev configurationsOver : SSet.{0} :=
  pullback (singOverValue Z α) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))

/-- Their parameter. -/
abbrev configurationsLabel : configurationsOver c α ⟶ T :=
  pullback.fst _ _ ≫ singOverLabel P Z

/-- A configuration and a simplex over its parameter. -/
abbrev overBand : SSet.{0} :=
  pullback (configurationsLabel c α) q

/-- The map of a configuration. -/
abbrev overBandConf {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) :
    Glued.OverSimplex P Z L :=
  (pullback.fst (singOverValue Z α) _).app L ((pullback.fst (configurationsLabel c α) q).app L z)

/-- The parameter of the simplex is that of the configuration. -/
theorem base_overBand {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) :
    (overBandConf c α q z).base = q.app L ((pullback.snd (configurationsLabel c α) q).app L z) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := configurationsLabel c α) (g := q)) L) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

/-- The map of a configuration, at the parameter of the simplex. -/
def overBandMap {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) :
    P.obj (element (q.app L ((pullback.snd (configurationsLabel c α) q).app L z))) ⟶ Z :=
  (overBandConf c α q z).read (𝟙 L) ((T.map_id_apply L _).trans (base_overBand c α q z))

/-- It is `c` on the empty tangles. -/
theorem base_overBandMap {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) :
    α.app _ ≫ overBandMap c α q z = tensorFst _ _ ≫ c := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := singOverValue Z α)
      (g := SSet.const (X := Δ[0]) (mapSpace.ofHom c))) L)
    ((pullback.fst (configurationsLabel c α) q).app L z)
  rw [overBandMap, Glued.OverSimplex.read, ← Category.assoc, ← α.naturality, Category.assoc]
  refine (congrArg (_ ≫ ·) (h : α.app (element (overBandConf c α q z).base) ≫
    (overBandConf c α q z).map = _)).trans ?_
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)
  rfl

omit hφ in
/-- The maps of configurations are read along operators. -/
theorem overBandMap_map {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (z : (overBand c α q).obj L)
    (h : T.map θ (q.app L ((pullback.snd (configurationsLabel c α) q).app L z)) =
      q.app L' ((pullback.snd (configurationsLabel c α) q).app L' ((overBand c α q).map θ z))) :
    P.map (elementMap θ h) ≫ overBandMap c α q z =
      overBandMap c α q ((overBand c α q).map θ z) := by
  have key : ∀ (x : Glued.OverSimplex P Z L) (y : Glued.OverSimplex P Z L'),
      y = (singOver P Z).map θ x → ∀ (t : T.obj L) (t' : T.obj L') (hx : T.map (𝟙 L) x.base = t)
        (hy : T.map (𝟙 L') y.base = t') (ht : T.map θ t = t'),
        P.map (elementMap θ ht) ≫ x.read (𝟙 L) hx = y.read (𝟙 L') hy := by
    rintro x y rfl t t' hx hy ht
    have hy' : T.map (𝟙 L') (T.map θ x.base) = t' := hy
    have e : T.map (𝟙 L ≫ θ) x.base = t' := by rw [T.map_comp_apply, hx, ht]
    have e' : T.map (θ ≫ 𝟙 L') x.base = t' := by rw [T.map_comp_apply, hy']
    refine (x.map_read (𝟙 L) θ hx ht e).trans (Eq.trans ?_ (x.map_read θ (𝟙 L') rfl hy' e').symm)
    congr 1
  refine key _ _ ?_ _ _ _ _ h
  exact (congrArg (fun w ↦ (pullback.fst (singOverValue Z α) _).app L' w)
    (NatTrans.naturality_apply (pullback.fst (configurationsLabel c α) q) θ z)).trans
      (NatTrans.naturality_apply (pullback.fst (singOverValue Z α) _) θ _)

/-- A configuration over a simplex, as a theory over its simplex of planes. -/
def bandSimplex {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) :
    Descent.Simplex (r := r) c L where
  base := k.app L ((pullback.snd (configurationsLabel c α) q).app L z)
  map := φ.app (element ((pullback.snd (configurationsLabel c α) q).app L z)) ≫
    overBandMap c α q z
  map_base := by
    have h := base_overBandMap c α q z
    have h' : Descent.emptyAlong r e n
        (k.app L ((pullback.snd (configurationsLabel c α) q).app L z)) ≫
        φ.app (element ((pullback.snd (configurationsLabel c α) q).app L z)) =
          α.app (element (q.app L ((pullback.snd (configurationsLabel c α) q).app L z))) :=
      hφ (element ((pullback.snd (configurationsLabel c α) q).app L z))
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun w ↦ w ≫ overBandMap c α q z) h').trans ?_
    exact h

omit hφ in
/-- The maps into the members are compatible with the operators. -/
theorem act_members {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (s : E.obj L) (s' : E.obj L')
    (hs : E.map θ s = s') (h : (Descent.planeSimplices r e n).map θ (k.app L s) = k.app L' s')
    (hq : T.map θ (q.app L s) = q.app L' s') (M : P.obj (element (q.app L s)) ⟶ Z) :
    φ.app (element s') ≫ P.map (elementMap θ hq) ≫ M =
      Descent.act θ h ≫ φ.app (element s) ≫ M :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (fun w ↦ w ≫ M) (φ.naturality (elementMap θ hs)).symm)).trans (Category.assoc _ _ _)

/-- Configurations over simplices, read on their simplices of planes. -/
def bandHom : overBand c α q ⟶ Descent.space r c where
  app L := ↾bandSimplex c α q k φ hφ
  naturality L L' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have hs := (NatTrans.naturality_apply (pullback.snd (configurationsLabel c α) q) θ z).symm
    have hk := (NatTrans.naturality_apply k θ
      ((pullback.snd (configurationsLabel c α) q).app L z)).symm.trans (congrArg (k.app L') hs)
    have hq := (NatTrans.naturality_apply q θ
      ((pullback.snd (configurationsLabel c α) q).app L z)).symm.trans (congrArg (q.app L') hs)
    have hmap : φ.app _ ≫ overBandMap c α q ((overBand c α q).map θ z) = _ :=
      (congrArg (φ.app _ ≫ ·) (overBandMap_map c α q θ z hq).symm).trans
        (act_members q k φ θ _ _ hs hk hq (overBandMap c α q z))
    refine Descent.Simplex.ext' hk.symm fun h ↦ ?_
    refine Eq.trans ?_ hmap.symm
    exact Descent.act_comp_assoc θ (𝟙 L') rfl h (by rw [Category.comp_id]; exact hk) _

/-- **The values of configurations on the band.** -/
def bandValue : overBand c α q ⟶ pullback (Descent.proj r c) k :=
  pullback.lift (bandHom c α q k φ hφ) (pullback.snd _ _) (by
    ext L z
    rfl)

/-- The band values lie over the band. -/
theorem bandValue_snd : bandValue c α q k φ hφ ≫ pullback.snd (Descent.proj r c) k =
    pullback.snd (configurationsLabel c α) q :=
  pullback.lift_snd _ _ _

section Receiver

variable {X : Type} [TopologicalSpace X] {π : C(X, Descent.Planes r e n)}
  (ψ : E ⟶ Descent.singularSpace X)
  (φ' : planeMembers (ψ ≫ Descent.singPlanes π) ⟶ (CategoryOfElements.map q).op ⋙ P)
  (hφ' : ∀ s, (membersBase (ψ ≫ Descent.singPlanes π)).app s ≫ φ'.app s =
    α.app ((CategoryOfElements.map q).op.obj s))
  (f : P ⟶ elementDegree T ⋙ prism (Labelled (pathStart π)))
  (hf : α ≫ f = Functor.whiskerLeft (elementDegree T) (prismMap (emptyLabelled (pathStart π))))
  (hφf : ∀ {L : SimplexCategoryᵒᵖ} (s : E.obj L),
    φ'.app (element s) ≫ f.app (element (q.app L s)) = Descent.simplexIncl π (ψ.app L s))

/-- The configurations of a theory over the simplices of the band. -/
def receiverBand :
    E ⊗ pullback (singMap (prismMap (emptyLabelled (pathStart π))) Z)
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ⟶ overBand c α q :=
  pullback.lift
    (q ▷ _ ≫ Glued.fibreMember Z f α hf (SSet.const (X := Δ[0]) (mapSpace.ofHom c))) (fst E _)
    (by
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      simp only [Category.assoc, Glued.fibreMember, pullback.lift_fst_assoc]
      rfl)

/-- It lies over the simplex of the band. -/
theorem receiverBand_snd :
    receiverBand c α q f hf ≫ pullback.snd (configurationsLabel c α) q = fst E _ :=
  pullback.lift_snd _ _ _

/-- Its configuration is the theory, read at the parameter. -/
theorem receiverBand_conf :
    receiverBand c α q f hf ≫ pullback.fst (configurationsLabel c α) q ≫
        pullback.fst (singOverValue Z α) (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) =
      q ▷ _ ≫ T ◁ pullback.fst (singMap (prismMap (emptyLabelled (pathStart π))) Z)
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≫ Glued.singOverMember Z f :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (q ▷ _ ≫ ·) (pullback.lift_fst _ _ _)))

omit hφ' in
include hφf in
/-- A configuration which is a theory, read at a simplex of the band. -/
theorem act_read {L : SimplexCategoryᵒᵖ} (s₀ s : E.obj L)
    (M : (prism (Labelled (pathStart π))).obj L.unop ⟶ Z) (x : Glued.OverSimplex P Z L)
    (hs : s = s₀) (hM : x = ⟨q.app L s₀, f.app (element (q.app L s₀)) ≫ M⟩)
    (hx : T.map (𝟙 L) x.base = q.app L s)
    (e : (Descent.planeSimplices r e n).map (𝟙 L) ((Descent.singPlanes π).app L (ψ.app L s₀)) =
      (Descent.singPlanes π).app L (ψ.app L s)) :
    Descent.act (𝟙 L) e ≫ Descent.simplexIncl π (ψ.app L s₀) ≫ M =
      φ'.app (element s) ≫ x.read (𝟙 L) hx := by
  subst hs hM
  rw [Glued.OverSimplex.read_id]
  refine Eq.trans ?_ ((congrArg (fun w ↦ w ≫ M) (hφf s)).symm.trans (Category.assoc _ _ _))
  rw [Descent.act_id, Category.id_comp]
  rfl

include hφf in
/-- The configurations of a theory, read on the band, are the theory over the band. -/
theorem receiverBand_bandHom :
    receiverBand c α q f hf ≫ bandHom c α q (ψ ≫ Descent.singPlanes π) φ' hφ' =
      ψ ▷ _ ≫ Descent.readingHom c π := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (receiverBand_snd c α q f hf) L) z
  have hconf := ConcreteCategory.congr_hom
    (NatTrans.congr_app (receiverBand_conf c α q f hf) L) z
  refine Descent.Simplex.ext' (congrArg (fun s ↦ (Descent.singPlanes π).app L (ψ.app L s)) hs)
    fun h ↦ ?_
  exact act_read q ψ φ' f hφf _ _ _ _ hs hconf _ h

/-- The family of a restricted section. -/
theorem uncurry_sectionSpaceRestrict {W W' T' S A : SSet.{0}} {p : W ⟶ T'} {p' : W' ⟶ S}
    {b : W' ⟶ W} {a : S ⟶ T'} (sq : IsPullback p' b a p) (sec : A ⟶ sectionSpace p) :
    MonoidalClosed.uncurry (sec ≫ sectionSpaceRestrict sq ≫ sectionSpaceι p') ≫ b =
      a ▷ A ≫ MonoidalClosed.uncurry (sec ≫ sectionSpaceι p) := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    Glued.sectionSpaceRestrict_ι, ← Category.assoc, MonoidalClosed.uncurry_pre_app]

/-- The family of a restricted section, bracketed to the left. -/
theorem uncurry_restrict_assoc {W W' T' S A : SSet.{0}} {p : W ⟶ T'} {p' : W' ⟶ S}
    {b : W' ⟶ W} {a : S ⟶ T'} (sq : IsPullback p' b a p) (sec : A ⟶ sectionSpace p) :
    MonoidalClosed.uncurry ((sec ≫ sectionSpaceRestrict sq) ≫ sectionSpaceι p') ≫ b =
      a ▷ A ≫ MonoidalClosed.uncurry (sec ≫ sectionSpaceι p) := by
  rw [Category.assoc, uncurry_sectionSpaceRestrict]

/-- The family of a restricted section carried along a map. -/
theorem uncurry_restrict_map {W W' Y T' S A : SSet.{0}} {p : W ⟶ T'} {p' : W' ⟶ S}
    {ρ : Y ⟶ S} (sec : A ⟶ sectionSpace p) (res : sectionSpace p ⟶ sectionSpace p')
    (d : W' ⟶ Y) (hd : d ≫ ρ = p') :
    MonoidalClosed.uncurry ((sec ≫ res ≫ sectionSpaceMap d hd) ≫ sectionSpaceι ρ) =
      MonoidalClosed.uncurry (sec ≫ res ≫ sectionSpaceι p') ≫ d := by
  rw [Category.assoc, Category.assoc, Glued.sectionSpaceMap_ι,
    ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc]

/-- The family of the sections of a theory. -/
theorem uncurry_fibreSection :
    MonoidalClosed.uncurry (Glued.fibreSection Z f α hf
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≫ sectionSpaceι _) =
      Glued.fibreMember Z f α hf (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) :=
  (congrArg MonoidalClosed.uncurry (pullback.lift_fst _ _ _)).trans
    (MonoidalClosed.uncurry_curry _)

/-- The family of a restricted section of configurations. -/
theorem uncurry_restrict_fibreSection :
    MonoidalClosed.uncurry (Glued.fibreSection Z f α hf
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≫
      sectionSpaceRestrict (IsPullback.of_hasPullback (configurationsLabel c α) q).flip ≫
        sectionSpaceι _) = receiverBand c α q f hf := by
  refine pullback.hom_ext ?_ ?_
  · refine (uncurry_sectionSpaceRestrict _ _).trans
      ((congrArg (q ▷ _ ≫ ·) (uncurry_fibreSection c α f hf)).trans ?_)
    exact (pullback.lift_fst _ _ _).symm
  · rw [← Category.assoc, Glued.uncurry_sectionSpaceι_comp, receiverBand_snd]

include hφf in
/-- **The band values of a theory are its values**, restricted to the band. -/
theorem fibreSection_bandValue {bV : pullback (Descent.proj r c) (ψ ≫ Descent.singPlanes π) ⟶
      Descent.valueSpace c π}
    (sqV : IsPullback (pullback.snd _ _) bV ψ (pullback.snd _ _))
    (hbV : bV ≫ pullback.fst _ _ = pullback.fst _ _) :
    Glued.fibreSection Z f α hf (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≫
        sectionSpaceRestrict (IsPullback.of_hasPullback (configurationsLabel c α) q).flip ≫
        sectionSpaceMap (bandValue c α q (ψ ≫ Descent.singPlanes π) φ' hφ')
          (bandValue_snd c α q _ φ' hφ') =
      Descent.reading c π ≫ sectionSpaceRestrict sqV := by
  refine (cancel_mono (sectionSpaceι _)).1 (MonoidalClosed.uncurry_injective ?_)
  refine ((uncurry_restrict_map _ _ _ _).trans (congrArg (· ≫ bandValue c α q
    (ψ ≫ Descent.singPlanes π) φ' hφ') (uncurry_restrict_fibreSection c α q f hf))).trans ?_
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (receiverBand c α q f hf ≫ ·)
      (pullback.lift_fst _ _ _))).trans ((receiverBand_bandHom c α q ψ φ' hφ' f hf hφf).trans ?_)
    refine Eq.trans ?_ ((congrArg
      (fun w ↦ w ≫ pullback.fst (Descent.proj r c) (Descent.singPlanes π))
      (uncurry_restrict_assoc sqV (Descent.reading c π))).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hbV)))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (ψ ▷ _ ≫ ·) ?_
    exact ((congrArg (fun w ↦ w ≫ pullback.fst (Descent.proj r c) (Descent.singPlanes π))
      ((congrArg MonoidalClosed.uncurry (pullback.lift_fst _ _ _)).trans
        (MonoidalClosed.uncurry_curry (Descent.readingValue c π)))).trans
          (pullback.lift_fst _ _ _)).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (receiverBand c α q f hf ≫ ·)
      (bandValue_snd c α q _ φ' hφ'))).trans ((receiverBand_snd c α q f hf).trans ?_)
    exact (Glued.uncurry_sectionSpaceι_comp _ _).symm

end Receiver

end TangleGeneral
