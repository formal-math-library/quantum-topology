import Canon.TangleGeneral.DimensionOne.Proofs.Step
import Canon.TangleGeneral.Glued.Proofs.PrismedOver

/-!
# Members of configurations along parameters

Configurations over the labels of the caps are pulled back along parameters over these labels and
restricted to members given at each simplex of parameters.  Where these members are those over the
labels this is restriction along these, and on the sections of the maps out of a receiver of the
configurations it is restriction along the members.

## Main definitions

* `TangleGeneral.Glued.singOverAlong f α Z`: restriction along members over the parameters.

## Main results

* `TangleGeneral.Glued.singOverAlong_precomp`: on common members it is restriction over labels.
* `TangleGeneral.Glued.singOverAlong_members`: on sections it is restriction along the members.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open TangleGeneral.Local (Diagram sing prism tensorMapIso)
open TangleGeneral.DimensionOne (sectionFamily signedFamily)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {S T : SSet.{0}} (f : S ⟶ T) {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}
  {G : SimplexCategory ⥤ Diagram N}

variable {f} (α : elementDegree S ⋙ G ⟶ (CategoryOfElements.map f).op ⋙ P) {Z : Diagram N}

/-- A map out of the members over the label of a parameter, on the members over the parameter. -/
def readAlong {L : SimplexCategoryᵒᵖ} (s : S.obj L) (x : OverSimplex P Z L)
    (h : x.base = f.app L s) : G.obj L.unop ⟶ Z :=
  α.app (element s) ≫ x.read (𝟙 L) ((T.map_id_apply L _).trans h)

/-- Reading along is natural in the simplices. -/
theorem readAlong_map {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (s : S.obj L)
    (x : OverSimplex P Z L) (h : x.base = f.app L s)
    (h' : ((singOver P Z).map θ x).base = f.app L' (S.map θ s)) :
    readAlong α (S.map θ s) ((singOver P Z).map θ x) h' = G.map θ.unop ≫ readAlong α s x h := by
  refine Eq.trans ?_ ((congrArg (· ≫ x.read (𝟙 L) _)
    (α.naturality (elementMap θ (show S.map θ s = _ from rfl))).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (α.app _ ≫ ·) ?_
  refine (x.map_read θ (𝟙 L') rfl _ (show T.map (θ ≫ 𝟙 L') x.base = _ by
    rw [Category.comp_id]; exact h')).trans ?_
  exact (x.map_read (𝟙 L) θ ((T.map_id_apply L _).trans h)
    (show T.map θ (f.app L s) = f.app L' (S.map θ s) from (NatTrans.naturality_apply f θ s).symm)
    (show T.map (𝟙 L ≫ θ) x.base = _ by rw [Category.id_comp]; exact h')).symm

/-- Reading along does not see equalities. -/
theorem readAlong_congr {L : SimplexCategoryᵒᵖ} {s s' : S.obj L} {x x' : OverSimplex P Z L}
    (hs : s = s') (hx : x = x') (h : x.base = f.app L s) (h' : x'.base = f.app L s') :
    readAlong α s x h = readAlong α s' x' h' := by
  subst hs hx
  rfl

/-- The label of a configuration over parameters. -/
theorem base_snd_app (L : SimplexCategoryᵒᵖ)
    (w : (pullback f (singOverLabel P Z) : SSet.{0}).obj L) :
    ((pullback.snd f (singOverLabel P Z)).app L w).base =
      f.app L ((pullback.fst f (singOverLabel P Z)).app L w) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := f) (g := singOverLabel P Z)) L) w :).symm

variable (f Z) in
/-- **Restriction along members over parameters `S`** of the maps out of members over `T`. -/
def singOverAlong : pullback f (singOverLabel P Z) ⟶ sing G Z where
  app L := ↾fun w ↦ readAlong α ((pullback.fst f (singOverLabel P Z)).app L w)
    ((pullback.snd f (singOverLabel P Z)).app L w) (base_snd_app L w)
  naturality L L' θ := by
    ext w
    have h : ((singOver P Z).map θ ((pullback.snd f (singOverLabel P Z)).app L w)).base =
        f.app L' (S.map θ ((pullback.fst f (singOverLabel P Z)).app L w)) :=
      (congrArg (T.map θ) (base_snd_app L w)).trans (NatTrans.naturality_apply f θ _).symm
    have h₁ := NatTrans.naturality_apply (pullback.fst f (singOverLabel P Z)) θ w
    have h₂ := NatTrans.naturality_apply (pullback.snd f (singOverLabel P Z)) θ w
    change readAlong α ((pullback.fst f (singOverLabel P Z)).app L'
        ((pullback f (singOverLabel P Z)).map θ w)) ((pullback.snd f (singOverLabel P Z)).app L'
        ((pullback f (singOverLabel P Z)).map θ w)) (base_snd_app L' _) =
      G.map θ.unop ≫ readAlong α ((pullback.fst f (singOverLabel P Z)).app L w)
        ((pullback.snd f (singOverLabel P Z)).app L w) (base_snd_app L w)
    exact (readAlong_congr α h₁ h₂ _ h).trans (readAlong_map α θ _ _ (base_snd_app L w) h)

variable {D : (Functor.Elements T)ᵒᵖ ⥤ Diagram N} {X X' A R Z : Diagram N}

/-- **On members which are those over the labels, restriction over the parameters is restriction
over the labels.** -/
theorem singOverAlong_precomp
    (b : elementDegree S ⋙ prism X ⟶ (CategoryOfElements.map f).op ⋙ D)
    (a : elementDegree T ⋙ prism A ⟶ D) (r : X' ⟶ X) (t : X' ⟶ A)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (s : S.obj L),
      Functor.whiskerRight r (tensorRight (SSet.stdSimplex.obj L.unop)) ≫ b.app (element s) =
        Functor.whiskerRight t (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
          a.app (element (f.app L s))) :
    singOverAlong f (P := prismedOver D)
        (graphOver (D := (CategoryOfElements.map f).op ⋙ D) b) Z ≫
          mapSpace.precomp r Z =
      (pullback.snd f _ ≫ singOverValue Z (graphOver a)) ≫ mapSpace.precomp t Z := by
  ext L c
  let x := (pullback.snd f (singOverLabel (prismedOver D) Z)).app L c
  let s := (pullback.fst f (singOverLabel (prismedOver D) Z)).app L c
  have hx : x.base = f.app L s := base_snd_app L c
  change Functor.whiskerRight r (tensorRight _) ≫ (graphOver b).app (element s) ≫
      x.read (𝟙 L) ((T.map_id_apply L _).trans hx) =
    Functor.whiskerRight t (tensorRight _) ≫ (graphOver a).app (element x.base) ≫ x.map
  have key : ∀ (x : OverSimplex (prismedOver D) Z L) (hx : x.base = f.app L s),
      Functor.whiskerRight r (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
          (graphOver (D := (CategoryOfElements.map f).op ⋙ D) b).app (element s) ≫
            x.read (𝟙 L) ((T.map_id_apply L _).trans hx) =
        Functor.whiskerRight t (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
          (graphOver a).app (element x.base) ≫ x.map := by
    rintro ⟨y, ψ⟩ (hy : y = f.app L s)
    subst hy
    rw [OverSimplex.read_id]
    refine diagram_hom_ext fun K l z ↦ congrArg (fun u ↦ (ψ.app K).app l u) ?_
    refine Prod.ext ?_ rfl
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (h L s) K) l) z :)
  exact key x hx

/-- **On the sections of maps out of a receiver, restriction along members over the parameters is
restriction along the members.** -/
theorem singOverAlong_members
    (a : elementDegree S ⋙ prism X ⟶ (CategoryOfElements.map f).op ⋙ D)
    (rec : D ⟶ (Functor.const _).obj R) (att : X ⋙ tensorRight S ⟶ R)
    (h : ∀ (m : SimplexCategory) (s : S.obj (op m)),
      a.app (element s) ≫ rec.app (element (f.app (op m) s)) = simplexOfParams X s ≫ att) :
    signedFamily f (memberSection Z (receiveOver rec)) (𝟙 _) ≫
      singOverAlong f (P := prismedOver D)
        (graphOver (D := (CategoryOfElements.map f).op ⋙ D) a) Z =
      uncurry (mapSpace.precomp att Z ≫ (tensorMapIso X Z S).hom) := by
  let F : SimplexFamily S (prism X) (prism R) :=
    simplexFamily (graphOver (D := (CategoryOfElements.map f).op ⋙ D) a ≫
      receiveOver (Functor.whiskerLeft (CategoryOfElements.map f).op rec))
  have hF : F.pull Z = 𝟙 S ▷ _ ≫ S ◁ mapSpace.precomp att Z ≫ Local.member X Z S :=
    F.pull_eq_member att (𝟙 S) fun m s ↦ diagram_hom_ext fun K l z ↦ Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h m s) K) l) z :) rfl
  refine Eq.trans (b := F.pull Z) ?_ ?_
  · have e : sectionFamily (memberSection Z (receiveOver rec)) =
        singOverMember Z (receiveOver rec) :=
      (congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _)
    ext L z
    let x : OverSimplex (prismedOver D) Z L :=
      (singOverMember Z (receiveOver rec)).app L (f.app L z.1, z.2)
    let l : S ⊗ mapSpace R Z ⟶ pullback f (singOverLabel (prismedOver D) Z) :=
      signedFamily f (memberSection Z (receiveOver rec)) (𝟙 _)
    let c := l.app L z
    have e₁ : l ≫ pullback.fst _ _ = fst S (mapSpace R Z) := pullback.lift_fst _ _ _
    have e₂ : l ≫ pullback.snd _ _ =
        (f ⊗ₘ 𝟙 _) ≫ sectionFamily (memberSection Z (receiveOver rec)) :=
      pullback.lift_snd _ _ _
    have h₁ : (pullback.fst f (singOverLabel (prismedOver D) Z)).app L c = z.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e₁ L) z
    have h₂ : (pullback.snd f (singOverLabel (prismedOver D) Z)).app L c = x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ L) z :).trans
        (congrArg (fun u : T ⊗ mapSpace R Z ⟶ singOver (prismedOver D) Z ↦
          u.app L (f.app L z.1, z.2)) e)
    change readAlong (graphOver (D := (CategoryOfElements.map f).op ⋙ D) a)
      ((pullback.fst f (singOverLabel (prismedOver D) Z)).app L c)
      ((pullback.snd f (singOverLabel (prismedOver D) Z)).app L c) (base_snd_app L c) = _
    refine (readAlong_congr _ h₁ h₂ _ rfl).trans ?_
    exact (congrArg (_ ≫ ·) (OverSimplex.read_id _ _)).trans (Category.assoc _ _ _).symm
  · rw [hF, MonoidalCategory.id_whiskerRight, Category.id_comp, uncurry_natural_left,
      Local.tensorMapIso, uncurry_curry]

end TangleGeneral.Glued

end
