import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomGlueCoherence

/-!
# Gluing of collage morphisms

A morphism on the old points and one on the two last points, with an isomorphism between them at
the shared point, come from a morphism on all points: it restricts to the first exactly and to the
second up to an icon extending the given isomorphism.

## Main results

* `CollageHom.exists_glue_hom`: the gluing of two morphisms.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u

theorem Collage.mul_id_id {k : Type u} [Field k] {P : Type} [Preorder P] (C : Collage k P)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : C.Cell i j h) (Y : C.Cell j l h') :
    C.mulRight h h' (𝟙 X) Y ≫ C.mulLeft h h' X (𝟙 Y) = 𝟙 _ := by
  simp [Collage.mulLeft, Collage.mulRight]

theorem Collage.mul_id_id_comp {k : Type u} [Field k] {P : Type} [Preorder P] (C : Collage k P)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : C.Cell i j h) (Y : C.Cell j l h')
    {Z : C.Cell i l (h.trans h')} (f : C.mul h h' X Y ⟶ Z) :
    C.mulRight h h' (𝟙 X) Y ≫ C.mulLeft h h' X (𝟙 Y) ≫ f = f := by
  simp [Collage.mulLeft, Collage.mulRight]

theorem Collage.mulRight_id_comp {k : Type u} [Field k] {P : Type} [Preorder P] (C : Collage k P)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : C.Cell i j h} (f : X ⟶ X') (Y : C.Cell j l h')
    {Z : C.Cell i l (h.trans h')} (g : C.mul h h' X' Y ⟶ Z) :
    C.mulRight h h' f Y ≫ C.mulLeft h h' X' (𝟙 Y) ≫ g = C.mulRight h h' f Y ≫ g := by
  simp [Collage.mulLeft]

namespace CollageHom

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {B B' : Collage k (WithTop (WithTop I))}
  (s : CollageHom (B.restrict (Tail.oldPoints I)) (B'.restrict (Tail.oldPoints I)))
  (t : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)))
  (ξ : atJunctionOld s ≅ atJunctionLast t) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

open PairPresentation

/-- The values of the glued morphism on all categories. -/
def gluedApp : ∀ i j (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h
  | some _, some _, h => oldHom s h
  | some x, none, _ => newHom s t ξ hB x
  | none, none, _ => endApp s t ξ
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- The comparisons for composition in the glued morphism. -/
def gluedμ : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h'),
    B'.mul h h' ((gluedApp s t ξ hB i j h).obj X) ((gluedApp s t ξ hB j l h').obj Y) ≅
      (gluedApp s t ξ hB i l (h.trans h')).obj (B.mul h h' X Y)
  | some x, some y, some z, h, h' => fun X Y ↦
    s.μ (i := x) (j := y) (l := z) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X Y
  | some _, some _, none, h, _ => fun X Z ↦ (newμLast s t ξ hB h X).app Z
  | some x, none, none, _, _ => fun Z d ↦ (newμFirst s t ξ hB x d).app Z
  | none, none, none, _, _ => fun d d' ↦
    (rightHom s t ξ).μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl d d'
  | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
  | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

/-- The comparisons for units in the glued morphism. -/
def gluedε : ∀ i, B'.unit i ≅ (gluedApp s t ξ hB i i le_rfl).obj (B.unit i)
  | some x => s.ε x
  | none => (rightHom s t ξ).ε ⊤

/-- The morphism on all points made from `s` and `t`. -/
def glue : CollageHom B B' where
  app := gluedApp s t ξ hB
  cocontinuous i j h :=
    match i, j, h with
    | some x, some y, h => s.cocontinuous x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ => (newPresentation s t ξ hB x).cocontinuous
    | none, none, _ => (rightHom s t ξ).cocontinuous ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  isEquivalence
    | some x => s.isEquivalence x
    | none => (rightHom s t ξ).isEquivalence ⊤
  μ := gluedμ s t ξ hB
  ε := gluedε s t ξ hB
  μ_naturality_left {i j l} h h' :=
    match i, j, l, h, h' with
    | some x, some y, some z, h, h' => s.μ_naturality_left (i := x) (j := y) (l := z)
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some _, some _, none, h, _ => fun f Z ↦ newμLast_naturality s t ξ hB h f Z
    | some x, none, none, _, _ => fun f d ↦ (newμFirst s t ξ hB x d).hom.naturality f
    | none, none, none, _, _ => (rightHom s t ξ).μ_naturality_left (i := ⊤) (j := ⊤) (l := ⊤)
      le_rfl le_rfl
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  μ_naturality_right {i j l} h h' :=
    match i, j, l, h, h' with
    | some x, some y, some z, h, h' => s.μ_naturality_right (i := x) (j := y) (l := z)
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some _, some _, none, h, _ => fun X _ _ g ↦ (newμLast s t ξ hB h X).hom.naturality g
    | some x, none, none, _, _ => fun Z _ _ e ↦ newμFirst_naturality s t ξ hB x Z e
    | none, none, none, _, _ => (rightHom s t ξ).μ_naturality_right (i := ⊤) (j := ⊤) (l := ⊤)
      le_rfl le_rfl
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  μ_assoc {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some x, some y, some z, some v, h, h', h'' => s.μ_assoc (i := x) (j := y) (l := z) (p := v)
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') (WithTop.coe_le_coe.1 h'')
    | some _, some _, some _, none, h, h', _ => fun X Y Z ↦
      newμLast_assoc s t ξ hB h h' X Y Z
    | some _, some _, none, none, h, _, _ => fun X Z d ↦ newμMiddle_assoc s t ξ hB h X Z d
    | some x, none, none, none, _, _, _ => fun Z d d' ↦ newμFirst_assoc s t ξ hB x Z d d'
    | none, none, none, none, _, _, _ => (rightHom s t ξ).μ_assoc (i := ⊤) (j := ⊤) (l := ⊤)
      (p := ⊤) le_rfl le_rfl le_rfl
    | _, _, none, some v, _, _, h'' => absurd h'' (WithTop.not_top_le_coe v)
    | _, none, some z, _, _, h', _ => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe y)
  μ_lu {i j} h :=
    match i, j, h with
    | some x, some y, h => s.μ_lu (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => fun Z ↦ newμLast_unit s t ξ hB x Z
    | none, none, _ => (rightHom s t ξ).μ_lu (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  μ_ru {i j} h :=
    match i, j, h with
    | some x, some y, h => s.μ_ru (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => fun Z ↦ newμFirst_unit s t ξ hB x Z
    | none, none, _ => (rightHom s t ξ).μ_ru (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- On the old points the glued morphism is `s`. -/
theorem glue_restrict_old : (glue s t ξ hB).restrict (Tail.oldPoints I) = s := rfl

/-- At the shared point the extension is isomorphic to the value of `rightHom`. -/
theorem exists_glue_junctionIso :
    ∃ e : newHom s t ξ hB ⊤ ≅ newApp s t ξ,
      IsPresented (newPresentation s t ξ hB ⊤)
        ((rightHom s t ξ).presentation (i := firstLast) (p := firstLast) (q := ⊤) le_rfl le_top)
        e.hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ := by
  refine exists_isPresented_iso (S := newPresentation s t ξ hB ⊤)
    (T := (rightHom s t ξ).presentation (i := firstLast) (p := firstLast) (q := ⊤) le_rfl le_top)
    (universal_junction hB ⊤) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ 𝟙 _) ?_ ?_ ?_ ?_
  · intro m m' f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro n n' g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m c
    have e : ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := firstLast) le_rfl le_rfl
        m c) = s.μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl m c :=
      Iso.ext (rightHom_μ s t ξ m c)
    change 𝟙 _ ≫ ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := firstLast) le_rfl
      le_rfl m c).inv = (s.μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl m c).inv ≫
        B'.mulRight le_rfl le_rfl (𝟙 _) _ ≫ B'.mulLeft le_rfl le_rfl _ (𝟙 _)
    rw [e]
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (B'.mul_id_id le_rfl le_rfl _ _)).trans (Category.comp_id _)).symm
  · intro c n
    exact (Category.comp_id _).trans (B'.mul_id_id_comp le_rfl le_top _ _ _).symm

/-- On the two last points the glued morphism is isomorphic to `t`, compatibly with `ξ`. -/
theorem exists_restrict_lastIcon :
    ∃ e : (glue s t ξ hB).restrict (Tail.lastPoints I) ≅ rightHom s t ξ,
      e.hom.app firstLast firstLast le_rfl = 𝟙 _ := by
  obtain ⟨e, he⟩ := exists_glue_junctionIso s t ξ hB
  let app : ∀ i j (h : i ≤ j), ((glue s t ξ hB).restrict (Tail.lastPoints I)).app i j h ≅
      (rightHom s t ξ).app i j h
    | some ⟨⟩, some ⟨⟩, _ => Iso.refl _
    | some ⟨⟩, none, _ => e
    | none, none, _ => Iso.refl _
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  let η : (glue s t ξ hB).restrict (Tail.lastPoints I) ⟶ rightHom s t ξ :=
    { app := fun i j h ↦ (app i j h).hom
      μ_comm := fun {i j l} h h' ↦
        match i, j, l, h, h' with
        | some ⟨⟩, some ⟨⟩, some ⟨⟩, _, _ => fun c c' ↦
          (Category.comp_id _).trans ((rightHom_μ s t ξ c c').symm.trans
            (B'.mul_id_id_comp le_rfl le_rfl _ _ _).symm)
        | some ⟨⟩, some ⟨⟩, none, _, _ => fun c Z ↦
          (NatTrans.congr_app (IsPresented.unique (universal_junction hB ⊤)
            ((isPresented_newμLast s t ξ hB le_rfl c).comp
              (he.whiskerLeft (B.leftPresentation le_rfl (le_junction ⊤) le_top c)))
            (((he.whiskerRight (B'.leftPresentation le_rfl (le_junction ⊤) le_top
              ((midApp s).obj c))).comp
              (isPresented_μLast (rightHom s t ξ) (i := firstLast) (j := firstLast)
                (p := firstLast) (q := ⊤) le_rfl le_rfl le_top c)))
            (fun V ↦ by
              simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp,
                Functor.comp_obj]
              exact (Category.comp_id _).trans ((rightHom_μ s t ξ c V).symm.trans
                ((congrArg (· ≫ _) (((B'.comp le_rfl le_rfl).obj ((midApp s).obj c)).map_id
                  ((midApp s).obj V))).trans (Category.id_comp _)).symm))
            fun n ↦ by
              simp [Collage.leftPresentation, PairPresentation.comp]
              rfl) Z).trans
            (((congrArg (· ≫ _) (congrArg (fun q ↦ NatTrans.app q _)
              ((B'.comp le_rfl le_top).map_id _))).trans (Category.id_comp _)).symm)
        | some ⟨⟩, none, none, _, _ => fun Z d ↦
          (NatTrans.congr_app (IsPresented.unique (universal_junction hB ⊤)
            ((isPresented_newμFirst s t ξ hB ⊤ d).comp
              (he.whiskerLeft (B.rightPresentation (le_junction ⊤) le_top le_rfl d)))
            (((he.whiskerRight (B'.rightPresentation (le_junction ⊤) le_top le_rfl
              ((endApp s t ξ).obj d))).comp
              (isPresented_μFirst (rightHom s t ξ) (i := firstLast) (p := firstLast) (q := ⊤)
                (r := ⊤) le_rfl le_top le_rfl d)))
            (fun V ↦ by
              simp [Collage.rightPresentation, PairPresentation.comp]
              rfl)
            fun n ↦ by
              simp only [Collage.rightPresentation, Functor.id_obj, PairPresentation.comp,
                Functor.comp_obj, Functor.flip_obj_obj]
              exact (Category.comp_id _).trans ((congrArg (fun q ↦ q ≫
                ((rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n d).hom)
                  (CategoryTheory.Functor.map_id ((B'.comp (i := junction I) le_top le_rfl).flip.obj
                    ((endApp s t ξ).obj d)) ((newApp s t ξ).obj n))).trans
                (Category.id_comp _)).symm) Z).trans
            (B'.mulRight_id_comp (i := junction I) le_top le_rfl (e.hom.app Z)
              ((endApp s t ξ).obj d) _).symm
        | none, none, none, _, _ => fun d d' ↦
          (Category.comp_id _).trans (B'.mul_id_id_comp le_rfl le_rfl _ _ _).symm
        | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
        | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
      ε_comm := fun i ↦ match i with
        | some ⟨⟩ => (Category.comp_id _).trans (rightHom_ε s t ξ).symm
        | none => Category.comp_id _ }
  exact ⟨isoMk η (fun i j h ↦ (app i j h).inv) (fun i j h ↦ (app i j h).hom_inv_id)
    fun i j h ↦ (app i j h).inv_hom_id, rfl⟩

include hB

/-- Two morphisms isomorphic at the shared point are, up to icons, restrictions of one morphism. -/
theorem exists_glue_hom :
    ∃ (F : CollageHom B B') (u : F.restrict (Tail.oldPoints I) ≅ s)
      (v : F.restrict (Tail.lastPoints I) ≅ t),
      u.hom.app ⊤ ⊤ le_rfl ≫ ξ.hom.app PUnit.unit PUnit.unit le_rfl =
        v.hom.app firstLast firstLast le_rfl := by
  obtain ⟨e, he⟩ := exists_restrict_lastIcon s t ξ hB
  refine ⟨glue s t ξ hB, eqToIso (glue_restrict_old s t ξ hB),
    e ≪≫ (t.conjIso (lastApps s t) (lastAppsIso s t ξ)).symm, ?_⟩
  change 𝟙 _ ≫ _ = e.hom.app firstLast firstLast le_rfl ≫
    ξ.hom.app PUnit.unit PUnit.unit le_rfl
  rw [he]
  rfl

end CollageHom

end BraidedDualizability.TensModel

end
