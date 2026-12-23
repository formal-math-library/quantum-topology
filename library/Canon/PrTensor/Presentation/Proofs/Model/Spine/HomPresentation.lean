import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Canon.PrTensor.Presentation.Proofs.Model.Spine.CollagePresentation

/-!
# Collage morphisms on pairs through a point

The values of a morphism, of its comparisons and of icons on pairs meeting at a point `p` present
them on the composite. When composition through `p` is universal this determines icons and lets
one build their components.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

open PairPresentation

variable {i j p q r : P}

/-- The value of a collage morphism given on pairs meeting at `p`. -/
def presentation (F : CollageHom B B') (h : i ≤ p) (h' : p ≤ q) :
    PairPresentation (B.balanced h h') (B'.balanced h h') where
  functor := F.app i q (h.trans h')
  cocontinuous := F.cocontinuous i q (h.trans h')
  fst := F.app i p h
  snd := F.app p q h'
  scalar c := (F.app p p le_rfl).obj c
  fstIso W c := (F.μ h le_rfl W c).symm
  sndIso c n := F.μ le_rfl h' c n
  iso W n := (F.μ h h' W n).symm
  iso_naturality_left g n := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr (F.μ_naturality_left h h' g n).symm
  iso_naturality_right W _ _ e := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr (F.μ_naturality_right h h' W e).symm
  iso_balance W c n := by
    change (F.app i q (h.trans h')).map (B.assoc h le_rfl h' W c n).hom ≫
        (F.μ h h' W (B.mul le_rfl h' c n)).inv =
      (F.μ h h' (B.mul h le_rfl W c) n).inv ≫ B'.mulRight h h' (F.μ h le_rfl W c).inv _ ≫
        (B'.assoc h le_rfl h' _ _ _).hom ≫ B'.mulLeft h h' _ (F.μ le_rfl h' c n).hom
    rw [Iso.eq_inv_comp, ← cancel_epi (B'.mulRight h h' (F.μ h le_rfl W c).hom
      ((F.app p q h').obj n)), ← cancel_mono (F.μ h h' W (B.mul le_rfl h' c n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact F.μ_assoc h le_rfl h' W c n

/-- The comparison, as a transformation in the second variable. -/
def μLastIso (F : CollageHom B B') (h : i ≤ j) (h' : j ≤ q) (X : B.Cell i j h) :
    F.app j q h' ⋙ (B'.comp h h').obj ((F.app i j h).obj X) ≅
      (B.comp h h').obj X ⋙ F.app i q (h.trans h') :=
  NatIso.ofComponents (fun Z ↦ F.μ h h' X Z) fun e ↦ F.μ_naturality_right h h' X e

/-- The comparison, as a transformation in the first variable. -/
def μFirstIso (F : CollageHom B B') (h : i ≤ q) (h' : q ≤ r) (t : B.Cell q r h') :
    F.app i q h ⋙ (B'.comp h h').flip.obj ((F.app q r h').obj t) ≅
      (B.comp h h').flip.obj t ⋙ F.app i r (h.trans h') :=
  NatIso.ofComponents (fun Z ↦ F.μ h h' Z t) fun e ↦ F.μ_naturality_left h h' e t

theorem isPresented_μLast (F : CollageHom B B') (h : i ≤ j) (h' : j ≤ p) (h'' : p ≤ q)
    (X : B.Cell i j h) :
    IsPresented
      ((F.presentation h' h'').comp (B'.leftPresentation h h' h'' ((F.app i j h).obj X)))
      ((B.leftPresentation h h' h'' X).comp (F.presentation (h.trans h') h''))
      (F.μLastIso h (h'.trans h'') X).hom (fun W ↦ (F.μ h h' X W).hom) fun _ ↦ 𝟙 _ := fun W n ↦ by
  change (F.μ h (h'.trans h'') X (B.mul h' h'' W n)).hom ≫
      (F.app i q _).map (B.assoc h h' h'' X W n).inv ≫
      (F.μ (h.trans h') h'' (B.mul h h' X W) n).inv =
    (B'.mulLeft h (h'.trans h'') _ (F.μ h' h'' W n).inv ≫ (B'.assoc h h' h'' _ _ _).inv) ≫
      B'.mulRight (h.trans h') h'' (F.μ h h' X W).hom _ ≫
        B'.mulLeft (h.trans h') h'' _ (𝟙 ((F.app p q h'').obj n))
  rw [Collage.mulLeft, Collage.mulLeft, CategoryTheory.Functor.map_id, Category.comp_id,
    ← cancel_epi (((B'.comp h (h'.trans h'')).obj ((F.app i j h).obj X)).map (F.μ h' h'' W n).hom),
    ← cancel_epi (B'.assoc h h' h'' ((F.app i j h).obj X) ((F.app j p h').obj W)
      ((F.app p q h'').obj n)).hom]
  rw [← reassoc_of% (F.μ_assoc h h' h'' X W n)]
  simp [← Functor.map_comp_assoc]

theorem isPresented_μFirst (F : CollageHom B B') (h : i ≤ p) (h' : p ≤ q) (h'' : q ≤ r)
    (t : B.Cell q r h'') :
    IsPresented
      ((F.presentation h h').comp (B'.rightPresentation h h' h'' ((F.app q r h'').obj t)))
      ((B.rightPresentation h h' h'' t).comp (F.presentation h (h'.trans h'')))
      (F.μFirstIso (h.trans h') h'' t).hom (fun _ ↦ 𝟙 _) fun n ↦ (F.μ h' h'' n t).hom :=
    fun W n ↦ by
  change (F.μ (h.trans h') h'' (B.mul h h' W n) t).hom ≫
      (F.app i r _).map (B.assoc h h' h'' W n t).hom ≫
      (F.μ h (h'.trans h'') W (B.mul h' h'' n t)).inv =
    (B'.mulRight (h.trans h') h'' (F.μ h h' W n).inv _ ≫ (B'.assoc h h' h'' _ _ _).hom) ≫
      B'.mulRight h (h'.trans h'') (𝟙 ((F.app i p h).obj W)) _ ≫
        B'.mulLeft h (h'.trans h'') _ (F.μ h' h'' n t).hom
  rw [← cancel_epi (B'.mulRight (h.trans h') h'' (F.μ h h' W n).hom ((F.app q r h'').obj t)),
    reassoc_of% (F.μ_assoc h h' h'' W n t)]
  simp [Collage.mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

variable {F G : CollageHom B B'}

theorem isPresented_icon (η : F ⟶ G) (h : i ≤ p) (h' : p ≤ q) :
    IsPresented (F.presentation h h') (G.presentation h h') (η.app i q (h.trans h'))
      (fun W ↦ (η.app i p h).app W) fun n ↦ (η.app p q h').app n := fun W n ↦ by
  change (η.app i q _).app (B.mul h h' W n) ≫ (G.μ h h' W n).inv =
    (F.μ h h' W n).inv ≫ B'.mulRight h h' _ _ ≫ B'.mulLeft h h' _ _
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact η.μ_comm h h' W n

/-- An icon is known by its components on the two sides of a universal composition. -/
theorem app_ext_of_through {h : i ≤ p} {h' : p ≤ q}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct)
    {η θ : F ⟶ G} (h₁ : η.app i p h = θ.app i p h) (h₂ : η.app p q h' = θ.app p q h') :
    η.app i q (h.trans h') = θ.app i q (h.trans h') :=
  IsPresented.unique hu (isPresented_icon η h h') (isPresented_icon θ h h')
    (fun W ↦ NatTrans.congr_app h₁ W) fun n ↦ NatTrans.congr_app h₂ n

/-- Compatible transformations on the two sides of a universal composition present one on it. -/
theorem exists_app_of_through {h : i ≤ p} {h' : p ≤ q}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct)
    (a : F.app i p h ⟶ G.app i p h) (c : F.app p p le_rfl ⟶ G.app p p le_rfl)
    (b : F.app p q h' ⟶ G.app p q h')
    (ha : ∀ W d, (F.μ h le_rfl W d).hom ≫ a.app (B.mul h le_rfl W d) =
      B'.mulRight h le_rfl (a.app W) ((F.app p p le_rfl).obj d) ≫
        B'.mulLeft h le_rfl ((G.app i p h).obj W) (c.app d) ≫ (G.μ h le_rfl W d).hom)
    (hb : ∀ d n, (F.μ le_rfl h' d n).hom ≫ b.app (B.mul le_rfl h' d n) =
      B'.mulRight le_rfl h' (c.app d) ((F.app p q h').obj n) ≫
        B'.mulLeft le_rfl h' ((G.app p p le_rfl).obj d) (b.app n) ≫ (G.μ le_rfl h' d n).hom) :
    ∃ η : F.app i q (h.trans h') ⟶ G.app i q (h.trans h'),
      IsPresented (F.presentation h h') (G.presentation h h') η (fun W ↦ a.app W)
        fun n ↦ b.app n :=
  exists_isPresented (S := F.presentation h h') (T := G.presentation h h') hu (fun W ↦ a.app W)
    (fun n ↦ b.app n) (fun d ↦ c.app d) (fun f ↦ a.naturality f) (fun f ↦ b.naturality f)
    (fun W d ↦ by
      change a.app (B.mul h le_rfl W d) ≫ (G.μ h le_rfl W d).inv =
        (F.μ h le_rfl W d).inv ≫ B'.mulRight h le_rfl _ _ ≫ B'.mulLeft h le_rfl _ _
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
      exact ha W d)
    (fun d n ↦ hb d n)

/-- A transformation presented by the components of an icon on the two sides is its component. -/
theorem app_eq_of_isPresented {h : i ≤ p} {h' : p ≤ q}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct)
    (η : F ⟶ G) {w : F.app i q (h.trans h') ⟶ G.app i q (h.trans h')}
    {a : ∀ W, (F.app i p h).obj W ⟶ (G.app i p h).obj W}
    {b : ∀ n, (F.app p q h').obj n ⟶ (G.app p q h').obj n}
    (hw : IsPresented (F.presentation h h') (G.presentation h h') w a b)
    (ha : ∀ W, a W = (η.app i p h).app W) (hb : ∀ n, b n = (η.app p q h').app n) :
    w = η.app i q (h.trans h') :=
  IsPresented.unique hu hw (isPresented_icon η h h') ha hb

/-- Presented components commute with the comparisons of composition on the left as soon as their
presentations do. -/
theorem μ_comm_of_isPresented_last {h : i ≤ j} {h' : j ≤ p} {h'' : p ≤ q}
    (hu : (B.balanced h' h'').IsBalancedDeligneKellyProduct) {X : B.Cell i j h}
    (f : (F.app i j h).obj X ⟶ (G.app i j h).obj X)
    {a : ∀ W, (F.app j p h').obj W ⟶ (G.app j p h').obj W}
    {a' : ∀ W, (F.app i p (h.trans h')).obj W ⟶ (G.app i p (h.trans h')).obj W}
    {b : ∀ n, (F.app p q h'').obj n ⟶ (G.app p q h'').obj n}
    {w : F.app j q (h'.trans h'') ⟶ G.app j q (h'.trans h'')}
    {w' : F.app i q (h.trans (h'.trans h'')) ⟶ G.app i q (h.trans (h'.trans h''))}
    (hw : IsPresented (F.presentation h' h'') (G.presentation h' h'') w a b)
    (hw' : IsPresented (F.presentation (h.trans h') h'') (G.presentation (h.trans h') h'') w' a' b)
    (hc : ∀ W, (F.μ h h' X W).hom ≫ a' (B.mul h h' X W) =
      B'.mulRight h h' f _ ≫ B'.mulLeft h h' _ (a W) ≫ (G.μ h h' X W).hom)
    (Z : B.Cell j q (h'.trans h'')) :
    (F.μ h (h'.trans h'') X Z).hom ≫ w'.app (B.mul h (h'.trans h'') X Z) =
      B'.mulRight h (h'.trans h'') f _ ≫ B'.mulLeft h (h'.trans h'') _ (w.app Z) ≫
        (G.μ h (h'.trans h'') X Z).hom :=
  (NatTrans.congr_app (IsPresented.unique hu
    ((isPresented_μLast F h h' h'' X).comp (hw'.whiskerLeft (B.leftPresentation h h' h'' X)))
    ((((B'.isPresented_leftMap h h' h'' f).whiskerLeft (F.presentation h' h'')).comp
      (hw.whiskerRight (B'.leftPresentation h h' h'' ((G.app i j h).obj X)))).comp
        (isPresented_μLast G h h' h'' X))
    (fun W ↦ (hc W).trans (Category.assoc _ _ _).symm)
    fun _ ↦ (Category.comp_id _).symm) Z).trans (Category.assoc _ _ _)

/-- Presented components commute with the comparisons of composition on the right as soon as their
presentations do. -/
theorem μ_comm_of_isPresented_first {h : i ≤ p} {h' : p ≤ q} {h'' : q ≤ r}
    (hu : (B.balanced h h').IsBalancedDeligneKellyProduct) {t : B.Cell q r h''}
    (f : (F.app q r h'').obj t ⟶ (G.app q r h'').obj t)
    {a : ∀ W, (F.app i p h).obj W ⟶ (G.app i p h).obj W}
    {b : ∀ n, (F.app p q h').obj n ⟶ (G.app p q h').obj n}
    {b' : ∀ n, (F.app p r (h'.trans h'')).obj n ⟶ (G.app p r (h'.trans h'')).obj n}
    {w : F.app i q (h.trans h') ⟶ G.app i q (h.trans h')}
    {w' : F.app i r ((h.trans h').trans h'') ⟶ G.app i r ((h.trans h').trans h'')}
    (hw : IsPresented (F.presentation h h') (G.presentation h h') w a b)
    (hw' : IsPresented (F.presentation h (h'.trans h'')) (G.presentation h (h'.trans h'')) w' a b')
    (hc : ∀ n, (F.μ h' h'' n t).hom ≫ b' (B.mul h' h'' n t) =
      B'.mulRight h' h'' (b n) _ ≫ B'.mulLeft h' h'' _ f ≫ (G.μ h' h'' n t).hom)
    (Z : B.Cell i q (h.trans h')) :
    (F.μ (h.trans h') h'' Z t).hom ≫ w'.app (B.mul (h.trans h') h'' Z t) =
      B'.mulRight (h.trans h') h'' (w.app Z) _ ≫ B'.mulLeft (h.trans h') h'' _ f ≫
        (G.μ (h.trans h') h'' Z t).hom :=
  (NatTrans.congr_app (IsPresented.unique hu
    ((isPresented_μFirst F h h' h'' t).comp (hw'.whiskerLeft (B.rightPresentation h h' h'' t)))
    (((hw.whiskerRight (B'.rightPresentation h h' h'' ((F.app q r h'').obj t))).comp
      ((B'.isPresented_rightMap h h' h'' f).whiskerLeft (G.presentation h h'))).comp
        (isPresented_μFirst G h h' h'' t))
    (fun W ↦ (Category.id_comp (a W)).trans
      ((Category.comp_id _).trans (Category.comp_id (a W))).symm)
    fun n ↦ (hc n).trans (Category.assoc _ _ _).symm) Z).trans (Category.assoc _ _ _)

end BraidedDualizability.TensModel.CollageHom

end
