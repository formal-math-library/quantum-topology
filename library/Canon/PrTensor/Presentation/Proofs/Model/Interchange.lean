import Canon.Other.Proofs.Category.DeligneProduct
import Canon.PrTensor.Presentation.Proofs.Model.Balancing
import Canon.PrTensor.Presentation.Proofs.Model.QuadrupleExtension

/-!
# Interchange of products with balanced products

For presentable linear categories, a balanced functor whose restriction to quadruples is a
Deligne–Kelly product of two balanced Deligne–Kelly products is itself one. This is the
interchange law of the two products.

* `BraidedDualizability.TensModel.exists_restrictBoth_natTrans`: transformations of bifunctors
  extend from bases.
* `BraidedDualizability.TensModel.isBalancedDeligneKellyProduct_of_isDeligneKellyProduct`: the
  interchange law.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Canon (Balancing BaseActions BalancedFunctor IsCocontinuousLinear IsCocontinuousBilinear
  IsDeligneKellyProduct CocontinuousLinearFunctor CocontinuousBalancedFunctor restrictBoth)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe w v u u₁ u₂ u₃ v₁ v₂ v₃

section Commutes

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V] {L : Type u} [Category.{v} L]
  {F F' F'' : U ⥤ V ⥤ L} {β : Balancing E F} {β' : Balancing E F'} {β'' : Balancing E F''}

/-- Transformations commuting with balancings compose to one. -/
theorem commutes_comp {t : F ⟶ F'} {t' : F' ⟶ F''}
    (h : β.Commutes β' fun x y => (t.app x).app y)
    (h' : β'.Commutes β'' fun x y => (t'.app x).app y) :
    β.Commutes β'' fun x y => ((t ≫ t').app x).app y := fun x c y => by
  simp only [NatTrans.comp_app]
  rw [reassoc_of% (h x c y), h' x c y, Category.assoc]

/-- The inverse of an isomorphism commuting with balancings commutes with them. -/
theorem commutes_inv {e : F ≅ F'} (h : β.Commutes β' fun x y => (e.hom.app x).app y) :
    β'.Commutes β fun x y => (e.inv.app x).app y := fun x c y => by
  rw [← cancel_epi ((e.hom.app (x ⊙ᵣ c)).app y), Iso.hom_inv_id_app_app_assoc,
    ← reassoc_of% (h x c y), Iso.hom_inv_id_app_app, Category.comp_id]

end Commutes

section Bases

variable {k : Type u} [Field k] {U : Type u₂} [Category.{v₂} U] {V : Type u₃} [Category.{v₃} V]
  {X Y L : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X] [Category.{u} Y]
  [Preadditive Y] [Linear k Y] [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L] {p : U ⥤ X} {p' : V ⥤ Y}
  (hp : IsBase k p) (hp' : IsBase k p') {T T' : X ⥤ Y ⥤ L}
  (hT : IsCocontinuousBilinear k T) (hS : IsCocontinuousBilinear k T')
include hp hp' hT hS

/-- Transformations of cocontinuous bifunctors agree as soon as they do on bases. -/
theorem restrictBoth_ext {α α' : T ⟶ T'}
    (h : ∀ x y, (α.app (p.obj x)).app (p'.obj y) = (α'.app (p.obj x)).app (p'.obj y)) :
    α = α' := by
  refine NatTrans.ext (funext fun Z => NatTrans.ext (funext fun W => ?_))
  exact hp.app_eq (hT.cocontinuousLinear_right W) (hS.cocontinuousLinear_right W)
    (fun Z => (α.app Z).app W) (fun Z => (α'.app Z).app W)
    (fun u => congr_app (α.naturality u) W) (fun u => congr_app (α'.naturality u) W)
    (fun x => congr_app (hp'.natTrans_ext (hT.cocontinuousLinear_left _)
      (hS.cocontinuousLinear_left _) (h x)) W) Z

/-- Cocontinuous bifunctors have the transformations of their restrictions to bases. -/
theorem exists_restrictBoth_natTrans (t : restrictBoth T p p' ⟶ restrictBoth T' p p') :
    ∃ α : T ⟶ T', ∀ x y, (α.app (p.obj x)).app (p'.obj y) = (t.app x).app y := by
  have hl := hT.cocontinuousLinear_left
  have hl' := hS.cocontinuousLinear_left
  choose a ha using fun x => hp'.exists_natTrans (hl (p.obj x)) (hl' (p.obj x)) (t.app x)
  have n : ∀ {x x' : U} (f : x ⟶ x') W,
      (T.map (p.map f)).app W ≫ (a x').app W = (a x).app W ≫ (T'.map (p.map f)).app W :=
    fun {x x'} f W => congr_app (hp'.natTrans_ext (hl _) (hl' _)
      (η := T.map (p.map f) ≫ a x') (θ := a x ≫ T'.map (p.map f)) fun y => by
        rw [NatTrans.comp_app, NatTrans.comp_app, ha, ha]
        exact congr_app (t.naturality f) y) W
  have hr := hT.cocontinuousLinear_right
  have hr' := hS.cocontinuousLinear_right
  choose b hb using fun W => hp.exists_natTrans (hr W) (hr' W)
    { app := fun x => (a x).app W, naturality := fun _ _ f => n f W }
  refine ⟨{ app := fun Z =>
              { app := fun W => (b W).app Z
                naturality := fun W W' g => ?_ }
            naturality := fun Z Z' u => NatTrans.ext (funext fun W => (b W).naturality u) },
    fun x y => (hb _ x).trans (ha x y)⟩
  exact congr_app (hp.natTrans_ext (hr W) (hr' W') (η := T.flip.map g ≫ b W')
    (θ := b W ≫ T'.flip.map g) fun x => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
      exact (a x).naturality g) Z

/-- Cocontinuous bifunctors have the isomorphisms of their restrictions to bases. -/
theorem exists_restrictBoth_natIso (t : restrictBoth T p p' ≅ restrictBoth T' p p') :
    ∃ α : T ≅ T', ∀ x y, (α.hom.app (p.obj x)).app (p'.obj y) = (t.hom.app x).app y := by
  obtain ⟨α, hα⟩ := exists_restrictBoth_natTrans hp hp' hT hS t.hom
  obtain ⟨α', hα'⟩ := exists_restrictBoth_natTrans hp hp' hS hT t.inv
  refine ⟨⟨α, α', restrictBoth_ext hp hp' hT hT fun x y => ?_,
    restrictBoth_ext hp hp' hS hS fun x y => ?_⟩, hα⟩
  · simp only [NatTrans.comp_app, hα, hα']
    exact Iso.hom_inv_id_app_app t x y
  · simp only [NatTrans.comp_app, hα, hα']
    exact Iso.inv_hom_id_app_app t x y

end Bases

section Balanced

variable {k : Type u} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type (u + 1)} [Category.{u} Q] [MonoidalCategory Q]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V]
  {X Y L : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X] [MonoidalRightAction Q X]
  [Category.{u} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction Q Y]
  [Category.{u} L] [Preadditive L] [Linear k L]
  {b : E ⥤ Q} [b.Monoidal] {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions b p p')

/-- A balanced transformation commutes with the balancings on bases. -/
theorem commutes_of_balanced {G G' : BalancedFunctor k Q X Y L} (η : G ⟶ G') :
    (balancing a G).Commutes (balancing a G')
      fun x y => (η.toNatTrans.app (p.obj x)).app (p'.obj y) := fun x c y => by
  change ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
      (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ _ =
    _ ≫ (G'.toFunctor.map (a.right x c).inv).app _ ≫ (G'.balance _ _ _).hom ≫
      (G'.toFunctor.obj (p.obj x)).map (a.left c y).hom
  rw [Category.assoc, Category.assoc, NatTrans.naturality, reassoc_of% η.comm,
    ← NatTrans.comp_app_assoc, η.toNatTrans.naturality, NatTrans.comp_app_assoc]

end Balanced

section Quadruples

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u₁} [Category.{v} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Preadditive R'] [Linear k R']
  {L : Type u} [Category.{v} L]
  (B : BalancedFunctor k D M N R) (B' : BalancedFunctor k D' M' N' R')

attribute [local instance] Canon.prodLeftAction Canon.prodRightAction

/-- The effect on quadruples of a transformation of bifunctors. -/
abbrev quadMap {H H' : R ⥤ R' ⥤ L} (τ : H ⟶ H') : quadFunctor B B' H ⟶ quadFunctor B B' H' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((Functor.whiskeringRight (N × N') (R × R') L).map
    (Functor.uncurry.map τ)))

/-- The effect on quadruples of a transformation commutes with the balancings. -/
theorem commutes_quadMap {H H' : R ⥤ R' ⥤ L} (τ : H ⟶ H') :
    (quadBalancing B B' H).Commutes (quadBalancing B B' H')
      fun x y => ((quadMap B B' τ).app x).app y :=
  fun x c y => (Functor.uncurry.map τ).naturality
    (Iso.prod (B.balance x.1 c.1 y.1) (B'.balance x.2 c.2 y.2)).hom

end Quadruples

variable {k : Type u} [Field k]
  {D D' M M' N N' R R' Q X Y Z : Type (u + 1)}
  [Category.{u} D] [MonoidalCategory D] [Category.{u} D'] [MonoidalCategory D']
  [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  [Category.{u} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  [Category.{u} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  [Category.{u} R] [Preadditive R] [Linear k R] [Category.{u} R'] [Preadditive R'] [Linear k R']
  [Category.{u} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [Category.{u} X] [Preadditive X] [Linear k X] [MonoidalRightAction Q X]
  [Category.{u} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction Q Y]
  [Category.{u} Z] [Preadditive Z] [Linear k Z]

attribute [local instance] Canon.prodLeftAction Canon.prodRightAction

variable {b : D × D' ⥤ Q} [b.Monoidal] {p : M × M' ⥤ X} {p' : N × N' ⥤ Y}
  (a : BaseActions b p p') (hb : IsBase k b) (hp : IsBase k p) (hp' : IsBase k p')
  (hX₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W))
  (hlp : IsCocontinuousBilinear k (Functor.curry.obj p))
  (hlp' : IsCocontinuousBilinear k (Functor.curry.obj p'))
include hb hp hp' hX₁ hX₂ hY₁ hY₂ hlp hlp'

open Canon.BalancedFunctor in
/-- The interchange law: a cocontinuous balanced functor which on quadruples is a Deligne–Kelly
product of two balanced Deligne–Kelly products is a balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_of_isDeligneKellyProduct {B : BalancedFunctor k D M N R}
    {B' : BalancedFunctor k D' M' N' R'} (hB : B.IsBalancedDeligneKellyProduct)
    (hB' : B'.IsBalancedDeligneKellyProduct)
    {H : R ⥤ R' ⥤ Z} (hH : IsDeligneKellyProduct k H) (G : BalancedFunctor k Q X Y Z)
    (hG : IsCocontinuousBilinear k G.toFunctor)
    (e : restrictBoth G.toFunctor p p' ≅ quadFunctor B B' H)
    (he : (balancing a G).Commutes (quadBalancing B B' H) fun x y => (e.hom.app x).app y) :
    G.IsBalancedDeligneKellyProduct := by
  refine ⟨hH.isLocallyPresentable, hG, fun L _ _ _ _ => ?_⟩
  let P := cocontinuousPostcomp hG L
  -- the restriction of a composite with `G`
  let c : (Z ⥤ L) → (R ⥤ R' ⥤ L) := fun T => H ⋙ (Functor.whiskeringRight R' Z L).obj T
  let eT : ∀ T : CocontinuousLinearFunctor k Z L,
      restrictBoth (P.obj T).obj.toFunctor p p' ≅ quadFunctor B B' (c T.obj) := fun T =>
    NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => T.obj.mapIso ((e.app x).app y))
      fun {y y'} g => by
        change T.obj.map _ ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg T.obj.map ((e.hom.app x).naturality g))
      fun {x x'} f => NatTrans.ext (funext fun y => by
        change T.obj.map _ ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg T.obj.map (congr_app (e.hom.naturality f) y))
  have heT : ∀ T, (balancing a (P.obj T).obj).Commutes (quadBalancing B B' (c T.obj))
      fun x y => ((eT T).hom.app x).app y := fun T x d y => by
    change (T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _) ≫ T.obj.map _ =
      T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg T.obj.map (he x d y)
  have hc : ∀ T : CocontinuousLinearFunctor k Z L, IsCocontinuousBilinear k (c T.obj) :=
    fun T => hH.isCocontinuousBilinear.comp k T.property
  have hc₁ := fun T => (hc T).cocontinuousLinear_left
  have hc₂ := fun T => (hc T).cocontinuousLinear_right
  have : P.Faithful := ⟨fun {T T'} τ τ' h => by
    refine ObjectProperty.hom_ext _ (hH.natTrans_ext T.property T'.property fun r r' => ?_)
    refine congr_app (congr_app (quadTrans_ext hB hB' (hc₁ T) (hc₂ T) (hc₁ T') (hc₂ T')
      (t := Functor.whiskerLeft H ((Functor.whiskeringRight R' Z L).map τ.hom))
      (t' := Functor.whiskerLeft H ((Functor.whiskeringRight R' Z L).map τ'.hom))
      fun m n m' n' => ?_) r) r'
    have h' : τ.hom.app ((G.toFunctor.obj (p.obj (m, m'))).obj (p'.obj (n, n'))) =
        τ'.hom.app ((G.toFunctor.obj (p.obj (m, m'))).obj (p'.obj (n, n'))) :=
      congrArg (fun t => ((Canon.BalancedTransformation.toNatTrans t.hom).app
        (p.obj (m, m'))).app (p'.obj (n, n'))) h
    let i := (e.app (m, m')).app (n, n')
    change τ.hom.app ((H.obj ((B.toFunctor.obj m).obj n)).obj _) = τ'.hom.app _
    rw [← cancel_epi (T.obj.map i.hom)]
    exact (τ.hom.naturality i.hom).trans ((congrArg (· ≫ _) h').trans
      (τ'.hom.naturality i.hom).symm)⟩
  have : P.Full := ⟨fun {T T'} η => by
    let t : quadFunctor B B' (c T.obj) ⟶ quadFunctor B B' (c T'.obj) :=
      (eT T).inv ≫ Functor.whiskerLeft p (Functor.whiskerRight η.hom.toNatTrans
        ((Functor.whiskeringLeft (N × N') Y L).obj p')) ≫ (eT T').hom
    obtain ⟨σ, hσ⟩ := exists_quadTrans hB hB' (hc₁ T) (hc₂ T) (hc₁ T') (hc₂ T') t
      (commutes_comp (commutes_inv (heT T))
        (commutes_comp (commutes_of_balanced a η.hom) (heT T')))
    obtain ⟨τ, hτ⟩ := hH.exists_natTrans T.property T'.property σ
    refine ⟨ObjectProperty.homMk τ, ObjectProperty.hom_ext _ (hom_ext
      (restrictBoth_ext hp hp' (P.obj T).property (P.obj T').property fun x y => ?_))⟩
    let i : (G.toFunctor.obj (p.obj x)).obj (p'.obj y) ≅
        (H.obj ((B.toFunctor.obj x.1).obj y.1)).obj ((B'.toFunctor.obj x.2).obj y.2) :=
      (e.app x).app y
    change τ.app ((G.toFunctor.obj (p.obj x)).obj (p'.obj y)) =
      (η.hom.toNatTrans.app (p.obj x)).app (p'.obj y)
    refine (cancel_mono (T'.obj.map i.hom)).1 ?_
    rw [← τ.naturality i.hom]
    refine (congrArg (T.obj.map i.hom ≫ ·) ((hτ _ _).trans (hσ x y))).trans ?_
    change T.obj.map i.hom ≫ T.obj.map i.inv ≫ _ ≫ T'.obj.map i.hom = _
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl⟩
  have : P.EssSurj := ⟨fun K => by
    obtain ⟨H', hH'₁, hH'₂, e', he'⟩ := exists_quadBifunctor hB hB' (balancing a K.obj)
      (fun m' y => (((hlp.cocontinuousLinear_right m').comp
          (K.property.cocontinuousLinear_right (p'.obj y))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun x n' => (((hlp'.cocontinuousLinear_right n').comp
          (K.property.cocontinuousLinear_left (p.obj x))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun m y => (((hlp.cocontinuousLinear_left m).comp
          (K.property.cocontinuousLinear_right (p'.obj y))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun x n => (((hlp'.cocontinuousLinear_left n).comp
          (K.property.cocontinuousLinear_left (p.obj x))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm)))
    obtain ⟨T, hT, ⟨i⟩⟩ := hH.exists_functor H' ⟨hH'₁, hH'₂⟩
    let T₀ : CocontinuousLinearFunctor k Z L := ⟨T, hT⟩
    let q : quadFunctor B B' (c T) ≅ quadFunctor B B' H' :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (((Functor.whiskeringRight (N × N') (R × R') L).mapIso (Functor.uncurry.mapIso i))))
    let j : restrictBoth (P.obj T₀).obj.toFunctor p p' ≅ restrictBoth K.obj.toFunctor p p' :=
      eT T₀ ≪≫ q ≪≫ e'
    have hj : (balancing a (P.obj T₀).obj).Commutes (balancing a K.obj)
        fun x y => (j.hom.app x).app y :=
      commutes_comp (heT T₀) (commutes_comp (commutes_quadMap B B' i.hom) he')
    obtain ⟨α, hα⟩ := exists_restrictBoth_natIso hp hp' (P.obj T₀).property K.property j
    have bal := fun {G G' : BalancedFunctor k Q X Y L} =>
      balanced_of_commutes a hb hp hp' hX₁ hX₂ hY₁ hY₂ (G := G) (G' := G')
    refine ⟨T₀, ⟨ObjectProperty.isoMk _
      ⟨⟨α.hom, bal (P.obj T₀).property K.property α.hom ?_⟩,
        ⟨α.inv, bal K.property (P.obj T₀).property α.inv ?_⟩,
        hom_ext α.hom_inv_id, hom_ext α.inv_hom_id⟩⟩⟩
    · simp only [hα]
      exact hj
    · have h' : ∀ x y, (α.inv.app (p.obj x)).app (p'.obj y) = (j.inv.app x).app y := fun x y => by
        rw [← cancel_epi ((j.hom.app x).app y), Iso.hom_inv_id_app_app, ← hα,
          Iso.hom_inv_id_app_app]
        rfl
      simp only [h']
      exact commutes_inv hj⟩
  exact { }

end BraidedDualizability.TensModel
