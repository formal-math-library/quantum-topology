import Canon.PrTensor.Presentation.Proofs.Model.Level
import Canon.PrTensor.Presentation.Proofs.Model.QuadrupleExtension
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Presentation

/-!
# Bifunctors on two relative products given on quadruples

A bifunctor on the targets of two balanced functors with values in the target of a third, and
cocontinuous linear in each variable, is presented by a bifunctor of the first factors, one of the
second factors, a map of pairs of acting objects and a comparison on quadruples of objects that
respects the balancings. Transformations of such bifunctors are read off on the factors: they are
unique with given components, exist when the components respect the actions, and follow
composition with presented functors on either end.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

attribute [local instance] prodLeftAction prodRightAction

universe w v u u₁ u₁' u₂ u₂' u₃ u₃' u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u₁'} [Category.{v} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₂'} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₃'} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Preadditive R'] [Linear k R']
  {C'' : Type u₄} [Category.{v} C''] [MonoidalCategory C'']
  {M'' : Type u₅} [Category.{v} M''] [Preadditive M''] [Linear k M'']
  [MonoidalRightAction C'' M'']
  {N'' : Type u₆} [Category.{v} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction C'' N'']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A pair of isomorphisms under a bifunctor. -/
def bimapIso {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃] (H : C₁ ⥤ C₂ ⥤ C₃)
    {X X' : C₁} (f : X ≅ X') {Y Y' : C₂} (g : Y ≅ Y') : (H.obj X).obj Y ≅ (H.obj X').obj Y' where
  hom := bimap H f.hom g.hom
  inv := bimap H f.inv g.inv
  hom_inv_id := by simp [bimap_comp]
  inv_hom_id := by simp [bimap_comp]

/-- A functor applied to the value of a bifunctor on a pair of morphisms. -/
theorem map_bimap {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    (H : C₁ ⥤ C₂ ⥤ C₃) (G : C₃ ⥤ C₄) {X X' : C₁} (f : X ⟶ X') {Y Y' : C₂} (g : Y ⟶ Y') :
    bimap (H ⋙ (Functor.whiskeringRight C₂ C₃ C₄).obj G) f g = G.map (bimap H f g) := by
  simp [bimap]

/-- A bifunctor after a pair of functors on a pair of morphisms. -/
theorem bimap_precomp {C₁ C₂ C₃ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category C₃]
    [Category D₁] [Category D₂] (H : C₁ ⥤ C₂ ⥤ C₃) (F : D₁ ⥤ C₁) (F' : D₂ ⥤ C₂)
    {X X' : D₁} (f : X ⟶ X') {Y Y' : D₂} (g : Y ⟶ Y') :
    bimap (F ⋙ H ⋙ (Functor.whiskeringLeft D₂ C₂ C₃).obj F') f g =
      bimap H (F.map f) (F'.map g) :=
  rfl

/-- A bifunctor on a morphism and an identity. -/
theorem bimap_id_right {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    (H : C₁ ⥤ C₂ ⥤ C₃) {X X' : C₁} (f : X ⟶ X') (Y : C₂) :
    bimap H f (𝟙 Y) = (H.map f).app Y := by
  simp [bimap]

/-- A bifunctor on an identity and a morphism. -/
theorem bimap_id_left {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    (H : C₁ ⥤ C₂ ⥤ C₃) (X : C₁) {Y Y' : C₂} (g : Y ⟶ Y') :
    bimap H (𝟙 X) g = (H.obj X).map g := by
  simp [bimap]

/-- The value of a presented functor is natural in both objects. -/
theorem pairPresentation_iso_naturality {A : Type u₁} {A' : Type u₄} [Category.{v} A]
    [MonoidalCategory A]
    [Category.{v} A'] [MonoidalCategory A']
    {X : Type u₂} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction A X]
    {Y : Type u₃} [Category.{v} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction A Y]
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    {X' : Type u₅} [Category.{v} X'] [Preadditive X'] [Linear k X'] [MonoidalRightAction A' X']
    {Y' : Type u₆} [Category.{v} Y'] [Preadditive Y'] [Linear k Y'] [MonoidalLeftAction A' Y']
    {Q' : Type u} [Category.{v} Q'] [Preadditive Q'] [Linear k Q']
    {Φ₁ : BalancedFunctor k A X Y Q} {Φ₂ : BalancedFunctor k A' X' Y' Q'}
    (G : PairPresentation Φ₁ Φ₂) {x₁ x₂ : X} (a : x₁ ⟶ x₂) {y₁ y₂ : Y} (b : y₁ ⟶ y₂) :
    G.functor.map (bimap Φ₁.toFunctor a b) ≫ (G.iso x₂ y₂).hom =
      (G.iso x₁ y₁).hom ≫ bimap Φ₂.toFunctor (G.fst.map a) (G.snd.map b) := by
  simp [bimap, G.iso_naturality_right, reassoc_of% G.iso_naturality_left]

/-- A bifunctor on the targets of two balanced functors with values in that of a third, presented
by bifunctors of the first and of the second factors. -/
structure QuadPresentation (B : BalancedFunctor k D M N R) (B' : BalancedFunctor k D' M' N' R')
    (Φ : BalancedFunctor k C'' M'' N'' P) where
  /-- The bifunctor. -/
  functor : R ⥤ R' ⥤ P
  /-- It is cocontinuous linear in the second variable. -/
  cocontinuous_left : ∀ r, IsCocontinuousLinear k (functor.obj r)
  /-- It is cocontinuous linear in the first variable. -/
  cocontinuous_right : ∀ r', IsCocontinuousLinear k (functor.flip.obj r')
  /-- The bifunctor of the first factors. -/
  fst : M ⥤ M' ⥤ M''
  /-- The bifunctor of the second factors. -/
  snd : N ⥤ N' ⥤ N''
  /-- The map on pairs of objects balanced over. -/
  scalar : D → D' → C''
  /-- The first bifunctor commutes with the actions. -/
  fstIso : ∀ (m : M) (m' : M') (d : D) (d' : D'),
    (fst.obj (m ⊙ᵣ d)).obj (m' ⊙ᵣ d') ≅ (fst.obj m).obj m' ⊙ᵣ scalar d d'
  /-- The second bifunctor commutes with the actions. -/
  sndIso : ∀ (d : D) (d' : D') (n : N) (n' : N'),
    scalar d d' ⊙ₗ (snd.obj n).obj n' ≅ (snd.obj (d ⊙ₗ n)).obj (d' ⊙ₗ n')
  /-- The value on a quadruple of objects. -/
  iso : ∀ (m : M) (m' : M') (n : N) (n' : N'),
    (functor.obj ((B.toFunctor.obj m).obj n)).obj ((B'.toFunctor.obj m').obj n') ≅
      (Φ.toFunctor.obj ((fst.obj m).obj m')).obj ((snd.obj n).obj n')
  /-- The value is natural in the four objects. -/
  iso_naturality : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) {m₁' m₂' : M'} (f' : m₁' ⟶ m₂')
    {n₁ n₂ : N} (g : n₁ ⟶ n₂) {n₁' n₂' : N'} (g' : n₁' ⟶ n₂'),
    bimap functor (bimap B.toFunctor f g) (bimap B'.toFunctor f' g') ≫
        (iso m₂ m₂' n₂ n₂').hom =
      (iso m₁ m₁' n₁ n₁').hom ≫ bimap Φ.toFunctor (bimap fst f f') (bimap snd g g')
  /-- The value respects the balancings. -/
  iso_balance : ∀ (m : M) (m' : M') (d : D) (d' : D') (n : N) (n' : N'),
    bimap functor (B.balance m d n).hom (B'.balance m' d' n').hom ≫
        (iso m m' (d ⊙ₗ n) (d' ⊙ₗ n')).hom =
      (iso (m ⊙ᵣ d) (m' ⊙ᵣ d') n n').hom ≫
        (Φ.toFunctor.map (fstIso m m' d d').hom).app ((snd.obj n).obj n') ≫
          (Φ.balance ((fst.obj m).obj m') (scalar d d') ((snd.obj n).obj n')).hom ≫
            (Φ.toFunctor.obj ((fst.obj m).obj m')).map (sndIso d d' n n').hom

namespace QuadPresentation

variable {B : BalancedFunctor k D M N R} {B' : BalancedFunctor k D' M' N' R'}
  {Φ : BalancedFunctor k C'' M'' N'' P}

variable {S T U : QuadPresentation B B' Φ}

/-- Component families `a` and `b` present `η` when on each quadruple `η` is the image of the
pair of components, read through the two comparisons. -/
def IsPresented (S T : QuadPresentation B B' Φ) (η : S.functor ⟶ T.functor)
    (a : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m')
    (b : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n') : Prop :=
  ∀ m m' n n', (η.app ((B.toFunctor.obj m).obj n)).app ((B'.toFunctor.obj m').obj n') ≫
      (T.iso m m' n n').hom =
    (S.iso m m' n n').hom ≫ bimap Φ.toFunctor (a m m') (b n n')

/-- The identity is presented by identities. -/
theorem isPresented_id (S : QuadPresentation B B' Φ) :
    IsPresented S S (𝟙 S.functor) (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun _ _ _ _ ↦ by
  simp

/-- Vertical composition is componentwise on presentations. -/
theorem IsPresented.comp {η : S.functor ⟶ T.functor} {θ : T.functor ⟶ U.functor}
    {a : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m'}
    {b : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n'}
    {a' : ∀ m m', (T.fst.obj m).obj m' ⟶ (U.fst.obj m).obj m'}
    {b' : ∀ n n', (T.snd.obj n).obj n' ⟶ (U.snd.obj n).obj n'}
    (h : IsPresented S T η a b) (h' : IsPresented T U θ a' b') :
    IsPresented S U (η ≫ θ) (fun m m' ↦ a m m' ≫ a' m m') fun n n' ↦ b n n' ≫ b' n n' :=
  fun m m' n n' ↦ by
    simp only [NatTrans.comp_app, Category.assoc, h' m m' n n', reassoc_of% (h m m' n n'),
      bimap_comp]


section Composition

variable {E : Type u₁} [Category.{v} E] [MonoidalCategory E]
  {X : Type u₂} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction E X]
  {Y : Type u₃} [Category.{v} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction E Y]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {Ψ : BalancedFunctor k E X Y Q}

/-- A presented bifunctor followed by a presented functor. -/
def postcomp (S : QuadPresentation B B' Φ) (G : PairPresentation Φ Ψ) :
    QuadPresentation B B' Ψ where
  functor := S.functor ⋙ (Functor.whiskeringRight R' P Q).obj G.functor
  cocontinuous_left r := (S.cocontinuous_left r).comp G.cocontinuous
  cocontinuous_right r' := (S.cocontinuous_right r').comp G.cocontinuous
  fst := S.fst ⋙ (Functor.whiskeringRight M' M'' X).obj G.fst
  snd := S.snd ⋙ (Functor.whiskeringRight N' N'' Y).obj G.snd
  scalar d d' := G.scalar (S.scalar d d')
  fstIso m m' d d' := G.fst.mapIso (S.fstIso m m' d d') ≪≫ G.fstIso _ _
  sndIso d d' n n' := G.sndIso _ _ ≪≫ G.snd.mapIso (S.sndIso d d' n n')
  iso m m' n n' := G.functor.mapIso (S.iso m m' n n') ≪≫ G.iso _ _
  iso_naturality {m₁ m₂} f {m₁' m₂'} f' {n₁ n₂} g {n₁' n₂'} g' := by
    rw [map_bimap, map_bimap, map_bimap]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    erw [← G.functor.map_comp_assoc, S.iso_naturality, G.functor.map_comp_assoc,
      pairPresentation_iso_naturality G]
  iso_balance m m' d d' n n' := by
    rw [map_bimap]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    erw [← G.functor.map_comp_assoc, S.iso_balance]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    erw [G.iso_naturality_right,
      reassoc_of% (G.iso_balance ((S.fst.obj m).obj m') (S.scalar d d') _),
      reassoc_of% (G.iso_naturality_left (S.fstIso m m' d d').hom _)]
    rfl

/-- Whiskering on the right by a presented functor maps the components by its factor functors. -/
theorem IsPresented.postcomp {η : S.functor ⟶ T.functor}
    {a : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m'}
    {b : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n'}
    (h : IsPresented S T η a b) (G : PairPresentation Φ Ψ) :
    IsPresented (S.postcomp G) (T.postcomp G)
      (Functor.whiskerRight η ((Functor.whiskeringRight R' P Q).obj G.functor))
      (fun m m' ↦ G.fst.map (a m m')) fun n n' ↦ G.snd.map (b n n') := fun m m' n n' ↦ by
  have e := congrArg G.functor.map (h m m' n n')
  change G.functor.map _ ≫ G.functor.map _ ≫ (G.iso _ _).hom =
    (G.functor.map _ ≫ (G.iso _ _).hom) ≫ _
  simp only [Functor.map_comp] at e
  rw [reassoc_of% e, pairPresentation_iso_naturality G]
  exact (Category.assoc _ _ _).symm

/-- Whiskering on the right by a presented transformation of presented functors. -/
theorem IsPresented.postcompMap (S : QuadPresentation B B' Φ) {G G' : PairPresentation Φ Ψ}
    {η : G.functor ⟶ G'.functor} {a : ∀ x, G.fst.obj x ⟶ G'.fst.obj x}
    {b : ∀ y, G.snd.obj y ⟶ G'.snd.obj y} (h : PairPresentation.IsPresented G G' η a b) :
    IsPresented (S.postcomp G) (S.postcomp G')
      (Functor.whiskerLeft S.functor ((Functor.whiskeringRight R' P Q).map η))
      (fun m m' ↦ a ((S.fst.obj m).obj m')) fun n n' ↦ b ((S.snd.obj n).obj n') :=
    fun m m' n n' ↦ by
  change η.app _ ≫ G'.functor.map (S.iso m m' n n').hom ≫ (G'.iso _ _).hom =
    (G.functor.map (S.iso m m' n n').hom ≫ (G.iso _ _).hom) ≫ _
  rw [← η.naturality_assoc, h]
  exact (Category.assoc _ _ _).symm

variable {E' : Type u₁'} [Category.{v} E'] [MonoidalCategory E']
  {X' : Type u₂'} [Category.{v} X'] [Preadditive X'] [Linear k X'] [MonoidalRightAction E' X']
  {Y' : Type u₃'} [Category.{v} Y'] [Preadditive Y'] [Linear k Y'] [MonoidalLeftAction E' Y']
  {Q' : Type u} [Category.{v} Q'] [Preadditive Q'] [Linear k Q']
  {Ψ' : BalancedFunctor k E' X' Y' Q'}

/-- A presented bifunctor after a pair of presented functors. -/
def precomp (S : QuadPresentation B B' Φ) (F : PairPresentation Ψ B)
    (F' : PairPresentation Ψ' B') : QuadPresentation Ψ Ψ' Φ where
  functor := F.functor ⋙ S.functor ⋙ (Functor.whiskeringLeft Q' R' P).obj F'.functor
  cocontinuous_left q := F'.cocontinuous.comp (S.cocontinuous_left _)
  cocontinuous_right q' := F.cocontinuous.comp (S.cocontinuous_right (F'.functor.obj q'))
  fst := F.fst ⋙ S.fst ⋙ (Functor.whiskeringLeft X' M' M'').obj F'.fst
  snd := F.snd ⋙ S.snd ⋙ (Functor.whiskeringLeft Y' N' N'').obj F'.snd
  scalar d d' := S.scalar (F.scalar d) (F'.scalar d')
  fstIso x x' d d' := bimapIso S.fst (F.fstIso x d) (F'.fstIso x' d') ≪≫ S.fstIso _ _ _ _
  sndIso d d' y y' := S.sndIso _ _ _ _ ≪≫ bimapIso S.snd (F.sndIso d y) (F'.sndIso d' y')
  iso x x' y y' := bimapIso S.functor (F.iso x y) (F'.iso x' y') ≪≫ S.iso _ _ _ _
  iso_naturality {x₁ x₂} f {x₁' x₂'} f' {y₁ y₂} g {y₁' y₂'} g' := by
    rw [bimap_precomp, bimap_precomp, bimap_precomp]
    change bimap S.functor _ _ ≫ bimap S.functor (F.iso x₂ y₂).hom (F'.iso x₂' y₂').hom ≫
        (S.iso _ _ _ _).hom =
      (bimap S.functor (F.iso x₁ y₁).hom (F'.iso x₁' y₁').hom ≫ (S.iso _ _ _ _).hom) ≫ _
    rw [bimap_comp_assoc, pairPresentation_iso_naturality F, pairPresentation_iso_naturality F',
      ← bimap_comp_assoc, S.iso_naturality, Category.assoc]
  iso_balance x x' d d' y y' := by
    rw [bimap_precomp]
    change bimap S.functor _ _ ≫ bimap S.functor (F.iso x (d ⊙ₗ y)).hom
        (F'.iso x' (d' ⊙ₗ y')).hom ≫ (S.iso _ _ _ _).hom =
      (bimap S.functor (F.iso _ y).hom (F'.iso _ y').hom ≫ (S.iso _ _ _ _).hom) ≫
        (Φ.toFunctor.map (bimap S.fst (F.fstIso x d).hom (F'.fstIso x' d').hom ≫
          (S.fstIso _ _ _ _).hom)).app _ ≫ _ ≫
          (Φ.toFunctor.obj _).map ((S.sndIso _ _ _ _).hom ≫
            bimap S.snd (F.sndIso d y).hom (F'.sndIso d' y').hom)
    rw [bimap_comp_assoc, F.iso_balance, F'.iso_balance]
    have hF : ∀ {A₁ A₂ A₃ : R} {B₁ B₂ B₃ : R'} (a : A₁ ⟶ A₂) (a' : A₂ ⟶ A₃) (b : B₁ ⟶ B₂)
        (b' : B₂ ⟶ B₃), bimap S.functor (a ≫ a') (b ≫ b') =
          bimap S.functor a b ≫ bimap S.functor a' b' := fun a a' b b' ↦ (bimap_comp _ _ _ _ _).symm
    simp only [hF, Category.assoc]
    rw [← bimap_id_left B.toFunctor, ← bimap_id_left B'.toFunctor, S.iso_naturality,
      reassoc_of% (S.iso_balance (F.fst.obj x) (F'.fst.obj x') (F.scalar d) (F'.scalar d')
        (F.snd.obj y) (F'.snd.obj y'))]
    rw [← bimap_id_right B.toFunctor, ← bimap_id_right B'.toFunctor, reassoc_of% S.iso_naturality]
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, bimap_id_left,
      bimap_id_right, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rfl

end Composition

variable [IsLocallyPresentable.{v} P] (hB : B.IsBalancedDeligneKellyProduct)
  (hB' : B'.IsBalancedDeligneKellyProduct)

include hB hB'

/-- Two transformations with equal components are equal. -/
theorem IsPresented.unique {η θ : S.functor ⟶ T.functor}
    {a a' : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m'}
    {b b' : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n'}
    (h : IsPresented S T η a b) (h' : IsPresented S T θ a' b')
    (ha : ∀ m m', a m m' = a' m m') (hb : ∀ n n', b n n' = b' n n') : η = θ :=
  quadTrans_ext hB hB' S.cocontinuous_left S.cocontinuous_right T.cocontinuous_left
    T.cocontinuous_right fun m n m' n' ↦ by
      rw [← cancel_mono (T.iso m m' n n').hom, h m m' n n', h' m m' n n', ha, hb]

/-- Natural components compatible with the two actions come from a transformation. -/
theorem exists_isPresented (a : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m')
    (b : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n')
    (z : ∀ d d', S.scalar d d' ⟶ T.scalar d d')
    (ha : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) {m₁' m₂' : M'} (f' : m₁' ⟶ m₂'),
      bimap S.fst f f' ≫ a m₂ m₂' = a m₁ m₁' ≫ bimap T.fst f f')
    (hb : ∀ {n₁ n₂ : N} (g : n₁ ⟶ n₂) {n₁' n₂' : N'} (g' : n₁' ⟶ n₂'),
      bimap S.snd g g' ≫ b n₂ n₂' = b n₁ n₁' ≫ bimap T.snd g g')
    (ha' : ∀ m m' d d', a (m ⊙ᵣ d) (m' ⊙ᵣ d') ≫ (T.fstIso m m' d d').hom =
      (S.fstIso m m' d d').hom ≫ a m m' ⊵ᵣ S.scalar d d' ≫
        (T.fst.obj m).obj m' ⊴ᵣ z d d')
    (hb' : ∀ d d' n n', (S.sndIso d d' n n').hom ≫ b (d ⊙ₗ n) (d' ⊙ₗ n') =
      z d d' ⊵ₗ (S.snd.obj n).obj n' ≫ T.scalar d d' ⊴ₗ b n n' ≫
        (T.sndIso d d' n n').hom) :
    ∃ η : S.functor ⟶ T.functor, IsPresented S T η a b := by
  let φ m m' n n' := (S.iso m m' n n').hom ≫ bimap Φ.toFunctor (a m m') (b n n') ≫
    (T.iso m m' n n').inv
  have hφ : ∀ m m' n n', φ m m' n n' ≫ (T.iso m m' n n').hom =
      (S.iso m m' n n').hom ≫ bimap Φ.toFunctor (a m m') (b n n') := fun m m' n n' ↦ by simp [φ]
  have hnat : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) {m₁' m₂' : M'} (f' : m₁' ⟶ m₂')
      {n₁ n₂ : N} (g : n₁ ⟶ n₂) {n₁' n₂' : N'} (g' : n₁' ⟶ n₂'),
      bimap S.functor (bimap B.toFunctor f g) (bimap B'.toFunctor f' g') ≫ φ m₂ m₂' n₂ n₂' =
        φ m₁ m₁' n₁ n₁' ≫
          bimap T.functor (bimap B.toFunctor f g) (bimap B'.toFunctor f' g') := by
    intro m₁ m₂ f m₁' m₂' f' n₁ n₂ g n₁' n₂' g'
    rw [← cancel_mono (T.iso m₂ m₂' n₂ n₂').hom, Category.assoc, hφ, Category.assoc,
      T.iso_naturality, reassoc_of% (hφ m₁ m₁' n₁ n₁'), reassoc_of% S.iso_naturality,
      bimap_comp, bimap_comp, ha, hb]
  let t : quadFunctor B B' S.functor ⟶ quadFunctor B B' T.functor :=
    { app := fun x ↦
        { app := fun y ↦ φ x.1 x.2 y.1 y.2
          naturality := fun y₁ y₂ g ↦ by
            have e := hnat (𝟙 x.1) (𝟙 x.2) g.1 g.2
            simpa [bimap] using e }
      naturality := fun x₁ x₂ f ↦ by
        ext y
        have e := hnat f.1 f.2 (𝟙 y.1) (𝟙 y.2)
        simpa [bimap] using e }
  have ht : (quadBalancing B B' S.functor).Commutes (quadBalancing B B' T.functor)
      fun x y ↦ (t.app x).app y := by
    intro x d y
    change bimap S.functor (B.balance x.1 d.1 y.1).hom (B'.balance x.2 d.2 y.2).hom ≫
        φ x.1 x.2 (d.1 ⊙ₗ y.1) (d.2 ⊙ₗ y.2) =
      φ (x.1 ⊙ᵣ d.1) (x.2 ⊙ᵣ d.2) y.1 y.2 ≫
        bimap T.functor (B.balance x.1 d.1 y.1).hom (B'.balance x.2 d.2 y.2).hom
    rw [← cancel_mono (T.iso x.1 x.2 (d.1 ⊙ₗ y.1) (d.2 ⊙ₗ y.2)).hom, Category.assoc, hφ,
      Category.assoc, T.iso_balance, reassoc_of% (hφ (x.1 ⊙ᵣ d.1) (x.2 ⊙ᵣ d.2) y.1 y.2),
      reassoc_of% S.iso_balance]
    simp only [bimap, Category.assoc]
    rw [(Φ.toFunctor.map (a x.1 x.2)).naturality_assoc, ← Functor.map_comp, hb',
      Functor.map_comp, Functor.map_comp,
      ← reassoc_of% (Φ.balance_naturality_left (a x.1 x.2) (S.scalar d.1 d.2) _),
      ← reassoc_of% (Φ.balance_naturality_middle ((T.fst.obj x.1).obj x.2) (z d.1 d.2) _),
      ← reassoc_of% (Φ.balance_naturality_right ((T.fst.obj x.1).obj x.2) (T.scalar d.1 d.2)
        (b y.1 y.2)),
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Category.assoc, ← ha', Functor.map_comp, NatTrans.comp_app_assoc,
      (Φ.toFunctor.map (T.fstIso x.1 x.2 d.1 d.2).hom).naturality_assoc]
  obtain ⟨η, hη⟩ := exists_quadTrans hB hB' S.cocontinuous_left S.cocontinuous_right
    T.cocontinuous_left T.cocontinuous_right t ht
  exact ⟨η, fun m m' n n' ↦ by rw [hη (m, m') (n, n')]; exact hφ m m' n n'⟩

/-- Invertible components compatible with the actions come from an isomorphism. -/
theorem exists_isPresented_iso (a : ∀ m m', (S.fst.obj m).obj m' ≅ (T.fst.obj m).obj m')
    (b : ∀ n n', (S.snd.obj n).obj n' ≅ (T.snd.obj n).obj n')
    (z : ∀ d d', S.scalar d d' ≅ T.scalar d d')
    (ha : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) {m₁' m₂' : M'} (f' : m₁' ⟶ m₂'),
      bimap S.fst f f' ≫ (a m₂ m₂').hom = (a m₁ m₁').hom ≫ bimap T.fst f f')
    (hb : ∀ {n₁ n₂ : N} (g : n₁ ⟶ n₂) {n₁' n₂' : N'} (g' : n₁' ⟶ n₂'),
      bimap S.snd g g' ≫ (b n₂ n₂').hom = (b n₁ n₁').hom ≫ bimap T.snd g g')
    (ha' : ∀ m m' d d', (a (m ⊙ᵣ d) (m' ⊙ᵣ d')).hom ≫ (T.fstIso m m' d d').hom =
      (S.fstIso m m' d d').hom ≫ (a m m').hom ⊵ᵣ S.scalar d d' ≫
        (T.fst.obj m).obj m' ⊴ᵣ (z d d').hom)
    (hb' : ∀ d d' n n', (S.sndIso d d' n n').hom ≫ (b (d ⊙ₗ n) (d' ⊙ₗ n')).hom =
      (z d d').hom ⊵ₗ (S.snd.obj n).obj n' ≫ T.scalar d d' ⊴ₗ (b n n').hom ≫
        (T.sndIso d d' n n').hom) :
    ∃ e : S.functor ≅ T.functor,
      IsPresented S T e.hom (fun m m' ↦ (a m m').hom) fun n n' ↦ (b n n').hom := by
  obtain ⟨η, hη⟩ := exists_isPresented hB hB' (fun m m' ↦ (a m m').hom)
    (fun n n' ↦ (b n n').hom) (fun d d' ↦ (z d d').hom) ha hb ha' hb'
  obtain ⟨θ, hθ⟩ := exists_isPresented (S := T) (T := S) hB hB' (fun m m' ↦ (a m m').inv)
    (fun n n' ↦ (b n n').inv) (fun d d' ↦ (z d d').inv)
    (fun {m₁ m₂} f {m₁' m₂'} f' ↦ by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]; exact (ha f f').symm)
    (fun {n₁ n₂} g {n₁' n₂'} g' ↦ by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]; exact (hb g g').symm)
    (fun m m' d d' ↦ by
      rw [← cancel_epi (a (m ⊙ᵣ d) (m' ⊙ᵣ d')).hom, Iso.hom_inv_id_assoc,
        reassoc_of% (ha' m m' d d'), ← MonoidalRightAction.action_exchange_assoc]
      simp)
    (fun d d' n n' ↦ by
      rw [← cancel_mono (b (d ⊙ₗ n) (d' ⊙ₗ n')).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      simp only [Category.assoc, hb' d d' n n']
      rw [← MonoidalLeftAction.action_exchange_assoc]
      simp)
  exact ⟨⟨η, θ,
    IsPresented.unique hB hB' (hη.comp hθ) (isPresented_id S) (fun _ _ ↦ Iso.hom_inv_id _)
      fun _ _ ↦ Iso.hom_inv_id _,
    IsPresented.unique hB hB' (hθ.comp hη) (isPresented_id T) (fun _ _ ↦ Iso.inv_hom_id _)
      fun _ _ ↦ Iso.inv_hom_id _⟩, hη⟩

end QuadPresentation

end BraidedDualizability.BrTensModel
