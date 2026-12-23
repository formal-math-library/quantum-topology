import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.PrTensor.Presentation.Proofs.Model.CollageConjugate
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Glue
import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomPresentation

/-!
# The two halves of a glued morphism

Given morphisms on the old points and on the two last ones with an isomorphism between their
restrictions to the shared point, multiply their values on pairs meeting at that point. The result
is balanced and cocontinuous in each variable, hence extends to a cocontinuous functor on each
new category.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u

namespace Collage

variable {k : Type u} [Field k] {P : Type} [Preorder P] (C : Collage k P) {i p q : P}

/-- Move a product at the middle point from the left factor of a composite to the right factor. -/
def balanceVia (h : i ≤ p) (h' : p ≤ q) {X XZ : C.Cell i p h} {Z : C.Cell p p le_rfl}
    {Y ZY : C.Cell p q h'} (μ : C.mul h le_rfl X Z ≅ XZ) (ν : C.mul le_rfl h' Z Y ≅ ZY) :
    C.mul h h' XZ Y ≅ C.mul h h' X ZY :=
  ((C.comp h h').mapIso μ.symm).app Y ≪≫ C.assoc h le_rfl h' X Z Y ≪≫
    ((C.comp h h').obj X).mapIso ν

theorem balanceVia_hom (h : i ≤ p) (h' : p ≤ q) {X XZ : C.Cell i p h} {Z : C.Cell p p le_rfl}
    {Y ZY : C.Cell p q h'} (μ : C.mul h le_rfl X Z ≅ XZ) (ν : C.mul le_rfl h' Z Y ≅ ZY) :
    C.mulHom h h' μ.hom (𝟙 Y) ≫ (C.balanceVia h h' μ ν).hom =
      (C.assoc h le_rfl h' X Z Y).hom ≫ C.mulHom h h' (𝟙 X) ν.hom := by
  simp [balanceVia, mulHom_id_right, mulHom_id_left, mulRight, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp]

/-- `balanceVia` is natural in the factors. -/
theorem balanceVia_naturality (h : i ≤ p) (h' : p ≤ q) {X X' XZ XZ' : C.Cell i p h}
    {Z Z' : C.Cell p p le_rfl} {Y Y' ZY ZY' : C.Cell p q h'} {μ : C.mul h le_rfl X Z ≅ XZ}
    {μ' : C.mul h le_rfl X' Z' ≅ XZ'} {ν : C.mul le_rfl h' Z Y ≅ ZY}
    {ν' : C.mul le_rfl h' Z' Y' ≅ ZY'} {f : X ⟶ X'} {g : Z ⟶ Z'} {e : Y ⟶ Y'} {u : XZ ⟶ XZ'}
    {v : ZY ⟶ ZY'} (hu : C.mulHom h le_rfl f g ≫ μ'.hom = μ.hom ≫ u)
    (hv : C.mulHom le_rfl h' g e ≫ ν'.hom = ν.hom ≫ v) :
    C.mulHom h h' u e ≫ (C.balanceVia h h' μ' ν').hom =
      (C.balanceVia h h' μ ν).hom ≫ C.mulHom h h' f v := by
  have e' : C.mulHom h h' (C.mulHom h le_rfl f g ≫ μ'.hom) e =
      C.mulHom h h' (C.mulHom h le_rfl f g) e ≫ C.mulHom h h' μ'.hom (𝟙 Y') := by
    rw [mulHom_comp, Category.comp_id]
  rw [← cancel_epi (C.mulHom h h' μ.hom (𝟙 Y)), reassoc_of% (C.balanceVia_hom h h' μ ν),
    mulHom_comp, Category.id_comp, mulHom_comp_assoc, ← hu, Category.id_comp, ← hv, e',
    Category.assoc, balanceVia_hom, assoc_naturality_assoc, mulHom_comp, Category.comp_id]

/-- `balanceVia` respects associativity at the middle point. -/
theorem balanceVia_pentagon (h : i ≤ p) (h' : p ≤ q) {X XZ XU XZZ : C.Cell i p h}
    {Z Z' U : C.Cell p p le_rfl} {Y ZY UY ZZY : C.Cell p q h'}
    (μ : C.mul h le_rfl X Z ≅ XZ) (μ' : C.mul h le_rfl XZ Z' ≅ XZZ) (τ : C.mul h le_rfl X U ≅ XU)
    (σ : C.mul le_rfl le_rfl Z Z' ≅ U) (ν' : C.mul le_rfl h' Z' Y ≅ ZY)
    (ν : C.mul le_rfl h' Z ZY ≅ ZZY) (ρ : C.mul le_rfl h' U Y ≅ UY) (a : XZZ ≅ XU)
    (b : UY ≅ ZZY)
    (hμ : C.mulHom h le_rfl μ.hom (𝟙 Z') ≫ μ'.hom ≫ a.hom =
      (C.assoc h le_rfl le_rfl X Z Z').hom ≫ C.mulHom h le_rfl (𝟙 X) σ.hom ≫ τ.hom)
    (hν : C.mulHom le_rfl h' σ.hom (𝟙 Y) ≫ ρ.hom ≫ b.hom =
      (C.assoc le_rfl le_rfl h' Z Z' Y).hom ≫ C.mulHom le_rfl h' (𝟙 Z) ν'.hom ≫ ν.hom) :
    (C.balanceVia h h' τ ρ).hom ≫ C.mulHom h h' (𝟙 X) b.hom =
      C.mulHom h h' a.inv (𝟙 Y) ≫ (C.balanceVia h h' μ' ν').hom ≫
        (C.balanceVia h h' μ ν).hom := by
  have hsplit : ∀ {V V' V'' : C.Cell i p h} (r : V ⟶ V') (r' : V' ⟶ V'') (W : C.Cell p q h'),
      C.mulHom h h' (r ≫ r') (𝟙 W) = C.mulHom h h' r (𝟙 W) ≫ C.mulHom h h' r' (𝟙 W) :=
    fun r r' W ↦ by rw [mulHom_comp, Category.comp_id]
  rw [← cancel_epi (C.mulHom h h' (C.mulHom h le_rfl μ.hom (𝟙 Z') ≫ μ'.hom ≫ a.hom) (𝟙 Y))]
  conv_lhs => rw [hμ, hsplit, hsplit, Category.assoc, Category.assoc,
    reassoc_of% (C.balanceVia_hom h h' τ ρ), assoc_naturality_assoc, mulHom_comp,
    mulHom_comp, Category.comp_id, Category.comp_id, hν]
  conv_rhs => rw [hsplit, hsplit, Category.assoc, Category.assoc,
    reassoc_of% (show C.mulHom h h' a.hom (𝟙 Y) ≫ C.mulHom h h' a.inv (𝟙 Y) = 𝟙 _ by
      rw [← hsplit, Iso.hom_inv_id, mulHom_id]),
    reassoc_of% (C.balanceVia_hom h h' μ' ν'), assoc_naturality_assoc, mulHom_id,
    mulHom_comp_assoc, Category.id_comp, Category.comp_id]
  have hn : C.mulHom h h' μ.hom ν'.hom =
      C.mulHom h h' (𝟙 _) ν'.hom ≫ C.mulHom h h' μ.hom (𝟙 _) := by
    rw [mulHom_comp, Category.id_comp, Category.comp_id]
  rw [hn, Category.assoc, balanceVia_hom, ← mulHom_id, assoc_naturality_assoc,
    mulHom_comp, Category.id_comp]
  have hp := C.pentagon h le_rfl le_rfl h' X Z Z' Y
  simp only [← mulHom_id_right, ← mulHom_id_left] at hp
  rw [← reassoc_of% hp]
  simp only [mulHom_comp, Category.comp_id]

/-- `balanceVia` respects the unit at the middle point. -/
theorem balanceVia_triangle (h : i ≤ p) (h' : p ≤ q) {X XZ : C.Cell i p h}
    {Z : C.Cell p p le_rfl} {Y ZY : C.Cell p q h'} (μ : C.mul h le_rfl X Z ≅ XZ)
    (ν : C.mul le_rfl h' Z Y ≅ ZY) (e : C.unit p ≅ Z) (a : XZ ≅ X) (b : ZY ≅ Y)
    (hμ : C.mulHom h le_rfl (𝟙 X) e.hom ≫ μ.hom ≫ a.hom = (C.ru h X).hom)
    (hν : C.mulHom le_rfl h' e.hom (𝟙 Y) ≫ ν.hom ≫ b.hom = (C.lu h' Y).hom) :
    (C.balanceVia h h' μ ν).hom ≫ C.mulHom h h' (𝟙 X) b.hom = C.mulHom h h' a.hom (𝟙 Y) := by
  have ht := C.triangle h h' X Y
  simp only [← mulHom_id_right, ← mulHom_id_left] at ht
  rw [← cancel_epi (C.mulHom h h' (C.mulHom h le_rfl (𝟙 X) e.hom ≫ μ.hom) (𝟙 Y)), mulHom_comp,
    Category.assoc, hμ, Category.comp_id, ← Category.comp_id (𝟙 Y), ← mulHom_comp, Category.comp_id,
    Category.assoc, reassoc_of% (C.balanceVia_hom h h' μ ν), assoc_naturality_assoc,
    mulHom_comp, mulHom_comp, Category.id_comp, Category.comp_id, hν]
  exact ht

end Collage

namespace CollageHom

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {B B' : Collage k (WithTop (WithTop I))}
  (s : CollageHom (B.restrict (Tail.oldPoints I)) (B'.restrict (Tail.oldPoints I)))
  (t : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)))

/-- The shared point among the two last ones. -/
abbrev firstLast : WithTop PUnit.{1} := (PUnit.unit : PUnit.{1})

/-- The shared point, in the glued chain. -/
abbrev junction (I : Type) : WithTop (WithTop I) := ((⊤ : WithTop I) : WithTop (WithTop I))

/-- What a morphism on the old points is at the shared point. -/
abbrev atJunctionOld :=
  s.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I))

/-- What a morphism on the two last points is at the shared point. -/
abbrev atJunctionLast : CollageHom
    ((B.restrict (Tail.oldPoints I)).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)))
    ((B'.restrict (Tail.oldPoints I)).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I))) :=
  t.restrict (OrderHom.const PUnit.{1} firstLast)

variable (ξ : atJunctionOld s ≅ atJunctionLast t)

/-- The values of `t`, replaced at the shared point by that of `s`. -/
def lastApps : ∀ i j (h : i ≤ j), (B.restrict (Tail.lastPoints I)).Cell i j h ⥤
    (B'.restrict (Tail.lastPoints I)).Cell i j h
  | some ⟨⟩, some ⟨⟩, _ => s.app ⊤ ⊤ le_rfl
  | some _, none, h => t.app _ _ h
  | none, j, h => t.app _ j h

/-- The isomorphisms from the values of `t` to `lastApps`, given by `ξ` at the shared point. -/
def lastAppsIso : ∀ i j (h : i ≤ j), t.app i j h ≅ lastApps s t i j h
  | some ⟨⟩, some ⟨⟩, _ =>
    ⟨ξ.inv.app PUnit.unit PUnit.unit le_rfl, ξ.hom.app PUnit.unit PUnit.unit le_rfl,
      congrArg (fun η ↦ Icon.app η PUnit.unit PUnit.unit le_rfl) ξ.inv_hom_id,
      congrArg (fun η ↦ Icon.app η PUnit.unit PUnit.unit le_rfl) ξ.hom_inv_id⟩
  | some _, none, _ => Iso.refl _
  | none, _, _ => Iso.refl _

/-- The conjugate of `t` whose value at the shared point is that of `s`. -/
def rightHom : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)) :=
  t.conj (lastApps s t) (lastAppsIso s t ξ)

/-- `rightHom` and `s` have the same comparison for products at the shared point. -/
theorem rightHom_μ (c c' : B.Cell (junction I) (junction I) le_rfl) :
    ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := firstLast) le_rfl le_rfl c c').hom =
      (s.μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl c c').hom := by
  refine (Iso.inv_comp_eq _).mpr ?_
  exact (ξ.inv.μ_comm (i := PUnit.unit) (j := PUnit.unit) (l := PUnit.unit) le_rfl
      le_rfl c c').trans
    (Category.assoc _ _ _).symm

/-- `rightHom` and `s` have the same comparison for the unit at the shared point. -/
theorem rightHom_ε : ((rightHom s t ξ).ε firstLast).hom = (s.ε ⊤).hom :=
  ξ.inv.ε_comm PUnit.unit

variable (x : WithTop I)

/-- The value of `s` on cells ending at the shared point. -/
abbrev oldApp : B.Cell (x : WithTop (WithTop I)) (junction I) (WithTop.coe_le_coe.2 le_top) ⥤
    B'.Cell (x : WithTop (WithTop I)) (junction I) (WithTop.coe_le_coe.2 le_top) :=
  s.app x ⊤ le_top

/-- The value of `s` on endomorphism cells of the shared point. -/
abbrev midApp : B.Cell (junction I) (junction I) le_rfl ⥤ B'.Cell (junction I)
    (junction I) le_rfl :=
  s.app ⊤ ⊤ le_rfl

/-- The value of `rightHom` on cells from the shared point to the top. -/
abbrev newApp : B.Cell (junction I) ⊤ le_top ⥤ B'.Cell (junction I) ⊤ le_top :=
  (rightHom s t ξ).app firstLast ⊤ le_top

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The balancing of the products of the two values. -/
def sidesBalance (W : B.Cell (x : WithTop (WithTop I)) (junction I) (WithTop.coe_le_coe.2 le_top))
    (c : B.Cell (junction I) (junction I) le_rfl) (n : B.Cell (junction I) ⊤ le_top) :
    B'.mul (WithTop.coe_le_coe.2 le_top) le_top
        ((oldApp s x).obj (B.mul (WithTop.coe_le_coe.2 le_top) le_rfl W c))
        ((newApp s t ξ).obj n) ≅
      B'.mul (WithTop.coe_le_coe.2 le_top) le_top ((oldApp s x).obj W)
        ((newApp s t ξ).obj (B.mul le_rfl le_top c n)) :=
  B'.balanceVia (WithTop.coe_le_coe.2 le_top) le_top
    (s.μ (i := x) (j := ⊤) (l := ⊤) le_top le_rfl W c)
    ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top c n)

/-- `sidesBalance` is natural in each of its three arguments. -/
theorem sidesBalance_naturality
    {W W' : B.Cell (x : WithTop (WithTop I)) (junction I)
        (WithTop.coe_le_coe.2 le_top)} (f : W ⟶ W')
    {c c' : B.Cell (junction I) (junction I) le_rfl} (g : c ⟶ c')
    {n n' : B.Cell (junction I) ⊤ le_top} (e : n ⟶ n') :
    B'.mulHom (WithTop.coe_le_coe.2 le_top) le_top
        ((oldApp s x).map (B.mulHom (WithTop.coe_le_coe.2 le_top) le_rfl f g))
        ((newApp s t ξ).map e) ≫ (sidesBalance s t ξ x W' c' n').hom =
      (sidesBalance s t ξ x W c n).hom ≫
        B'.mulHom (WithTop.coe_le_coe.2 le_top) le_top ((oldApp s x).map f)
          ((newApp s t ξ).map (B.mulHom le_rfl le_top g e)) := by
  have h₁ := s.μ_naturality (i := x) (j := ⊤) (l := ⊤) le_top le_rfl f g
  have h₂ := (rightHom s t ξ).μ_naturality (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
    g e
  exact B'.balanceVia_naturality _ _ h₁ h₂

/-- The products of the two values as a balanced functor. -/
def sidesBalanced :
    BalancedFunctor k (B.Cell (junction I) (junction I) le_rfl)
      (B.Cell (x : WithTop (WithTop I)) (junction I) (WithTop.coe_le_coe.2 le_top))
      (B.Cell (junction I) ⊤ le_top)
      (B'.Cell (x : WithTop (WithTop I)) ⊤ le_top) where
  toFunctor := oldApp s x ⋙ B'.comp (WithTop.coe_le_coe.2 le_top) le_top ⋙
    (Functor.whiskeringLeft _ _ _).obj (newApp s t ξ)
  rightExactLinear_left W :=
    (((rightHom s t ξ).cocontinuous firstLast ⊤ le_top).comp
      (B'.cocontinuous_left _ _ ((oldApp s x).obj W))).isRightExactLinear k
  rightExactLinear_right n :=
    ((s.cocontinuous x ⊤ le_top).comp
      (B'.cocontinuous_right (WithTop.coe_le_coe.2 le_top) le_top
        ((newApp s t ξ).obj n))).isRightExactLinear k
  balance := sidesBalance s t ξ x
  balance_naturality_left f c n := by
    have e := sidesBalance_naturality s t ξ x f (𝟙 c) (𝟙 n)
    simp only [Collage.mulHom_id] at e
    simp only [Collage.mulHom_id_right, CategoryTheory.Functor.map_id] at e
    exact e
  balance_naturality_middle W _ _ g n := by
    have e := sidesBalance_naturality s t ξ x (𝟙 W) g (𝟙 n)
    simp only [Collage.mulHom_id_right, Collage.mulHom_id_left, CategoryTheory.Functor.map_id] at e
    exact e
  balance_naturality_right W c _ _ v := by
    have e := sidesBalance_naturality s t ξ x (𝟙 W) (𝟙 c) v
    simp only [Collage.mulHom_id] at e
    simp only [Collage.mulHom_id_left, CategoryTheory.Functor.map_id] at e
    exact e
  pentagon W c c' n := by
    change (sidesBalance s t ξ x W (B.mul le_rfl le_rfl c c') n).hom ≫
        B'.mulLeft (WithTop.coe_le_coe.2 le_top) le_top ((oldApp s x).obj W)
          ((newApp s t ξ).map (B.assoc le_rfl le_rfl le_top c c' n).hom) =
      B'.mulRight (WithTop.coe_le_coe.2 le_top) le_top
          ((oldApp s x).map (B.assoc (WithTop.coe_le_coe.2 le_top) le_rfl le_rfl W c c').inv)
          ((newApp s t ξ).obj n) ≫
        (sidesBalance s t ξ x (B.mul (WithTop.coe_le_coe.2 le_top) le_rfl W c) c' n).hom ≫
          (sidesBalance s t ξ x W c (B.mul le_rfl le_top c' n)).hom
    rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right]
    refine B'.balanceVia_pentagon _ _ _ _ _
      (s.μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl c c') _ _ _
      ((oldApp s x).mapIso (B.assoc (WithTop.coe_le_coe.2 le_top) le_rfl le_rfl W c c'))
      ((newApp s t ξ).mapIso (B.assoc le_rfl le_rfl le_top c c' n)) ?_ ?_
    · have e := s.μ_assoc (i := x) (j := ⊤) (l := ⊤) (p := ⊤) le_top le_rfl le_rfl W c c'
      rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right] at e
      exact e
    · have e := (rightHom s t ξ).μ_assoc (i := firstLast) (j := firstLast) (l := firstLast) (p := ⊤)
        le_rfl le_rfl le_top c c' n
      rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right, rightHom_μ s t ξ c c'] at e
      exact e
  triangle W n := by
    change (sidesBalance s t ξ x W (B.unit (junction I)) n).hom ≫
        B'.mulLeft (WithTop.coe_le_coe.2 le_top) le_top ((oldApp s x).obj W)
          ((newApp s t ξ).map (B.lu le_top n).hom) =
      B'.mulRight (WithTop.coe_le_coe.2 le_top) le_top
          ((oldApp s x).map (B.ru (WithTop.coe_le_coe.2 le_top) W).hom) ((newApp s t ξ).obj n)
    rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right]
    refine B'.balanceVia_triangle _ _ _ _ (s.ε ⊤)
      ((oldApp s x).mapIso (B.ru (WithTop.coe_le_coe.2 le_top) W))
      ((newApp s t ξ).mapIso (B.lu le_top n)) ?_ ?_
    · have e := s.μ_ru (i := x) (j := ⊤) le_top W
      rw [← Collage.mulHom_id_left] at e
      exact e
    · have e := (rightHom s t ξ).μ_lu (i := firstLast) (j := ⊤) le_top n
      rw [← Collage.mulHom_id_right, rightHom_ε s t ξ] at e
      exact e

/-- `sidesBalanced` is cocontinuous in each variable. -/
theorem sidesBalanced_isCocontinuousBilinear :
    IsCocontinuousBilinear k (sidesBalanced s t ξ x).toFunctor :=
  ⟨fun W ↦ ((rightHom s t ξ).cocontinuous firstLast ⊤ le_top).comp
      (B'.cocontinuous_left _ _ ((oldApp s x).obj W)),
    fun n ↦ (s.cocontinuous x ⊤ le_top).comp
      (B'.cocontinuous_right (WithTop.coe_le_coe.2 le_top) le_top ((newApp s t ξ).obj n))⟩

variable (hu : (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
  (WithTop.coe_le_coe.2 le_top) le_top).IsBalancedDeligneKellyProduct)

/-- The extension of `sidesBalanced` to a new category, given on pairs by the two values. -/
def sidesPresentation :
    PairPresentation
      (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
        (WithTop.coe_le_coe.2 le_top) le_top)
      (B'.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
        (WithTop.coe_le_coe.2 le_top) le_top) :=
  let e := hu.exists_extension (sidesBalanced s t ξ x)
    (sidesBalanced_isCocontinuousBilinear s t ξ x)
  { functor := e.choose
    cocontinuous := e.choose_spec.choose
    fst := oldApp s x
    snd := newApp s t ξ
    scalar := fun c ↦ (midApp s).obj c
    fstIso := fun W c ↦ (s.μ (i := x) (j := ⊤) (l := ⊤) le_top le_rfl W c).symm
    sndIso := fun c n ↦
      (rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top c n
    iso := e.choose_spec.choose_spec.choose
    iso_naturality_left := e.choose_spec.choose_spec.choose_spec.1
    iso_naturality_right := e.choose_spec.choose_spec.choose_spec.2.1
    iso_balance := e.choose_spec.choose_spec.choose_spec.2.2 }

end CollageHom

end BraidedDualizability.TensModel

end
