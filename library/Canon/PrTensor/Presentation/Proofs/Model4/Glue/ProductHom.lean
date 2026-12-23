import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductPostcomp
import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomSides
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductComparison
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductPrecomp

/-!
# Gluing comparisons of products of collages

On points with two added top elements, a comparison of two products along three morphisms of
collages comes from one on the old points and one on the two last points which agree at the
shared point, provided compositions of the two source collages there are balanced Deligne–Kelly
products.

## Main results

* `CollageProductHom.exists_glue`: the glued comparison.
-/

noncomputable section

open CategoryTheory Limits
open Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]

namespace CollageProductHom

section Basic

variable {P Q : Type} [Preorder P] [Preorder Q] {A B C A' B' C' : Collage k P}
  {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'}
  {G : CollageHom B B'} {H : CollageHom C C'}

/-- Comparisons along morphisms are equal when their components are. -/
theorem ext_of_iso {S T : CollageProductHom Φ Φ' F G H}
    (e : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (S.iso h X Y).hom = (T.iso h X Y).hom) : S = T := by
  obtain ⟨_⟩ := S
  obtain ⟨_⟩ := T
  congr
  funext i j h X Y
  exact Iso.ext (e h X Y)

variable (S : CollageProductHom Φ Φ' F G H)

/-- Restriction along a monotone map of points. -/
def restrictPoints (f : Q →o P) :
    CollageProductHom (Φ.restrict f) (Φ'.restrict f) (F.restrict f) (G.restrict f)
      (H.restrict f) where
  iso h X Y := S.iso (f.monotone h) X Y
  iso_naturality h _ _ u _ _ v := S.iso_naturality (f.monotone h) u v
  iso_comp h h' := S.iso_comp (f.monotone h) (f.monotone h')
  iso_unit i := S.iso_unit (f i)

/-- The comparison on one box, as a comparison of two products between the same collages. -/
def compar (i j : P) (h : i ≤ j) :
    CollageProduct.Compar (Φ'.precomp F G) (Φ.postcomp H) i j h :=
  NatTrans.mk (fun X ↦ NatTrans.mk (fun Y ↦ (S.iso h X Y).hom) fun Y Y' g ↦ by
      have e := S.iso_naturality h (𝟙 X) g
      simpa [CollageProduct.precomp, CollageProduct.postcomp, CollageProduct.map, bimap] using e)
    fun X X' f ↦ NatTrans.ext (funext fun Y ↦ by
      have e := S.iso_naturality h f (𝟙 Y)
      simpa [CollageProduct.precomp, CollageProduct.postcomp, CollageProduct.map, bimap] using e)

instance isIso_compar (i j : P) (h : i ≤ j) : IsIso (S.compar i j h) := by
  have : ∀ X Y, IsIso (((S.compar i j h).app X).app Y) := fun X Y ↦
    inferInstanceAs (IsIso (S.iso h X Y).hom)
  have : ∀ X, IsIso ((S.compar i j h).app X) := fun X ↦ NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The comparisons on boxes commute with composition. -/
theorem compatible {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    CollageProduct.Compatible (S.compar i j h) (S.compar j l h')
      (S.compar i l (h.trans h')) := fun X Y X' Y' ↦ by
  refine Eq.trans ?_ (S.iso_comp h h' X Y X' Y')
  exact Category.assoc _ _ _

/-- A comparison along morphisms from compatible comparisons on boxes. -/
def ofCompar (τ : ∀ i j h, CollageProduct.Compar (Φ'.precomp F G) (Φ.postcomp H) i j h)
    (hiso : ∀ i j h, IsIso (τ i j h))
    (hτ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      CollageProduct.Compatible (τ i j h) (τ j l h') (τ i l (h.trans h')))
    (hunit : ∀ i, (Φ'.unitIso i).hom ≫ Φ'.map le_rfl (F.ε i).hom (G.ε i).hom ≫
        CollageProduct.compar (τ i i le_rfl) (A.unit i) (B.unit i) =
      (H.ε i).hom ≫ (H.app i i le_rfl).map (Φ.unitIso i).hom) :
    CollageProductHom Φ Φ' F G H where
  iso {i j} h X Y :=
    haveI := hiso i j h
    ((asIso (τ i j h)).app X).app Y
  iso_naturality {i j} h X X' f Y Y' g := by
    refine Eq.trans ?_ ((CollageProduct.compar_naturality (τ i j h) f g).trans ?_)
    · rfl
    · exact congrArg (_ ≫ ·) (CollageProduct.bimap_whiskeringRight Φ H h f g)
  iso_comp h h' X Y X' Y' := (Category.assoc _ _ _).symm.trans (hτ h h' X Y X' Y')
  iso_unit i := hunit i

end Basic

section Glue

open CollageHom (junction firstLast)

variable {I : Type} [Preorder I] {A B C A' B' C' : Collage k (WithTop (WithTop I))}
  {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'}
  {G : CollageHom B B'} {H : CollageHom C C'}

/-- Comparisons on the old and on the two last points, equal at the shared point, come from one
comparison on all points. -/
theorem exists_glue (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
    (s : CollageProductHom (Φ.restrict (Tail.oldPoints I)) (Φ'.restrict (Tail.oldPoints I))
      (F.restrict (Tail.oldPoints I)) (G.restrict (Tail.oldPoints I))
      (H.restrict (Tail.oldPoints I)))
    (t : CollageProductHom (Φ.restrict (Tail.lastPoints I)) (Φ'.restrict (Tail.lastPoints I))
      (F.restrict (Tail.lastPoints I)) (G.restrict (Tail.lastPoints I))
      (H.restrict (Tail.lastPoints I)))
    (hmid : ∀ X Y, (s.iso (i := ⊤) (j := ⊤) le_rfl X Y).hom =
      (t.iso (i := firstLast) (j := firstLast) le_rfl X Y).hom) :
    ∃ S : CollageProductHom Φ Φ' F G H,
      S.restrictPoints (Tail.oldPoints I) = s ∧ S.restrictPoints (Tail.lastPoints I) = t := by
  let Ψ := Φ'.precomp F G
  let Ω := Φ.postcomp H
  let ol : ∀ x y : WithTop I, ∀ h : (x : WithTop (WithTop I)) ≤ y,
      CollageProduct.Compar Ψ Ω x y h := fun x y h ↦ s.compar x y (WithTop.coe_le_coe.1 h)
  let e : CollageProduct.Compar Ψ Ω (junction I) ⊤ le_top := t.compar firstLast ⊤ le_top
  let z : CollageProduct.Compar Ψ Ω ⊤ ⊤ le_rfl := t.compar ⊤ ⊤ le_rfl
  have hol : ∀ {x y w : WithTop I} (h : (x : WithTop (WithTop I)) ≤ y)
      (h' : (y : WithTop (WithTop I)) ≤ w),
      CollageProduct.Compatible (ol x y h) (ol y w h') (ol x w (h.trans h')) := fun h h' ↦
    s.compatible (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
  have emid : ol ⊤ ⊤ le_rfl = t.compar firstLast firstLast le_rfl :=
    NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun Y ↦ hmid X Y))
  have hoe : CollageProduct.Compatible (ol ⊤ ⊤ le_rfl) e e := by
    rw [emid]
    exact t.compatible (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
  have hez : CollageProduct.Compatible e z e :=
    t.compatible (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl
  have uA := fun x : WithTop I ↦ hA.universal (i := (x : WithTop (WithTop I))) (j := junction I)
    (l := ⊤) (WithTop.coe_le_coe.2 le_top) le_top
  have uB := fun x : WithTop I ↦ hB.universal (i := (x : WithTop (WithTop I))) (j := junction I)
    (l := ⊤) (WithTop.coe_le_coe.2 le_top) le_top
  choose c hc hc' using fun x : WithTop I ↦
    CollageProduct.existsUnique_compatible (uA x) (uB x)
      (hol (x := x) (y := ⊤) (w := ⊤) (WithTop.coe_le_coe.2 le_top) le_rfl) hoe
  have hce : c ⊤ = e := (hc' ⊤ e hoe).symm
  let τ : ∀ i j h, CollageProduct.Compar Ψ Ω i j h := fun i j h ↦ match i, j, h with
    | some x, some y, h => ol x y h
    | some x, none, _ => c x
    | none, none, _ => z
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  have hτ : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
      CollageProduct.Compatible (τ i j h) (τ j l h') (τ i l (h.trans h')) := fun {i j l} h h' ↦
    match i, j, l, h, h' with
    | some x, some y, some w, h, h' => hol h h'
    | some x, some y, none, h, _ =>
      CollageProduct.Compatible.of_cut_left (h := h)
        (h' := WithTop.coe_le_coe.2 le_top) (h'' := le_top) (uA y) (uB y)
        (hol h (WithTop.coe_le_coe.2 le_top)) (hc y) (hc x)
    | some x, none, none, _, _ =>
      CollageProduct.Compatible.of_cut_right (h := WithTop.coe_le_coe.2 le_top) (h' := le_top)
        (h'' := le_rfl) (uA x) (uB x) (hc x) hez (hc x)
    | none, none, none, _, _ => t.compatible (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl
    | _, none, some w, _, h' => absurd h' (WithTop.not_top_le_coe w)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  have hiso : ∀ i j h, IsIso (τ i j h) := fun i j h ↦ match i, j, h with
    | some x, some y, h => s.isIso_compar x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ =>
      haveI : IsIso (ol x ⊤ (WithTop.coe_le_coe.2 le_top)) := s.isIso_compar x ⊤ le_top
      haveI : IsIso (ol ⊤ ⊤ le_rfl) := s.isIso_compar ⊤ ⊤ le_rfl
      haveI : IsIso e := t.isIso_compar firstLast ⊤ le_top
      CollageProduct.Compatible.isIso (uA x) (uB x)
        (hol (WithTop.coe_le_coe.2 le_top) le_rfl) hoe (hc x)
    | none, none, _ => t.isIso_compar ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  let S : CollageProductHom Φ Φ' F G H := ofCompar τ hiso hτ fun i ↦ match i with
    | some x => s.iso_unit x
    | none => t.iso_unit ⊤
  refine ⟨S, ext_of_iso fun {i j} h X Y ↦ rfl, ext_of_iso fun {i j} h X Y ↦ ?_⟩
  exact match i, j, h, X, Y with
    | some ⟨⟩, some ⟨⟩, _, X, Y => hmid X Y
    | some ⟨⟩, none, _, X, Y => congr_app (congr_app hce X) Y
    | none, none, _, X, Y => rfl
    | none, some y, h, _, _ => absurd h (WithTop.not_top_le_coe y)

end Glue

end CollageProductHom

end BraidedDualizability.TensModel

end
