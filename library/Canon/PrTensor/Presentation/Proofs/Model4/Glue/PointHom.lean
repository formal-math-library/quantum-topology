import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Canon.PrTensor.Presentation.Proofs.Model.Level
import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomSides

/-!
# Comparisons of multiplicative families of cells on glued points

The image of a multiplicative family of cells under a morphism of collages is one again. Two such
families are compared by isomorphisms of their cells that commute with composites; on points with
two added top elements a comparison is given by comparisons on the old and on the two last points
that agree at the shared point.

## Main definitions

* `CollagePoint.image`: the image of a family of cells.
* `CollagePoint.Compatible`: comparisons that commute with composites.

## Main results

* `CollagePoint.exists_glue_comparison`: the glued comparison.
-/

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.TensModel.CollagePoint

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

/-- The image of a multiplicative family of cells under a morphism of collages. -/
def image (e : CollagePoint A) (F : CollageHom A B) : CollagePoint B where
  cell i j h := (F.app i j h).obj (e.cell i j h)
  compIso {i j l} h h' :=
    F.μ h h' _ _ ≪≫ (F.app i l (h.trans h')).mapIso (e.compIso h h')
  unitIso i := F.ε i ≪≫ (F.app i i le_rfl).mapIso (e.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Collage.mulRight_comp_assoc,
      Collage.mulLeft_comp_assoc]
    rw [reassoc_of% (F.μ_naturality_left (h.trans h') h'' (e.compIso h h').hom _),
      reassoc_of% (F.μ_naturality_right h (h'.trans h'') _ (e.compIso h' h'').hom),
      ← Functor.map_comp, ← Functor.map_comp, e.compIso_assoc, Functor.map_comp, Functor.map_comp]
    exact (reassoc_of% (F.μ_assoc h h' h'' _ _ _)) _
  compIso_lu {i j} h := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Collage.mulRight_comp_assoc]
    rw [reassoc_of% (F.μ_naturality_left le_rfl h (e.unitIso i).hom _), ← Functor.map_comp,
      e.compIso_lu]
    exact F.μ_lu h _
  compIso_ru {i j} h := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Collage.mulLeft_comp_assoc]
    rw [reassoc_of% (F.μ_naturality_right h le_rfl _ (e.unitIso j).hom), ← Functor.map_comp,
      e.compIso_ru]
    exact F.μ_ru h _

variable {e e' : CollagePoint B} {i j l p : P}

/-- Comparisons of the cells of three boxes commute with composites. -/
def Compatible {h : i ≤ j} {h' : j ≤ l} (a : e.cell i j h ≅ e'.cell i j h)
    (b : e.cell j l h' ≅ e'.cell j l h')
    (c : e.cell i l (h.trans h') ≅ e'.cell i l (h.trans h')) : Prop :=
  (e.compIso h h').hom ≫ c.hom = B.mulHom h h' a.hom b.hom ≫ (e'.compIso h h').hom

/-- The comparison that compatibility prescribes on the long box. -/
def crossed {h : i ≤ j} {h' : j ≤ l} (a : e.cell i j h ≅ e'.cell i j h)
    (b : e.cell j l h' ≅ e'.cell j l h') :
    e.cell i l (h.trans h') ≅ e'.cell i l (h.trans h') :=
  (e.compIso h h').symm ≪≫ B.mulIso h h' a b ≪≫ e'.compIso h h'

/-- Comparisons are compatible when the long one is the prescribed one. -/
theorem compatible_iff {h : i ≤ j} {h' : j ≤ l} {a : e.cell i j h ≅ e'.cell i j h}
    {b : e.cell j l h' ≅ e'.cell j l h'}
    {c : e.cell i l (h.trans h') ≅ e'.cell i l (h.trans h')} :
    Compatible a b c ↔ c = crossed a b := by
  rw [Iso.ext_iff]
  simp [Compatible, crossed, Iso.eq_inv_comp, Collage.mulIso_hom]

/-- The prescribed comparisons commute with associators. -/
theorem crossed_assoc {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}
    {a : e.cell i j h ≅ e'.cell i j h} {b : e.cell j l h' ≅ e'.cell j l h'}
    {c : e.cell l p h'' ≅ e'.cell l p h''}
    {ab : e.cell i l (h.trans h') ≅ e'.cell i l (h.trans h')}
    {bc : e.cell j p (h'.trans h'') ≅ e'.cell j p (h'.trans h'')}
    (hab : Compatible a b ab) (hbc : Compatible b c bc) :
    crossed ab c = crossed (h := h) (h' := h'.trans h'') a bc := by
  refine Iso.ext ?_
  rw [← cancel_epi (e.compIso (h.trans h') h'').hom,
    ← cancel_epi (B.mulRight (h.trans h') h'' (e.compIso h h').hom (e.cell l p h''))]
  simp only [crossed, Iso.trans_hom, Iso.symm_hom, Collage.mulIso_hom, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← Category.assoc, e.compIso_assoc h h' h'']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← B.mulHom_id_left, ← B.mulHom_id_right, Collage.mulHom_comp_assoc,
    Collage.mulHom_comp_assoc, Category.id_comp, Category.id_comp, hab, hbc]
  conv_lhs => rw [← Category.comp_id c.hom, ← Collage.mulHom_comp_assoc, B.mulHom_id_right]
  conv_rhs => rw [← Category.comp_id a.hom, ← Collage.mulHom_comp_assoc, B.mulHom_id_left]
  rw [e'.compIso_assoc, Collage.assoc_naturality_assoc]

section Glue

open CollageHom (junction firstLast)

variable {I : Type} [Preorder I] {B : Collage k (WithTop (WithTop I))} {e e' : CollagePoint B}

/-- Comparisons on the old and on the two last points, equal at the shared point, come from a
comparison on all points that commutes with composites and units. -/
theorem exists_glue_comparison
    (s : ∀ i j (h : i ≤ j), (e.restrict (Tail.oldPoints I)).cell i j h ≅
      (e'.restrict (Tail.oldPoints I)).cell i j h)
    (t : ∀ i j (h : i ≤ j), (e.restrict (Tail.lastPoints I)).cell i j h ≅
      (e'.restrict (Tail.lastPoints I)).cell i j h)
    (hs : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
      Compatible (s i j h) (s j l h') (s i l (h.trans h')))
    (ht : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
      Compatible (t i j h) (t j l h') (t i l (h.trans h')))
    (us : ∀ i, ((e.restrict (Tail.oldPoints I)).unitIso i).hom ≫ (s i i le_rfl).hom =
      ((e'.restrict (Tail.oldPoints I)).unitIso i).hom)
    (ut : ∀ i, ((e.restrict (Tail.lastPoints I)).unitIso i).hom ≫ (t i i le_rfl).hom =
      ((e'.restrict (Tail.lastPoints I)).unitIso i).hom)
    (hmid : (s ⊤ ⊤ le_rfl).hom = (t firstLast firstLast le_rfl).hom) :
    ∃ c : ∀ i j (h : i ≤ j), e.cell i j h ≅ e'.cell i j h,
      (∀ {i j l} (h : i ≤ j) (h' : j ≤ l), Compatible (c i j h) (c j l h') (c i l (h.trans h'))) ∧
      (∀ i, (e.unitIso i).hom ≫ (c i i le_rfl).hom = (e'.unitIso i).hom) ∧
      (∀ i j (h : i ≤ j), c _ _ ((Tail.oldPoints I).monotone h) = s i j h) ∧
      ∀ i j (h : i ≤ j), c _ _ ((Tail.lastPoints I).monotone h) = t i j h := by
  have emid : (s ⊤ ⊤ le_rfl : e.cell (junction I) (junction I) le_rfl ≅
      e'.cell (junction I) (junction I) le_rfl) = t firstLast firstLast le_rfl := Iso.ext hmid
  let te : e.cell (junction I) ⊤ le_top ≅ e'.cell (junction I) ⊤ le_top := t firstLast ⊤ le_top
  let z : e.cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl ≅ e'.cell ⊤ ⊤ le_rfl := t ⊤ ⊤ le_rfl
  let ol : ∀ (x y : WithTop I) (h : (x : WithTop (WithTop I)) ≤ y),
      e.cell x y h ≅ e'.cell x y h := fun x y h ↦ s x y (WithTop.coe_le_coe.1 h)
  have hol : ∀ {x y w : WithTop I} (h : (x : WithTop (WithTop I)) ≤ y)
      (h' : (y : WithTop (WithTop I)) ≤ w),
      Compatible (ol x y h) (ol y w h') (ol x w (h.trans h')) := fun h h' ↦
    hs (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
  let n : ∀ x : WithTop I, e.cell (x : WithTop (WithTop I)) ⊤ le_top ≅ e'.cell x ⊤ le_top :=
    fun x ↦ crossed (h := WithTop.coe_le_coe.2 le_top) (h' := le_top)
      (ol x ⊤ (WithTop.coe_le_coe.2 le_top)) te
  have hne : n ⊤ = te := by
    have w := (ht (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top)
    rw [← emid] at w
    exact (compatible_iff.1 w).symm
  have hn : ∀ x, Compatible (h := WithTop.coe_le_coe.2 le_top) (h' := le_top)
      (ol x ⊤ (WithTop.coe_le_coe.2 le_top)) te (n x) := fun x ↦ compatible_iff.2 rfl
  let c : ∀ i j (h : i ≤ j), e.cell i j h ≅ e'.cell i j h := fun i j h ↦ match i, j, h with
    | some x, some y, h => ol x y h
    | some x, none, _ => n x
    | none, none, _ => z
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  refine ⟨c, fun {i j l} h h' ↦ ?_, fun i ↦ ?_, fun i j h ↦ rfl, fun i j h ↦ ?_⟩
  · exact match i, j, l, h, h' with
    | some x, some y, some w, h, h' => hol h h'
    | some x, some y, none, h, _ => compatible_iff.2
        (crossed_assoc (h := h) (hol h (WithTop.coe_le_coe.2 le_top)) (hn y))
    | some x, none, none, _, _ => compatible_iff.2
        (crossed_assoc (hn x) (ht (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl)).symm
    | none, none, none, _, _ => ht (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl
    | _, none, some w, _, h' => absurd h' (WithTop.not_top_le_coe w)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  · exact match i with
    | some x => us x
    | none => ut ⊤
  · exact match i, j, h with
    | some ⟨⟩, some ⟨⟩, _ => emid
    | some ⟨⟩, none, _ => hne
    | none, none, _ => rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

end Glue

end BraidedDualizability.TensModel.CollagePoint

end
