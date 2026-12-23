/-
A left action of pairs read as a right action of the two factors, the first through a comparison.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairCentering

/-!
# Pairs read backwards

For a monoidal functor `w : Cᴹᵒᵖ ⥤ G`, pairs in `Dᴹᵒᵖ × C` map monoidally to the opposite of
`G × D` by `(d, c) ↦ (w c, d)`, so a left module category over a monoidal category receiving pairs
in `G × D` has right actions of `Dᴹᵒᵖ` and of `C`.

* `BraidedDualizability.AdjointOne.pairBack`: the functor on pairs.
* `BraidedDualizability.AdjointOne.backProj`: followed by a functor out of pairs.
* `BraidedDualizability.AdjointOne.conj_backProj_unmop`: its images of maps of products.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {G : Type*} [Category G] [MonoidalCategory G]
  (w : Cᴹᵒᵖ ⥤ G)

/-- The functor `(d, c) ↦ (w c, d)` into the opposite of pairs. -/
def pairBack : Dᴹᵒᵖ × C ⥤ (G × D)ᴹᵒᵖ where
  obj p := mop (w.obj (mop p.2), p.1.unmop)
  map f := ((w.map f.2.mop) ×ₘ f.1.unmop).mop
  map_id p := Quiver.Hom.unmop_inj (Prod.ext (w.map_id (mop p.2)) rfl)
  map_comp f g := Quiver.Hom.unmop_inj (Prod.ext (w.map_comp f.2.mop g.2.mop) rfl)

variable [w.Monoidal]

/-- Reading pairs backwards is monoidal. -/
def pairBackCore : (pairBack (D := D) w).CoreMonoidal where
  εIso := (Iso.prod (Functor.Monoidal.εIso w) (Iso.refl (𝟙_ D))).mop
  μIso p q := (Iso.prod (Functor.Monoidal.μIso w (mop q.2) (mop p.2))
    (Iso.refl (q.1.unmop ⊗ p.1.unmop))).mop
  μIso_hom_natural_left f q := Quiver.Hom.unmop_inj (Prod.ext
    (Functor.LaxMonoidal.μ_natural_right w (mop q.2) f.2.mop)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  μIso_hom_natural_right q f := Quiver.Hom.unmop_inj (Prod.ext
    (Functor.LaxMonoidal.μ_natural_left w f.2.mop (mop q.2))
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  associativity p q r := Quiver.Hom.unmop_inj (Prod.ext (by
    change w.obj (mop r.2) ◁ μ w (mop q.2) (mop p.2) ≫ μ w (mop r.2) (mop q.2 ⊗ mop p.2) ≫
        w.map (α_ (mop r.2) (mop q.2) (mop p.2)).inv =
      (α_ _ _ _).inv ≫ μ w (mop r.2) (mop q.2) ▷ w.obj (mop p.2) ≫
        μ w (mop r.2 ⊗ mop q.2) (mop p.2)
    rw [← Category.assoc, ← Category.assoc,
      ← cancel_mono (w.map (α_ (mop r.2) (mop q.2) (mop p.2)).hom)]
    simp) (by
    change r.1.unmop ◁ 𝟙 (q.1.unmop ⊗ p.1.unmop) ≫ 𝟙 _ ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ 𝟙 (r.1.unmop ⊗ q.1.unmop) ▷ p.1.unmop ≫ 𝟙 _
    simp))
  left_unitality p := Quiver.Hom.unmop_inj (Prod.ext
    (Functor.LaxMonoidal.right_unitality w (mop p.2)) (by
      change (ρ_ p.1.unmop).hom = p.1.unmop ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _ ≫ (ρ_ p.1.unmop).hom
      simp))
  right_unitality p := Quiver.Hom.unmop_inj (Prod.ext
    (Functor.LaxMonoidal.left_unitality w (mop p.2)) (by
      change (λ_ p.1.unmop).hom = 𝟙 (𝟙_ D) ▷ p.1.unmop ≫ 𝟙 _ ≫ (λ_ p.1.unmop).hom
      simp))

instance : (pairBack (D := D) w).Monoidal := (pairBackCore w).toMonoidal

variable {K : Type*} [Category K] [MonoidalCategory K] (P : G × D ⥤ K) [P.Monoidal]

/-- Pairs read backwards, then mapped out of pairs. -/
abbrev backProj : Dᴹᵒᵖ × C ⥤ Kᴹᵒᵖ :=
  pairBack w ⋙ mopMap P

/-- A map of products of pairs, read backwards. -/
def backMap {p q p' q' : Dᴹᵒᵖ × C} (f : p ⊗ q ⟶ p' ⊗ q') :
    ((pairBack w).obj q).unmop ⊗ ((pairBack w).obj p).unmop ⟶
      ((pairBack w).obj q').unmop ⊗ ((pairBack w).obj p').unmop :=
  (μ w (mop q.2) (mop p.2) ≫ w.map f.2.mop ≫ δ w (mop q'.2) (mop p'.2)) ×ₘ f.1.unmop

/-- The image of a map of products under `backProj` is that of the map read backwards. -/
theorem conj_backProj_unmop {p q p' q' : Dᴹᵒᵖ × C} (f : p ⊗ q ⟶ p' ⊗ q') :
    (conj (backProj w P) f).unmop = conj P (backMap w f) := by
  change (μ P _ _ ≫ P.map (μ (pairBack w) p q).unmop) ≫ P.map ((pairBack w).map f).unmop ≫
      (P.map (δ (pairBack w) p' q').unmop ≫ δ P _ _) = μ P _ _ ≫ P.map (backMap w f) ≫ δ P _ _
  simp only [Category.assoc, ← P.map_comp_assoc]
  congr 3
  ext
  · rfl
  · exact (Category.id_comp _).trans (Category.comp_id _)

end BraidedDualizability.AdjointOne
