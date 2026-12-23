/-
Duals of the objects of a part with framed points.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodDuals
import Canon.PrTensor.Presentation.Proofs.DualLabels.Lift

/-!
# Duals over framed points

A faithful monoidal functor to a labelled category, with framed points of all its images, for
which the comparisons of products are good, whose images exhaust the framed points and the good
morphisms between them, has duals of all objects in its source.

* `BraidedDualizability.TensBridge.LabelData.exists_exactPairing_of_framed`.
-/

noncomputable section

universe v' u' v u

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge.LabelData

variable {k : Type u} [Field k] {H : Type v} [Category.{v} H] [MonoidalCategory H]
  {L : LabelData k H} {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  (G : D ⥤ H) [G.Monoidal]

/-- The source of a faithful monoidal functor whose images exhaust framed points and good
morphisms has duals. -/
theorem exists_exactPairing_of_framed [G.Faithful] (pt : ∀ x, 𝟙_ H ⟶ G.obj x)
    (hunit : pt (𝟙_ D) = ε G)
    (hμ : ∀ x y, L.IsGood (tensorPoint (pt x) (pt y)) (pt (x ⊗ y)) (μ G x y))
    (hμ' : ∀ x y, L.IsGood (pt (x ⊗ y)) (tensorPoint (pt x) (pt y)) (δ G x y))
    (hpt : ∀ x, L.IsFramed (pt x))
    (hobj : ∀ {z : H} (p : 𝟙_ H ⟶ z), L.IsFramed p →
      ∃ (x : D) (i : G.obj x ≅ z), pt x ≫ i.hom = p)
    (hmap : ∀ {x y : D} (f : G.obj x ⟶ G.obj y), L.IsGood (pt x) (pt y) f → ∃ a, G.map a = f)
    (x : D) : ∃ y, Nonempty (ExactPairing x y) := by
  obtain ⟨z, q, P, hq, hη, hε⟩ := (hpt x).exists_dual
  obtain ⟨y, i, hi⟩ := hobj q hq
  let P' : ExactPairing (G.obj x) (G.obj y) := @exactPairingCongrRight _ _ _ _ _ _ P i
  have h₀ := L.isFramed_unit.isGood_iso_inv (Functor.Monoidal.εIso G)
  have h₁ := L.isFramed_unit.isGood_iso (Functor.Monoidal.εIso G)
  rw [Functor.Monoidal.εIso_hom, Category.id_comp, ← hunit] at h₀ h₁
  have hi₁ := (hpt y).isGood_iso i
  have hi₀ := (hpt y).isGood_iso_inv i
  rw [hi] at hi₁ hi₀
  obtain ⟨g, hg⟩ := hmap _
    (h₀.comp ((hη.comp ((hpt x).isGood_id.tensor hi₀)).comp (hμ x y)))
  obtain ⟨e, he⟩ := hmap _
    ((hμ' y x).comp (((hi₁.tensor (hpt x).isGood_id).comp hε).comp h₁))
  have hg' : ε G ≫ G.map g ≫ δ G x y = η_ (G.obj x) (G.obj y) := by
    change ε G ≫ G.map g ≫ δ G x y = η_ (G.obj x) z ≫ G.obj x ◁ i.inv
    rw [hg]
    simp
  have he' : μ G y x ≫ G.map e ≫ η G = ε_ (G.obj x) (G.obj y) := by
    change μ G y x ≫ G.map e ≫ η G = i.hom ▷ G.obj x ≫ ε_ (G.obj x) z
    rw [he]
    simp [hunit]
  have hr : G.map (rightSnake g e) = G.map (𝟙 y) := by
    rw [DualLabels.map_rightSnake, hg', he', G.map_id, rightSnake,
      ExactPairing.coevaluation_evaluation_assoc]
    simp
  have hl : G.map (leftSnake g e) = G.map (𝟙 x) := by
    rw [DualLabels.map_leftSnake, hg', he', G.map_id, leftSnake,
      ExactPairing.evaluation_coevaluation_assoc]
    simp
  exact ⟨y, nonempty_exactPairing_of_isIso_zigzags g e
    (by rw [G.map_injective hr]; infer_instance) (by rw [G.map_injective hl]; infer_instance)⟩

end BraidedDualizability.TensBridge.LabelData

end
