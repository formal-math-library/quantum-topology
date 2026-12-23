/-
Comparisons of central objects carried back along a monoidal equivalence.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairCentering

/-!
# Comparisons carried back along a monoidal equivalence

Let `h : G ⥤ H` be a monoidal equivalence and `η` a monoidal isomorphism from the identity to
`h ⋙ w`. A comparison `ρ` of the image under `h` of an object of `G` with one of `H` gives one of
the object with the image under `w`; if `ρ` crosses by half-braidings so does the new one, and
monoidality is kept.

* `BraidedDualizability.AdjointOne.crossing_inverse`: crossing is kept.
* `BraidedDualizability.AdjointOne.inverse_tensor`, `inverse_unit`: monoidality is kept.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.AdjointOne

open Canon

variable {G : Type*} [Category G] [MonoidalCategory G] {H : Type*} [Category H]
  [MonoidalCategory H] {h : G ⥤ H} [h.Monoidal] {w : H ⥤ G} [w.Monoidal]
  (η : 𝟭 G ≅ h ⋙ w) [NatTrans.IsMonoidal η.hom]

/-- The comparison at a tensor product, read through the two functors. -/
theorem tensor_unit_app (X Y : G) :
    (η.hom.app X ⊗ₘ η.hom.app Y) =
      η.hom.app (X ⊗ Y) ≫ w.map (δ h X Y) ≫ δ w (h.obj X) (h.obj Y) := by
  have e := NatTrans.IsMonoidal.tensor (τ := η.hom) X Y
  simp only [Functor.LaxMonoidal.id_μ, comp_μ, Category.id_comp] at e
  simp [e, ← Functor.map_comp_assoc]

omit η in
/-- A square in the target of a monoidal functor, read in the image. -/
theorem map_square {p a b : H} {o o' : H} {c : o ⟶ o'} {d : o' ⟶ p ⊗ a} {r : a ⟶ b}
    {d' : o ⟶ a ⊗ p} {z : b ⊗ p ⟶ p ⊗ b} (e : c ≫ d ≫ p ◁ r = d' ≫ r ▷ p ≫ z) :
    w.map c ≫ w.map d ≫ δ w p a ≫ w.obj p ◁ w.map r =
      w.map d' ≫ δ w a p ≫ w.map r ▷ w.obj p ≫ conj w z := by
  rw [conj, Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc,
    Functor.OplaxMonoidal.δ_natural_right, ← w.map_comp_assoc, ← w.map_comp_assoc,
    ← w.map_comp_assoc, ← w.map_comp_assoc]
  simp [e]

/-- A crossing is carried back along the equivalence. -/
theorem crossing_inverse [h.EssSurj] (X : DrinfeldCenter G) (Z : DrinfeldCenter H)
    (ρ : h.obj X.1 ⟶ Z.1)
    (hρ : ∀ g, h.map (X.2.β g).hom ≫ δ h g X.1 ≫ h.obj g ◁ ρ =
      δ h X.1 g ≫ ρ ▷ h.obj g ≫ (Z.2.β (h.obj g)).hom) (x : H) :
    (X.2.β (w.obj x)).hom ≫ w.obj x ◁ (η.hom.app X.1 ≫ w.map ρ) =
      (η.hom.app X.1 ≫ w.map ρ) ▷ w.obj x ≫ conj w (Z.2.β x).hom := by
  suffices hg : ∀ g, (X.2.β (w.obj (h.obj g))).hom ≫
      w.obj (h.obj g) ◁ (η.hom.app X.1 ≫ w.map ρ) =
        (η.hom.app X.1 ≫ w.map ρ) ▷ w.obj (h.obj g) ≫ conj w (Z.2.β (h.obj g)).hom by
    obtain ⟨g, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage (F := h) x
    have hZ : w.obj Z.1 ◁ w.map t.hom ≫ conj w (Z.2.β x).hom =
        conj w (Z.2.β (h.obj g)).hom ≫ w.map t.hom ▷ w.obj Z.1 := by
      rw [← conj_whiskerLeft, ← conj_whiskerRight, conj_comp, conj_comp, Z.2.naturality]
    rw [← cancel_epi (X.1 ◁ w.map t.hom), reassoc_of% X.2.naturality (w.map t.hom),
      ← whisker_exchange, reassoc_of% hg g, ← hZ, whisker_exchange_assoc]
  intro g
  have hη : η.hom.app g ▷ X.1 ≫ w.obj (h.obj g) ◁ (η.hom.app X.1 ≫ w.map ρ) =
      (η.hom.app g ⊗ₘ η.hom.app X.1) ≫ w.obj (h.obj g) ◁ w.map ρ := by
    simp [tensorHom_def]
  rw [← cancel_epi (X.1 ◁ η.hom.app g), reassoc_of% X.2.naturality (η.hom.app g)]
  erw [hη, tensor_unit_app, Category.assoc, reassoc_of% (η.hom.naturality (X.2.β g).hom)]
  have hr : X.1 ◁ η.hom.app g ≫ (η.hom.app X.1 ≫ w.map ρ) ▷ w.obj (h.obj g) =
      (η.hom.app X.1 ⊗ₘ η.hom.app g) ≫ w.map ρ ▷ w.obj (h.obj g) := by
    simp [tensorHom_def']
  erw [reassoc_of% hr, tensor_unit_app]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (map_square (hρ g))

variable {E : Type*} [Category E] [MonoidalCategory E] {R : E ⥤ G} [R.Monoidal] {S : E ⥤ H}
  [S.Monoidal] (ρ : R ⋙ h ⟶ S) [NatTrans.IsMonoidal ρ]

/-- The comparison carried back respects products. -/
theorem inverse_tensor (a b : E) :
    μ R a b ≫ η.hom.app (R.obj (a ⊗ b)) ≫ w.map (ρ.app (a ⊗ b)) =
      ((η.hom.app (R.obj a) ≫ w.map (ρ.app a)) ⊗ₘ (η.hom.app (R.obj b) ≫ w.map (ρ.app b))) ≫
        μ w (S.obj a) (S.obj b) ≫ w.map (μ S a b) := by
  have e := NatTrans.IsMonoidal.tensor (τ := ρ) a b
  have e' := NatTrans.IsMonoidal.tensor (τ := η.hom) (R.obj a) (R.obj b)
  simp only [Functor.LaxMonoidal.id_μ, comp_μ, Category.id_comp] at e e'
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← w.map_comp, ← e, w.map_comp,
    w.map_comp, Category.assoc, ← reassoc_of% e']
  exact (η.hom.naturality_assoc (μ R a b) _)

/-- The comparison carried back respects units. -/
theorem inverse_unit :
    ε R ≫ η.hom.app (R.obj (𝟙_ E)) ≫ w.map (ρ.app (𝟙_ E)) = ε w ≫ w.map (ε S) := by
  have e := NatTrans.IsMonoidal.unit (τ := ρ)
  have e' := NatTrans.IsMonoidal.unit (τ := η.hom)
  simp only [Functor.LaxMonoidal.id_ε, comp_ε, Category.id_comp] at e e'
  rw [← e, w.map_comp, w.map_comp, Category.assoc, ← reassoc_of% e']
  exact (η.hom.naturality_assoc (ε R) _)

end BraidedDualizability.AdjointOne
