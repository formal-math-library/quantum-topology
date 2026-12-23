import Canon.PrTensor.CentralProduct
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp

/-!
# Products of central algebras along equivalences

A product of central algebras stays one when a factor is replaced by a central algebra that is
monoidally equivalent to it compatibly with the central functors and their half-braidings.

## Main result

* `BraidedDualizability.BrTensModel.Small.nonempty_product_of_equivalence`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BraidedDualizability.BrTensModel.Small

open PrTensor

section Squares

universe v w w'

variable {M : Type w} [Category.{v} M] [MonoidalCategory M] {L : Type w'} [Category.{v} L]
  [MonoidalCategory L] (T : M ⥤ L) [T.Monoidal]

omit [MonoidalCategory M] [MonoidalCategory L] [T.Monoidal] in
private theorem map_square {x x' y y' : M} {X Y : L} {f : x ⟶ x'} {g : y ⟶ y'} {a : x ⟶ y}
    {w : x' ⟶ y'} {c : T.obj x' ⟶ X} {d : T.obj y' ⟶ Y} {r : X ⟶ Y}
    (h : T.map w ≫ d = c ≫ r) (e : a ≫ g = f ≫ w) :
    T.map a ≫ T.map g ≫ d = (T.map f ≫ c) ≫ r := by
  rw [← T.map_comp_assoc, e, T.map_comp_assoc, h, Category.assoc]

private theorem tensor_square {x x' y y' z₁ z₂ z : M} {X Y Z : L} {f : x ⟶ x'} {g : y ⟶ y'}
    {a₁ : x ⊗ y ⟶ z₁} {a₂ : z₁ ⟶ z₂} {a₃ : z₂ ⟶ z} {w : x' ⊗ y' ⟶ z} {c : T.obj x' ⟶ X}
    {d : T.obj y' ⟶ Y} {e' : T.obj z ⟶ Z} {r : X ⊗ Y ⟶ Z}
    (h : μ T x' y' ≫ T.map w ≫ e' = (c ⊗ₘ d) ≫ r) (e : a₁ ≫ a₂ ≫ a₃ = (f ⊗ₘ g) ≫ w) :
    (μ T x y ≫ T.map a₁) ≫ T.map a₂ ≫ T.map a₃ ≫ e' =
      ((T.map f ≫ c) ⊗ₘ (T.map g ≫ d)) ≫ r := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, ← h, μ_natural_assoc,
    ← T.map_comp_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc, Category.assoc, e]

private theorem unit_square {z₁ z₂ z : M} {Z : L} {a₁ : 𝟙_ M ⟶ z₁} {a₂ : z₁ ⟶ z₂}
    {a₃ : z₂ ⟶ z} {w : 𝟙_ M ⟶ z} {e' : T.obj z ⟶ Z} {r : 𝟙_ L ⟶ Z}
    (h : ε T ≫ T.map w ≫ e' = r) (e : a₁ ≫ a₂ ≫ a₃ = w) :
    (ε T ≫ T.map a₁) ≫ T.map a₂ ≫ T.map a₃ ≫ e' = r := by
  rw [← h, ← e, Category.assoc, T.map_comp_assoc, T.map_comp_assoc]

private theorem crossing_square {x x' y z₁ z₂ : M} {X : L} {f : x ⟶ x'} {a₁ : x ⊗ y ⟶ z₁}
    {a₂ : z₁ ⟶ z₂} {a₃ : z₂ ⟶ y ⊗ x} {w : x' ⊗ y ⟶ y ⊗ x'} {c : T.obj x' ⟶ X}
    {b : X ⊗ T.obj y ⟶ T.obj y ⊗ X}
    (h : c ▷ T.obj y ≫ b = μ T x' y ≫ T.map w ≫ δ T y x' ≫ T.obj y ◁ c)
    (e : f ▷ y ≫ w = a₁ ≫ a₂ ≫ a₃ ≫ y ◁ f) :
    (T.map f ≫ c) ▷ T.obj y ≫ b = (μ T x y ≫ T.map a₁) ≫ T.map a₂ ≫ (T.map a₃ ≫ δ T y x) ≫
      T.obj y ◁ (T.map f ≫ c) := by
  rw [comp_whiskerRight, Category.assoc, h, MonoidalCategory.whiskerLeft_comp, μ_natural_left_assoc]
  simp only [Category.assoc]
  rw [δ_natural_right_assoc, ← T.map_comp_assoc, e]
  simp only [Category.assoc, Functor.map_comp]

end Squares

variable {k : Type u} [Field k] {A B A' B' AA BB : BrTensCat k} {C C₀ : CentralAlg A B}
  {V : CentralAlg A' B'} {PA : BrTensCat.Product A A' AA} {PB : BrTensCat.Product B B' BB}
  {E : CentralAlg AA BB}

-- The functors of the equivalences are compared by `rfl` only up to unfolding them.
set_option backward.isDefEq.respectTransparency false in
/-- A product of central algebras, moved along an equivalence of its first factor. -/
theorem nonempty_product_of_equivalence (Φ : C.carrier ⥤ C₀.carrier) [Φ.Monoidal]
    [Φ.IsEquivalence] (hΦ : IsCocontinuousLinear k Φ)
    (φ : (C.functor ⋙ Center.forget C.carrier) ⋙ Φ ≅ C₀.functor ⋙ Center.forget C₀.carrier)
    (hμ : ∀ p q, μ Φ (C.functor.obj p).1 (C.functor.obj q).1 ≫ Φ.map (μ C.functor p q).f ≫
        φ.hom.app (p ⊗ q) = (φ.hom.app p ⊗ₘ φ.hom.app q) ≫ (μ C₀.functor p q).f)
    (hε : ε Φ ≫ Φ.map (ε C.functor).f ≫ φ.hom.app (𝟙_ _) = (ε C₀.functor).f)
    (hβ : ∀ p c, φ.hom.app p ▷ Φ.obj c ≫ ((C₀.functor.obj p).2.β (Φ.obj c)).hom =
      μ Φ (C.functor.obj p).1 c ≫ Φ.map ((C.functor.obj p).2.β c).hom ≫
        δ Φ c (C.functor.obj p).1 ≫ Φ.obj c ◁ φ.hom.app p)
    (P : CentralAlg.Product C₀ V PA PB E) :
    Nonempty (CentralAlg.Product C V PA PB E) := by
  let e : C.carrier ≌ C₀.carrier := Φ.asEquivalence
  have : e.functor.Additive := hΦ.1
  have : e.functor.Linear k := hΦ.2.1
  let i : V.carrier ≌ V.carrier := CategoryTheory.Equivalence.refl
  have : i.functor.Additive := inferInstanceAs (𝟭 V.carrier).Additive
  have : i.functor.Linear k := inferInstanceAs (Functor.Linear k (𝟭 V.carrier))
  let F : C.carrier × V.carrier ⥤ E.carrier := Φ.prod (𝟭 V.carrier) ⋙ P.toProduct.functor
  refine ⟨{
    toProduct :=
      { functor := F
        isDeligneKellyProduct :=
          (IsDeligneKellyProduct.precomp_equivalence P.toProduct.isDeligneKellyProduct e i).of_iso
            (show e.functor ⋙ Functor.curry.obj P.toProduct.functor ⋙
                (Functor.whiskeringLeft V.carrier V.carrier E.carrier).obj i.functor ≅
                Functor.curry.obj F from NatIso.ofComponents (fun x ↦
                  NatIso.ofComponents (fun y ↦ Iso.refl _)
              fun g ↦ by simp [F, e, i, Functor.prod]; rfl)
              fun f ↦ by ext; simp [F, e, i, Functor.prod]; rfl) }
    centralIso := fun p p' ↦
      P.toProduct.functor.mapIso (Iso.prod (φ.app p) (Iso.refl (V.functor.obj p').1)) ≪≫
        P.centralIso p p'
    centralIso_naturality := fun {p q p' q'} f f' ↦ ?_
    centralIso_tensor := fun p q p' q' ↦ ?_
    centralIso_unit := ?_
    centralIso_halfBraiding := fun p p' c c' ↦ ?_ }⟩
  · exact map_square P.toProduct.functor (P.centralIso_naturality f f')
      (Prod.ext (φ.hom.naturality f) ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine tensor_square P.toProduct.functor (P.centralIso_tensor p q p' q') (Prod.ext ?_ ?_)
    · exact hμ p q
    · simp
  · refine unit_square P.toProduct.functor P.centralIso_unit (Prod.ext ?_ ?_)
    · exact hε
    · simp
  · refine crossing_square P.toProduct.functor (P.centralIso_halfBraiding p p' (Φ.obj c) c')
      (Prod.ext ?_ ?_)
    · exact hβ p c
    · simp

end BraidedDualizability.BrTensModel.Small
