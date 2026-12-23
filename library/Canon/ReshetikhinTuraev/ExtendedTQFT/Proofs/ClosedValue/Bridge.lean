/-
The spaces of closed 1-cells along a transformation of linear field theories.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Spaces of closed 1-cells along a transformation

A strong transformation of pseudofunctors to finite semisimple linear categories whose component
at an object `a` is an equivalence identifies, for an endomorphism `f` of `a`, the spaces
`Hom(x, F₁(f) x)` and `Hom(y, F₂(f) y)` when the component carries `x` to `y`, naturally in
2-cells.

## Main definitions and results

* `ExtendedTheory.nonempty_iso_of_generates`: an object with scalar endomorphisms which is a sum
  of copies of one generator is the generator.
* `ExtendedTheory.transportSpace`: the identification.
* `ExtendedTheory.transportSpace_naturality`: it is natural in the 2-cell.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory FinSemisimpleLinCat

noncomputable section

namespace ReshetikhinTuraev.ExtendedTheory

variable {k : Type w} [Field k]

/-- An invertible 2-cell between linear functors as a natural isomorphism. -/
def cellIso {X Y : FinSemisimpleLinCat.{w, v, u} k} {F G : X ⟶ Y} (e : F ≅ G) :
    F.functor ≅ G.functor :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- A nonzero object with only scalar endomorphisms which is a finite sum of copies of `u` is
isomorphic to `u`. -/
theorem nonempty_iso_of_generates {U : Type u} [Category.{v} U] [Preadditive U] [Linear k U]
    (u y : U) (hu : Function.Bijective fun a : k => a • 𝟙 u)
    (hy : Function.Bijective fun a : k => a • 𝟙 y)
    (hgen : ∃ (n : ℕ) (b : Limits.Bicone fun _ : Fin n => u),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ y)) : Nonempty (y ≅ u) := by
  obtain ⟨n, b, ⟨hb⟩, ⟨t⟩⟩ := hgen
  cases n with
  | zero =>
    refine absurd (hy.injective (?_ : (1 : k) • 𝟙 y = (0 : k) • 𝟙 y)) one_ne_zero
    have h0 : 𝟙 b.pt = 0 := (Limits.IsBilimit.total hb).symm.trans (by simp)
    rw [one_smul, zero_smul, ← t.inv_hom_id, ← Category.comp_id t.inv, h0]
    simp
  | succ n =>
    let p : y ⟶ u := t.inv ≫ b.π 0
    let q : u ⟶ y := b.ι 0 ≫ t.hom
    have hqp : q ≫ p = 𝟙 u := by simp [p, q]
    obtain ⟨a, ha : a • 𝟙 y = p ≫ q⟩ := hy.surjective (p ≫ q)
    have hsq : (a * a) • 𝟙 y = a • 𝟙 y := by
      calc (a * a) • 𝟙 y = (a • 𝟙 y) ≫ (a • 𝟙 y) := by
            simp [Linear.comp_smul, smul_smul]
        _ = a • 𝟙 y := by rw [ha, Category.assoc, ← Category.assoc q p q, hqp, Category.id_comp]
    have ha0 : a ≠ 0 := fun h0 => by
      have h : 𝟙 u = 0 :=
        calc 𝟙 u = (q ≫ p) ≫ q ≫ p := by rw [hqp, Category.id_comp]
          _ = q ≫ (p ≫ q) ≫ p := by simp only [Category.assoc]
          _ = 0 := by rw [← ha, h0, zero_smul]; simp
      exact one_ne_zero (hu.injective (by simp [h] : (1 : k) • 𝟙 u = (0 : k) • 𝟙 u))
    have h1 : a = 1 := mul_left_cancel₀ ha0 ((hy.injective hsq).trans (mul_one a).symm)
    exact ⟨⟨p, q, by rw [← ha, h1, one_smul], hqp⟩⟩

variable {K : Type u₁} [Bicategory.{w₁, v₁} K]
  {F₁ F₂ : Pseudofunctor K (FinSemisimpleLinCat.{w, v, u} k)}
  (η : Pseudofunctor.StrongTrans F₁ F₂) {a : K}

/-- A component which is an equivalence is bijective on morphisms. -/
theorem bijective_map_app (h : Bicategory.IsEquivalence (η.app a)) (x x' : F₁.obj a) :
    Function.Bijective ((η.app a).functor.mapLinearMap k (X := x) (Y := x')) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := h
  let E : (F₁.obj a).carrier ≌ (F₂.obj a).carrier :=
    CategoryTheory.Equivalence.mk (η.app a).functor g.functor (cellIso i) (cellIso j)
  exact E.fullyFaithfulFunctor.map_bijective x x'

variable (h : Bicategory.IsEquivalence (η.app a)) {x : F₁.obj a} {y : F₂.obj a}
  (ν : (η.app a).functor.obj x ≅ y)

/-- The identification of the spaces of a closed 1-cell. -/
def transportSpace (f : a ⟶ a) :
    (x ⟶ (F₁.map f).functor.obj x) ≃ₗ[k] (y ⟶ (F₂.map f).functor.obj y) :=
  (LinearEquiv.ofBijective _ (bijective_map_app η h x _)).trans
    (Linear.homCongr k ν ((cellIso (η.naturality f)).app x ≪≫ (F₂.map f).functor.mapIso ν))

/-- The identification is natural in the 2-cell. -/
theorem transportSpace_naturality {f g : a ⟶ a} (c : f ⟶ g) (v : x ⟶ (F₁.map f).functor.obj x) :
    transportSpace η h ν g (v ≫ NatTrans.app (F₁.map₂ c) x) =
      transportSpace η h ν f v ≫ NatTrans.app (F₂.map₂ c) y := by
  have hn : (η.app a).functor.map (NatTrans.app (F₁.map₂ c) x) ≫
      NatTrans.app (η.naturality g).hom x =
      NatTrans.app (η.naturality f).hom x ≫
        NatTrans.app (F₂.map₂ c) ((η.app a).functor.obj x) :=
    congrArg (fun t => NatTrans.app t x) (η.naturality_naturality c)
  have hc : NatTrans.app (F₂.map₂ c) ((η.app a).functor.obj x) ≫ (F₂.map g).functor.map ν.hom =
      (F₂.map f).functor.map ν.hom ≫ NatTrans.app (F₂.map₂ c) y :=
    (NatTrans.naturality (F₂.map₂ c) ν.hom).symm
  change (ν.inv ≫ (η.app a).functor.map (v ≫ NatTrans.app (F₁.map₂ c) x)) ≫
      NatTrans.app (η.naturality g).hom x ≫ (F₂.map g).functor.map ν.hom =
    ((ν.inv ≫ (η.app a).functor.map v) ≫
      NatTrans.app (η.naturality f).hom x ≫ (F₂.map f).functor.map ν.hom) ≫ _
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, hc]

end ReshetikhinTuraev.ExtendedTheory
