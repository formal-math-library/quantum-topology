import Canon.RepresentationTheory.GeometricLanglands.WeakAction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace ComplementaryLemmas

variable (k : Type u) [CommRing k] (Γ : Type u) [Group Γ]

/-- Sheaves on an ordinary group `Γ`, as a groupoid with one object: modules over `k` on the point,
and families of modules on `Γ` and on `Γ × Γ`. -/
def groupInverseImages : GroupoidInverseImages (ModuleCat.{u} k) (Discrete Γ ⥤ ModuleCat.{u} k)
    (Discrete (Γ × Γ) ⥤ ModuleCat.{u} k) where
  left := Functor.const _
  right := Functor.const _
  fst := (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun x => ⟨x.1⟩)
  snd := (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun x => ⟨x.2⟩)
  comp := (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun x => ⟨x.1 * x.2⟩)
  leftIso := Iso.refl _
  middleIso := Iso.refl _
  rightIso := Iso.refl _

variable {k Γ}

/-- The multiple of an isomorphism of modules by an invertible scalar. -/
def scalarIso {V W : ModuleCat.{u} k} (c : kˣ) (e : V ≅ W) : V ≅ W where
  hom := (c : k) • e.hom
  inv := ((c⁻¹ : kˣ) : k) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, e.inv_hom_id]

/-- The isomorphisms `k ≅ k ⊗ k` that send `1` to `c(g₁, g₂) · 1 ⊗ 1`, as a multiplicative structure
on the trivial line bundle on `Γ`. -/
def scalarMult (c : Γ → Γ → kˣ) :
    (groupInverseImages k Γ).comp.obj (𝟙_ (Discrete Γ ⥤ ModuleCat.{u} k)) ≅
      (groupInverseImages k Γ).fst.obj (𝟙_ _) ⊗ (groupInverseImages k Γ).snd.obj (𝟙_ _) :=
  Discrete.natIso fun x => scalarIso (c x.as.1 x.as.2) (λ_ (𝟙_ (ModuleCat.{u} k))).symm

/-- For maps `p`, `q`, `r : V ⟶ k ⊗ V`, that `c r`, with `1 ⊗ 1` in place of `1`, is `p` followed by
`q` says the same as this without the factors `k`. -/
theorem scalar_cocycle_iff (c : k) {V : ModuleCat.{u} k} (p q r : V ⟶ 𝟙_ (ModuleCat.{u} k) ⊗ V) :
    r ≫ 𝟙 _ ≫ ((c • (λ_ (𝟙_ (ModuleCat.{u} k))).inv) ⊗ₘ 𝟙 V) ≫ (α_ _ _ _).hom =
        𝟙 V ≫ p ≫ 𝟙 _ ≫ 𝟙_ (ModuleCat.{u} k) ◁ (𝟙 V ≫ q ≫ 𝟙 _) ↔
      c • (r ≫ (λ_ V).hom) = (p ≫ (λ_ V).hom) ≫ q ≫ (λ_ V).hom := by
  have h₁ : (λ_ (𝟙_ (ModuleCat.{u} k))).inv ▷ V ≫ (α_ _ _ _).hom = (λ_ (𝟙_ _ ⊗ V)).inv := by
    monoidal
  rw [tensorHom_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.comp_id, ← cancel_mono (λ_ (𝟙_ (ModuleCat.{u} k) ⊗ V)).hom, ← cancel_mono (λ_ V).hom]
  simp only [Category.assoc, leftUnitor_naturality, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, reassoc_of% h₁, Iso.inv_hom_id_assoc]

/-- The compatibility of a family of isomorphisms `α g : V ≅ k ⊗ V` with the composition of `Γ`
says that `c(g, h) α(gh)` is `α(g)` followed by `α(h)`. -/
theorem scalarMult_cocycle_iff (c : Γ → Γ → kˣ) (V : ModuleCat.{u} k)
    (α : (groupInverseImages k Γ).left.obj V ≅ 𝟙_ _ ⊗ (groupInverseImages k Γ).right.obj V)
    (p : Γ → (V ⟶ V)) (hp : ∀ g, p g = α.hom.app ⟨g⟩ ≫ (λ_ V).hom) :
    ((groupInverseImages k Γ).comp.map α.hom ≫
        (Functor.Monoidal.μIso (groupInverseImages k Γ).comp (𝟙_ _)
          ((groupInverseImages k Γ).right.obj V)).inv ≫
          ((scalarMult c).hom ⊗ₘ (groupInverseImages k Γ).rightIso.hom.app V) ≫ (α_ _ _ _).hom =
      (groupInverseImages k Γ).leftIso.hom.app V ≫ (groupInverseImages k Γ).fst.map α.hom ≫
        (Functor.Monoidal.μIso (groupInverseImages k Γ).fst (𝟙_ _)
          ((groupInverseImages k Γ).right.obj V)).inv ≫
          (groupInverseImages k Γ).fst.obj (𝟙_ _) ◁ ((groupInverseImages k Γ).middleIso.hom.app V ≫
            (groupInverseImages k Γ).snd.map α.hom ≫
              (Functor.Monoidal.μIso (groupInverseImages k Γ).snd (𝟙_ _)
                ((groupInverseImages k Γ).right.obj V)).inv)) ↔
      ∀ g h : Γ, (c g h : k) • p (g * h) = p g ≫ p h := by
  simp only [hp]
  rw [NatTrans.ext_iff, funext_iff]
  have key (g h : Γ) := scalar_cocycle_iff (c g h : k) (α.hom.app ⟨g⟩) (α.hom.app ⟨h⟩)
    (α.hom.app ⟨g * h⟩)
  exact ⟨fun H g h => (key g h).1 (H ⟨(g, h)⟩), fun H => fun ⟨(g, h)⟩ => (key g h).2 (H g h)⟩

/-- For an ordinary group `Γ` and the trivial line bundle, with multiplicative structure `c`, the
twisted equivariant objects are the projective representations with cocycle `c`. For `c = 1` they
are the representations of `Γ`. -/
theorem twistedHeckeEquivariant_group_iff (c : Γ → Γ → kˣ) (V : ModuleCat.{u} k)
    (a : Γ → (V ≅ V)) :
    (∃ (X : TwistedHeckeEquivariant (groupInverseImages k Γ) (𝟙_ _) (scalarMult c))
      (e : X.obj ≅ V), ∀ g, (a g).inv = e.inv ≫ X.iso.hom.app ⟨g⟩ ≫ (λ_ X.obj).hom ≫ e.hom) ↔
      ∀ g h, (a (g * h)).hom = (c g h : k) • ((a h).hom ≫ (a g).hom) := by
  have key (g h : Γ) : (a (g * h)).hom = (c g h : k) • ((a h).hom ≫ (a g).hom) ↔
      (c g h : k) • (a (g * h)).inv = (a g).inv ≫ (a h).inv := by
    rw [eq_comm, eq_comm (a := _ • (a (g * h)).inv), ← cancel_epi (a (g * h)).inv,
      ← cancel_mono ((a g).inv ≫ (a h).inv), Iso.inv_hom_id, Linear.comp_smul, Linear.smul_comp,
      eq_comm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id]
  simp only [key]
  constructor
  · rintro ⟨X, e, he⟩ g h
    let p (g : Γ) : X.obj ⟶ X.obj := X.iso.hom.app ⟨g⟩ ≫ (λ_ X.obj).hom
    have H := (scalarMult_cocycle_iff c X.obj X.iso p fun _ => rfl).1 X.cocycle g h
    have he' (g : Γ) : (a g).inv = e.inv ≫ p g ≫ e.hom := he g
    rw [he', he', he', Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← reassoc_of% H,
      Linear.smul_comp, Linear.comp_smul]
  · intro H
    let α : (groupInverseImages k Γ).left.obj V ≅ 𝟙_ _ ⊗ (groupInverseImages k Γ).right.obj V :=
      Discrete.natIso fun g => (a g.as).symm ≪≫ (λ_ V).symm
    have hα (g : Γ) : (a g).inv = ((a g).inv ≫ (λ_ V).inv) ≫ (λ_ V).hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨⟨V, α, (scalarMult_cocycle_iff c V α (fun g => (a g).inv) hα).2 H⟩, Iso.refl V,
      fun g => (hα g).trans ?_⟩
    exact ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

end ComplementaryLemmas
