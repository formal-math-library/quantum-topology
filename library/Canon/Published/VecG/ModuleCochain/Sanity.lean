import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.Lemmas.Links.VecG.RegularModule
import Canon.Lemmas.TensorCat.VecG.Basic
import Canon.Published.ModuleCategory.Stabilizer
import Canon.Published.VecG.ModuleCochain
import Canon.Published.VecG.SingleTensorIso.Sanity
import Canon.TensorCat.VecG.ConjugateCochain
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# Tests for the 2-cochain of an object of a module category over `Vec_G^ω`

* The cochain `ψ` of a non-zero object satisfies `dψ = ω|_L`, as in the source.
* An object whose endomorphisms are the scalars has a cochain on `L` exactly when its stabilizer
  contains `L`, and its cochains on `L` form one cohomology class.
* The algebra `A(L, ψ)`, as a left module over itself, has the cochain `ψ`, through its right
  multiplications by the elements of `L`.
* In `Vec_G^ω` acting on itself no element of `G` other than `1` fixes a line, so that a line has
  cochains on the trivial subgroup only.
-/

namespace Published.VecG.ModuleCochainTest

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat TensorCat.VecG

universe u v v₁ u₁

section General

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalRightAction (VecG k ω) M]
  {m : M} {L : Subgroup G}

/-- The scalar multiples of an isomorphism onto a non-zero object are different. -/
theorem smul_injective_of_isIso {X : M} (e : X ⟶ m) [IsIso e] (h : 𝟙 m ≠ 0) {x y : k}
    (hxy : x • e = y • e) : x = y := by
  have h' : (x - y) • 𝟙 m = 0 := by
    rw [sub_smul, sub_eq_zero, ← IsIso.inv_hom_id e, ← Linear.comp_smul, ← Linear.comp_smul, hxy]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right h)

/-- When all the endomorphisms of a non-zero object are scalars, two isomorphisms onto it differ by
an invertible scalar. -/
theorem exists_eq_smul {X : M} (e e' : X ⟶ m) [IsIso e] [IsIso e'] (hm : 𝟙 m ≠ 0)
    (h : ∀ g : m ⟶ m, ∃ c : k, g = c • 𝟙 m) : ∃ c : kˣ, e = (c : k) • e' := by
  obtain ⟨c, hc⟩ := h (inv e' ≫ e)
  rw [IsIso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hc
  refine ⟨Units.mk0 c fun h0 => ?_, hc⟩
  rw [h0, zero_smul] at hc
  exact zero_ne_one (smul_injective_of_isIso (k := k) e hm (by rw [hc, smul_zero, smul_zero]))

/-- The cochain `ψ` of a non-zero object satisfies `dψ = ω|_L`. -/
theorem isTwistedCochain_of_isModuleCochain [IsLinearRightAction k (VecG k ω) M]
    {ψ : L → L → kˣ} (hψ : IsModuleCochain ω L ψ m) (hm : 𝟙 m ≠ 0) : IsTwistedCochain ω L ψ := by
  obtain ⟨f, hf⟩ := hψ
  intro a b c
  have cast {x y : G} {d d' : L} (h : d = d') (e : x * y = d) (e' : x * y = d') :
      m ⊴ᵣ (singleTensorIso (k := k) (ω := ω) e).hom ≫ (f d).hom =
        m ⊴ᵣ (singleTensorIso e').hom ≫ (f d').hom := by
    subst h
    rfl
  have h₁ : (αᵣ m (single k ω (a : G) ⊗ single k ω (b : G)) (single k ω (c : G))).hom ≫
      (αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ⊵ᵣ single k ω (c : G) ≫
        ((f a).hom ⊵ᵣ single k ω (b : G)) ⊵ᵣ single k ω (c : G) ≫
          (f b).hom ⊵ᵣ single k ω (c : G) ≫ (f c).hom = ((ψ a b : k) * ψ (a * b) c) •
        (m ⊴ᵣ ((singleTensorIso rfl).hom ▷ single k ω (c : G) ≫ (singleTensorIso rfl).hom) ≫
          (f (a * b * c)).hom) := by
    have h := congrArg (fun F => (αᵣ m (single k ω (a : G) ⊗ single k ω (b : G))
      (single k ω (c : G))).hom ≫ F ⊵ᵣ single k ω (c : G) ≫ (f c).hom) (hf a b)
    simp only [comp_actionHomLeft, IsLinearRightAction.smul_actionHomLeft (k := k),
      Linear.smul_comp, Linear.comp_smul, Category.assoc] at h
    refine h.trans ?_
    rw [← smul_smul, actionHomRight_comp, Category.assoc, actionHomRight_whiskerRight,
      Category.assoc, Category.assoc]
    have h' := hf (a * b) c
    rw [← Iso.eq_inv_comp] at h'
    refine congrArg ((ψ a b : k) • ·) ?_
    erw [h']
    simp
  have h₂ : (αᵣ m (single k ω (a : G) ⊗ single k ω (b : G)) (single k ω (c : G))).hom ≫
      (αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ⊵ᵣ single k ω (c : G) ≫
        ((f a).hom ⊵ᵣ single k ω (b : G)) ⊵ᵣ single k ω (c : G) ≫
          (f b).hom ⊵ᵣ single k ω (c : G) ≫ (f c).hom = ((ψ b c : k) * ψ a (b * c)) •
        (m ⊴ᵣ ((α_ _ _ _).hom ≫ single k ω (a : G) ◁ (singleTensorIso rfl).hom ≫
          (singleTensorIso rfl).hom) ≫ (f (a * (b * c))).hom) := by
    rw [← actionHom_associator_assoc, actionHomRight_comp, actionHomRight_comp,
      ← smul_smul, Category.assoc, Category.assoc, ← Linear.comp_smul, ← Linear.comp_smul]
    congr 1
    have h := congrArg ((f a).hom ⊵ᵣ (single k ω (b : G) ⊗ single k ω (c : G)) ≫ ·) (hf b c)
    have h' := hf a (b * c)
    simp only [actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_smul] at h
    rw [h, Linear.comp_smul, ← actionHomLeft_tensor_assoc, ← action_exchange_assoc,
      whiskerRight_actionHomLeft, Category.assoc, Category.assoc]
    rw [← Iso.eq_inv_comp] at h'
    erw [h']
    simp only [Linear.comp_smul]
    rfl
  rw [SingleTensorIsoSanity.associator_comp_singleTensorIso,
    IsLinearRightAction.actionHomRight_smul, Linear.smul_comp, smul_smul, h₁,
    actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc,
    cast (mul_assoc a b c) rfl (mul_assoc _ _ _)] at h₂
  refine Units.ext ?_
  push_cast
  rw [smul_injective_of_isIso _ hm h₂]
  ring

/-- Let all the endomorphisms of a non-zero object `m` be scalars. Then `m` has a cochain on `L`
exactly when its stabilizer contains `L`. -/
theorem exists_isModuleCochain_iff (hm : 𝟙 m ≠ 0) (h : ∀ g : m ⟶ m, ∃ c : k, g = c • 𝟙 m) :
    (∃ ψ, IsModuleCochain ω L ψ m) ↔ L ≤ ModuleCategory.stabilizer ω m := by
  refine ⟨fun ⟨_, f, _⟩ a ha => ⟨f ⟨a, ha⟩⟩, fun H => ?_⟩
  have e (a : L) : m ⊙ᵣ single k ω (a : G) ≅ m := (H a.2).some
  choose ψ hψ using fun a b : L => exists_eq_smul
    ((αᵣ m (single k ω (a : G)) (single k ω (b : G))).hom ≫
      (e a).hom ⊵ᵣ single k ω (b : G) ≫ (e b).hom)
    (m ⊴ᵣ (singleTensorIso rfl).hom ≫ (e (a * b)).hom) hm h
  exact ⟨ψ, e, hψ⟩

/-- Let all the endomorphisms of a non-zero object be scalars. Then its cochains on `L` form one
cohomology class. -/
theorem isModuleCochain_iff_isCohomologousCochain [IsLinearRightAction k (VecG k ω) M]
    (hm : 𝟙 m ≠ 0) (h : ∀ g : m ⟶ m, ∃ c : k, g = c • 𝟙 m) {ψ ψ' : L → L → kˣ}
    (hψ : IsModuleCochain ω L ψ m) :
    IsModuleCochain ω L ψ' m ↔ IsCohomologousCochain ψ ψ' := by
  obtain ⟨f, hf⟩ := hψ
  constructor
  · rintro ⟨f', hf'⟩
    choose c hc using fun a => exists_eq_smul (f' a).hom (f a).hom hm h
    refine ⟨c, fun a b => Units.ext ?_⟩
    have h' := hf' a b
    rw [hc, hc, hc, IsLinearRightAction.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, hf, smul_smul, smul_smul,
      smul_smul] at h'
    push_cast
    rw [← smul_injective_of_isIso _ hm h']
  · rintro ⟨c, hc⟩
    let e (a : L) : m ⊙ᵣ single k ω (a : G) ≅ m :=
      { hom := (c a : k) • (f a).hom
        inv := ((c a)⁻¹ : k) • (f a).inv
        hom_inv_id := by simp [smul_smul]
        inv_hom_id := by simp [smul_smul] }
    refine ⟨e, fun a b => ?_⟩
    have h' := congrArg Units.val (hc a b)
    push_cast at h'
    simp only [e, IsLinearRightAction.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul, hf,
      smul_smul]
    rw [h']
    ring_nf

/-- In `Vec_G^ω` acting on itself no element of `G` other than `1` fixes `δ_g`, so that `δ_g` has
cochains on the trivial subgroup only. -/
theorem eq_bot_of_isModuleCochain_single {ψ : L → L → kˣ} {g : G}
    (h : IsModuleCochain ω L ψ (single k ω g)) : L = ⊥ := by
  obtain ⟨f, -⟩ := h
  refine (Subgroup.eq_bot_iff_forall L).2 fun a ha => ?_
  obtain ⟨i, hi⟩ := exists_deg_eq_of_iso (f ⟨a, ha⟩) PUnit.unit
  exact mul_eq_left.1 hi

end General

section Twisted

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {L : Subgroup G} [Finite L] {ψ : L → L → kˣ}

/-- The algebra `A(L, ψ)`, as an object of the module category `M(L, ψ)` of its left modules, has
the cochain `ψ`. -/
theorem isModuleCochain_regular (hψ : IsTwistedCochain ω L ψ) :
    IsModuleCochain ω L ψ (RegularModule.regular ω L ψ hψ) :=
  ⟨RegularModule.rightMulIso hψ,
    fun a b => Mod.hom_ext _ _ (RegularModule.rightMul_comp_rightMul hψ a b)⟩

end Twisted

end Published.VecG.ModuleCochainTest
