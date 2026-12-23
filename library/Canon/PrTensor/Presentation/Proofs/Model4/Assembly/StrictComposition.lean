import Canon.PrTensor.Centered

/-!
# Composition of centered bimodule functors is strictly associative

A functor that commutes with an action does so in a unique way with given comparisons, so two
bimodule functors with the same underlying functor and the same comparisons are equal. Composites
of three centered bimodule functors agree, and their associator is the identity.

## Main results

* `PrTensor.CenteredBimod.comp_comp`: composition is strictly associative.
* `PrTensor.CenteredBimod.associator_inv_eq`: the associator is the identity.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Bicategory TensorCat

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {M N : Type*} [Category* M] [Category* N] {F : M ⥤ N}

/-- A functor commutes with a left action in at most one way with given comparisons. -/
theorem leftLinear_ext [MonoidalLeftAction C M] [MonoidalLeftAction C N] {a b : F.LeftLinear C}
    (h : ∀ (c : C) (m : M), a.δₗ c m = b.δₗ c m) : a = b := by
  have h' : ∀ (c : C) (m : M), a.μₗ c m = b.μₗ c m := fun c m ↦ by
    have e₁ := a.μₗ_comp_δₗ c m
    have e₂ := b.δₗ_comp_μₗ c m
    calc a.μₗ c m = a.μₗ c m ≫ b.δₗ c m ≫ b.μₗ c m := by
          rw [e₂]; exact (Category.comp_id _).symm
      _ = (a.μₗ c m ≫ a.δₗ c m) ≫ b.μₗ c m := by rw [h, Category.assoc]
      _ = b.μₗ c m := by rw [e₁]; exact Category.id_comp _
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := a
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := b
  obtain rfl : μ = μ' := funext fun c ↦ funext (h' c)
  obtain rfl : δ = δ' := funext fun c ↦ funext (h c)
  rfl

/-- A functor commutes with a right action in at most one way with given comparisons. -/
theorem rightLinear_ext [MonoidalRightAction D M] [MonoidalRightAction D N]
    {a b : F.RightLinear D} (h : ∀ (m : M) (d : D), a.δᵣ m d = b.δᵣ m d) : a = b := by
  have h' : ∀ (m : M) (d : D), a.μᵣ m d = b.μᵣ m d := fun m d ↦ by
    have e₁ := a.μᵣ_comp_δᵣ m d
    have e₂ := b.δᵣ_comp_μᵣ m d
    calc a.μᵣ m d = a.μᵣ m d ≫ b.δᵣ m d ≫ b.μᵣ m d := by
          rw [e₂]; exact (Category.comp_id _).symm
      _ = (a.μᵣ m d ≫ a.δᵣ m d) ≫ b.μᵣ m d := by rw [h, Category.assoc]
      _ = b.μᵣ m d := by rw [e₁]; exact Category.id_comp _
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := a
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := b
  obtain rfl : μ = μ' := funext fun m ↦ funext (h' m)
  obtain rfl : δ = δ' := funext fun m ↦ funext (h m)
  rfl

end CategoryTheory.Functor

namespace TensorCat.BimoduleFunctor

variable {k : Type w} [Field k] {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] {M N P Q : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction D Q] [BimoduleCategory C D Q]

/-- Bimodule functors with equal underlying functors and equal lineators are equal. -/
theorem ext_of_heq {F G : BimoduleFunctor k C D M N} (h : F.toFunctor = G.toFunctor)
    (hl : HEq F.leftLinear G.leftLinear) (hr : HEq F.rightLinear G.rightLinear) : F = G := by
  obtain @⟨F, _, _, _, _⟩ := F
  obtain @⟨G, _, _, _, _⟩ := G
  obtain rfl : F = G := h
  cases eq_of_heq hl
  cases eq_of_heq hr
  rfl

/-- Composition of bimodule functors is strictly associative. -/
theorem comp_comp (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P)
    (H : BimoduleFunctor k C D P Q) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext_of_heq rfl
    (heq_of_eq (Functor.leftLinear_ext fun _ _ ↦
      (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)))
    (heq_of_eq (Functor.rightLinear_ext fun _ _ ↦
      (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)))

end TensorCat.BimoduleFunctor

namespace PrTensor.CenteredBimod

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {M N L R : CenteredBimod C D}

/-- Composition of centered bimodule functors is strictly associative. -/
theorem comp_comp (F : M ⟶ N) (G : N ⟶ L) (H : L ⟶ R) : (F ≫ G) ≫ H = F ≫ G ≫ H := by
  have key : ∀ {K K' : M ⟶ R}, K.toHom.toBimoduleFunctor = K'.toHom.toBimoduleFunctor → K = K' := by
    rintro ⟨⟨K, _⟩, _⟩ ⟨⟨K', _⟩, _⟩ h
    obtain rfl : K = K' := h
    rfl
  exact key (BimoduleFunctor.comp_comp _ _ _)

/-- The associator of centered bimodule functors is the identity. -/
theorem associator_inv_eq (F : M ⟶ N) (G : N ⟶ L) (H : L ⟶ R) :
    (α_ F G H).inv = eqToHom (comp_comp F G H).symm := by
  have key : ∀ {K K' : M ⟶ R} (e : K = K') (m : M.carrier),
      (eqToHom e : K ⟶ K').1.app m = eqToHom (by rw [e]) := by
    rintro K _ rfl m
    rfl
  apply BimoduleFunctor.hom_ext
  ext m
  exact (key (comp_comp F G H).symm m).symm

end PrTensor.CenteredBimod
