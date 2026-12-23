/-
Tests for the category of relative cobordisms.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.FiniteTypeFoundations.Cobordism.TensorClass.Sanity
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingCylinders
import Canon.StatementNotions.RelativeCobordismCat

/-!
# Tests for the category of relative cobordisms

The second arrow of a composite lies on top of the first, the mapping cylinders are automorphisms
which need not commute, and there are arrows between different genera.  The tensor product puts the
first factor on the left.
-/

noncomputable section

open CategoryTheory MonoidalCategory FiniteTypeFoundations

namespace StatementNotions.RelativeCobordismCatSanity

open RelativeCobordismCat

/-! ### Objects -/

/-- **Every object is the surface of exactly one genus.** -/
theorem existsUnique_of (X : RelativeCobordismCat) : ∃! g, of g = X :=
  ⟨X, rfl, fun _ h => h⟩

/-! ### Composition -/

/-- A morphism from genus `s` to genus `t` is a class of cobordisms with `F_s` at the bottom. -/
theorem hom_eq (s t : ℕ) : (of s ⟶ of t) = CobordismClass t s :=
  rfl

/-- **The second morphism lies on top of the first**, and the identity is the product. -/
theorem comp_mk {s t u : ℕ} {M : Cobordism t s} {N : Cobordism u t} {P : Cobordism u s}
    (h : Cobordism.IsComposite N M P) :
    CategoryStruct.comp (X := of s) (Y := of t) (Z := of u) (CobordismClass.mk M)
        (CobordismClass.mk N) = CobordismClass.mk P ∧
      𝟙 (of s) = CobordismClass.mk (Cobordism.identity s) :=
  ⟨CobordismClass.comp_mk h, rfl⟩

/-- **The category is the opposite of `Cob`**, whose arrows are read from the top to the bottom, and
genera correspond. -/
theorem exists_equivalence_cob_op :
    ∃ e : RelativeCobordismCat ≌ Cobᵒᵖ, ∀ g, e.functor.obj (of g) = .op (Cob.of g) :=
  ⟨{ functor :=
      { obj := fun g => .op (Cob.of g)
        map := fun f => Quiver.Hom.op f }
     inverse :=
      { obj := fun g => of (CobObj.genus g.unop)
        map := fun f => f.unop }
     unitIso := Iso.refl _
     counitIso := Iso.refl _
     functor_unitIso_comp := fun g => Category.comp_id (𝟙 (Opposite.op (Cob.of g))) },
    fun _ => rfl⟩

/-! ### Mapping cylinders -/

/-- **Mapping cylinders compose**: the upper one is that of `ψ`, which is applied first. -/
theorem comp_cylinders {g : ℕ} {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (hψ : FixesRim ψ) :
    CategoryStruct.comp (X := of g) (Y := of g) (Z := of g)
        (CobordismClass.mk (Cobordism.mappingCylinder φ hφ))
        (CobordismClass.mk (Cobordism.mappingCylinder ψ hψ)) =
      CobordismClass.mk (Cobordism.mappingCylinder (ψ.trans φ) (hψ.trans hφ)) :=
  CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hψ hφ)

/-- **Mapping cylinders are automorphisms.** -/
theorem isIso_cylinder {g : ℕ} {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ) :
    IsIso (X := of g) (Y := of g) (CobordismClass.mk (Cobordism.mappingCylinder φ hφ)) := by
  refine ⟨CobordismClass.mk (Cobordism.mappingCylinder φ.symm hφ.symm), ?_, ?_⟩
  · refine (comp_cylinders hφ hφ.symm).trans ?_
    simp only [Homeomorph.symm_trans_self]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl
  · refine (comp_cylinders hφ.symm hφ).trans ?_
    simp only [Homeomorph.self_trans_symm]
    exact Quot.sound Cobordism.equivalent_mappingCylinder_refl

/-- **Composition is not commutative.** -/
theorem exists_comp_ne : ∃ a b : of 1 ⟶ of 1, a ≫ b ≠ b ≫ a := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := exists_cylinders_not_commute
  exact ⟨CobordismClass.mk (Cobordism.mappingCylinder φ hφ),
    CobordismClass.mk (Cobordism.mappingCylinder ψ hψ), fun e => h (Cobordism.equivalent_of_mk_eq
      (((comp_cylinders hψ hφ).symm.trans e.symm).trans (comp_cylinders hφ hψ)))⟩

/-! ### Arrows of other kinds -/

/-- Some endomorphism of genus zero, a closed 3-manifold without a cube, is not the identity. -/
theorem exists_ne_id : ∃ a : of 0 ⟶ of 0, a ≠ 𝟙 (of 0) := by
  obtain ⟨M, N, -, -, hM, -, h⟩ := exists_discCylinder_surgery
  exact ⟨CobordismClass.mk N, fun e => h (e.trans hM.symm)⟩

/-- **The handlebody of genus `g` is an arrow from genus zero.** -/
theorem exists_handlebody (g : ℕ) :
    ∃ (a : of 0 ⟶ of g) (M : Cobordism g 0),
      CobordismClass.mk M = a ∧ Nonempty (M.carrier ≃ₜ standardHandlebody g) := by
  obtain ⟨M, e, -⟩ := exists_capCobordism g
  exact ⟨CobordismClass.mk M, M, rfl, ⟨e⟩⟩

/-! ### The tensor product -/

/-- Genera add, genus zero is the unit, and **the product is strict**: associators and unitors are
the identities of equal objects. -/
theorem tensor_strict (r s t : ℕ) :
    of s ⊗ of t = of (s + t) ∧ 𝟙_ RelativeCobordismCat = of 0 ∧
      (∃ h : (of r ⊗ of s) ⊗ of t = of r ⊗ of s ⊗ of t, α_ (of r) (of s) (of t) = eqToIso h) ∧
      (∃ h : 𝟙_ RelativeCobordismCat ⊗ of s = of s, λ_ (of s) = eqToIso h) ∧
      ∃ h : of s ⊗ 𝟙_ RelativeCobordismCat = of s, ρ_ (of s) = eqToIso h :=
  ⟨rfl, rfl, ⟨_, associator_eq _ _ _⟩, ⟨_, leftUnitor_eq _⟩, ⟨_, rightUnitor_eq _⟩⟩

/-- **The tensor product is the boundary connected sum**, the first factor on the left. -/
theorem tensor_mk {s t u v : ℕ} {M : Cobordism t s} {N : Cobordism v u}
    {P : Cobordism (t + v) (s + u)} (h : Cobordism.IsTensor M N P) :
    tensorHom (X₁ := of s) (Y₁ := of t) (X₂ := of u) (Y₂ := of v) (CobordismClass.mk M)
      (CobordismClass.mk N) = CobordismClass.mk P :=
  CobordismClass.tensor_mk h

/-- **The twist of a handle beside the identity** is the twist of the left one of two handles. -/
theorem twist_tensor_id {N : Cobordism 1 1} {Q : Cobordism 2 2} (hN : IsTwistCylinder 0 N)
    (hQ : IsTwistCylinder 0 Q) :
    tensorHom (X₁ := of 1) (Y₁ := of 1) (X₂ := of 1) (Y₂ := of 1) (CobordismClass.mk N)
      (𝟙 (of 1)) = CobordismClass.mk Q :=
  TensorClassSanity.twist_tensor_identity hN hQ

/-- The order of the factors matters. -/
theorem exists_tensor_ne :
    ∃ (a : of 0 ⟶ of 1) (b : of 1 ⟶ of 1),
      (b ⊗ₘ a : of (1 + 0) ⟶ of (1 + 1)) ≠ (a ⊗ₘ b : of (0 + 1) ⟶ of (1 + 1)) :=
  TensorClassSanity.tensor_order

end StatementNotions.RelativeCobordismCatSanity

end
