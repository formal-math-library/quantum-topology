import Canon.Topology.ConfigurationSpace.Basic.Sanity

section

universe u
open Function CategoryTheory Limits MonoidalCategory Operad
open scoped Manifold
namespace ConfigurationSpaceBasicSanity

/-- Topology: the map `Conf_n(ℝ²) → X_n` is a quotient map, so `X_n` bears the quotient topology.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Remark 8.2.6, pdf p. 215.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem isQuotientMap_planeConfigurationSpace_mk (n : ℕ) :
    Topology.IsQuotientMap (PlaneConfigurationSpace.mk (n := n)) :=
  isQuotientMap_quot_mk

/-- Topology: the topology of `X_n` is coinduced by `Conf_n(ℝ²) → X_n` from the subspace topology
of `{(z₁, …, zₙ) | zᵢ ≠ zⱼ} ⊆ (ℝ²)ⁿ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Remark 8.2.6, pdf p. 215.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem planeConfigurationSpace_topology_eq (n : ℕ) :
    (inferInstance : TopologicalSpace (PlaneConfigurationSpace n)) =
      TopologicalSpace.coinduced PlaneConfigurationSpace.mk
        (TopologicalSpace.induced
          (Subtype.val : TopCat.configurationSpace (Fin n) (Fin 2 → ℝ) → (Fin n → Fin 2 → ℝ))
          inferInstance) :=
  rfl

/-- `X_1` is homeomorphic to the plane; this fails for the discrete topology on `X_1` (the
inverse is not continuous) and for the indiscrete one (the forward map is not continuous).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Remark 8.2.6, pdf p. 215.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem nonempty_homeomorph_planeConfigurationSpace_one :
    Nonempty (PlaneConfigurationSpace 1 ≃ₜ (Fin 2 → ℝ)) := by
  let f : PlaneConfigurationSpace 1 → (Fin 2 → ℝ) :=
    Quot.lift (fun c ↦ c.1 0) (by
      rintro c d ⟨σ, h⟩
      show c.1 0 = d.1 0
      rw [h]
      exact congrArg c.1 (Subsingleton.elim _ _))
  let g : (Fin 2 → ℝ) → PlaneConfigurationSpace 1 := fun x ↦
    PlaneConfigurationSpace.mk ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b⟩
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun q ↦ Quot.ind (β := fun q ↦ g (f q) = q)
             (fun c ↦ congrArg (Quot.mk _)
               (Subtype.ext (funext fun k ↦ congrArg c.1 (Subsingleton.elim 0 k)))) q
           right_inv := fun _ ↦ rfl
           continuous_toFun :=
             continuous_quot_lift _ ((continuous_apply 0).comp continuous_subtype_val)
           continuous_invFun :=
             continuous_quot_mk.comp ((continuous_pi fun _ ↦ continuous_id).subtype_mk _) }⟩

/-- Regime: in a closed symmetric monoidal category with colimits (Lurie's §4.5.4, p. 606, takes a
symmetric monoidal model category, whose monoidal structure is closed by the opening of §4.1.7,
p. 485), `σⁿ(f)` is formed with no further hypothesis and is the map on coinvariants
induced by `∧ⁿ(f)`: `Symⁿ(Y; X) → Symⁿ(Y)` after the projection of `□ⁿ(f)`.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem symPowMap_π_source_regime {C : Type u} [Category.{u} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [HasColimits C] (f : Arrow C) (n : ℕ) :
    (Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex f n Arrow.leftFunc) () :
        _ ⟶ Arrow.relSymPow f n) ≫ Arrow.symPowMap f n =
      (Arrow.pushoutProductPow f n).hom ≫
        (Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex f n Arrow.rightFunc) () :
          _ ⟶ Arrow.symPow f n) :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- Regime: in a closed symmetric monoidal category with colimits (Lurie's §4.5.4 regime), each
adjacent transposition `s_k` is formed with no further hypothesis and commutes with `∧ⁿ(f)`, the
`Σ_n`-equivariance on generators.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem pushoutProductPowSwap_comm_source_regime {C : Type u} [Category.{u} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [HasColimits C]
    (f : Arrow C) (n k : ℕ) (h : k + 1 < n) :
    (Arrow.pushoutProductPowSwap f n k h).hom.left ≫ (Arrow.pushoutProductPow f n).hom =
      (Arrow.pushoutProductPow f n).hom ≫ (Arrow.pushoutProductPowSwap f n k h).hom.right :=
  Arrow.w _

/-- Tie to `Σ₂`: for `f = (∅ → Y)` in `Type`, `s₀` on `Y^⊗2` is an involution, `s₀² = 1`.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem pushoutProductPowSwap_emptyTo_two_involutive (Y : Type) :
    Involutive (Arrow.pushoutProductPowSwap (emptyTo Y) 2 0 (by omega)).hom.right :=
  fun _ ↦ rfl

/-- Tie to `Σ₃`: for `f = (∅ → Y)` in `Type`, on `Y^⊗3` both `s₀s₁s₀` and `s₁s₀s₁` send
`(a, b, c)` to `(c, b, a)`, the braid relation of `Σ₃` at this element.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem pushoutProductPowSwap_emptyTo_three_braid (Y : Type) (a b c : Y) :
    (Arrow.pushoutProductPowSwap (emptyTo Y) 3 0 (by omega)).hom.right
        ((Arrow.pushoutProductPowSwap (emptyTo Y) 3 1 (by omega)).hom.right
          ((Arrow.pushoutProductPowSwap (emptyTo Y) 3 0 (by omega)).hom.right
            (a, (b, (c, PUnit.unit))))) = (c, (b, (a, PUnit.unit))) ∧
      (Arrow.pushoutProductPowSwap (emptyTo Y) 3 1 (by omega)).hom.right
        ((Arrow.pushoutProductPowSwap (emptyTo Y) 3 0 (by omega)).hom.right
          ((Arrow.pushoutProductPowSwap (emptyTo Y) 3 1 (by omega)).hom.right
            (a, (b, (c, PUnit.unit))))) = (c, (b, (a, PUnit.unit))) :=
  ⟨rfl, rfl⟩

/-- For `f = (∅ → Y)` in `Type` (closed symmetric monoidal with colimits), two pairs
have the same class in `Sym²(Y)` exactly when they agree up to order: `Sym²(Y)` is the
`Σ₂`-coinvariants `Y²/Σ₂`, neither the tensor power nor a coarser quotient.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem symPow_two_π_eq_iff (Y : Type) (a b c d : Y) :
    (Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) () :
        _ ⟶ Arrow.symPow (emptyTo Y) 2) (tensorPair Y a b) =
      (Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) () :
        _ ⟶ Arrow.symPow (emptyTo Y) 2) (tensorPair Y c d) ↔
      s(a, b) = s(c, d) := by
  let g : (Arrow.pushoutProductPow (emptyTo Y) 2).right → Sym2 Y :=
    fun p : Y × (Y × PUnit) ↦ s(p.1, p.2.1)
  have hc : ∀ k, (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc).fst k ≫
      TypeCat.ofHom g =
        (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc).snd k ≫
          TypeCat.ofHom g := by
    rintro ⟨_ | _, hk⟩
    · refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      obtain ⟨x, y, u⟩ := p
      exact (Sym2.eq_swap : s(x, y) = s(y, x))
    · exact absurd hk (by omega)
  let e : Arrow.symPow (emptyTo Y) 2 ⟶ Sym2 Y :=
    Multicoequalizer.desc (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc)
      (Sym2 Y) (fun _ ↦ TypeCat.ofHom g) hc
  have he (p : (Arrow.pushoutProductPow (emptyTo Y) 2).right) :
      e ((Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc)
        () : _ ⟶ Arrow.symPow (emptyTo Y) 2) p) = g p :=
    ConcreteCategory.congr_hom (Multicoequalizer.π_desc
      (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) (Sym2 Y)
      (fun _ ↦ TypeCat.ofHom g) hc ()) p
  refine ⟨fun h ↦ (he _).symm.trans ((congrArg e h).trans (he _)), fun h ↦ ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact symPow_two_swap Y _ _

end ConfigurationSpaceBasicSanity

end
