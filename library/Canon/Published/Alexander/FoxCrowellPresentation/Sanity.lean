import Canon.Published.Alexander.FoxCrowellPresentation
import Canon.Published.Alexander.FoxCrowellRelations.Sanity

/-!
# Tests for the Fox–Crowell presentation

The values of the isomorphism, its inverse, its uniqueness and its independence of the word `w`; the
free group of rank two, and the Alexander module of the trefoil knot as the quotient of the Laurent
polynomials by `t² - t + 1`.
-/

namespace Published.Alexander.FoxCrowellPresentationSanity

open LaurentPolynomial

section General

variable {G : Type*} [Group G] {α ι : Type*} [DecidableEq α] [Finite α]
  (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G) (φ : G →* Multiplicative ℤ)
  (hφ : Function.Surjective φ) (w : FreeGroup α)
  (hw : φ (e (PresentedGroup.mk (Set.range r) w)) = Multiplicative.ofAdd 1)

/-- The isomorphism sends the class of `d v` to the class of `v w^(-φ v)`. -/
theorem foxCrowellPresentation_d (v : FreeGroup α) (k : φ.ker)
    (hk : (k : G) = e (PresentedGroup.mk (Set.range r) v) *
      e (PresentedGroup.mk (Set.range r) w) ^
        (-(φ (e (PresentedGroup.mk (Set.range r) v))).toAdd)) :
    foxCrowellPresentation r e φ hφ w hw (Submodule.Quotient.mk (DerivedModule.d r e φ v)) =
      _root_.Alexander.Module.mk φ hφ k :=
  (foxCrowellMap_d r e φ hφ w hw v).trans
    (congrArg (_root_.Alexander.Module.mk φ hφ) (Subtype.ext hk.symm))

/-- **The characteristic property**: when the word `v` stands for an element `k` of the kernel of
`φ`, the isomorphism sends the class of `d v` to the class of `k`. -/
theorem foxCrowellPresentation_of_ker (v : FreeGroup α) (k : φ.ker)
    (hk : e (PresentedGroup.mk (Set.range r) v) = k) :
    foxCrowellPresentation r e φ hφ w hw (Submodule.Quotient.mk (DerivedModule.d r e φ v)) =
      _root_.Alexander.Module.mk φ hφ k := by
  refine foxCrowellPresentation_d r e φ hφ w hw v k ?_
  rw [hk, MonoidHom.mem_ker.1 k.2, toAdd_one, neg_zero, zpow_zero, mul_one]

/-- The inverse isomorphism sends the class of an element `k` of the kernel of `φ` to the class of
`d v` for any word `v` for `k`. -/
theorem foxCrowellPresentation_symm (v : FreeGroup α) (k : φ.ker)
    (hk : e (PresentedGroup.mk (Set.range r) v) = k) :
    (foxCrowellPresentation r e φ hφ w hw).symm (_root_.Alexander.Module.mk φ hφ k) =
      Submodule.Quotient.mk (DerivedModule.d r e φ v) := by
  rw [LinearEquiv.symm_apply_eq, foxCrowellPresentation_of_ker r e φ hφ w hw v k hk]

/-- The characteristic property determines the isomorphism. -/
theorem eq_foxCrowellPresentation
    (f : (DerivedModule r e φ ⧸ Submodule.span ℤ[T;T⁻¹] {DerivedModule.d r e φ w}) ≃ₗ[ℤ[T;T⁻¹]]
      _root_.Alexander.Module φ hφ)
    (hf : ∀ (v : FreeGroup α) (k : φ.ker), e (PresentedGroup.mk (Set.range r) v) = k →
      f (Submodule.Quotient.mk (DerivedModule.d r e φ v)) = _root_.Alexander.Module.mk φ hφ k) :
    f = foxCrowellPresentation r e φ hφ w hw := by
  apply LinearEquiv.symm_bijective.injective
  refine LinearEquiv.toLinearMap_injective (_root_.Alexander.Module.linearMap_ext φ hφ fun k => ?_)
  obtain ⟨g, hg⟩ := e.surjective (k : G)
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ g
  change f.symm _ = (foxCrowellPresentation r e φ hφ w hw).symm _
  rw [foxCrowellPresentation_symm r e φ hφ w hw v k hg, LinearEquiv.symm_apply_eq, hf v k hg]

/-- **Independence of the word**: for two words `w` and `w'` that are sent to `t`, the two
isomorphisms agree on the classes of `d v` for the words `v` that stand for elements of the kernel
of `φ`. -/
theorem foxCrowellPresentation_eq (w' : FreeGroup α)
    (hw' : φ (e (PresentedGroup.mk (Set.range r) w')) = Multiplicative.ofAdd 1) (v : FreeGroup α)
    (hv : φ (e (PresentedGroup.mk (Set.range r) v)) = 1) :
    foxCrowellPresentation r e φ hφ w hw (Submodule.Quotient.mk (DerivedModule.d r e φ v)) =
      foxCrowellPresentation r e φ hφ w' hw' (Submodule.Quotient.mk (DerivedModule.d r e φ v)) := by
  rw [foxCrowellPresentation_of_ker r e φ hφ w hw v ⟨_, hv⟩ rfl,
    foxCrowellPresentation_of_ker r e φ hφ w' hw' v ⟨_, hv⟩ rfl]

end General

/-- **The free group of rank two** on `x ↦ t` and `y ↦ 1`, with `w = x`: the isomorphism sends the
class of `d y` to the class of `y`. -/
theorem foxCrowellPresentation_free (r : Fin 0 → FreeGroup (Fin 2))
    (φ : PresentedGroup (Set.range r) →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (h0 : φ (PresentedGroup.of 0) = Multiplicative.ofAdd 1) (h1 : φ (PresentedGroup.of 1) = 1) :
    foxCrowellPresentation r (MulEquiv.refl _) φ hφ (FreeGroup.of 0) h0
      (Submodule.Quotient.mk (DerivedModule.d r (MulEquiv.refl _) φ (FreeGroup.of 1))) =
        _root_.Alexander.Module.mk φ hφ ⟨PresentedGroup.of 1, h1⟩ :=
  foxCrowellPresentation_of_ker r _ φ hφ _ h0 _ _ rfl

/-- **The trefoil knot**: the Alexander module of its group `⟨x, y | x y x = y x y⟩`, with both
generators being sent to `t`, is the quotient of `ℤ[t, t⁻¹]` by the ideal of `t² - t + 1`, and the
class of `y x⁻¹` is a generator. -/
theorem exists_equiv_trefoil
    (φ : PresentedGroup (Set.range fun _ : Fin 1 => (FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ :
        FreeGroup (Fin 2))) →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (h : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (k : φ.ker)
    (hk : k.1 = PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹) :
    ∃ f : _root_.Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
        ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])},
      f (_root_.Alexander.Module.mk φ hφ k) = 1 := by
  have hz := FoxCrowellRelationsSanity.mk_eq_zero_iff_trefoil φ h
  let g : DerivedModule _ (MulEquiv.refl _) φ →ₗ[ℤ[T;T⁻¹]]
      ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])} :=
    Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ Finsupp.lapply 1) fun c hc => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Finsupp.lapply_apply]
      exact Ideal.mem_span_singleton.2 ((hz c).1 ((Submodule.Quotient.mk_eq_zero _).2 hc)).2
  have hd : ∀ j, DerivedModule.d _ (MulEquiv.refl _) φ (FreeGroup.of j) =
      Submodule.Quotient.mk (Finsupp.single j 1) := fun j => by
    rw [← DerivedModule.mk_wordRow, wordRow_of]
  have hg : Function.Surjective g := fun a => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨Submodule.Quotient.mk (Finsupp.single 1 a), congrArg Submodule.Quotient.mk (by simp)⟩
  have hker : Submodule.span ℤ[T;T⁻¹] {DerivedModule.d _ (MulEquiv.refl _) φ (FreeGroup.of 0)} =
      LinearMap.ker g := by
    refine le_antisymm ?_ fun x hx => ?_
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hd]
      exact congrArg Submodule.Quotient.mk (by simp)
    · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hc := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
      rw [Submodule.mem_span_singleton, hd]
      refine ⟨c 0 + c 1, (sub_eq_zero.1 ?_).symm⟩
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, hz]
      simpa using hc
  have h1 := foxCrowellPresentation_d _ (MulEquiv.refl _) φ hφ (FreeGroup.of 0) (h 0)
    (FreeGroup.of 1) k (by
      rw [hk]
      change _ = PresentedGroup.of 1 * PresentedGroup.of 0 ^ (-(φ (PresentedGroup.of 1)).toAdd)
      rw [h, toAdd_ofAdd, zpow_neg_one])
  refine ⟨(foxCrowellPresentation _ (MulEquiv.refl _) φ hφ (FreeGroup.of 0) (h 0)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)), ?_⟩
  rw [← h1, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (congrArg g (hd 1)).trans (congrArg Submodule.Quotient.mk Finsupp.single_eq_same)

end Published.Alexander.FoxCrowellPresentationSanity
