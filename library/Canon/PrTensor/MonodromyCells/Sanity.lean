import Canon.PrTensor.MonodromyCells
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrOperad.RepresentationMonodromy

/-!
# Tests for monodromies as cells of `PrOp k`

* A braided module category has its cell; so the modules over a ring, acting on themselves with
  trivial automorphisms, give an example.
* The faces of a monodromy cell are the action and an identity, and its components are the
  `E_{m,a}`; on the representations of `ℚˣ` these are not involutions, so the direction matters.
  One of them is multiplication by `2`.
* The cells determine the monodromy; constant simplices at `M` are the monodromy of no braided
  module category.
-/

namespace PrTensor.MonodromyCellsSanity

universe w

open CategoryTheory CategoryTheory.Prod MonoidalCategory MonoidalRightAction Simplicial Opposite PrOp PrOp.Fam

noncomputable section

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]

/-- A braided module category has its cell. -/
theorem isMonodromyCell_standard [BraidedCategory A.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)) :
    IsMonodromyCell A M E (homotopy (monodromyCell A M hM E)) :=
  ⟨hM, rfl⟩

/-- The cell determines the monodromy. -/
theorem isMonodromyCell_unique [BraidedCategory A.carrier]
    {E E' : TensorCat.BraidedModuleCategory A.carrier M.carrier} {H : (PrOp.{w} k) _⦋2⦌}
    (h : IsMonodromyCell A M E H) (h' : IsMonodromyCell A M E' H) (m : M.carrier) (a : A.carrier) :
    E.aut m a = E'.aut m a := by
  obtain ⟨hM, rfl⟩ := h
  obtain ⟨hM', h'⟩ := h'
  have e := homotopy_injective h'
  exact Iso.ext (congrArg (fun c => (Hom.multiIso c).hom.app ((pairFunctor M A).obj (m, a))) e)

/-- The components of the automorphism of a monodromy cell are the `E_{m,a}`. -/
theorem app_of_isMonodromyCell [BraidedCategory A.carrier]
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {c : actionHom A M hM ⟶ actionHom A M hM} (h : IsMonodromyCell A M E (homotopy c))
    (m : M.carrier) (a : A.carrier) :
    (Hom.multiIso c).hom.app ((pairFunctor M A).obj (m, a)) = (E.aut m a).hom := by
  obtain ⟨hM', h⟩ := h
  obtain rfl := homotopy_injective h
  rfl

/-- The faces of a monodromy cell are the action, the action and an identity. -/
theorem faces_of_isMonodromyCell [BraidedCategory A.carrier]
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {H : (PrOp.{w} k) _⦋2⦌}
    (h : IsMonodromyCell A M E H) :
    ∃ hM, (PrOp.{w} k).δ 2 H = edge (actionHom A M hM) ∧
      (PrOp.{w} k).δ 1 H = edge (actionHom A M hM) ∧
      (PrOp.{w} k).δ 0 H = edge (𝟙 (Fam.single M)) := by
  obtain ⟨hM, rfl⟩ := h
  exact ⟨hM, δ_two_triangle _ _ _, δ_one_triangle _ _ _, δ_zero_triangle _ _ _⟩

/-- A constant simplex at `M` is the monodromy of no braided module category: the action starts
at two categories. -/
theorem not_isMonodromyCell_constant [BraidedCategory A.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) :
    ¬ IsMonodromyCell A M E (homotopy (𝟙 (𝟙 (Fam.single M)))) := by
  rintro ⟨hM, h⟩
  have h₁ := congrArg ((PrOp.{w} k).δ 1) ((δ_two_triangle _ _ _).symm.trans
    ((congrArg ((PrOp.{w} k).δ 2) h).trans (δ_two_triangle _ _ _)))
  rw [δ_one_edge, δ_one_edge] at h₁
  exact absurd (congrArg Sigma.fst (vertex_injective h₁)) (show ¬ (1 : ℕ) = 2 by decide)

/-- The category of modules over a commutative ring. -/
abbrev modules (k : Type w) [CommRing k] : Pr.{w, w, w+1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := isLocallyPresentable_moduleCat k

/-- The modules over a ring, braided over themselves by identities, have a monodromy cell. -/
theorem exists_isMonodromyCell_modules (k : Type w) [CommRing k] :
    ∃ (E : TensorCat.BraidedModuleCategory (modules k).carrier (modules k).carrier)
      (H : (PrOp.{w} k) _⦋2⦌),
      (∀ m a, E.aut m a = Iso.refl _) ∧ IsMonodromyCell (modules k) (modules k) E H := by
  refine ⟨{ aut := fun _ _ => Iso.refl _
            aut_naturality := fun f g => (Category.comp_id _).trans (Category.id_comp _).symm
            aut_action := fun m x y => ?_
            aut_tensor := fun m x y => ?_ }, _, fun _ _ => rfl,
    isMonodromyCell_standard _ (isCocontinuousMultilinear_uncurry₂ _
      (additive_linear_preservesColimits_curriedTensor_flip_obj k)
      (additive_linear_preservesColimits_curriedTensor_obj k))⟩
  all_goals simp [← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The representations of `ℚˣ` with the monodromy of the operator of `2` have a monodromy cell,
and its automorphism differs from its inverse. -/
theorem exists_isMonodromyCell_reps :
    ∃ H, IsMonodromyCell MonodromyModels.reps MonodromyModels.reps MonodromyModels.twisted H ∧
      (MonodromyModels.twisted.aut (𝟙_ _) MonodromyModels.tautological).hom ≠
        (MonodromyModels.twisted.aut (𝟙_ _) MonodromyModels.tautological).inv :=
  ⟨_, isMonodromyCell_standard _ MonodromyModels.act_reps,
    MonodromyModels.twisted_aut_hom_ne_inv⟩

open MonodromyModels TensorProduct in
/-- The monodromy cell of the twisted representations of `ℚˣ` multiplies the tautological
representation beside the unit by `2`: not by `1 / 2`, `4` or `1`. -/
theorem app_of_isMonodromyCell_reps {c : actionHom reps reps act_reps ⟶ actionHom reps reps act_reps}
    (h : IsMonodromyCell reps reps twisted (homotopy c)) :
    ((Hom.multiIso c).hom.app
        ((pairFunctor reps reps).obj (𝟙_ reps.carrier, tautological))).hom.hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ) := by
  rw [app_of_isMonodromyCell _ h]
  have e : twisted.aut (𝟙_ reps.carrier) tautological =
      whiskerLeftIso (𝟙_ reps.carrier) ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app tautological) :=
    Iso.ext_inv (MomentMapModels.twist_regular_aut_unit_inv _ _ _)
  rw [e]
  change (1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ) * 1) = _
  rw [mul_one]

end

end PrTensor.MonodromyCellsSanity
