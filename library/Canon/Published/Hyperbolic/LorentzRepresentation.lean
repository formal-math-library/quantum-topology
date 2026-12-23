import Canon.Lemmas.Links.Hyperbolic.Hyperboloid

/-!
# Isometries of hyperbolic space and Lorentz transformations

The standard isometry from the upper half-space model of hyperbolic space to the hyperboloid turns
every isometry of the upper half-space into a bijection of the hyperboloid, which is the
restriction of exactly one Lorentz transformation of Minkowski space. So the isometry group of
hyperbolic space is the group of the Lorentz transformations that preserve the upper sheet.

## Main definitions

* `Published.Hyperbolic.lorentzRep n`: the isomorphism from the isometry group of the upper
  half-space of dimension `n + 1` to the positive Lorentz group.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperboloid Matrix

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The standard isometry from the upper half-space to the upper sheet of the hyperboloid, as a
bijection. -/
def hyperboloidEquiv (n : ℕ) : HalfSpaceModel n ≃ upperSheet (n + 1) :=
  Equiv.ofBijective _ (bijective_hyperboloidPoint n)

/-- The bijection of the upper half-space that a Lorentz transformation `A` induces: the map
`φ⁻¹ ∘ A ∘ φ`, where `φ` is the standard isometry from the upper half-space to the hyperboloid. -/
def lorentzPerm (A : lorentzGroup (n + 1)) : HalfSpaceModel n ≃ HalfSpaceModel n :=
  (hyperboloidEquiv n).trans (((GeneralLinearGroup.toLin A.1).toLinearEquiv.toEquiv.subtypeEquiv
    fun X => (A.2.2 X).symm).trans (hyperboloidEquiv n).symm)

/-- On the hyperboloid the bijection of a Lorentz transformation `A` is the map `X ↦ A X`. -/
theorem hyperboloidPoint_lorentzPerm (A : lorentzGroup (n + 1)) (x : HalfSpaceModel n) :
    hyperboloidPoint (lorentzPerm A x) =
      (A.1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) *ᵥ hyperboloidPoint x :=
  congrArg Subtype.val ((hyperboloidEquiv n).apply_symm_apply _)

/-- The bijection of a Lorentz transformation preserves the hyperbolic distance. -/
theorem isometry_lorentzPerm (A : lorentzGroup (n + 1)) : Isometry (lorentzPerm A) :=
  Isometry.of_dist_eq fun x y => Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg <| by
    rw [← neg_inj, ← minkowskiForm_hyperboloidPoint, ← minkowskiForm_hyperboloidPoint,
      hyperboloidPoint_lorentzPerm, hyperboloidPoint_lorentzPerm, A.2.1]

/-- The homomorphism from the positive Lorentz group to the isometry group of the upper half-space
that restricts a Lorentz transformation to the hyperboloid. -/
def lorentzHom (n : ℕ) : lorentzGroup (n + 1) →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) where
  toFun A := ⟨lorentzPerm A, isometry_lorentzPerm A⟩
  map_one' := IsometryEquiv.ext fun x => injective_hyperboloidPoint <| by
    refine (hyperboloidPoint_lorentzPerm 1 x).trans ?_
    rw [OneMemClass.coe_one, Units.val_one, one_mulVec]
    rfl
  map_mul' A B := IsometryEquiv.ext fun x => injective_hyperboloidPoint <| by
    refine (hyperboloidPoint_lorentzPerm (A * B) x).trans ?_
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← hyperboloidPoint_lorentzPerm,
      ← hyperboloidPoint_lorentzPerm]
    rfl

/-- Every isometry of the upper half-space comes from exactly one positive Lorentz
transformation. -/
theorem bijective_lorentzHom (n : ℕ) : Function.Bijective (lorentzHom n) := by
  refine ⟨fun A B hAB => Subtype.ext (Units.ext (eq_of_forall_mulVec_eq fun X hX => ?_)),
    fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_hyperboloidPoint_eq hX
    have h : lorentzPerm A x = lorentzPerm B x := DFunLike.congr_fun hAB x
    rw [← hyperboloidPoint_lorentzPerm, ← hyperboloidPoint_lorentzPerm, h]
  · obtain ⟨A, hA, h⟩ := exists_mem_lorentzGroup
      ((hyperboloidEquiv n).symm.trans (g.toEquiv.trans (hyperboloidEquiv n))) fun X Y => by
        obtain ⟨x, rfl⟩ := (hyperboloidEquiv n).surjective X
        obtain ⟨y, rfl⟩ := (hyperboloidEquiv n).surjective Y
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact (minkowskiForm_hyperboloidPoint _ _).trans
          ((congrArg (fun r => -Real.cosh r) (g.dist_eq x y)).trans
            (minkowskiForm_hyperboloidPoint _ _).symm)
    refine ⟨⟨A, hA⟩, IsometryEquiv.ext fun x => injective_hyperboloidPoint ?_⟩
    refine (hyperboloidPoint_lorentzPerm ⟨A, hA⟩ x).trans ((h (hyperboloidEquiv n x)).trans ?_)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

/-- The isomorphism from the group of the isometries of the upper half-space `Uⁿ⁺¹` to the positive
Lorentz group, the group of the linear maps of Minkowski space `ℝⁿ⁺²` that preserve the Minkowski
form `-X₀Y₀ + X₁Y₁ + ⋯ + Xₙ₊₁Yₙ₊₁` and the upper sheet of the hyperboloid. It sends an isometry
`g` to the linear map `A` with `A (φ x) = φ (g x)` for all points `x` of the upper half-space, where
`φ` is the standard isometry `hyperboloidPoint` from the upper half-space to the hyperboloid.

See more: thurston-gt3m-notes p.26 -/
def lorentzRep (n : ℕ) : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ≃* lorentzGroup (n + 1) :=
  (MulEquiv.ofBijective (lorentzHom n) (bijective_lorentzHom n)).symm

end Published.Hyperbolic

end
