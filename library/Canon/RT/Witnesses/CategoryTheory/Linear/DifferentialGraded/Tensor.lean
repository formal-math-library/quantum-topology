import Canon.CategoryTheory.Linear.DifferentialGraded.Tensor
import Canon.CategoryTheory.Linear.DifferentialGraded.Tensor.Sanity

open CategoryTheory CategoryTheory.DGCategory TensorProduct

namespace RT.Witnesses.CategoryTheory.Linear.DifferentialGraded.Tensor

section CommAlg

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The grading of `SingleObj R`: concentrated in degree `0`. -/
theorem algDeg (U V : SingleObj R) (n : ℕ) : homDeg U V n = if n = 0 then ⊤ else ⊥ := rfl

variable {R}

/-- Every morphism of `SingleObj R` has degree `0`. -/
theorem algMem0 {U V : SingleObj R} (x : U ⟶ V) : x ∈ homDeg U V 0 := by
  rw [algDeg, if_pos rfl]; exact Submodule.mem_top

/-- Every morphism of `SingleObj R` is a degree-`0` cycle. -/
theorem algCycle {U V : SingleObj R} (x : U ⟶ V) : x ∈ cycles 0 U V :=
  Submodule.mem_inf.2 ⟨algMem0 x, LinearMap.mem_ker.2 rfl⟩

variable (R)

/-- A commutative `ℚ`-algebra `R` with `a ⊗ b = ab`, `α = 1`, `φ = 1`. -/
noncomputable def algConstraints : DGTensorConstraints ℚ (SingleObj R) where
  tensorObj _ _ := SingleObj.star R
  tensorHom := LinearMap.mul' ℚ R
  tensorHom_mem := by
    intro U U' V V' n x hx
    by_cases hn : n = 0
    · subst hn; exact algMem0 _
    · have : x = 0 := by
        have hle : extTensorHomDeg U U' V V' n ≤ ⊥ := by
          unfold extTensorHomDeg
          refine iSup₂_le fun p hp => ?_
          rcases Nat.eq_zero_or_pos p.1 with h1 | h1
          · rw [algDeg R U' V' p.2, if_neg (by omega), Submodule.map₂_bot_right]
          · rw [algDeg R U V p.1, if_neg (by omega), Submodule.map₂_bot_left]
        exact (Submodule.mem_bot ℚ).1 (hle hx)
      subst this; rw [map_zero]; exact Submodule.zero_mem _
  tensorHom_d := by
    intro U U' V V' x
    change _ = (0 : R)
    have hd : ∀ X Y : SingleObj R, d (k := ℚ) X Y = 0 := fun _ _ => rfl
    have : extTensorD U U' V V' x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a a' => simp [extTensorD, hd]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    rw [this, map_zero]
  tensorHom_id _ _ := by
    change LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R)) = (1 : R)
    rw [LinearMap.mul'_apply, one_mul]
  tensorHom_comp := by
    intro U U' V V' W W' x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Preadditive.add_comp]
    | tmul b b' =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', Preadditive.comp_add]
      | tmul a a' =>
        rw [extTensorComp_tmul _ _ (algMem0 b) (algMem0 a')]
        change LinearMap.mul' ℚ R ((-1 : ℚ) ^ (0 * 0) •
            ((@id R a * @id R b) ⊗ₜ[ℚ] (@id R a' * @id R b'))) =
          LinearMap.mul' ℚ R (@id R a ⊗ₜ[ℚ] @id R a') * LinearMap.mul' ℚ R (@id R b ⊗ₜ[ℚ] @id R b')
        simp only [LinearMap.mul'_apply, mul_zero, pow_zero, one_smul]
        ring
  assoc _ _ _ := Iso.refl _
  assoc_mem _ _ _ := algCycle _
  assoc_naturality a b c := by
    change (1 : R) * LinearMap.mul' ℚ R (LinearMap.mul' ℚ R (@id R a ⊗ₜ[ℚ] @id R b) ⊗ₜ[ℚ] @id R c) =
      LinearMap.mul' ℚ R (@id R a ⊗ₜ[ℚ] LinearMap.mul' ℚ R (@id R b ⊗ₜ[ℚ] @id R c)) * 1
    simp only [LinearMap.mul'_apply]
    ring
  comm _ _ := Iso.refl _
  comm_mem _ _ := algCycle _
  comm_naturality := by
    intro U U' V V' x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx', Preadditive.add_comp, Preadditive.comp_add]
    | tmul a b =>
      rw [extTensorSwap_tmul (algMem0 a) (algMem0 b)]
      change (1 : R) * LinearMap.mul' ℚ R (@id R a ⊗ₜ[ℚ] @id R b) =
        LinearMap.mul' ℚ R ((-1 : ℚ) ^ (0 * 0) • (@id R b ⊗ₜ[ℚ] @id R a)) * 1
      simp only [LinearMap.mul'_apply, mul_zero, pow_zero, one_smul]
      ring

/-- The pentagon, hexagon and symmetry for `algConstraints R`. -/
theorem algConstraints_coherence : (algConstraints R).CoherenceAxioms where
  pentagon _ _ _ _ := by
    change LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R)) * 1 *
      LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R)) = (1 : R) * 1
    simp [LinearMap.mul'_apply]
  hexagon _ _ _ := by
    change (1 : R) * 1 * 1 = LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R)) * 1 *
      LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R))
    simp [LinearMap.mul'_apply]
  symmetry _ _ := Category.id_comp _

/-- The unit object `⋆` of `algConstraints R`, with `λ = 1`. -/
noncomputable def algUnit : (algConstraints R).Unit where
  obj := SingleObj.star R
  leftUnitor _ := Iso.refl _
  leftUnitor_mem _ := algCycle _
  leftUnitor_naturality a := by
    change (1 : R) * LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] @id R a) = @id R a * 1
    simp [LinearMap.mul'_apply]
  triangle _ _ := by
    change LinearMap.mul' ℚ R ((1 : R) ⊗ₜ[ℚ] (1 : R)) * 1 =
      LinearMap.mul' ℚ R (((1 : R) * 1) ⊗ₜ[ℚ] (1 : R))
    simp [LinearMap.mul'_apply]

/-- A commutative `ℚ`-algebra concentrated in degree `0` as a d.g.t.c. -/
@[instance_reducible]
noncomputable def algDGTensorCategory : DGTensorCategory ℚ (SingleObj R) where
  toDGTensorConstraints := algConstraints R
  coherence := algConstraints_coherence R
  unit := algUnit R

end CommAlg

/-- `ℚ[X]` (one object, degree `0`, `d = 0`) with `a ⊗ b = ab`, `α = φ = 1`. -/
noncomputable def polyConstraints : DGTensorConstraints ℚ (SingleObj (Polynomial ℚ)) :=
  algConstraints (Polynomial ℚ)

/-- The canonical axioms (pentagon, hexagon, `φ² = 1`) for `ℚ[X]` with `α = φ = 1`. -/
theorem polyCoherence : polyConstraints.CoherenceAxioms :=
  algConstraints_coherence (Polynomial ℚ)

/-- The unit object `⋆` of `ℚ[X]` with `λ = 1` (left unitor and triangle). -/
noncomputable def polyUnit : polyConstraints.Unit :=
  algUnit (Polynomial ℚ)

/-- `ℚ[X]` (one object, degree `0`, `d = 0`) as a d.g.t.c. with `a ⊗ b = ab`, trivial
constraints. -/
@[instance_reducible]
noncomputable def polyDGTensorCategory : DGTensorCategory ℚ (SingleObj (Polynomial ℚ)) :=
  algDGTensorCategory (Polynomial ℚ)

attribute [local instance] polyDGTensorCategory

/-- The unit `ℚ → ℚ[X]` (constants) as a tensor functor, `τ = 1`, `F(1) ≅ 1` the identity. -/
noncomputable def unitPolyTensor :
    DGTensorFunctor ℚ (SingleObj ℚ) (SingleObj (Polynomial ℚ)) where
  toDGFunctor := unitPoly
  tensorIso _ _ := Iso.refl _
  tensorIso_mem _ _ := algCycle _
  tensorIso_naturality a b := by
    change (1 : Polynomial ℚ) * Polynomial.C (LinearMap.mul' ℚ ℚ (@id ℚ a ⊗ₜ[ℚ] @id ℚ b)) =
      LinearMap.mul' ℚ (Polynomial ℚ)
        (Polynomial.C (@id ℚ a) ⊗ₜ[ℚ] Polynomial.C (@id ℚ b)) * 1
    simp only [LinearMap.mul'_apply, Polynomial.C_mul]
    ring
  map_assoc _ _ _ := by
    change (LinearMap.mul' ℚ (Polynomial ℚ) ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ)) * 1) *
        Polynomial.C (1 : ℚ) =
      (1 * LinearMap.mul' ℚ (Polynomial ℚ) ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ))) * 1
    simp [LinearMap.mul'_apply]
  map_comm _ _ := by
    change (1 : Polynomial ℚ) * Polynomial.C (1 : ℚ) = 1 * 1
    simp
  unitIso := Iso.refl _
  unitIso_mem := algCycle _
  map_leftUnitor _ := by
    change Polynomial.C (1 : ℚ) =
      1 * LinearMap.mul' ℚ (Polynomial ℚ) ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ)) * 1
    simp [LinearMap.mul'_apply]

end RT.Witnesses.CategoryTheory.Linear.DifferentialGraded.Tensor

