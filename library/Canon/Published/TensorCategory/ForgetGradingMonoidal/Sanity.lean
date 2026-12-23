import Canon.Lemmas.TensorCat.VecG.SmallCocycles
import Canon.Published.TensorCategory.ForgetGradingMonoidal

/-!
# Tests for the forgetful functor from graded vector spaces as a fibre functor

For `ω = 1` the tensorator `F X ⊗ F Y ≅ F (X ⊗ Y)` takes the tensor of two basis vectors to their
pair. In general `F` has a monoidal structure only if `ω` is a coboundary; the group with two
elements and its non-trivial 3-cocycle give a forgetful functor with no monoidal structure.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory.ForgetGradingMonoidalSanity

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

open Functor.LaxMonoidal

/-- For `ω = 1` the unit isomorphism sends `1` to the basis vector of the unit object. -/
theorem ε_one (h : ω = 1) :
    letI := forgetGradingMonoidal h
    (ε (forgetGrading k ω)).hom.hom (1 : k) = (fun _ => 1 : PUnit.{1} → k) := rfl

/-- For `ω = 1` the tensorator sends the tensor of two basis vectors to their pair. -/
theorem μ_single (h : ω = 1) (X Y : VecG k ω) (i : X.ι) (j : Y.ι) :
    letI := forgetGradingMonoidal h
    (μ (forgetGrading k ω) X Y).hom.hom
      ((Pi.single i 1 : X.ι → k) ⊗ₜ[k] (Pi.single j 1 : Y.ι → k)) =
        (Pi.single (i, j) 1 : X.ι × Y.ι → k) := by
  funext p
  refine (tensorCoordinates_tmul k _ _ p).trans ?_
  obtain ⟨i', j'⟩ := p
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

/-- The morphism `δ_g ⊗ δ_h ⟶ δ_{g h}` that sends the basis vector to the basis vector. -/
def lineMul (g h : G) : VecG.single k ω g ⊗ VecG.single k ω h ⟶ VecG.single k ω (g * h) :=
  VecG.mono (Equiv.punitProd PUnit) (fun _ => rfl) fun _ => 1

theorem mat_lineMul (g h : G) (p : PUnit × PUnit) (q : PUnit) :
    VecG.mat (lineMul (k := k) (ω := ω) g h) p q = 1 :=
  (VecG.mat_mono_apply _ _ _ _ _).trans (if_pos (Subsingleton.elim _ _))

theorem vecMul_lineMul (g h : G) :
    Matrix.vecMul (fun _ => 1) (VecG.mat (lineMul (k := k) (ω := ω) g h)) = fun _ => 1 :=
  funext fun j => (vecMul_mono _ _ _ _ j).trans (mul_one _)

/-- The tensorator of a monoidal structure on the forgetful functor, as a linear map of spaces of
coordinate vectors. -/
def tensorator (F : (forgetGrading k ω).Monoidal) (X Y : VecG k ω) :
    (X.ι → k) ⊗[k] (Y.ι → k) →ₗ[k] (X.ι × Y.ι → k) :=
  (μ (forgetGrading k ω) X Y).hom.hom

/-- The scalar by which the tensorator acts on `δ_g ⊗ δ_h`. -/
def cochain (F : (forgetGrading k ω).Monoidal) (g h : G) : k :=
  tensorator F (VecG.single k ω g) (VecG.single k ω h) ((fun _ => 1) ⊗ₜ fun _ => 1) (⟨⟩, ⟨⟩)

theorem tensorator_single (F : (forgetGrading k ω).Monoidal) (g h : G) :
    tensorator F (VecG.single k ω g) (VecG.single k ω h) ((fun _ => 1) ⊗ₜ fun _ => 1) =
      cochain F g h • fun _ => 1 :=
  funext fun _ => (mul_one _).symm

/-- The tensorator acts on `(δ_g ⊗ δ_h) ⊗ δ_m` by the scalar of `δ_{g h} ⊗ δ_m`. -/
theorem tensorator_left (F : (forgetGrading k ω).Monoidal) (g h m : G) :
    tensorator F (VecG.single k ω g ⊗ VecG.single k ω h) (VecG.single k ω m)
      ((fun _ => 1) ⊗ₜ fun _ => 1) ((⟨⟩, ⟨⟩), ⟨⟩) = cochain F (g * h) m := by
  have h1 := congrFun (congrArg (fun φ => φ.hom.hom
    ((fun _ => 1 : PUnit × PUnit → k) ⊗ₜ[k] (fun _ => 1 : PUnit → k)))
    (μ_natural_left (forgetGrading k ω) (lineMul g h) (VecG.single k ω m))) (⟨⟩, ⟨⟩)
  change tensorator F (VecG.single k ω (g * h)) (VecG.single k ω m)
      (Matrix.vecMul (fun _ => 1) (VecG.mat (lineMul (k := k) (ω := ω) g h)) ⊗ₜ fun _ => 1)
        (⟨⟩, ⟨⟩) =
    ∑ p : (PUnit × PUnit) × PUnit,
      tensorator F (VecG.single k ω g ⊗ VecG.single k ω h) (VecG.single k ω m)
        ((fun _ => 1) ⊗ₜ fun _ => 1) p *
          VecG.mat (lineMul g h ▷ VecG.single k ω m) p (⟨⟩, ⟨⟩) at h1
  rw [vecMul_lineMul,
    Fintype.sum_eq_single ((⟨⟩, ⟨⟩), ⟨⟩) fun p hp => absurd (Subsingleton.elim p _) hp,
    VecG.mat_whiskerRight, if_pos rfl, mat_lineMul, mul_one] at h1
  exact h1.symm

/-- The tensorator acts on `δ_g ⊗ (δ_h ⊗ δ_m)` by the scalar of `δ_g ⊗ δ_{h m}`. -/
theorem tensorator_right (F : (forgetGrading k ω).Monoidal) (g h m : G) :
    tensorator F (VecG.single k ω g) (VecG.single k ω h ⊗ VecG.single k ω m)
      ((fun _ => 1) ⊗ₜ fun _ => 1) (⟨⟩, (⟨⟩, ⟨⟩)) = cochain F g (h * m) := by
  have h1 := congrFun (congrArg (fun φ => φ.hom.hom
    ((fun _ => 1 : PUnit → k) ⊗ₜ[k] (fun _ => 1 : PUnit × PUnit → k)))
    (μ_natural_right (forgetGrading k ω) (VecG.single k ω g) (lineMul h m))) (⟨⟩, ⟨⟩)
  change tensorator F (VecG.single k ω g) (VecG.single k ω (h * m))
      ((fun _ => 1) ⊗ₜ Matrix.vecMul (fun _ => 1) (VecG.mat (lineMul (k := k) (ω := ω) h m)))
        (⟨⟩, ⟨⟩) =
    ∑ p : PUnit × PUnit × PUnit,
      tensorator F (VecG.single k ω g) (VecG.single k ω h ⊗ VecG.single k ω m)
        ((fun _ => 1) ⊗ₜ fun _ => 1) p *
          VecG.mat (VecG.single k ω g ◁ lineMul h m) p (⟨⟩, ⟨⟩) at h1
  rw [vecMul_lineMul,
    Fintype.sum_eq_single (⟨⟩, (⟨⟩, ⟨⟩)) fun p hp => absurd (Subsingleton.elim p _) hp,
    VecG.mat_whiskerLeft, if_pos rfl, mat_lineMul, mul_one] at h1
  exact h1.symm

/-- The associativity of a monoidal structure on the lines: the scalars of the tensorator trivialise
the 3-cocycle. -/
theorem cochain_mul (F : (forgetGrading k ω).Monoidal) (g h m : G) :
    cochain F g h * cochain F (g * h) m * ω.1 g h m = cochain F h m * cochain F g (h * m) := by
  have h1 := congrFun (congrArg (fun φ => φ.hom.hom
    (((fun _ => 1 : PUnit → k) ⊗ₜ[k] (fun _ => 1 : PUnit → k)) ⊗ₜ[k] (fun _ => 1 : PUnit → k)))
    (associativity (forgetGrading k ω) (VecG.single k ω g) (VecG.single k ω h)
      (VecG.single k ω m))) (⟨⟩, (⟨⟩, ⟨⟩))
  change ∑ p : (PUnit × PUnit) × PUnit,
      tensorator F (VecG.single k ω g ⊗ VecG.single k ω h) (VecG.single k ω m)
        (tensorator F (VecG.single k ω g) (VecG.single k ω h) ((fun _ => 1) ⊗ₜ fun _ => 1) ⊗ₜ
          fun _ => 1) p *
        VecG.mat (α_ (VecG.single k ω g) (VecG.single k ω h) (VecG.single k ω m)).hom p
          (⟨⟩, (⟨⟩, ⟨⟩)) =
      tensorator F (VecG.single k ω g) (VecG.single k ω h ⊗ VecG.single k ω m)
        ((fun _ => 1) ⊗ₜ tensorator F (VecG.single k ω h) (VecG.single k ω m)
          ((fun _ => 1) ⊗ₜ fun _ => 1)) (⟨⟩, (⟨⟩, ⟨⟩)) at h1
  rw [tensorator_single, tensorator_single, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_smul, map_smul,
    Fintype.sum_eq_single ((⟨⟩, ⟨⟩), ⟨⟩) fun p hp => absurd (Subsingleton.elim p _) hp,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, VecG.mat_associator_hom,
    if_pos rfl] at h1
  rw [← tensorator_left, ← tensorator_right]
  exact h1

theorem isUnit_cochain (F : (forgetGrading k ω).Monoidal) (g h : G) : IsUnit (cochain F g h) := by
  have h1 := congrFun (congrArg (fun φ => φ.hom.hom (fun _ => 1 : PUnit × PUnit → k))
    (Functor.Monoidal.δ_μ (forgetGrading k ω) (VecG.single k ω g) (VecG.single k ω h))) (⟨⟩, ⟨⟩)
  obtain ⟨t, ht⟩ : ∃ t : (PUnit → k) ⊗[k] (PUnit → k),
      tensorator F (VecG.single k ω g) (VecG.single k ω h) t (⟨⟩, ⟨⟩) = 1 := ⟨_, h1⟩
  have h2 : t = tensorCoordinates k PUnit PUnit t (⟨⟩, ⟨⟩) • (fun _ => 1) ⊗ₜ fun _ => 1 := by
    refine (tensorCoordinates k PUnit PUnit).injective (funext fun p => ?_)
    rw [map_smul, Pi.smul_apply, tensorCoordinates_tmul, smul_eq_mul, mul_one, mul_one]
  rw [h2, map_smul] at ht
  exact IsUnit.of_mul_eq_one_right _ ht

/-- The forgetful functor has a monoidal structure only if `ω` is a coboundary. -/
theorem exists_coboundary (F : (forgetGrading k ω).Monoidal) : ∃ ψ : G → G → kˣ, ∀ g h m,
    ψ g h * ψ (g * h) m * ω.1 g h m = ψ h m * ψ g (h * m) :=
  ⟨fun g h => (isUnit_cochain F g h).unit, fun g h m => Units.ext (cochain_mul F g h m)⟩

/-- For the group with two elements and the 3-cocycle that is `-1` at the triple of its generator,
over the rational numbers, the forgetful functor has no monoidal structure: it is a quasi-fibre
functor but not a fibre functor. -/
theorem isEmpty_monoidal_sign₂ :
    IsEmpty (forgetGrading ℚ VecG.SmallCocycles.sign₂).Monoidal := by
  refine ⟨fun F => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_coboundary F
  have h1 := hψ VecG.SmallCocycles.gen₂ 1 VecG.SmallCocycles.gen₂
  have h2 := hψ VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂
  have h3 : VecG.SmallCocycles.gen₂ * VecG.SmallCocycles.gen₂ = 1 := by decide
  have h4 : VecG.SmallCocycles.sign₂.1 VecG.SmallCocycles.gen₂ 1 VecG.SmallCocycles.gen₂ = 1 := by
    decide
  have h5 : VecG.SmallCocycles.sign₂.1 VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂
    VecG.SmallCocycles.gen₂ = -1 := by decide
  rw [h4, mul_one, one_mul, mul_one] at h1
  rw [h3, h5, mul_assoc] at h2
  have h6 := mul_right_cancel h1
  have h7 := mul_left_cancel h2
  rw [h6] at h7
  exact absurd (mul_left_cancel (h7.trans (mul_one _).symm)) (by decide)

end Published.TensorCategory.ForgetGradingMonoidalSanity

end
