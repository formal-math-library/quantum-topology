import Canon.AlgebraicGeometry.AffineGrassmannian.Singularities
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.FinitePresentation

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Singularities

variable (k : Type u) [Field k]

/-- The coordinate ring `k[t², t³] ⊆ k[t]` of the cuspidal cubic `y² = x³`. -/
noncomputable def cuspRing : Subalgebra k k[X] := Algebra.adjoin k {X ^ 2, X ^ 3}

theorem X_sq_mem_cuspRing : (X ^ 2 : k[X]) ∈ cuspRing k :=
  Algebra.subset_adjoin (by simp)

/-- `t` generates `k[t]` over `k[t², t³]`. -/
theorem adjoin_X_cuspRing : Algebra.adjoin (cuspRing k) {(X : k[X])} = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have : Algebra.adjoin k {(X : k[X])} ≤
      (Algebra.adjoin (cuspRing k) {(X : k[X])}).restrictScalars k :=
    Algebra.adjoin_le (by simp)
  exact this (by rw [Polynomial.adjoin_X]; trivial)

/-- `t` is integral over `k[t², t³]`: it is a root of `T² - t²`. -/
theorem isIntegral_X_cuspRing : IsIntegral (cuspRing k) (X : k[X]) :=
  ⟨X ^ 2 - C ⟨X ^ 2, X_sq_mem_cuspRing k⟩, monic_X_pow_sub_C _ two_ne_zero, by simp⟩

instance : Module.Finite (cuspRing k) k[X] :=
  ⟨by rw [← Algebra.top_toSubmodule, ← adjoin_X_cuspRing]
      exact (isIntegral_X_cuspRing k).fg_adjoin_singleton⟩

instance : Algebra.Smooth k k[X] where

/-- The normalisation `𝔸¹ → C` of the cusp. -/
noncomputable def cuspNormalisation :
    Spec (.of k[X]) ⟶ Spec (.of (cuspRing k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (cuspRing k) k[X]))

/-- The structure map of the cusp. -/
noncomputable def cuspStructure : Spec (.of (cuspRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (cuspRing k)))

instance : IsProper (cuspNormalisation k) := by
  have : IsFinite (cuspNormalisation k) := by
    rw [cuspNormalisation, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

theorem smooth_cuspNormalisation_comp : Smooth (cuspNormalisation k ≫ cuspStructure k) := by
  rw [cuspNormalisation, cuspStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- On an affine integral scheme, `R → O_p → K` is the structure map `R → K = Frac R`. -/
theorem algebraMap_stalk_toStalk (R : CommRingCat.{u}) [IsDomain R] (p : Spec R) (r : R) :
    algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField (StructureSheaf.toStalk R p r) =
      algebraMap R (Spec R).functionField r := by
  rw [RingHom.algebraMap_toAlgebra]
  exact congr(($(StructureSheaf.toStalk_stalkSpecializes (R := R)
    ((genericPoint_spec (Spec R)).specializes trivial))).hom r)

/-- `k(t)` as a `k[t]`-algebra. -/
noncomputable instance lineFunctionFieldAlgebra : Algebra k[X] (Spec (.of k[X])).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of k[X])

instance : IsFractionRing k[X] (Spec (.of k[X])).functionField :=
  functionField_isFractionRing_of_affine (.of k[X])

/-- `k(C)` as a `k[t², t³]`-algebra. -/
noncomputable instance cuspFunctionFieldAlgebra :
    Algebra (cuspRing k) (Spec (.of (cuspRing k))).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of (cuspRing k))

instance : IsFractionRing (cuspRing k) (Spec (.of (cuspRing k))).functionField :=
  functionField_isFractionRing_of_affine (.of (cuspRing k))

/-- The structure map from the cusp: `k[t², t³] → k[t] → k(t)`. -/
noncomputable def cuspToFunctionField : cuspRing k →+* (Spec (.of k[X])).functionField :=
  (algebraMap k[X] (Spec (.of k[X])).functionField).comp (algebraMap (cuspRing k) k[X])

theorem injective_cuspToFunctionField : Function.Injective (cuspToFunctionField k) :=
  (IsFractionRing.injective k[X] _).comp Subtype.val_injective

/-- The map of function fields `k(C) → k(t)` induced by the normalisation. -/
noncomputable def cuspFunctionFieldHom :
    (Spec (.of (cuspRing k))).functionField →+* (Spec (.of k[X])).functionField :=
  IsFractionRing.lift (A := cuspRing k) (injective_cuspToFunctionField k)

theorem X_cube_mem_cuspRing : (X ^ 3 : k[X]) ∈ cuspRing k :=
  Algebra.subset_adjoin (by simp)

/-- The normalisation is birational: `k(C) → k(t)` is onto, as `t = t³ / t²`. -/
theorem surjective_cuspFunctionFieldHom : Function.Surjective (cuspFunctionFieldHom k) := by
  set K := (Spec (.of k[X])).functionField
  have hR : ∀ r : cuspRing k, algebraMap k[X] K (r : k[X]) ∈ (cuspFunctionFieldHom k).fieldRange :=
    fun r => ⟨algebraMap (cuspRing k) _ r, IsFractionRing.lift_algebraMap _ r⟩
  have hA : ∀ a : k[X], algebraMap k[X] K a ∈ (cuspFunctionFieldHom k).fieldRange := by
    intro a
    have ha : a ∈ Algebra.adjoin (cuspRing k) {(X : k[X])} := by
      rw [adjoin_X_cuspRing]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have h2 : algebraMap k[X] K (X ^ 2) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective k[X] K)).mpr (pow_ne_zero 2 X_ne_zero)
      have : algebraMap k[X] K X = algebraMap k[X] K (X ^ 3) / algebraMap k[X] K (X ^ 2) := by
        rw [eq_div_iff h2, ← map_mul, ← pow_succ']
      rw [this]
      exact div_mem (hR ⟨X ^ 3, X_cube_mem_cuspRing k⟩) (hR ⟨X ^ 2, X_sq_mem_cuspRing k⟩)
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) z
  obtain ⟨u, hu⟩ := hA a
  obtain ⟨v, hv⟩ := hA b
  exact ⟨u / v, by rw [map_div₀, hu, hv]⟩

/-- The normalisation identifies the function fields compatibly with its stalk maps. -/
theorem cuspFunctionFieldHom_algebraMap (y : Spec (.of k[X]))
    (a : (Spec (.of (cuspRing k))).presheaf.stalk (cuspNormalisation k y)) :
    cuspFunctionFieldHom k (algebraMap _ _ a) =
      algebraMap ((Spec (.of k[X])).presheaf.stalk y) _
        (((cuspNormalisation k).stalkMap y).hom a) := by
  let p : PrimeSpectrum (cuspRing k) := cuspNormalisation k y
  have := p.isPrime
  have := StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (cuspRing k)) p
  suffices h : (cuspFunctionFieldHom k).comp
      (algebraMap _ (Spec (.of (cuspRing k))).functionField) =
      (algebraMap ((Spec (.of k[X])).presheaf.stalk y) _).comp
        ((cuspNormalisation k).stalkMap y).hom from
    RingHom.congr_fun h a
  refine IsLocalization.ringHom_ext (R := cuspRing k)
    (S := (Spec.structureSheaf (cuspRing k)).presheaf.stalk p)
    p.asIdeal.primeCompl (RingHom.ext fun r => ?_)
  have h1 : algebraMap ((Spec (.of (cuspRing k))).presheaf.stalk (cuspNormalisation k y))
      (Spec (.of (cuspRing k))).functionField
      (StructureSheaf.toStalk (cuspRing k) p r) = algebraMap (cuspRing k) _ r :=
    algebraMap_stalk_toStalk (.of (cuspRing k)) (cuspNormalisation k y) r
  have h2 : ((cuspNormalisation k).stalkMap y).hom
      (StructureSheaf.toStalk (cuspRing k) p r) = StructureSheaf.toStalk k[X] y (r : k[X]) :=
    stalkMap_toStalk_apply (CommRingCat.ofHom (algebraMap (cuspRing k) k[X])) y r
  have h3 : algebraMap ((Spec (.of k[X])).presheaf.stalk y) (Spec (.of k[X])).functionField
      (StructureSheaf.toStalk k[X] y (r : k[X])) =
      algebraMap k[X] (Spec (.of k[X])).functionField r :=
    algebraMap_stalk_toStalk (.of k[X]) y r
  exact (congrArg (cuspFunctionFieldHom k) h1).trans <|
    (IsFractionRing.lift_algebraMap _ r).trans <| h3.symm.trans (congrArg _ h2.symm)

/-- Every element of `k[t², t³]` has no linear term. -/
theorem coeff_one_eq_zero_of_mem_cuspRing {p : k[X]} (hp : p ∈ cuspRing k) : p.coeff 1 = 0 := by
  let S : Subalgebra k k[X] :=
    { carrier := {p | p.coeff 1 = 0}
      mul_mem' := fun {p q} (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) => by
        simp [coeff_mul, Finset.Nat.antidiagonal_succ, hp, hq]
      add_mem' := fun {p q} (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) => by
        simp [hp, hq]
      algebraMap_mem' := fun c => by simp }
  have : cuspRing k ≤ S :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff, S, coeff_X_pow])
  exact this hp

/-- `t ∉ k[t², t³]`: the cusp is not `𝔸¹`, and its normalisation is not an isomorphism. -/
theorem X_notMem_cuspRing : (X : k[X]) ∉ cuspRing k := fun h => by
  simpa using coeff_one_eq_zero_of_mem_cuspRing k h

/-- The normalisation `𝔸¹ → C`, `t ↦ (t², t³)`, of the cuspidal cubic `C : y² = x³` over `k`, as a
resolution of singularities of `C`: `𝔸¹` is smooth over `k`, the map is finite (hence proper) as
`k[t] = k[t², t³] ⊕ k[t², t³] · t`, and birational as `t = t³ / t²`. -/
noncomputable def cuspResolution : Scheme.Resolution (cuspStructure k) where
  Y := Spec (.of k[X])
  map := cuspNormalisation k
  isProper := inferInstance
  smooth := smooth_cuspNormalisation_comp k
  fieldEquiv := RingEquiv.ofBijective (cuspFunctionFieldHom k)
    ⟨(cuspFunctionFieldHom k).injective, surjective_cuspFunctionFieldHom k⟩
  fieldEquiv_algebraMap := cuspFunctionFieldHom_algebraMap k

/-- The normalisation `𝔸¹_ℚ → C_ℚ` of the rational cuspidal cubic `y² = x³`, a resolution of its
singularity at the origin (finite, birational, from a smooth source, not an isomorphism). -/
noncomputable def cuspResolutionRat : Scheme.Resolution (cuspStructure ℚ) :=
  cuspResolution ℚ

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Singularities
