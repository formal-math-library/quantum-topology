import Canon.Topology.Homotopy.HSpaces.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

open scoped TensorProduct

/-- `GLₙ(ℝ)`, with the subspace topology from the matrices, is a topological group.
Catalogue: ht-def-topological-group. -/
theorem IsTopologicalGroup.Sanity.generalLinearGroup_real (n : ℕ) :
    IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  inferInstance

/-- The real line with addition and its usual topology is a topological (additive) group.
Catalogue: ht-def-topological-group. -/
theorem IsTopologicalGroup.Sanity.real_isTopologicalAddGroup : IsTopologicalAddGroup ℝ :=
  inferInstance

namespace IsTopologicalLieGroup.Sanity

/-- The homeomorphism `ℝ ≃ₜ ℝ¹`. Catalogue: ht-def-lie-group. -/
noncomputable def realHomeomorphEuclidean : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

/-- `GL₁(ℝ) = ℝˣ` is a Lie group of dimension `1` (an open subset of `ℝ`).
Catalogue: ht-def-lie-group. -/
theorem units_real : IsTopologicalLieGroup ℝˣ where
  toIsTopologicalGroup := inferInstance
  toT2Space := inferInstance
  exists_chartedSpace :=
    ⟨1, ⟨(realHomeomorphEuclidean.isOpenEmbedding.comp
      Units.isOpenEmbedding_val).singletonChartedSpace⟩⟩

/-- Non-instance: the rationals, a Hausdorff topological group, are not a Lie group (they are not
locally Euclidean: a locally connected totally disconnected space is discrete).
Catalogue: ht-def-lie-group. -/
theorem not_multiplicative_rat : ¬ IsTopologicalLieGroup (Multiplicative ℚ) := by
  intro h
  obtain ⟨n, ⟨hc⟩⟩ := h.exists_chartedSpace
  have := hc
  have : LocallyConnectedSpace ℚ :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) (Multiplicative ℚ)
  have hopen : IsOpen ({0} : Set ℚ) := by
    have := isOpen_connectedComponent (x := (0 : ℚ))
    rwa [connectedComponent_eq_singleton] at this
  exact (NormedField.nhdsNE_neBot (0 : ℚ)).ne ((isOpen_singleton_iff_punctured_nhds _).mp hopen)

/-- Degenerate case: a discrete group is a Lie group of dimension `0` (a charted space on the
one-point space `ℝ⁰`). Catalogue: ht-def-lie-group. -/
theorem of_discreteTopology (G : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    IsTopologicalLieGroup G ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) G) :=
  have hc : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  ⟨{ toIsTopologicalGroup := inferInstance, toT2Space := inferInstance
     exists_chartedSpace := ⟨0, ⟨hc⟩⟩ }, ⟨hc⟩⟩

end IsTopologicalLieGroup.Sanity

namespace StrictHSpace.Sanity

/-- The unit circle `S¹ ⊂ ℂ` is an H-space under complex multiplication, with unit `1`.
Catalogue: ht-def-h-space-3. -/
theorem circle : ∃ h : StrictHSpace Circle, h.e = 1 ∧ ∀ z w : Circle, h.hmul (z, w) = z * w :=
  ⟨StrictHSpace.ofContinuousMul Circle, rfl, fun _ _ => rfl⟩

/-- The unit sphere `S³ ⊂ ℍ` is an H-space under quaternion multiplication, with unit `1`.
Catalogue: ht-def-h-space-3. -/
theorem sphere_quaternion :
    ∃ h : StrictHSpace (Metric.sphere (0 : Quaternion ℝ) 1),
      h.e = 1 ∧ ∀ z w, h.hmul (z, w) = z * w :=
  ⟨StrictHSpace.ofContinuousMul _, rfl, fun _ _ => rfl⟩

/-- Agreement: a strict H-space structure is an H-space structure in Mathlib's sense (unit up to
based homotopy), with the same product and unit. Catalogue: ht-def-h-space-3. -/
theorem exists_hSpace {X : Type*} [TopologicalSpace X] (h : StrictHSpace X) :
    ∃ H : HSpace X, H.hmul = h.hmul ∧ H.e = h.e := by
  have h1 : h.hmul.comp ((ContinuousMap.const X h.e).prodMk (ContinuousMap.id X)) =
      ContinuousMap.id X := by
    ext x; exact h.e_hmul x
  have h2 : h.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X h.e)) =
      ContinuousMap.id X := by
    ext x; exact h.hmul_e x
  refine ⟨{ hmul := h.hmul, e := h.e, hmul_e_e := h.e_hmul h.e, eHmul := ?_, hmulE := ?_ },
    rfl, rfl⟩
  · rw [h1]; exact ContinuousMap.HomotopyRel.refl _ _
  · rw [h2]; exact ContinuousMap.HomotopyRel.refl _ _

/-- Non-instance: the second projection `(x, y) ↦ y` on the two-point space is not an H-space
product for any choice of unit (every point is a left unit, none a right unit).
Catalogue: ht-def-h-space-3. -/
theorem hmul_ne_snd_bool (h : StrictHSpace Bool) :
    h.hmul ≠ ⟨Prod.snd, continuous_snd⟩ := by
  intro hs
  have h1 : h.e = true := by have := h.hmul_e true; rw [hs] at this; exact this
  have h2 : h.e = false := by have := h.hmul_e false; rw [hs] at this; exact this
  exact absurd (h1.symm.trans h2) (by decide)

/-- Degenerate case: the empty space carries no H-space structure. Catalogue: ht-def-h-space-3. -/
theorem isEmpty_empty : IsEmpty (StrictHSpace Empty) :=
  ⟨fun h => h.e.elim⟩

end StrictHSpace.Sanity

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

namespace GradedQuasiHopfAlgebra.Sanity

/-- Characterisation: the counit of a quasi-Hopf algebra is determined by its coproduct.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem counit_eq_of_comul_eq (H H' : GradedQuasiHopfAlgebra 𝒜) (h : H.comul = H'.comul) :
    H.counit = H'.counit := by
  let φ : A ⊗[R] A →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map H.counit.toLinearMap H'.counit.toLinearMap
  have h1 : ∀ t, H'.counit (TensorProduct.lid R A (H.counit.toLinearMap.rTensor A t)) = φ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ t, H.counit (TensorProduct.rid R A (H'.counit.toLinearMap.lTensor A t)) = φ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [φ, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext a
  have e1 := H.lid_rTensor_counit a
  have e2 := H'.rid_lTensor_counit a
  rw [h] at e1
  calc H.counit a = H.counit (TensorProduct.rid R A (H'.counit.toLinearMap.lTensor A
        (GradedQuasiHopfAlgebra.linearComul 𝒜 H'.comul a))) := by rw [e2]
    _ = H'.counit (TensorProduct.lid R A (H.counit.toLinearMap.rTensor A
        (GradedQuasiHopfAlgebra.linearComul 𝒜 H'.comul a))) := by rw [h1, h2]
    _ = H'.counit a := by rw [e1]

/-- Characterisation (Koszul sign): if `x` has degree `1` and is primitive,
`ψ x = x ⊗ 1 + 1 ⊗ x`, then so is `x²`; the cross terms `x ⊗ x` and `(1 ⊗ x)(x ⊗ 1) = -x ⊗ x`
cancel. Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem comul_mul_self_of_primitive (H : GradedQuasiHopfAlgebra 𝒜) (x : A) (hx : x ∈ 𝒜 1)
    (hp : H.comul x = x ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] x) :
    H.comul (x * x) = (x * x) ᵍ⊗ₜ[R] 1 + 1 ᵍ⊗ₜ[R] (x * x) := by
  have e1 : ((x ᵍ⊗ₜ[R] (1 : A) : 𝒜 ᵍ⊗[R] 𝒜) * x ᵍ⊗ₜ[R] 1) = (x * x) ᵍ⊗ₜ[R] 1 :=
    GradedTensorProduct.tmul_one_mul_coe_tmul 𝒜 𝒜 x ⟨x, hx⟩ 1
  have e2 : ((x ᵍ⊗ₜ[R] (1 : A) : 𝒜 ᵍ⊗[R] 𝒜) * (1 : A) ᵍ⊗ₜ[R] x) = x ᵍ⊗ₜ[R] x :=
    GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 𝒜 x x
  have e3 : (((1 : A) ᵍ⊗ₜ[R] x : 𝒜 ᵍ⊗[R] 𝒜) * x ᵍ⊗ₜ[R] (1 : A)) = -(x ᵍ⊗ₜ[R] x) := by
    have := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 𝒜 (1 : A) ⟨x, hx⟩ ⟨x, hx⟩ (1 : A)
    refine this.trans ?_
    simp [Units.smul_def]
  have e4 : (((1 : A) ᵍ⊗ₜ[R] x : 𝒜 ᵍ⊗[R] 𝒜) * (1 : A) ᵍ⊗ₜ[R] x) = (1 : A) ᵍ⊗ₜ[R] (x * x) :=
    GradedTensorProduct.tmul_coe_mul_one_tmul 𝒜 𝒜 1 ⟨x, hx⟩ x
  rw [map_mul, hp, add_mul, mul_add, mul_add, e1, e2, e3, e4]
  abel

local notation "Λ" => ExteriorAlgebra ℚ ℚ

/-- Every element of `Λ_ℚ(x) = ExteriorAlgebra ℚ ℚ` is `r + s x`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_exists_eq (a : Λ) :
    ∃ r s : ℚ, a = algebraMap ℚ Λ r + ExteriorAlgebra.ι ℚ s := by
  have hι : ∀ s : ℚ, ExteriorAlgebra.ι ℚ s = s • ExteriorAlgebra.ι ℚ (1 : ℚ) := fun s => by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hιι : ∀ s t : ℚ, ExteriorAlgebra.ι ℚ s * ExteriorAlgebra.ι ℚ t = 0 := fun s t => by
    rw [hι s, hι t, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | ι s => exact ⟨0, s, by simp⟩
  | mul a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    refine ⟨r * r', r * s' + r' * s, ?_⟩
    rw [hι s, hι s', hι (r * s' + r' * s)]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_smul_comm, one_mul,
      mul_one, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero]
    module
  | add a b ha hb =>
    obtain ⟨r, s, rfl⟩ := ha
    obtain ⟨r', s', rfl⟩ := hb
    exact ⟨r + r', s + s', by simp only [map_add]; abel⟩

/-- The degree-`0` part of `Λ_ℚ(x)` is `ℚ`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_mem_zero {a : Λ} (ha : a ∈ ⋀[ℚ]^0 ℚ) : ∃ r, a = algebraMap ℚ Λ r := by
  change a ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : ℚ →ₗ[ℚ] Λ) ^ 0 at ha
  rw [pow_zero, Submodule.mem_one] at ha
  obtain ⟨r, rfl⟩ := ha
  exact ⟨r, rfl⟩

/-- The degree-`1` part of `Λ_ℚ(x)` is `ℚ x`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_mem_one {a : Λ} (ha : a ∈ ⋀[ℚ]^1 ℚ) : ∃ s, a = ExteriorAlgebra.ι ℚ s := by
  change a ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : ℚ →ₗ[ℚ] Λ) ^ 1 at ha
  rw [pow_one] at ha
  obtain ⟨s, rfl⟩ := ha
  exact ⟨s, rfl⟩

/-- `Λ_ℚ(x)` vanishes in degrees `≥ 2`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_mem_add_two {n : ℕ} {a : Λ} (ha : a ∈ ⋀[ℚ]^(n + 2) ℚ) : a = 0 := by
  have h2 : LinearMap.range (ExteriorAlgebra.ι ℚ : ℚ →ₗ[ℚ] Λ) ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Submodule.mul_le]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    have hι : ∀ s : ℚ, ExteriorAlgebra.ι ℚ s = s • ExteriorAlgebra.ι ℚ (1 : ℚ) := fun s => by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [Submodule.mem_bot, hι s, hι t, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
  change a ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : ℚ →ₗ[ℚ] Λ) ^ (n + 2) at ha
  rw [pow_add, h2, Submodule.mul_bot, Submodule.mem_bot] at ha
  exact ha

/-- The generators have degree `1`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_ι_mem (s : ℚ) : ExteriorAlgebra.ι ℚ s ∈ ⋀[ℚ]^1 ℚ := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℚ : ℚ →ₗ[ℚ] Λ) ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ s

/-- The primitive coproduct `s x ↦ s x ⊗ 1 + 1 ⊗ s x` on generators.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def exteriorRatComulι :
    ℚ →ₗ[ℚ] (fun i : ℕ => ⋀[ℚ]^i ℚ) ᵍ⊗[ℚ] (fun i : ℕ => ⋀[ℚ]^i ℚ) :=
  (GradedTensorProduct.of ℚ (fun i : ℕ => ⋀[ℚ]^i ℚ) (fun i : ℕ => ⋀[ℚ]^i ℚ)).toLinearMap ∘ₗ
    ((TensorProduct.mk ℚ Λ Λ).flip 1 ∘ₗ ExteriorAlgebra.ι ℚ +
      TensorProduct.mk ℚ Λ Λ 1 ∘ₗ ExteriorAlgebra.ι ℚ)

/-- Value of the coproduct on generators.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRatComulι_apply (s : ℚ) :
    exteriorRatComulι s =
      ExteriorAlgebra.ι ℚ s ᵍ⊗ₜ[ℚ] (1 : Λ) + (1 : Λ) ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ s :=
  show GradedTensorProduct.of ℚ (fun i : ℕ => ⋀[ℚ]^i ℚ) (fun i : ℕ => ⋀[ℚ]^i ℚ)
    (ExteriorAlgebra.ι ℚ s ⊗ₜ 1 + 1 ⊗ₜ ExteriorAlgebra.ι ℚ s) = _ from map_add _ _ _

/-- The Koszul sign makes `(x ⊗ 1 + 1 ⊗ x)²` vanish, so the coproduct extends to `Λ_ℚ(x)`. Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRatComulι_sq (s : ℚ) : exteriorRatComulι s * exteriorRatComulι s = 0 := by
  set x := ExteriorAlgebra.ι ℚ s
  let 𝓔 := fun i : ℕ => ⋀[ℚ]^i ℚ
  have hx : x ∈ 𝓔 1 := exteriorRat_ι_mem s
  have e1 : ((x ᵍ⊗ₜ[ℚ] (1 : Λ) : 𝓔 ᵍ⊗[ℚ] 𝓔) * x ᵍ⊗ₜ[ℚ] 1) = (x * x) ᵍ⊗ₜ[ℚ] 1 :=
    GradedTensorProduct.tmul_one_mul_coe_tmul 𝓔 𝓔 x ⟨x, hx⟩ 1
  have e2 : ((x ᵍ⊗ₜ[ℚ] (1 : Λ) : 𝓔 ᵍ⊗[ℚ] 𝓔) * (1 : Λ) ᵍ⊗ₜ[ℚ] x) = x ᵍ⊗ₜ[ℚ] x :=
    GradedTensorProduct.tmul_one_mul_one_tmul 𝓔 𝓔 x x
  have e3 : (((1 : Λ) ᵍ⊗ₜ[ℚ] x : 𝓔 ᵍ⊗[ℚ] 𝓔) * x ᵍ⊗ₜ[ℚ] (1 : Λ)) = -(x ᵍ⊗ₜ[ℚ] x) := by
    have := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝓔 𝓔 (1 : Λ) ⟨x, hx⟩ ⟨x, hx⟩ (1 : Λ)
    refine this.trans ?_
    simp [Units.smul_def]
  have e4 : (((1 : Λ) ᵍ⊗ₜ[ℚ] x : 𝓔 ᵍ⊗[ℚ] 𝓔) * (1 : Λ) ᵍ⊗ₜ[ℚ] x) = (1 : Λ) ᵍ⊗ₜ[ℚ] (x * x) :=
    GradedTensorProduct.tmul_coe_mul_one_tmul 𝓔 𝓔 1 ⟨x, hx⟩ x
  rw [exteriorRatComulι_apply, add_mul, mul_add, mul_add, e1, e2, e3, e4, ExteriorAlgebra.ι_sq_zero]
  show GradedTensorProduct.of ℚ 𝓔 𝓔 (0 ⊗ₜ 1) + _ + (_ + GradedTensorProduct.of ℚ 𝓔 𝓔 (1 ⊗ₜ 0)) = 0
  simp

/-- The coproduct of `Λ_ℚ(x)`, with `x` primitive.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def exteriorRatComul :
    Λ →ₐ[ℚ] (fun i : ℕ => ⋀[ℚ]^i ℚ) ᵍ⊗[ℚ] (fun i : ℕ => ⋀[ℚ]^i ℚ) :=
  ExteriorAlgebra.lift ℚ ⟨exteriorRatComulι, exteriorRatComulι_sq⟩

/-- `ψ 1 = 1 ⊗ 1` in `Λ_ℚ(x)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem linearComul_exteriorRat_one :
    GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) exteriorRatComul 1 =
      (1 : Λ) ⊗ₜ[ℚ] (1 : Λ) := by
  simp only [GradedQuasiHopfAlgebra.linearComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_one]
  rfl

/-- `ψ r = r (1 ⊗ 1)` in `Λ_ℚ(x)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem linearComul_exteriorRat_algebraMap (r : ℚ) :
    GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) exteriorRatComul (algebraMap ℚ Λ r) =
      r • ((1 : Λ) ⊗ₜ[ℚ] (1 : Λ)) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, linearComul_exteriorRat_one]

/-- `ψ (s x) = s x ⊗ 1 + 1 ⊗ s x` in `Λ_ℚ(x)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem linearComul_exteriorRat_ι (s : ℚ) :
    GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) exteriorRatComul
        (ExteriorAlgebra.ι ℚ s) =
      ExteriorAlgebra.ι ℚ s ⊗ₜ[ℚ] (1 : Λ) + (1 : Λ) ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ s := by
  simp only [GradedQuasiHopfAlgebra.linearComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    exteriorRatComul, ExteriorAlgebra.lift_ι_apply, exteriorRatComulι_apply]
  rfl

/-- The augmentation of `Λ_ℚ(x)` sends `r + s x` to `r`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_counit (r s : ℚ) :
    ExteriorAlgebra.algebraMapInv (algebraMap ℚ Λ r + ExteriorAlgebra.ι ℚ s) = r := by
  simp [ExteriorAlgebra.algebraMapInv]

/-- Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def exteriorRatAntipode : Λ →ₗ[ℚ] Λ :=
  (CliffordAlgebra.involute : Λ →ₐ[ℚ] Λ).toLinearMap

/-- The antipode sends `r + s x` to `r - s x`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRatAntipode_apply (r s : ℚ) :
    exteriorRatAntipode (algebraMap ℚ Λ r + ExteriorAlgebra.ι ℚ s) =
      algebraMap ℚ Λ r - ExteriorAlgebra.ι ℚ s := by
  simp [exteriorRatAntipode, sub_eq_add_neg]

/-- `r (1 ⊗ 1)` has bidegree `(0, 0)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_mem_sup_zero_zero (r : ℚ) (n : ℕ) (hn : n = 0) :
    r • ((1 : Λ) ⊗ₜ[ℚ] (1 : Λ)) ∈ ⨆ (i : ℕ) (j : ℕ) (_ : i + j = n),
      LinearMap.range (TensorProduct.map (⋀[ℚ]^i ℚ).subtype (⋀[ℚ]^j ℚ).subtype) := by
  have h1 : (1 : Λ) ∈ ⋀[ℚ]^0 ℚ := SetLike.one_mem_graded (fun i : ℕ => ⋀[ℚ]^i ℚ)
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (by omega) ⟨r • (⟨1, h1⟩ ⊗ₜ ⟨1, h1⟩), ?_⟩))
  simp

/-- `s x ⊗ 1 + 1 ⊗ s x` has total degree `1`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorRat_mem_sup_one (s : ℚ) :
    ExteriorAlgebra.ι ℚ s ⊗ₜ[ℚ] (1 : Λ) + (1 : Λ) ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ s ∈
      ⨆ (i : ℕ) (j : ℕ) (_ : i + j = 1),
        LinearMap.range (TensorProduct.map (⋀[ℚ]^i ℚ).subtype (⋀[ℚ]^j ℚ).subtype) := by
  have h1 : (1 : Λ) ∈ ⋀[ℚ]^0 ℚ := SetLike.one_mem_graded (fun i : ℕ => ⋀[ℚ]^i ℚ)
  have hx := exteriorRat_ι_mem s
  refine add_mem (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem rfl ⟨⟨_, hx⟩ ⊗ₜ ⟨1, h1⟩, rfl⟩)))
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1
    (Submodule.mem_iSup_of_mem rfl ⟨⟨1, h1⟩ ⊗ₜ ⟨_, hx⟩, rfl⟩)))

/-- The associative quasi-Hopf algebra `Λ_ℚ(x) = H*(S¹;
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def exteriorRat : GradedQuasiHopfAlgebra (fun i : ℕ => ⋀[ℚ]^i ℚ) where
  comul := exteriorRatComul
  counit := ExteriorAlgebra.algebraMapInv
  comul_mem n a ha := by
    obtain _ | _ | n := n
    · obtain ⟨r, rfl⟩ := exteriorRat_mem_zero ha
      rw [linearComul_exteriorRat_algebraMap]
      exact exteriorRat_mem_sup_zero_zero r 0 rfl
    · obtain ⟨s, rfl⟩ := exteriorRat_mem_one ha
      rw [linearComul_exteriorRat_ι]
      exact exteriorRat_mem_sup_one s
    · rw [exteriorRat_mem_add_two ha, map_zero]
      exact zero_mem _
  counit_eq_zero n hn a ha := by
    obtain _ | _ | n := n
    · omega
    · obtain ⟨s, rfl⟩ := exteriorRat_mem_one ha
      simpa using exteriorRat_counit 0 s
    · rw [exteriorRat_mem_add_two ha, map_zero]
  lid_rTensor_counit a := by
    obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
    simp [map_add, linearComul_exteriorRat_one, linearComul_exteriorRat_ι,
      ExteriorAlgebra.algebraMapInv, Algebra.algebraMap_eq_smul_one]
  rid_lTensor_counit a := by
    obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
    simp [map_add, linearComul_exteriorRat_one, linearComul_exteriorRat_ι,
      ExteriorAlgebra.algebraMapInv, Algebra.algebraMap_eq_smul_one]
  leftAntipode := exteriorRatAntipode
  mul_leftAntipode_rTensor_comul := by
    ext1 a
    obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
    have := exteriorRatAntipode_apply 0 s
    have h1 := exteriorRatAntipode_apply 1 0
    simp at this h1
    simp [map_add, linearComul_exteriorRat_one, linearComul_exteriorRat_ι, this, h1,
      ExteriorAlgebra.algebraMapInv, Algebra.algebraMap_eq_smul_one]
  rightAntipode := exteriorRatAntipode
  mul_rightAntipode_lTensor_comul := by
    ext1 a
    obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
    have := exteriorRatAntipode_apply 0 s
    have h1 := exteriorRatAntipode_apply 1 0
    simp at this h1
    simp [map_add, linearComul_exteriorRat_one, linearComul_exteriorRat_ι, this, h1,
      ExteriorAlgebra.algebraMapInv, Algebra.algebraMap_eq_smul_one]

/-- Test (inhabitant): May–Ponto's example `H*(S¹; ℚ) = Λ_ℚ(x)`, the exterior algebra
`ExteriorAlgebra ℚ ℚ` graded by `⋀[ℚ]^i ℚ`, is a quasi-Hopf algebra with `x = ι 1` primitive,
`ψ x = x ⊗ 1 + 1 ⊗ x`. Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem exteriorAlgebra_rat : ∃ H : GradedQuasiHopfAlgebra (fun i : ℕ => ⋀[ℚ]^i ℚ),
    H.comul (ExteriorAlgebra.ι ℚ (1 : ℚ)) =
      ExteriorAlgebra.ι ℚ (1 : ℚ) ᵍ⊗ₜ[ℚ] (1 : Λ) + (1 : Λ) ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ (1 : ℚ) :=
  ⟨exteriorRat, by
    simp [exteriorRat, exteriorRatComul, ExteriorAlgebra.lift_ι_apply, exteriorRatComulι_apply]⟩

section ZeroEqTop

/-- If `𝒜 0 = ⊤`, the positive degrees vanish.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem eq_bot_of_zero_eq_top (h0 : 𝒜 0 = ⊤) {n : ℕ} (hn : n ≠ 0) : 𝒜 n = ⊥ := by
  have h := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep.pairwiseDisjoint hn
  rw [Function.onFun, h0, disjoint_top] at h
  exact h

/-- If `𝒜 0 = ⊤`, the Koszul signs are trivial and the identity `A ⊗ A → 𝒜 ᵍ⊗ 𝒜` is
multiplicative. Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem of_mul_of_zero_eq_top (h0 : 𝒜 0 = ⊤) (x y : A ⊗[R] A) :
    GradedTensorProduct.of R 𝒜 𝒜 (x * y) =
      GradedTensorProduct.of R 𝒜 𝒜 x * GradedTensorProduct.of R 𝒜 𝒜 y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' =>
      have hb : b ∈ 𝒜 0 := h0 ▸ Submodule.mem_top
      have ha' : a' ∈ 𝒜 0 := h0 ▸ Submodule.mem_top
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact (GradedTensorProduct.tmul_coe_mul_zero_coe_tmul 𝒜 𝒜 a ⟨b, hb⟩ ⟨a', ha'⟩ b').symm

/-- If `𝒜 0 = ⊤`, the graded tensor product is the ordinary one.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def tensorEquivOfZeroEqTop (h0 : 𝒜 0 = ⊤) : A ⊗[R] A ≃ₐ[R] 𝒜 ᵍ⊗[R] 𝒜 :=
  AlgEquiv.ofLinearEquiv (GradedTensorProduct.of R 𝒜 𝒜) rfl (of_mul_of_zero_eq_top h0)

omit [GradedAlgebra 𝒜] in
/-- If `𝒜 0 = ⊤`, every element of `A ⊗ A` has bidegree `(0, 0)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem mem_range_map_subtype_of_zero_eq_top (h0 : 𝒜 0 = ⊤) (t : A ⊗[R] A) :
    t ∈ LinearMap.range (TensorProduct.map (𝒜 0).subtype (𝒜 0).subtype) := by
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b => exact ⟨⟨a, h0 ▸ Submodule.mem_top⟩ ⊗ₜ ⟨b, h0 ▸ Submodule.mem_top⟩, rfl⟩
  | add x y hx hy => exact add_mem hx hy

/-- A quasi-Hopf algebra concentrated in degree `0` from an ungraded coproduct `A → A ⊗ A`, a
counit and a left and a right antipode.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def ofZeroEqTop (h0 : 𝒜 0 = ⊤) (Δ : A →ₐ[R] A ⊗[R] A) (ε : A →ₐ[R] R)
    (hl : ∀ a, TensorProduct.lid R A (ε.toLinearMap.rTensor A (Δ a)) = a)
    (hr : ∀ a, TensorProduct.rid R A (ε.toLinearMap.lTensor A (Δ a)) = a)
    (χL χR : A →ₗ[R] A)
    (hχL : LinearMap.mul' R A ∘ₗ χL.rTensor A ∘ₗ Δ.toLinearMap =
      Algebra.linearMap R A ∘ₗ ε.toLinearMap)
    (hχR : LinearMap.mul' R A ∘ₗ χR.lTensor A ∘ₗ Δ.toLinearMap =
      Algebra.linearMap R A ∘ₗ ε.toLinearMap) :
    GradedQuasiHopfAlgebra 𝒜 where
  comul := (tensorEquivOfZeroEqTop h0).toAlgHom.comp Δ
  counit := ε
  comul_mem n a ha := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 0
        (Submodule.mem_iSup_of_mem rfl (mem_range_map_subtype_of_zero_eq_top h0 _)))
    · rw [eq_bot_of_zero_eq_top h0 hn, Submodule.mem_bot] at ha
      subst ha
      rw [map_zero]
      exact zero_mem _
  counit_eq_zero n hn a ha := by
    rw [eq_bot_of_zero_eq_top h0 hn.ne', Submodule.mem_bot] at ha
    rw [ha, map_zero]
  lid_rTensor_counit := hl
  rid_lTensor_counit := hr
  leftAntipode := χL
  mul_leftAntipode_rTensor_comul := hχL
  rightAntipode := χR
  mul_rightAntipode_lTensor_comul := hχR

/-- The underlying coproduct of `ofZeroEqTop` is `Δ`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem linearComul_ofZeroEqTop (h0 : 𝒜 0 = ⊤) (Δ : A →ₐ[R] A ⊗[R] A) (ε : A →ₐ[R] R) (hl hr)
    (χL χR : A →ₗ[R] A) (hχL hχR) :
    GradedQuasiHopfAlgebra.linearComul 𝒜 (ofZeroEqTop h0 Δ ε hl hr χL χR hχL hχR).comul =
      Δ.toLinearMap :=
  rfl

end ZeroEqTop

section TrivialGrading

variable (R A) in
/-- The trivial grading of an algebra: everything in degree `0`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
def trivialGrading : ℕ → Submodule R A := fun n => if n = 0 then ⊤ else ⊥

/-- The trivial grading is `⊤` in degree `0`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem trivialGrading_zero : trivialGrading R A 0 = ⊤ := if_pos rfl

/-- The trivial grading vanishes in positive degrees.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem trivialGrading_eq_bot {n : ℕ} (hn : n ≠ 0) : trivialGrading R A n = ⊥ := if_neg hn

/-- The trivial grading is multiplicative.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
instance : SetLike.GradedMonoid (trivialGrading R A) where
  one_mem := by rw [trivialGrading_zero]; exact Submodule.mem_top
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; rw [trivialGrading_zero]; exact Submodule.mem_top
      · rw [trivialGrading_eq_bot hj, Submodule.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · rw [trivialGrading_eq_bot hi, Submodule.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

/-- `A` is the direct sum of its trivial grading.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem trivialGrading_isInternal : DirectSum.IsInternal (trivialGrading R A) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.mpr (le_iSup_of_le 0 trivialGrading_zero.ge))
  refine iSupIndep_def.mpr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
    rw [trivialGrading_eq_bot hj]
  · rw [trivialGrading_eq_bot hi]; exact disjoint_bot_left

/-- `A`, trivially graded, as a graded algebra.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable instance : GradedAlgebra (trivialGrading R A) :=
  DirectSum.IsInternal.gradedAlgebra (R := R) (A := A) (M := trivialGrading R A)
    trivialGrading_isInternal

end TrivialGrading

section Magma

/-- The product table of a four-element unital magma `S = {0, 1, 2, 3}` with unit `0`: `2` is a
left inverse of `1` (`2 · 1 = 0`) and `3` a right inverse (`1 · 3 = 0`), and `3 · 1 = 3`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
def magmaMul (s t : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 0, 1, 1], ![3, 3, 0, 1]] s t

/-- A left inverse in the magma: `magmaLeftInv t · t = 0`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
def magmaLeftInv (t : Fin 4) : Fin 4 := ![0, 2, 3, 1] t

/-- A right inverse in the magma: `t · magmaRightInv t = 0`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
def magmaRightInv (t : Fin 4) : Fin 4 := ![0, 3, 1, 2] t

local notation "Q4" => Fin 4 → ℚ

/-- The pullback `f ↦ ((t, s) ↦ f (s · t))` along the magma product.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def magmaPullback : Q4 →ₐ[ℚ] (Fin 4 → Q4) :=
  AlgHom.pi fun t => AlgHom.pi fun s => Pi.evalAlgHom ℚ (fun _ => ℚ) (magmaMul s t)

/-- The coproduct of `ℚ^S`, dual to the magma product: `ψ f = Σ f (s · t) δ_s ⊗ δ_t`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def magmaComul : Q4 →ₐ[ℚ] Q4 ⊗[ℚ] Q4 :=
  (Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4)).symm.toAlgHom.comp magmaPullback

/-- `μ (χ ⊗ id) X` at `t` is `χ` applied to the `t`-th column of `X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem mul_rTensor_apply (χ : Q4 →ₗ[ℚ] Q4) (X : Q4 ⊗[ℚ] Q4) (t : Fin 4) :
    LinearMap.mul' ℚ Q4 (χ.rTensor Q4 X) t =
      χ (Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) X t) t := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp [Algebra.TensorProduct.piScalarRight_tmul_apply, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- `μ (id ⊗ χ) X` at `t` is `χ` applied to the `t`-th row of `X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem mul_lTensor_apply (χ : Q4 →ₗ[ℚ] Q4) (X : Q4 ⊗[ℚ] Q4) (t : Fin 4) :
    LinearMap.mul' ℚ Q4 (χ.lTensor Q4 X) t =
      χ (fun i => Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) X i t) t := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]; exact (congrFun (map_zero χ) t).symm
  | tmul x y =>
    have : (fun i => Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) (x ⊗ₜ y) i t) =
        x t • y := funext fun i => by simp [mul_comm]
    rw [this, map_smul]
    simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    exact (congrFun (map_add χ (fun i => _) (fun i => _)) t).symm

/-- `piScalarRight (ψ f) t s = f (s · t)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem piScalarRight_magmaComul (f : Q4) (t s : Fin 4) :
    Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) (magmaComul f) t s = f (magmaMul s t) := by
  simp [magmaComul, magmaPullback]

/-- Left antipode law in column form: `μ (χ ⊗ id) ψ f` at `t` is `χ (f (· · t)) t`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem mul_rTensor_magmaComul (χ : Q4 →ₗ[ℚ] Q4) (f : Q4) (t : Fin 4) :
    LinearMap.mul' ℚ Q4 (χ.rTensor Q4 (magmaComul f)) t = χ (fun s => f (magmaMul s t)) t := by
  rw [mul_rTensor_apply, show Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) (magmaComul f) t =
    fun s => f (magmaMul s t) from funext fun s => piScalarRight_magmaComul f t s]

/-- Right antipode law in row form: `μ (id ⊗ χ) ψ f` at `t` is `χ (f (t · ·)) t`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem mul_lTensor_magmaComul (χ : Q4 →ₗ[ℚ] Q4) (f : Q4) (t : Fin 4) :
    LinearMap.mul' ℚ Q4 (χ.lTensor Q4 (magmaComul f)) t = χ (fun i => f (magmaMul t i)) t := by
  rw [mul_lTensor_apply, show (fun i => Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4)
    (magmaComul f) i t) = fun i => f (magmaMul t i) from
      funext fun i => piScalarRight_magmaComul f i t]

/-- `(ε ⊗ id) X` at `t` is the entry `(t, 0)` of `X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem lid_rTensor_eval_apply (X : Q4 ⊗[ℚ] Q4) (t : Fin 4) :
    TensorProduct.lid ℚ Q4 ((Pi.evalAlgHom ℚ (fun _ => ℚ) (0 : Fin 4)).toLinearMap.rTensor Q4 X) t =
      Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) X t 0 := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.piScalarRight_tmul_apply, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- `(id ⊗ ε) X` at `s` is the entry `(0, s)` of `X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem rid_lTensor_eval_apply (X : Q4 ⊗[ℚ] Q4) (s : Fin 4) :
    TensorProduct.rid ℚ Q4 ((Pi.evalAlgHom ℚ (fun _ => ℚ) (0 : Fin 4)).toLinearMap.lTensor Q4 X) s =
      Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) X 0 s := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.piScalarRight_tmul_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The quasi-Hopf algebra `ℚ^S` of rational functions on the unital magma `S`, concentrated in
degree `0`: coproduct dual to the product, counit evaluation at the unit, left antipode the
pullback along a left inverse and right antipode the pullback along a right inverse.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def magmaFunctions : GradedQuasiHopfAlgebra (trivialGrading ℚ Q4) :=
  ofZeroEqTop trivialGrading_zero magmaComul (Pi.evalAlgHom ℚ (fun _ => ℚ) 0)
    (fun f => by
      funext t
      have hm : ∀ t, magmaMul 0 t = t := by decide
      rw [lid_rTensor_eval_apply, piScalarRight_magmaComul, hm])
    (fun f => by
      funext s
      have hm : ∀ s, magmaMul s 0 = s := by decide
      rw [rid_lTensor_eval_apply, piScalarRight_magmaComul, hm])
    (LinearMap.funLeft ℚ ℚ magmaLeftInv) (LinearMap.funLeft ℚ ℚ magmaRightInv)
    (by
      ext f t
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mul_rTensor_magmaComul,
        LinearMap.funLeft_apply, Algebra.linearMap_apply]
      have : magmaMul (magmaLeftInv t) t = 0 := by revert t; decide
      simp [this])
    (by
      ext f t
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mul_lTensor_magmaComul,
        LinearMap.funLeft_apply, Algebra.linearMap_apply]
      have : magmaMul t (magmaRightInv t) = 0 := by revert t; decide
      simp [this])

/-- The coefficient of `δ_s ⊗ δ_t` in `Q4 ⊗ Q4`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def coeff₂ (s t : Fin 4) : Q4 ⊗[ℚ] Q4 →ₗ[ℚ] ℚ :=
  TensorProduct.lid ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj s) (LinearMap.proj t)

/-- The coefficient of `δ_s ⊗ (δ_t ⊗ δ_u)` in `Q4 ⊗ (Q4 ⊗ Q4)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def coeff₃ (s t u : Fin 4) : Q4 ⊗[ℚ] (Q4 ⊗[ℚ] Q4) →ₗ[ℚ] ℚ :=
  TensorProduct.lid ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj s) (coeff₂ t u)

/-- `coeff₂ s t (ψ f) = f (s · t)`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem coeff₂_magmaComul (s t : Fin 4) (f : Q4) :
    coeff₂ s t (magmaComul f) = f (magmaMul s t) := by
  have key : ∀ X : Q4 ⊗[ℚ] Q4,
      coeff₂ s t X = Algebra.TensorProduct.piScalarRight ℚ ℚ Q4 (Fin 4) X t s := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [coeff₂, Algebra.TensorProduct.piScalarRight_tmul_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  rw [key, piScalarRight_magmaComul]

/-- `coeff₃ s t u ((id ⊗ ψ) X) = coeff₂ s (t · u) X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem coeff₃_lTensor (s t u : Fin 4) (X : Q4 ⊗[ℚ] Q4) :
    coeff₃ s t u (magmaComul.toLinearMap.lTensor Q4 X) = coeff₂ s (magmaMul t u) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.lTensor_tmul]
    show TensorProduct.lid ℚ ℚ (x s ⊗ₜ coeff₂ t u (magmaComul y)) = _
    rw [coeff₂_magmaComul]
    simp [coeff₂]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `coeff₃ s t u (assoc (Z ⊗ y)) = coeff₂ s t Z * y u`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem coeff₃_assoc_tmul (s t u : Fin 4) (Z : Q4 ⊗[ℚ] Q4) (y : Q4) :
    coeff₃ s t u (TensorProduct.assoc ℚ Q4 Q4 Q4 (Z ⊗ₜ y)) = coeff₂ s t Z * y u := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeff₃, coeff₂, mul_assoc]
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul]

/-- `coeff₃ s t u (assoc ((ψ ⊗ id) X)) = coeff₂ (s · t) u X`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem coeff₃_assoc_rTensor (s t u : Fin 4) (X : Q4 ⊗[ℚ] Q4) :
    coeff₃ s t u (TensorProduct.assoc ℚ Q4 Q4 Q4 (magmaComul.toLinearMap.rTensor Q4 X)) =
      coeff₂ (magmaMul s t) u X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, coeff₃_assoc_tmul, AlgHom.toLinearMap_apply, coeff₂_magmaComul]
    simp [coeff₂]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coproduct of `ℚ^S` is not coassociative: on `δ₃` at `(2, 1, 3)` the two sides are
`δ₃ ((2 · 1) · 3) = δ₃ 3 = 1` and `δ₃ (2 · (1 · 3)) = δ₃ 2 = 0`.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem magmaComul_not_coassoc : ¬ ∀ f : Q4,
    TensorProduct.assoc ℚ Q4 Q4 Q4 (magmaComul.toLinearMap.rTensor Q4 (magmaComul f)) =
      magmaComul.toLinearMap.lTensor Q4 (magmaComul f) := by
  intro h
  let δ : Q4 := fun v => if v = 3 then 1 else 0
  have := congrArg (coeff₃ 2 1 3) (h δ)
  rw [coeff₃_assoc_rTensor, coeff₃_lTensor, coeff₂_magmaComul, coeff₂_magmaComul] at this
  revert this
  decide

/-- Test (inhabitant, `χ_L ≠ χ_R`): the rational cohomology `H⁰(S; ℚ) = ℚ^S` of the discrete
H-space `S = {0, 1, 2, 3}` with the product `magmaMul` (unit `0`, not associative) is a quasi-Hopf
algebra concentrated in degree `0` whose left and right antipodes differ, and no `χ` satisfies
both antipode laws: evaluating them at `1` forces `χ(δ₂)(1) = 1` and `χ(δ₃)(1) = 1` from the
unit fibres and `χ(δ₃)(1) = 0` from the left law at `δ₃`, since `3` has left inverse `2 ≠ 3` and
right inverse `3`. So the coproduct is not coassociative (for coassociative `ψ` a left and a right
antipode agree), and a single two-sided antipode would exclude it.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
theorem magma_leftAntipode_ne_rightAntipode :
    ∃ H : GradedQuasiHopfAlgebra (trivialGrading ℚ Q4),
      (¬ ∀ f : Q4, TensorProduct.assoc ℚ Q4 Q4 Q4
          ((GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul).rTensor Q4
            (GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul f)) =
        (GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul).lTensor Q4
          (GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul f)) ∧
      H.leftAntipode ≠ H.rightAntipode ∧
      ∀ χ : Q4 →ₗ[ℚ] Q4,
        ¬ (LinearMap.mul' ℚ Q4 ∘ₗ χ.rTensor Q4 ∘ₗ
              GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul =
            Algebra.linearMap ℚ Q4 ∘ₗ H.counit.toLinearMap ∧
          LinearMap.mul' ℚ Q4 ∘ₗ χ.lTensor Q4 ∘ₗ
              GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) H.comul =
            Algebra.linearMap ℚ Q4 ∘ₗ H.counit.toLinearMap) := by
  have key : ∀ χ : Q4 →ₗ[ℚ] Q4,
      ¬ (LinearMap.mul' ℚ Q4 ∘ₗ χ.rTensor Q4 ∘ₗ
            GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) magmaFunctions.comul =
          Algebra.linearMap ℚ Q4 ∘ₗ magmaFunctions.counit.toLinearMap ∧
        LinearMap.mul' ℚ Q4 ∘ₗ χ.lTensor Q4 ∘ₗ
            GradedQuasiHopfAlgebra.linearComul (trivialGrading ℚ Q4) magmaFunctions.comul =
          Algebra.linearMap ℚ Q4 ∘ₗ magmaFunctions.counit.toLinearMap) := by
    rintro χ ⟨hL, hR⟩
    let δ : Fin 4 → Q4 := fun u v => if v = u then 1 else 0
    have L : ∀ u t, χ (fun s => δ u (magmaMul s t)) t = δ u 0 := fun u t => by
      rw [← mul_rTensor_magmaComul]
      exact (congrFun (LinearMap.congr_fun hL (δ u)) t).trans rfl
    have R : ∀ u t, χ (fun i => δ u (magmaMul t i)) t = δ u 0 := fun u t => by
      rw [← mul_lTensor_magmaComul]
      exact (congrFun (LinearMap.congr_fun hR (δ u)) t).trans rfl
    have e1 : (fun i => δ 0 (magmaMul 1 i)) = δ 3 := by funext i; revert i; decide
    have e2 : (fun s => δ 3 (magmaMul s 1)) = δ 3 := by funext s; revert s; decide
    have h1 := R 0 1
    have h2 := L 3 1
    rw [e1] at h1
    rw [e2] at h2
    rw [h1] at h2
    simp [δ] at h2
  refine ⟨magmaFunctions, magmaComul_not_coassoc, fun h => key magmaFunctions.leftAntipode
    ⟨magmaFunctions.mul_leftAntipode_rTensor_comul, ?_⟩, key⟩
  rw [h]
  exact magmaFunctions.mul_rightAntipode_lTensor_comul

end Magma

end GradedQuasiHopfAlgebra.Sanity

namespace ComponentHopfAlgebra.Sanity

variable {hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1}

/-- Characterisation (`πA` is a group): the unit `1` is grouplike (over a nonzero ring).
Catalogue: ht-def-component-hopf-algebra. -/
theorem one_mem_grouplikes [Nontrivial R] (H : ComponentHopfAlgebra 𝒜 hR) :
    (1 : A) ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul) := by
  refine ⟨SetLike.one_mem_graded 𝒜, fun h1 => (one_ne_zero : (1 : R) ≠ 0) ?_, ?_⟩
  · rw [← map_one H.counit, h1, map_zero]
  · show (GradedTensorProduct.of R 𝒜 𝒜).symm (H.comul 1) = 1 ⊗ₜ 1
    rw [map_one]; rfl

/-- Characterisation (`πA` is a group): grouplike elements are closed under the product.
Catalogue: ht-def-component-hopf-algebra. -/
theorem mul_mem_grouplikes (H : ComponentHopfAlgebra 𝒜 hR) {g h : A}
    (hg : g ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul))
    (hh : h ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul)) :
    g * h ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul) := by
  obtain ⟨g', -, -, hg'g⟩ := H.exists_inv g hg
  obtain ⟨hg0, -, hgΔ⟩ := hg
  obtain ⟨hh0, hhne, hhΔ⟩ := hh
  have hgΔ' : H.comul g = (g ᵍ⊗ₜ[R] g : 𝒜 ᵍ⊗[R] 𝒜) :=
    (GradedTensorProduct.of R 𝒜 𝒜).symm.injective hgΔ
  have hhΔ' : H.comul h = (h ᵍ⊗ₜ[R] h : 𝒜 ᵍ⊗[R] 𝒜) :=
    (GradedTensorProduct.of R 𝒜 𝒜).symm.injective hhΔ
  have e : ((g ᵍ⊗ₜ[R] g : 𝒜 ᵍ⊗[R] 𝒜) * h ᵍ⊗ₜ[R] h) = (g * h) ᵍ⊗ₜ[R] (g * h) :=
    GradedTensorProduct.tmul_coe_mul_zero_coe_tmul 𝒜 𝒜 g ⟨g, hg0⟩ ⟨h, hh0⟩ h
  refine ⟨?_, fun h0 => hhne ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded hg0 hh0
  · calc h = g' * g * h := by rw [hg'g, one_mul]
      _ = g' * (g * h) := mul_assoc _ _ _
      _ = 0 := by rw [h0, mul_zero]
  · show (GradedTensorProduct.of R 𝒜 𝒜).symm (H.comul (g * h)) = (g * h) ⊗ₜ (g * h)
    rw [map_mul, hgΔ', hhΔ', e]; rfl

open Classical in
/-- Non-instance (the base-ring hypothesis is needed): if the components of a quasi-Hopf algebra
form a direct sum, every nonzero idempotent `e` of `R` is `1`, since otherwise `e • 1` and `1`
are distinct grouplikes whose components both contain `e • 1`. So over `ℤ/6` or `ℚ × ℚ` no graded
algebra, not even `R` or a group algebra `R[G]`, satisfies the axioms other than `hR`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem eq_one_of_isIdempotentElem (H : GradedQuasiHopfAlgebra 𝒜)
    (hint : DirectSum.IsInternal fun g : grouplikes 𝒜
      (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul) =>
        component 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul) g)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) : e = 1 := by
  by_contra he1
  have : Nontrivial R := nontrivial_of_ne e 0 he0
  set Δ := GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul with hΔ
  have hΔ1 : Δ 1 = 1 ⊗ₜ 1 := by
    show (GradedTensorProduct.of R 𝒜 𝒜).symm (H.comul 1) = 1 ⊗ₜ 1
    rw [map_one]; rfl
  have hε : ∀ r : R, H.counit (r • (1 : A)) = r := fun r => by
    rw [map_smul, map_one, smul_eq_mul, mul_one]
  have hg : ∀ r : R, IsIdempotentElem r → r ≠ 0 → r • (1 : A) ∈ grouplikes 𝒜 Δ := by
    intro r hr hr0
    refine ⟨Submodule.smul_mem _ _ (SetLike.one_mem_graded 𝒜), fun h => hr0 ?_, ?_⟩
    · rw [← hε r, h, map_zero]
    · rw [map_smul, hΔ1, TensorProduct.smul_tmul_smul, hr.eq]
  have h1 : (1 : A) ∈ grouplikes 𝒜 Δ := by
    simpa using hg 1 IsIdempotentElem.one one_ne_zero
  have hge := hg e he he0
  have hne : (⟨e • (1 : A), hge⟩ : grouplikes 𝒜 Δ) ≠ ⟨1, h1⟩ := fun h =>
    he1 (by simpa [hε] using congrArg (fun x : grouplikes 𝒜 Δ => H.counit x.1) h)
  have hdisj := hint.submodule_iSupIndep.pairwiseDisjoint hne
  have m1 : e • (1 : A) ∈ component 𝒜 Δ (e • 1) :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have m2 : e • (1 : A) ∈ component 𝒜 Δ 1 :=
    Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact hge.2.1 (Submodule.disjoint_def.mp hdisj _ m1 m2)

/-- `ℚ` has no idempotents other than `0` and `1`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem isIdempotentElem_rat (e : ℚ) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.mp he

open GradedQuasiHopfAlgebra.Sanity

local notation "Λ" => ExteriorAlgebra ℚ ℚ

/-- The only grouplike element of `Λ_ℚ(x)` is `1`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem exteriorRat_grouplikes :
    grouplikes (fun i : ℕ => ⋀[ℚ]^i ℚ)
      (GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) exteriorRatComul) = {1} := by
  ext g
  refine ⟨fun ⟨hg0, hg, hΔ⟩ => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := exteriorRat_mem_zero hg0
    have h := congrArg (fun t => TensorProduct.lid ℚ Λ
      ((ExteriorAlgebra.algebraMapInv : Λ →ₐ[ℚ] ℚ).toLinearMap.rTensor Λ t)) hΔ
    have hr : r ≠ 0 := fun h0 => hg (by rw [h0, map_zero])
    have h' := exteriorRat.lid_rTensor_counit (algebraMap ℚ Λ r)
    change TensorProduct.lid ℚ Λ ((ExteriorAlgebra.algebraMapInv : Λ →ₐ[ℚ] ℚ).toLinearMap.rTensor Λ
      (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul (algebraMap ℚ Λ r))) = _ at h'
    rw [h', LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, ← map_mul]
      at h
    have := ExteriorAlgebra.algebraMap_leftInverse (R := ℚ) (M := ℚ) |>.injective h
    have h1 : r = 1 := by
      have : r * (r - 1) = 0 := by rw [mul_sub, mul_one, ← this, sub_self]
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hr
      · exact sub_eq_zero.mp h0
    rw [h1, map_one]; rfl
  · rintro rfl
    refine ⟨SetLike.one_mem_graded _, fun h => ?_, linearComul_exteriorRat_one⟩
    have := congrArg (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := ℚ)) h
    simp at this

/-- The component of `1` in `Λ_ℚ(x)` is all of `Λ_ℚ(x)`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem exteriorRat_component_one :
    component (fun i : ℕ => ⋀[ℚ]^i ℚ)
      (GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) exteriorRatComul) 1 = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (Submodule.subset_span
    ⟨1, one_pos, exteriorRat_ι_mem s, ?_⟩))
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [linearComul_exteriorRat_ι, sub_self]
    exact zero_mem _

/-- `A ⊗ A` is the image of `⊤ ⊗ ⊤`. Catalogue: ht-def-component-hopf-algebra. -/
theorem mem_range_map_subtype_of_eq_top {p : Submodule ℚ Λ} (hp : p = ⊤) (t : Λ ⊗[ℚ] Λ) :
    t ∈ LinearMap.range (TensorProduct.map p.subtype p.subtype) := by
  subst hp
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b => exact ⟨⟨a, trivial⟩ ⊗ₜ ⟨b, trivial⟩, rfl⟩
  | add x y hx hy => exact add_mem hx hy

open Classical in
/-- `Λ_ℚ(x)` as a component Hopf algebra with a single component.
Catalogue: ht-def-component-hopf-algebra. -/
noncomputable def exteriorRatComponent :
    ComponentHopfAlgebra (fun i : ℕ => ⋀[ℚ]^i ℚ) isIdempotentElem_rat where
  toGradedQuasiHopfAlgebra := exteriorRat
  leftAntipode_eq_rightAntipode := rfl
  coassoc a := by
    obtain ⟨r, s, rfl⟩ := exteriorRat_exists_eq a
    change TensorProduct.assoc ℚ Λ Λ Λ
      ((GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul).rTensor Λ
      (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul _)) =
      (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul).lTensor Λ
      (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul _)
    simp only [map_add, linearComul_exteriorRat_algebraMap, linearComul_exteriorRat_ι, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, linearComul_exteriorRat_one,
      TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.assoc_tmul]
    abel
  free_zero := inferInstance
  comul_mem_component g hg x _ := by
    change g ∈ grouplikes _ (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul) at hg
    rw [exteriorRat_grouplikes, Set.mem_singleton_iff] at hg
    subst hg
    exact mem_range_map_subtype_of_eq_top exteriorRat_component_one _
  isInternal := by
    change DirectSum.IsInternal fun g : grouplikes _
      (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul) =>
        component _ (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul) g
    have h1 : (1 : Λ) ∈ grouplikes (fun i : ℕ => ⋀[ℚ]^i ℚ)
        (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul) := by
      rw [exteriorRat_grouplikes]; rfl
    have : Subsingleton (grouplikes (fun i : ℕ => ⋀[ℚ]^i ℚ)
        (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul)) := by
      rw [exteriorRat_grouplikes]; infer_instance
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton _)
      (eq_top_iff.mpr (le_iSup_of_le ⟨1, h1⟩ ?_))
    rw [exteriorRat_component_one]
  exists_inv g hg := by
    change g ∈ grouplikes _ (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul) at hg
    refine ⟨1, ?_, ?_⟩
    · change _ ∈ grouplikes _ (GradedQuasiHopfAlgebra.linearComul _ exteriorRatComul)
      rw [exteriorRat_grouplikes]; rfl
    · rw [exteriorRat_grouplikes, Set.mem_singleton_iff] at hg
      simp [hg]

/-- Degenerate case (connected): the connected Hopf algebra `Λ_ℚ(x)` is a component
Hopf algebra with `πA = {1}` and the single component `A_1 = A`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem exteriorAlgebra_rat :
    ∃ H : ComponentHopfAlgebra (fun i : ℕ => ⋀[ℚ]^i ℚ) isIdempotentElem_rat,
    grouplikes (fun i : ℕ => ⋀[ℚ]^i ℚ)
        (GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) H.comul) = {1} ∧
      component (fun i : ℕ => ⋀[ℚ]^i ℚ)
        (GradedQuasiHopfAlgebra.linearComul (fun i : ℕ => ⋀[ℚ]^i ℚ) H.comul) 1 = ⊤ :=
  ⟨exteriorRatComponent, exteriorRat_grouplikes, exteriorRat_component_one⟩

section Polynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Non-instance (`πA` is a group): the trivially graded polynomial ring `ℚ[x]` (all weights `0`)
carries no component Hopf algebra structure in which `x` is grouplike, because `x` has no
inverse. Catalogue: ht-def-component-hopf-algebra. -/
theorem not_grouplike_X (H : ComponentHopfAlgebra
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ)) isIdempotentElem_rat) :
    GradedQuasiHopfAlgebra.linearComul _ H.comul (MvPolynomial.X ()) ≠
      MvPolynomial.X () ⊗ₜ[ℚ] MvPolynomial.X () := by
  intro hX
  have hg : MvPolynomial.X () ∈ grouplikes
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (0 : Unit → ℕ))
      (GradedQuasiHopfAlgebra.linearComul _ H.comul) :=
    ⟨MvPolynomial.isWeightedHomogeneous_X ℚ (0 : Unit → ℕ) (), MvPolynomial.X_ne_zero (), hX⟩
  obtain ⟨h, -, hXh, -⟩ := H.exists_inv _ hg
  have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℚ)) hXh
  simp at this

end Polynomial

section Unit

variable (R) in
/-- The trivial grading of `R` over itself: everything in degree `0`.
Catalogue: ht-def-component-hopf-algebra. -/
def unitGrading : ℕ → Submodule R R := fun n => if n = 0 then ⊤ else ⊥

/-- The trivial grading vanishes in positive degrees.
Catalogue: ht-def-component-hopf-algebra. -/
theorem unitGrading_eq_bot {n : ℕ} (hn : n ≠ 0) : unitGrading R n = ⊥ := if_neg hn

/-- Elements of positive degree in the trivial grading are `0`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem eq_zero_of_mem_unitGrading {n : ℕ} (hn : n ≠ 0) {a : R} (ha : a ∈ unitGrading R n) :
    a = 0 := by
  rwa [unitGrading_eq_bot hn, Submodule.mem_bot] at ha

/-- The trivial grading is multiplicative. Catalogue: ht-def-component-hopf-algebra. -/
instance : SetLike.GradedMonoid (unitGrading R) where
  one_mem := by simp [unitGrading]
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp [unitGrading]
      · rw [eq_zero_of_mem_unitGrading hj hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_unitGrading hi ha, zero_mul]; exact zero_mem _

/-- `R` is the direct sum of its trivial grading.
Catalogue: ht-def-component-hopf-algebra. -/
theorem unitGrading_isInternal : DirectSum.IsInternal (unitGrading R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.mpr (le_iSup_of_le 0 (by simp [unitGrading])))
  refine iSupIndep_def.mpr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
    rw [unitGrading_eq_bot hj]
  · rw [unitGrading_eq_bot hi]; exact disjoint_bot_left

/-- `R`, trivially graded, as a graded `R`-algebra.
Catalogue: ht-def-component-hopf-algebra. -/
noncomputable instance : GradedAlgebra (unitGrading R) :=
  DirectSum.IsInternal.gradedAlgebra (R := R) (A := R) (M := unitGrading R)
    unitGrading_isInternal

/-- The coproduct `ψ r = r (1 ⊗ 1)` of the unit Hopf algebra `R`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem linearComul_unit (a : R) :
    GradedQuasiHopfAlgebra.linearComul (unitGrading R)
      (Algebra.ofId R (unitGrading R ᵍ⊗[R] unitGrading R)) a = a • ((1 : R) ⊗ₜ (1 : R)) := by
  have : a = a • (1 : R) := by rw [smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_one]
  show a • (GradedTensorProduct.of R _ _).symm (1 : unitGrading R ᵍ⊗[R] unitGrading R) = _
  rfl

/-- Over a nonzero ring without idempotents other than `0` and `1`, the only grouplike element of
the unit Hopf algebra `R` is `1`. Catalogue: ht-def-component-hopf-algebra. -/
theorem unit_grouplikes [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    grouplikes (unitGrading R) (GradedQuasiHopfAlgebra.linearComul (unitGrading R)
      (Algebra.ofId R (unitGrading R ᵍ⊗[R] unitGrading R))) = {1} := by
  ext g
  refine ⟨fun ⟨_, hg0, hΔ⟩ => ?_, ?_⟩
  · rw [linearComul_unit] at hΔ
    have h := congrArg (TensorProduct.lid R R) hΔ
    simp only [map_smul, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h
    exact (hR g h.symm).resolve_left hg0
  · rintro rfl
    refine ⟨by simp [unitGrading], one_ne_zero, ?_⟩
    rw [linearComul_unit, one_smul]

/-- The component of `1` in the unit Hopf algebra `R` is all of `R`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem unit_component_one :
    component (unitGrading R) (GradedQuasiHopfAlgebra.linearComul (unitGrading R)
      (Algebra.ofId R (unitGrading R ᵍ⊗[R] unitGrading R))) 1 = ⊤ :=
  eq_top_iff.mpr fun a _ => Submodule.mem_sup_left (by
    rw [show a = a • (1 : R) by rw [smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- `M ⊗ M` is the image of `⊤ ⊗ ⊤`. Catalogue: ht-def-component-hopf-algebra. -/
theorem mem_range_map_subtype_top {M : Type*} [AddCommGroup M] [Module R M] {p : Submodule R M}
    (hp : p = ⊤) (t : M ⊗[R] M) :
    t ∈ LinearMap.range (TensorProduct.map p.subtype p.subtype) := by
  subst hp
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b => exact ⟨⟨a, trivial⟩ ⊗ₜ ⟨b, trivial⟩, rfl⟩
  | add x y hx hy => exact add_mem hx hy

open Classical in
/-- The trivially graded unit Hopf algebra `R`, with `ψ r = r (1 ⊗ 1)`, `ε = id` and `χ = id`, as
a component Hopf algebra. Catalogue: ht-def-component-hopf-algebra. -/
noncomputable def unitComponent [Nontrivial R]
    (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ComponentHopfAlgebra (unitGrading R) hR where
  comul := Algebra.ofId R _
  counit := AlgHom.id R R
  comul_mem n a ha := by
    by_cases hn : n = 0
    · subst hn
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 0
        (Submodule.mem_iSup_of_mem rfl ?_))
      rw [linearComul_unit]
      exact Submodule.smul_mem _ _ ⟨⟨1, by simp [unitGrading]⟩ ⊗ₜ ⟨1, by simp [unitGrading]⟩, rfl⟩
    · rw [eq_zero_of_mem_unitGrading hn ha, map_zero]; exact zero_mem _
  counit_eq_zero n hn a ha := by
    rw [eq_zero_of_mem_unitGrading hn.ne' ha, map_zero]
  lid_rTensor_counit a := by
    rw [linearComul_unit, map_smul, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    simp
  rid_lTensor_counit a := by
    rw [linearComul_unit, map_smul, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    simp
  leftAntipode := LinearMap.id
  mul_leftAntipode_rTensor_comul := LinearMap.ext_ring (by
    simp [linearComul_unit])
  rightAntipode := LinearMap.id
  mul_rightAntipode_lTensor_comul := LinearMap.ext_ring (by
    simp [linearComul_unit])
  leftAntipode_eq_rightAntipode := rfl
  coassoc a := by
    simp only [linearComul_unit, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.smul_tmul', TensorProduct.assoc_tmul]
    simp only [one_smul]
  free_zero := by
    show Module.Free R (⊤ : Submodule R R)
    exact Module.Free.of_equiv Submodule.topEquiv.symm
  comul_mem_component g hg x _ := by
    rw [unit_grouplikes hR, Set.mem_singleton_iff] at hg
    subst hg
    exact mem_range_map_subtype_top unit_component_one _
  isInternal := by
    have h1 : (1 : R) ∈ grouplikes (unitGrading R) (GradedQuasiHopfAlgebra.linearComul
        (unitGrading R) (Algebra.ofId R (unitGrading R ᵍ⊗[R] unitGrading R))) := by
      rw [unit_grouplikes hR]; rfl
    have : Subsingleton (grouplikes (unitGrading R) (GradedQuasiHopfAlgebra.linearComul
        (unitGrading R) (Algebra.ofId R (unitGrading R ᵍ⊗[R] unitGrading R)))) := by
      rw [unit_grouplikes hR]; infer_instance
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton _)
      (eq_top_iff.mpr (le_iSup_of_le ⟨1, h1⟩ ?_))
    rw [unit_component_one]
  exists_inv g hg := by
    rw [unit_grouplikes hR, Set.mem_singleton_iff] at hg
    subst hg
    exact ⟨1, by rw [unit_grouplikes hR]; rfl, mul_one 1, mul_one 1⟩

/-- Degenerate case: over a nonzero commutative ring `R` without idempotents other than `0` and
`1`, the trivially graded unit Hopf algebra `R` (`ψ 1 = 1 ⊗ 1`, `ε = id`, `χ = id`) is a component
Hopf algebra with `πA = {1}`. Catalogue: ht-def-component-hopf-algebra. -/
theorem unit_ring [Nontrivial R] (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ H : ComponentHopfAlgebra (unitGrading R) hR,
      GradedQuasiHopfAlgebra.linearComul (unitGrading R) H.comul 1 = (1 : R) ⊗ₜ (1 : R) ∧
      H.counit = AlgHom.id R R ∧ H.leftAntipode = LinearMap.id ∧
      grouplikes (unitGrading R) (GradedQuasiHopfAlgebra.linearComul (unitGrading R) H.comul) =
        {1} :=
  ⟨unitComponent hR, by rw [unitComponent, linearComul_unit, one_smul], rfl, rfl,
    unit_grouplikes hR⟩

end Unit

section GroupAlgebra

/-- If `𝒜 0 = ⊤`, the component of `g` is `R g`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem component_of_zero_eq_top (h0 : 𝒜 0 = ⊤) (Δ : A →ₗ[R] A ⊗[R] A) (g : A) :
    component 𝒜 Δ g = R ∙ g := by
  refine le_antisymm (sup_le le_rfl (Submodule.span_le.mpr ?_)) le_sup_left
  rintro x ⟨n, hn, hx, -⟩
  rw [eq_bot_of_zero_eq_top h0 hn.ne', Submodule.mem_bot] at hx
  rw [hx]; exact zero_mem _

variable {k G : Type*} [Field k] [Group G]
  {𝒢 : ℕ → Submodule k (MonoidAlgebra k G)} [GradedAlgebra 𝒢]

/-- The trivially graded group algebra `k[G]`, with Mathlib's Hopf algebra structure (`ψ g = g ⊗ g`,
`ε g = 1`, `χ g = g⁻¹`), as a quasi-Hopf algebra.
Catalogue: ht-def-component-hopf-algebra. -/
noncomputable def groupAlgebraQuasiHopf (h0 : 𝒢 0 = ⊤) : GradedQuasiHopfAlgebra 𝒢 :=
  ofZeroEqTop h0 (Bialgebra.comulAlgHom k (MonoidAlgebra k G))
    (Bialgebra.counitAlgHom k (MonoidAlgebra k G))
    (fun a => by simp) (fun a => by simp)
    (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
    HopfAlgebra.mul_antipode_rTensor_comul HopfAlgebra.mul_antipode_lTensor_comul

omit [GradedAlgebra 𝒢] in
/-- The grouplike elements of `k[G]` are the elements of `G`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem groupAlgebra_grouplikes (h0 : 𝒢 0 = ⊤) :
    grouplikes 𝒢 (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap =
      Set.range (MonoidAlgebra.of k G) := by
  ext g
  rw [← MonoidAlgebra.isGroupLikeElem_iff_mem_range_of]
  refine ⟨fun ⟨_, hg0, hΔ⟩ => ⟨?_, hΔ⟩, fun hg => ⟨h0 ▸ Submodule.mem_top, hg.ne_zero,
    hg.comul_eq_tmul_self⟩⟩
  have h := Coalgebra.lTensor_counit_comul (R := k) g
  change Coalgebra.comul g = g ⊗ₜ g at hΔ
  rw [hΔ, LinearMap.lTensor_tmul] at h
  have h' := congrArg (TensorProduct.rid k (MonoidAlgebra k G)) h
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul] at h'
  have : (Coalgebra.counit g - 1 : k) • g = 0 := by rw [sub_smul, h', one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hg0)

/-- The underlying coproduct of `k[G]` is Mathlib's.
Catalogue: ht-def-component-hopf-algebra. -/
theorem groupAlgebra_linearComul (h0 : 𝒢 0 = ⊤) :
    GradedQuasiHopfAlgebra.linearComul 𝒢 (groupAlgebraQuasiHopf h0).comul =
      (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap :=
  rfl

/-- `k[G]` is the direct sum of the lines `k g`, `g ∈ G`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem groupAlgebra_isInternal (h0 : 𝒢 0 = ⊤)
    [DecidableEq (grouplikes 𝒢 (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap)] :
    DirectSum.IsInternal fun g : grouplikes 𝒢
      (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap =>
        component 𝒢 (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap g := by
  simp_rw [component_of_zero_eq_top h0]
  have hli : LinearIndepOn k id (grouplikes 𝒢
      (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap) := by
    rw [groupAlgebra_grouplikes h0]
    exact (linearIndepOn_id_range_iff (MonoidAlgebra.basis G k).injective).mpr
      (MonoidAlgebra.basis G k).linearIndependent
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LinearIndependent.iSupIndep_span_singleton hli) ?_
  rw [eq_top_iff, ← (MonoidAlgebra.basis G k).span_eq, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : MonoidAlgebra.basis G k x ∈ grouplikes 𝒢
      (Bialgebra.comulAlgHom k (MonoidAlgebra k G)).toLinearMap := by
    rw [groupAlgebra_grouplikes h0]; exact ⟨x, rfl⟩
  exact Submodule.mem_iSup_of_mem (⟨_, hx⟩ : grouplikes _ _)
    (Submodule.mem_span_singleton_self _)

open Classical in
/-- The trivially graded group algebra `k[G]` as a component Hopf algebra.
Catalogue: ht-def-component-hopf-algebra. -/
noncomputable def groupAlgebraComponent (h0 : 𝒢 0 = ⊤)
    (hR : ∀ e : k, IsIdempotentElem e → e = 0 ∨ e = 1) : ComponentHopfAlgebra 𝒢 hR where
  toGradedQuasiHopfAlgebra := groupAlgebraQuasiHopf h0
  leftAntipode_eq_rightAntipode := rfl
  coassoc a := Coalgebra.coassoc_apply a
  free_zero := inferInstance
  comul_mem_component g hg x hx := by
    rw [groupAlgebra_linearComul h0] at hg hx ⊢
    rw [component_of_zero_eq_top h0] at hx ⊢
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hΔ : Coalgebra.comul (R := k) g = g ⊗ₜ g := hg.2.2
    have hg' : g ∈ k ∙ g := Submodule.mem_span_singleton_self g
    refine ⟨c • (⟨g, hg'⟩ ⊗ₜ ⟨g, hg'⟩), ?_⟩
    change _ = Coalgebra.comul (R := k) (c • g)
    rw [map_smul, map_smul, hΔ, TensorProduct.map_tmul]; rfl
  isInternal := by
    rw [groupAlgebra_linearComul h0]
    convert groupAlgebra_isInternal h0
    rfl
  exists_inv g hg := by
    rw [groupAlgebra_linearComul h0] at hg ⊢
    rw [groupAlgebra_grouplikes h0] at hg ⊢
    obtain ⟨x, rfl⟩ := hg
    refine ⟨MonoidAlgebra.of k G x⁻¹, ⟨x⁻¹, rfl⟩, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel, map_one]
    · rw [← map_mul, inv_mul_cancel, map_one]

/-- Test (group algebras, more than one component): over a field `k`, a group algebra `k[G]`
concentrated in degree `0` (`𝒢 0 = ⊤`), with `ψ g = g ⊗ g`, is a component Hopf algebra whose
grouplike elements are exactly the elements of `G`, each with the component `k g`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem groupAlgebra (h0 : 𝒢 0 = ⊤) (hR : ∀ e : k, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ H : ComponentHopfAlgebra 𝒢 hR,
      grouplikes 𝒢 (GradedQuasiHopfAlgebra.linearComul 𝒢 H.comul) =
        Set.range (MonoidAlgebra.of k G) ∧
      ∀ x : G, component 𝒢 (GradedQuasiHopfAlgebra.linearComul 𝒢 H.comul)
        (MonoidAlgebra.of k G x) = k ∙ MonoidAlgebra.of k G x :=
  ⟨groupAlgebraComponent h0 hR, groupAlgebra_grouplikes h0,
    fun _ => component_of_zero_eq_top h0 _ _⟩

/-- Test, concrete instance: the trivially graded `ℚ[ℤ/2]` is a component Hopf algebra with the
two grouplike elements `1` and `x`, the images of `Multiplicative (ZMod 2)`.
Catalogue: ht-def-component-hopf-algebra. -/
theorem groupAlgebra_zmod_two :
    ∃ H : ComponentHopfAlgebra (trivialGrading ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
      isIdempotentElem_rat,
      grouplikes (trivialGrading ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        (GradedQuasiHopfAlgebra.linearComul _ H.comul) =
          Set.range (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2))) :=
  (groupAlgebra trivialGrading_zero isIdempotentElem_rat).imp fun _ h => h.1

end GroupAlgebra

end ComponentHopfAlgebra.Sanity

namespace StrictHSpace.Sanity

/-- Inhabitant: the unit circle `S¹ ⊂ ℂ` with complex multiplication and unit `1` is an H-space in
Hatcher's strict sense (Hatcher, *Vector Bundles and K-Theory*, §2.3, p. 59).
Catalogue: ht-def-h-space-3. -/
noncomputable def circle_prepWitness : StrictHSpace Circle :=
  StrictHSpace.ofContinuousMul Circle

/-- The unit of the inhabitant is `1 ∈ S¹`. Catalogue: ht-def-h-space-3. -/
theorem circle_prepWitness_e : circle_prepWitness.e = 1 := rfl

/-- The product of the inhabitant is complex multiplication. Catalogue: ht-def-h-space-3. -/
theorem circle_prepWitness_hmul (z w : Circle) : circle_prepWitness.hmul (z, w) = z * w := rfl

/-- The inhabitant is not degenerate: `S¹` has two distinct points, `1` and `-1 = exp(πi)`.
Catalogue: ht-def-h-space-3. -/
theorem circle_prepWitness_nontrivial : Nontrivial Circle :=
  ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this⟩⟩

end StrictHSpace.Sanity

namespace IsTopologicalGroup.Sanity

/-- Agreement: Mathlib's `IsTopologicalGroup G` holds exactly when the multiplication
`μ : G × G → G, μ(g, h) = gh` and the inversion `ι : G → G, ι(g) = g⁻¹` are both continuous, the
source's definition of a topological group. Catalogue: ht-def-topological-group. -/
theorem isTopologicalGroup_iff_continuous_mul_inv (G : Type*) [TopologicalSpace G] [Group G] :
    IsTopologicalGroup G ↔
      Continuous (fun p : G × G => p.1 * p.2) ∧ Continuous (fun g : G => g⁻¹) :=
  ⟨fun _ => ⟨continuous_mul, continuous_inv⟩, fun ⟨hm, hi⟩ =>
    { toContinuousMul := ⟨hm⟩, toContinuousInv := ⟨hi⟩ }⟩

end IsTopologicalGroup.Sanity

