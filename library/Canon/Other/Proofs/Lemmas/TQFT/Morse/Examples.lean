import Canon.Other.Proofs.Lemmas.Category.Frobenius.ExampleTriples
import Canon.Other.Proofs.Lemmas.Category.Frobenius.OfAlgebra
import Canon.Other.Proofs.Lemmas.Manifold.Disc.DoubleWell
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.TQFT.LabelledTensor
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Examples for subdivisions and elementary slabs

Functions on the line and on the disc, small finite spaces, and the
field of rational numbers as a Frobenius algebra.
-/

namespace Canon.MorseExample

noncomputable section

open CategoryTheory MonoidalCategory Set Canon.TQFT Canon.Manifold
open scoped TensorProduct MonObj ComonObj _root_.Manifold ContDiff

universe u v

/-! ### Functions on the line -/

theorem isCriticalPoint_iff {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ f' x = 0 := by
  rw [IsCriticalPoint, and_iff_right (h x).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    (h x).hasFDerivAt.fderiv]
  exact ⟨fun h0 => (one_smul ℝ (f' x)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ)),
    fun h0 => ContinuousLinearMap.ext fun t => by simp [h0]; rfl⟩

/-- A cubic with critical values `1/4` and `3/4`. -/
def cubic (x : ℝ) : ℝ := (x ^ 3 - 3 * x + 4) / 8

theorem cubic_critical (x : ℝ) : IsCriticalPoint 𝓘(ℝ, ℝ) cubic x ↔ x = 1 ∨ x = -1 := by
  rw [isCriticalPoint_iff (f' := fun x => (3 * x ^ 2 - 3) / 8) fun y => by
    simpa using! (((hasDerivAt_pow 3 y).sub ((hasDerivAt_id y).const_mul 3)).add_const
      (4 : ℝ)).div_const 8]
  constructor
  · intro h
    have h2 : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

theorem cubic_one : cubic 1 = 1 / 4 := by norm_num [cubic]

theorem cubic_neg_one : cubic (-1) = 3 / 4 := by norm_num [cubic]

/-- A quintic with critical values `1/4`, `1/2` and `3/4`. -/
def quintic (x : ℝ) : ℝ := 1 / 2 + 15 / 8 * (x ^ 5 / 5 - x ^ 3 / 3)

theorem quintic_critical (x : ℝ) :
    IsCriticalPoint 𝓘(ℝ, ℝ) quintic x ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [isCriticalPoint_iff (f' := fun x => 15 / 8 * (x ^ 4 - x ^ 2)) fun y => by
    show HasDerivAt (fun x => 1 / 2 + 15 / 8 * (x ^ 5 / 5 - x ^ 3 / 3)) _ y
    refine ((((hasDerivAt_pow 5 y).div_const 5).sub ((hasDerivAt_pow 3 y).div_const 3)).const_mul
      (15 / 8 : ℝ)).const_add (1 / 2 : ℝ) |>.congr_deriv ?_
    norm_num]
  constructor
  · intro h
    have h2 : x * x * ((x - 1) * (x + 1)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (mul_self_eq_zero.1 h3)
    · rcases mul_eq_zero.1 h3 with h3 | h3
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- A cubic with critical values `1/2` and `5`. -/
def highCubic (x : ℝ) : ℝ := 9 / 8 * (x ^ 3 - 3 * x) + 11 / 4

theorem highCubic_critical (x : ℝ) : IsCriticalPoint 𝓘(ℝ, ℝ) highCubic x ↔ x = 1 ∨ x = -1 := by
  rw [isCriticalPoint_iff (f' := fun x => 9 / 8 * (3 * x ^ 2 - 3)) fun y => by
    show HasDerivAt (fun x => 9 / 8 * (x ^ 3 - 3 * x) + 11 / 4) _ y
    simpa using! (((hasDerivAt_pow 3 y).sub ((hasDerivAt_id y).const_mul 3)).const_mul
      (9 / 8 : ℝ)).add_const (11 / 4 : ℝ)]
  constructor
  · intro h
    have h2 : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-! ### Components -/

section Components

variable {M : Type*} [TopologicalSpace M]

theorem componentCount_of_connected [ConnectedSpace M] : componentCount M = 1 := by
  have : Nonempty (ConnectedComponents M) :=
    ⟨ConnectedComponents.mk (Classical.arbitrary M)⟩
  exact Nat.card_unique

theorem componentCount_of_isEmpty [IsEmpty M] : componentCount M = 0 := by
  have : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  exact Nat.card_of_isEmpty

theorem finite_of_connected [ConnectedSpace M] : Finite (ConnectedComponents M) :=
  Finite.of_subsingleton

theorem finite_of_isEmpty [IsEmpty M] : Finite (ConnectedComponents M) :=
  have : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  inferInstance

theorem componentCount_bool : componentCount Bool = 2 :=
  (Nat.card_congr (Equiv.ofBijective (ConnectedComponents.mk : Bool → ConnectedComponents Bool)
    ⟨fun a b h => by
      simpa [connectedComponent_eq_singleton] using
        (ConnectedComponents.coe_eq_coe'.1 h : a ∈ connectedComponent b),
      ConnectedComponents.surjective_coe⟩)).symm.trans (by simp)

theorem componentCount_unit : componentCount Unit = 1 :=
  componentCount_of_connected

end Components

/-! ### Maps of labelled tensors -/

section Maps

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
  {M N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

/-- A map of labelled tensors with prescribed local form. -/
theorem exists_padded_map {r p q : ℕ} (hM : componentCount M = r + p)
    (hN : componentCount N = r + q) (op : ⨂[k]^p V →ₗ[k] ⨂[k]^q V) (φ : Labelling M)
    (ψ : Labelling N) :
    ∃ U : labelledTensor k V M →ₗ[k] labelledTensor k V N,
      ∀ a, (U a).1 ψ = TensorPower.cast k V hN.symm
        (TensorPower.mulEquiv (LinearMap.lTensor (⨂[k]^r V) op
          (TensorPower.mulEquiv.symm (TensorPower.cast k V hM (a.1 φ))))) :=
  ⟨(labelledTensor.evalEquiv ψ).symm.toLinearMap ∘ₗ (TensorPower.cast k V hN.symm).toLinearMap ∘ₗ
      TensorPower.mulEquiv.toLinearMap ∘ₗ LinearMap.lTensor (⨂[k]^r V) op ∘ₗ
      TensorPower.mulEquiv.symm.toLinearMap ∘ₗ (TensorPower.cast k V hM).toLinearMap ∘ₗ
      (labelledTensor.evalEquiv φ).toLinearMap,
    fun _ => (labelledTensor.evalEquiv ψ).apply_symm_apply _⟩

end Maps

/-! ### The rationals -/

/-- The rationals as a commutative Frobenius algebra. -/
def rationals : CommFrobeniusAlgebra ℚ :=
  ⟨FrobeniusAlgebra.ofTriple (Examples.Frobenius.scaledPair (1 : ℚˣ)),
    ⟨ModuleCat.hom_ext (TensorProduct.ext' fun (a b : ℚ) => mul_comm b a)⟩⟩

/-- Rational labelled tensors are not all their own negatives. -/
theorem exists_ne_neg (M : Type v) [TopologicalSpace M] [Finite (ConnectedComponents M)] :
    ∃ a : labelledTensor ℚ rationals.obj.X M, -a ≠ a := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (Labelling M))
  let a : labelledTensor ℚ ℚ M :=
    (labelledTensor.evalEquiv φ).symm (PiTensorProduct.tprod ℚ fun _ => (1 : ℚ))
  refine ⟨a, fun h => ?_⟩
  have h' : -a = a := h
  let f : labelledTensor ℚ ℚ M →ₗ[ℚ] ℚ :=
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin (componentCount M)) ℚ) ∘ₗ
      (labelledTensor.evalEquiv φ).toLinearMap
  have h₁ : f a = 1 := by simp [f, a]
  have h₂ := congrArg f h'
  rw [map_neg, h₁] at h₂
  norm_num at h₂

/-- The square of the rationals with counit the sum of the coordinates. -/
def rationalPairTriple : FrobeniusTriple ℚ (ℚ × ℚ) where
  counit := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  copairing := ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) + ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)
  central a := by
    have h₁ : a * (1, 0) = a.1 • ((1, 0) : ℚ × ℚ) := by ext <;> simp
    have h₂ : a * (0, 1) = a.2 • ((0, 1) : ℚ × ℚ) := by ext <;> simp
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      mul_comm _ a, h₁, h₂, TensorProduct.smul_tmul]
  counit_left := by simp
  counit_right := by simp

/-- The square of the rationals as a commutative Frobenius algebra. -/
def rationalPair : CommFrobeniusAlgebra ℚ :=
  ⟨FrobeniusAlgebra.ofTriple rationalPairTriple,
    ⟨ModuleCat.hom_ext (TensorProduct.ext' fun (a b : ℚ × ℚ) => mul_comm b a)⟩⟩

/-- A homeomorphism which moves a component moves some tensor of the square of the rationals. -/
theorem exists_mapHomeomorph_ne {M : Type} [TopologicalSpace M] [Finite (ConnectedComponents M)]
    (σ : M ≃ₜ M) {x : M}
    (h : (ConnectedComponents.mk (σ x) : ConnectedComponents M) ≠ ConnectedComponents.mk x) :
    ∃ a : labelledTensor ℚ rationalPair.obj.X M, labelledTensor.mapHomeomorph σ a ≠ a := by
  classical
  obtain ⟨φ⟩ := (inferInstance : Nonempty (Labelling M))
  let ψ := Labelling.pull σ φ
  let i := φ.symm (ConnectedComponents.mk (σ x))
  have hi : ψ i ≠ φ i := by
    have h1 : ψ i = ConnectedComponents.mk x := by
      show (Labelling.componentsEquiv σ).symm (φ (Fin.cast (Labelling.componentCount_eq σ) i)) = _
      rw [Equiv.symm_apply_eq]
      simp [i]
      rfl
    rw [h1, Equiv.apply_symm_apply]
    exact h.symm
  let f : Fin (componentCount M) → ℚ × ℚ := fun j => if j = i then (1, 0) else (0, 1)
  let G : ⨂[ℚ]^(componentCount M) (ℚ × ℚ) →ₗ[ℚ] ℚ :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin (componentCount M)) ℚ).compLinearMap
      fun j => if j = i then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ)
  let a : labelledTensor ℚ (ℚ × ℚ) M :=
    (labelledTensor.evalEquiv ψ).symm (PiTensorProduct.tprod ℚ f)
  refine ⟨a, fun ha => ?_⟩
  have ha' : labelledTensor.mapHomeomorph σ a = a := ha
  have h₁ : (labelledTensor.mapHomeomorph σ a).1 φ = PiTensorProduct.tprod ℚ f := by
    show TensorPower.cast ℚ (ℚ × ℚ) _ (a.1 ψ) = _
    rw [TensorPower.cast_refl]
    exact (labelledTensor.evalEquiv ψ).apply_symm_apply _
  have h₂ : a.1 φ = PiTensorProduct.tprod ℚ fun j => f ((ψ.change φ).symm j) := by
    rw [labelledTensor.apply_eq_reindex a ψ φ,
      show a.1 ψ = PiTensorProduct.tprod ℚ f from
        (labelledTensor.evalEquiv (k := ℚ) (A := ℚ × ℚ) ψ).apply_symm_apply
          (PiTensorProduct.tprod ℚ f),
      PiTensorProduct.reindex_tprod]
  rw [ha', h₂] at h₁
  have h₃ := congrArg G h₁
  have hone : G (PiTensorProduct.tprod ℚ f) = 1 := by
    simp only [G, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    exact Finset.prod_eq_one fun j _ => by by_cases hj : j = i <;> simp [f, hj]
  have hzero : G (PiTensorProduct.tprod ℚ fun j => f ((ψ.change φ).symm j)) = 0 := by
    simp only [G, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : (ψ.change φ).symm i ≠ i := fun e => by
      have : ψ.symm (φ i) = i := e
      exact hi ((Equiv.symm_apply_eq ψ).1 this).symm
    show (if i = i then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ)
      (if (ψ.change φ).symm i = i then (1, 0) else (0, 1)) = 0
    rw [if_pos rfl, if_neg hne]
    rfl
  rw [hone, hzero] at h₃
  exact zero_ne_one h₃

/-! ### The disc -/

section Disc

open CollaredDisc

theorem connectedSpace_disc : ConnectedSpace CollaredDisc := by
  have h : IsConnected {z : ℂ | ‖z‖ ≤ 1} := by
    have : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext z
      simp
    rw [this]
    exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  exact isConnected_iff_connectedSpace.1 h

theorem connectedSpace_disc_slab {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ConnectedSpace (height c ⁻¹' Icc (0 : ℝ) 1) := by
  have hu : height c ⁻¹' Icc (0 : ℝ) 1 = univ := by
    rcases hc with rfl | rfl
    · exact eq_univ_of_forall isAdaptedMorseFunction_height_one.mem_Icc
    · exact eq_univ_of_forall isAdaptedMorseFunction_height_neg_one.mem_Icc
  have := connectedSpace_disc
  rw [hu]
  exact isConnected_iff_connectedSpace.1 isConnected_univ

theorem isConnected_rim :
    IsConnected (collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0}) := by
  have h : collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0} =
      range fun z : Circle => collar (z, 0) := by
    ext q
    exact ⟨fun ⟨⟨z, s⟩, hs, hq⟩ => ⟨z, by subst hs; exact hq⟩,
      fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩⟩
  rw [h]
  exact isConnected_range (isOpenEmbedding_collar.continuous.comp (by fun_prop))

/-- The height with a jump at the centre. -/
def jump (z : CollaredDisc) : ℝ := if val z = 0 then 3 / 4 else height 1 z

/-- The jumping height is not continuous at the centre. -/
theorem not_continuousAt_jump {z : CollaredDisc} (hz : val z = 0) : ¬ ContinuousAt jump z := by
  intro hc
  let s : ℕ → CollaredDisc := fun n => ⟨((1 / (n + 1) : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hs : Filter.Tendsto (fun n : ℕ => val (s n)) Filter.atTop (nhds 0) := by
    have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact this
  have hs' : Filter.Tendsto s Filter.atTop (nhds z) := tendsto_subtype_rng.2
    (show Filter.Tendsto (fun n => val (s n)) Filter.atTop (nhds (val z)) by rw [hz]; exact hs)
  have h₁ := hc.tendsto.comp hs'
  have h₂ : Filter.Tendsto (jump ∘ s) Filter.atTop (nhds (1 / 2)) := by
    have h0 : jump ∘ s = fun n => height 1 (s n) := funext fun n =>
      if_neg (Complex.ofReal_ne_zero.2 (by positivity))
    rw [h0]
    have := (((hs.norm.pow 2).const_mul 1).const_add 1).div_const 2
    simpa [height] using this
  have := tendsto_nhds_unique h₁ h₂
  norm_num [jump, hz] at this

/-- The jumping height has no critical point. -/
theorem not_isCriticalPoint_jump (z : CollaredDisc) :
    ¬ IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) jump z := by
  rintro ⟨hd, h0⟩
  by_cases hz : val z = 0
  · exact not_continuousAt_jump hz hd.continuousAt
  · have he : jump =ᶠ[nhds z] height 1 := by
      have : ∀ᶠ w in nhds z, val w ≠ 0 :=
        contMDiff_val.continuous.continuousAt.eventually_ne hz
      filter_upwards [this] with w hw using if_neg hw
    refine hz ((isCriticalPoint_height_iff one_ne_zero).1 ⟨he.mdifferentiableAt_iff.1 hd, ?_⟩)
    exact (he.mfderiv_eq).symm.trans h0

/-- The jump stays away from the ends. -/
theorem jump_levels : jump ⁻¹' {(0 : ℝ)} = ∅ ∧
    jump ⁻¹' {(1 : ℝ)} = collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0} ∧
    jump ⁻¹' Icc (0 : ℝ) 1 = univ := by
  have h := isAdaptedMorseFunction_height_one
  refine ⟨eq_empty_of_forall_notMem fun z hz => ?_, ?_, eq_univ_of_forall fun z => ?_⟩
  · by_cases hv : val z = 0
    · norm_num [jump, hv] at hz
    · exact notMem_empty z (h.preimage_zero ▸ (if_neg hv).symm.trans hz)
  · ext z
    rw [← h.preimage_one]
    by_cases hv : val z = 0
    · norm_num [jump, hv, height]
    · simp [jump, hv]
  · by_cases hv : val z = 0
    · norm_num [jump, hv]
    · show jump z ∈ Icc (0 : ℝ) 1
      rw [jump, if_neg hv]
      exact h.mem_Icc z

end Disc

end

end Canon.MorseExample
