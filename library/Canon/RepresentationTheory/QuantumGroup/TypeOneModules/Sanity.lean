import Canon.RepresentationTheory.QuantumGroup.TypeOneModules
import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.Data.Complex.Basic

noncomputable section

namespace QuantumGroup

namespace TypeOneSanity

/-- The Cartan matrix `(2)` of `sl₂`. -/
abbrev cartanSl2 : Matrix Unit Unit ℤ := .of fun _ _ => 2

/-- The unit `2 ∈ ℂˣ`, not a root of unity. -/
abbrev qTwoC : ℂˣ := Units.mk0 2 two_ne_zero

/-- The images of the generators on a line: `E, F ↦ 0`, `K^{±1} ↦ s`. -/
def lineGen (s : ℂ) : Gen Unit → ℂ
  | .E _ => 0
  | .F _ => 0
  | .K _ => s
  | .Kinv _ => s

/-- For `s² = 1`, the character of `U_q(sl₂)` at `q = 2` with `E, F ↦ 0`, `K^{±1} ↦ s`. -/
def lineAlg (s : ℂ) (hs : s * s = 1) : UqAt cartanSl2 1 qTwoC →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (lineGen s), fun x y r => by
    cases r <;> first
      | exact (‹_ ≠ _› (Subsingleton.elim _ _)).elim
      | simp [lineGen, hs]⟩

theorem lineAlg_K (s : ℂ) (hs : s * s = 1) (i : Unit) :
    lineAlg s hs (UqAt.gen cartanSl2 1 qTwoC (.K i)) = s := by
  simp [lineAlg, UqAt.gen, lineGen]

theorem neg_one_mul_neg_one_complex : (-1 : ℂ) * -1 = 1 := by norm_num

/-- The trivial line: `E, F ↦ 0`, `K ↦ 1`. -/
abbrev trivialLine : Module (UqAt cartanSl2 1 qTwoC) ℂ :=
  Module.compHom ℂ (lineAlg 1 (one_mul 1)).toRingHom

/-- The sign line: `E, F ↦ 0`, `K ↦ -1`. -/
abbrev signLine : Module (UqAt cartanSl2 1 qTwoC) ℂ :=
  Module.compHom ℂ (lineAlg (-1) neg_one_mul_neg_one_complex).toRingHom

/-- `2^m ≠ -1` in `ℂ` for every integer `m`. -/
theorem two_zpow_ne_neg_one (m : ℤ) : (2 : ℂ) ^ m ≠ -1 := by
  intro h
  have h' : (((2 : ℝ) ^ m : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; exact h
  replace h' := Complex.ofReal_injective h'
  have := zpow_pos (two_pos : (0 : ℝ) < 2) m
  linarith

end TypeOneSanity

namespace TypeOneSanity

/-- The trivial line (`E, F ↦ 0`, `K ↦ 1`) is of type 1: every vector has weight `0`.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
theorem isTypeOne_trivialLine :
    letI := trivialLine; UqAt.IsTypeOne cartanSl2 1 qTwoC ℂ := by
  refine eq_top_iff.2 fun v _ => Submodule.subset_span ⟨0, fun i => ?_⟩
  change lineAlg 1 _ (UqAt.gen _ _ _ (.K i)) * v = lineAlg 1 _ (algebraMap ℂ _ _) * v
  rw [lineAlg_K, AlgHom.commutes]
  simp

/-- On the sign line (`E, F ↦ 0`, `K ↦ -1`) the only integral weight vector is `0`: `-v = 2^m v`
forces `v = 0`.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
theorem signLine_weightVectors :
    (letI := signLine; UqAt.weightVectors cartanSl2 1 qTwoC ℂ) = {0} := by
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h := hm ()
    change lineAlg (-1) _ (UqAt.gen _ _ _ (.K ())) * v =
      lineAlg (-1) _ (algebraMap ℂ _ _) * v at h
    rw [lineAlg_K, AlgHom.commutes] at h
    by_contra hv
    have h2 := mul_right_cancel₀ hv h
    simp only [Pi.one_apply, pow_one, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact two_zpow_ne_neg_one _ h2.symm
  · rintro rfl
    exact ⟨0, fun _ => by simp⟩

/-- The sign line is not of type 1: its integral weight vectors span `0`, not `ℂ`.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
theorem not_isTypeOne_signLine :
    (letI := signLine; ¬ UqAt.IsTypeOne cartanSl2 1 qTwoC ℂ) ∧
      (letI := signLine; Submodule.span ℂ (UqAt.weightVectors cartanSl2 1 qTwoC ℂ)) = ⊥ := by
  have hspan :
      (letI := signLine; Submodule.span ℂ (UqAt.weightVectors cartanSl2 1 qTwoC ℂ)) = ⊥ := by
    rw [signLine_weightVectors]
    exact Submodule.span_zero_singleton ℂ
  refine ⟨fun h => ?_, hspan⟩
  rw [UqAt.IsTypeOne, hspan] at h
  exact bot_ne_top h

end TypeOneSanity

end QuantumGroup

namespace QuantumGroup

namespace UqAt

/-- Under a scalar tower `k → U_q(𝔤) → M`, the `k`-linear span of the integral weight vectors is
everything exactly when every vector is a finite sum of integral weight vectors: `UqAt.IsTypeOne`
(a `k`-span) and `QuantumGroup.IsTypeI` (an additive closure of the same set) agree. The tower
makes the set of integral weight vectors closed under `k`-scalars, so its additive closure is
already its span.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
theorem isTypeOne_iff_isTypeI {k : Type*} [Field k] {I : Type} (A : Matrix I I ℤ)
    (d : I → ℕ) (q : kˣ) (M : Type*) [AddCommGroup M] [Module (UqAt A d q) M] [Module k M]
    [IsScalarTower k (UqAt A d q) M] :
    UqAt.IsTypeOne A d q M ↔ IsTypeI A d q M := by
  have hW : ∀ (c : k) (v : M), v ∈ weightVectors A d q M → c • v ∈ weightVectors A d q M := by
    rintro c v ⟨m, hm⟩
    refine ⟨m, fun i => ?_⟩
    rw [smul_comm _ c v, hm i, smul_comm]
  constructor
  · intro h x
    have hx : x ∈ Submodule.span k (weightVectors A d q M) := by
      rw [UqAt.IsTypeOne] at h
      rw [h]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact AddSubmonoid.subset_closure hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y hys hy =>
      clear hys
      induction hy using AddSubmonoid.closure_induction with
      | mem z hz => exact AddSubmonoid.subset_closure (hW c z hz)
      | zero => rw [smul_zero]; exact zero_mem _
      | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
  · intro h
    refine eq_top_iff.2 fun x _ => ?_
    have hx := h x
    clear ‹x ∈ ⊤›
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz

end UqAt

end QuantumGroup
