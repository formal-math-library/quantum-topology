/-
Tests for the supertrace form.
-/
import Canon.LieSuper.Classical
import Canon.LieSuper.Supertrace.Sanity
import Canon.Published2.SuperLinear.Coordinates
import Canon.Published2.SuperLinear.Hom
import Canon.Published2.SuperLinear.SupertraceForm
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super

/-!
# Tests for the supertrace form

The sign rule, the invariance and the non-degeneracy, the form of two matrices, and the values on
the basis of `gl(1|1)`.
-/

namespace Published2.SuperLinear.SupertraceFormSanity

open LieSuperalgebraB

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (part : ZMod 2 → Submodule R L) (hc : IsCompl (part 0) (part 1))

/-- Property. The form obeys the sign rule on homogeneous endomorphisms. -/
theorem supertraceForm_comm {i j : ZMod 2} {f g : Module.End R L} (hf : f ∈ homPart part part i)
    (hg : g ∈ homPart part part j) :
    supertraceForm part hc f g = (-1 : R) ^ (i.val * j.val) * supertraceForm part hc g f :=
  LieSuper.SupertraceSanity.supertrace_mul_comm_eq part hc hf hg

/-- Property. The form is invariant for the supercommutator `[f, z] = f z - (-1)^(|f||z|) z f`. -/
theorem supertraceForm_invariant {i j l : ZMod 2} {f z g : Module.End R L}
    (hf : f ∈ homPart part part i) (hz : z ∈ homPart part part j) (hg : g ∈ homPart part part l) :
    supertraceForm part hc (f * z - (-1 : R) ^ (i.val * j.val) • (z * f)) g =
      supertraceForm part hc f (z * g - (-1 : R) ^ (j.val * l.val) • (g * z)) :=
  LieSuper.SupertraceSanity.supertrace_supercommutator_mul part hc hf hz hg

/-- Property. On a finite-dimensional super vector space the form is non-degenerate. -/
theorem nondegenerate_supertraceForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : SuperVectorSpace K V) :
    (supertraceForm S.part S.isCompl).Nondegenerate := by
  let P := LieSuper.parityOperator S.part S.isCompl
  have hP : ∀ v, P (P v) = v := LinearMap.congr_fun
    (LieSuper.SupertraceSanity.parityOperator_mul_self S.part S.isCompl)
  refine ⟨fun f hf => LinearMap.ext fun v => ?_, fun g hg => LinearMap.ext fun v => ?_⟩
  · have h : P (f v) = 0 := (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ =>
      (LinearMap.trace_smulRight φ (P (f v))).symm.trans (Eq.trans
        (congrArg (LinearMap.trace K V) (LinearMap.ext fun w => by simp [P]))
        (hf (φ.smulRight v)))
    rw [← hP (f v), h, map_zero, LinearMap.zero_apply]
  · exact (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ =>
      (LinearMap.trace_smulRight (φ ∘ₗ g) v).symm.trans (Eq.trans
        (congrArg (LinearMap.trace K V) (LinearMap.ext fun w => by simp [P, hP v]))
        (hg (φ.smulRight (P v))))

/-- Link. The form of two matrices is the supertrace of their product. -/
theorem supertraceForm_toLin' {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (X Y : Matrix ι ι K) :
    supertraceForm (coordinateSpace K ε).part (coordinateSpace K ε).isCompl
      (Matrix.toLin' X) (Matrix.toLin' Y) = Matrix.supertrace ε (X * Y) := by
  have hb : ∀ a, Pi.basisFun K ι a ∈ (coordinateSpace K ε).part (ε a) := fun a b hb => by
    rw [Pi.basisFun_apply]
    exact Pi.single_eq_of_ne (fun hba => hb (by rw [hba])) _
  change LieSuper.supertrace _ _ (Matrix.toLin' X * Matrix.toLin' Y) = _
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    LieSuper.SupertraceSanity.supertrace_eq_matrix_supertrace_toMatrix _ _ _ ε hb,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

/-- Link. For `m` even and `n` odd coordinates it is the supertrace form of the matrices. -/
theorem supertraceForm_toLin'_eq_superTraceForm {K : Type*} [Field K] (m n : ℕ)
    (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) :
    supertraceForm (coordinateSpace K (blockParity (Fin m) (Fin n))).part
        (coordinateSpace K (blockParity (Fin m) (Fin n))).isCompl
      (Matrix.toLin' X) (Matrix.toLin' Y) = Matrix.superTraceForm K m n X Y := by
  rw [supertraceForm_toLin', Matrix.superTraceForm]
  simp [Matrix.supertrace, blockParity, Matrix.trace, Fintype.sum_sum_type, ZMod.val_one]

/-- Values. On `gl(1|1)` with `H = [1, 0; 0, 1]`, `G = [0, 0; 0, 1]`, `Q = [0, 0; 1, 0]` and
`Q' = [0, 1; 0, 0]`. -/
theorem supertraceForm_plane :
    let form := fun X Y => supertraceForm (coordinateSpace ℚ ![0, 1]).part
      (coordinateSpace ℚ ![0, 1]).isCompl (Matrix.toLin' X) (Matrix.toLin' Y)
    form !![1, 0; 0, 1] !![1, 0; 0, 1] = 0 ∧ form !![1, 0; 0, 1] !![0, 0; 0, 1] = -1 ∧
      form !![0, 0; 1, 0] !![0, 1; 0, 0] = -1 ∧ form !![0, 1; 0, 0] !![0, 0; 1, 0] = 1 := by
  simp [supertraceForm_toLin', Matrix.supertrace, Fin.sum_univ_two, ZMod.val_one]

end Published2.SuperLinear.SupertraceFormSanity
