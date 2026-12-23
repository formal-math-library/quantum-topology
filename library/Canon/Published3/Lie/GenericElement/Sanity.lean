import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Canon.Lie.Root.Sanity
import Canon.Published3.Lie.GenericElement

/-!
# Tests for generic elements of a Cartan subalgebra

Where the roots are real, an element is generic exactly when no root vanishes at it.  A generic
element makes exactly one of two opposite roots positive.  A diagonal matrix is generic for all
matrices of its size exactly when its entries have different real parts.  Every Cartan subalgebra of
a Lie algebra of finite dimension has a generic element.
-/

namespace Published3.LieSubalgebra.GenericElementSanity

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- Where all the roots are real, an element is generic exactly when no root vanishes at it. -/
theorem isGeneric_iff_of_im_eq_zero {x : H}
    (hx : ∀ α : Module.Dual ℂ H, H.IsRootOf ⊤ α → (α x).im = 0) :
    IsGeneric H x ↔ ∀ α : Module.Dual ℂ H, H.IsRootOf ⊤ α → α x ≠ 0 :=
  forall₂_congr fun α hα => not_congr ⟨fun h => Complex.ext h (hx α hα), fun h => by rw [h]; rfl⟩

/-- At a generic element exactly one of two opposite roots has positive real part. -/
theorem re_pos_or_re_neg_pos {x : H} (hx : IsGeneric H x) {α : Module.Dual ℂ H}
    (hα : H.IsRootOf ⊤ α) : Xor (0 < (α x).re) (0 < ((-α) x).re) := by
  rcases lt_or_gt_of_ne (hx α hα) with h | h
  · exact Or.inr ⟨by simpa using h, h.not_gt⟩
  · exact Or.inl ⟨h, by simpa using h.le⟩

/-- A Cartan subalgebra of a complex Lie algebra of finite dimension has a generic element. -/
theorem exists_isGeneric [FiniteDimensional ℂ L] [H.IsCartanSubalgebra] :
    ∃ x : H, IsGeneric H x := by
  by_contra! hx
  let p : {α : Module.Dual ℂ H // H.IsRootOf ⊤ α} → Subspace ℝ H := fun α =>
    LinearMap.ker (Complex.reLm ∘ₗ α.1.restrictScalars ℝ)
  have hfin : Finite {α : Module.Dual ℂ H // H.IsRootOf ⊤ α} := by
    choose χ hχ using fun α : {α : Module.Dual ℂ H // H.IsRootOf ⊤ α} => α.2.exists_weight
    refine Finite.of_injective χ fun α β h => Subtype.ext <| LinearMap.ext fun x => ?_
    rw [← (hχ α).2, ← (hχ β).2, h]
  obtain ⟨α, hα⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) <|
    Set.eq_univ_of_forall fun x => by
      have h := hx x
      simp only [IsGeneric, not_forall, not_not] at h
      obtain ⟨α, hα, h0⟩ := h
      exact Set.mem_iUnion.2 ⟨⟨α, hα⟩, h0⟩
  refine α.2.1 (LinearMap.ext fun x => ?_)
  have h1 : ∀ y : H, (α.1 y).re = 0 := fun y => by
    have h2 : y ∈ p α := hα ▸ Submodule.mem_top
    exact h2
  have h2 := h1 (Complex.I • x)
  refine Complex.ext (h1 x) ?_
  simpa using h2

end General

/-- A diagonal matrix is generic for all matrices of its size exactly when the real parts of its
entries are different. -/
theorem isGeneric_isDiag_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H : LieSubalgebra ℂ (Matrix n n ℂ)} (hH : ∀ A : Matrix n n ℂ, A ∈ H ↔ A.IsDiag) (x : H) :
    IsGeneric H x ↔ Function.Injective fun i => ((x : Matrix n n ℂ) i i).re := by
  have hlie : ∀ (h : H) (e : Matrix n n ℂ) (i j : n), ⁅(h : Matrix n n ℂ), e⁆ i j =
      ((h : Matrix n n ℂ) i i - (h : Matrix n n ℂ) j j) * e i j := fun h e i j => by
    rw [← ((hH _).1 h.2).diagonal_diag, Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
    ring
  constructor
  · intro hx i j hij
    by_contra hne
    let α : Module.Dual ℂ H :=
      (Matrix.entryLinearMap ℂ ℂ i i - Matrix.entryLinearMap ℂ ℂ j j) ∘ₗ H.toSubmodule.subtype
    have hα : ∀ h : H, α h = (h : Matrix n n ℂ) i i - (h : Matrix n n ℂ) j j := fun _ => rfl
    refine hx α ⟨fun h0 => ?_, Matrix.single i j 1, trivial, ?_, fun h => ?_⟩ ?_
    · have h1 := hα ⟨Matrix.diagonal (Pi.single i 1), (hH _).2 (Matrix.isDiag_diagonal _)⟩
      simp [h0, Ne.symm hne] at h1
    · intro h1
      simpa using congrFun (congrFun h1 i) j
    · ext k l
      rw [hlie, Matrix.smul_apply, hα, smul_eq_mul]
      by_cases hk : i = k ∧ j = l
      · rw [hk.1, hk.2]
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ hk, mul_zero, mul_zero]
    · rw [hα, Complex.sub_re, sub_eq_zero]
      exact hij
  · rintro hx α ⟨h0, e, -, he, h⟩ hre
    obtain ⟨i, j, hij⟩ : ∃ i j, e i j ≠ 0 := by
      by_contra! h1
      exact he (Matrix.ext h1)
    have hα : ∀ y : H, α y = (y : Matrix n n ℂ) i i - (y : Matrix n n ℂ) j j := fun y => by
      have h1 := congrFun (congrFun (h y) i) j
      rw [hlie] at h1
      exact (mul_right_cancel₀ hij h1).symm
    rw [hα, Complex.sub_re, sub_eq_zero] at hre
    have hij' := hx hre
    exact h0 (LinearMap.ext fun y => by rw [hα, hij', sub_self, LinearMap.zero_apply])

end Published3.LieSubalgebra.GenericElementSanity
