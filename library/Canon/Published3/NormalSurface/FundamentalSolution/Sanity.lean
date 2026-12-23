import Canon.NormalSurface.Cone
import Canon.Published3.NormalSurface.FundamentalSolution
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.WellFoundedSet

/-!
# Tests for fundamental solutions

* The minimal Hilbert basis consists of the irreducible elements of the monoid of solutions, which
  are the minimal nonzero solutions for the componentwise order.  It is finite and generates the
  monoid.  For the equation `x + y = 2 z` its elements are `(2, 0, 1)`, `(0, 2, 1)` and `(1, 1, 1)`.
* A fundamental solution is a nonzero admissible vector which is not the sum of two others.  If `x`
  and `y` exclude each other, the fundamental solutions of this equation are the first two vectors.
-/

namespace Published3.NormalSurface

open Matrix

variable {m n : Type*} [Fintype n] (A : Matrix m n ℤ)

/-- The monoid of the solutions in natural numbers. -/
def solutions : AddSubmonoid (n → ℕ) where
  carrier := {v | A *ᵥ (fun i => (v i : ℤ)) = 0}
  zero_mem' := by
    change A *ᵥ (fun i => ((0 : ℕ) : ℤ)) = 0
    exact (congrArg (A *ᵥ ·) (by simp [Pi.zero_def])).trans (mulVec_zero A)
  add_mem' {v w} hv hw := by
    change A *ᵥ (fun i => ((v i + w i : ℕ) : ℤ)) = 0
    rw [show (fun i => ((v i + w i : ℕ) : ℤ)) = (fun i => (v i : ℤ)) + fun i => (w i : ℤ) by
      ext i; simp, mulVec_add, hv, hw, add_zero]

variable {A}

/-- A difference of solutions with natural entries is a solution. -/
theorem sub_mem_solutions {v w : n → ℕ} (hv : v ∈ solutions A) (hw : w ∈ solutions A) (h : w ≤ v) :
    v - w ∈ solutions A := by
  change A *ᵥ (fun i => ((v i - w i : ℕ) : ℤ)) = 0
  rw [show (fun i => ((v i - w i : ℕ) : ℤ)) = (fun i => (v i : ℤ)) - fun i => (w i : ℤ) by
    ext i; simp [Nat.cast_sub (h i)], mulVec_sub, hv, hw, sub_zero]

/-- The minimal Hilbert basis consists of the minimal nonzero solutions for the componentwise
order. -/
theorem isHilbertBasisElement_iff_minimal {v : n → ℕ} :
    IsHilbertBasisElement A v ↔ Minimal (fun w => w ∈ solutions A ∧ w ≠ 0) v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun w ⟨hw, hw0⟩ hwv => ?_⟩
    have h := (h3 w (v - w) hw (sub_mem_solutions h1 hw hwv)
      (add_tsub_cancel_of_le hwv).symm).resolve_left hw0
    exact tsub_eq_zero_iff_le.mp h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun v₁ v₂ hv₁ hv₂ h => or_iff_not_imp_left.mpr fun hne => ?_⟩
    have h4 := h3 ⟨hv₁, hne⟩ (h ▸ le_self_add)
    rw [h, add_le_iff_nonpos_right] at h4
    exact le_antisymm h4 (zero_le)

/-- The minimal Hilbert basis consists of the irreducible elements of the monoid of solutions. -/
theorem isHilbertBasisElement_iff_addIrreducible (v : solutions A) :
    IsHilbertBasisElement A (v : n → ℕ) ↔ AddIrreducible v := by
  have hu : ∀ w : solutions A, IsAddUnit w ↔ (w : n → ℕ) = 0 := fun w =>
    ⟨fun h => isAddUnit_iff_eq_zero.mp (h.map (solutions A).subtype),
      fun h => (show w = 0 from Subtype.ext h) ▸ isAddUnit_zero⟩
  rw [addIrreducible_iff, hu]
  refine ⟨fun h => ⟨h.2.1, fun a b hab => ?_⟩, fun h => ⟨v.2, h.1, fun a b ha hb hab => ?_⟩⟩
  · rw [hu, hu]
    exact h.2.2 a b a.2 b.2 (congrArg Subtype.val hab)
  · exact (h.2 (show v = (⟨a, ha⟩ : solutions A) + ⟨b, hb⟩ from Subtype.ext hab)).imp
      (hu ⟨a, ha⟩).mp (hu ⟨b, hb⟩).mp

variable (A) in
/-- The minimal Hilbert basis is finite. -/
theorem finite_isHilbertBasisElement : {v | IsHilbertBasisElement A v}.Finite := by
  refine WellQuasiOrderedLE.finite_of_isAntichain fun v hv w hw hne hle => hne ?_
  exact le_antisymm hle
    ((isHilbertBasisElement_iff_minimal.mp hw).2 (isHilbertBasisElement_iff_minimal.mp hv).1 hle)

variable (A) in
/-- Every solution is a sum of elements of the minimal Hilbert basis. -/
theorem closure_isHilbertBasisElement :
    AddSubmonoid.closure {v | IsHilbertBasisElement A v} = solutions A := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun v hv => hv.1) fun v hv => ?_
  induction hs : ∑ i, v i using Nat.strong_induction_on generalizing v with
  | _ s ih =>
    by_cases h0 : v = 0
    · exact h0 ▸ zero_mem _
    by_cases hf : IsHilbertBasisElement A v
    · exact AddSubmonoid.subset_closure hf
    have h : ∃ v₁ v₂ : n → ℕ, v₁ ∈ solutions A ∧ v₂ ∈ solutions A ∧ v = v₁ + v₂ ∧ v₁ ≠ 0 ∧
        v₂ ≠ 0 := by
      by_contra! hc
      exact hf ⟨hv, h0, fun v₁ v₂ h₁ h₂ h => or_iff_not_imp_left.mpr (hc v₁ v₂ h₁ h₂ h)⟩
    obtain ⟨v₁, v₂, h₁, h₂, rfl, hn₁, hn₂⟩ := h
    have hpos : ∀ w : n → ℕ, w ≠ 0 → 0 < ∑ i, w i := fun w hw => by
      rw [pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
      exact fun h => hw (funext fun i => h i (Finset.mem_univ i))
    have hsum : ∑ i, (v₁ + v₂) i = ∑ i, v₁ i + ∑ i, v₂ i := Finset.sum_add_distrib
    have hp₁ := hpos v₁ hn₁
    have hp₂ := hpos v₂ hn₂
    exact add_mem (ih (∑ i, v₁ i) (by omega) v₁ h₁ rfl) (ih (∑ i, v₂ i) (by omega) v₂ h₂ rfl)

/-- A minimal vertex solution of the cone of the nonnegative real solutions belongs to the minimal
Hilbert basis. -/
theorem isHilbertBasisElement_of_isMinimalVertexSolution {C : PointedCone ℝ (n → ℝ)}
    (hC : ∀ x, x ∈ C ↔ 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x = 0) {v : n → ℕ}
    (hv : _root_.NormalSurface.IsMinimalVertexSolution C fun i => (v i : ℤ)) :
    IsHilbertBasisElement A v := by
  have hmem : ∀ w : n → ℕ, (fun i => ((w i : ℤ) : ℝ)) ∈ C ↔ w ∈ solutions A := by
    intro w
    have h : A.map (Int.castRingHom ℝ) *ᵥ (fun i => ((w i : ℤ) : ℝ)) =
        fun i => (((A *ᵥ fun i => (w i : ℤ)) i : ℤ) : ℝ) :=
      funext fun i => ((Int.castRingHom ℝ).map_mulVec A (fun i => (w i : ℤ)) i).symm
    rw [hC, h]
    refine ⟨fun hw => funext fun i => Int.cast_eq_zero.mp (congrFun hw.2 i), fun hw => ?_⟩
    refine ⟨fun i => by simp, funext fun i => ?_⟩
    rw [show A *ᵥ (fun i => (w i : ℤ)) = 0 from hw]
    simp
  obtain ⟨h0, hF, hm⟩ := hv
  refine ⟨(hmem v).mp (hF.le (Submodule.subset_span rfl)), fun h => h0 (by simp [h, Pi.zero_def]),
    fun v₁ v₂ h₁ h₂ h => ?_⟩
  obtain ⟨k, hk⟩ := hm (fun i => (v₁ i : ℤ)) <|
    hF.mem_of_add_mem_left ((hmem v₁).mpr h₁) ((hmem v₂).mpr h₂) <|
      Submodule.subset_span (funext fun i => by simp [h])
  have hk' : ∀ i, v₁ i = k * v i := fun i => by
    have h := congrFun hk i
    rw [Pi.smul_apply, nsmul_eq_mul] at h
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact .inl (funext fun i => by simpa using hk' i)
  · refine .inr (funext fun i => ?_)
    have h3 : v i = v₁ i + v₂ i := congrFun h i
    have h4 : v i ≤ k * v i := Nat.le_mul_of_pos_left _ hpos
    have h5 := hk' i
    simp only [Pi.zero_apply]
    omega

/-- The minimal Hilbert basis for `x + y = 2 z` is `(2, 0, 1)`, `(0, 2, 1)` and `(1, 1, 1)`. -/
theorem isHilbertBasisElement_example (v : Fin 3 → ℕ) :
    IsHilbertBasisElement !![1, 1, -2] v ↔ v = ![2, 0, 1] ∨ v = ![0, 2, 1] ∨ v = ![1, 1, 1] := by
  have hsol : ∀ w : Fin 3 → ℕ, w ∈ solutions !![1, 1, -2] ↔ w 0 + w 1 = 2 * w 2 := by
    intro w
    change !![1, 1, -2] *ᵥ (fun i => (w i : ℤ)) = 0 ↔ _
    rw [funext_iff]
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    omega
  have hext : ∀ (w : Fin 3 → ℕ) a b c, w = ![a, b, c] ↔ w 0 = a ∧ w 1 = b ∧ w 2 = c := by
    intro w a b c
    simp [funext_iff, Fin.forall_fin_succ]
  have h0 : ∀ w : Fin 3 → ℕ, w = 0 ↔ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := fun w => by
    simp [funext_iff, Fin.forall_fin_succ]
  have hle : ∀ w w' : Fin 3 → ℕ, w ≤ w' ↔ w 0 ≤ w' 0 ∧ w 1 ≤ w' 1 ∧ w 2 ≤ w' 2 := fun w w' => by
    simp [Pi.le_def, Fin.forall_fin_succ]
  rw [isHilbertBasisElement_iff_minimal, hext, hext, hext]
  simp only [Minimal, hsol, hle, ne_eq, h0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have ha := h3 (y := ![2, 0, 1]) (by simp)
    have hb := h3 (y := ![0, 2, 1]) (by simp)
    have hc := h3 (y := ![1, 1, 1]) (by simp)
    simp at ha hb hc
    omega
  · intro h
    refine ⟨by omega, fun w hw hwv => by omega⟩

/-- A fundamental solution is a nonzero solution which satisfies the quadrilateral conditions and is
not the sum of two nonzero solutions that satisfy them. -/
theorem isFundamentalSolution_iff_admissible {Q : n → n → Prop} {v : n → ℕ} :
    IsFundamentalSolution A Q v ↔
      (v ∈ solutions A ∧ ∀ i j, Q i j → v i = 0 ∨ v j = 0) ∧ v ≠ 0 ∧ ∀ v₁ v₂ : n → ℕ,
        (v₁ ∈ solutions A ∧ ∀ i j, Q i j → v₁ i = 0 ∨ v₁ j = 0) →
          (v₂ ∈ solutions A ∧ ∀ i j, Q i j → v₂ i = 0 ∨ v₂ j = 0) →
            v = v₁ + v₂ → v₁ = 0 ∨ v₂ = 0 := by
  have hle : ∀ {v w : n → ℕ}, w ≤ v → (∀ i j, Q i j → v i = 0 ∨ v j = 0) →
      ∀ i j, Q i j → w i = 0 ∨ w j = 0 := fun {v w} h hv i j hij =>
    (hv i j hij).imp (fun h' => Nat.le_zero.1 ((h i).trans_eq h')) fun h' =>
      Nat.le_zero.1 ((h j).trans_eq h')
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hQ⟩
    exact ⟨⟨h1, hQ⟩, h2, fun v₁ v₂ h₁ h₂ => h3 v₁ v₂ h₁.1 h₂.1⟩
  · rintro ⟨⟨h1, hQ⟩, h2, h3⟩
    exact ⟨⟨h1, h2, fun v₁ v₂ h₁ h₂ h => h3 v₁ v₂ ⟨h₁, hle (h ▸ le_self_add) hQ⟩
      ⟨h₂, hle (h ▸ le_add_self) hQ⟩ h⟩, hQ⟩

/-- The fundamental solutions of `x + y = 2 z`, if `x` and `y` exclude each other, are `(2, 0, 1)`
and `(0, 2, 1)`. -/
theorem isFundamentalSolution_example (v : Fin 3 → ℕ) :
    IsFundamentalSolution !![1, 1, -2] (fun i j => i = 0 ∧ j = 1) v ↔
      v = ![2, 0, 1] ∨ v = ![0, 2, 1] := by
  rw [IsFundamentalSolution, isHilbertBasisElement_example]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact .inl rfl
    · exact .inr rfl
    · simpa using h 0 1 ⟨rfl, rfl⟩
  · rintro (rfl | rfl) <;> simp

end Published3.NormalSurface
