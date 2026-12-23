/-
Tests for the restriction of cones over a diagram.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Published3.InfinityCategory.ConeSlice

/-!
# Tests for `Published3.ConeSlice.restrict`

* Restriction keeps the cone point and is functorial.
* The legs of the restricted cone are the legs that end at the image of the map.
* In the nerve of a preorder the cones over a diagram are its lower bounds.  So a cone over a part
  of a diagram need not be the restriction of a cone over the diagram: `2` is below `3`, but not
  below both `1` and `3`.
-/

namespace Published3.ConeSliceSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat ConeSlice

variable {K L L' C : SSet.{u}}

/-- Property: restriction along `i` keeps the cone point, naturally in the cone. -/
theorem restrict_comp_forget (i : L ⟶ K) (p : K ⟶ C) :
    restrict i p ≫ altSliceOver.forget (i ≫ p) = altSliceOver.forget p :=
  rfl

/-- Property: restriction along the identity is the identity. -/
theorem restrict_id (p : K ⟶ C) : restrict (𝟙 K) p = 𝟙 (altSliceOver p) :=
  rfl

/-- Property: restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (j : L' ⟶ L) (i : L ⟶ K) (p : K ⟶ C) :
    restrict (j ≫ i) p = restrict i p ≫ restrict j (i ≫ p) :=
  rfl

/-- Property: let `s` be the cone given by a natural transformation `h` from a constant diagram to
`p`.  Its restriction along `i` is the cone given by the restriction of `h` along `i`. -/
theorem restrict_vertex (i : L ⟶ K) (p : K ⟶ C) (s : (altSliceOver p) _⦋0⦌) (h : K ⊗ Δ[1] ⟶ C)
    (hs : s.1.1 = snd Δ[0] K ▷ Δ[1] ≫ h) :
    ((restrict i p).app _ s).1.1 = snd Δ[0] L ▷ Δ[1] ≫ i ▷ Δ[1] ≫ h := by
  change (Δ[0] ◁ i) ▷ Δ[1] ≫ s.1.1 = _
  rw [hs, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerLeft_snd]

/-- Example: in the nerve of a preorder, there is a cone over `p` with cone point `x` exactly when
`x` is a lower bound of the diagram `p`. -/
theorem exists_forget_eq_iff {P : Type u} [Preorder P] (p : K ⟶ nerve P) (x : P) :
    (∃ s : (altSliceOver p) _⦋0⦌, (altSliceOver.forget p).app _ s = nerveEquiv.symm x) ↔
      ∀ k : K _⦋0⦌, x ≤ nerveEquiv (p.app _ k) := by
  constructor
  · rintro ⟨s, hs⟩ k
    have h := nerve_homotopy_le s.1.1 ((SSet.stdSimplex.obj₀Equiv.symm 0, k) : (Δ[0] ⊗ K) _⦋0⦌)
    rw [s.2.1, s.2.2] at h
    refine le_trans (le_of_eq ?_) h
    exact congrArg nerveEquiv (hs.symm.trans (InfinityCat.yonedaEquiv_zero s.1.2))
  · intro hx
    obtain ⟨G, h₀, h₁⟩ := exists_nerve_homotopy (fst Δ[0] K ≫ SSet.const (nerveEquiv.symm x))
      (snd Δ[0] K ≫ p) fun w ↦ hx w.2
    exact ⟨⟨⟨G, SSet.const (nerveEquiv.symm x)⟩, h₀, h₁⟩, SSet.yonedaEquiv_const _⟩

/-- Non-example: a cone over the target of a morphism need not be the restriction of a cone over the
morphism.  For `1 ≤ 3` in the natural numbers, `2` is the cone point of a cone over `3` and of no
cone over the diagram `1 ≤ 3`. -/
theorem exists_forall_restrict_ne :
    ∃ (p : Δ[1] ⟶ nerve ℕ) (s : _), ∀ t,
      (restrict (SSet.stdSimplex.δ 0) p).app (Opposite.op ⦋0⦌) t ≠ s := by
  let τ : nerve ℕ _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show 1 ≤ 3 by decide))
  let p : Δ[1] ⟶ nerve ℕ := SSet.yonedaEquiv.symm τ
  obtain ⟨s, hs⟩ := (exists_forget_eq_iff (SSet.stdSimplex.δ 0 ≫ p) 2).2 fun k ↦ by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change (2 : ℕ) ≤ 3
    decide
  refine ⟨p, s, fun t ht ↦ ?_⟩
  have h2 := (exists_forget_eq_iff p 2).1 ⟨t, ?_⟩ (SSet.stdSimplex.obj₀Equiv.symm 0)
  · exact absurd (show (2 : ℕ) ≤ 1 from h2) (by decide)
  · rw [← hs, ← ht]
    rfl

end Published3.ConeSliceSanity
