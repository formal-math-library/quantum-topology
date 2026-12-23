import Canon.TangleGeneral.Higher.Proofs.Members.Basis
import Canon.TangleGeneral.Higher.Proofs.Members.CriticalPoints
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells
import Canon.TangleGeneral.Higher.Proofs.Pairs.LongBox

/-!
# The regular values of configurations

At a face where its slopes have no zero in the box a family of members with a constant mark takes
its values in the bottom step of the filtration.  This is so over the regular boxes of the
configuration of a pair and at time one of the long box, read in any bases of the planes.

## Main results

* `TangleGeneral.Higher.MemberFamily.exists_regular_value`: **values in the bottom step.**
* `TangleGeneral.Higher.Member.slope_ne_zero_of_regularBox_bases`: the regular boxes.
* `TangleGeneral.Higher.Member.slope_ne_zero_of_time_one_bases`: the long box at time one.
-/

open CategoryTheory MonoidalCategory Opposite Set Function HigherBord HigherTangle
open CobordismGeneral.Generation (cubePairIndex IsRegularBoxFace lastFace)
open TangleGeneral.Generation (pairIntervals spannedFace chirality)
open TangleGeneral.Local (Diagram)
open TangleGeneral.Continuous (constMark markedSub markedTangles)
open TangleGeneral.Labels (baseMap)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

namespace MemberFamily

variable {S : SSet.{0}} (E : MemberFamily k n S) {a : Fin (k + (n + 1)) → SimplexCategory}
  {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i, (J l i).spatial f = J m i)
  {X : Diagram (k + (n + 1))} {ρ : X ⟶ HigherCat.representable.{0} a}
  (hρ : E.IsPlacedOver J ρ) (v : Mark k n)

/-- **The values of a family at faces without horizontal points** come from the bottom of the
filtration, whatever receives it. -/
theorem exists_regular_value {Y : Diagram (k + (n + 1))}
    (j : markedTangles (baseMap 0 k (n + 1)) (Mark k n) ⟶ Y)
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((X ⋙ tensorRight S).obj K).obj L)
    (h : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex L.unop.len),
      ((E.member z.2).sheet.path (τ, s.1), s) ∈
          boxFamily (faceInterval J ((ρ.app K).app L z.1).down L.unop.len) →
        (E.member z.2).slope (τ, s.1) ≠ 0) :
    ∃ r, ((E.toTang hJ hρ ≫ constMark k (n + 1) v ≫ j).app K).app L z =
      (((markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).ι ≫ j).app K).app L r :=
  ⟨⟨_, (Member.constMark_mem_zero_iff (hρ z.1 z.2) v).2 h⟩, rfl⟩

end MemberFamily

namespace Member

variable {l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}

/-- **Over the regular boxes of the configuration of a pair there is no horizontal point**, when at
every parameter the member is in some basis an aligned flat one. -/
theorem slope_ne_zero_of_regularBox_bases {K : Fin (k + n + 2) → SimplexCategory}
    (g : K ⟶ cubePairIndex (k + n))
    (hg : IsRegularBoxFace (lastFace (k + n) (spannedFace g)))
    (hM : ∀ s : ExtSimplex l, ∃ (M' : Member k (n + 1) l)
      (A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)), Surjective A ∧
        (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧ M'.IsAligned p ∧ M'.IsFlat p ∧
          M'.height = birthHeight p (pairAxisProfile true fun _ ↦ 0))
    (τ : Fin (n + 2) → ℝ) (s : ExtSimplex l)
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily (pairIntervals g l)) :
    M.slope (τ, s.1) ≠ 0 := by
  obtain ⟨M', A, hA, h, hp, hf, hheight⟩ := hM s
  obtain ⟨τ, rfl⟩ := hA τ
  rw [h] at hbox
  exact fun h0 ↦ slope_ne_zero_of_regularBox hp hf hheight g hg hbox
    ((slope_basis_eq_zero_iff h hA τ).1 h0)

/-- **At time one there is no horizontal point over any intervals**, when at every parameter the
member is in some basis an aligned flat one. -/
theorem slope_ne_zero_of_time_one_bases (c : Bool)
    {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (hM : ∀ s : ExtSimplex l, ∃ (M' : Member k (n + 1) l)
      (A : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)), Surjective A ∧
        (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧ M'.IsAligned p ∧ M'.IsFlat p ∧
          M'.height = birthHeight p (pairAxisProfile c fun _ ↦ 1))
    (τ : Fin (n + 2) → ℝ) (s : ExtSimplex l)
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I) :
    M.slope (τ, s.1) ≠ 0 := fun h0 ↦ by
  obtain ⟨M', A, hA, h, hp, hf, hheight⟩ := hM s
  obtain ⟨τ, rfl⟩ := hA τ
  rw [h] at hbox
  obtain ⟨-, hd, -⟩ := M'.graphInBox_of_slope_eq_zero
    (contDiff_pairAxisProfile c contDiff_const) hp hf hheight hbox
    ((slope_basis_eq_zero_iff h hA τ).1 h0)
  simp only [pairAxisProfile] at hd
  rw [deriv_comp_mul_left, (CobordismLow.Sites.hasDerivAt_pairProfile _ _).deriv] at hd
  cases c <;> simp [chirality] at hd <;> nlinarith [sq_nonneg (τ p)]

end Member

end TangleGeneral.Higher
