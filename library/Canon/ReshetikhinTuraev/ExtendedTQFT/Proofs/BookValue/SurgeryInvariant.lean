/-
The invariant of surgery on the framed pure braid of a monodromy.
-/
import Canon.Lemmas.Braid.StrandReverse
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Readings
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedSurgery

/-!
# The invariant of surgery on a framed pure braid

The components of the closure of a pure braid have no crossings with themselves, so the framings
of a monodromy are the powers of the twists in its value.

## Main results

* `PlanarBook.Monodromy.IsSurgery.isInvariant`: the value of a monodromy is the invariant of the
  result of its surgery.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff

namespace FurtherProofs.PlanarBook.Monodromy

variable {n : ℕ} {b : Monodromy n}

/-- The word of the closure is pure. -/
theorem strandPerm_closure (b : Monodromy n) : Braid.strandPerm b.closure = 1 := by
  rw [Braid.strandPerm_reverse, b.strandPerm_word, inv_one]

/-- The framing of the component through a slot. -/
theorem frame_mk (b : Monodromy n) (a : Fin (n + 1)) :
    b.frame (Component.mk b.closure a) = b.framing a := by
  have key : ∀ p : Equiv.Perm (Fin (n + 1)), p = 1 → ∀ x y, p.SameCycle x y → x = y := by
    rintro _ rfl x y h
    exact Equiv.Perm.sameCycle_one.1 h
  exact congrArg b.framing (key _ b.strandPerm_closure _ a
    ((Component.mk_eq_mk_iff b.closure _ a).1 (Quotient.out_eq (Component.mk b.closure a))))

/-- **The invariant of the result of surgery on a framed pure braid.** -/
theorem IsSurgery.isInvariant {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {θ : 𝟭 C ≅ 𝟭 C} {d : k} (hC : IsModular k θ) (hd : d ^ 2 = premodularDim k θ)
    [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [ConnectedSpace M] {o : Manifold.Orientation I M} (h : b.IsSurgery M o) :
    IsInvariant k θ d M o
      (braidClosureValue.gaussSumInv k θ (fun a : SimpleClass C => a.out) ^ b.signature *
        d ^ (-b.signature - (Fintype.card (Component b.closure) : ℤ) - 1) *
        b.kirbySum k θ fun a : SimpleClass C => a.out) := by
  obtain ⟨L, hL, hs⟩ := h
  have key := isInvariant_of_isClosedBraidFrom hC hd hL (Knot.Link.IsotopicB.refl _)
    (fun c => (frame_mk b c).symm) hs
  have hsum : framedSum k θ (fun a : SimpleClass C => a.out) b.closure b.frame =
      b.kirbySum k θ fun a : SimpleClass C => a.out := by
    simp only [framedSum, kirbySum, linkingMatrix_self_of_pure b.strandPerm_closure, sub_zero]
  rw [hsum] at key
  exact key

end FurtherProofs.PlanarBook.Monodromy

end
