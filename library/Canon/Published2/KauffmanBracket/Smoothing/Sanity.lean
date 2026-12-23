import Canon.Published2.KauffmanBracket.Smoothing
import Canon.Published2.KauffmanBracket.Space.Sanity
import Canon.Skein.Module.Sanity

/-!
# Tests of the standard pictures of the smoothings

* The pictures are the two subsets of the library's skein triples, and they lie in a horizontal
  plane.
* Which ends of the crossing each smoothing joins, and that a quarter turn about the vertical axis
  exchanges the two.
* The Kauffman bracket: links which differ in a ball by the crossing and its two smoothings satisfy
  the skein relation, and they have codes which differ by the two smoothings of a crossing.
-/

namespace Published2.KauffmanBracket.SmoothingSanity

open Skein Skein.KauffmanSphere
open scoped Manifold

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The pictures -/

/-- The two pictures are those of the library's skein triples. -/
theorem smoothingModel_eq :
    smoothingModel false = zeroSmoothing ∧ smoothingModel true = inftySmoothing :=
  ⟨rfl, rfl⟩

/-- Both pictures lie in the plane `z = 0`. -/
theorem apply_two_of_mem (s : Bool) (p : E3) (h : p ∈ smoothingModel s) : p 2 = 0 := by
  cases s
  · exact h.1
  · exact h.1

/-- The point `(1 / 2, 1 / 2, 0)`, between the positive half axes, is on the smoothing `true` and
not on the smoothing `false`. -/
theorem half_mem_smoothingModel :
    (!₂[1 / 2, 1 / 2, 0] : E3) ∈ smoothingModel true ∧
      (!₂[1 / 2, 1 / 2, 0] : E3) ∉ smoothingModel false := by
  have h0 : smoothAbs 0 = 1 := by simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  have h1 : 1 ≤ smoothAbs 1 :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.smoothTransition.nonneg (2 - 1 * 1)])
  refine ⟨⟨rfl, ?_⟩, fun h => ?_⟩
  · show |(|(1 / 2 + 1 / 2 : ℝ)|) - smoothAbs (1 / 2 - 1 / 2)| ≤ 1 / 2
    norm_num [h0]
  · have h2 : |(|(1 / 2 - 1 / 2 : ℝ)|) - smoothAbs (1 / 2 + 1 / 2)| ≤ 1 / 2 := h.2
    norm_num at h2
    linarith [le_abs_self (smoothAbs 1)]

/-- In the standard ball the end of the crossing at `(3, 0, 0)` is joined to the end at `(0, 3, 0)`
by the smoothing `true` alone, and to the end at `(0, -3, 0)` by the smoothing `false` alone. -/
theorem joins :
    (connectedComponentIn (smoothingModel true ∩ standardBall) !₂[3, 0, 0] =
        connectedComponentIn (smoothingModel true ∩ standardBall) !₂[0, 3, 0] ∧
      connectedComponentIn (smoothingModel true ∩ standardBall) !₂[3, 0, 0] ≠
        connectedComponentIn (smoothingModel true ∩ standardBall) !₂[0, -3, 0]) ∧
    connectedComponentIn (smoothingModel false ∩ standardBall) !₂[3, 0, 0] =
        connectedComponentIn (smoothingModel false ∩ standardBall) !₂[0, -3, 0] ∧
      connectedComponentIn (smoothingModel false ∩ standardBall) !₂[3, 0, 0] ≠
        connectedComponentIn (smoothingModel false ∩ standardBall) !₂[0, 3, 0] := by
  obtain ⟨h1, h2, h3⟩ := ModuleSanity.inftySmoothing_joins
  obtain ⟨k1, k2, k3⟩ := ModuleSanity.zeroSmoothing_joins
  exact ⟨⟨h1, fun h => h3 (h.trans h2.symm)⟩, k2, fun h => k3 (k1.trans h.symm)⟩

/-- The quarter turn `(x, y, z) ↦ (-y, x, z)` exchanges the two pictures. -/
theorem quarterTurn_mem_smoothingModel (s : Bool) (p : E3) :
    quarterTurn p ∈ smoothingModel s ↔ p ∈ smoothingModel (!s) := by
  have hs : ∀ u : ℝ, smoothAbs (-u) = smoothAbs u := fun u => by
    rw [smoothAbs, smoothAbs, neg_mul_neg]
  have h0 : quarterTurn p 0 = -p 1 := by rw [quarterTurn_apply]; rfl
  have h1 : quarterTurn p 1 = p 0 := by rw [quarterTurn_apply]; rfl
  have h2 : quarterTurn p 2 = p 2 := by rw [quarterTurn_apply]; rfl
  cases s
  · show _ ∧ _ ↔ _ ∧ _
    rw [h0, h1, h2, sub_neg_eq_add, show -p 1 + p 0 = -(p 1 - p 0) by ring, hs]
  · show _ ∧ _ ↔ _ ∧ _
    rw [h0, h1, h2, show -p 1 + p 0 = -(p 1 - p 0) by ring, abs_neg, sub_neg_eq_add]

/-! ### The skein relation -/

/-- Three framed links of `ℝ³` which form a skein triple differ only in a ball, in which the last
two show the smoothings `false` and `true`; the bracket of the first is `A` times that of the link
with the smoothing `false`, the `+1` resolution, plus `A⁻¹` times that of the link with the
smoothing `true`, the `-1` resolution. -/
theorem exists_of_isSkeinTriple {R : Type*} [CommRing R] (A : Rˣ)
    {Lp L0 Li : FramedLink (𝓡 3) E3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ∃ φ : E3 → E3, IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      (L0 : Set E3) =
        (Lp : Set E3) \ φ '' standardBall ∪ φ '' (smoothingModel false ∩ standardBall) ∧
      (Li : Set E3) =
        (Lp : Set E3) \ φ '' standardBall ∪ φ '' (smoothingModel true ∩ standardBall) ∧
      linkValue A Lp = A * linkValue A L0 + ((A⁻¹ : Rˣ) : R) * linkValue A Li := by
  have hv := (SpaceSanity.linkValue_rules A).1 _ _ _ h
  obtain ⟨φ, hφ, -, -, h0, hi, e0, ei⟩ := h
  refine ⟨φ, hφ, ?_, ?_, hv⟩
  · rw [e0, smoothingModel_eq.1, ← h0, Set.sdiff_union_inter]
  · rw [ei, smoothingModel_eq.2, ← hi, Set.sdiff_union_inter]

/-- The codes of such links: the first has a code `P` with a crossing `c` such that the two others
have the codes of the `A`-smoothing and of the `B`-smoothing of `P` at `c`. -/
theorem exists_isCode {Lp L0 Li : FramedLink (𝓡 3) E3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ∃ (P : Diagram.PD) (c : P.Crossing), IsCode Lp P ∧ IsCode L0 (P.resolve c false) ∧
      IsCode Li (P.resolve c true) := by
  obtain ⟨P, c, cp, c0, ci, -⟩ := exists_isCode_of_isSkeinTriple h
  exact ⟨P, c, cp, c0, ci⟩

end Published2.KauffmanBracket.SmoothingSanity
