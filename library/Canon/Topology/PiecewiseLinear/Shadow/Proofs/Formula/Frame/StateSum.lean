/-
Existence of shadow state sums, given line fields on the regions.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.Regions
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Existence of state sums

A pair of pushed off points returns to itself after a turn about a singular point, so twice each
index is an integer, and twice a gleam is one.  With frames and the regions of the triangles this
gives a state sum as soon as the regions are oriented and carry line fields.

## Main results

* `Geometry.SimplicialComplex.RegionLineField.exists_isHalfTurnCount`: gleams count half turns.
* `Geometry.SimplicialComplex.exists_isShadowStateSum`: state sums exist.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology

namespace Geometry.SimplicialComplex

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}

/-- Twice an index is an integer. -/
theorem HasIndexAt.exists_int {k : ℕ} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
    {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {x : Fin k → ℝ} {c : ℝ}
    (h : HasIndexAt ω X C B f P S x c) : ∃ n : ℤ, (n : ℝ) = 2 * c := by
  obtain ⟨g, N, r, hchart, -, hr, -, -, hev⟩ := h
  have hinj : InjOn g (Icc (-1) 1) := hchart.1.1
  have hinjN : InjOn f N := hchart.2.2.2.2.2.2.1
  obtain ⟨s, y, a, b, θ, -, -, -, hθ, hspec⟩ := (hev r ⟨hr.1, le_rfl⟩).exists
  obtain ⟨hy0, hf0, ha0, hb0, hP0, hne0, hexp0⟩ := hspec 0 (by norm_num)
  obtain ⟨hy1, hf1, ha1, hb1, hP1, -, hexp1⟩ := hspec 1 (by norm_num)
  have hy : y 0 = y 1 := hinjN hy0 hy1 (by rw [hf0, hf1]; simp)
  rw [hy, hP1, Sym2.eq_iff] at hP0
  have hprod : normalCoord (a 1) * normalCoord (b 1) = normalCoord (a 0) * normalCoord (b 0) := by
    rcases hP0 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hinj ha1 ha0 h₁, hinj hb1 hb0 h₂]
    · rw [hinj ha1 hb0 h₁, hinj hb1 ha0 h₂, mul_comm]
  rw [hprod] at hexp1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by simpa using hne0) (hexp0.symm.trans hexp1))
  refine ⟨-n, ?_⟩
  have hreal : θ 0 = θ 1 + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  rw [hreal] at hθ
  push_cast
  nlinarith [Real.pi_pos]

/-- Twice a gleam is an integer. -/
theorem RegionLineField.exists_isHalfTurnCount (L : RegionLineField ω X D) :
    ∃ g : ℤ, IsHalfTurnCount L.gleam g := by
  choose! n hn using fun y hy ↦ (L.hasIndexAt y hy).exists_int
  refine ⟨∑ y ∈ L.singular, n y, ?_⟩
  rw [IsHalfTurnCount, RegionLineField.gleam, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl hn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {ι : Type*}

/-- **State sums exist.**  A simple polyhedron flat in an oriented 4-manifold, triangulated, with
oriented regions and line fields on them, has a state sum. -/
theorem exists_isShadowStateSum {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k}
    (hV : IsColourFamily V) (hθ : IsRibbon θ) (hr : ∀ i, r i ^ 2 = twistScalar k θ (V i))
    (hr' : ∀ i j, Nonempty (V j ≅ ((V i)ᘁ : C)) → r j = r i)
    (hX : IsFlatSimpleSubpolyhedron X W.space) {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (hTX : T.space = X) (ε : T.RegionOrientation)
    (hL : ∀ Y : Regions X, Nonempty (RegionLineField ω X Y.1)) :
    ∃ z, IsShadowStateSum k θ V r ω X z := by
  subst hTX
  obtain ⟨G⟩ := nonempty_germFrame hT hX.1
  obtain ⟨region, hregion⟩ := exists_regionMap hT hX.1
  choose g hg using fun Y ↦ (hL Y).some.exists_isHalfTurnCount
  exact ⟨_, hV, hθ, hr, hr', hX, T, ε, G, fun Y ↦ (hL Y).some, g, region, hT, rfl, hregion, hg, rfl⟩

end Geometry.SimplicialComplex
