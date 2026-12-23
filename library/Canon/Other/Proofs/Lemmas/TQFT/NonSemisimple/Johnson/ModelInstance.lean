import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelHandles
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Split

/-!
# Two twist models for a bounding pair on a surface of irrational class

A decorated surface with an irrational class and a bounding pair of genus one has, beside a
grading sphere, two twist models on common crossing points and with one phase, whose ratios of
twist scalars differ by a factor of infinite order.

## Main results

* `Canon.JohnsonModel.exists_twistModels`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open UnrolledWeightModule
open DecoratedSurface (gradingSphere)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

/-- A handle site gives a handle split with degree one half on the circle. -/
lemma ModelPlacement.nonempty_handleSplit {k : ℤ} {l : Layout} (M : ModelPlacement S l k)
    {G : SpaceRibbonGraph r}
    {θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : SphereHandle.IsHandleSite S k G θ (level l.genus) (param l.genus ∘ M.toModel)
      (boxMap (boxMid l k) (boxStep l k)) M.disc) : Nonempty (M.HandleSplit G) :=
  have ⟨X, σ, ψ, F, hc, _, hgl, hread, _, _, hsign, _, hsplit⟩ :=
    h.exists_triple (QuotientAddGroup.mk (1 / 2 : ℂ))
  ⟨{ triple := X, connectedSpace := hc, core := σ, glue := ψ, height := F
     isSurgeryGluing := hgl, isReadBy := hread, isSplit := hsplit, sign_height := hsign }⟩

/-- The twist scalars of the two edges of the pair without and with a shift differ in their ratio
by a factor of infinite order. -/
lemma twistScalar_ratio_pow_ne_one {a : ℂ} (ha : ∀ t : ℚ, a ≠ t) (τ : Bool) {n : ℕ} (hn : n ≠ 0) :
    (twistScalar r a 0 (!τ) / twistScalar r a 0 τ /
      (twistScalar r a 1 (!τ) / twistScalar r a 1 τ)) ^ n ≠ 1 := by
  have h := twistScalar_div_pow_ne_one (r := r) ha n hn
  have h0 : qPow r ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2) ≠ 0 := qPow_ne_zero _ _
  cases τ <;>
    simp only [twistScalar, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
      Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one, div_self h0, one_div, inv_div]
  · exact h
  · rw [← inv_div, inv_pow, ne_eq, inv_eq_one]
    exact h

/-- **Two twist models.** For an irrational class and a bounding pair of genus one off the base
points there are two twist models on the union with one grading sphere, with common crossing
points off the bands and one phase, differing in the ratio of twist scalars by a factor of
infinite order. -/
theorem exists_twistModels (hr : 3 ≤ r) {g : ℕ} (hg : 3 ≤ g)
    (hS : IsSurfaceOfType g 0 S.surface.carrier)
    (hcolour : ∀ i, ¬ CategoryTheory.Limits.IsZero (S.colour i)) (hω : S.IsIrrational)
    {ea eb : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points 1 ea eb)
    (hea : Disjoint (range ea) (range S.basePoint))
    (heb : Disjoint (range eb) (range S.basePoint)) :
    ∃ (k : ℤ) (x₀ x₁ : (S.disjointUnion (gradingSphere r k)).Punctured)
      (θ₁ θ₂ θ₁' θ₂' : ℂ) (phase : ℂ → ℂ),
      x₀.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      x₁.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      (∀ n : ℕ, n ≠ 0 → (θ₁ / θ₂ / (θ₁' / θ₂')) ^ n ≠ 1) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧
      Nonempty (TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
        x₀ x₁ θ₁ θ₂ phase) ∧
      Nonempty (TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
        x₀ x₁ θ₁' θ₂' phase) := by
  obtain ⟨k, phase, l, M, τ, hphase, hbands, a, ha, hs⟩ :=
    exists_handleSites hr hg hS hcolour hω hab hea heb
  obtain ⟨x₀, x₁, hx₀, hx₁, hmodel⟩ :=
    M.exists_crossingPoints hbands hab.isBand_left hab.isBand_right
  have hex : ∀ s : ℤ, |s| ≤ 1 → Nonempty (TwistModel (S.disjointUnion (gradingSphere r k))
      (Sum.inl ∘ ea) (Sum.inl ∘ eb) x₀ x₁ (twistScalar r a s (!τ)) (twistScalar r a s τ) phase) :=
    fun s h => by
    obtain ⟨j, c, B, θ, weight, hsite, hw, hvalue⟩ := hs s h
    obtain ⟨X⟩ := M.nonempty_handleSplit hsite
    exact hmodel ha X phase weight hw hvalue
  exact ⟨k, x₀, x₁, _, _, _, _, phase, hx₀, hx₁, fun n hn => twistScalar_ratio_pow_ne_one ha τ hn,
    hphase, hex 0 (by norm_num), hex 1 (by norm_num)⟩

end Canon.JohnsonModel

end
