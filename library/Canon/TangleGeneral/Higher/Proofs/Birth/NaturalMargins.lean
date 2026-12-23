import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins

/-!
# Combining natural functions and margins

Natural functions combine by continuous operations.  The values above a natural function are
margins closed upwards, and so are combined margins closed upwards.  A smaller size keeps sides
steep.

## Main definitions

* `TangleGeneral.Higher.NaturalFunction.map₂`: two natural functions combined.
* `TangleGeneral.Higher.aboveMargins f`: the values above a natural function.

## Main results

* `TangleGeneral.Higher.isUpperSet_aboveMargins`, `TangleGeneral.isUpperSet_andAbove`: they are
  closed upwards.
* `TangleGeneral.Higher.SteepSetting.HasSides.anti`: smaller sizes.
-/

open CategoryTheory Opposite Set HigherBord

noncomputable section

namespace TangleGeneral

variable {X : SSet.{0}}

/-- Combined margins closed upwards are closed upwards. -/
theorem isUpperSet_andAbove (R R' : SmoothMargins X ℝ)
    (hR : ∀ ⦃L⦄ (x : X.obj L) s, IsUpperSet {r | R.Allows x s r})
    (hR' : ∀ ⦃L⦄ (x : X.obj L) s, IsUpperSet {r | R'.Allows x s r}) {L : SimplexCategoryᵒᵖ}
    (x : X.obj L) (s : ExtSimplex L.unop.len) :
    IsUpperSet {r | (R.andAbove R' hR hR').Allows x s r} :=
  fun _ _ hle h ↦ ⟨hR x s hle h.1, hR' x s hle h.2⟩

namespace Higher

/-- Two natural functions combined by a continuous operation. -/
def NaturalFunction.map₂ (op : ℝ → ℝ → ℝ) (hop : Continuous (Function.uncurry op))
    (f g : NaturalFunction X) : NaturalFunction X where
  value _ x := ⟨fun s ↦ op (f.value x s) (g.value x s),
    hop.comp ((f.value x).continuous.prodMk (g.value x).continuous)⟩
  value_map _ _ e x s := by
    show op _ _ = op _ _
    rw [f.value_map, g.value_map]

/-- The combined values. -/
@[simp]
theorem NaturalFunction.map₂_value (op : ℝ → ℝ → ℝ) (hop : Continuous (Function.uncurry op))
    (f g : NaturalFunction X) {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) :
    (NaturalFunction.map₂ op hop f g).value x s = op (f.value x s) (g.value x s) :=
  rfl

/-- **The values above a natural function, as margins.** -/
def aboveMargins (f : NaturalFunction X) : SmoothMargins X ℝ where
  Allows _ x s r := f.value x s < r
  map_iff _ _ e x s r := by rw [f.value_map]
  isOpen _ x := isOpen_lt ((f.value x).continuous.comp continuous_fst) continuous_snd
  convex _ x s := convex_Ioi (f.value x s)
  exists_allows _ x s := ⟨f.value x s + 1, lt_add_one _⟩

/-- They are closed upwards. -/
theorem isUpperSet_aboveMargins (f : NaturalFunction X) {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) : IsUpperSet {r | (aboveMargins f).Allows x s r} :=
  fun _ _ hle h ↦ lt_of_lt_of_le h hle

variable {k n : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- Smaller positive sizes keep the sides steep. -/
theorem SteepSetting.HasSides.anti {S : SteepSetting p X K} {eps : NaturalFunction X}
    {L : SimplexCategoryᵒᵖ} {x : X.obj L} {s : ExtSimplex L.unop.len} {r r' : ℝ}
    (h : S.HasSides eps x s r) (h₀ : 0 < r') (hle : r' ≤ r) : S.HasSides eps x s r' :=
  ⟨h₀, h.2.mono fun _ _ _ h' ↦ IsSteepSides.anti h' h₀.le h.1 hle⟩

end Higher

end TangleGeneral
