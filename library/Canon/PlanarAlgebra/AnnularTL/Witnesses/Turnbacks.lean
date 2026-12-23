import Canon.PlanarAlgebra.AnnularTL.Shaded

/-!
# Turnback diagrams

The diagrams that join the points `2i` and `2i + 1` on each circle, with some closed curves, and
with them a shaded diagram between any two objects of the shaded category: examples for the tests
of annular diagrams and their representations.
-/

namespace AnnularTL.Witnesses

open Sum

/-- The partner of `i` in the pairing of `2i` with `2i + 1`. -/
def flipPoint {a : ℕ} (i : Fin (2 * a)) : Fin (2 * a) :=
  if (i : ℕ) % 2 = 0 then ⟨(i : ℕ) + 1 - 2 * ((i : ℕ) % 2), by omega⟩
  else ⟨(i : ℕ) + 1 - 2 * ((i : ℕ) % 2), by omega⟩

/-- The value of the partner. -/
theorem flipPoint_val {a : ℕ} (i : Fin (2 * a)) :
    ((flipPoint i : Fin (2 * a)) : ℕ) = (i : ℕ) + 1 - 2 * ((i : ℕ) % 2) := by
  unfold flipPoint; split <;> rfl

/-- The diagram of turnbacks `(2i, 2i + 1)` on both circles and `e` closed curves. -/
def turnbacks (a b e : ℕ) : Diagram (2 * a) (2 * b) where
  arc := Sum.map (fun x => (x.1, flipPoint x.2)) fun x => (x.1, flipPoint x.2)
  arc_arc x := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;>
    · simp only [Sum.map_inl, Sum.map_inr]
      congr 2
      apply Fin.ext
      rw [flipPoint_val, flipPoint_val]
      omega
  arc_ne x := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;>
    · intro h
      simp only [Sum.map_inl, Sum.map_inr, inl.injEq, inr.injEq, Prod.mk.injEq] at h
      have h' := congrArg Fin.val h.2
      rw [flipPoint_val] at h'
      omega
  arc_translate c x := by rcases x with x | x <;> rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> rcases y with ⟨r, j⟩ | ⟨r, j⟩ <;>
      simp only [Sum.map_inl, Sum.map_inr, Boundary.Before, Point.pos, flipPoint_val] at h₁ h₂ h₃
    all_goals
      have hi := i.isLt
      omega
  loops := e
  loops_eq_zero x h := by simp at h

/-- The exposed intervals of turnbacks on a circle with marked points are unshaded. -/
theorem gapShade_exposed (x : ShadedObj) (j : ℤ)
    (h : ∀ u : Point x.size, ¬ (u.pos < j ∧ j ≤ Point.pos (u.1, flipPoint u.2))) :
    x.gapShade j = x.gapShade 0 := by
  rcases x with s | k
  · rfl
  · have hk := k.pos
    have h₀ : (0 : ℤ) < (ShadedObj.marked k).size := by
      simp [ShadedObj.size, ShadedObj.weight]
    suffices j % 2 = 0 by simp [ShadedObj.gapShade, this]
    by_contra hj
    refine h (Point.shift (j - 1) ((0, ⟨0, by simp [ShadedObj.size, ShadedObj.weight]⟩) :
      Point (ShadedObj.marked k).size)) ?_
    set u := Point.shift (j - 1) ((0, ⟨0, by simp [ShadedObj.size, ShadedObj.weight]⟩) :
      Point (ShadedObj.marked k).size) with hu
    have hp : u.pos = j - 1 := by rw [hu, Point.pos_shift]; simp [Point.pos]
    have hq : Point.pos (u.1, flipPoint u.2) = j := by
      simp only [Point.pos, flipPoint_val] at hp ⊢
      have e : u.1 * ((ShadedObj.marked k).size : ℤ) = 2 * (u.1 * (k : ℕ)) := by
        simp [ShadedObj.size, ShadedObj.weight]
        ring
      have e' : u.1 * ((2 * (ShadedObj.marked k).weight : ℕ) : ℤ) = 2 * (u.1 * (k : ℕ)) := e
      omega
    omega

/-- Any two objects are joined by a shaded diagram. -/
theorem exists_shadedDiagram (x y : ShadedObj) : Nonempty (ShadedDiagram x y) := by
  refine ⟨⟨turnbacks x.weight y.weight (if x.gapShade 0 = y.gapShade 0 then 0 else 1), ?_, ?_⟩⟩
  · intro a b h
    simp [turnbacks] at h
  · intro _ i j hi hj
    rw [gapShade_exposed x i fun u hu => hi u _ rfl hu,
      gapShade_exposed y j fun u hu => hj u _ rfl hu]
    show (x.gapShade 0 == y.gapShade 0) = _
    cases x.gapShade 0 <;> cases y.gapShade 0 <;> simp [turnbacks]

end AnnularTL.Witnesses
