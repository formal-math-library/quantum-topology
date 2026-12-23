/-
Tests for string links in a thickened surface as a property of links of arcs.
-/
import Canon.Topology.Knot.StringLink.ThickenedSurface
import Canon.Clasper.StringLink.Sanity

namespace Clasper.IsStringLinkSanity

open scoped Manifold ContDiff
open Set Clasper.StringLinkSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {P : Fin n × Bool → S × unitInterval}

/-! ### The link with the type of string links over given points -/

/-- Every member of the type `Clasper.StringLink I x` of string links over `x` is a string link
over `x`. -/
theorem isStringLink_of_stringLink {x : Fin n → S} (γ : StringLink I x) :
    Link.IsStringLink γ x :=
  fun i => ⟨γ.arc_zero i, γ.arc_one i⟩

/-- A link of `n` arcs and no circle is a string link over `x` exactly when its arcs are those
of a member of the type `Clasper.StringLink I x`. -/
theorem isStringLink_iff_exists_stringLink {x : Fin n → S}
    (γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0) :
    γ.IsStringLink x ↔ ∃ γ' : StringLink I x, ∀ i t, γ'.arc i t = γ.arc i t :=
  (exists_stringLink_iff γ).symm

/-- A link of `n` arcs and no circle is a string link over `x` exactly when its pattern places
the two ends of the `i`-th arc at `(x i, 0)` and `(x i, 1)`. -/
theorem isStringLink_iff_pattern {x : Fin n → S}
    (γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0) :
    γ.IsStringLink x ↔ P = fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0) := by
  constructor
  · intro h
    funext e
    obtain ⟨i, b⟩ := e
    cases b
    · rw [← γ.arc_zero i, (h i).1]
      rfl
    · rw [← γ.arc_one i, (h i).2]
      rfl
  · rintro rfl i
    exact ⟨γ.arc_zero i, γ.arc_one i⟩

/-! ### Examples -/

/-- The vertical arcs over distinct points of a manifold without boundary, for instance of the
plane, form a string link over these points. -/
theorem isStringLink_trivial [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    (x : Fin n → S) (hx : Function.Injective x) :
    (trivialStringLink (I := I) x hx).IsStringLink x :=
  fun _ => ⟨rfl, rfl⟩

/-- The two points `-1` and `1` of the plane, turned about the origin by a whole number of turns,
sweep a string link on two strings over `-1` and `1`. -/
theorem isStringLink_turnLink {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {m : ℤ} (h0 : θ 0 = 0)
    (h1 : θ 1 = m) : (turnLink θ hθ).IsStringLink basePoints := by
  intro i
  rw [turnLink_arc, turnLink_arc]
  refine ⟨Prod.ext (turnPath_of_int (m := 0) ?_ i) rfl,
    Prod.ext (turnPath_of_int (m := m) ?_ i) rfl⟩
  · simpa using h0
  · simpa using h1

/-- With no strings at all every link without components is a string link. -/
theorem isStringLink_zero {P₀ : Fin 0 × Bool → S × unitInterval}
    (γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P₀ 0) (x : Fin 0 → S) : γ.IsStringLink x :=
  fun i => i.elim0

/-! ### Non-examples -/

/-- After half a turn the two points have changed places: the two arcs swept form a link in the
thickened plane which is not a string link over `-1` and `1`. -/
theorem not_isStringLink_halfTurn (hθ : ContDiff ℝ ∞ fun t : ℝ => t / 2) :
    ¬(turnLink (fun t => t / 2) hθ).IsStringLink basePoints := by
  intro h
  have h1 := congrArg Prod.fst (h 0).2
  rw [turnLink_arc] at h1
  have h2 : turnPath (fun t => t / 2) 0 ((1 : unitInterval) : ℝ) = 1 := turnPath_halfAngle_one
  have h3 : (1 : ℂ) = basePoints 0 := h2.symm.trans h1
  unfold basePoints at h3
  norm_num at h3

/-- The link swept during half a turn is a string link over no family of points at all: its
first arc starts over `-1` and ends over `1`. -/
theorem not_isStringLink_halfTurn_any (hθ : ContDiff ℝ ∞ fun t : ℝ => t / 2) (x : Fin 2 → ℂ) :
    ¬(turnLink (fun t => t / 2) hθ).IsStringLink x := by
  intro h
  have h0 := congrArg Prod.fst (h 0).1
  have h1 := congrArg Prod.fst (h 0).2
  rw [turnLink_arc] at h0 h1
  have h2 : turnPath (fun t => t / 2) 0 ((1 : unitInterval) : ℝ) = 1 := turnPath_halfAngle_one
  have h3 : turnPath (fun t => t / 2) 0 ((0 : unitInterval) : ℝ) = -1 := by
    have := turnPath_of_int (θ := fun t => t / 2) (t := ((0 : unitInterval) : ℝ)) (m := 0)
      (by simp) 0
    simpa using this
  have h4 : (1 : ℂ) = -1 := h2.symm.trans (h1.trans (h0.symm.trans h3))
  norm_num at h4

/-! ### Properties -/

/-- The points under a string link are determined by the link. -/
theorem IsStringLink.unique {x y : Fin n → S}
    {γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0} (hx : γ.IsStringLink x)
    (hy : γ.IsStringLink y) : x = y := by
  funext i
  exact congrArg Prod.fst ((hx i).1.symm.trans (hy i).1)

/-- The points under a string link are distinct. -/
theorem IsStringLink.injective {x : Fin n → S}
    {γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0} (h : γ.IsStringLink x) :
    Function.Injective x := by
  obtain ⟨γ', -⟩ := (isStringLink_iff_exists_stringLink γ).1 h
  exact injective_of_stringLink γ'

/-- The points under a string link lie in the interior of the surface.  With the previous test
this gives back the setting of the source: distinct points in the interior. -/
theorem IsStringLink.mem_interior {x : Fin n → S}
    {γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0} (h : γ.IsStringLink x) (i : Fin n) :
    x i ∈ I.interior S := by
  obtain ⟨γ', -⟩ := (isStringLink_iff_exists_stringLink γ).1 h
  exact mem_interior_of_stringLink γ' i

/-- The arcs of a string link are pairwise disjoint, and each joins the bottom to the top of the
thickened surface over its point. -/
theorem IsStringLink.endPoint_eq {x : Fin n → S}
    {γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0} (h : γ.IsStringLink x) (i : Fin n) :
    γ.endPoint (i, false) = (x i, 0) ∧ γ.endPoint (i, true) = (x i, 1) ∧
      ∀ j t t', γ.arc i t = γ.arc j t' → i = j :=
  ⟨(h i).1, (h i).2, fun _ _ _ hij => (γ.arc_injective hij).1⟩

/-- In a manifold without boundary there is a string link over the points `x` exactly when these
points are distinct. -/
theorem exists_isStringLink_iff [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    (x : Fin n → S) :
    (∃ γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval)
        (fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0)) 0, γ.IsStringLink x) ↔
      Function.Injective x :=
  ⟨fun ⟨_, h⟩ => IsStringLink.injective h, fun hx => ⟨_, isStringLink_trivial x hx⟩⟩

end Clasper.IsStringLinkSanity
