/-
Moving a point of a cell of a glued space to another point of the cell.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Subdivision
import Mathlib.Topology.Order.Lattice

/-!
# Moving a point inside its cell

For two points `a`, `c` of the standard simplex inside one face `A` the map
`x ↦ x + s x • (c - a)`, with `s x` the least `x i / a i` over `A`, carries `a` to `c`, keeps the
zeros of the coordinates and is undone by the same map for `c`, `a`.  If all vertex maps are
trivial, applying it in the tetrahedra of a family closed under the faces that contain `A` gives
a homeomorphism of the glued space.

## Main definitions

* `TetrahedralGluing.moveTo`: the map of a simplex.
* `TetrahedralGluing.cellMoveHomeo`: the homeomorphism of a glued space.
-/

noncomputable section

universe u

namespace TetrahedralGluing

variable {a c : stdSimplex ℝ (Fin 4)}

/-- The labels at which a point is positive. -/
def positiveLabels (a : stdSimplex ℝ (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun i => a i ≠ 0

theorem positiveLabels_nonempty (a : stdSimplex ℝ (Fin 4)) : (positiveLabels a).Nonempty := by
  by_contra h
  have h0 : ∀ i, a i = 0 := fun i => by
    by_contra hi
    exact h ⟨i, by simp [positiveLabels, hi]⟩
  simpa [h0] using stdSimplex.sum_eq_one a

theorem pos_of_mem {i : Fin 4} (hi : i ∈ positiveLabels a) : 0 < a i :=
  (stdSimplex.zero_le a i).lt_of_ne' (by simpa [positiveLabels] using hi)

/-- The least ratio of the coordinates of `x` to those of `a` where these are positive. -/
def cellRatio (a x : stdSimplex ℝ (Fin 4)) : ℝ :=
  (positiveLabels a).inf' (positiveLabels_nonempty a) fun i => x i / a i

theorem cellRatio_nonneg (x : stdSimplex ℝ (Fin 4)) : 0 ≤ cellRatio a x :=
  Finset.le_inf' _ _ fun _ hi => div_nonneg (stdSimplex.zero_le x _) (pos_of_mem hi).le

theorem cellRatio_mul_le (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    cellRatio a x * a i ≤ x i := by
  by_cases hi : i ∈ positiveLabels a
  · exact (le_div_iff₀ (pos_of_mem hi)).1 (Finset.inf'_le _ hi)
  · rw [show a i = 0 by simpa [positiveLabels] using hi, mul_zero]
    exact stdSimplex.zero_le x i

theorem cellRatio_eq {x : stdSimplex ℝ (Fin 4)} {i : Fin 4} (hi : i ∈ positiveLabels a)
    (h : ∀ k ∈ positiveLabels a, x i / a i ≤ x k / a k) :
    cellRatio a x = x i / a i :=
  le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ h)

theorem cellRatio_eq_zero {x : stdSimplex ℝ (Fin 4)} {i : Fin 4}
    (ha : a i ≠ 0) (hi : x i = 0) : cellRatio a x = 0 := by
  refine le_antisymm ?_ (cellRatio_nonneg x)
  refine (Finset.inf'_le _ (show i ∈ positiveLabels a by simp [positiveLabels, ha])).trans ?_
  simp [hi]

theorem continuous_cellRatio : Continuous (cellRatio a) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).div_const _

/-- Two points have the same positive labels. -/
def SameSupport (a c : stdSimplex ℝ (Fin 4)) : Prop :=
  ∀ i, a i = 0 ↔ c i = 0

theorem SameSupport.symm (h : SameSupport a c) : SameSupport c a :=
  fun i => (h i).symm

/-- The point `x` moved by the multiple `cellRatio a x` of `c - a`. -/
def moveTo (a c x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => x i +
      cellRatio a x * (c i - a i), fun i => by
    have h1 := cellRatio_mul_le (a := a) x i
    have h2 := mul_nonneg (cellRatio_nonneg (a := a) x) (stdSimplex.zero_le c i)
    dsimp only
    linarith, by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, stdSimplex.sum_eq_one x,
      stdSimplex.sum_eq_one a, stdSimplex.sum_eq_one c, sub_self, mul_zero, add_zero]⟩

theorem moveTo_apply (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    moveTo a c x i = x i +
      cellRatio a x * (c i - a i) :=
  rfl

theorem continuous_moveTo : Continuous (moveTo a c) :=
  Continuous.subtype_mk (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).add
    (continuous_cellRatio.mul continuous_const)) _

/-- It takes `a` to `c`. -/
theorem moveTo_self : moveTo a c a = c := by
  have h : cellRatio a a = 1 := by
    obtain ⟨i, hi⟩ := positiveLabels_nonempty a
    rw [cellRatio_eq hi fun k hk => by
      rw [div_self (pos_of_mem hi).ne', div_self (pos_of_mem hk).ne'],
      div_self (pos_of_mem hi).ne']
  ext i
  simp [moveTo_apply, h]

/-- The ratio of the image to `c` is that of the point to `a`. -/
theorem cellRatio_moveTo (h : SameSupport a c) (x : stdSimplex ℝ (Fin 4)) :
    cellRatio c (moveTo a c x) = cellRatio a x := by
  obtain ⟨i, hi, he⟩ :=
    Finset.exists_mem_eq_inf' (positiveLabels_nonempty a) fun i =>
      x i / a i
  have hlab : positiveLabels c = positiveLabels a := by
    simp only [positiveLabels, ne_eq]
    exact Finset.filter_congr fun k _ => not_congr (h k).symm
  have hi' : i ∈ positiveLabels c := hlab.symm ▸ hi
  have hxi : x i = cellRatio a x * a i := by
    rw [show cellRatio a x = _ from he, div_mul_cancel₀ _ (pos_of_mem hi).ne']
  have hval : moveTo a c x i / c i = cellRatio a x := by
    rw [moveTo_apply, div_eq_iff (pos_of_mem hi').ne', hxi]
    ring
  rw [← hval]
  refine cellRatio_eq hi' fun k hk => ?_
  rw [hval, le_div_iff₀ (pos_of_mem hk), moveTo_apply]
  linarith [cellRatio_mul_le (a := a) x k]

/-- The map for `c`, `a` undoes it. -/
theorem moveTo_moveTo (h : SameSupport a c) (x : stdSimplex ℝ (Fin 4)) :
    moveTo c a (moveTo a c x) = x := by
  ext i
  rw [moveTo_apply, cellRatio_moveTo h, moveTo_apply]
  ring

/-- It keeps the zeros of the coordinates. -/
theorem moveTo_eq_zero_iff (h : SameSupport a c) (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    moveTo a c x i = 0 ↔ x i = 0 := by
  have key : ∀ {a c : stdSimplex ℝ (Fin 4)}, SameSupport a c → ∀ x : stdSimplex ℝ (Fin 4),
      x i = 0 → moveTo a c x i = 0 := fun {a c} h x hx => by
    rw [moveTo_apply, hx]
    by_cases ha : a i = 0
    · rw [ha, (h i).1 ha]; ring
    · rw [cellRatio_eq_zero ha hx]; ring
  refine ⟨fun hx => ?_, key h x⟩
  rw [← moveTo_moveTo h x]
  exact key h.symm _ hx

/-- The move, in the tetrahedra of `S` only. -/
def movePoint {τ : Type u} (S : Set τ) (a c : stdSimplex ℝ (Fin 4)) (t : τ)
    (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  open scoped Classical in if t ∈ S then moveTo a c x else x

theorem continuous_movePoint {τ : Type u} (S : Set τ) (t : τ) :
    Continuous (movePoint S a c t) := by
  unfold movePoint
  split_ifs
  exacts [continuous_moveTo, continuous_id]

theorem movePoint_eq_zero_iff {τ : Type u} (h : SameSupport a c) (S : Set τ) (t : τ)
    (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    movePoint S a c t x i = 0 ↔ x i = 0 := by
  unfold movePoint
  split_ifs
  exacts [moveTo_eq_zero_iff h x i, Iff.rfl]

theorem movePoint_movePoint {τ : Type u} (h : SameSupport a c) (S : Set τ) (t : τ)
    (x : stdSimplex ℝ (Fin 4)) : movePoint S c a t (movePoint S a c t x) = x := by
  unfold movePoint
  split_ifs
  exacts [moveTo_moveTo h x, rfl]

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- A family of tetrahedra closed under the faces that contain the positive labels of `a`. -/
def IsStarClosed (g : TetrahedralGluing τ) (S : Set τ) (a : stdSimplex ℝ (Fin 4)) : Prop :=
  ∀ t d, a d = 0 → ((g.partner (t, d)).1 ∈ S ↔ t ∈ S)

theorem IsStarClosed.of_sameSupport {S : Set τ} (hS : g.IsStarClosed S a) (h : SameSupport a c) :
    g.IsStarClosed S c :=
  fun t d hd => hS t d ((h d).2 hd)

variable (hv : ∀ f, g.vertexMap f = 1) {S : Set τ}

include hv in
/-- Moving respects the gluing. -/
theorem glued_movePoint (h : SameSupport a c) (hS : g.IsStarClosed S a)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (hpq : g.Glued p q) :
    g.Glued ⟨p.1, movePoint S a c p.1 p.2⟩ ⟨q.1, movePoint S a c q.1 q.2⟩ := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  obtain ⟨d, hd, ht, hc⟩ := hpq
  simp only [hv, Equiv.Perm.one_apply] at hc
  obtain rfl : x' = x := Subtype.ext (funext hc)
  refine ⟨d, (movePoint_eq_zero_iff h S t x' d).2 hd, ht, fun i => ?_⟩
  simp only [hv, Equiv.Perm.one_apply]
  refine congrFun (congrArg Subtype.val ?_) i
  show movePoint S a c t' x' = movePoint S a c t x'
  by_cases had : a d = 0
  · have := hS t d had
    obtain rfl : (g.partner (t, d)).1 = t' := ht
    unfold movePoint
    by_cases ht' : t ∈ S <;> simp [this, ht']
  · have hfix : moveTo a c x' = x' :=
      stdSimplex.ext (funext fun i => by
        rw [moveTo_apply, cellRatio_eq_zero had hd]; ring)
    unfold movePoint
    split_ifs <;> simp [hfix]

/-- The homeomorphism of the glued space that moves `a` to `c` in the tetrahedra of `S`. -/
def cellMoveHomeo (h : SameSupport a c) (hS : g.IsStarClosed S a) : g.space ≃ₜ g.space where
  toFun := Quot.map (fun p => ⟨p.1, movePoint S a c p.1 p.2⟩)
    fun _ _ => glued_movePoint hv h hS
  invFun := Quot.map (fun p => ⟨p.1, movePoint S c a p.1 p.2⟩)
    fun _ _ => glued_movePoint hv h.symm (hS.of_sameSupport h)
  left_inv := by
    rintro ⟨t, x⟩
    exact congrArg (fun z => Quot.mk g.Glued ⟨t, z⟩) (movePoint_movePoint h S t x)
  right_inv := by
    rintro ⟨t, x⟩
    exact congrArg (fun z => Quot.mk g.Glued ⟨t, z⟩) (movePoint_movePoint h.symm S t x)
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun t => (continuous_sigmaMk (i := t)
      (σ := fun _ : τ => ↥(stdSimplex ℝ (Fin 4)))).comp (continuous_movePoint S t)
  continuous_invFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun t => (continuous_sigmaMk (i := t)
      (σ := fun _ : τ => ↥(stdSimplex ℝ (Fin 4)))).comp (continuous_movePoint S t)

theorem cellMoveHomeo_mk (h : SameSupport a c) (hS : g.IsStarClosed S a)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    cellMoveHomeo hv h hS (Quot.mk _ p) = Quot.mk _ ⟨p.1, movePoint S a c p.1 p.2⟩ :=
  rfl

include hv in
/-- The tetrahedra in which the point with coordinates `c` is a given point of the space form
such a family. -/
theorem isStarClosed_setOf_mk_eq (z : g.space) (h : SameSupport a c) :
    g.IsStarClosed {t | Quot.mk g.Glued ⟨t, c⟩ = z} a := by
  intro t d hd
  have e : Quot.mk g.Glued ⟨t, c⟩ = Quot.mk g.Glued ⟨(g.partner (t, d)).1, c⟩ :=
    Quot.sound ⟨d, (h d).1 hd, rfl, fun i => by simp [hv]⟩
  simp only [Set.mem_ofPred_eq, e]

end TetrahedralGluing

end
