/-
Tests for the meridians of the arcs of a link.
-/
import Canon.Published3.Knot.ArcMeridian
import Canon.Published3.Diagram.ArcLabelling
import Canon.Lemmas.Links3.Knot.ArcMeridian
import Canon.Lemmas.Links3.Knot.UnknotAngle

/-!
# Tests for `Published3.IsArcMeridian`

Each arc of a link that is seen from above has exactly one meridian at each base point, and for a
link with a plane diagram the meridians are a labelling of the arcs of the diagram.  Around the
unknot, the unit circle run counterclockwise, the meridian makes one turn, in the direction of the
right-hand rule.
-/

namespace Published3.IsArcMeridian

open scoped Manifold unitInterval
open Diagram Real

section General

variable {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The meridian of an arc, at a given base point, is unique. -/
theorem eq_of_isArcMeridian {i : Fin n} {t : ℝ} {x : L.complement}
    {g g' : FundamentalGroup L.complement x} (h : IsArcMeridian L i t g)
    (h' : IsArcMeridian L i t g') : g = g' :=
  h.unique h'

/-- The meridian depends on the point of the link, not on its parameter. -/
theorem add_two_pi (i : Fin n) (t : ℝ) {x : L.complement} (g : FundamentalGroup L.complement x) :
    IsArcMeridian L i (t + 2 * π) g ↔ IsArcMeridian L i t g := by
  have h1 : L i (t + 2 * π) = L i t := L.periodic i t
  have h2 : deriv (L i) (t + 2 * π) = deriv (L i) t := periodic_deriv i t
  have h3 : ∀ p q, IsArrowUnder L i (t + 2 * π) p q ↔ IsArrowUnder L i t p q := fun p q => by
    rw [IsArrowUnder, IsArrowUnder, h1, h2]
  simp only [IsArcMeridian, h3]

/-- **The meridians label the arcs of a diagram.**  Let the link `L` have the plane diagram `D` as
its projection.  At every base point that is seen from above there is a labelling of the arcs of `D`
by elements of the group of `L` that gives every arc its meridian. -/
theorem exists_isArcLabelling {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {x : L.complement}
    (hx : IsSeenFromAbove L x) : ∃ f : Fin n → ℝ → FundamentalGroup L.complement x,
      IsArcLabelling D f ∧ ∀ i t, ¬ IsUndercrossing D i t → IsArcMeridian L i t (f i t) := by
  classical
  have hreg : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := by
    intro i t h
    refine D.deriv_ne_zero i t ?_
    have h1 : D i = fun t => vertProj (L i t) := funext (hD.1 i)
    rw [h1, deriv_vertProj_link, h]
  have htop : ∀ i t, ¬ IsUndercrossing D i t → ∀ j s, vertProj (L j s) = vertProj (L i t) →
      L i t 2 ≤ L j s 2 → L j s = L i t := by
    intro i t hu j s hp hle
    by_cases hs : SameParam i j t s
    · obtain ⟨rfl, k, hk⟩ := hs
      rw [show t = s + k * (2 * π) by linarith]
      exact ((L.periodic i).int_mul k s).symm
    · have h1 : D i t = D j s := by rw [hD.1, hD.1, hp]
      have h2 : D.IsOver i t := by
        by_contra hover
        exact hu ⟨⟨i, j, t, s, rfl, h1.symm, hs⟩, hover⟩
      exact absurd ((hD.2 i j t s h1 hs).1 h2) (not_lt.2 hle)
  let f : Fin n → ℝ → FundamentalGroup L.complement x :=
    fun i t => if h : ∃ g, IsArcMeridian L i t g then h.choose else 1
  have hf : ∀ i t, (∃ g : FundamentalGroup L.complement x, IsArcMeridian L i t g) →
      IsArcMeridian L i t (f i t) := by
    intro i t h
    simp only [f, dif_pos h]
    exact h.choose_spec
  refine ⟨f, ⟨fun i t => ?_, fun i s t h => ?_⟩, fun i t h =>
    hf i t (exists_isArcMeridian (hreg i t) (htop i t h) hx)⟩
  · have h1 : (fun g : FundamentalGroup L.complement x => IsArcMeridian L i (t + 2 * π) g) =
        fun g => IsArcMeridian L i t g := funext fun g => propext (add_two_pi i t g)
    simp only [f, h1]
  · have hs := hf i s (exists_isArcMeridian (hreg i s) (htop i s (h s Set.left_mem_uIcc)) hx)
    have ht := hf i t (exists_isArcMeridian (hreg i t) (htop i t (h t Set.right_mem_uIcc)) hx)
    exact hs.eq_of_forall_mem_uIcc (fun u _ => hreg i u) (fun u hu => htop i u (h u hu)) ht

end General

/-! ### The unknot -/

/-- A point that can be seen from above past the unit circle has a number off the negative real
axis. -/
theorem unknotNumber_mem_slitPlane {p : EuclideanSpace ℝ (Fin 3)}
    (hp : IsSeenFromAbove Knot.unknot p) : unknotNumber p ∈ Complex.slitPlane := by
  by_cases h : √(p 0 ^ 2 + p 1 ^ 2) - 1 = 0
  · left
    obtain ⟨t, h2, h3⟩ := exists_cos_eq_sin_eq (by rwa [sub_eq_zero, sqrt_eq_one] at h)
    exact hp 0 t (by ext k; fin_cases k; exacts [h2, h3])
  · exact Or.inr h

/-- A point over which no point of the unit circle lies is seen from above. -/
theorem isSeenFromAbove_of_mem_slitPlane {p : EuclideanSpace ℝ (Fin 3)}
    (hp : unknotNumber p ∈ Complex.slitPlane) : IsSeenFromAbove Knot.unknot p := by
  intro i t h
  have h0 : cos t = p 0 := congrArg (fun v => v 0) h
  have h1 : sin t = p 1 := congrArg (fun v => v 1) h
  have h2 : √(p 0 ^ 2 + p 1 ^ 2) - 1 = 0 := by
    rw [← h0, ← h1, cos_sq_add_sin_sq, sqrt_one, sub_self]
  exact hp.resolve_right fun h => h h2

/-- The straight path under the unit circle, at the depth `1`, is an arrow under it from right to
left. -/
theorem isArrowUnder_unknot (t : ℝ) : IsArrowUnder Knot.unknot 0 t
    (outerPoint t (-1) (by norm_num)) (innerPoint t (-1) (by norm_num)) := by
  obtain ⟨s, hs, h1, h2⟩ := exists_vertProj_lineMap_eq t (h := -1) (by norm_num)
  refine ⟨⟨s, hs, h1, ?_⟩, fun s hs j u h _ => eq_of_vertProj_eq_lineMap t _ hs h, ?_⟩
  · rw [h2]
    show (-1 : ℝ) < 0
    norm_num
  · rw [planeDet_innerPoint_sub_outerPoint]
    norm_num

/-- **The meridian of the unknot.**  Around the unit circle of the plane `z = 0`, run
counterclockwise, the meridian makes one turn, in the direction of the right-hand rule. -/
theorem unknotTurns_eq {t : ℝ} {x : Knot.unknot.complement}
    {g : FundamentalGroup Knot.unknot.complement x} (hg : IsArcMeridian Knot.unknot 0 t g) :
    unknotTurns x g = Multiplicative.ofAdd 1 := by
  have hx : IsSeenFromAbove Knot.unknot x := by
    obtain ⟨p, q, a, b, c, ha, -⟩ := hg
    simpa using ha 0
  have ho : ∀ s, IsSeenFromAbove Knot.unknot (overPath t s) := fun s =>
    isSeenFromAbove_of_mem_slitPlane (unknotNumber_overPath_mem t s.2)
  obtain ⟨a, ha⟩ := exists_path_isSeenFromAbove hx (by simpa using ho 1)
  have hc : ∀ s, IsSeenFromAbove Knot.unknot (((overPath t).trans a.symm) s) := by
    intro s
    rw [Path.trans_apply]
    split_ifs
    · exact ho _
    · exact ha _
  have h1 := hg.unique ⟨_, _, a, levelPath t (-1) (by norm_num), (overPath t).trans a.symm, ha, hc,
    coe_levelPath t _, isArrowUnder_unknot t, rfl⟩
  have h2 := HasAngle.of_mem_slitPlane a fun s => unknotNumber_mem_slitPlane (ha s)
  rw [h1]
  exact (h2.trans ((hasAngle_levelPath t).trans
    (((hasAngle_overPath t).trans h2.symm).add_int_mul 1))).unknotTurns_eq

/-- Neither the unit of the group of the unknot nor the inverse of a meridian is a meridian. -/
theorem not_one_and_not_inv (t : ℝ) (x : Knot.unknot.complement) :
    ¬ IsArcMeridian Knot.unknot 0 t (1 : FundamentalGroup Knot.unknot.complement x) ∧
      ∀ g : FundamentalGroup Knot.unknot.complement x, IsArcMeridian Knot.unknot 0 t g →
        ¬ IsArcMeridian Knot.unknot 0 t g⁻¹ := by
  refine ⟨fun h => ?_, fun g h h' => ?_⟩
  · have h1 := unknotTurns_eq h
    rw [map_one] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · have h1 := unknotTurns_eq h'
    rw [map_inv, unknotTurns_eq h] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Published3.IsArcMeridian
