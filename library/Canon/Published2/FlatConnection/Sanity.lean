/-
Tests for flat connections on the dual complex of a triangulated three-manifold.
-/
import Canon.Published2.FlatConnection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Tests for flat connections on the dual complex of a triangulation

* Differences of functions on the tetrahedra are flat, and gauge transformations keep flat
  connections flat.
* On the sphere, triangulated by two tetrahedra, every flat connection is a difference of a
  function.  On the lens space `L(5, 2)`, glued from one tetrahedron, the flat connections are the
  elements of the group whose fifth power is the unit.
-/

namespace Published2.FlatConnectionSanity

open EdgeDegree

variable {τ G : Type*} [Group G]

/-- The differences of a function on the tetrahedra are a flat connection. -/
theorem isFlatConnection_of_function (g : TetrahedralGluing τ) (h : τ → G) :
    IsFlatConnection g fun f => (h f.1)⁻¹ * h (g.partner f).1 := by
  refine ⟨fun f => by simp [g.partner_partner], fun x n hx => ?_⟩
  have h1 : ∀ n, ((List.range n).map fun i => (h ((next g)^[i] x).1.1)⁻¹ *
      h (g.partner (((next g)^[i] x).1.1, ((next g)^[i] x).1.2.2)).1).prod =
        (h x.1.1)⁻¹ * h ((next g)^[n] x).1.1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Function.iterate_succ_apply']
      simp [next, mul_assoc]
  rw [h1, hx, inv_mul_cancel]

/-- A gauge transformation takes flat connections to flat connections. -/
theorem isFlatConnection_gauge {g : TetrahedralGluing τ} {w : τ × Fin 4 → G}
    (hw : IsFlatConnection g w) (h : τ → G) :
    IsFlatConnection g fun f => (h f.1)⁻¹ * w f * h (g.partner f).1 := by
  refine ⟨fun f => by simp [g.partner_partner, hw.apply_partner, mul_assoc], fun x n hx => ?_⟩
  have h1 : ∀ n, ((List.range n).map fun i => (h ((next g)^[i] x).1.1)⁻¹ *
      w (((next g)^[i] x).1.1, ((next g)^[i] x).1.2.2) *
        h (g.partner (((next g)^[i] x).1.1, ((next g)^[i] x).1.2.2)).1).prod =
      (h x.1.1)⁻¹ * ((List.range n).map fun i =>
        w (((next g)^[i] x).1.1, ((next g)^[i] x).1.2.2)).prod * h ((next g)^[n] x).1.1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Function.iterate_succ_apply']
      simp [next, mul_assoc]
  rw [h1, hx, hw.prod_eq_one x n hx, mul_one, inv_mul_cancel]

/-- A gluing is determined by its vertex maps and the tetrahedra across the faces. -/
theorem gluing_ext {g g' : TetrahedralGluing τ} (h : ∀ f, (g.partner f).1 = (g'.partner f).1)
    (h' : ∀ f a, g.vertexMap f a = g'.vertexMap f a) : g = g' := by
  have h1 : g.vertexMap = g'.vertexMap := funext fun f => Equiv.ext (h' f)
  have h2 : g.partner = g'.partner := funext fun f =>
    Prod.ext (h f) ((g.vertexMap_self f).symm.trans ((h' f f.2).trans (g'.vertexMap_self f)))
  cases g
  cases g'
  subst h1 h2
  rfl

/-- The sphere, as two tetrahedra whose faces with the same number are glued. -/
def sphere : TetrahedralGluing Bool where
  partner f := (!f.1, f.2)
  vertexMap _ := 1
  partner_partner := by simp
  partner_ne := by simp [Prod.ext_iff]
  vertexMap_self _ := rfl
  vertexMap_partner := by simp

/-- On the sphere, glued in this way, every flat connection is the difference of a function. -/
theorem exists_function_of_isFlatConnection {g : TetrahedralGluing Bool}
    (hg : ∀ f, (g.partner f).1 = !f.1) (hg' : ∀ f a, g.vertexMap f a = a) {w : Bool × Fin 4 → G}
    (hw : IsFlatConnection g w) : ∃ h : Bool → G, ∀ f, w f = (h f.1)⁻¹ * h (!f.1) := by
  obtain rfl : g = sphere := gluing_ext hg hg'
  have h1 : ∀ t a, w (!t, a) = (w (t, a))⁻¹ := fun t a => hw.apply_partner (t, a)
  have h2 : ∀ a, w (false, a) = w (false, 0) := fun a => by
    by_cases ha : 0 = a
    · rw [ha]
    · have h3 := hw.prod_eq_one ⟨(false, 0, a), ha⟩ 2 rfl
      have h4 : w (false, a) * (w (true, 0) * 1) = 1 := h3
      have h5 : w (true, 0) = (w (false, 0))⁻¹ := h1 false 0
      rwa [mul_one, h5, mul_inv_eq_one] at h4
  refine ⟨fun t => if t then w (false, 0) else 1, fun ⟨t, a⟩ => ?_⟩
  cases t
  · simp [h2]
  · have h3 := h1 false a
    simp [← h2 a, ← h3]

/-- The lens space `L(5, 2)`, as one tetrahedron: the face `0` is glued to the face `1` and the face
`2` to the face `3`. -/
def lensSpace : TetrahedralGluing Unit :=
  let p : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
  let q : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
  { partner := fun f => ((), ![1, 0, 3, 2] f.2)
    vertexMap := fun f => ![p, p⁻¹, q, q⁻¹] f.2
    partner_partner := by decide
    partner_ne := by decide
    vertexMap_self := by decide
    vertexMap_partner := by decide }

/-- The flat connections on the lens space `L(5, 2)`, glued in this way, are given by the elements
of the group whose fifth power is the unit. -/
theorem isFlatConnection_iff_exists_pow_five {g : TetrahedralGluing Unit}
    (hg : ∀ f a, g.vertexMap f a =
      ![![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 0, 3, 1], ![1, 3, 0, 2]] f.2 a) {w : Unit × Fin 4 → G} :
    IsFlatConnection g w ↔ ∃ x : G, x ^ 5 = 1 ∧ ∀ f, w f = x ^ (![1, 4, 3, 2] f.2 : ℕ) := by
  obtain rfl : g = lensSpace := gluing_ext (fun _ => rfl) fun f a => (hg f a).trans (by
    revert f a
    decide)
  constructor
  · intro hw
    have h1 : w ((), 1) = (w ((), 0))⁻¹ := hw.apply_partner ((), 0)
    have h2 : w ((), 2) = (w ((), 3))⁻¹ := hw.apply_partner ((), 3)
    let y : Corner Unit := ⟨((), 0, 1), by decide⟩
    let z : Corner Unit := ⟨((), 0, 2), by decide⟩
    have h3 : w ((), 1) * (w ((), 3) * (w ((), 1) * 1)) = 1 := hw.prod_eq_one y 3 (by decide)
    have h4 : w ((), 2) * (w ((), 2) * (w ((), 1) * 1)) = 1 := hw.prod_eq_one z 3 (by decide)
    have h5 : w ((), 3) = w ((), 0) ^ 2 := by
      rw [h1, mul_one, inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at h3
      rw [sq, h3]
    have h6 : w ((), 0) ^ 5 = 1 := by
      rw [← inv_one, ← h4, h1, h2, h5]
      group
    refine ⟨w ((), 0), h6, fun ⟨_, a⟩ => ?_⟩
    fin_cases a
    · exact (pow_one _).symm
    · exact h1.trans (inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact h6))
    · exact h2.trans (inv_eq_of_mul_eq_one_left (by rw [h5, ← pow_add]; exact h6))
    · exact h5
  · rintro ⟨x, hx, hw⟩
    have hpow : ∀ n, 5 ∣ n → x ^ n = 1 := fun n ⟨m, hm⟩ => by rw [hm, pow_mul, hx, one_pow]
    have hnext : ∀ y : Corner Unit, (next lensSpace)^[3] y = y ∧ (next lensSpace)^[1] y ≠ y ∧
        (next lensSpace)^[2] y ≠ y ∧
        5 ∣ ![1, 4, 3, 2] y.1.2.2 + (![1, 4, 3, 2] ((next lensSpace)^[1] y).1.2.2 +
          ![1, 4, 3, 2] ((next lensSpace)^[2] y).1.2.2) := by
      decide
    have hinv : ∀ f, 5 ∣ ![1, 4, 3, 2] (lensSpace.partner f).2 + ![1, 4, 3, 2] f.2 := by
      decide
    refine ⟨fun f => ?_, fun y n => ?_⟩
    · rw [eq_inv_iff_mul_eq_one, hw, hw, ← pow_add]
      exact hpow _ (hinv f)
    · obtain ⟨h3, h1, h2, h5⟩ := hnext y
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        match n, ih, hn with
        | 0, _, _ => rfl
        | 1, _, hn => exact absurd hn h1
        | 2, _, hn => exact absurd hn h2
        | n + 3, ih, hn =>
          have h4 : ∀ i, (next lensSpace)^[3 + i] y = (next lensSpace)^[i] y :=
            fun i => by rw [add_comm, Function.iterate_add_apply, h3]
          rw [add_comm] at hn ⊢
          rw [List.range_add, List.map_append, List.prod_append, List.map_map]
          simp only [Function.comp_def, h4]
          rw [ih n (by omega) ((h4 n).symm.trans hn), mul_one]
          change w _ * (w _ * (w _ * 1)) = 1
          rw [hw, hw, hw, mul_one, ← pow_add, ← pow_add]
          exact hpow _ h5

end Published2.FlatConnectionSanity
