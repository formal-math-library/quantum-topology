/-
Tests for voltage coverings of triangulations.
-/
import Canon.Published3.Triangulation.OrientationCover
import Canon.Published3.Triangulation.VoltageCover
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tests for voltage coverings

* The group acts on the covering from the left (`partner_mul_left`), and the covering is glued over
  the triangulation (`fst_partner`).
* Voltages that differ by a choice of sheets over the tetrahedra give isomorphic coverings
  (`isIso_of_gauge`); without voltages the sheets are not connected (`snd_partner_one`).
* The orientation double cover is the covering with the two signs as voltages
  (`voltageCover_sign`).
* The boundary of the four-simplex, glued from five tetrahedra, covers a lens space glued from one
  tetrahedron, with the group `ℤ/5` (`mem_range_simplexVertex`, `simplexVertex_glued`,
  `exists_neighbourly`).
-/

namespace Published3.voltageCover.Sanity

variable {τ G : Type*} [Group G] (g : TetrahedralGluing τ) (z : τ × Fin 4 → G)
  (hz : ∀ f, z (g.partner f) = (z f)⁻¹)

/-- The covering is glued over the triangulation. -/
theorem fst_partner (t : τ) (h : G) (a : Fin 4) :
    (((voltageCover g z hz).partner ((t, h), a)).1.1,
      ((voltageCover g z hz).partner ((t, h), a)).2) = g.partner (t, a) ∧
        (voltageCover g z hz).vertexMap ((t, h), a) = g.vertexMap (t, a) :=
  ⟨rfl, rfl⟩

/-- The group acts on the covering by multiplication from the left. -/
theorem partner_mul_left (k h : G) (t : τ) (a : Fin 4) :
    (voltageCover g z hz).partner ((t, k * h), a) =
      ((((voltageCover g z hz).partner ((t, h), a)).1.1,
        k * ((voltageCover g z hz).partner ((t, h), a)).1.2),
        ((voltageCover g z hz).partner ((t, h), a)).2) := by
  simp [voltageCover, mul_assoc]

/-- If all voltages are `1`, no sheet is glued to another one. -/
theorem snd_partner_one (f : (τ × G) × Fin 4) :
    ((voltageCover g (1 : τ × Fin 4 → G) fun _ => inv_one.symm).partner f).1.2 = f.1.2 :=
  mul_one _

/-- Other names for the sheets over the tetrahedra change the voltages, but not the covering up to
isomorphism. -/
theorem isIso_of_gauge (c : τ → G) (z' : τ × Fin 4 → G) (hz' : ∀ f, z' (g.partner f) = (z' f)⁻¹)
    (h : ∀ f, z' f = (c f.1)⁻¹ * z f * c (g.partner f).1) :
    (voltageCover g z hz).IsIso (voltageCover g z' hz') := by
  refine ⟨⟨fun x => (x.1, x.2 * c x.1), fun x => (x.1, x.2 * (c x.1)⁻¹), fun x => by simp,
    fun x => by simp⟩, fun _ => 1, fun f => ⟨?_, by simp [voltageCover]⟩⟩
  simp [voltageCover, h, mul_assoc]

/-- The orientation double cover is the covering with the group of the two signs in which the
voltage of a face is minus the sign of its vertex map. -/
theorem voltageCover_sign :
    voltageCover g (fun f => -Equiv.Perm.sign (g.vertexMap f)) (fun f => by
      rw [g.vertexMap_partner, Equiv.Perm.sign_inv, Int.units_inv_eq_self]) = orientationCover g := by
  simp only [voltageCover, orientationCover, mul_comm]

/-! ### A lens space and the four-simplex -/

/-- The maps of the labels in the gluing of one tetrahedron that gives a lens space. -/
def lensMap : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩]

/-- A lens space, glued from one tetrahedron. -/
def lens : TetrahedralGluing Unit where
  partner f := (f.1, f.2.rev)
  vertexMap f := lensMap f.2
  partner_partner f := by simp
  partner_ne f h := by
    have h2 : f.2.rev = f.2 := congrArg Prod.snd h
    exact absurd h2 (by revert f; decide)
  vertexMap_self f := by revert f; decide
  vertexMap_partner f := by revert f; decide

/-- The voltages of the faces of the lens space, in the cyclic group of order five. -/
def lensVoltage (f : Unit × Fin 4) : Multiplicative (ZMod 5) :=
  Multiplicative.ofAdd ((f.2 : ℕ) + 1 : ZMod 5)

/-- The covering of the lens space with five sheets. -/
def sphere : TetrahedralGluing (Unit × Multiplicative (ZMod 5)) :=
  voltageCover lens lensVoltage (by decide)

/-- The five vertices of the covering, as those of a four-simplex. -/
def simplexVertex (t : Unit × Multiplicative (ZMod 5)) (c : Fin 4) : ZMod 5 :=
  t.2.toAdd + 1 + (c : ℕ)

/-- Each of the five tetrahedra is the facet of the four-simplex opposite one of the vertices. -/
theorem mem_range_simplexVertex (h : Multiplicative (ZMod 5)) (x : ZMod 5) :
    x ∈ Set.range (simplexVertex ((), h)) ↔ x ≠ h.toAdd := by
  simp only [Set.mem_range]
  revert h x
  decide

/-- The tetrahedra are glued along the common triangles of the facets. -/
theorem simplexVertex_glued (f : (Unit × Multiplicative (ZMod 5)) × Fin 4) (c : Fin 4)
    (hc : c ≠ f.2) :
    simplexVertex (sphere.partner f).1 (sphere.vertexMap f c) = simplexVertex f.1 c := by
  revert f c
  decide

/-- A triangulation by one tetrahedron can have a covering with five sheets in which every two
tetrahedra have a common face. -/
theorem exists_neighbourly :
    ∃ (g : TetrahedralGluing Unit) (z : Unit × Fin 4 → Multiplicative (ZMod 5))
      (hz : ∀ f, z (g.partner f) = (z f)⁻¹), ∀ h k, h ≠ k →
        ∃ a, ((voltageCover g z hz).partner (((), h), a)).1 = ((), k) :=
  ⟨lens, lensVoltage, by decide, by decide⟩

end Published3.voltageCover.Sanity
