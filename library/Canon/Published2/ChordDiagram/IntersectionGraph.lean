import Canon.FareySet.Basic
import Canon.Topology.Knot.FiniteType.ChordDiagram.Circular
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Circular.ZMod

/-!
# The intersection graph of a chord diagram

The vertices of the intersection graph are the chords, and two of them are joined by an edge when
the chords intersect, that is, when their ends alternate around the circle. The chord diagram is
given with a base point on the circle, as a pairing of the points `0, …, 2 n - 1`, numbered in the
order in which one meets them; another base point gives an isomorphic graph.

## Main definitions

* `Published2.IntersectionGraph.Chord σ`: the chords of the diagram given by the pairing `σ`.
* `Published2.IntersectionGraph.Chord.Intersect a b`: the chords `a` and `b` intersect.
* `Published2.IntersectionGraph.intersectionGraph σ`: the intersection graph.
* `Published2.IntersectionGraph.determinant D`: the determinant modulo `2` of its adjacency matrix.
-/

namespace Published2.IntersectionGraph

open CircularChordDiagram

variable {n : ℕ} {σ : Pairing n}

/-- The chords of the chord diagram given by the pairing `σ` of the points `0, …, 2 n - 1` of the
circle: the two-element sets of points that are paired with each other. There are `n` of them, and
no two of them have a point in common.

See more: cdm-vassiliev-book p.80
See more: cdm-vassiliev-book p.99 -/
abbrev Chord (σ : Pairing n) : Type :=
  {c : Sym2 (Fin (2 * n)) // ∃ x, c = s(x, σ.toPerm x)}

/-- Two chords of a chord diagram intersect when their ends `a₁`, `a₂` and `b₁`, `b₂` appear in
the interlacing order `a₁`, `b₁`, `a₂`, `b₂` along the circle. Read from the base point, the first
of these four points is an end of either of the two chords.

See more: cdm-vassiliev-book p.116 -/
def Chord.Intersect (a b : Chord σ) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : Fin (2 * n), a.1 = s(a₁, a₂) ∧ b.1 = s(b₁, b₂) ∧
    (a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ ∨ b₁ < a₁ ∧ a₁ < b₂ ∧ b₂ < a₂)

theorem Chord.Intersect.symm {a b : Chord σ} (h : a.Intersect b) : b.Intersect a := by
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h⟩ := h
  exact ⟨b₁, b₂, a₁, a₂, hb, ha, h.symm⟩

theorem Chord.not_intersect_self (a : Chord σ) : ¬ a.Intersect a := by
  rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h⟩
  rcases Sym2.eq_iff.mp (ha.symm.trans hb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Two chords intersect exactly when the ends of one of them separate the ends of the other in the
cyclic order of the points of the circle. -/
theorem Chord.intersect_iff_crosses {a b : Chord σ} :
    a.Intersect b ↔ FareySet.Crosses a.1 b.1 := by
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h | h⟩
    · exact ⟨a₁, a₂, b₁, b₂, ha, hb, Fin.sbtw_iff.2 (by omega), Fin.sbtw_iff.2 (by omega)⟩
    · exact ⟨a₁, a₂, b₂, b₁, ha, hb.trans Sym2.eq_swap, Fin.sbtw_iff.2 (by omega),
        Fin.sbtw_iff.2 (by omega)⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩
    rw [Fin.sbtw_iff] at h₁ h₂
    rcases lt_or_ge a₁ a₂ with h | h <;> rcases lt_or_ge b₁ b₂ with h' | h'
    · exact ⟨a₁, a₂, b₁, b₂, ha, hb, by omega⟩
    · exact ⟨a₁, a₂, b₂, b₁, ha, hb.trans Sym2.eq_swap, by omega⟩
    · exact ⟨a₂, a₁, b₁, b₂, ha.trans Sym2.eq_swap, hb, by omega⟩
    · exact ⟨a₂, a₁, b₂, b₁, ha.trans Sym2.eq_swap, hb.trans Sym2.eq_swap, by omega⟩

/-- The intersection graph `Γ(D)` of the chord diagram `D` given by the pairing `σ`: its vertices
are the chords of `D`, and two vertices are joined by an edge, one only, exactly when the two
chords intersect. Another base point on the circle gives an isomorphic graph.

See more: cdm-vassiliev-book p.116
See more: standard textbooks -/
def intersectionGraph (σ : Pairing n) : SimpleGraph (Chord σ) where
  Adj := Chord.Intersect
  symm := ⟨fun _ _ => Chord.Intersect.symm⟩
  loopless := ⟨Chord.not_intersect_self⟩

/-- A rotation of the numbering keeps the cyclic order of the points. -/
theorem sbtw_finRotate {m : ℕ} (a b c : Fin m) :
    sbtw (finRotate m a) (finRotate m b) (finRotate m c) ↔ sbtw a b c := by
  obtain _ | m := m
  · exact a.elim0
  have e : ∀ x : Fin (m + 1), (finRotate (m + 1) x).val = if x.val = m then 0 else x.val + 1 := by
    intro x
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
  have := a.isLt; have := b.isLt; have := c.isLt
  rw [Fin.sbtw_iff, Fin.sbtw_iff]
  simp only [Fin.lt_def, e]
  split_ifs <;> omega

/-- Moving the base point does not change the intersection graph, up to isomorphism. -/
theorem nonempty_iso_rotate (σ : Pairing n) :
    Nonempty (intersectionGraph σ ≃g intersectionGraph σ.rotate) := by
  have h : ∀ y, σ.rotate.toPerm (finRotate _ y) = finRotate _ (σ.toPerm y) := fun y => by
    change (finRotate (2 * n) * σ.1 * (finRotate (2 * n))⁻¹) (finRotate _ y) = _
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  refine ⟨⟨Equiv.ofBijective (fun c => ⟨c.1.map (finRotate _), ?_⟩) ⟨fun a b hab => ?_,
    fun c => ?_⟩, fun {a b} => (Chord.intersect_iff_crosses.trans ⟨?_, ?_⟩).trans
      Chord.intersect_iff_crosses.symm⟩⟩
  · obtain ⟨x, hx⟩ := c.2
    exact ⟨finRotate _ x, by rw [hx, Sym2.map_mk, h]⟩
  · exact Subtype.ext (Sym2.map.injective (finRotate _).injective (congrArg Subtype.val hab))
  · obtain ⟨c, x, rfl⟩ := c
    obtain ⟨y, rfl⟩ := (finRotate _).surjective x
    exact ⟨⟨s(y, σ.toPerm y), y, rfl⟩, Subtype.ext (congrArg (fun z => s(_, z)) (h y).symm)⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩
    obtain ⟨a₁, rfl⟩ := (finRotate _).surjective a₁
    obtain ⟨a₂, rfl⟩ := (finRotate _).surjective a₂
    obtain ⟨b₁, rfl⟩ := (finRotate _).surjective b₁
    obtain ⟨b₂, rfl⟩ := (finRotate _).surjective b₂
    exact ⟨a₁, a₂, b₁, b₂, Sym2.map.injective (finRotate _).injective ha,
      Sym2.map.injective (finRotate _).injective hb, (sbtw_finRotate _ _ _).mp h₁,
      (sbtw_finRotate _ _ _).mp h₂⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩
    exact ⟨_, _, _, _, congrArg (Sym2.map _) ha, congrArg (Sym2.map _) hb,
      (sbtw_finRotate _ _ _).mpr h₁, (sbtw_finRotate _ _ _).mpr h₂⟩

open Classical in
/-- The determinant, over the field with two elements, of the adjacency matrix of the intersection
graph of a chord diagram on the circle. It is `1` when the matrix is nondegenerate and `0`
otherwise.

See more: cdm-vassiliev-book p.202 -/
noncomputable def determinant : CircularChordDiagram n → ZMod 2 :=
  Quot.lift (fun σ => ((intersectionGraph σ).adjMatrix (ZMod 2)).det) fun σ τ h => by
    subst h
    obtain ⟨e⟩ := nonempty_iso_rotate σ
    rw [← e.reindex_adjMatrix (ZMod 2), Matrix.det_reindex_self]

end Published2.IntersectionGraph
