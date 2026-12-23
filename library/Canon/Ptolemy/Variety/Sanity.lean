import Canon.Ptolemy.Variety
import Canon.Models.TruncatedDoubleAllCorners
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Tests for Ptolemy varieties

The doubled tetrahedron has explicit points in every size, which pin down the relation; a
constant assignment, one with a zero value and one that disagrees on identified points are no
points, and the doubled tetrahedron triangulates a manifold with collapsed boundary; in an ordered
gluing with shifted labels the values move along the vertex map and only the points of the glued
face are identified; a one-tetrahedron gluing, whose identifications force a zero, and a gluing
that is not ordered have an empty variety.
-/

namespace Ptolemy.Sanity

/-- The middle of the edge `0 2` is `(1, 0, 1, 0)` when `n = 2`. -/
theorem point_two (α : SubsimplexIndex 2) :
    (α.point 0 2 (by decide)).1 = ![1, 0, 1, 0] ∧ (α.point 1 3 (by decide)).1 = ![0, 1, 0, 1] := by
  have h := α.2
  simp only [Fin.sum_univ_four] at h
  constructor <;> ext k <;> fin_cases k <;> simp [SubsimplexIndex.point] <;> omega

/-- The point `α + eᵢ + eⱼ` has these entries in every size. -/
theorem point_apply {n : ℕ} (α : SubsimplexIndex n) :
    (α.point 0 3 (by decide)).1 0 = α.1 0 + 1 ∧ (α.point 0 3 (by decide)).1 1 = α.1 1 ∧
      (α.point 0 3 (by decide)).1 2 = α.1 2 ∧ (α.point 0 3 (by decide)).1 3 = α.1 3 + 1 := by
  simp [SubsimplexIndex.point]

/-- There is one subsimplex for `n = 2`, four for `n = 3` and ten for `n = 4`. -/
theorem card_subsimplexIndex :
    Fintype.card (SubsimplexIndex 2) = 1 ∧ Fintype.card (SubsimplexIndex 3) = 4 ∧
      Fintype.card (SubsimplexIndex 4) = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- For `n = 2` the points are the six middles of edges; the vertices are left out. -/
theorem index_two :
    (∃ p : Index 2, p.1 = ![1, 1, 0, 0]) ∧ (∀ p : Index 2, p.1 ≠ ![2, 0, 0, 0]) ∧
      ∀ (p : Index 2) (i : Fin 4), p.1 i ≤ 1 := by
  refine ⟨⟨⟨![1, 1, 0, 0], by decide⟩, rfl⟩, fun p hp => p.2.2 0 (by simp [hp]), fun p i => ?_⟩
  have h := p.2.1
  have := p.2.2 i
  simp only [Fin.sum_univ_four] at h
  fin_cases i <;> simp_all <;> omega

/-- For `n = 1` there is no point: all integral points are vertices. -/
theorem index_one : IsEmpty (Index 1) :=
  ⟨fun p => by
    have h := p.2.1
    have h0 := p.2.2 0; have h1 := p.2.2 1; have h2 := p.2.2 2; have h3 := p.2.2 3
    simp only [Fin.sum_univ_four] at h
    omega⟩

/-- For `n = 3` there is a point inside each face, and none outside the simplex of size `3`. -/
theorem index_three :
    (∃ p : Index 3, p.1 = ![0, 1, 1, 1]) ∧ (∃ p : Index 3, p.1 = ![2, 0, 0, 1]) ∧
      ∀ p : Index 3, p.1 ≠ ![1, 1, 1, 1] :=
  ⟨⟨⟨![0, 1, 1, 1], by decide⟩, rfl⟩, ⟨⟨![2, 0, 0, 1], by decide⟩, rfl⟩,
    fun p hp => absurd p.2.1 (by simp [hp, Fin.sum_univ_four])⟩

/-- Two tetrahedra glued along their corresponding faces by the identity of the vertex labels. -/
def twoTetrahedra : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- A product `∏ wᵢⱼ ^ (tᵢ tⱼ)` with `w₀₁ = 5`, `w₀₂ = 41`, `w₀₃ = 2`, `w₁₂ = 3`, `w₁₃ = 1`,
`w₂₃ = 7`, so that `2 · 3 + 5 · 7 = 41 · 1`. -/
noncomputable def weightProduct {n : ℕ} (p : Index n) : ℂ :=
  5 ^ (p.1 0 * p.1 1) * 41 ^ (p.1 0 * p.1 2) * 2 ^ (p.1 0 * p.1 3) *
    3 ^ (p.1 1 * p.1 2) * 7 ^ (p.1 2 * p.1 3)

/-- The doubled tetrahedron has a point with pairwise different values in every size. -/
theorem weightProduct_mem (n : ℕ) :
    (fun (_ : Fin 2) (p : Index n) => weightProduct p) ∈ variety twoTetrahedra n := by
  refine ⟨fun f b c _ _ h => h, fun _ p => by simp [weightProduct], fun f p q _ h => ?_,
    fun _ α => ?_⟩
  · obtain rfl : p = q := Subtype.ext (funext fun k => (h k).symm)
    rfl
  · simp [weightProduct, SubsimplexIndex.point, mul_add, add_mul, pow_add]
    ring

/-- The constant `1` is no point: `1 + 1 ≠ 1`. -/
theorem one_notMem : (fun (_ : Fin 2) (_ : Index 2) => (1 : ℂ)) ∉ variety twoTetrahedra 2 :=
  fun h => by simpa using h.2.2.2 0 ⟨![0, 0, 0, 0], by decide⟩

/-- Values `0` are not allowed, even where the relation holds. -/
theorem zero_notMem :
    (fun (_ : Fin 2) (p : Index 2) => if p.1 0 * p.1 3 = 1 then (0 : ℂ) else 1) ∉
      variety twoTetrahedra 2 :=
  fun h => h.2.1 0 ⟨![1, 0, 0, 1], by decide⟩ (by simp)

/-- Identified points must receive equal values. -/
theorem separate_notMem :
    (fun (t : Fin 2) (p : Index 2) => if t = 0 then weightProduct p else
      (2 : ℂ) ^ (p.1 0 * p.1 2)) ∉ variety twoTetrahedra 2 := by
  intro h
  have := h.2.2.1 (0, 2) ⟨![1, 1, 0, 0], by decide⟩ ⟨![1, 1, 0, 0], by decide⟩ rfl (fun _ => rfl)
  norm_num [weightProduct, twoTetrahedra, show ![1, 1, 0, 0] (2 : Fin 4) = 0 from rfl, show ![1, 1, 0, 0] (3 : Fin 4) = 0 from rfl] at this

/-- One tetrahedron, with the face `0` glued to the face `3` and the face `1` to the face `2`,
preserving the order of the vertices. -/
def foldedGluing : TetrahedralGluing Unit where
  partner f := ((), ![3, 2, 1, 0] f.2)
  vertexMap f := ![(finRotate 4)⁻¹, Equiv.swap 1 2, Equiv.swap 1 2, finRotate 4] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The folded tetrahedron is ordered and its variety is empty for `n = 2`: the gluing makes the
five values off the edge `0 3` equal, and the relation then forces a zero. -/
theorem foldedGluing_empty : foldedGluing.IsOrdered ∧ variety foldedGluing 2 = ∅ := by
  refine ⟨by unfold TetrahedralGluing.IsOrdered; decide,
    Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro c ⟨-, h0, hg, hr⟩
  have e := fun (a : Fin 4) (p q : Index 2) => hg ((), a) p q
  have e1 := e 1 ⟨![1, 0, 1, 0], by decide⟩ ⟨![1, 1, 0, 0], by decide⟩ rfl (by decide)
  have e2 := e 1 ⟨![0, 0, 1, 1], by decide⟩ ⟨![0, 1, 0, 1], by decide⟩ rfl (by decide)
  have e3 := e 0 ⟨![0, 1, 1, 0], by decide⟩ ⟨![1, 1, 0, 0], by decide⟩ rfl (by decide)
  have e4 := e 0 ⟨![0, 1, 0, 1], by decide⟩ ⟨![1, 0, 1, 0], by decide⟩ rfl (by decide)
  let α : SubsimplexIndex 2 := ⟨![0, 0, 0, 0], by decide⟩
  have r := hr () α
  have p03 : α.point 0 3 (by decide) = ⟨![1, 0, 0, 1], by decide⟩ := by decide
  have p12 : α.point 1 2 (by decide) = ⟨![0, 1, 1, 0], by decide⟩ := by decide
  have p01 : α.point 0 1 (by decide) = ⟨![1, 1, 0, 0], by decide⟩ := by decide
  have p23 : α.point 2 3 (by decide) = ⟨![0, 0, 1, 1], by decide⟩ := by decide
  have p02 : α.point 0 2 (by decide) = ⟨![1, 0, 1, 0], by decide⟩ := by decide
  have p13 : α.point 1 3 (by decide) = ⟨![0, 1, 0, 1], by decide⟩ := by decide
  rw [p03, p12, p01, p23, p02, p13] at r
  simp only at e1 e2 e3 e4
  rw [e2, e4, e3, e1] at r
  exact mul_ne_zero (h0 () ⟨![1, 0, 0, 1], by decide⟩) (h0 () ⟨![1, 1, 0, 0], by decide⟩)
    (by linear_combination r)

/-- The variety changes with the gluing: it is empty for the folded tetrahedron and not for the
doubled one. -/
theorem variety_depends_on_gluing :
    variety foldedGluing 2 = ∅ ∧ (variety twoTetrahedra 2).Nonempty :=
  ⟨foldedGluing_empty.2, _, weightProduct_mem 2⟩

/-- Two tetrahedra glued along all faces by the rotation `k ↦ k + 1` of the vertex labels. -/
def rotatedTetrahedra : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, (if f.1 = 0 then finRotate 4 else (finRotate 4)⁻¹) f.2)
  vertexMap f := if f.1 = 0 then finRotate 4 else (finRotate 4)⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A gluing that is not ordered, outside the source's setting, has the empty variety, even where
an assignment agrees along its vertex maps and satisfies the relation. -/
theorem rotatedTetrahedra_empty (n : ℕ) :
    ¬ rotatedTetrahedra.IsOrdered ∧ variety rotatedTetrahedra n = ∅ := by
  have h : ¬ rotatedTetrahedra.IsOrdered := by
    unfold TetrahedralGluing.IsOrdered
    decide
  exact ⟨h, Set.eq_empty_iff_forall_notMem.2 fun c hc => h hc.1⟩

/-- The gluing that triangulates the doubled truncated tetrahedron with its boundary spheres
collapsed has points in every size. -/
theorem triangulation_nonempty (n : ℕ) :
    (variety TruncatedDoubleFour.triangulation.gluing n).Nonempty :=
  ⟨_, weightProduct_mem n⟩

/-- Two tetrahedra, the faces `0` and `3` of each glued to one another by the shift of the labels
that preserves their order, the faces `1` and `2` to those of the other tetrahedron. -/
def shiftedTetrahedra : TetrahedralGluing (Fin 2) where
  partner f := ![(f.1, 3), (f.1.rev, 1), (f.1.rev, 2), (f.1, 0)] f.2
  vertexMap f := ![(finRotate 4)⁻¹, 1, 1, finRotate 4] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The values move along the vertex map, and only the points of the glued face are identified:
the weights `1, 2, 3, 1, 2, 1` of the edges give a point in every size, though the shift carries
the edge of weight `3` off the face to one of weight `1`. -/
theorem shifted_mem (n : ℕ) :
    (fun (_ : Fin 2) (p : Index n) =>
      (2 : ℂ) ^ (p.1 0 * p.1 2 + p.1 1 * p.1 3) * 3 ^ (p.1 0 * p.1 3)) ∈
        variety shiftedTetrahedra n := by
  refine ⟨by unfold TetrahedralGluing.IsOrdered; decide, fun _ p => by simp,
    fun f p q hp h => ?_, fun _ α => ?_⟩
  · obtain ⟨t, a⟩ := f
    fin_cases a
    all_goals
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [shiftedTetrahedra, Equiv.Perm.inv_def, finRotate_symm_apply,
        show (-1 : Fin 4) = 3 from rfl] at h0 h1 h2 h3 hp
      simp [h0, h1, h2, h3, hp]
  · simp [SubsimplexIndex.point, mul_add, add_mul, pow_add]
    ring

/-- Points inside a glued face are identified too: values that agree on the edges and differ at
the centres of the faces are no point. -/
theorem face_notMem :
    (fun (t : Fin 2) (p : Index 3) => weightProduct p *
      if t = 0 ∧ ∀ i, p.1 i ≤ 1 then (2 : ℂ) else 1) ∉ variety twoTetrahedra 3 := by
  intro h
  have := h.2.2.1 (0, 0) ⟨![0, 1, 1, 1], by decide⟩ ⟨![0, 1, 1, 1], by decide⟩ rfl (fun _ => rfl)
  norm_num [weightProduct, twoTetrahedra, Fin.forall_fin_succ] at this

/-- The relation is asked in every subsimplex: moved at one point of an edge it fails in one. -/
theorem subsimplex_notMem :
    (fun (_ : Fin 2) (p : Index 3) => weightProduct p *
      if p.1 0 = 2 ∧ p.1 1 = 1 then (2 : ℂ) else 1) ∉ variety twoTetrahedra 3 := by
  intro h
  let α : SubsimplexIndex 3 := ⟨![1, 0, 0, 0], by decide⟩
  have r := h.2.2.2 0 α
  have p03 : α.point 0 3 (by decide) = ⟨![2, 0, 0, 1], by decide⟩ := by decide
  have p12 : α.point 1 2 (by decide) = ⟨![1, 1, 1, 0], by decide⟩ := by decide
  have p01 : α.point 0 1 (by decide) = ⟨![2, 1, 0, 0], by decide⟩ := by decide
  have p23 : α.point 2 3 (by decide) = ⟨![1, 0, 1, 1], by decide⟩ := by decide
  have p02 : α.point 0 2 (by decide) = ⟨![2, 0, 1, 0], by decide⟩ := by decide
  have p13 : α.point 1 3 (by decide) = ⟨![1, 1, 0, 1], by decide⟩ := by decide
  rw [p03, p12, p01, p23, p02, p13] at r
  simp [weightProduct] at r
  norm_num at r

end Ptolemy.Sanity
