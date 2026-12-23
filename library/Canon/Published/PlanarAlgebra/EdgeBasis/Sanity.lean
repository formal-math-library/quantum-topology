/-
Tests for edge bases of a bipartite graph in a planar algebra.
-/
import Canon.Lemmas.Links.PlanarAlgebra.EdgeBasisWeights
import Canon.Lemmas.Links.PlanarAlgebra.PathBasis
import Canon.Lemmas.Links.PlanarAlgebra.WeightedScalar
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Canon.Published.PlanarAlgebra.EdgeBasis

/-!
# Tests for edge bases of a bipartite graph in a planar algebra

* Examples: two vertices joined by two edges, in the subfactor planar algebra with loop parameter
  two, and the path with three vertices, whose weights are not equal.
* Property: in a subfactor planar algebra the weights are a Perron–Frobenius eigenvector of the
  graph for the loop parameter. So a graph with another eigenvalue has no edge basis.
* One edge whose ends have different weights: an example, and the values at the reversed edge.
-/

noncomputable section

namespace Published.PlanarAlgebra

namespace EdgeBasisSanity

open ShadedPlanar BipartiteMultigraph BipartiteMultigraph.Sanity
open scoped ComplexConjugate

universe u v

/-- Example. Two vertices joined by two edges have an edge basis in the subfactor planar algebra
with loop parameter two. The projections are on no strand and on one strand, and both have trace
one. -/
theorem exists_edgeBasis_segment_two : ∃ B : EdgeBasis segmentOperations (Sanity.segment 2),
    B.depth = Bool.toNat ∧ B.weight = 1 := by
  classical
  let ξ : Bool → List (Sanity.segment 2).Dart := fun v => bif v then [edge 0] else []
  have hξ : ∀ v, IsPath false (ξ v) v := by
    rintro (_ | _)
    · rfl
    · exact ⟨rfl, rfl⟩
  have huniq : ∀ v, (Sanity.segment 2).side v = false → v = false := fun v h => h
  refine ⟨LoopFunction.pathBasis segment_pos segment_eigen rfl huniq hξ, funext fun v => ?_,
    funext fun v => ?_⟩
  · cases v <;> rfl
  · exact (LoopFunction.pathBasis_weight segment_pos segment_eigen rfl huniq hξ v).trans (div_one _)

/-- The path with three vertices, the middle one on the side `+`. -/
def cherry : BipartiteMultigraph (Fin 3) where
  adj a b := if (a = 1) ≠ (b = 1) then 1 else 0
  adj_comm a b := by revert a b; decide
  side a := a ≠ 1
  side_ne a b h := by revert a b; decide

theorem isPerronFrobenius_cherry : cherry.IsPerronFrobenius √2 ![1, √2, 1] := by
  refine ⟨by positivity, fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> simp
  · fin_cases v <;> simp [cherry, Fin.sum_univ_three]
    norm_num

/-- Example. The path with three vertices has an edge basis in its planar algebra, with the middle
vertex on no strand and the other ones on one strand. The weights are not equal. -/
theorem exists_edgeBasis_cherry :
    ∃ B : EdgeBasis (cherry.planarAlgebra ![1, √2, 1] isPerronFrobenius_cherry.2.1) cherry,
      B.depth = ![1, 0, 1] ∧ B.weight = ![1 / √2, 1, 1 / √2] := by
  classical
  let ξ : Fin 3 → List cherry.Dart := ![[⟨1, 0, ⟨0, by decide⟩⟩], [], [⟨1, 2, ⟨0, by decide⟩⟩]]
  have hξ : ∀ v, IsPath 1 (ξ v) v := by
    intro v
    fin_cases v
    · exact ⟨rfl, rfl⟩
    · rfl
    · exact ⟨rfl, rfl⟩
  have huniq : ∀ v, cherry.side v = false → v = 1 := by decide
  have hpos := isPerronFrobenius_cherry.2.1
  have heig := isPerronFrobenius_cherry.2.2
  refine ⟨LoopFunction.pathBasis hpos heig (by decide) huniq hξ, funext fun v => ?_,
    funext fun v => ?_⟩
  · fin_cases v <;> rfl
  · refine (LoopFunction.pathBasis_weight hpos heig (by decide) huniq hξ v).trans ?_
    fin_cases v <;> simp

/-- Property. In a subfactor planar algebra the weights of an edge basis are a Perron–Frobenius
eigenvector of the graph, and the eigenvalue is the loop parameter. -/
theorem isPerronFrobenius_weight {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {V : Type v} [Fintype V]
    {G : BipartiteMultigraph V} (B : EdgeBasis O G) : G.IsPerronFrobenius δ B.weight :=
  B.isPerronFrobenius_weight h

/-- Non-example. Two vertices joined by only one edge have no edge basis in the subfactor planar
algebra with loop parameter two. -/
theorem isEmpty_edgeBasis_segment_one :
    IsEmpty (EdgeBasis segmentOperations (Sanity.segment 1)) := by
  refine ⟨fun B => ?_⟩
  obtain ⟨-, hpos, h⟩ := isPerronFrobenius_weight segmentOperations_isSubfactor B
  have h0 := h false
  have h1 := h true
  rw [Fintype.sum_bool, show (Sanity.segment 1).adj false true = 1 from rfl,
    show (Sanity.segment 1).adj false false = 0 from rfl] at h0
  rw [Fintype.sum_bool, show (Sanity.segment 1).adj true true = 0 from rfl,
    show (Sanity.segment 1).adj true false = 1 from rfl] at h1
  push_cast at h0 h1
  linarith [hpos true]

/-- Joining two elements of the planar algebra of one edge whose ends have the weights one and
four. -/
theorem join_weightedOperations {k l m j : ℕ} (x y : ℂ) (hk : j ≤ 2 * k) (hl : j ≤ 2 * l)
    (hm : k + l = m + j) :
    join weightedOperations (s := false) (k := k) (l := l) (m := m) j x y hk hl hm =
      x * y * if j.bodd then 2⁻¹ else 1 := by
  have hj : (2 * k - j).bodd = j.bodd := by
    have h := congrArg Nat.bodd (Nat.sub_add_cancel hk)
    rw [Nat.bodd_add, Nat.bodd_mul] at h
    revert h
    cases (2 * k - j).bodd <;> cases j.bodd <;> simp
  show ((discs (Slice.disc 0 false :: Slice.disc (2 * k) true :: maxes (2 * k - j) j)).map
    fun | false => x | true => y).prod * extremaWeight false (maxes (2 * k - j) j) = _
  rw [extremaWeight_maxes]
  simp [discs_cons, discs_maxes, Slice.name?, shade, hj]
  cases j.bodd <;> simp

/-- Example. In the planar algebra of one edge whose ends have the weights one and four, the edge
has an edge basis. -/
theorem nonempty_edgeBasis_weighted : Nonempty (EdgeBasis weightedOperations (dipole 1)) := by
  have hstar : ∀ (c : Colour) (v : Bool), weightedOperations.star (c := c) (bif v then 2 else 1) =
      (bif v then 2 else 1 : ℂ) := by
    rintro c (_ | _)
    · exact map_one (starRingEnd ℂ)
    · exact map_ofNat (starRingEnd ℂ) 2
  have hb : ∀ v, (Bool.toNat v).bodd = (dipole 1).side v := by
    rintro (_ | _) <;> rfl
  refine ⟨
    { depth := Bool.toNat
      bodd_depth := hb
      proj := fun v => (bif v then 2 else 1 : ℂ)
      isMinimalProjection := fun v => (weightedOperations_isMinimalProjection _ _).2 ?_
      box := fun v w _ => (bif w then 2 else 1 : ℂ)
      mulStar_box := fun v w i j => ?_
      sum_starMul_box := fun v => ?_
      box_reverse := fun v w i => ?_ }⟩
  · cases v <;> simp
  · rw [mulStar, join_weightedOperations, hstar]
    cases v <;> cases w
    · exact i.elim0
    · refine Eq.trans ?_ (if_pos (Subsingleton.elim (α := Fin 1) i j)).symm
      norm_num
    · refine Eq.trans ?_ (if_pos (Subsingleton.elim (α := Fin 1) i j)).symm
      norm_num
    · exact i.elim0
  · simp only [starMul, join_weightedOperations, hstar, weightedOperations_incl]
    rw [Fintype.sum_bool]
    cases v
    · show ∑ _i : Fin 1, _ + ∑ _i : Fin 0, _ = _
      norm_num
    · show ∑ _i : Fin 0, _ + ∑ _i : Fin 1, _ = _
      norm_num
  · rw [bend, join_weightedOperations, hstar, weightedOperations_rightTrace,
      weightedOperations_rightTrace]
    cases v <;> cases w
    · exact i.elim0
    · norm_num [sqrt_four]
    · norm_num [sqrt_four]
    · exact i.elim0

/-- Value. In every edge basis of this edge the maps in the two directions determine each other. -/
theorem two_mul_box_weighted (B : EdgeBasis weightedOperations (dipole 1)) :
    2 * (B.box true false ⟨0, one_pos⟩ : ℂ) = conj (B.box false true ⟨0, one_pos⟩ : ℂ) := by
  have hd : ∀ v, (B.depth v).bodd = v := B.bodd_depth
  have hp : ∀ v, B.proj v = (if v then 2 else 1 : ℂ) := fun v => by
    rw [(weightedOperations_isMinimalProjection _ _).1 (B.isMinimalProjection v), hd]
  have h := B.box_reverse false true ⟨0, one_pos⟩
  rw [bend, join_weightedOperations, hp, hp, hd, weightedOperations_rightTrace,
    weightedOperations_rightTrace, hd, hd] at h
  have h' : (B.box true false ⟨0, one_pos⟩ : ℂ) =
      1 / 2 * conj (B.box false true ⟨0, one_pos⟩ : ℂ) :=
    h.trans (by
      norm_num [sqrt_four]
      rfl)
  rw [h']
  ring

/-- Non-example. Two vertices without edges have no edge basis in the same planar algebra, because
there are no maps that could add up to the projection at a vertex with a further strand. -/
theorem isEmpty_edgeBasis_dipole_zero : IsEmpty (EdgeBasis weightedOperations (dipole 0)) := by
  refine ⟨fun B => ?_⟩
  have h := B.sum_starMul_box false
  rw [weightedOperations_incl, Fintype.sum_bool] at h
  have h0 : (0 : ℂ) + 0 = B.proj false * if (B.depth false).bodd then 2⁻¹ else 2 := h
  refine mul_ne_zero (B.isMinimalProjection false).2.1 ?_ ((add_zero _).symm.trans h0).symm
  split_ifs <;> norm_num

end EdgeBasisSanity

end Published.PlanarAlgebra

end
