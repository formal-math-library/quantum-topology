import Canon.Lemmas.QuantumTeichmuller.Admissible.Homology
import Canon.Lemmas.QuantumTeichmuller.Admissible.Operations
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Cocycle
import Canon.QuantumTeichmuller.Admissible
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity

/-!
# Tests of admissible triangulations

The complements of the trefoil and of the figure-eight knot, the one-vertex triangulation of the
three-sphere with the trefoil as an edge, a tetrahedron alone and one with a gluing are admissible.
The double of a tetrahedron and the three-sphere with two vertices are not: spheres around the
vertices are no boundaries.
-/

namespace QuantumTeichmuller.OrderedTriangulation

open TuraevViro

variable {X : OrderedTriangulation}

/-! ## Admissible examples -/

/-- A tetrahedron alone is admissible. -/
theorem isAdmissible_tetrahedron (ε : ℤˣ) : (tetrahedron ε).IsAdmissible :=
  isAdmissible_of_partner_eq fun _ => rfl

/-- The complement of the figure-eight knot is admissible. -/
theorem isAdmissible_figureEight : figureEight.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g _ hg => ?_
  have cl : ∀ t s t' s', figureEightClass t (s : TetEdge).1 = figureEightClass t' (s' : TetEdge).1 →
      g (figureEight.edge t s) = g (figureEight.edge t' s') := fun t s t' s' h =>
    congrArg g ((figureEight_edge_eq_iff t t' s s').2 h)
  have h1 : g (figureEight.edge 0 e01) + g (figureEight.edge 0 e12) =
      g (figureEight.edge 0 e02) := hg 0 0 1 2 (by decide) (by decide)
  have h2 : g (figureEight.edge 0 e01) + g (figureEight.edge 0 e13) =
      g (figureEight.edge 0 e03) := hg 0 0 1 3 (by decide) (by decide)
  rw [cl 0 e12 0 e02 (by decide)] at h1
  rw [cl 0 e13 0 e02 (by decide), cl 0 e03 0 e01 (by decide)] at h2
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    show g (figureEight.edge t s) = 0
    cases hc : figureEightClass t s.1
    · rw [cl t s 0 e02 (by rw [hc]; decide)]; linarith
    · rw [cl t s 0 e01 (by rw [hc]; decide)]; linarith

/-- The complement of the trefoil is admissible. -/
theorem isAdmissible_trefoil : trefoil.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g _ hg => ?_
  have cl : ∀ t s t' s', trefoilClass t (s : TetEdge).1 = trefoilClass t' (s' : TetEdge).1 →
      g (trefoil.edge t s) = g (trefoil.edge t' s') := fun t s t' s' h =>
    congrArg g ((trefoil_edge_eq_iff t t' s s').2 h)
  have h1 : g (trefoil.edge 0 e01) + g (trefoil.edge 0 e12) =
      g (trefoil.edge 0 e02) := hg 0 0 1 2 (by decide) (by decide)
  have h2 : g (trefoil.edge 0 e01) + g (trefoil.edge 0 e13) =
      g (trefoil.edge 0 e03) := hg 0 0 1 3 (by decide) (by decide)
  rw [cl 0 e12 0 e01 (by decide), cl 0 e02 0 e01 (by decide)] at h1
  rw [cl 0 e13 0 e01 (by decide)] at h2
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    show g (trefoil.edge t s) = 0
    cases hc : trefoilClass t s.1
    · rw [cl t s 0 e01 (by rw [hc]; decide)]; linarith
    · rw [cl t s 0 e03 (by rw [hc]; decide)]; linarith

/-- The one-vertex triangulation of the three-sphere with the trefoil as an edge is admissible. -/
theorem isAdmissible_trefoilH : trefoilH.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g _ hg => ?_
  have cl : ∀ t s t' s', trefoilHClass t (s : TetEdge).1 = trefoilHClass t' (s' : TetEdge).1 →
      g (trefoilH.edge t s) = g (trefoilH.edge t' s') := fun t s t' s' h =>
    congrArg g ((trefoilH_edge_eq_iff t t' s s').2 h)
  have h1 : g (trefoilH.edge 0 e01) + g (trefoilH.edge 0 e12) =
      g (trefoilH.edge 0 e02) := hg 0 0 1 2 (by decide) (by decide)
  have h2 : g (trefoilH.edge 0 e01) + g (trefoilH.edge 0 e13) =
      g (trefoilH.edge 0 e03) := hg 0 0 1 3 (by decide) (by decide)
  rw [cl 0 e12 0 e01 (by decide), cl 0 e02 0 e01 (by decide)] at h1
  rw [cl 0 e13 0 e01 (by decide)] at h2
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    show g (trefoilH.edge t s) = 0
    cases hc : trefoilHClass t s.1
    · rw [cl t s 0 e01 (by rw [hc]; decide)]; linarith
    · rw [cl t s 0 e03 (by rw [hc]; decide)]; linarith

/-- A tetrahedron with its first two sides glued is admissible, as p.26 has it. -/
theorem isAdmissible_oneGluing : oneGluing.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g h0 hg => ?_
  have hb : ∀ s : TetEdge, s ≠ e23 → g (oneGluing.edge 0 s) = 0 := fun s hs => by
    refine h0 _ fun h => hs ?_
    simp only [IsInternalEdge, ne_eq, oneGluing_edge_eq_iff] at h
    revert s; unfold oneGluingClass; decide
  have h1 : g (oneGluing.edge 0 e02) + g (oneGluing.edge 0 e23) =
      g (oneGluing.edge 0 e03) := hg 0 0 2 3 (by decide) (by decide)
  rw [hb e02 (by decide), hb e03 (by decide), zero_add] at h1
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    show g (oneGluing.edge 0 s) = 0
    by_cases hs : s = e23
    · rw [hs, h1]
    · exact hb s hs

/-- The solid torus, a tetrahedron with its first and last sides glued, is admissible. -/
theorem isAdmissible_halfTrefoilH : halfTrefoilH.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g h0 _ => ?_
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    refine h0 (halfTrefoilH.edge 0 s) fun h => ?_
    simp only [IsInternalEdge, ne_eq, halfTrefoilH_edge_eq_iff] at h
    revert s; unfold halfTrefoilHClass; decide

/-! ## Examples that are not admissible -/

/-- A vertex inside two tetrahedra that are glued along the three sides at it keeps a triangulation
from being admissible: a sphere around it is no boundary. -/
theorem not_isAdmissible_of_cone (X : OrderedTriangulation) (t u : X.Tet) (htu : t ≠ u) (c : Fin 4)
    (h : ∀ i ≠ c, X.partner (t, i) = (u, i)) : ¬ X.IsAdmissible := by
  classical
  intro hX
  have hu : ∀ i ≠ c, X.partner (u, i) = (t, i) := fun i hi => by rw [← h i hi, X.partner_involutive]
  let g : X.Tet → Fin 4 → ℤ := fun v i => if (v = t ∨ v = u) ∧ i = c then 1 else 0
  have hg : ∀ v i, ¬ ((v = t ∨ v = u) ∧ i ≠ c) → ∀ j : Fin 3, g v (i.succAbove j) = 0 :=
    fun v i hv j => if_neg fun ⟨h1, h2⟩ => hv ⟨h1, fun h3 => i.succAbove_ne j (h2.trans h3.symm)⟩
  have hp : ∀ v i, ¬ ((v = t ∨ v = u) ∧ i ≠ c) →
      ¬ (((X.partner (v, i)).1 = t ∨ (X.partner (v, i)).1 = u) ∧ (X.partner (v, i)).2 ≠ c) := by
    rintro v i hv ⟨h1, h2⟩
    have e := X.partner_involutive (v, i)
    rw [← Prod.mk.eta (p := X.partner (v, i))] at e
    rcases h1 with h1 | h1 <;> rw [h1] at e
    · rw [h _ h2] at e
      exact hv ⟨Or.inr (congrArg Prod.fst e).symm, fun hc => h2 ((congrArg Prod.snd e).trans hc)⟩
    · rw [hu _ h2] at e
      exact hv ⟨Or.inl (congrArg Prod.fst e).symm, fun hc => h2 ((congrArg Prod.snd e).trans hc)⟩
  have := (isAdmissible_iff_isRigid.1 hX).eq_of_isHeight_int (h := g) ?_ t c (c + 1)
  · simp [g] at this
  · rintro ⟨v, i⟩
    by_cases hv : (v = t ∨ v = u) ∧ i ≠ c
    · rcases hv with ⟨rfl | rfl, hi⟩
      · rw [h i hi]
        exact ⟨fun j k => by simp [g], fun e => absurd (congrArg Prod.fst e) htu.symm⟩
      · rw [hu i hi]
        exact ⟨fun j k => by simp [g], fun e => absurd (congrArg Prod.fst e) htu⟩
    · exact ⟨fun j k => by simp only [hg _ _ hv, hg _ _ (hp _ _ hv)], fun _ j k => by
        simp only [hg _ _ hv]⟩

/-- The three-sphere with two vertices is not admissible: a sphere between the vertices is no
boundary. -/
theorem not_isAdmissible_twoVertexSphere : ¬ twoVertexSphere.IsAdmissible := fun hX => by
  have := (isAdmissible_iff_isRigid.1 hX).eq_of_isHeight_int (h := fun _ => ![0, 0, 1, 1])
    (by unfold IsHeight; decide) 0 0 2
  simp at this

end QuantumTeichmuller.OrderedTriangulation
