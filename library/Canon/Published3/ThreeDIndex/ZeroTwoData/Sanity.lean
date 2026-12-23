/-
Tests for the incidence numbers and turning numbers of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Coordinates
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Straight
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Weights
import Canon.Published3.ThreeDIndex.ZeroTwoData
import Canon.ThreeDIndex.Moves.Sanity
import Canon.ThreeDIndex.NormalMulticurve.Sanity
import Mathlib.Analysis.Complex.Basic

/-!
# The numbers of a 0–2 move: tests

* A 0–2 move between oriented ideal triangulations changes the incidence numbers, and the turning
  numbers of a peripheral curve, in this way. An example is the meridian of the figure-eight knot.
* The numbers of tetrahedra and edges both grow by two, so no numbers are related to themselves.
* The columns of the incidence numbers keep their sums, and each new tetrahedron has two edges of
  the type of the new edge.
* A solution of the gluing equations after the move gives one before the move, with the same
  derivative of the holonomy of the curve.
-/

namespace Published3.ZeroTwoDataSanity

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.ZeroTwoMove

section Move

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The types of the three pairs of edges of a new tetrahedron follow each other in the order of the
orientation. -/
private theorem pillowType_eq (m : ZeroTwoMove T T') (p : Fin 2) :
    (Equiv.Perm.sign (m.label p) = 1 → m.pillowType p 1 = m.pillowType p 0 + 1 ∧
      m.pillowType p 2 = m.pillowType p 0 + 2) ∧
    (Equiv.Perm.sign (m.label p) = -1 → m.pillowType p 1 = m.pillowType p 0 + 2 ∧
      m.pillowType p 2 = m.pillowType p 0 + 1) := by
  have key : ∀ π : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign π = 1 →
        (leadingEdge (π * namedOrder 1)).parameterIndex =
          (leadingEdge (π * namedOrder 0)).parameterIndex + 1 ∧
        (leadingEdge (π * namedOrder 2)).parameterIndex =
          (leadingEdge (π * namedOrder 0)).parameterIndex + 2) ∧
      (Equiv.Perm.sign π = -1 →
        (leadingEdge (π * namedOrder 1)).parameterIndex =
          (leadingEdge (π * namedOrder 0)).parameterIndex + 2 ∧
        (leadingEdge (π * namedOrder 2)).parameterIndex =
          (leadingEdge (π * namedOrder 0)).parameterIndex + 1) := by
    decide +kernel
  exact key (m.label p)

/-- Two functions that agree at the named pairs are exchanged at the types. -/
private theorem exchange (m : ZeroTwoMove T T') (hT' : T'.IsOrientedIdeal) {f : Fin 2 → Fin 3 → ℤ}
    (h : ∀ k, k ≠ 0 → f 1 (m.pillowType 1 k) = f 0 (m.pillowType 0 k)) (k : Fin 2) :
    f k (m.pillowType k 0 + 1) = f (k + 1) (m.pillowType (k + 1) 0 + 2) := by
  have hs : Equiv.Perm.sign (m.label 1) = -Equiv.Perm.sign (m.label 0) := by
    have h1 := (m.glue_inner 0 (Or.inl rfl)).2
    have h2 := hT'.sign_gluingPerm (m.pillow 0) (m.label 0 0)
    rw [h1, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign (m.label 0)) with h3 | h3 <;> rw [h3] at h2 ⊢ <;>
      simpa using h2
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (m.label 0)) with h3 | h3
  · obtain ⟨e1, e2⟩ := (pillowType_eq m 0).1 h3
    obtain ⟨e3, e4⟩ := (pillowType_eq m 1).2 (by rw [hs, h3])
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    fin_cases k
    exacts [h1.symm, h2]
  · obtain ⟨e1, e2⟩ := (pillowType_eq m 0).2 h3
    obtain ⟨e3, e4⟩ := (pillowType_eq m 1).1 (by rw [hs, h3, neg_neg])
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    fin_cases k
    exacts [h2.symm, h1]

/-- **The numbers of a 0–2 move** between oriented ideal triangulations: for every essential
peripheral curve `γ` there is a curve `γ'` after the move, in the corresponding homology class, so
that the incidence numbers and the turning numbers of the curves are related in this way. -/
theorem exists_zeroTwoData (m : ZeroTwoMove T T') (hT : T.IsOrientedIdeal)
    (hT' : T'.IsOrientedIdeal) (γ : T.NormalMulticurve) (hγ : γ.IsEssential) :
    ∃ γ' : T'.NormalMulticurve, γ'.IsEssential ∧
      m.Identifies γ.homologyClass γ'.homologyClass ∧
      Nonempty (ZeroTwoData (fun e t j => (T.edgeCount e t j : ℤ)) γ.turningNumber
        (fun e t j => (T'.edgeCount e t j : ℤ)) γ'.turningNumber) := by
  obtain ⟨γ', h1, h2, h3, h4, h5⟩ := m.exists_straight hT hT' γ hγ
  refine ⟨γ', h1, h2, ⟨{
    splitEdge := m.splitEdge
    edge := m.edgeEquiv
    tet := m.newTetEquiv
    newType := fun k => m.pillowType k 0
    old_edge := fun e t => funext fun j => (m.edgeCount_keep t j).1 e
    old_halves := fun t => funext fun j => (m.edgeCount_keep t j).2.1
    old_newEdge := fun t => funext fun j => (m.edgeCount_keep t j).2.2
    new_newEdge := fun k => funext fun j => ?_
    new_half := fun k l => ?_
    new_other := fun k e => ?_
    new_exchange := fun k x => ?_
    turning_old := fun t => funext fun j => h3 t j
    turning_newType := h4
    turning_exchange := exchange m hT' (f := fun k => γ'.turningNumber (m.pillow k))
      fun k _ => h5 k }⟩⟩
  · obtain ⟨i, rfl⟩ := (m.pillowType_bijective k).2 j
    by_cases hi : i = 0
    · rw [hi, Pi.single_eq_same]
      exact (m.edgeCount_pillow_zero k none).trans (if_pos (Or.inl rfl))
    · rw [Pi.single_eq_of_ne ((m.pillowType_bijective k).1.ne hi)]
      exact m.edgeCount_none_pillow k hi
  · refine (m.edgeCount_pillow_zero k _).trans ?_
    simp
  · refine (m.edgeCount_pillow_zero k _).trans ?_
    simp
  · exact exchange m hT' (f := fun k j => (T'.edgeCount (m.edgeEquiv (some x)) (m.pillow k) j : ℤ))
      (fun k hk => m.edgeCount_exchange _ hk) k

/-- The meridian of the figure-eight knot, before and after a 0–2 move on the triangulation of the
knot complement by two tetrahedra. -/
theorem exists_zeroTwoData_figureEight : ∃ γ' : IndexExamples.figureEightFour.NormalMulticurve,
    Nonempty (ZeroTwoData (fun e t j => (IdealExamples.figureEight.edgeCount e t j : ℤ))
      IndexExamples.meridian.turningNumber
      (fun e t j => (IndexExamples.figureEightFour.edgeCount e t j : ℤ)) γ'.turningNumber) := by
  obtain ⟨γ', -, -, h⟩ := exists_zeroTwoData MovesSanity.fourMove
    FigureEightCusp.isOrientedIdeal_figureEight ⟨fun _ _ => trivial, by decide⟩
    IndexExamples.meridian NormalMulticurveSanity.isEssential_meridian
  exact ⟨γ', h⟩

end Move

section Numbers

variable {E J E' J' : Type*} {G : E → J → Fin 3 → ℤ} {ω : J → Fin 3 → ℤ} {G' : E' → J' → Fin 3 → ℤ}
  {ω' : J' → Fin 3 → ℤ}

/-- There are two more tetrahedra after the move. -/
theorem card_tet [Fintype J] [Fintype J'] (D : ZeroTwoData G ω G' ω') :
    Fintype.card J' = Fintype.card J + 2 := by
  rw [← Fintype.card_congr D.tet, Fintype.card_sum, Fintype.card_fin]

/-- There are two more edges after the move. -/
theorem card_edge [Fintype E] [Fintype E'] (D : ZeroTwoData G ω G' ω') :
    Fintype.card E' = Fintype.card E + 2 := by
  classical
  rw [← Fintype.card_congr D.edge, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    ← Fintype.card_congr (Equiv.optionSubtypeNe D.splitEdge), Fintype.card_option]

/-- No numbers are related to themselves. -/
theorem isEmpty_self [Finite J] : IsEmpty (ZeroTwoData G ω G ω) := by
  have := Fintype.ofFinite J
  exact ⟨fun D => absurd (card_tet D) (by omega)⟩

/-- A sum over the edges after the move. -/
private theorem sum_edge [Fintype E] [Fintype E'] (D : ZeroTwoData G ω G' ω') (f : E' → ℤ)
    (g : E → ℤ) (h1 : ∀ e, f (D.edge (some (.inl e))) = g e)
    (h2 : f (D.edge (some (.inr 0))) + f (D.edge (some (.inr 1))) + f (D.edge none) =
      g D.splitEdge) : ∑ x, f x = ∑ e, g e := by
  classical
  rw [← D.edge.sum_comp, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two,
    ← (Equiv.optionSubtypeNe D.splitEdge).sum_comp g, Fintype.sum_option]
  simp only [h1, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, ← h2]
  ring

/-- The old tetrahedra keep their numbers of edges of each type. -/
theorem sum_old [Fintype E] [Fintype E'] (D : ZeroTwoData G ω G' ω') (t : J) (i : Fin 3) :
    ∑ x, G' x (D.tet (.inl t)) i = ∑ e, G e t i := by
  refine sum_edge D _ _ (fun e => congrFun (D.old_edge e t) i) ?_
  rw [D.old_newEdge, Pi.zero_apply, add_zero]
  exact congrFun (D.old_halves t) i

/-- Each new tetrahedron has two edges of the type of the new edge. -/
theorem sum_newType [Fintype E'] (D : ZeroTwoData G ω G' ω') (k : Fin 2) :
    ∑ x, G' x (D.tet (.inr k)) (D.newType k) = 2 := by
  classical
  have : Fintype {e // e ≠ D.splitEdge} := Fintype.ofInjective
    (fun e => D.edge (some (.inl e))) fun a b h => by simpa using h
  rw [← D.edge.sum_comp, Fintype.sum_option, Fintype.sum_sum_type, D.new_newEdge]
  simp [D.new_half, D.new_other]

/-- A product over the three types, from any of them on. -/
private theorem prod_types (f : Fin 3 → ℂ) (n : Fin 3) :
    ∏ i, f i = f n * f (n + 1) * f (n + 2) := by
  fin_cases n <;> simp [Fin.prod_univ_three] <;> ring

/-- **Gluing equations**: let `ζ` be the shape parameters of the tetrahedra after the move, where
the parameter `z` of a type is followed by `1 / (1 - z)`. If their product around every edge is one,
then this holds before the move for the parameters of the old tetrahedra, and the derivative of the
holonomy of the curve is the same. -/
theorem prod_eq_one_of_zeroTwoData [Fintype J] [Fintype J'] (D : ZeroTwoData G ω G' ω')
    {ζ : J' → Fin 3 → ℂ} (h0 : ∀ t i, ζ t i ≠ 0) (h1 : ∀ t i, ζ t (i + 1) * (1 - ζ t i) = 1)
    (h : ∀ x, ∏ t, ∏ i, ζ t i ^ G' x t i = 1) :
    (∀ e, ∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ G e t i = 1) ∧
      ∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ ω t i = ∏ t, ∏ i, ζ t i ^ ω' t i := by
  have key (g : J' → Fin 3 → ℤ) : ∏ t, ∏ i, ζ t i ^ g t i =
      (∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ g (D.tet (.inl t)) i) *
        ∏ k, ∏ i, ζ (D.tet (.inr k)) i ^ g (D.tet (.inr k)) i := by
    rw [← D.tet.prod_comp, Fintype.prod_sum_type]
  have ha : ζ (D.tet (.inr 0)) (D.newType 0) * ζ (D.tet (.inr 1)) (D.newType 1) = 1 := by
    have h2 (k : Fin 2) : ∏ i, ζ (D.tet (.inr k)) i ^ G' (D.edge none) (D.tet (.inr k)) i =
        ζ (D.tet (.inr k)) (D.newType k) := by
      rw [D.new_newEdge, Finset.prod_eq_single (D.newType k) (fun i _ hi => by simp [hi])
        (by simp), Pi.single_eq_same, zpow_one]
    have h3 := h (D.edge none)
    rw [key, Fin.prod_univ_two, h2, h2] at h3
    simpa [D.old_newEdge] using h3
  have hb {t t' : J'} {i j : Fin 3} (hij : ζ t i * ζ t' j = 1) :
      ζ t (i + 1) * ζ t' (j + 2) = 1 := by
    have h2 := h1 t i
    have h3 := h1 t' (j + 2)
    rw [show j + 2 + 1 = j by omega] at h3
    have h4 : ζ t' (j + 2) = 1 - ζ t i := by
      linear_combination (1 - ζ t' (j + 2)) * hij - ζ t i * h3
    rw [h4, h2]
  have hnew (g : J' → Fin 3 → ℤ) (hg : ∀ k, g (D.tet (.inr k)) (D.newType k + 1) =
      g (D.tet (.inr (k + 1))) (D.newType (k + 1) + 2)) :
      ∏ k, ∏ i, ζ (D.tet (.inr k)) i ^ g (D.tet (.inr k)) i =
        ζ (D.tet (.inr 0)) (D.newType 0) ^ g (D.tet (.inr 0)) (D.newType 0) *
          ζ (D.tet (.inr 1)) (D.newType 1) ^ g (D.tet (.inr 1)) (D.newType 1) := by
    have h2 := congrArg (· ^ g (D.tet (.inr 0)) (D.newType 0 + 1)) (hb ha)
    have h3 := congrArg (· ^ g (D.tet (.inr 1)) (D.newType 1 + 1)) (hb ((mul_comm _ _).trans ha))
    simp only [mul_zpow, one_zpow] at h2 h3
    have e0 := hg 0
    have e1 := hg 1
    rw [zero_add] at e0
    rw [show (1 : Fin 2) + 1 = 0 from rfl] at e1
    rw [Fin.prod_univ_two, prod_types _ (D.newType 0), prod_types _ (D.newType 1), ← e0, ← e1]
    linear_combination (ζ (D.tet (.inr 0)) (D.newType 0) ^ g (D.tet (.inr 0)) (D.newType 0) *
      ζ (D.tet (.inr 1)) (D.newType 1) ^ g (D.tet (.inr 1)) (D.newType 1)) *
        (ζ (D.tet (.inr 1)) (D.newType 1 + 1) ^ g (D.tet (.inr 1)) (D.newType 1 + 1) *
          ζ (D.tet (.inr 0)) (D.newType 0 + 2) ^ g (D.tet (.inr 1)) (D.newType 1 + 1) * h2 + h3)
  refine ⟨fun e => ?_, ?_⟩
  · by_cases he : e = D.splitEdge
    · have h2 := h (D.edge (some (.inr 0)))
      have h3 := h (D.edge (some (.inr 1)))
      rw [key, hnew _ fun k => D.new_exchange k _, D.new_half, D.new_half] at h2 h3
      have h4 : ∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ G e t i =
          (∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ G' (D.edge (some (.inr 0))) (D.tet (.inl t)) i) *
            ∏ t, ∏ i, ζ (D.tet (.inl t)) i ^ G' (D.edge (some (.inr 1))) (D.tet (.inl t)) i := by
        simp only [← Finset.prod_mul_distrib, ← zpow_add₀ (h0 _ _), he, ← D.old_halves,
          Pi.add_apply]
      have aux (x y a b : ℂ) (hx : x * a = 1) (hy : y * b = 1) (hab : a * b = 1) : x * y = 1 := by
        linear_combination y * b * hx + hy - x * y * hab
      rw [h4]
      exact aux _ _ _ _ (by simpa using h2) (by simpa using h3) ha
    · have h2 := h (D.edge (some (.inl ⟨e, he⟩)))
      rw [key, hnew _ fun k => D.new_exchange k _, D.new_other, D.new_other] at h2
      simpa [D.old_edge] using h2
  · rw [key, hnew _ D.turning_exchange, D.turning_newType, D.turning_newType]
    simp [D.turning_old]

end Numbers

end Published3.ZeroTwoDataSanity
