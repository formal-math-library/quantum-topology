/-
Tests for the total Alexander grading and the state sum of a grid diagram.
-/
import Canon.Published.Grid.StateSum
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.ColouredStateSum
import Canon.Lemmas.Grid.ComponentSign
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.EulerCharacteristicHat
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `Published.Grid.totalAlexander` and `Published.Grid.stateSum`

The total Alexander grading: its values on a diagram of the Hopf link, where the gradings of the
two components are halves of odd numbers, the case of knots, its relation to the two Maslov
functions of the diagram, its integrality and its change across an empty rectangle.

The state sum: its values on diagrams of the unknot, of the trefoil and of the Hopf link, the sum
in one variable, its agreement with the Euler characteristic of grid homology and with a
determinant of winding numbers, for every grid diagram, and its relation to the Alexander
polynomial of a knot.
-/

namespace Published.Grid

open AddMonoidAlgebra Equiv _root_.Grid _root_.Grid.Diagram

open scoped Manifold

variable {n : ℕ}

/-! ### The total Alexander grading -/

/-- For a grid diagram of a knot the total Alexander grading is the Alexander grading of the only
component. -/
theorem totalAlexander_knot (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j) (x : State n)
    (c : G.Component) : totalAlexander G x = G.alexander x c := by
  have h : ∀ d : G.Component, d = c := by
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    intro d
    obtain ⟨j, rfl⟩ := G.comp_surjective d
    exact hG j i
  unfold totalAlexander
  exact Finset.sum_eq_single c (fun d _ hd => absurd (h d) hd)
    fun hc => absurd (Finset.mem_univ c) hc

/-- On the diagram of the Hopf link of grid number four, the state that lies at the lower left
corners of the squares of the `X`s has the Alexander grading `1 / 2` for both components and the
total Alexander grading `1`; the state at the lower left corners of the squares of the `O`s has
the total Alexander grading `-3`. -/
theorem totalAlexander_hopf :
    (∀ c, (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander (finRotate 4 ^ 2) c =
      mkRat 1 2) ∧
    totalAlexander (mk 1 (finRotate 4 ^ 2) (by decide)) (finRotate 4 ^ 2) = 1 ∧
    totalAlexander (mk 1 (finRotate 4 ^ 2) (by decide)) 1 = -3 := by
  decide +kernel

/-- Twice the total Alexander grading of a state is the difference of its two Maslov gradings,
that of the diagram and that of the diagram with the two kinds of decorations exchanged, minus
`n - ℓ`, for a link with `ℓ` components. -/
theorem two_mul_totalAlexander (G : Diagram n) (x : State n) :
    2 * totalAlexander G x =
      (G.maslov x : ℚ) - ((mk G.X G.O fun i => (G.O_ne_X i).symm : Diagram n).maslov x : ℚ) -
        ((n : ℚ) - Fintype.card G.Component) := by
  have h := G.maslov_sub_maslov_of_exchange (mk G.X G.O fun i => (G.O_ne_X i).symm) rfl x
  push_cast at h
  unfold totalAlexander
  linarith

/-- The total Alexander grading is an integer, for every link. -/
theorem exists_int_totalAlexander (G : Diagram n) (x : State n) :
    ∃ a : ℤ, totalAlexander G x = a := by
  have h := two_mul_totalAlexander G x
  have hpar : Even (G.maslov x - (mk G.X G.O fun i => (G.O_ne_X i).symm : Diagram n).maslov x -
      ((n : ℤ) - Fintype.card G.Component)) := by
    have hsign : Perm.sign G.X * Perm.sign G.O =
        ((n + Fintype.card G.Component : ℕ) : ℤ).negOnePow := by
      have h1 := G.sign_next
      rw [next, Perm.sign_mul, Perm.sign_inv] at h1
      exact Units.ext (h1.trans (Int.coe_negOnePow_natCast _).symm)
    have key : ∀ c a b s : ℤˣ, c * a * s * (c * b * s) = b * a := by decide
    rw [← Int.negOnePow_eq_iff, Int.negOnePow_sub, Int.negOnePow_sub, negOnePow_maslov,
      negOnePow_maslov, key, hsign, Nat.cast_add, Int.negOnePow_add]
  obtain ⟨k, hk⟩ := hpar
  refine ⟨k, ?_⟩
  have hk' := congrArg (fun m : ℤ => (m : ℚ)) hk
  push_cast at hk'
  linarith

/-- Across an empty rectangle the total Alexander grading falls by the number of the `X`s in the
rectangle minus the number of the `O`s in it. -/
theorem totalAlexander_emptyRect (G : Diagram n) (r : EmptyRectB n) :
    totalAlexander G r.src - totalAlexander G r.tgt =
      ((∑ i, r.rect.chain (i, G.X i) - ∑ i, r.rect.chain (i, G.O i) : ℤ) : ℚ) := by
  unfold totalAlexander
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c _ => G.alexander_src_sub_tgt r c,
    ← Int.cast_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_fiberwise (s := Finset.univ) (g := G.comp) _

/-! ### The state sum -/

/-- The coefficient of `t ^ s` in the state sum: the number of the states of Alexander grading `s`,
counted with the signs `(-1) ^ M`. -/
theorem coeff_stateSum (G : Diagram n) (s : G.Component → ℚ) :
    (stateSum G).coeff s =
      ∑ x : State n, if G.alexander x = s then ((G.maslov x).negOnePow : ℤ) else 0 := by
  unfold stateSum
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The state sum of the diagram of the unknot of grid number two is `1 - t⁻¹`. -/
theorem stateSum_unknot :
    stateSum (mk 1 (swap 0 1) (by decide) : Diagram 2) =
      single (fun _ => 0) 1 - single (fun _ => -1) 1 := by
  have h : (Finset.univ : Finset (State 2)) = {swap 0 1, 1} := by decide
  have h0 : (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander (swap 0 1) = fun _ => 0 := by
    decide
  have h1 : (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander 1 = fun _ => -1 := by
    decide
  have m0 : (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov (swap 0 1) = 0 := by decide
  have m1 : (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov 1 = -1 := by decide
  unfold stateSum
  rw [h, Finset.sum_pair (by decide), h0, h1, m0, m1, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  rfl

/-- The coefficients of the state sum of the diagram of the trefoil of grid number five, from
`t` to `t⁻⁵`: they are those of `(1 - t⁻¹) ^ 4 * (t - 1 + t⁻¹)`, the product of a power of
`1 - t⁻¹` with the Alexander polynomial of the trefoil. -/
theorem coeff_stateSum_trefoil :
    (fun a : Fin 7 => (stateSum (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5)).coeff
      fun _ => 1 - (a : ℕ)) = ![1, -5, 11, -14, 11, -5, 1] := by
  simp_rw [coeff_stateSum]
  set_option maxRecDepth 100000 in decide +kernel

/-- The state sum is the graded Euler characteristic of the grid homology of the diagram with all
variables set to zero, for every Noetherian domain `k` of coefficients and all signs `S` that can
serve over `k`. -/
theorem gradedEulerChar_eq_stateSum (G : Diagram n) (k : Type*) [CommRing k] [IsDomain k]
    [IsNoetherianRing k] {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    Module.gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology k S Finset.univ d s) = stateSum G :=
  G.gradedEulerChar_gridHomology_univ k hS

/-- With one variable `t` for all components, the exponent of a state is its total Alexander
grading. -/
theorem mapDomain_stateSum (G : Diagram n) :
    mapDomain (fun s : G.Component → ℚ => ∑ c, s c) (stateSum G) =
      ∑ x : State n, single (totalAlexander G x) ((G.maslov x).negOnePow : ℤ) := by
  let φ : AddMonoidAlgebra ℤ (G.Component → ℚ) →+ AddMonoidAlgebra ℤ ℚ :=
    AddMonoidHom.mk' (mapDomain fun s => ∑ c, s c) (mapDomain_add _)
  exact (map_sum φ _ _).trans (Finset.sum_congr rfl fun x _ => mapDomain_single)

/-- The coefficients of the state sum of the diagram of the Hopf link of grid number four, at the
exponents `1 / 2 - a` and `1 / 2 - b` of the two components for `a, b = 0, 1, 2`. They are the
products of the coefficients `1, -2, 1` of `(1 - t⁻¹) * (t ^ (1 / 2) - t ^ (-1 / 2))`, up to the
sign. -/
theorem coeff_stateSum_hopf :
    (fun a b : Fin 3 => (stateSum (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4)).coeff
      fun c => if c = (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0 then
        mkRat 1 2 - (a : ℕ) else mkRat 1 2 - (b : ℕ)) =
      ![![-1, 2, -1], ![2, -4, 2], ![-1, 2, -1]] := by
  simp_rw [coeff_stateSum]
  set_option maxRecDepth 100000 in decide +kernel

/-- The state sum is, up to a sign and a monomial, the determinant of the matrix of the monomials
`t ^ a(i, j)`, where `a_c(i, j)` counts with signs the vertical segments of the component `c` to
the left of the point `(i, j)` that pass the height of that point: it is a winding number of `c`
around the point. -/
theorem stateSum_eq_det (G : Diagram n) :
    ∃ (ε : ℤˣ) (K : G.Component → ℚ), stateSum G = (ε : ℤ) • (single K (1 : ℤ) *
      (Matrix.of fun i j : Fin n => single (fun c => ∑ k ∈ G.columns c,
        ((if G.X k < j ∧ k < i then (1 : ℚ) else 0) - if G.O k < j ∧ k < i then 1 else 0))
          (1 : ℤ)).det) := by
  obtain ⟨K, hK⟩ := G.sum_single_alexander_eq_det
  let R : Fin n → G.Component → ℚ := fun j c => -∑ r : Fin n,
    if r < j ∧ G.X.symm r < G.O.symm r ∧ G.comp (G.O.symm r) = c then (1 : ℚ) else 0
  have hR : ∏ j, (single (R j) 1 : AddMonoidAlgebra ℤ (G.Component → ℚ)) = single (∑ j, R j) 1 := by
    have h := map_prod (AddMonoidAlgebra.of ℤ (G.Component → ℚ))
      (fun j => Multiplicative.ofAdd (R j)) Finset.univ
    rw [← ofAdd_sum] at h
    exact h.symm
  have hM : (Matrix.of fun i j : Fin n =>
      (G.colouredWeight G.rowColour i j : AddMonoidAlgebra ℤ (G.Component → ℚ))) =
      Matrix.of fun i j : Fin n => single (R j) 1 * (Matrix.of fun i j : Fin n =>
        single (fun c => ∑ k ∈ G.columns c, ((if G.X k < j ∧ k < i then (1 : ℚ) else 0) -
          if G.O k < j ∧ k < i then 1 else 0)) (1 : ℤ)) i j := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, G.colouredWeight_rowColour,
      single_mul_single, one_mul]
    refine congrArg (fun v : G.Component → ℚ => single v (1 : ℤ)) (funext fun c => ?_)
    have h := congrArg (fun m : ℤ => (m : ℚ)) (G.compRankBefore_cast c i j)
    push_cast at h
    simp only [Pi.add_apply, R, Finset.sum_sub_distrib, h, Fin.val_fin_lt]
    ring
  refine ⟨(-1) ^ (n + 1) * Perm.sign G.O, K + ∑ j, R j, ?_⟩
  unfold stateSum
  rw [hK, hM, Matrix.det_mul_row, hR, ← mul_assoc, single_mul_single, one_mul]
  push_cast
  rfl

/-- For a grid diagram `G` of a knot `K`, of grid number `n`, the state sum is, up to sign,
`(1 - t⁻¹) ^ (n - 1)` times the symmetrised Alexander polynomial of `K`, for every oriented
diagram of `K`. All exponents are doubled, since the polynomial is written in the variable
`t ^ (1 / 2)`. -/
theorem stateSum_knot (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (hG : G.Presents K) (i : Fin n) (D : _root_.Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o K) :
    ∃ ε : ℤˣ, mapDomain (fun s : G.Component → ℚ => 2 * s (G.comp i)) (stateSum G) =
      (ε : ℤ) • (mapDomain (fun z : ℤ => (z : ℚ)) (LinkPoly.symmetrizedAlexander D o) *
        (1 - single (-2) 1) ^ (n - 1)) := by
  have hcomp : ∀ a b, G.comp a = G.comp b := fun a b =>
    (Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le).elim _ _
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => 1) :=
    isSignFunction_of_two_eq_zero (by decide) _
  have : Nonempty G.Component := ⟨G.comp i⟩
  obtain ⟨ε, hε⟩ :=
    exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander K G hG i D o hD (ZMod 2) hS
  let φ : (G.Component → ℚ) →+ ℚ := 2 • Pi.evalAddMonoidHom _ (G.comp i)
  have h := congrArg (mapDomainRingHom ℤ φ)
    (G.gradedEulerChar_gridHomology_mul_prod (ZMod 2) hS {i} fun c => by
      obtain ⟨j, rfl⟩ := G.comp_surjective c
      exact ⟨i, Finset.mem_singleton_self i, hcomp i j⟩)
  have hφ : ∀ j ∈ ({i}ᶜ : Finset (Fin n)), mapDomainRingHom ℤ φ
      (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) = 1 - single (-2) 1 := by
    intro j _
    rw [map_sub, map_one]
    congr 1
    refine mapDomain_single.trans (congrArg (fun q : ℚ => single q (1 : ℤ)) ?_)
    rw [hcomp j i]
    simp [φ]
  have hχ : ∀ χ : AddMonoidAlgebra ℤ ℤ,
      mapDomain φ (mapDomain (fun (s : ℤ) (_ : G.Component) => (s : ℚ)) χ) =
        mapDomain (fun z : ℤ => (z : ℚ)) (mapDomain (fun s : ℤ => 2 * s) χ) := by
    intro χ
    ext a
    simp only [coeff_mapDomain, ← Finsupp.mapDomain_comp]
    congr 2
    funext s
    simp [φ]
  rw [map_mul, map_prod, Finset.prod_congr rfl hφ, Finset.prod_const, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin] at h
  refine ⟨ε, ?_⟩
  have hφ' : (fun s : G.Component → ℚ => 2 * s (G.comp i)) = φ := by
    funext s
    simp [φ]
  rw [hφ']
  refine h.symm.trans ?_
  rw [← smul_mul_assoc]
  congr 1
  refine (congrArg (mapDomain φ)
    (G.mapDomain_gradedEulerChar_gridHomology_int hcomp (ZMod 2) hS {i}).symm).trans ?_
  rw [hχ, hε]
  exact map_zsmul (mapDomainRingHom ℤ (Int.castAddHom ℚ)) _ _

end Published.Grid
