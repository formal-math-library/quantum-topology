import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# Coloured brackets of the smallest diagrams

The coloured brackets of diagrams without crossings, and of the curls in the colours `0` and `1`.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

theorem bracketEval_T (a : ℂˣ) (n : ℤ) : bracketEval a (T n) = (a : ℂ) ^ n := by
  simp [bracketEval, LaurentPolynomial.eval₂_T]

theorem bracketEval_circleValue (a : ℂˣ) :
    bracketEval a circleValue = -(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ) := by
  simp only [circleValue, map_sub, map_neg, bracketEval_T]

theorem bracketEval_unknotColourValue (a : ℂˣ) (i : ℕ) :
    bracketEval a (unknotColourValue i) =
      (Polynomial.Chebyshev.S ℂ (i : ℤ)).eval
        (-(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ)) := by
  rw [unknotColourValue, ← Polynomial.eval_map_apply, Polynomial.Chebyshev.map_S,
    bracketEval_circleValue]

theorem unknotColourValue_zero : unknotColourValue 0 = 1 := by simp [unknotColourValue]

theorem unknotColourValue_one : unknotColourValue 1 = circleValue := by simp [unknotColourValue]

namespace LinkDiagram

theorem kauffmanBracket_of_numCrossings_eq_zero (D : LinkDiagram) (h : D.numCrossings = 0) :
    D.kauffmanBracket = circleValue ^ D.numFreeCircles := by
  have : IsEmpty (Fin D.numCrossings) := h ▸ Fin.isEmpty
  have hc : D.stateCircles ∅ = D.numFreeCircles := by
    simp [UnorientedDiagram.stateCircles, numClassesUnder]
  rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_subsingleton _ ∅]
  simp [h, hc]

theorem kauffmanBracket_of_numCrossings_eq_one (D : LinkDiagram) (h : D.numCrossings = 1) :
    D.kauffmanBracket = T 1 * circleValue ^ D.stateCircles ∅ +
      T (-1) * circleValue ^ D.stateCircles Finset.univ := by
  have huniv : (Finset.univ : Finset (Finset (Fin D.numCrossings))) = {∅, Finset.univ} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases B.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact Or.inl h0
    · refine Or.inr (Finset.eq_univ_of_forall fun y => ?_)
      have : Subsingleton (Fin D.numCrossings) := by rw [h]; infer_instance
      rwa [Subsingleton.elim y x]
  have hne : (∅ : Finset (Fin D.numCrossings)) ≠ Finset.univ := by
    intro he
    have := congrArg Finset.card he
    simp [h] at this
  rw [UnorientedDiagram.kauffmanBracket, huniv, Finset.sum_pair hne]
  simp [h]

/-- Without crossings a component coloured by `P` contributes the value of `P` at `δ`. -/
theorem coloredBracket_of_numCrossings_eq_zero (D : LinkDiagram) (h : D.numCrossings = 0)
    (c : D.Component → ℤ) :
    D.coloredBracket c =
      ∏ i, (Polynomial.Chebyshev.S ℤ (c i)).eval₂ (Int.castRingHom _) circleValue := by
  have : IsEmpty (Fin D.numCrossings) := h ▸ Fin.isEmpty
  have hj : ∀ j, (D.cable j).kauffmanBracket = ∏ i, circleValue ^ j i := by
    intro j
    have hn : (D.cable j).numCrossings = 0 := by simp [cable, ofSuccessor]
    rw [kauffmanBracket_of_numCrossings_eq_zero _ hn, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp only [cable, ofSuccessor]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  simp only [coloredBracket, decoratedBracket, hj, map_prod, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun i => (Polynomial.Chebyshev.S ℤ (c i)).support)
    fun i k => C ((Polynomial.Chebyshev.S ℤ (c i)).coeff k) * circleValue ^ k]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_def, Polynomial.sum]
  exact Finset.sum_congr rfl fun k _ => by simp

theorem coloredBracket_zero (D : LinkDiagram) :
    D.coloredBracket (fun _ => 0) = (D.cable fun _ => 0).kauffmanBracket := by
  have : (Fintype.piFinset fun _ : D.Component => ((1 : Polynomial ℤ)).support) =
      {fun _ => 0} := by
    rw [show ((1 : Polynomial ℤ)).support = {0} from by
      rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]]
    exact Fintype.piFinset_singleton _
  simp [coloredBracket, decoratedBracket, this]

theorem coloredBracket_one (D : LinkDiagram) :
    D.coloredBracket (fun _ => 1) = (D.cable fun _ => 1).kauffmanBracket := by
  have : (Fintype.piFinset fun _ : D.Component => (Polynomial.X : Polynomial ℤ).support) =
      {fun _ => 1} := by
    rw [show (Polynomial.X : Polynomial ℤ).support = {1} from
      Polynomial.support_X]
    exact Fintype.piFinset_singleton _
  simp [coloredBracket, decoratedBracket]

theorem kauffmanBracket_cable_zero (D : LinkDiagram) :
    (D.cable fun _ => 0).kauffmanBracket = 1 := by
  have hn : (D.cable fun _ => 0).numCrossings = 0 := by simp [cable, ofSuccessor, strandCopies]
  rw [kauffmanBracket_of_numCrossings_eq_zero _ hn]
  simp [cable, ofSuccessor]

theorem curl_subsingleton : Subsingleton curl.Component :=
  Fintype.card_le_one_iff_subsingleton.mp (by decide +kernel)

theorem curl_mirror_subsingleton : Subsingleton curl.mirror.Component :=
  Fintype.card_le_one_iff_subsingleton.mp (by decide +kernel)

theorem cable_one_nextCrossed (D : LinkDiagram) (v : {v // 0 < D.crossedCopies (fun _ => 1) v}) :
    (D.nextCrossed (fun _ => 1) v : Fin D.numCrossings × Bool) = D.nextVisit v := by
  simp only [nextCrossed, firstReturnPerm, Equiv.coe_fn_mk, firstReturn]
  rw [returnTime_eq_zero D.nextVisit (fun w => 0 < D.crossedCopies (fun _ => 1) w) v.2 Nat.one_pos]
  rfl

theorem cableVisitEquiv_symm_snd (D : LinkDiagram) (j : D.Component → ℕ) (a : D.CableVisit j) :
    ((D.cableVisitEquiv j).symm a).2 = a.1.2 := by
  obtain ⟨⟨c, _ | _⟩, k, p⟩ := a <;> rfl

theorem cableVisitEquiv_fst (D : LinkDiagram) (j : D.Component → ℕ)
    (x : D.CableCrossing j × Bool) : (D.cableVisitEquiv j x).1 = (x.1.1, x.2) := by
  obtain ⟨⟨c, a, b⟩, _ | _⟩ := x <;> rfl

theorem cableSuccessor_one_fst (D : LinkDiagram) (a : D.CableVisit fun _ => 1) :
    (D.cableSuccessor (fun _ => 1) a).1 = D.nextVisit a.1 := by
  have h : ¬ (a.2.2 : ℕ) + 1 < D.crossedCopies (fun _ => 1) a.1 := by
    simp [crossedCopies, strandCopies]
  simp only [cableSuccessor, Equiv.coe_fn_mk, dif_neg h]
  exact cable_one_nextCrossed D _

/-- The slot joined to a slot of a diagram rebuilt from a successor, when the successor changes
the layer as `ρ` does at the crossing `c'` and all signs are equal. -/
theorem ofSuccessor_edge_snd {n m : ℕ} (pos : Fin n → Bool) (free : ℕ)
    (σ : Equiv.Perm (Fin n × Bool)) (c' : Fin m) (p : Fin m → Bool)
    (ρ : Equiv.Perm (Fin m × Bool)) (f : Fin 4 → Fin 4) (hpos : ∀ c, pos c = p c')
    (h : ∀ s : Fin 4,
      let e := (decide (s = 1 ∨ s = 3), ![false, p c', true, !p c'] s)
      let b := if e.2 then (ρ (c', e.1)).2 else (ρ.symm (c', e.1)).2
      f s = if b then (if p c' = !e.2 then 1 else 3) else (if !e.2 then 2 else 0))
    (c : Fin n) (hσ : ∀ b, (σ (c, b)).2 = (ρ (c', b)).2)
    (hσ' : ∀ b, (σ.symm (c, b)).2 = (ρ.symm (c', b)).2) (s : Fin 4) :
    ((ofSuccessor pos free σ).edge (c, s)).2 = f s := by
  rw [h s]
  show ((slotEquiv pos).symm (endSwap σ (slotEquiv pos (c, s)))).2 = _
  simp only [slotEquiv, endSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hpos]
  cases ![false, p c', true, !p c'] s <;> simp [hσ, hσ']

/-- Which slot each slot of the one-fold cable of a one-crossing diagram is joined to. -/
theorem cable_one_edge_snd (D : LinkDiagram) (f : Fin 4 → Fin 4)
    (h : ∀ (c : Fin D.numCrossings) (s : Fin 4), let p := D.isPositive c
      let e := (decide (s = 1 ∨ s = 3), ![false, p, true, !p] s)
      let b := if e.2 then (D.nextVisit (c, e.1)).2 else (D.nextVisit.symm (c, e.1)).2
      f s = if b then (if p = !e.2 then 1 else 3) else (if !e.2 then 2 else 0))
    (hp : ∀ c c', D.isPositive c = D.isPositive c')
    (x : Fin (D.cable fun _ => 1).numCrossings × Fin 4) :
    ((D.cable fun _ => 1).edge x).2 = f x.2 := by
  obtain ⟨c, s⟩ := x
  have hinv : ∀ a : D.CableVisit fun _ => 1,
      ((D.cableSuccessor fun _ => 1).symm a).1 = D.nextVisit.symm a.1 := fun a => by
    rw [Equiv.eq_symm_apply, ← cableSuccessor_one_fst, Equiv.apply_symm_apply]
  exact ofSuccessor_edge_snd _ _ _ (((D.cableNumbering fun _ => 1).symm c).1) D.isPositive
    D.nextVisit f (fun c₁ => hp _ _) (h _) c
    (fun b => (cableVisitEquiv_symm_snd D _ _).trans (congrArg Prod.snd
      ((cableSuccessor_one_fst D _).trans (congrArg D.nextVisit (cableVisitEquiv_fst D _ _)))))
    (fun b => (cableVisitEquiv_symm_snd D _ _).trans (congrArg Prod.snd
      ((hinv _).trans (congrArg D.nextVisit.symm (cableVisitEquiv_fst D _ _))))) s

theorem cable_curl_edge_snd (x : Fin (curl.cable fun _ => 1).numCrossings × Fin 4) :
    ((curl.cable fun _ => 1).edge x).2 = ![1, 0, 3, 2] x.2 :=
  cable_one_edge_snd curl _ (by decide +kernel) (by decide +kernel) x

theorem cable_curl_mirror_edge_snd (x : Fin (curl.mirror.cable fun _ => 1).numCrossings × Fin 4) :
    ((curl.mirror.cable fun _ => 1).edge x).2 = ![3, 2, 1, 0] x.2 :=
  cable_one_edge_snd curl.mirror _ (by decide +kernel) (by decide +kernel) x

/-- On one crossing the classes depend only on the two pairings of its slots. -/
theorem numClassesUnder_of_numCrossings_eq_one {n : ℕ} (hn : n = 1)
    (f g : Fin n × Fin 4 → Fin n × Fin 4) (f₀ g₀ : Fin 4 → Fin 4)
    (hf : ∀ x, (f x).2 = f₀ x.2) (hg : ∀ x, (g x).2 = g₀ x.2) :
    numClassesUnder f g =
      numClassesUnder (fun x : Fin 1 × Fin 4 => (x.1, f₀ x.2)) fun x => (x.1, g₀ x.2) := by
  subst hn
  rw [show f = fun x => (x.1, f₀ x.2) from
      funext fun x => Prod.ext (Subsingleton.elim _ _) (hf x),
    show g = fun x => (x.1, g₀ x.2) from
      funext fun x => Prod.ext (Subsingleton.elim _ _) (hg x)]

theorem curl_cable_numFreeCircles : (curl.cable fun _ => 1).numFreeCircles = 0 := by
  have := curl_subsingleton
  simp only [cable, ofSuccessor]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := (Finset.mem_filter.mp hi).2 (⟨0, by decide⟩, true) (Subsingleton.elim _ _)
  simp [crossedCopies, strandCopies] at h

theorem curl_mirror_cable_numFreeCircles :
    (curl.mirror.cable fun _ => 1).numFreeCircles = 0 := by
  have := curl_mirror_subsingleton
  simp only [cable, ofSuccessor]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := (Finset.mem_filter.mp hi).2 (⟨0, by decide⟩, true) (Subsingleton.elim _ _)
  simp [crossedCopies, strandCopies] at h

/-- A positive curl is worth `-A³`. -/
theorem kauffmanBracket_cable_curl :
    (curl.cable fun _ => 1).kauffmanBracket = -T 3 * circleValue := by
  rw [kauffmanBracket_of_numCrossings_eq_one _ (by decide +kernel),
    show (curl.cable fun _ => 1).stateCircles ∅ = 2 by
      rw [UnorientedDiagram.stateCircles, curl_cable_numFreeCircles,
        numClassesUnder_of_numCrossings_eq_one (by decide +kernel) _ _ _ ![1, 0, 3, 2]
          cable_curl_edge_snd fun x => by simp [UnorientedDiagram.smoothPartner]]
      decide +kernel,
    show (curl.cable fun _ => 1).stateCircles Finset.univ = 1 by
      rw [UnorientedDiagram.stateCircles, curl_cable_numFreeCircles,
        numClassesUnder_of_numCrossings_eq_one (by decide +kernel) _ _ _ ![3, 2, 1, 0]
          cable_curl_edge_snd fun x => by simp [UnorientedDiagram.smoothPartner]]
      decide +kernel]
  have h : T 1 * circleValue + T (-1) = (-T 3 : ℤ[T;T⁻¹]) := by
    rw [circleValue, mul_sub, mul_neg, ← T_add, ← T_add]
    norm_num
  rw [← h]
  ring

/-- A negative curl is worth `-A⁻³`. -/
theorem kauffmanBracket_cable_curl_mirror :
    (curl.mirror.cable fun _ => 1).kauffmanBracket = -T (-3) * circleValue := by
  rw [kauffmanBracket_of_numCrossings_eq_one _ (by decide +kernel),
    show (curl.mirror.cable fun _ => 1).stateCircles ∅ = 1 by
      rw [UnorientedDiagram.stateCircles, curl_mirror_cable_numFreeCircles,
        numClassesUnder_of_numCrossings_eq_one (by decide +kernel) _ _ _ ![1, 0, 3, 2]
          cable_curl_mirror_edge_snd fun x => by simp [UnorientedDiagram.smoothPartner]]
      decide +kernel,
    show (curl.mirror.cable fun _ => 1).stateCircles Finset.univ = 2 by
      rw [UnorientedDiagram.stateCircles, curl_mirror_cable_numFreeCircles,
        numClassesUnder_of_numCrossings_eq_one (by decide +kernel) _ _ _ ![3, 2, 1, 0]
          cable_curl_mirror_edge_snd fun x => by simp [UnorientedDiagram.smoothPartner]]
      decide +kernel]
  have h : T (-1) * circleValue + T 1 = (-T (-3) : ℤ[T;T⁻¹]) := by
    rw [circleValue, mul_sub, mul_neg, ← T_add, ← T_add]
    norm_num
    abel
  rw [← h]
  ring

theorem kirbyBracket_one (D : LinkDiagram) : D.kirbyBracket 1 = 1 := by
  rw [kirbyBracket, Fintype.sum_subsingleton _ fun _ => 0]
  simp [unknotColourValue_zero, coloredBracket_zero, kauffmanBracket_cable_zero]

theorem kirbyBracket_two_of_subsingleton (D : LinkDiagram) [Subsingleton D.Component]
    (x : D.Component) :
    D.kirbyBracket 2 = 1 + circleValue * (D.cable fun _ => 1).kauffmanBracket := by
  let _ : Unique D.Component := uniqueOfSubsingleton x
  rw [kirbyBracket, ← (Equiv.funUnique D.Component (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp [unknotColourValue_zero, unknotColourValue_one, coloredBracket_zero, coloredBracket_one,
    kauffmanBracket_cable_zero]

theorem kirbyJones_two (D : LinkDiagram) : D.kirbyJones 2 = 1 := by
  have : Subsingleton (D.Component → Fin (2 - 1)) :=
    ⟨fun f g => funext fun i => Fin.ext (by have := (f i).isLt; have := (g i).isLt; omega)⟩
  rw [kirbyJones, Fintype.sum_subsingleton _ fun _ => ⟨0, by omega⟩]
  simp [bracketQInt, qInt, qNat, framedColoredJones, coloredBracket_zero,
    kauffmanBracket_cable_zero]

theorem kirbyJones_three_of_subsingleton (D : LinkDiagram) [Subsingleton D.Component]
    (x : D.Component) :
    D.kirbyJones 3 = 1 + bracketQInt 2 *
      (C (((D.selfWrithe x + 1).negOnePow : ℤ)) * (D.cable fun _ => 1).kauffmanBracket) := by
  let _ : Unique D.Component := uniqueOfSubsingleton x
  rw [kirbyJones, ← (Equiv.funUnique D.Component (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp [bracketQInt, qInt, qNat, framedColoredJones, coloredBracket_zero, coloredBracket_one,
    kauffmanBracket_cable_zero, Subsingleton.elim (default : D.Component) x]

theorem isEmpty_component_circles_zero : IsEmpty (circles 0).Component :=
  ⟨fun x => by
    rcases x with ⟨S, hS⟩ | i
    · obtain ⟨y, -, -⟩ := Finset.mem_image.mp hS
      exact y.1.elim0
    · exact i.elim0⟩

theorem kirbyBracket_circles_zero (N : ℕ) : (circles 0).kirbyBracket N = 1 := by
  have := isEmpty_component_circles_zero
  rw [kirbyBracket, Fintype.sum_subsingleton _ isEmptyElim]
  simp [coloredBracket_of_numCrossings_eq_zero (circles 0) rfl]

theorem kirbyJones_circles_zero (r : ℕ) : (circles 0).kirbyJones r = 1 := by
  have := isEmpty_component_circles_zero
  rw [kirbyJones, Fintype.sum_subsingleton _ isEmptyElim]
  simp [framedColoredJones, coloredBracket_of_numCrossings_eq_zero (circles 0) rfl]

end LinkDiagram

end Canon
