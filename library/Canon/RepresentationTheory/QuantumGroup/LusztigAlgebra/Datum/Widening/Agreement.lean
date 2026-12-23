import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Datum


namespace CartanDatum

variable {I : Type*} (D : CartanDatum I)

theorem pairing_self_pos (i : I) : 0 < D.pairing i i := by
  obtain ⟨k, hk, h⟩ := D.exists_form_single_self i
  simp only [pairing, h]
  omega

theorem cartanMatrix_mul_pairing_self (i j : I) :
    D.cartanMatrix i j * D.pairing i i = 2 * D.pairing i j := by
  have hne : D.pairing i i ≠ 0 := (D.pairing_self_pos i).ne'
  by_cases h : i = j
  · subst h
    simp only [cartanMatrix, Matrix.of_apply, Int.mul_ediv_cancel _ hne]
  · obtain ⟨n, hn⟩ := D.exists_d i j h
    have h2 : 2 * D.pairing i j = -(n : ℤ) * D.pairing i i := by
      simp only [pairing]
      linarith
    simp only [cartanMatrix, Matrix.of_apply, h2, Int.mul_ediv_cancel _ hne]

theorem cartanMatrix_eq_iff_mul_pairing_self (i j : I) (a : ℤ) :
    D.cartanMatrix i j = a ↔ a * D.pairing i i = 2 * D.pairing i j := by
  constructor
  · rintro rfl
    exact D.cartanMatrix_mul_pairing_self i j
  · intro h
    exact mul_right_cancel₀ (D.pairing_self_pos i).ne'
      ((D.cartanMatrix_mul_pairing_self i j).trans h.symm)

theorem cartanMatrix_cast_eq_div (i j : I) :
    (D.cartanMatrix i j : ℚ) = 2 * (D.pairing i j : ℚ) / (D.pairing i i : ℚ) := by
  have hne : (D.pairing i i : ℚ) ≠ 0 := by exact_mod_cast (D.pairing_self_pos i).ne'
  rw [eq_div_iff hne]
  exact_mod_cast D.cartanMatrix_mul_pairing_self i j

theorem cartanMatrix_self (i : I) : D.cartanMatrix i i = 2 := by
  rw [cartanMatrix_eq_iff_mul_pairing_self]

theorem cartanMatrix_eq_neg_d {i j : I} (h : i ≠ j) : D.cartanMatrix i j = -(D.d i j : ℤ) := by
  obtain ⟨n, hn⟩ := D.exists_d i j h
  have hc : D.cartanMatrix i j = -(n : ℤ) := by
    rw [cartanMatrix_eq_iff_mul_pairing_self]
    simp only [pairing]
    linarith
  rw [d, hc, neg_neg, Int.toNat_natCast]

theorem graph_cartanForm_single_single (G : SimpleGraph I) (i j : I) :
    G.cartanForm (Finsupp.single i 1) (Finsupp.single j 1) = G.cartanMatrix i j := by
  simp [SimpleGraph.cartanForm]

theorem exists_form_eq_graph_cartanForm [Finite I] (G : SimpleGraph I) :
    ∃ D : CartanDatum I, D.form = G.cartanForm := by
  have hsymm : LinearMap.BilinForm.IsSymm G.cartanForm := by
    have hc : ∀ i j, G.cartanMatrix j i = G.cartanMatrix i j := by
      intro i j
      by_cases h : i = j
      · subst h; rfl
      · by_cases ha : G.Adj i j
        · simp [SimpleGraph.cartanMatrix, h, Ne.symm h, ha, ha.symm]
        · have hb : ¬ G.Adj j i := fun h' => ha h'.symm
          simp [SimpleGraph.cartanMatrix, h, Ne.symm h, ha, hb]
    have hf : LinearMap.flip G.cartanForm = G.cartanForm := by
      refine Finsupp.lhom_ext fun i a => Finsupp.lhom_ext fun j b => ?_
      simp only [LinearMap.flip_apply, SimpleGraph.cartanForm, Finsupp.linearCombination_single,
        LinearMap.smul_apply, smul_eq_mul, hc]
      ring
    exact LinearMap.BilinForm.isSymm_def.2 fun x y => by
      simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ hf y x
  refine ⟨⟨inferInstance, G.cartanForm, hsymm, fun i => ⟨1, one_pos, ?_⟩, fun i j h => ?_⟩, rfl⟩
  · simp [graph_cartanForm_single_single, SimpleGraph.cartanMatrix]
  · by_cases ha : G.Adj i j
    · exact ⟨1, by simp [graph_cartanForm_single_single, SimpleGraph.cartanMatrix, h, ha]⟩
    · exact ⟨0, by simp [graph_cartanForm_single_single, SimpleGraph.cartanMatrix, h, ha]⟩

theorem cartanMatrix_eq_graph_cartanMatrix (G : SimpleGraph I) (hD : D.form = G.cartanForm) :
    D.cartanMatrix = G.cartanMatrix := by
  have hp : ∀ i j, D.pairing i j = G.cartanMatrix i j := fun i j => by
    rw [pairing, hD, graph_cartanForm_single_single]
  ext i j
  rw [cartanMatrix_eq_iff_mul_pairing_self, hp, hp]
  simp [SimpleGraph.cartanMatrix]

theorem cartanMatrix_eq_pairing_of_graph [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (hD : D.form = G.cartanForm) (i j : I) :
    D.cartanMatrix i j = D.pairing i j ∧
      D.pairing i j = if i = j then 2 else if G.Adj i j then -1 else 0 := by
  have hp : ∀ i j, D.pairing i j = G.cartanMatrix i j := fun i j => by
    rw [pairing, hD, graph_cartanForm_single_single]
  refine ⟨by rw [D.cartanMatrix_eq_graph_cartanMatrix G hD, hp], ?_⟩
  rw [hp]
  by_cases h : i = j
  · simp [SimpleGraph.cartanMatrix, h]
  · by_cases ha : G.Adj i j <;> simp [SimpleGraph.cartanMatrix, h, ha]

end CartanDatum
