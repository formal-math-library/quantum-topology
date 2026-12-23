import Canon.BMW.MinusTrace
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Links3.YangBaxter.DotBraiding
import Canon.Published3.YangBaxter.BWMRepresentation
import Canon.Published3.YangBaxter.VectorOperator
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin

/-!
# Tests for the representation of the Birman–Wenzl–Murakami algebra on tensor powers
-/

namespace Published3.BWMRepresentationSanity

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q r : Kˣ}
  (D : KauffmanBraiding K V q r) {n : ℕ}

/-- The generator `T_i` acts by the crossing on two neighbouring factors. -/
theorem bwmRepresentation_g (i : Fin (n - 1)) :
    D.bwmRepresentation n (BWMAlgebra.g r (D.cap D.cup) ((q : K)⁻¹ - q) i).val =
      TensorPower.adjacentOperator K V n i D.crossing.toLinearMap :=
  BWMAlgebra.lift_g _ i

/-- The generator `E_i` acts by the cap followed by the cup on two neighbouring factors. -/
theorem bwmRepresentation_e (i : Fin (n - 1)) :
    D.bwmRepresentation n (BWMAlgebra.e r (D.cap D.cup) ((q : K)⁻¹ - q) i) =
      TensorPower.adjacentOperator K V n i (D.cap.smulRight D.cup) :=
  BWMAlgebra.lift_e _ i

/-- It is the only algebra homomorphism with these values. -/
theorem bwmRepresentation_unique
    (ρ : BWMAlgebra K r (D.cap D.cup) ((q : K)⁻¹ - q) n →ₐ[K] Module.End K (⨂[K]^n V))
    (hg : ∀ i, ρ (BWMAlgebra.g r (D.cap D.cup) ((q : K)⁻¹ - q) i).val =
      TensorPower.adjacentOperator K V n i D.crossing.toLinearMap)
    (he : ∀ i, ρ (BWMAlgebra.e r (D.cap D.cup) ((q : K)⁻¹ - q) i) =
      TensorPower.adjacentOperator K V n i (D.cap.smulRight D.cup)) :
    ρ = D.bwmRepresentation n :=
  BWMAlgebra.algHom_ext (fun i => (hg i).trans (bwmRepresentation_g D i).symm)
    fun i => (he i).trans (bwmRepresentation_e D i).symm

/-- The value of a circle is the number `d` of the algebra `D_n(r, q)`, for `q ^ 2 ≠ 1`. -/
theorem cap_cup_eq_loopValue [Nontrivial V] (hq : (q : K) - (q : K)⁻¹ ≠ 0) :
    D.cap D.cup = BWMAlgebra.loopValue (r : K) q := by
  have h0 : D.cup ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by rw [← D.capLeft_cup v, h, TensorProduct.tmul_zero, map_zero, map_zero])
  have h1 := D.skein D.cup
  rw [D.crossing_cup, D.crossing_symm_cup, ← sub_smul] at h1
  have h2 : ((r : K)⁻¹ - r - ((q : K) - (q : K)⁻¹) * (1 - D.cap D.cup)) • D.cup = 0 := by
    rw [sub_smul _ _ D.cup, h1, mul_smul, sub_smul 1 _ D.cup, one_smul, sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_right h0
  rw [BWMAlgebra.loopValue, ← sub_eq_iff_eq_add, eq_div_iff hq]
  linear_combination h3

/-- The crossing satisfies the Yang–Baxter equation on `V ⊗ (V ⊗ V)`. -/
theorem isYangBaxter_crossing : TuraevBraid.IsYangBaxter D.crossing := by
  have h := congrArg (TensorProduct.assoc K V V V).conj D.yang_baxter
  have h1 : ∀ X : Module.End K (V ⊗[K] V), (TensorProduct.assoc K V V V).conj
      (_root_.YangBaxter.lTensorAssoc K V X) = X.lTensor V := fun X => by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, _root_.YangBaxter.lTensorAssoc, LinearMap.comp_apply,
      LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.conj_comp, h1] at h
  exact h

/-- A braid in the algebra acts as in the braid group representation of the crossing. -/
theorem bwmRepresentation_ofBraid (β : Braid.BraidGroup n) :
    D.bwmRepresentation n (BWMAlgebra.ofBraid r (D.cap D.cup) ((q : K)⁻¹ - q) n β).val =
      (QuantumGroup.braidGroupRepresentation D.crossing n
        (TuraevBraid.yangBaxterArtin _ (isYangBaxter_crossing D) n)
        (BraidGroup.ofArtin n β)).toLinearMap := by
  have h : (Units.map (D.bwmRepresentation n).toMonoidHom).comp
      (BWMAlgebra.ofBraid r (D.cap D.cup) ((q : K)⁻¹ - q) n) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm.toMonoidHom.comp
        ((QuantumGroup.braidGroupRepresentation D.crossing n
          (TuraevBraid.yangBaxterArtin _ (isYangBaxter_crossing D) n)).comp
            (BraidGroup.ofArtin n)) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    have h1 : BWMAlgebra.ofBraid r (D.cap D.cup) ((q : K)⁻¹ - q) n (Braid.BraidGroup.σ i) =
        BWMAlgebra.g r (D.cap D.cup) ((q : K)⁻¹ - q) i := Braid.BraidGroup.lift_σ _ _ _ i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, BraidGroup.ofArtin_σ, h1]
    exact (bwmRepresentation_g D i).trans
      (YangBaxter.braidGroupRepresentation_sigma D.crossing n
        (TuraevBraid.yangBaxterArtin _ (isYangBaxter_crossing D) n) i).1.symm
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- The only eigenvalues of a generator `T_i` are `q`, `-q⁻¹` and `r⁻¹`. -/
theorem bwmRepresentation_g_cubic (i : Fin (n - 1)) :
    let T := D.bwmRepresentation n (BWMAlgebra.g r (D.cap D.cup) ((q : K)⁻¹ - q) i).val
    (T - (r : K)⁻¹ • 1) * ((T - (q : K) • 1) * (T + (q : K)⁻¹ • 1)) = 0 := by
  intro T
  have h : (D.crossing.toLinearMap - (r : K)⁻¹ • 1) * ((D.crossing.toLinearMap - (q : K) • 1) *
      (D.crossing.toLinearMap + (q : K)⁻¹ • 1)) = 0 := by
    refine LinearMap.ext fun x => ?_
    have h1 : (D.crossing.toLinearMap - (q : K) • 1) ((D.crossing.toLinearMap + (q : K)⁻¹ • 1) x) =
        -(((q : K) - (q : K)⁻¹) * D.cap (D.crossing x)) • D.cup := by
      have h2 := D.skein (D.crossing x)
      rw [LinearEquiv.symm_apply_apply, sub_eq_iff_eq_add] at h2
      have h3 : (q : K) • (q : K)⁻¹ • x = x := smul_inv_smul₀ q.ne_zero x
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply, LinearEquiv.coe_coe, map_add, map_smul, h2]
      linear_combination (norm := module) (-1 : K) • h3
    rw [Module.End.mul_apply, Module.End.mul_apply, h1, map_smul, LinearMap.sub_apply,
      LinearEquiv.coe_coe, D.crossing_cup, LinearMap.smul_apply, Module.End.one_apply, sub_self,
      smul_zero, LinearMap.zero_apply]
  have h1 := congrArg (YangBaxter.adjacentHom K V n i) h
  rw [map_mul, map_mul, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_one, map_zero,
    YangBaxter.adjacentHom_apply, ← bwmRepresentation_g D i] at h1
  exact h1

/-- For the vector representation of the quantum group of `so_N` or `sp_N` and two strands, the
generator `T_1` acts by the braiding matrix `YangBaxter.vectorBraiding`. -/
theorem bwmRepresentation_vectorKauffman_g (ε : ℤˣ) (N : ℕ) (q : Kˣ) (h : ε = 1 ∨ Even N)
    (a b : Fin N) :
    (vectorKauffman ε N q h).bwmRepresentation 2 (BWMAlgebra.g _ _ _ 0).val
        (PiTensorProduct.tprod K ![Pi.single a 1, Pi.single b 1]) =
      ∑ p : Fin N × Fin N, _root_.YangBaxter.vectorBraiding ε N (q : K) p (a, b) •
        PiTensorProduct.tprod K ![Pi.single p.1 1, Pi.single p.2 1] := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [bwmRepresentation_g, TensorPower.adjacentOperator_tprod 0 hne rfl rfl]
  have h1 := vectorCrossing_single q.ne_zero h a b
  change TensorPower.insertTwo hne _ (vectorCrossing q.ne_zero h (_ ⊗ₜ _)) = _
  refine (congrArg _ h1).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, TensorPower.insertTwo_tmul]
  refine congrArg _ (congrArg _ (funext fun j => ?_))
  fin_cases j <;> simp

section Orthogonal

/-- For the orthogonal group `T_i` exchanges two neighbouring factors, as in the Brauer algebra. -/
theorem bwmRepresentation_dotBraiding_g (N : ℕ) (i : Fin (n - 1)) (f : Fin n → Fin N → K) :
    (dotBraiding K N).bwmRepresentation n (BWMAlgebra.g 1 _ _ i).val (PiTensorProduct.tprod K f) =
      PiTensorProduct.tprod K
        (f ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  rw [bwmRepresentation_g]
  exact YangBaxter.adjacentOperator_comm_tprod i f

/-- For the orthogonal group `E_i` contracts two neighbouring factors by the dot product and puts in
the invariant tensor `∑ e_j ⊗ e_j`. -/
theorem bwmRepresentation_dotBraiding_e (N : ℕ) (i : Fin (n - 1)) (f : Fin n → Fin N → K) :
    (dotBraiding K N).bwmRepresentation n (BWMAlgebra.e 1 _ _ i) (PiTensorProduct.tprod K f) =
      (f ⟨i.val, by omega⟩ ⬝ᵥ f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) • ∑ j,
        PiTensorProduct.tprod K (Function.update (Function.update f ⟨i.val, by omega⟩
          (Pi.single j 1)) ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ (Pi.single j 1)) := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have hne : (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := by simp [Fin.ext_iff]
  rw [bwmRepresentation_e, TensorPower.adjacentOperator_tprod i hne rfl rfl,
    LinearMap.smulRight_apply, map_smul]
  have h : TensorPower.insertTwo (k := K) hne f (dotBraiding K N).cup = ∑ j,
      PiTensorProduct.tprod K (Function.update (Function.update f ⟨i.val, Nat.lt_of_succ_lt hi⟩
        (Pi.single j 1)) ⟨i.val + 1, hi⟩ (Pi.single j 1)) := by
    rw [dotBraiding, map_sum]
    exact Finset.sum_congr rfl fun j _ => TensorPower.insertTwo_tmul hne f _ _
  rw [h]
  rfl

end Orthogonal

end Published3.BWMRepresentationSanity
