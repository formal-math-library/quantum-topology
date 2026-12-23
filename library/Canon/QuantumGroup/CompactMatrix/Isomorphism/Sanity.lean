import Canon.Lemmas.QuantumGroup.CompactMatrix.Isomorphism
import Canon.Lemmas.QuantumGroup.Corep.AbelianGroupMatrices
import Canon.Lemmas.QuantumGroup.Corep.FreeGroupParadox
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.CoefficientAlgebra
import Canon.QuantumGroup.Woronowicz

/-!
# Tests of isomorphisms of compact matrix quantum groups
-/

noncomputable section

namespace CompactMatrixQuantumGroupIsomorphismSanity

open CompactMatrixQuantumGroup CompactMatrixQuantumGroup.AbelianGroup CStarMinTensor
  QuantumHaar CStarAlgebra
open scoped TensorProduct

/-- Every quantum group is isomorphic to itself. -/
theorem isIsomorphic_self {n : ℕ} (G : CompactMatrixQuantumGroup.{0} n) : IsIsomorphic G G :=
  IsIsomorphic.refl G

/-- Isomorphy is symmetric. -/
theorem isIsomorphic_symm {n m : ℕ} {G : CompactMatrixQuantumGroup.{0} n}
    {H : CompactMatrixQuantumGroup.{0} m} (h : IsIsomorphic G H) : IsIsomorphic H G :=
  h.symm

/-- Isomorphy is transitive. -/
theorem isIsomorphic_trans {n m l : ℕ} {G : CompactMatrixQuantumGroup.{0} n}
    {H : CompactMatrixQuantumGroup.{0} m} {K : CompactMatrixQuantumGroup.{0} l}
    (h : IsIsomorphic G H) (h' : IsIsomorphic H K) : IsIsomorphic G K :=
  h.trans h'

/-- The entries generating the coefficient algebra are matrix coefficients of corepresentations,
and so is the whole algebra, which is dense. -/
theorem coefficientAlgebra_subset_matrixCoefficients {n : ℕ} (hn : 0 < n)
    (G : CompactMatrixQuantumGroup.{0} n) :
    (G.coefficientAlgebra : Set G.carrier) ⊆ matrixCoefficients G.comul ∧
      Dense (G.coefficientAlgebra : Set G.carrier) := by
  refine ⟨?_, G.dense_adjoin⟩
  have hu : IsUnit G.fund := Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)
  have hbar : IsUnit (G.fund.map star) := isUnit_map_star_of_transpose G.isUnit_transpose
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan G.comul_fund G.dense_adjoin)
    (dense_span_inl_mul_comul G.comul_fund hu hbar G.dense_adjoin)
    (dense_span_inr_mul_comul G.comul_fund hu hbar G.dense_adjoin)
  have hd := dense_goodSpan hh hl G.comul_fund hu hbar G.dense_adjoin
  have hle : G.coefficientAlgebra ≤ coeffAlgebra hh hl hd := StarAlgebra.adjoin_le (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact QuantumHaar.mem_irredSpan G.comul_fund G.fund_mem_unitary i j)
  intro a ha
  refine (Submodule.span_le.2 ?_ : irredSpan G.comul ≤ matrixCoefficients G.comul) (hle ha)
  rintro _ ⟨d, v, hv, hvu, hi, i, j, rfl⟩
  exact Submodule.subset_span ⟨d, v, ⟨hvu, hv⟩,
    ⟨Fin.pos_iff_nonempty.2 hi.nonempty, fun T hT => hi.eq_smul_one T hT⟩, i, j, rfl⟩

variable {H : Type} [Fintype H] [DecidableEq H] [AddCommGroup H] {n : ℕ}

/-- For the functions on a finite group the coefficient algebra is the whole algebra. -/
theorem mem_coefficientAlgebra (χ : Fin n → AddChar H ℂ)
    (hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h) (f : H → ℂ) :
    f ∈ (ofFiniteAbelian χ hχ).coefficientAlgebra :=
  mem_of_separating _ (fun g h hgh => by
    obtain ⟨i, hi⟩ := hχ g h hgh
    refine ⟨χ i, ?_, hi⟩
    rw [← Matrix.diagonal_apply_eq (fun i => (χ i : H → ℂ)) i]
    exact (fundCoefficient (ofFiniteAbelian χ hχ) i i).2) f

omit [Fintype H] [DecidableEq H] [AddCommGroup H] in
/-- Equal subalgebras are isomorphic by the identity. -/
theorem exists_equiv_of_eq {A : Type} [CStarAlgebra A] {S T : StarSubalgebra ℂ A} (h : S = T) :
    ∃ φ : S ≃⋆ₐ[ℂ] T, ∀ x, (φ x : A) = x := by
  subst h
  exact ⟨StarAlgEquiv.refl ℂ S, fun _ => rfl⟩

/-- The choice of the fundamental corepresentation does not matter: another matrix, of any size,
that generates the same `*`-algebra gives an isomorphic quantum group. -/
theorem isIsomorphic_of_adjoin_eq {m : ℕ} (G : CompactMatrixQuantumGroup.{0} n)
    (v : Matrix (Fin m) (Fin m) G.carrier) (h₁ : v ∈ unitary (Matrix (Fin m) (Fin m) G.carrier))
    (h₂ : IsUnit v.transpose)
    (h₃ : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin m × Fin m => v p.1 p.2) :
      Set G.carrier))
    (h₄ : ∀ i j, G.comul (v i j) = ∑ k, tmul (v i k) (v k j))
    (hS : StarAlgebra.adjoin ℂ (Set.range fun p : Fin m × Fin m => v p.1 p.2) =
      G.coefficientAlgebra) :
    IsIsomorphic G
      { carrier := G.carrier, fund := v, fund_mem_unitary := h₁, isUnit_transpose := h₂,
        dense_adjoin := h₃, comul := G.comul, comul_fund := h₄ } := by
  let G' : CompactMatrixQuantumGroup.{0} m :=
    { carrier := G.carrier, fund := v, fund_mem_unitary := h₁, isUnit_transpose := h₂,
      dense_adjoin := h₃, comul := G.comul, comul_fund := h₄ }
  obtain ⟨φ, hφ⟩ := exists_equiv_of_eq (S := G.coefficientAlgebra)
    (T := G'.coefficientAlgebra) hS.symm
  refine ⟨φ, fun a k b c h => ?_⟩
  simp only [hφ]
  exact h

/-- Two separating families of characters give isomorphic quantum groups. -/
theorem isIsomorphic_ofFiniteAbelian {m : ℕ} (χ : Fin n → AddChar H ℂ)
    (hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h) (ψ : Fin m → AddChar H ℂ)
    (hψ : ∀ g h, g ≠ h → ∃ i, ψ i g ≠ ψ i h) :
    IsIsomorphic (ofFiniteAbelian χ hχ) (ofFiniteAbelian ψ hψ) :=
  isIsomorphic_of_adjoin_eq (ofFiniteAbelian χ hχ) (ofFiniteAbelian ψ hψ).fund
    (ofFiniteAbelian ψ hψ).fund_mem_unitary (ofFiniteAbelian ψ hψ).isUnit_transpose
    (ofFiniteAbelian ψ hψ).dense_adjoin (ofFiniteAbelian ψ hψ).comul_fund
    (SetLike.ext fun f => ⟨fun _ => mem_coefficientAlgebra χ hχ f,
      fun _ => mem_coefficientAlgebra ψ hψ f⟩)

/-- The character `j ↦ (-i) ^ j` generates the same group as `j ↦ i ^ j`. -/
theorem isIsomorphic_cyclicFour_inverse :
    ∃ G : CompactMatrixQuantumGroup.{0} 1, IsIsomorphic cyclicFour G ∧
      ∃ H : CompactMatrixQuantumGroup.{0} 2, IsIsomorphic cyclicFour H := by
  refine ⟨ofFiniteAbelian (fun _ => quarterChar⁻¹) ?_, isIsomorphic_ofFiniteAbelian _ _ _ _,
    ofFiniteAbelian ![quarterChar, quarterChar⁻¹] ?_, isIsomorphic_ofFiniteAbelian _ _ _ _⟩
  · intro g h hgh
    refine ⟨0, fun e => hgh ?_⟩
    by_contra hne
    obtain ⟨_, hq⟩ := quarterChar_separates (-g) (-h) fun e' => hne (neg_injective e')
    exact hq (by simpa [AddChar.inv_apply] using e)
  · intro g h hgh
    obtain ⟨_, hq⟩ := quarterChar_separates g h hgh
    exact ⟨0, hq⟩

/-- A group-like unitary function on a finite group is a character. -/
theorem map_add_of_groupLike {f : H → ℂ} (hf : groupComul f = tmul f f) (g h : H) :
    f (g + h) = f g * f h := by
  have e := pointValue_add (v := Matrix.of fun (_ _ : Fin 1) => f) (fun i j => by
    simpa using hf) g h
  have e' := congrFun (congrFun e 0) 0
  simpa [pointValue, Matrix.mul_apply] using e'

/-- The cyclic group of order four and Klein's four-group have isomorphic `*`-algebras of
coefficients, namely the functions on four points, but are not isomorphic. -/
theorem not_isIsomorphic_cyclicFour_kleinFour : ¬ IsIsomorphic cyclicFour kleinFour := by
  rintro ⟨φ, hφ⟩
  let x : cyclicFour.coefficientAlgebra := fundCoefficient cyclicFour 0 0
  have hx : (x : cyclicFour.carrier) = (quarterChar : ZMod 4 → ℂ) := Matrix.diagonal_apply_eq _ _
  have hc := hφ x 1 (fun _ => x) (fun _ => x) (by
    rw [Fin.sum_univ_one]
    rw [hx]
    exact groupComul_character quarterChar)
  rw [Fin.sum_univ_one] at hc
  have hstar : star x * x = 1 := Subtype.ext (by
    change star (x : cyclicFour.carrier) * (x : cyclicFour.carrier) = 1
    rw [hx]
    exact star_mul_character quarterChar)
  have hu : star (φ x) * φ x = 1 := by rw [← map_star, ← map_mul, hstar, map_one]
  set f : kleinFour.carrier := (φ x : kleinFour.coefficientAlgebra).1 with hf
  have hadd := map_add_of_groupLike (f := f) hc
  have h0 : f 0 = 1 := by
    have h1 : star (f 0) * f 0 = 1 := congrFun (congrArg Subtype.val hu) 0
    have h2 := hadd 0 0
    rw [add_zero] at h2
    calc f 0 = star (f 0) * f 0 * f 0 := by rw [h1, one_mul]
      _ = 1 := by rw [mul_assoc, ← h2, h1]
  have hsq : φ (x * x) = 1 := by
    rw [map_mul]
    refine Subtype.ext (funext fun g => ?_)
    change f g * f g = 1
    have hg : g + g = 0 := by fin_cases g <;> rfl
    rw [← hadd, hg, h0]
  have hxx : x * x = 1 := EquivLike.injective φ (hsq.trans (map_one φ).symm)
  have h := congrFun (congrArg Subtype.val hxx) (1 : ZMod 4)
  change (x : cyclicFour.carrier) 1 * (x : cyclicFour.carrier) 1 = 1 at h
  rw [hx] at h
  change Complex.I ^ (1 : ZMod 4).val * Complex.I ^ (1 : ZMod 4).val = 1 at h
  norm_num [show (1 : ZMod 4).val = 1 from rfl, Complex.ext_iff] at h

/-- The trivial group is not isomorphic to the cyclic group of order four, although the scalars map
into its algebra. -/
theorem not_isIsomorphic_trivial_cyclicFour : ¬ IsIsomorphic
    (ofFiniteAbelian (H := Unit) (fun _ : Fin 1 => (1 : AddChar Unit ℂ))
      fun g h hgh => absurd (Subsingleton.elim g h) hgh) cyclicFour := by
  rintro ⟨φ, -⟩
  obtain ⟨a, ha⟩ := EquivLike.surjective φ (fundCoefficient cyclicFour 0 0)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, algebraMap ℂ _ c = a :=
    ⟨(a.1 : Unit → ℂ) (), Subtype.ext (funext fun _ => rfl)⟩
  rw [← hc, AlgHomClass.commutes] at ha
  have h : (fun _ => c : ZMod 4 → ℂ) = quarterChar :=
    (congrArg Subtype.val ha).trans (Matrix.diagonal_apply_eq _ _)
  have h₀ : c = Complex.I ^ (0 : ZMod 4).val := congrFun h 0
  have h₁ : c = Complex.I ^ (1 : ZMod 4).val := congrFun h 1
  rw [h₀] at h₁
  norm_num [show (1 : ZMod 4).val = 1 from rfl, ZMod.val_zero, Complex.ext_iff] at h₁

/-- The isomorphism need not extend to the C*-algebras: the dual of the free group on two letters
is isomorphic to a completion of its coefficient algebra that has no character. -/
theorem exists_isIsomorphic_carrier_not_equiv :
    ∃ G H : CompactMatrixQuantumGroup.{0} 2,
      IsIsomorphic G H ∧ IsEmpty (G.carrier ≃⋆ₐ[ℂ] H.carrier) := by
  obtain ⟨φ, hφ⟩ := FreeGroupParadox.exists_equiv
  refine ⟨freeGroupDual 2, FreeGroupParadox.quantumGroup, IsIsomorphic.of_fund φ fun i j => ?_,
    ⟨fun e => FreeGroupParadox.not_exists_character ⟨?_⟩⟩⟩
  · refine (congrArg FreeGroupParadox.quantumGroup.comul (hφ i j)).trans
      ((FreeGroupParadox.quantumGroup.comul_fund i j).trans ?_)
    exact Finset.sum_congr rfl fun k _ => congrArg₂ tmul (hφ i k).symm (hφ k j).symm
  · exact (UniversalCStarAlgebra.lift (FreeGroupDual.isBoundedRelations 2) (fun _ => (1 : ℂ))
      (FreeGroupDual.eval_relations_of_unitary _ fun _ => one_mem _)).comp e.symm.toStarAlgHom

end CompactMatrixQuantumGroupIsomorphismSanity

end
