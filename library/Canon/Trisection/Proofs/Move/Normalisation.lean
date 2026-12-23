/-
The normalised contraction is invariant under the moves.
-/
import Canon.Trisection.Proofs.Move.BlockValue
import Canon.Trisection.Proofs.Move.Parameters

/-!
# The normalisation

The stabilising datum has one number for each of its three blocks, and their product is its
contraction.  With the block `c + 2` charged to the summands of the pair `c` the normalised
contraction does not change under diffeomorphisms, isotopies and moves.

## Main definitions and results

* `HandleCalculus.normalisation`, `HandleCalculus.normalisation_ne_zero`.
* `HandleCalculus.normalisation_mul_eq_of_isMove`.
-/

open Set Function Module Coalgebra WithConv

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} [Field k] {A B C : Type u} [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The normalisation of the parameters `n`. -/
def normalisation (n : Fin 3 → ℕ) : k :=
  (∏ c, blockFactor P Q R ΛA ΛB ΛC (c + 2) ^ n c)⁻¹

variable {P Q R ΛA ΛB ΛC}

/-- No block has the number zero. -/
theorem blockFactor_ne_zero
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0) (b : Fin 3) :
    blockFactor P Q R ΛA ΛB ΛC b ≠ 0 := by
  rw [← prod_blockFactor, Finset.prod_ne_zero_iff] at hs
  exact hs b (Finset.mem_univ b)

/-- The normalisation is nowhere zero. -/
theorem normalisation_ne_zero
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0) (n : Fin 3 → ℕ) :
    normalisation P Q R ΛA ΛB ΛC n ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (blockFactor_ne_zero hs _))

/-- One more summand in each pair divides the normalisation by the stabilising number. -/
theorem normalisation_add_one {n n' : Fin 3 → ℕ} (h : ∀ c, n' c = n c + 1) :
    normalisation P Q R ΛA ΛB ΛC n' =
      normalisation P Q R ΛA ΛB ΛC n *
        (Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC)⁻¹ := by
  rw [normalisation, normalisation, ← mul_inv, ← prod_blockFactor,
    ← Equiv.prod_comp (Equiv.addRight (2 : Fin 3)) (blockFactor P Q R ΛA ΛB ΛC),
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun c _ => by rw [h, pow_succ]; rfl)

/-- One more summand in the pair `i` divides the normalisation by the number of the block
`i + 2`. -/
theorem normalisation_add_single (n : Fin 3 → ℕ) (i : Fin 3) :
    normalisation P Q R ΛA ΛB ΛC (n + Pi.single i 1) =
      normalisation P Q R ΛA ΛB ΛC n * (blockFactor P Q R ΛA ΛB ΛC (i + 2))⁻¹ := by
  have h : ∀ c, blockFactor P Q R ΛA ΛB ΛC (c + 2) ^ (n + Pi.single i 1 : Fin 3 → ℕ) c =
      blockFactor P Q R ΛA ΛB ΛC (c + 2) ^ n c *
        if c = i then blockFactor P Q R ΛA ΛB ΛC (i + 2) else 1 := fun c => by
    rcases eq_or_ne c i with rfl | hc
    · simp [pow_succ]
    · simp [hc]
  rw [normalisation, normalisation, ← mul_inv, Finset.prod_congr rfl fun c _ => h c,
    Finset.prod_mul_distrib, Fintype.prod_ite_eq']

/-- Diagrams related by a stabilisation have one normalised contraction. -/
theorem normalisation_mul_eq_of_isStabilisation (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0)
    {T T' : Trisection.Diagram} (h : Trisection.IsStabilisation T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    normalisation P Q R ΛA ΛB ΛC T.k * D.stateSum P Q R ΛA ΛB ΛC =
      normalisation P Q R ΛA ΛB ΛC T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨T₀, D₀, hT₀, hD₀, hmul⟩ := contraction_eq_mul_of_isStabilisation hb h hD hD'
  rw [contraction_eq_stabilising hb hT₀ hD₀] at hmul
  rw [normalisation_add_one fun c => (k_eq_add_one_of_isStabilisation h c).1, hmul]
  field_simp

/-- **Diagrams related by a diffeomorphism, an isotopy or a move have one normalised
contraction.** -/
theorem normalisation_mul_eq_of_isMove (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0)
    {T T' : Trisection.Diagram}
    (h : Trisection.IsDiffeomorphic T T' ∨ Trisection.IsIsotopic T T' ∨ Trisection.IsMove T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    normalisation P Q R ΛA ΛB ΛC T.k * D.stateSum P Q R ΛA ΛB ΛC =
      normalisation P Q R ΛA ΛB ΛC T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  rcases h with h | h | h | h | h
  · rw [k_eq_of_isDiffeomorphic h, contraction_eq_of_isDiffeomorphic hb h hD hD']
  · rw [k_eq_of_isIsotopic h, contraction_eq_of_isIsotopic hb h hD hD']
  · rw [k_eq_of_isHandleSlide h, contraction_eq_of_isHandleSlide hb hf h hD hD']
  · exact normalisation_mul_eq_of_isStabilisation hb hs h hD hD'
  · exact (normalisation_mul_eq_of_isStabilisation hb hs h hD' hD).symm

/-- Diagrams joined by these relations have one normalised contraction. -/
theorem normalisation_mul_eq_of_eqvGen (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0)
    {T T' : Trisection.Diagram}
    (h : Relation.EqvGen (fun S S' => Trisection.IsDiffeomorphic S S' ∨
      Trisection.IsIsotopic S S' ∨ Trisection.IsMove S S') T T')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    normalisation P Q R ΛA ΛB ΛC T.k * D.stateSum P Q R ΛA ΛB ΛC =
      normalisation P Q R ΛA ΛB ΛC T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  induction h with
  | rel S S' h => exact normalisation_mul_eq_of_isMove hb hf hs h hD hD'
  | refl S =>
    exact normalisation_mul_eq_of_isMove hb hf hs
      (Or.inr (Or.inl (DiagramMoves.isIsotopic_refl S))) hD hD'
  | symm S S' _ ih => exact (ih hD' hD).symm
  | trans S S' S'' _ _ ih ih' =>
    obtain ⟨E, hE⟩ := exists_isCode S'
    exact (ih hD hE).trans (ih' hE hD')

end HandleCalculus

end
