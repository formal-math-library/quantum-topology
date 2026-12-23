import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Coproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries

/-!
# The comultiplication with the Cartan factors inverted

The quantum group at `q⁻¹` is the one at `q` with the `K γ` inverted. Carrying the comultiplication
at `q⁻¹` with its legs exchanged along this identification gives the comultiplication
`E ↦ E ⊗ 1 + K⁻¹ ⊗ E`, `F ↦ F ⊗ K + 1 ⊗ F` at `q`, here followed by two representations with
commuting images.

## Main definitions

* `Canon.QuantumGroup.invParameter`: the map from the quantum group at `p` to the one at `p⁻¹`.
* `Canon.QuantumGroup.twistedComulPair`: the comultiplication followed by two representations.
-/

noncomputable section

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

variable (R q) in
/-- The homomorphism `E i ↦ E i`, `F i ↦ F i`, `K γ ↦ K (-γ)` to the quantum group at the inverse
parameter. -/
def invParameter (p : kˣ) (hp : p = q⁻¹) : QuantumGroup R q →ₐ[k] QuantumGroup R p :=
  lift E F (fun γ => K (-γ)) fun a b h => by
    subst hp
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [K_mul_K, neg_add]
    | K_mul_E γ i => simp [K_mul_E]
    | K_mul_F γ i => simp [K_mul_F]
    | E_mul_F_self i =>
      rw [E_mul_F_self, neg_neg, Ki_eq, ← neg_sub (K (R.root i)), smul_neg, ← neg_smul, ← inv_neg,
        neg_sub]
      simp [inv_pow]
    | E_mul_F_ne i j h => exact E_mul_F_of_ne h
    | serre_E i j h => rw [← D.quantumSerre_inv_param, quantumSerre_E h]
    | serre_F i j h => rw [← D.quantumSerre_inv_param, quantumSerre_F h]

variable (p : kˣ) (hp : p = q⁻¹)

/-- The map to the inverse parameter fixes `E i`. -/
@[simp] lemma invParameter_E (i : I) : invParameter R q p hp (E i) = E i := by
  simp [invParameter]

/-- The map to the inverse parameter fixes `F i`. -/
@[simp] lemma invParameter_F (i : I) : invParameter R q p hp (F i) = F i := by
  simp [invParameter]

/-- The map to the inverse parameter sends `K γ` to `K (-γ)`. -/
@[simp] lemma invParameter_K (γ : X) : invParameter R q p hp (K γ) = K (-γ) := by
  simp [invParameter]

variable {A : Type*} [Ring A] [Algebra k A] (π π' : QuantumGroup R q →ₐ[k] A)
  (hc : ∀ x y, Commute (π x) (π' y))

include hc in
/-- Commuting representations commute after passing to the inverse parameter. -/
lemma commute_comp_invParameter (x y : QuantumGroup R q⁻¹) :
    Commute (π'.comp (invParameter R q⁻¹ q (inv_inv q).symm) x)
      (π.comp (invParameter R q⁻¹ q (inv_inv q).symm) y) :=
  (hc _ _).symm

/-- The comultiplication `E ↦ E ⊗ 1 + K⁻¹ ⊗ E`, `F ↦ F ⊗ K + 1 ⊗ F`, `K γ ↦ K γ ⊗ K γ` followed by
two representations with commuting images. -/
def twistedComulPair : QuantumGroup R q →ₐ[k] A :=
  (comulPair (π'.comp (invParameter R q⁻¹ q (inv_inv q).symm))
    (π.comp (invParameter R q⁻¹ q (inv_inv q).symm)) (commute_comp_invParameter π π' hc)).comp
    (invParameter R q q⁻¹ rfl)

/-- The twisted comultiplication at `E i`. -/
@[simp] lemma twistedComulPair_E (i : I) :
    twistedComulPair π π' hc (E i) = π (E i) + π (K (-R.root i)) * π' (E i) := by
  rw [twistedComulPair, AlgHom.comp_apply, invParameter_E, comulPair_E]
  simp [Ki_eq, (hc _ _).eq, add_comm]

/-- The twisted comultiplication at `F i`. -/
@[simp] lemma twistedComulPair_F (i : I) :
    twistedComulPair π π' hc (F i) = π (F i) * π' (Ki i) + π' (F i) := by
  rw [twistedComulPair, AlgHom.comp_apply, invParameter_F, comulPair_F]
  simp [Ki_eq, (hc _ _).eq, add_comm]

/-- The twisted comultiplication at `K γ`. -/
@[simp] lemma twistedComulPair_K (γ : X) :
    twistedComulPair π π' hc (K γ) = π (K γ) * π' (K γ) := by
  rw [twistedComulPair, AlgHom.comp_apply, invParameter_K, comulPair_K]
  simp [(hc _ _).eq]

end Canon.QuantumGroup

end
