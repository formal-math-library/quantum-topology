/-
Proof that Jimbo's R-matrix on tensor powers satisfies the Hecke relations at every parameter.
-/
import Canon.Lemmas.StandardForms.JimboHecke.Operators
import Canon.Lemmas.StandardForms.JimboHecke.StandardBasis
import Canon.StandardForms.JimboHecke.Statements

/-!
# Jimbo's R-matrix satisfies the Hecke relations at every parameter: proof

In the basis of words the R-matrix on neighbouring factors is an exchange operator, whose relations
hold for every parameter; a change of scale moves them to the normalisation of Sikora. The basis
of the Hecke algebra comes from Matsumoto's lemma and the rank `k!`, and the positive permutation
braids are identified through the divisors of the half twist.
-/

open scoped TensorProduct
open HeckeAlgebraB QuantumGroup QuantumSchurWeyl

namespace StandardForms.JimboHecke

variable {F : Type*} [Field F] (t : Fˣ) (n : ℕ)

/-- `t⁻¹ t^n = t^(n-1)`. -/
private theorem scale_left :
    ((t⁻¹ : Fˣ) : F) * ((t ^ n : Fˣ) : F) = ((t ^ ((n : ℤ) - 1) : Fˣ) : F) := by
  rw [← Units.val_mul, ← zpow_natCast t n, ← zpow_neg_one, ← zpow_add]
  ring_nf

/-- The scale turns `q - q⁻¹` at `q = t^n` into `t^(n-1) - t^(-n-1)`. -/
private theorem scale_sub :
    ((t⁻¹ : Fˣ) : F) * (((t ^ n : Fˣ) : F) - (((t ^ n)⁻¹ : Fˣ) : F)) =
      ((t ^ ((n : ℤ) - 1) : Fˣ) : F) - ((t ^ (-(n : ℤ) - 1) : Fˣ) : F) := by
  rw [mul_sub, scale_left, ← Units.val_mul, ← zpow_natCast t n, ← zpow_neg, ← zpow_neg_one,
    ← zpow_add]
  ring_nf

/-- The product of the two roots is `t⁻²`. -/
private theorem scale_mul :
    ((t ^ ((n : ℤ) - 1) : Fˣ) : F) * ((t ^ (-(n : ℤ) - 1) : Fˣ) : F) =
      ((t⁻¹ : Fˣ) : F) * ((t⁻¹ : Fˣ) : F) := by
  rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_neg_one, ← zpow_add]
  ring_nf

/-- Every permutation has a reduced word. -/
private theorem exists_isReducedWord {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ∃ w, IsReducedWord π w := by
  rcases k with _ | m
  · exact ⟨[], Subsingleton.elim _ _, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
    refine ⟨w, (toPerm_prod_map_σ w).trans hw, fun v hv => ?_⟩
    exact (isReduced_iff_forall_le w).1 hr v ((toPerm_prod_map_σ v).symm.trans (hv.trans hw.symm))

/-- Jimbo's R-matrix on tensor powers satisfies the Hecke relations, and the standard basis acts
by the positive permutation braids.

Route: the source lists these facts as known. The relations of the operators come from the exchange
operators in the basis of words (`exists_scaledRep`, `scaled_mul_self`), with no hypothesis on
`t` besides being nonzero; independence of the reduced word is Matsumoto's lemma and the basis
follows from spanning and the rank `k!` (`exists_permBasis`); a positive permutation braid is
spelt by each reduced word of its permutation (`eq_prod_map_σ`), so the braid representation,
which agrees with `ρ` on the generators, carries it to the operator of the basis element. -/
theorem rMatrix_hecke_relations_proved {F : Type*} [Field F] (t : Fˣ) {n k : ℕ} (hn : 2 ≤ n)
    (hk : 1 ≤ k) :
    let R : Module.End F ((Fin n → F) ⊗[F] (Fin n → F)) :=
      ((t⁻¹ : Fˣ) : F) • QuantumGroup.jimboRMatrix (t ^ n) n
    let e : Fin n → Fin n → F := fun c => Pi.single c 1
    let α : F := ((t ^ ((n : ℤ) - 1) : Fˣ) : F)
    let β₀ : F := ((t ^ (-(n : ℤ) - 1) : Fˣ) : F)
    let Ri : Fin (k - 1) → Module.End F (⨂[F]^k (Fin n → F)) := fun i =>
      TensorPower.adjacentOperator F (Fin n → F) k i R
    let toH : Braid.BraidGroup k →* HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k :=
      @HeckeAlgebraB.braidHom F _ (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) (Units.invertible _) k
    let h : Fin (k - 1) → HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k := fun i =>
      toH (Braid.BraidGroup.σ i)
    ((∀ a, R (e a ⊗ₜ e a) = α • (e a ⊗ₜ e a)) ∧
      (∀ a b, a < b → R (e a ⊗ₜ e b) = ((t⁻¹ : Fˣ) : F) • (e b ⊗ₜ e a)) ∧
      (∀ a b, a < b → R (e b ⊗ₜ e a) =
        ((t⁻¹ : Fˣ) : F) • (e a ⊗ₜ e b) + (α - β₀) • (e b ⊗ₜ e a)) ∧
      (∃ R' : Module.End F ((Fin n → F) ⊗[F] (Fin n → F)), R * R' = 1 ∧ R' * R = 1 ∧
        (t : F) • R - ((t⁻¹ : Fˣ) : F) • R' =
          (((t ^ (n : ℤ) : Fˣ) : F) - ((t ^ (-(n : ℤ)) : Fˣ) : F)) • 1) ∧
      (R - α • 1) * (R + β₀ • 1) = 0) ∧
    ((∀ i, (h i - α • 1) * (h i + β₀ • 1) = 0) ∧
      (∀ π : Equiv.Perm (Fin k), ∃ w, IsReducedWord π w) ∧
      ∃ b : Module.Basis (Equiv.Perm (Fin k)) F
          (HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k),
        ∀ π w, IsReducedWord π w → (w.map h).prod = b π) ∧
    ((∀ i, IsUnit (Ri i)) ∧
      (∀ i j, i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val → Ri i * Ri j = Ri j * Ri i) ∧
      (∀ i j, i.val + 1 = j.val → Ri i * Ri j * Ri i = Ri j * Ri i * Ri j) ∧
      ∀ i, (Ri i - α • 1) * (Ri i + β₀ • 1) = 0) ∧
    (∃! ρ : HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k →ₐ[F]
        Module.End F (⨂[F]^k (Fin n → F)), ∀ i, ρ (h i) = Ri i) ∧
    (∃ β : Braid.BraidGroup k →* LinearMap.GeneralLinearGroup F (⨂[F]^k (Fin n → F)),
      ∀ i, (β (Braid.BraidGroup.σ i) : Module.End F (⨂[F]^k (Fin n → F))) = Ri i) ∧
    ∀ (ρ : HeckeAlgebraB F (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k →ₐ[F]
        Module.End F (⨂[F]^k (Fin n → F)))
      (β : Braid.BraidGroup k →* LinearMap.GeneralLinearGroup F (⨂[F]^k (Fin n → F))),
      (∀ i, ρ (h i) = Ri i) →
      (∀ i, (β (Braid.BraidGroup.σ i) : Module.End F (⨂[F]^k (Fin n → F))) = Ri i) →
      (∀ π w, IsReducedWord π w → ρ (w.map h).prod = (w.map Ri).prod) ∧
      (∀ π : Equiv.Perm (Fin k),
        (∃! P, P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside k) ∧
          Braid.BraidGroup.toPerm k P = π) ∧
        ∀ P, P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside k) →
          Braid.BraidGroup.toPerm k P = π → ∀ w, IsReducedWord π w →
            ρ (w.map h).prod = (β P : Module.End F (⨂[F]^k (Fin n → F)))) ∧
      ∀ x, (β x : Module.End F (⨂[F]^k (Fin n → F))) = ρ (toH x) := by
  intro R e α β₀ Ri toH h
  let : Invertible ((t⁻¹ ^ 2 : Fˣ) : F) := Units.invertible _
  have hT : ∀ i, h i = T (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) i := fun i => braidHom_σ k _ _ i
  have hsq : ((t⁻¹ ^ 2 : Fˣ) : F) = ((t⁻¹ : Fˣ) : F) * ((t⁻¹ : Fˣ) : F) := by
    rw [Units.val_pow_eq_pow_val, pow_two]
  have hsub : ((t⁻¹ : Fˣ) : F) * (((t ^ n : Fˣ) : F) - (((t ^ n)⁻¹ : Fˣ) : F)) = α - β₀ :=
    scale_sub t n
  have hmul : α * β₀ = ((t⁻¹ : Fˣ) : F) * ((t⁻¹ : Fˣ) : F) := scale_mul t n
  have hR : R * R = (α - β₀) • R + (((t⁻¹ : Fˣ) : F) * ((t⁻¹ : Fˣ) : F)) • 1 := by
    rw [← hsub]; exact scaled_mul_self _ _ _
  have hh : ∀ i, h i * h i = (α - β₀) • h i + (α * β₀) • 1 := fun i => by
    rw [hT, T_mul_self, Algebra.algebraMap_eq_smul_one, hsq, hmul]
  obtain ⟨ρ₀, hρ₀⟩ := exists_scaledRep (t ^ n) t⁻¹ n k _ _ hsub.symm hsq
  have hρh : ∀ i, ρ₀ (h i) = Ri i := fun i => by rw [hT]; exact hρ₀ i
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun i => eigen_mul_eigen α β₀ (hh i), exists_isReducedWord, ?_⟩, ⟨fun i => ?_, ?_, ?_, ?_⟩,
    ⟨ρ₀, hρh, fun ρ hρ => algHom_ext _ _ fun i => ?_⟩,
    ⟨(Units.map ρ₀.toMonoidHom).comp (braidUnitHom _ _ k), fun i => ?_⟩, ?_⟩
  · intro a
    simp only [R, e, ← Pi.basisFun_apply, LinearMap.smul_apply, jimboRMatrix_basis, if_true,
      smul_smul]
    rw [scale_left t n]
  · intro a b hab
    simp only [R, e, ← Pi.basisFun_apply, LinearMap.smul_apply, jimboRMatrix_basis, if_neg hab.ne,
      if_neg hab.not_gt, add_zero]
  · intro a b hab
    simp only [R, e, ← Pi.basisFun_apply, LinearMap.smul_apply, jimboRMatrix_basis,
      if_neg hab.ne', if_pos hab, smul_add, smul_smul, hsub]
  · obtain ⟨hu, hs⟩ :=
      isUnit_and_skein (A := Module.End F ((Fin n → F) ⊗[F] (Fin n → F))) _ t⁻¹ hR
    refine ⟨_, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu, ?_⟩
    rw [inv_inv] at hs
    refine hs.trans ?_
    rw [← hsub, ← mul_assoc, Units.mul_inv, one_mul, zpow_natCast, zpow_neg, zpow_natCast]
  · exact eigen_mul_eigen (A := Module.End F ((Fin n → F) ⊗[F] (Fin n → F))) α β₀
      (by rw [hmul]; exact hR)
  · obtain ⟨B, hB⟩ := exists_permBasis (α - β₀) ((t⁻¹ ^ 2 : Fˣ) : F) k
    refine ⟨B, fun π w hw => ?_⟩
    rw [funext hT, hB π w hw.1 hw.2]
  · rw [← hρh]
    rw [hT]
    exact (unitT (α - β₀) _ k i).isUnit.map ρ₀
  · intro i j hij
    simp only [← hρh, ← map_mul, hT]
    rcases hij with h' | h'
    · rw [T_comm _ _ i j h']
    · rw [T_comm _ _ j i h']
  · intro i j hij
    simp only [← hρh, ← map_mul, hT]
    rw [T_braid _ _ i j hij.symm]
  · intro i
    have := congrArg ρ₀ (hh i)
    simp only [map_mul, map_add, map_smul, map_one, hρh] at this
    exact eigen_mul_eigen (A := Module.End F (⨂[F]^k (Fin n → F))) α β₀ this
  · rw [← hT, hρ i, hρh]
  · rw [← hρh]; rfl
  intro ρ β hρ hβ
  obtain rfl : ρ = ρ₀ := algHom_ext _ _ fun i => by rw [← hT, hρ i, hρh]
  have hfac : ∀ x, (β x : Module.End F (⨂[F]^k (Fin n → F))) = ρ (toH x) := by
    have hb : β = (Units.map ρ.toMonoidHom).comp (braidUnitHom _ _ k) :=
      Braid.BraidGroup.hom_ext fun i => Units.ext (by rw [hβ, ← hρh]; rfl)
    intro x
    rw [hb]
    rfl
  refine ⟨fun π w _ => ?_, fun π => ⟨existsUnique_simple π, fun P hP hPπ w hw => ?_⟩, hfac⟩
  · rw [map_list_prod, List.map_map, ← funext hρh]; rfl
  · rw [hfac, eq_prod_map_σ hP hPπ hw.1 hw.2, map_list_prod toH, List.map_map]; rfl

end StandardForms.JimboHecke
