import Canon.QT.Witnesses.Topology.Knot.Kontsevich.IntegralCarriers.EvenCase
import Canon.Models.KontsevichCarriers.Pairing
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

namespace KontsevichCarriers

open MvPolynomial

variable {ι : Type*}

/-- The apolar pairing `⟨f, p⟩ = ∑_α α! f_α p_α`, bilinear. -/
def apolarPairing : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun α : ι →₀ ℕ =>
    (α.prod fun _ k => (k.factorial : ℂ)) • MvPolynomial.lcoeff ℂ α) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The apolar pairing written out as a sum over the support of the first argument. -/
theorem apolarPairing_apply (f : MvPolynomial ι ℂ) :
    apolarPairing f = ∑ α ∈ f.support,
      coeff α f • (α.prod fun _ k => (k.factorial : ℂ)) • MvPolynomial.lcoeff ℂ α :=
  rfl

/-- The apolar pairing of a monomial. -/
theorem apolarPairing_monomial (β : ι →₀ ℕ) (c : ℂ) (p : MvPolynomial ι ℂ) :
    apolarPairing (monomial β c) p = c * ((β.prod fun _ k => (k.factorial : ℂ)) * coeff β p) := by
  change Finsupp.linearCombination ℂ (fun α : ι →₀ ℕ =>
    (α.prod fun _ k => (k.factorial : ℂ)) • MvPolynomial.lcoeff ℂ α) (Finsupp.single β c) p = _
  rw [Finsupp.linearCombination_single]
  simp [smul_eq_mul]

/-- The factorial weight grows by `βᵢ + 1` when `Xᵢ` is added. -/
theorem prod_factorial_single_add [Fintype ι] [DecidableEq ι] (i : ι) (β : ι →₀ ℕ) :
    ((Finsupp.single i 1 + β).prod fun _ k => (k.factorial : ℂ)) =
      (β.prod fun _ k => (k.factorial : ℂ)) * ((β i : ℂ) + 1) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  have key : ∀ j, (((Finsupp.single i 1 + β : ι →₀ ℕ) j).factorial : ℂ) =
      (if j = i then (β i : ℂ) + 1 else 1) * ((β j).factorial : ℂ) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, if_true]
      rw [add_comm 1, Nat.factorial_succ]
      push_cast
      ring
    · simp [hj]
  simp only [key, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Multiplication by `Xᵢ` in the first slot is `∂/∂Xᵢ` in the second. -/
theorem apolarPairing_X_mul [Fintype ι] [DecidableEq ι] (i : ι) (f p : MvPolynomial ι ℂ) :
    apolarPairing (X i * f) p = apolarPairing f (pderiv i p) := by
  induction f using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [X, monomial_mul, one_mul, apolarPairing_monomial, apolarPairing_monomial,
      prod_factorial_single_add, coeff_pderiv, add_comm β]
    ring
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]

/-- Multiplication by a linear form `∑ cᵢ Xᵢ` in the first slot is `∑ cᵢ ∂/∂Xᵢ` in the second. -/
theorem apolarPairing_linear_mul [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (f p : MvPolynomial ι ℂ) :
    apolarPairing ((∑ i, c i • X i) * f) p = apolarPairing f (∑ i, c i • pderiv i p) := by
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, apolarPairing_X_mul]

/-- `⟨1, p⟩` is the constant term of `p`. -/
theorem apolarPairing_one (p : MvPolynomial ι ℂ) : apolarPairing 1 p = coeff 0 p := by
  rw [one_def, apolarPairing_monomial]
  simp

/-- The module's pairing is the apolar pairing after the substitution
`Xⱼ ↦ ∑ᵢ B(bⱼ, bᵢ) Xᵢ`. -/
theorem symmetricPairing_eq [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L)
    (s : MvPolynomial ι ℂ) :
    LieAlgebra.symmetricPairing b B s =
      apolarPairing (aeval (fun j => ∑ i, B (b j) (b i) • X i) s) := by
  rw [LieAlgebra.symmetricPairing, apolarPairing_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul, mul_comm]

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

open MvPolynomial

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

/-- The substitution `Xⱼ ↦ ∑ᵢ B(bⱼ, bᵢ) Xᵢ` of the module's pairing. -/
def metricSubst (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval fun j => ∑ i, B (b j) (b i) • X i

/-- The contraction by `B(x, ·)` on polynomials: `∑ᵢ B(x, bᵢ) ∂/∂Xᵢ`. -/
def polyContraction (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) (x : L) :
    MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, B x (b i) • ((pderiv (R := ℂ) i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ)

omit [DecidableEq ι] in
/-- The contraction on polynomials, written out. -/
theorem polyContraction_apply (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) (x : L)
    (f : MvPolynomial ι ℂ) : polyContraction b B x f = ∑ i, B x (b i) • pderiv i f := by
  simp [polyContraction]

omit [DecidableEq ι] in
/-- The contraction on polynomials is a derivation. -/
theorem polyContraction_mul (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) (x : L)
    (f g : MvPolynomial ι ℂ) :
    polyContraction b B x (f * g) = polyContraction b B x f * g + f * polyContraction b B x g := by
  simp only [polyContraction_apply, pderiv_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- On the image of a generator the contraction is the constant `B(x, y)`. -/
theorem polyContraction_superSymEquiv_ι (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (x y : L) :
    polyContraction b B x (superSymEquivMvPolynomial h b (superSymι 𝓛 y)) =
      algebraMap ℂ (MvPolynomial ι ℂ) (B x y) := by
  have key : polyContraction b B x ∘ₗ (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ
      superSymι 𝓛 = Algebra.linearMap ℂ (MvPolynomial ι ℂ) ∘ₗ B x := by
    refine b.ext fun j => ?_
    simp [polyContraction_apply, superSymEquivMvPolynomial_ι, pderiv_X, Pi.single_apply,
      smul_eq_C_mul]
  exact LinearMap.congr_fun key y

omit [DecidableEq ι] in
/-- The substitution sends the image of a generator `ι x` to `∑ᵢ B(x, bᵢ) Xᵢ`. -/
theorem metricSubst_superSymEquiv_ι (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (x : L) :
    metricSubst b B (superSymEquivMvPolynomial h b (superSymι 𝓛 x)) = ∑ i, B x (b i) • X i := by
  have key : (metricSubst b B).toLinearMap ∘ₗ (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ
      superSymι 𝓛 = ∑ i, (B.flip (b i)).smulRight (X i : MvPolynomial ι ℂ) := by
    refine b.ext fun j => ?_
    simp [metricSubst, superSymEquivMvPolynomial_ι]
  simpa using LinearMap.congr_fun key x

/-- When the odd part is zero, a contraction of any parity is one of parity `0`. -/
theorem isContraction_zero_of_odd_eq_bot (h : 𝓛 1 = ⊥) {B : LinearMap.BilinForm ℂ L}
    {p : ZMod 2} {x : L} {D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) : IsContraction B 0 x D := by
  refine ⟨hD.1, fun q y hy s => ?_⟩
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 q with rfl | rfl
  · rw [hD.2 0 y hy s]
    simp
  · rw [h, Submodule.mem_bot] at hy
    subst hy
    simp

/-- The equivalence carries every contraction by `B(x, ·)` to the contraction on polynomials. -/
theorem superSymEquiv_contraction (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    {B : LinearMap.BilinForm ℂ L} {p : ZMod 2} {x : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) (s : SuperSymmetricAlgebra 𝓛) :
    superSymEquivMvPolynomial h b (D s) =
      polyContraction b B x (superSymEquivMvPolynomial h b s) := by
  have hD0 := isContraction_zero_of_odd_eq_bot h hD
  refine LinearMap.congr_fun (linearMap_eq
    (D := (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ D)
    (E := polyContraction b B x ∘ₗ (superSymEquivMvPolynomial h b).toLinearMap) ?_ ?_) s
  · simp [hD0.1, polyContraction_apply]
  · intro q y hy t ht
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at ht ⊢
    rw [hD0.2 q y hy t, map_mul, polyContraction_mul, polyContraction_superSymEquiv_ι, ← ht,
      ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add, map_smul, map_mul,
      Algebra.smul_def]

/-- The module's pairing read through `e`, as a bilinear form on `S(𝔤)`. -/
def pullbackPairing (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) :
    SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] ℂ :=
  (apolarPairing ∘ₗ (metricSubst b B).toLinearMap ∘ₗ
    (superSymEquivMvPolynomial h b).toLinearMap).compl₂
      (superSymEquivMvPolynomial h b).toLinearMap

/-- The pullback pairing is the module's `symmetricPairing b B (e u) (e v)`. -/
theorem pullbackPairing_apply (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (u v : SuperSymmetricAlgebra 𝓛) :
    pullbackPairing h b B u v = LieAlgebra.symmetricPairing b B
      (superSymEquivMvPolynomial h b u) (superSymEquivMvPolynomial h b v) := by
  rw [symmetricPairing_eq]
  rfl

/-- The pullback pairing has `Q 1 1 = 1`, `Q 1 (y t) = 0` and `Q (x s) t = Q s (∂_x t)`. -/
theorem pullbackPairing_spec (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) :
    pullbackPairing h b B 1 1 = 1 ∧
      (∀ y t, pullbackPairing h b B 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, pullbackPairing h b B (superSymι 𝓛 x * s) t =
          pullbackPairing h b B s (D t) := by
  refine ⟨?_, fun y t => ?_, fun p x _ D hD s t => ?_⟩
  · change apolarPairing (metricSubst b B (superSymEquivMvPolynomial h b 1))
      (superSymEquivMvPolynomial h b 1) = 1
    simp [apolarPairing_one]
  · change apolarPairing (metricSubst b B (superSymEquivMvPolynomial h b 1))
      (superSymEquivMvPolynomial h b (superSymι 𝓛 y * t)) = 0
    simp [apolarPairing_one, superSymEquivMvPolynomial_ι_eq_sum, Finset.sum_mul, coeff_X_mul']
  · change apolarPairing (metricSubst b B (superSymEquivMvPolynomial h b (superSymι 𝓛 x * s)))
      (superSymEquivMvPolynomial h b t) = apolarPairing
        (metricSubst b B (superSymEquivMvPolynomial h b s)) (superSymEquivMvPolynomial h b (D t))
    rw [map_mul, map_mul, metricSubst_superSymEquiv_ι, apolarPairing_linear_mul,
      superSymEquiv_contraction h b hD, polyContraction_apply]

omit [DirectSum.Decomposition 𝓛] in
/-- When the odd part is zero every form is even. -/
theorem even_form_of_odd_eq_bot (h : 𝓛 1 = ⊥) (B : LinearMap.BilinForm ℂ L) :
    ∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0 := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  intro p q x y hx hy hpq
  rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl
  · exact absurd rfl hpq
  · rw [h, Submodule.mem_bot] at hy
    rw [hy, map_zero]
  · rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.zero_apply]
  · exact absurd rfl hpq

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

open MvPolynomial

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

/-- On two generators the pulled-back pairing is `B x y`, first slot to first slot. -/
theorem pullbackPairing_ι_ι (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (x y : L) :
    pullbackPairing h b B (superSymι 𝓛 x) (superSymι 𝓛 y) = B x y := by
  change apolarPairing (metricSubst b B (superSymEquivMvPolynomial h b (superSymι 𝓛 x)))
    (superSymEquivMvPolynomial h b (superSymι 𝓛 y)) = B x y
  rw [metricSubst_superSymEquiv_ι, ← mul_one (∑ i, B x (b i) • X i), apolarPairing_linear_mul,
    ← polyContraction_apply, polyContraction_superSymEquiv_ι, apolarPairing_one]
  simp

/-- The module's pairing on two variables: `symmetricPairing b B (X j) (X i) = B(bⱼ, bᵢ)`. -/
theorem symmetricPairing_X_X (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (i j : ι) :
    LieAlgebra.symmetricPairing b B (X j) (X i) = B (b j) (b i) := by
  rw [← pullbackPairing_ι_ι h b B (b j) (b i), pullbackPairing_apply,
    superSymEquivMvPolynomial_ι, superSymEquivMvPolynomial_ι]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

open MvPolynomial

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

omit [Fintype ι] [DecidableEq ι] in
/-- When the odd part is zero, a generator commutes with every element. -/
theorem mul_ι_comm_of_odd_eq_bot (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L) (x : L)
    (s : SuperSymmetricAlgebra 𝓛) : s * superSymι 𝓛 x = superSymι 𝓛 x * s := by
  apply (superSymEquivMvPolynomial h b).injective
  rw [map_mul, map_mul, mul_comm]

/-- The pulled-back pairing has the three right-hand properties of `superPairingRightStatement`. -/
theorem pullbackPairing_spec_right (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) :
    pullbackPairing h b B 1 1 = 1 ∧
      (∀ y t, pullbackPairing h b B 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, pullbackPairing h b B (s * superSymι 𝓛 x) t =
          pullbackPairing h b B s (D t) := by
  obtain ⟨h1, h2, h3⟩ := pullbackPairing_spec h b B
  refine ⟨h1, h2, fun p x hx D hD s t => ?_⟩
  rw [mul_ι_comm_of_odd_eq_bot h b x s]
  exact h3 p x hx D hD s t

/-- In the even case the right pairing is the pulled-back pairing. -/
theorem pairingRight_eq_pullbackPairing (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) :
    pairingRight B (even_form_of_odd_eq_bot h B) = pullbackPairing h b B := by
  obtain ⟨h1, h2, h3⟩ := pullbackPairing_spec_right h b B
  exact (pairingRight_unique (even_form_of_odd_eq_bot h B) _ h1 h2 h3).symm

/-- In the even case the right pairing is the module's `symmetricPairing b B` read through `e`. -/
theorem pairingRight_apply_even (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (u v : SuperSymmetricAlgebra 𝓛) :
    pairingRight B (even_form_of_odd_eq_bot h B) u v = LieAlgebra.symmetricPairing b B
      (superSymEquivMvPolynomial h b u) (superSymEquivMvPolynomial h b v) := by
  rw [pairingRight_eq_pullbackPairing h b B, pullbackPairing_apply]

/-- The even case of the right pairing, proved outright: every form with the three right-hand
properties is `symmetricPairing b B` read through `e`, first slot to first slot. -/
theorem evenPairingRightStatement_holds (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) : evenPairingRightStatement 𝓛 b B := fun h =>
  ⟨superSymEquivMvPolynomial h b, superSymEquivMvPolynomial_ι h b, fun P h1 h2 h3 u v => by
    rw [pairingRight_unique (even_form_of_odd_eq_bot h B) P h1 h2 h3,
      pairingRight_apply_even h b B]⟩

/-- Slot order over the right pairing: on two generators it is `B x y`, first slot to first. -/
theorem pairingRight_ι_ι_even (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (x y : L) :
    pairingRight B (even_form_of_odd_eq_bot h B) (superSymι 𝓛 x) (superSymι 𝓛 y) = B x y := by
  rw [pairingRight_eq_pullbackPairing h b B, pullbackPairing_ι_ι]

/-- Slot order over the right pairing, the module's row: the right pairing of `ι bⱼ` with
`ι bᵢ` is `symmetricPairing b B (X j) (X i) = B(bⱼ, bᵢ)`. -/
theorem pairingRight_basis_basis_even (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (i j : ι) :
    pairingRight B (even_form_of_odd_eq_bot h B) (superSymι 𝓛 (b j)) (superSymι 𝓛 (b i)) =
      LieAlgebra.symmetricPairing b B (X j) (X i) := by
  rw [pairingRight_ι_ι_even h b B, symmetricPairing_X_X h b B]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

