/-
Drinfeld polynomials of simple Yangian modules at every non-zero parameter.
-/
import Canon.QuantumGroup.Yangian.Proofs
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Drinfeld polynomials at every non-zero parameter

For `ħ ≠ 0` the map `x^±_{i,r} ↦ ħ ^ (-r) x^±_{i,r}`, `ξ_{i,r} ↦ ħ ^ (-r) ξ_{i,r}` carries the
Yangian with parameter `1` onto the Yangian with parameter `ħ`.  Simple modules thus stay simple,
and Drinfeld polynomials have their roots multiplied by `ħ`.

## Main results

* `QuantumGroup.Yangian.exists_hasDrinfeldPolynomials`: in finite type a finite-dimensional
  simple module of the Yangian with parameter `ħ ≠ 0` has Drinfeld polynomials.
-/

noncomputable section

universe u

namespace QuantumGroup.Yangian

variable {I : Type} (C : CartanDatum I) {ħ : ℂ}

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The index of a generator. -/
def genIndex : Gen I → ℕ
  | .x _ _ r => r
  | .xi _ r => r

/-- Composing a map of the free algebra with the rescaling of the generators. -/
def rescaleHom (ħ : ℂ) (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A) : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A :=
  FreeAlgebra.lift ℂ fun g => (ħ⁻¹ ^ genIndex g) • f (free g)

/-- If `f` respects the relations with parameter `ħ`, its rescaling respects those with `1`. -/
theorem rescaleHom_rel (hħ : ħ ≠ 0) (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A)
    (hf : ∀ a b, Rel C ħ a b → f a = f b) {a b : FreeAlgebra ℂ (Gen I)} (h : Rel C 1 a b) :
    rescaleHom ħ f a = rescaleHom ħ f b := by
  cases h with
  | xi_xi i j r s =>
    have := hf _ _ (Rel.xi_xi (C := C) (ħ := ħ) i j r s)
    simp only [Ring.lie_def, map_sub, map_mul, map_zero] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
      genIndex, smul_mul_smul_comm, mul_comm (ħ⁻¹ ^ s), ← smul_sub, this, smul_zero]
  | xi_zero_x ε i j s =>
    have := hf _ _ (Rel.xi_zero_x (C := C) (ħ := ħ) ε i j s)
    simp only [Ring.lie_def, map_sub, map_mul, map_smul] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      genIndex, smul_mul_smul_comm, pow_zero, one_mul, mul_one, ← smul_sub, this]
    rw [smul_comm]
  | xi_x ε i j r s =>
    have := hf _ _ (Rel.xi_x (C := C) (ħ := ħ) ε i j r s)
    simp only [Ring.lie_def, map_sub, map_add, map_mul, map_smul] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_add, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, genIndex, smul_mul_smul_comm, ← pow_add]
    rw [add_comm s (r + 1), add_comm s r, add_comm (s + 1) r,
      show r + 1 + s = r + s + 1 by omega, show r + (s + 1) = r + s + 1 by omega, ← smul_sub,
      ← smul_sub, ← smul_sub, ← smul_add, this, smul_smul, smul_smul, pow_succ]
    congr 1
    field_simp
  | x_x ε i j r s =>
    have := hf _ _ (Rel.x_x (C := C) (ħ := ħ) ε i j r s)
    simp only [Ring.lie_def, map_sub, map_add, map_mul, map_smul] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_add, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, genIndex, smul_mul_smul_comm, ← pow_add]
    rw [add_comm s (r + 1), add_comm s r, add_comm (s + 1) r,
      show r + 1 + s = r + s + 1 by omega, show r + (s + 1) = r + s + 1 by omega, ← smul_sub,
      ← smul_sub, ← smul_sub, ← smul_add, this, smul_smul, smul_smul, pow_succ]
    congr 1
    field_simp
  | xPlus_xMinus i r s =>
    have := hf _ _ (Rel.xPlus_xMinus (C := C) (ħ := ħ) i r s)
    simp only [Ring.lie_def, map_sub, map_mul] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_mul, FreeAlgebra.lift_ι_apply, genIndex,
      smul_mul_smul_comm, ← pow_add, add_comm s r, ← smul_sub, this]
  | xPlus_xMinus_of_ne i j hij r s =>
    have := hf _ _ (Rel.xPlus_xMinus_of_ne (C := C) (ħ := ħ) i j hij r s)
    simp only [Ring.lie_def, map_sub, map_mul, map_zero] at this
    simp only [rescaleHom, Ring.lie_def, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
      genIndex, smul_mul_smul_comm, ← pow_add, add_comm s r, ← smul_sub, this, smul_zero]
  | serre ε i j hij rs s =>
    have := hf _ _ (Rel.serre (C := C) (ħ := ħ) ε i j hij rs s)
    have hfold : ∀ l : List ℕ,
        rescaleHom ħ f ((l.map fun a => free (.x ε i a)).foldr (fun a b => ⁅a, b⁆)
            (free (.x ε j s))) =
          (ħ⁻¹ ^ (l.sum + s)) • f ((l.map fun a => free (.x ε i a)).foldr (fun a b => ⁅a, b⁆)
            (free (.x ε j s))) := by
      intro l
      induction l with
      | nil => simp [rescaleHom, genIndex]
      | cons a l ih =>
        have ha : rescaleHom ħ f (free (.x ε i a)) = (ħ⁻¹ ^ a) • f (free (.x ε i a)) := by
          simp [rescaleHom, genIndex]
        rw [List.map_cons, List.foldr_cons, Ring.lie_def, map_sub, map_mul, map_mul, ih, ha,
          smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (ħ⁻¹ ^ (l.sum + s)), ← pow_add,
          ← smul_sub, map_sub, map_mul, map_mul, List.sum_cons,
          show a + (l.sum + s) = a + l.sum + s by omega]
    have hlist : ∀ π : Equiv.Perm (Fin (C.serreExp i j)),
        (List.ofFn fun k => free (Gen.x ε i (rs (π k)))) =
          (List.ofFn fun k => rs (π k)).map fun a => free (Gen.x ε i a) := fun π => by
      rw [List.map_ofFn]; rfl
    simp only [map_sum, map_zero, hlist] at this
    simp only [map_sum, map_zero, hlist, hfold, List.sum_ofFn, Equiv.sum_comp]
    rw [← Finset.smul_sum, this, smul_zero]

/-- The homomorphism from the Yangian at `1` to the Yangian at `ħ` that multiplies the generators
of index `r` by `ħ ^ (-r)`. -/
def unscale (hħ : ħ ≠ 0) : Yangian C 1 →ₐ[ℂ] Yangian C ħ :=
  RingQuot.liftAlgHom ℂ ⟨rescaleHom ħ (RingQuot.mkAlgHom ℂ (Rel C ħ)), fun _ _ h =>
    rescaleHom_rel C hħ _ (fun _ _ h => RingQuot.mkAlgHom_rel ℂ h) h⟩

theorem unscale_mk (hħ : ħ ≠ 0) (g : Gen I) :
    unscale C hħ (RingQuot.mkAlgHom ℂ (Rel C 1) (free g)) =
      (ħ⁻¹ ^ genIndex g) • RingQuot.mkAlgHom ℂ (Rel C ħ) (free g) := by
  simp [unscale, rescaleHom]

theorem unscale_x (hħ : ħ ≠ 0) (s : Bool) (i : I) (r : ℕ) :
    unscale C hħ (x C 1 s i r) = (ħ⁻¹ ^ r) • x C ħ s i r :=
  unscale_mk C hħ (.x s i r)

theorem unscale_xi (hħ : ħ ≠ 0) (i : I) (r : ℕ) :
    unscale C hħ (xi C 1 i r) = (ħ⁻¹ ^ r) • xi C ħ i r :=
  unscale_mk C hħ (.xi i r)

/-- Every element of the Yangian at `ħ` comes from one at `1`. -/
theorem unscale_surjective (hħ : ħ ≠ 0) : Function.Surjective (unscale C hħ) := by
  intro y
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel C ħ) y
  induction a using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap ℂ _ c, by simp⟩
  | grade1 g =>
    refine ⟨(ħ ^ genIndex g) • RingQuot.mkAlgHom ℂ (Rel C 1) (free g), ?_⟩
    rw [map_smul, unscale_mk, smul_smul, ← mul_pow, mul_inv_cancel₀ hħ, one_pow, one_smul]
  | mul a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' * b', by rw [map_mul, map_mul, ha, hb]⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩

/-- Multiplying the roots by `s` commutes with a translation, which is multiplied by `s` too. -/
theorem scaleRoots_comp_X_add_C (P : Polynomial ℂ) {s : ℂ} (hs : s ≠ 0) (d : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C d)).scaleRoots s =
      (P.scaleRoots s).comp (Polynomial.X + Polynomial.C (d * s)) := by
  have key : ∀ Q : Polynomial ℂ, Q.scaleRoots s =
      Polynomial.C (s ^ Q.natDegree) * Q.comp (Polynomial.C s⁻¹ * Polynomial.X) := by
    intro Q
    ext i
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    rcases le_or_gt i Q.natDegree with h | h
    · rw [inv_pow, pow_sub₀ s hs h]; ring
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h]
  have hd : (P.comp (Polynomial.X + Polynomial.C d)).natDegree = P.natDegree := by
    simp [Polynomial.natDegree_comp]
  rw [key, key, hd, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
    Polynomial.comp_assoc]
  congr 2
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp,
    mul_add, ← Polynomial.C_mul]
  congr 2
  field_simp

/-- The reverse of a polynomial with roots multiplied by `s` is the rescaling of the reverse. -/
theorem coe_reverse_scaleRoots (P : Polynomial ℂ) (s : ℂ) :
    ((P.scaleRoots s).reverse : PowerSeries ℂ) =
      PowerSeries.rescale s (P.reverse : PowerSeries ℂ) := by
  ext j
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_reverse, Polynomial.coeff_reverse, Polynomial.natDegree_scaleRoots,
    Polynomial.coeff_scaleRoots, mul_comm]
  rcases le_or_gt j P.natDegree with h | h
  · rw [Polynomial.revAt_le h, Nat.sub_sub_self h]
  · rw [Polynomial.revAt_eq_self_of_lt h, Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

/-- A polynomial of the eigenvalues `ħ ^ (-r) c_r` at parameter `1` gives, with its roots
multiplied by `ħ`, one of the eigenvalues `c_r` at parameter `ħ`. -/
theorem IsDrinfeldPolynomial.scaleRoots (hħ : ħ ≠ 0) {d : ℂ} {c : ℕ → ℂ} {P : Polynomial ℂ}
    (h : IsDrinfeldPolynomial 1 d (fun r => ħ⁻¹ ^ r * c r) P) :
    IsDrinfeldPolynomial ħ d c (P.scaleRoots ħ) := by
  refine ⟨(Polynomial.monic_scaleRoots_iff _).2 h.1, ?_⟩
  have h2 := congrArg (PowerSeries.rescale ħ) h.2
  rw [map_mul, ← coe_reverse_scaleRoots, ← coe_reverse_scaleRoots, mul_one,
    scaleRoots_comp_X_add_C P hħ] at h2
  refine Eq.trans ?_ h2
  congr 1
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · simp [pow_succ, hħ, mul_assoc, mul_left_comm]

/-- A simple module at `ħ` is simple at `1` after rescaling. -/
theorem isSimpleModule_unscale (hħ : ħ ≠ 0) (V : Type u) [AddCommGroup V] [Module (Yangian C ħ) V]
    [IsSimpleModule (Yangian C ħ) V] :
    letI : Module (Yangian C 1) V := Module.compHom V (unscale C hħ).toRingHom
    IsSimpleModule (Yangian C 1) V := by
  let : Module (Yangian C 1) V := Module.compHom V (unscale C hħ).toRingHom
  have := IsSimpleModule.nontrivial (Yangian C ħ) V
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun Q => ?_ }
  let Q' : Submodule (Yangian C ħ) V :=
    { Q.toAddSubmonoid with
      smul_mem' := fun y v hv => by
        obtain ⟨a, rfl⟩ := unscale_surjective C hħ y
        exact Q.smul_mem a hv }
  rcases eq_bot_or_eq_top Q' with h | h
  · exact Or.inl (SetLike.ext fun v => by
      simpa [Q'] using SetLike.ext_iff.1 h v)
  · exact Or.inr (SetLike.ext fun v => by
      simpa [Q'] using SetLike.ext_iff.1 h v)

/-- In finite type every finite-dimensional simple module of the Yangian with parameter `ħ ≠ 0`
has a highest weight vector with Drinfeld polynomials. -/
theorem exists_hasDrinfeldPolynomials [Fintype I] (hC : C.IsFiniteType) (hħ : ħ ≠ 0)
    (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] [IsSimpleModule (Yangian C ħ) V] :
    ∃ P : I → Polynomial ℂ, HasDrinfeldPolynomials C ħ V P := by
  classical
  let : Module (Yangian C 1) V := Module.compHom V (unscale C hħ).toRingHom
  have hact : ∀ (a : Yangian C 1) (v : V), a • v = unscale C hħ a • v := fun _ _ => rfl
  have : IsScalarTower ℂ (Yangian C 1) V :=
    ⟨fun t a v => by rw [hact, hact, map_smul, smul_assoc]⟩
  have : IsSimpleModule (Yangian C 1) V := isSimpleModule_unscale C hħ V
  obtain ⟨c, v, ⟨hv0, hx, hxi, -⟩, hP⟩ := exists_highest_weight_vector C hC V
  choose P hP _ using hP
  refine ⟨fun i => (P i).scaleRoots ħ, hħ, fun i r => ħ ^ r * c i r, v,
    ⟨hv0, fun i r => ?_, fun i r => ?_, IsSimpleModule.span_singleton_eq_top _ hv0⟩,
    fun i => IsDrinfeldPolynomial.scaleRoots hħ ?_⟩
  · have h := hx i r
    rw [hact, unscale_x, smul_assoc, smul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero r (inv_ne_zero hħ))
  · have h := hxi i r
    rw [hact, unscale_xi, smul_assoc] at h
    rw [← smul_smul, ← h, smul_smul, ← mul_pow, mul_inv_cancel₀ hħ, one_pow, one_smul]
  · simpa [← mul_assoc, ← mul_pow, hħ] using hP i

end QuantumGroup.Yangian

end
