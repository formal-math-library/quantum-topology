import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Sanity
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for normalised integrals, Frobenius–Schur indicators and invariant forms

* For a group algebra the normalised integral is the average of the group elements, the
  indicator is `|G|⁻¹ ∑ χ (g ^ m)` and a form is invariant exactly when the group preserves it.
* For the functions on a finite group the normalised integral is the indicator function of `1`
  and the character at `x` has indicator `1` or `0` as `x ^ m = 1` or not.
* The two-dimensional representation of the quaternion group has second indicator `-1` and an
  alternating invariant form; the sign of `±1` has indicators `1`, `0`; a character of order
  three has second indicator `0`.
* On Sweedler's Hopf algebra, which has no normalised integral, invariance tells the order of
  the factors of the coproduct and is decided for the forms on the two-dimensional module.
-/

namespace Hopf.FrobeniusSchurSanity

open Coalgebra TensorProduct

/-- The trace of multiplication by `c` on the ground field is `c`. -/
theorem trace_mul_self {k : Type*} [Field k] (c : k) :
    LinearMap.trace k k (LinearMap.mul k k c) = c := by
  have h : LinearMap.mul k k c = c • LinearMap.id := LinearMap.ext fun x => rfl
  rw [h, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- A bilinear form after the action of two endomorphisms on a tensor. -/
theorem lift_end_tmul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (β : V →ₗ[R] V →ₗ[R] R) (f g : Module.End R V) (v w : V) :
    TensorProduct.lift β
        (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := V) (f ⊗ₜ g)
          (v ⊗ₜ w)) = β (f v) (g w) := by
  simp [Module.endTensorEndAlgHom_apply]

section Integral

variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- The three defining laws of the normalised integral. -/
theorem normalizedIntegral_laws :
    (∀ h : H, h * normalizedIntegral k H = counit (R := k) h • normalizedIntegral k H) ∧
      (∀ h : H, normalizedIntegral k H * h = counit (R := k) h • normalizedIntegral k H) ∧
        counit (R := k) (normalizedIntegral k H) = 1 :=
  ⟨isLeftIntegral_normalizedIntegral k H, isRightIntegral_normalizedIntegral k H,
    counit_normalizedIntegral k H⟩

/-- The normalised integral is idempotent. -/
theorem normalizedIntegral_mul_self :
    normalizedIntegral k H * normalizedIntegral k H = normalizedIntegral k H := by
  rw [isLeftIntegral_normalizedIntegral k H, counit_normalizedIntegral, one_smul]

/-- The normalised integral is the only left integral with counit `1`. -/
theorem existsUnique_normalized_leftIntegral :
    ∃! Λ : H, IsLeftIntegral k Λ ∧ counit (R := k) Λ = 1 :=
  ⟨normalizedIntegral k H,
    ⟨isLeftIntegral_normalizedIntegral k H, counit_normalizedIntegral k H⟩,
    fun _ h => eq_normalizedIntegral h.1 h.2⟩

/-- A left integral of counit `1` is the normalised integral, and conversely. -/
theorem eq_normalizedIntegral_iff_left (Λ : H) :
    Λ = normalizedIntegral k H ↔ IsLeftIntegral k Λ ∧ counit (R := k) Λ = 1 :=
  ⟨fun h => h ▸ ⟨isLeftIntegral_normalizedIntegral k H, counit_normalizedIntegral k H⟩,
    fun h => eq_normalizedIntegral h.1 h.2⟩

/-- A right integral of counit `1` is the normalised integral, and conversely. -/
theorem eq_normalizedIntegral_iff_right (Λ : H) :
    Λ = normalizedIntegral k H ↔ IsRightIntegral k Λ ∧ counit (R := k) Λ = 1 :=
  ⟨fun h => h ▸ ⟨isRightIntegral_normalizedIntegral k H, counit_normalizedIntegral k H⟩,
    fun h => eq_normalizedIntegral_of_right h.1 h.2⟩

/-- The normalised integral of the ground field is `1`. -/
theorem normalizedIntegral_field : normalizedIntegral k k = 1 :=
  (eq_normalizedIntegral (fun x => by simp) (by simp)).symm

/-- Sweedler's Hopf algebra over a field in which `2 ≠ 0` has no left integral of counit `1`. -/
theorem sweedler_no_normalized_integral {K : Type*} [Field K] :
    ¬ ∃ Λ : Sweedler K, IsLeftIntegral K Λ ∧ counit (R := K) Λ = 1 := by
  rintro ⟨Λ, hΛ, h1⟩
  have h := hΛ Sweedler.x
  have hx := congrArg Sweedler.coeffX h
  have hgx := congrArg Sweedler.coeffGX h
  simp at hx hgx
  rw [Sweedler.counit_apply, hx, hgx] at h1
  simp at h1

end Integral

section GroupAlgebra

open MonoidAlgebra

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [NeZero (Nat.card G : k)]
  [AddCommGroup V] [Module k V]

/-- The normalised integral of a group algebra is the average of the group elements. -/
theorem normalizedIntegral_group :
    normalizedIntegral k (MonoidAlgebra k G) =
      (Nat.card G : k)⁻¹ • ∑ g : G, single g (1 : k) := by
  refine (eq_normalizedIntegral (fun x => ?_) ?_).symm
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, add_smul, ha, hb]
    | single g c =>
      rw [mul_smul_comm, counit_single, CommSemiring.counit_apply, smul_comm c, Finset.mul_sum]
      congr 1
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft g) (fun h => c • single h (1 : k))]
      exact Finset.sum_congr rfl fun h _ => by simp [single_mul_single, smul_single]
  · simp [Nat.card_eq_fintype_card,
      (Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne (Nat.card G : k) :
        (Fintype.card G : k) ≠ 0)]

/-- For a group the indicator is the classical `|G|⁻¹ ∑ χ (g ^ m)`. -/
theorem indicator_group (m : ℕ) (ρ : Representation k G V) :
    frobeniusSchurIndicator m ρ.asAlgebraHom =
      (Nat.card G : k)⁻¹ * ∑ g : G, LinearMap.trace k V (ρ (g ^ m)) := by
  simp [frobeniusSchurIndicator, normalizedIntegral_group, SweedlerPowerSanity.sweedlerPower_single,
    Representation.asAlgebraHom_single, map_sum]

/-- For the regular representation of a group the `m`-th indicator counts the elements `g` with
`g ^ m = 1`. -/
theorem indicator_regular_group [DecidableEq G] (m : ℕ) :
    frobeniusSchurIndicator m (Algebra.lmul k (MonoidAlgebra k G)) =
      ((Finset.univ.filter fun g : G => g ^ m = 1).card : k) := by
  have tr : ∀ g : G, LinearMap.trace k (MonoidAlgebra k G)
      (Algebra.lmul k (MonoidAlgebra k G) (single g 1)) =
        if g = 1 then (Fintype.card G : k) else 0 := by
    intro g
    rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
    have hrepr : ∀ x : G, (MonoidAlgebra.basis G k).repr (single x (1 : k)) =
        Finsupp.single x 1 := fun x => by rw [← MonoidAlgebra.basis_apply, Module.Basis.repr_self]
    by_cases hg : g = 1
    · subst hg
      simp [LinearMap.toMatrix_apply, ← MonoidAlgebra.one_def, hrepr]
    · simp [LinearMap.toMatrix_apply, single_mul_single, hrepr, hg]
  rw [frobeniusSchurIndicator, normalizedIntegral_group]
  simp only [map_smul, map_sum, SweedlerPowerSanity.sweedlerPower_single, smul_eq_mul, tr]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have : (Fintype.card G : k) ≠ 0 := Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne (Nat.card G : k)
  field_simp

end GroupAlgebra

section Indicator

variable {k H V W : Type*} [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The second indicator is `∑ χ (Λ₁ Λ₂)`. -/
theorem indicator_two_eq_sum (ρ : H →ₐ[k] Module.End k V) :
    frobeniusSchurIndicator 2 ρ =
      ∑ i ∈ (ℛ k (normalizedIntegral k H)).index,
        LinearMap.trace k V (ρ ((ℛ k (normalizedIntegral k H)).left i *
          (ℛ k (normalizedIntegral k H)).right i)) := by
  simp [frobeniusSchurIndicator, sweedlerPower, pow_two,
    (ℛ k (normalizedIntegral k H)).convMul_apply, map_sum, -map_mul]

/-- The first indicator is the character of the integral. -/
theorem indicator_one (ρ : H →ₐ[k] Module.End k V) :
    frobeniusSchurIndicator 1 ρ = LinearMap.trace k V (ρ (normalizedIntegral k H)) := by
  simp [frobeniusSchurIndicator, sweedlerPower]

/-- The indicator `ν_0` is the dimension. -/
theorem indicator_zero [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) :
    frobeniusSchurIndicator 0 ρ = (Module.finrank k V : k) := by
  simp [frobeniusSchurIndicator, sweedlerPower, counit_normalizedIntegral]

/-- Every indicator of the trivial representation is `1`. -/
theorem indicator_trivialRep (m : ℕ) :
    frobeniusSchurIndicator m (trivialRep k H) = 1 := by
  have key : ∀ (n : ℕ) (h : H),
      counit (R := k) (sweedlerPower k H n h) = counit (R := k) h := by
    intro n
    induction n with
    | zero => intro h; simp [sweedlerPower]
    | succ n ih =>
      intro h
      simp only [sweedlerPower, pow_succ] at ih ⊢
      rw [(ℛ k h).convMul_apply, map_sum]
      simp only [Bialgebra.counit_mul, ih, LinearMap.id_coe, id_eq]
      conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k h)]
      simp [map_sum]
  have := key m (normalizedIntegral k H)
  rw [counit_normalizedIntegral] at this
  simp [frobeniusSchurIndicator, trivialRep, this, trace_mul_self]

/-- The indicators of a direct sum add. -/
theorem indicator_prod [FiniteDimensional k V] [FiniteDimensional k W] (m : ℕ)
    (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    frobeniusSchurIndicator m ((LinearMap.prodMapAlgHom k V W).comp (ρ.prod σ)) =
      frobeniusSchurIndicator m ρ + frobeniusSchurIndicator m σ := by
  exact LinearMap.trace_prodMap' (R := k) _ _

/-- Isomorphic representations have the same indicators. -/
theorem indicator_iso (m : ℕ) (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (e : V ≃ₗ[k] W) (he : IsRepHom ρ σ e.toLinearMap) :
    frobeniusSchurIndicator m ρ = frobeniusSchurIndicator m σ := by
  have h : ∀ a, σ a = e.conj (ρ a) := fun a => LinearMap.ext fun w => by
    have := LinearMap.congr_fun (he a) (e.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at this
    rw [LinearEquiv.conj_apply_apply, this]
  rw [frobeniusSchurIndicator, frobeniusSchurIndicator, h, LinearMap.trace_conj']

end Indicator

section Functions

attribute [local instance] Hadic.FunctionMonoid.bialgebra

variable {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- The normalised integral of the functions on a finite group is the indicator function of
`1`. -/
theorem normalizedIntegral_function :
    normalizedIntegral k (G → k) = Pi.single 1 1 := by
  refine (eq_normalizedIntegral (fun f => ?_) ?_).symm
  · funext x
    change f x * Pi.single (M := fun _ : G => k) 1 1 x =
      f 1 * Pi.single (M := fun _ : G => k) 1 1 x
    by_cases hx : x = 1 <;> simp [hx]
  · change Pi.single (M := fun _ : G => k) 1 1 1 = 1
    simp

/-- A non-cocommutative family: the character at `x` of the functions on a group has `m`-th
indicator `1` if `x ^ m = 1` and `0` otherwise. -/
theorem indicator_function (m : ℕ) (x : G) :
    frobeniusSchurIndicator m ((Algebra.lmul k k).comp (Pi.evalAlgHom k (fun _ : G => k) x)) =
      if x ^ m = 1 then 1 else 0 := by
  have h := SweedlerPowerSanity.sweedlerPower_function m (Pi.single 1 1 : G → k) x
  rw [← normalizedIntegral_function] at h
  simp only [frobeniusSchurIndicator, AlgHom.comp_apply, Pi.evalAlgHom_apply, h]
  rw [normalizedIntegral_function, Pi.single_apply]
  split <;> simp [trace_mul_self]

end Functions

section Values

open QuaternionGroup

/-- The matrices of the two-dimensional representation of the quaternion group. -/
def quaternionMatrix : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .a i => ![!![1, 0; 0, 1], !![Complex.I, 0; 0, -Complex.I], !![-1, 0; 0, -1],
      !![-Complex.I, 0; 0, Complex.I]] i
  | .xa i => ![!![0, -1; 1, 0], !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0],
      !![0, -Complex.I; -Complex.I, 0]] i

/-- The two-dimensional representation of the quaternion group. -/
noncomputable def quaternionRep : Representation ℂ (QuaternionGroup 2) (Fin 2 → ℂ) where
  toFun q := Matrix.toLinAlgEquiv' (quaternionMatrix q)
  map_one' := by
    rw [← map_one Matrix.toLinAlgEquiv']
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' p q := by
    rw [← map_mul]
    congr 1
    rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [quaternionMatrix] <;> rfl

/-- Value: the two-dimensional representation of the quaternion group has second indicator
`-1`. -/
theorem indicator_quaternion [NeZero (Nat.card (QuaternionGroup 2) : ℂ)] :
    frobeniusSchurIndicator 2 quaternionRep.asAlgebraHom = -1 := by
  rw [indicator_group]
  have hu : (Finset.univ : Finset (QuaternionGroup 2)) =
      {a 0, a 1, a 2, a 3, xa 0, xa 1, xa 2, xa 3} := by decide
  rw [hu, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hsq : ∀ q : QuaternionGroup 2, LinearMap.trace ℂ (Fin 2 → ℂ) (quaternionRep (q ^ 2)) =
      Matrix.trace (quaternionMatrix (q * q)) := fun q => by
    rw [pow_two]
    exact (Matrix.trace_toLin'_eq _)
  simp only [hsq]
  have hm : ∀ i : ZMod (2 * 2), a i * a i = a (i + i) ∧ xa i * xa i = a 2 := fun i =>
    ⟨a_mul_a i i, by rw [xa_mul_xa]; simp⟩
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [(hm _).1, (hm _).2, show (1 : ZMod (2 * 2)) + 1 = 2 from rfl,
    show (2 : ZMod (2 * 2)) + 2 = 0 from rfl, show (3 : ZMod (2 * 2)) + 3 = 2 from rfl,
    show (0 : ZMod (2 * 2)) + 0 = 0 from rfl]
  simp [quaternionMatrix, Matrix.trace_fin_two]
  norm_num

/-- Value: a non-trivial character of order two has second indicator `1` and third `0`. -/
theorem indicator_sign [NeZero (Nat.card (Multiplicative (ZMod 2)) : ℂ)]
    (χ : Multiplicative (ZMod 2) →* ℂ)
    (hχ : χ (Multiplicative.ofAdd 1) = -1) :
    frobeniusSchurIndicator 2 (Representation.asAlgebraHom ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ)) = 1 ∧
      frobeniusSchurIndicator 3 (Representation.asAlgebraHom ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ)) = 0 := by
  rw [indicator_group, indicator_group]
  have h : ∀ z, LinearMap.trace ℂ ℂ ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ z) = χ z := fun z => trace_mul_self _
  simp only [h]
  simp only [map_pow, ← Multiplicative.ofAdd.sum_comp,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp [hχ]
  norm_num

/-- Value: a non-trivial character of order three has second indicator `0` and third `1`. -/
theorem indicator_cubic [NeZero (Nat.card (Multiplicative (ZMod 3)) : ℂ)]
    (χ : Multiplicative (ZMod 3) →* ℂ) {ω : ℂ}
    (hω : 1 + ω + ω ^ 2 = 0) (h1 : χ (Multiplicative.ofAdd 1) = ω) :
    frobeniusSchurIndicator 2 (Representation.asAlgebraHom ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ)) = 0 ∧
      frobeniusSchurIndicator 3 (Representation.asAlgebraHom ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ)) = 1 := by
  have h2 : χ (Multiplicative.ofAdd 2) = ω ^ 2 := by
    rw [← h1, ← map_pow]
    rfl
  rw [indicator_group, indicator_group]
  have h : ∀ z, LinearMap.trace ℂ ℂ ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ z) = χ z := fun z => trace_mul_self _
  simp only [h]
  simp only [map_pow, ← Multiplicative.ofAdd.sum_comp,
    show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [h1, h2]
  constructor
  · linear_combination (ω ^ 2 - ω + 1) * hω
  · linear_combination (1 / 3 : ℂ) * ((ω ^ 4 - ω ^ 3 + 2 * ω - 2) * hω)

/-- The hypotheses on the order of the three groups hold. -/
theorem neZero_card_examples :
    NeZero (Nat.card (QuaternionGroup 2) : ℂ) ∧
      NeZero (Nat.card (Multiplicative (ZMod 2)) : ℂ) ∧
        NeZero (Nat.card (Multiplicative (ZMod 3)) : ℂ) :=
  ⟨⟨by simp⟩, ⟨by simp⟩, ⟨by simp⟩⟩

end Values

section InvariantForm

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

/-- Invariance in Sweedler notation: `∑ β (h₁ v) (h₂ w) = ε h * β v w`. -/
theorem isInvariantForm_iff_sum (ρ : A →ₐ[R] Module.End R V) (β : V →ₗ[R] V →ₗ[R] R) :
    IsInvariantForm ρ β ↔ ∀ (h : A) (v w : V),
      ∑ i ∈ (ℛ R h).index, β (ρ ((ℛ R h).left i) v) (ρ ((ℛ R h).right i) w) =
        counit (R := R) h * β v w := by
  refine forall_congr' fun h => forall_congr' fun v => forall_congr' fun w => ?_
  simp [tensorRep, ← (ℛ R h).eq, map_sum, LinearMap.sum_apply, lift_end_tmul]

/-- Invariance says that `v ⊗ w ↦ β v w` is a homomorphism to the trivial representation. -/
theorem isInvariantForm_iff_isRepHom (ρ : A →ₐ[R] Module.End R V) (β : V →ₗ[R] V →ₗ[R] R) :
    IsInvariantForm ρ β ↔ IsRepHom (tensorRep ρ ρ) (trivialRep R A) (TensorProduct.lift β) := by
  constructor
  · intro hβ h
    apply TensorProduct.ext'
    intro v w
    simpa [trivialRep] using hβ h v w
  · intro hβ h v w
    simpa [trivialRep] using LinearMap.congr_fun (hβ h) (v ⊗ₜ w)

/-- The zero form is invariant. -/
theorem isInvariantForm_zero (ρ : A →ₐ[R] Module.End R V) : IsInvariantForm ρ 0 := by
  intro h v w
  have : TensorProduct.lift (0 : V →ₗ[R] V →ₗ[R] R) = 0 := TensorProduct.ext' fun _ _ => rfl
  simp [this]

/-- A primitive element acts on an invariant form as a derivation acts. -/
theorem isInvariantForm_primitive {ρ : A →ₐ[R] Module.End R V} {β : V →ₗ[R] V →ₗ[R] R}
    (hβ : IsInvariantForm ρ β) {x : A} (hc : comul (R := R) x = x ⊗ₜ 1 + 1 ⊗ₜ x)
    (he : counit (R := R) x = 0) (v w : V) : β (ρ x v) w + β v (ρ x w) = 0 := by
  have := hβ x v w
  simpa [tensorRep, hc, he, lift_end_tmul] using this

end InvariantForm

section InvariantGroup

open MonoidAlgebra

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- For a monoid algebra, invariance says that the monoid preserves the form. -/
theorem isInvariantForm_monoid_iff (ρ : Representation k G V) (β : V →ₗ[k] V →ₗ[k] k) :
    IsInvariantForm ρ.asAlgebraHom β ↔ ∀ (g : G) (v w : V), β (ρ g v) (ρ g w) = β v w := by
  constructor
  · intro hβ g v w
    have := hβ (single g 1) v w
    simpa [tensorRep, lift_end_tmul] using this
  · intro hβ h v w
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_mul]
    | single g c => simp [tensorRep, lift_end_tmul, hβ g]

/-- A failing example: multiplication is no invariant form on a character of order three. -/
theorem not_isInvariantForm_cubic (χ : Multiplicative (ZMod 3) →* ℂ) {ω : ℂ}
    (hω : 1 + ω + ω ^ 2 = 0) (h1 : χ (Multiplicative.ofAdd 1) = ω) :
    ¬ IsInvariantForm (Representation.asAlgebraHom ((Algebra.lmul ℂ ℂ).toMonoidHom.comp χ)) (LinearMap.mul ℂ ℂ) := by
  rw [isInvariantForm_monoid_iff]
  intro h
  have h := h (Multiplicative.ofAdd 1) 1 1
  simp [h1] at h
  have : ω = -2 := by linear_combination hω - h
  norm_num [this] at h

/-- The alternating form of the quaternion group's representation is invariant. -/
theorem isInvariantForm_quaternion (β : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (hβ : ∀ v w, β v w = v 0 * w 1 - v 1 * w 0) :
    IsInvariantForm quaternionRep.asAlgebraHom β := by
  rw [isInvariantForm_monoid_iff]
  intro g v w
  rw [hβ, hβ]
  rcases g with i | i <;> fin_cases i <;>
    simp [quaternionRep, quaternionMatrix, Matrix.toLinAlgEquiv'_apply,
      Matrix.vecHead, Matrix.vecTail] <;>
    first
      | ring1
      | linear_combination (v 1 * w 0 - v 0 * w 1) * Complex.I_sq

end InvariantGroup

section InvariantHopf

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- On the regular representation of a Hopf algebra every form `a ⊗ b ↦ φ (S a * b)` is
invariant, as `∑ S h₁ h₂ = ε h`; with the factors of the coproduct exchanged this fails. -/
theorem isInvariantForm_regular (φ : A →ₗ[R] R) :
    IsInvariantForm (Algebra.lmul R A)
      (((LinearMap.mul R A).comp (HopfAlgebra.antipode R)).compr₂ φ) := by
  intro h a b
  have e := congrArg (fun z => φ (HopfAlgebra.antipode R a * z * b))
    (HopfAlgebra.sum_antipode_mul_eq_smul (R := R) (ℛ R h))
  simp only [tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  rw [← (ℛ R h).eq]
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul] at e
  simp [HopfAlgebra.antipode_mul_antidistrib, map_sum, LinearMap.sum_apply, mul_assoc,
    lift_end_tmul] at e ⊢
  exact e

/-- On the two-dimensional representation of Sweedler's algebra the invariant forms are the
multiples of `(v, w) ↦ v₁ w₁` in the coordinate fixed up to sign by `g` and not killed by `x`. -/
theorem isInvariantForm_sweedler {k : Type*} [Field k] [NeZero (2 : k)]
    (β : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] k)
    (hβ : IsInvariantForm Sweedler.rep β) :
    β ![1, 0] ![1, 0] = 0 ∧ β ![1, 0] ![0, 1] = 0 ∧ β ![0, 1] ![1, 0] = 0 := by
  have hx := fun v w => hβ Sweedler.x v w
  have hg := fun v w => hβ Sweedler.g v w
  have a := hx ![0, 1] ![1, 0]
  have b := hg ![1, 0] ![0, 1]
  have c := hg ![0, 1] ![1, 0]
  have x1 : Sweedler.rep Sweedler.x (![1, 0] : Fin 2 → k) = 0 := by
    rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
    ext i
    fin_cases i <;> simp
  have x2 : Sweedler.rep Sweedler.x (![0, 1] : Fin 2 → k) = ![1, 0] := by
    rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
    ext i
    fin_cases i <;> simp
  have g1 : Sweedler.rep Sweedler.g (![1, 0] : Fin 2 → k) = ![1, 0] := by
    rw [Sweedler.rep_apply, Sweedler.repMatrix_g]
    ext i
    fin_cases i <;> simp
  have g2 : Sweedler.rep Sweedler.g (![0, 1] : Fin 2 → k) = -![0, 1] := by
    rw [Sweedler.rep_apply, Sweedler.repMatrix_g]
    ext i
    fin_cases i <;> simp
  simp [tensorRep, lift_end_tmul, x1, x2, g1, g2, -Matrix.neg_cons] at a b c
  have two : (2 : k) ≠ 0 := NeZero.ne _
  refine ⟨a, ?_, ?_⟩
  · exact (mul_eq_zero.mp (show (2 : k) * β ![1, 0] ![0, 1] = 0 by linear_combination -b)).resolve_left two
  · exact (mul_eq_zero.mp (show (2 : k) * β ![0, 1] ![1, 0] = 0 by linear_combination -c)).resolve_left two

end InvariantHopf

end Hopf.FrobeniusSchurSanity
