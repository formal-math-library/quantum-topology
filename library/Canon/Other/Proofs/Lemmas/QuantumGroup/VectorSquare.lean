import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm

/-!
# The tensor square of a vector representation

The invariant vector and form of the square, and the test by which an operator that commutes with
the quantum group vanishes: it suffices that it kills the top vector, the singular vectors below
it and the invariant vector.

## Main definitions

* `Canon.LusztigSpecialisation.squareE`, `squareF`, `squareK`: the action on the square.
* `Canon.LusztigSpecialisation.IsCup`: the coefficients of the invariant vector.
* `Canon.LusztigSpecialisation.cupVector`, `capForm`: the invariant vector and form.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D V) in
/-- The action of `E i` on the square, through the comultiplication. -/
def squareE (i : I) : Module.End k (V ⊗[k] V) :=
  TensorProduct.map (genericAction D hζ V (QuantumGroup.E i))
      (genericAction D hζ V (QuantumGroup.K (single i 1))) +
    (genericAction D hζ V (QuantumGroup.E i)).lTensor V

variable (D V) in
/-- The action of `F i` on the square, through the comultiplication. -/
def squareF (i : I) : Module.End k (V ⊗[k] V) :=
  (genericAction D hζ V (QuantumGroup.F i)).rTensor V +
    TensorProduct.map (genericAction D hζ V (QuantumGroup.K (-single i 1)))
      (genericAction D hζ V (QuantumGroup.F i))

variable (D V) in
/-- The action of `K γ` on the square. -/
def squareK (γ : I →₀ ℤ) : Module.End k (V ⊗[k] V) :=
  TensorProduct.map (genericAction D hζ V (QuantumGroup.K (R := D.rootLattice) γ))
    (genericAction D hζ V (QuantumGroup.K γ))

lemma genericAction_K_injective (γ : I →₀ ℤ) :
    Function.Injective (genericAction D hζ V (QuantumGroup.K γ)) :=
  Function.LeftInverse.injective (g := genericAction D hζ V (QuantumGroup.K (-γ))) fun v => by
    rw [← Module.End.mul_apply, ← map_mul, QuantumGroup.K_neg_mul_K, map_one,
      Module.End.one_apply]

variable {m : ℕ} (e : Module.Basis (Fin (m + 2)) k V) (μ : Fin (m + 2) → I → ℤ)

/-- The component of a vector of the square with the basis vector `e x` in the first factor. -/
def slice (x : Fin (m + 2)) : V ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (e.coord x).rTensor V

omit [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
@[simp] lemma slice_tmul (x : Fin (m + 2)) (v w : V) : slice e x (v ⊗ₜ w) = e.repr v x • w := by
  simp [slice]

omit [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
lemma sum_tmul_slice (u : V ⊗[k] V) : ∑ x, e x ⊗ₜ slice e x u = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp only [slice_tmul, ← smul_tmul, ← sum_tmul, e.sum_repr]
  | add p q hp hq => simp only [map_add, tmul_add, Finset.sum_add_distrib, hp, hq]

/-- The height of a basis vector: the pairing of its weight with `2ρ`. -/
def height (D : CartanDatum I) (μ : Fin (m + 2) → I → ℤ) (x : Fin (m + 2)) : ℤ :=
  D.weightPairing (μ x) D.twoRho

variable (D) in
/-- The coefficients `c` give an invariant vector of the square with the pivot as their ratio. -/
structure IsCup (ε : kˣ) (c : Fin (m + 2) → k) : Prop where
  ne_zero : ∀ a, c a ≠ 0
  pivot : ∀ a, pivotalElement D ζ • e a = (ε : k) • (c a / c a.rev) • e a
  E_eq_zero : ∀ i, squareE D hζ V i (∑ a, c a • (e a ⊗ₜ[k] e a.rev)) = 0
  F_eq_zero : ∀ i, squareF D hζ V i (∑ a, c a • (e a ⊗ₜ[k] e a.rev)) = 0

variable {s q A ε : kˣ} {e μ}

/-- A vector basis has an invariant vector. -/
lemma IsVectorBasis.exists_isCup [Fintype I] (h : IsVectorBasis (D := D) (ζ := ζ) s q A ε e μ) :
    ∃ c, IsCup D hζ e ε c := by
  obtain ⟨c, hc, hp, hE, hF⟩ := h.cup
  refine ⟨c, hc, hp, fun i => ?_, fun i => ?_⟩
  · rw [← hE i, map_sum]
    simp [squareE, genericAction_E, genericAction_K]
  · rw [← hF i, map_sum]
    simp [squareF, genericAction_F, genericAction_K]

variable [Fintype I] (h : IsVectorBasis (D := D) (ζ := ζ) s q A ε e μ)

include h

lemma IsVectorBasis.isTypeOne : IsTypeOne D ζ V := by
  refine eq_top_iff.2 ?_
  rw [← e.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (h.mem a)

lemma IsVectorBasis.K_basis (γ : I →₀ ℤ) (a : Fin (m + 2)) :
    genericAction D hζ V (QuantumGroup.K γ) (e a) =
      ((ζ ^ D.weightPairing (μ a) γ : kˣ) : k) • e a :=
  genericAction_K_apply hζ (h.mem a) γ

include hζ in
lemma IsVectorBasis.pivot_basis (a : Fin (m + 2)) :
    pivotalElement D ζ • e a = ((ζ ^ height D μ a : kˣ) : k) • e a := by
  rw [pivotalElement, ← genericAction_K hζ, h.K_basis hζ]
  rfl

lemma IsVectorBasis.E_weight {i : I} {x b : Fin (m + 2)}
    (hx : e.repr (genericAction D hζ V (QuantumGroup.E i) (e b)) x ≠ 0) :
    μ x = μ b + D.weightLattice.rootHom (single i 1) := by
  have : FiniteDimensional k V := Module.Finite.of_basis e
  refine eq_of_repr_ne_zero hζ e h.mem (mem_weightSpace.1
    (genericAction_mem_weightSpace hζ h.isTypeOne (fun j => ?_) (h.mem b))).1 hx
  rw [QuantumGroup.K_mul_E, CartanDatum.weightLattice_rootHom_apply,
    QuantumGroup.rootLattice_exponent, QuantumGroup.rootLattice_exponent, D.form_comm]

lemma IsVectorBasis.F_weight {i : I} {x b : Fin (m + 2)}
    (hx : e.repr (genericAction D hζ V (QuantumGroup.F i) (e b)) x ≠ 0) :
    μ x = μ b - D.weightLattice.rootHom (single i 1) := by
  have : FiniteDimensional k V := Module.Finite.of_basis e
  rw [sub_eq_add_neg, ← map_neg]
  refine eq_of_repr_ne_zero hζ e h.mem (mem_weightSpace.1
    (genericAction_mem_weightSpace hζ h.isTypeOne (fun j => ?_) (h.mem b))).1 hx
  rw [QuantumGroup.K_mul_F, CartanDatum.weightLattice_rootHom_apply, map_neg, mul_neg,
    QuantumGroup.rootLattice_exponent, QuantumGroup.rootLattice_exponent, D.form_comm]

lemma IsVectorBasis.F_basis {i : I} {x b : Fin (m + 2)}
    (hx : μ x = μ b - D.weightLattice.rootHom (single i 1)) :
    genericAction D hζ V (QuantumGroup.F i) (e b) =
      e.repr (genericAction D hζ V (QuantumGroup.F i) (e b)) x • e x := by
  conv_lhs => rw [← e.sum_repr (genericAction D hζ V (QuantumGroup.F i) (e b))]
  refine Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)
  rw [smul_eq_zero]
  exact Or.inl (not_not.1 fun h0 => hy (h.injective ((h.F_weight hζ h0).trans hx.symm)))

include hζ in
lemma IsVectorBasis.weight_of_lowering {i : I} {a b : Fin (m + 2)} {t : k} (ht : t ≠ 0)
    (hF : ofForm D ζ (lusztigForm.dividedF D i 1) • e b = t • e a) :
    μ a = μ b - D.weightLattice.rootHom (single i 1) :=
  h.F_weight hζ (by rw [genericAction_F, hF]; simpa using ht)

include hζ in
/-- Every weight is the first one less a sum of simple roots. -/
lemma IsVectorBasis.exists_weight_eq (a : Fin (m + 2)) :
    ∃ n : I →₀ ℤ, 0 ≤ n ∧ μ a = μ 0 - D.weightLattice.rootHom n := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, le_rfl, by simp⟩
    · obtain ⟨i, b, hb, t, ht, hF⟩ := h.lowering a ha
      obtain ⟨n, hn, e'⟩ := ih b hb
      refine ⟨n + single i 1, add_nonneg hn (single_nonneg.2 zero_le_one), ?_⟩
      rw [h.weight_of_lowering hζ ht hF, e', map_add, sub_sub]

include hζ in
lemma IsVectorBasis.weight_ne_add_root (hD : D.IsFiniteType) (i : I) (a : Fin (m + 2)) :
    μ a ≠ μ 0 + D.weightLattice.rootHom (single i 1) := fun e' => by
  obtain ⟨n, hn, hn'⟩ := h.exists_weight_eq hζ a
  have h0 : n + single i 1 = 0 := hD.eq_zero_of_rootHom_eq_zero (by
    rw [map_add]
    rw [hn', sub_eq_add_neg, add_right_inj] at e'
    rw [← e', add_neg_cancel])
  have hi := DFunLike.congr_fun h0 i
  have hni : 0 ≤ n i := hn i
  simp at hi
  omega

omit h [Fintype I] in
/-- The height changes by `2 d_i` along the root `α_i`. -/
lemma height_add_root (hD : D.IsFiniteType) {i : I} {x b : Fin (m + 2)}
    (hx : μ x = μ b + D.weightLattice.rootHom (single i 1)) :
    height D μ x = height D μ b + 2 * (D.d i : ℤ) := by
  rw [height, height, hx, D.weightPairing_add_left, CartanDatum.weightPairing_rootHom,
    D.form_comm, D.form_single_one_left, hD.coroot_twoRho]
  ring

lemma height_rev (a : Fin (m + 2)) : height D μ a.rev = -height D μ a := by
  rw [height, height, h.weight_rev, show -μ a = (-1 : ℤ) • μ a by simp, D.weightPairing_smul]
  ring

omit h [Fintype I] in
lemma slice_squareK (hmem : ∀ a, e a ∈ weightSpace D ζ V (μ a)) (γ : I →₀ ℤ) (x : Fin (m + 2))
    (u : V ⊗[k] V) : slice e x (squareK D hζ V γ u) =
      ((ζ ^ D.weightPairing (μ x) γ : kˣ) : k) •
        genericAction D hζ V (QuantumGroup.K γ) (slice e x u) := by
  conv_lhs => rw [← sum_tmul_slice e u]
  simp only [map_sum, squareK, TensorProduct.map_tmul, slice_tmul,
    genericAction_K_apply hζ (hmem _)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype I] h in
lemma slice_squareE (i : I) (x : Fin (m + 2)) (u : V ⊗[k] V) :
    slice e x (squareE D hζ V i u) =
      ∑ b, e.repr (genericAction D hζ V (QuantumGroup.E i) (e b)) x •
          genericAction D hζ V (QuantumGroup.K (single i 1)) (slice e b u) +
        genericAction D hζ V (QuantumGroup.E i) (slice e x u) := by
  conv_lhs => rw [← sum_tmul_slice e u]
  simp only [map_sum, squareE, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.lTensor_tmul, map_add, slice_tmul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma IsVectorBasis.slice_squareF (i : I) (x : Fin (m + 2)) (u : V ⊗[k] V) :
    slice e x (squareF D hζ V i u) =
      ∑ b, e.repr (genericAction D hζ V (QuantumGroup.F i) (e b)) x • slice e b u +
        ((ζ ^ (-((D.d i : ℤ) * μ x i)) : kˣ) : k) •
          genericAction D hζ V (QuantumGroup.F i) (slice e x u) := by
  conv_lhs => rw [← sum_tmul_slice e u]
  simp only [map_sum, squareF, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.rTensor_tmul, map_add, slice_tmul, Finset.sum_add_distrib, h.K_basis hζ]
  congr 1
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

/-- A singular vector of the square is zero if its component at the top is. -/
lemma IsVectorBasis.eq_zero_of_singular {u : V ⊗[k] V} (hu : ∀ i, squareE D hζ V i u = 0)
    (h0 : slice e 0 u = 0) : u = 0 := by
  suffices hx : ∀ x, slice e x u = 0 by
    rw [← sum_tmul_slice e u]
    exact Finset.sum_eq_zero fun x _ => by rw [hx, tmul_zero]
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0
    · obtain ⟨i, b, hb, t, ht, hE⟩ := h.raising x hx
      have hw : μ b = μ x + D.weightLattice.rootHom (single i 1) :=
        h.E_weight hζ (by rw [genericAction_E, hE]; simpa using ht)
      have e' := slice_squareE (D := D) hζ (e := e) i b u
      rw [hu i, map_zero, ih b hb, map_zero, add_zero, Finset.sum_eq_single x (fun y _ hy => ?_)
        (by simp), genericAction_E, hE] at e'
      · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, eq_comm, smul_eq_zero] at e'
        exact genericAction_K_injective hζ _ ((e'.resolve_left ht).trans (map_zero _).symm)
      · rw [smul_eq_zero]
        refine Or.inl (not_not.1 fun hne => hy (h.injective ?_))
        exact add_right_cancel ((h.E_weight hζ hne).symm.trans hw)

/-- The component at the top of a singular vector is killed by `E i` where the top weight
vanishes. -/
lemma IsVectorBasis.E_slice_zero (hD : D.IsFiniteType) {u : V ⊗[k] V}
    (hu : ∀ i, squareE D hζ V i u = 0) {i : I} (hi : μ 0 i = 0) :
    genericAction D hζ V (QuantumGroup.E i) (slice e 0 u) = 0 := by
  have e' := slice_squareE (D := D) hζ (e := e) i 0 u
  rw [hu i, map_zero] at e'
  rw [eq_comm, Finset.sum_eq_zero (fun b _ => ?_), zero_add] at e'
  · exact e'
  rw [smul_eq_zero]
  refine Or.inl (not_not.1 fun hne => ?_)
  have hw := h.E_weight hζ hne
  have hb : b ≠ 0 := fun hb => h.weight_ne_add_root hζ hD i 0 (by rw [hb] at hw; exact hw)
  obtain ⟨j, c, -, t, ht, hF⟩ := h.lowering b hb
  have hwc := h.weight_of_lowering hζ ht hF
  obtain ⟨n, hn, hn'⟩ := h.exists_weight_eq hζ c
  have hroot : n + single j 1 = single i 1 := hD.rootHom_injective (by
    rw [map_add]
    rw [hwc, hn'] at hw
    linear_combination (norm := module) hw)
  have hji : j = i := by
    by_contra hji
    have hj := DFunLike.congr_fun hroot j
    have hnj : 0 ≤ n j := hn j
    simp [Ne.symm hji] at hj
    omega
  subst hji
  rw [add_eq_right] at hroot
  have hc : c = 0 := h.injective (by rw [hn', hroot, map_zero, sub_zero])
  subst hc
  have hEF := congrArg (fun x : GenericQuantumGroup D => genericAction D hζ V x (e (0 : Fin _)))
    (QuantumGroup.E_mul_F_self (R := D.rootLattice) (q := qVar) j)
  have hE0 : genericAction D hζ V (QuantumGroup.E j) (e (0 : Fin _)) = 0 := by
    rw [genericAction_E]; exact h.highest j
  have hrhs : genericAction D hζ V (QuantumGroup.Ki j - QuantumGroup.K (-D.rootLattice.root j))
      (e (0 : Fin _)) = 0 := by
    rw [map_sub, LinearMap.sub_apply, QuantumGroup.Ki_eq,
      show D.rootLattice.root j = single j 1 from rfl, h.K_basis hζ, h.K_basis hζ, map_neg,
      D.weightPairing_single, hi]
    simp
  rw [genericAction_smul, LinearMap.smul_apply, hrhs, smul_zero] at hEF
  rw [map_sub, LinearMap.sub_apply,
    map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at hEF
  rw [hE0] at hEF
  rw [map_zero (genericAction D hζ V (QuantumGroup.F j)), sub_zero,
    genericAction_F hζ j (e (0 : Fin _)), hF, map_smul, smul_eq_zero] at hEF
  exact hne (by rw [hEF.resolve_left ht]; simp)

/-- An equivariant map that kills the top component of the high weights kills all high weights. -/
lemma IsVectorBasis.eq_zero_of_top (hD : D.IsFiniteType) {P : Type*} [AddCommGroup P] [Module k P]
    (T : V ⊗[k] V →ₗ[k] P) (f : I → P →ₗ[k] P) (hT : ∀ i, T ∘ₗ squareF D hζ V i = f i ∘ₗ T)
    (Q : ℤ → Prop) (hQ : ∀ a b, a ≤ b → Q a → Q b)
    (h0 : ∀ y, Q (height D μ 0 + height D μ y) → T (e 0 ⊗ₜ e y) = 0) :
    ∀ x y, Q (height D μ x + height D μ y) → T (e x ⊗ₜ e y) = 0 := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro y hy
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0 y hy
    · obtain ⟨i, b, hb, t, ht, hF⟩ := h.lowering x hx
      have hwx := h.weight_of_lowering hζ ht hF
      have hh := height_add_root (μ := μ) hD (b := x) (x := b) (i := i)
        (by rw [hwx, sub_add_cancel])
      have e' := LinearMap.congr_fun (hT i) (e b ⊗ₜ e y)
      simp only [LinearMap.comp_apply, squareF, LinearMap.add_apply, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, map_add, h.K_basis hζ, ← smul_tmul', map_smul] at e'
      rw [ih b hb y (hQ _ _ (by omega) hy), map_zero, genericAction_F hζ i (e b), hF,
        ← smul_tmul', map_smul] at e'
      have h2 : T (e b ⊗ₜ genericAction D hζ V (QuantumGroup.F i) (e y)) = 0 := by
        rw [← e.sum_repr (genericAction D hζ V (QuantumGroup.F i) (e y)), tmul_sum, map_sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [tmul_smul, map_smul, smul_eq_zero, or_iff_not_imp_left]
        intro hne
        have hz := height_add_root (μ := μ) hD (x := y) (b := z) (i := i)
          (by rw [h.F_weight hζ hne, sub_add_cancel])
        exact ih b hb z (hQ _ _ (by omega) hy)
      rw [h2, smul_zero, add_zero, smul_eq_zero] at e'
      exact e'.resolve_left ht

variable {c : Fin (m + 2) → k} (hc : IsCup D hζ e ε c)

omit h in
/-- The invariant vector `∑ c_a e_a ⊗ e_rev a`. -/
def cupVector (e : Module.Basis (Fin (m + 2)) k V) (c : Fin (m + 2) → k) : V ⊗[k] V :=
  ∑ a, c a • (e a ⊗ₜ[k] e a.rev)

omit h in
/-- The invariant form, `e_x ⊗ e_rev x ↦ c_rev x ⁻¹`. -/
def capForm (e : Module.Basis (Fin (m + 2)) k V) (c : Fin (m + 2) → k) : V ⊗[k] V →ₗ[k] k :=
  (e.tensorProduct e).constr k fun p => if p.2 = p.1.rev then (c p.1.rev)⁻¹ else 0

omit h [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [CharZero k] [Fintype I] in
lemma capForm_tmul (x y : Fin (m + 2)) :
    capForm e c (e x ⊗ₜ e y) = if y = x.rev then (c x.rev)⁻¹ else 0 := by
  rw [← Module.Basis.tensorProduct_apply, capForm, Module.Basis.constr_basis]

omit h [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [CharZero k] [Fintype I] in
lemma slice_cupVector (x : Fin (m + 2)) : slice e x (cupVector e c) = c x • e x.rev := by
  rw [cupVector, map_sum, Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit h [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [CharZero k] [Fintype I] in
lemma capForm_tmul_right (x : Fin (m + 2)) (w : V) :
    capForm e c (e x ⊗ₜ w) = e.repr w x.rev * (c x.rev)⁻¹ := by
  conv_lhs => rw [← e.sum_repr w]
  simp only [tmul_sum, map_sum, tmul_smul, map_smul, capForm_tmul, smul_eq_mul]
  rw [Finset.sum_eq_single x.rev (fun b _ hb => by rw [if_neg hb, mul_zero]) (by simp)]
  simp

omit h [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [CharZero k] [Fintype I] in
lemma capForm_tmul_left (v : V) (y : Fin (m + 2)) :
    capForm e c (v ⊗ₜ e y) = e.repr v y.rev * (c y)⁻¹ := by
  conv_lhs => rw [← e.sum_repr v]
  simp only [sum_tmul, map_sum, ← smul_tmul', map_smul, capForm_tmul, smul_eq_mul]
  rw [Finset.sum_eq_single y.rev (fun b _ hb => ?_) (by simp)]
  · simp
  · rw [if_neg fun e' => hb (by rw [e', Fin.rev_rev]), mul_zero]

include hc

lemma IsCup.height_eq (a : Fin (m + 2)) :
    (ε : k) * (c a / c a.rev) = ((ζ ^ height D μ a : kˣ) : k) := by
  have e' := congrArg (fun v => e.repr v a) ((hc.pivot a).symm.trans (h.pivot_basis hζ a))
  simpa [mul_assoc] using e'

/-- The form `capForm` is invariant under the `F i`. -/
lemma IsCup.cap_squareF (hD : D.IsFiniteType) (i : I) :
    capForm e c ∘ₗ squareF D hζ V i = 0 := by
  refine (e.tensorProduct e).ext fun ⟨a, y⟩ => ?_
  rw [Module.Basis.tensorProduct_apply]
  simp only [LinearMap.comp_apply, squareF, LinearMap.add_apply, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, h.K_basis hζ, map_add, capForm_tmul_left, ← smul_tmul', map_smul,
    capForm_tmul_right, smul_eq_mul, LinearMap.zero_apply, map_neg, D.weightPairing_single,
    one_mul]
  set f := e.repr (genericAction D hζ V (QuantumGroup.F i) (e a)) y.rev with hf
  set g := e.repr (genericAction D hζ V (QuantumGroup.F i) (e y)) a.rev with hg
  have hcup : c a * f + ((ζ ^ (-((D.d i : ℤ) * μ y.rev i)) : kˣ) : k) * (c y.rev * g) = 0 := by
    have e' := congrArg (fun v => e.repr v a.rev) (h.slice_squareF hζ i y.rev (cupVector e c))
    rw [show squareF D hζ V i (cupVector e c) = 0 from hc.F_eq_zero i] at e'
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, slice_cupVector, map_smul, map_add,
      Finsupp.coe_add, Pi.add_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Fin.rev_rev] at e'
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Fin.rev_inj, Ne.symm hb])
      (by simp)] at e'
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at e'
    linear_combination -e'
  rcases eq_or_ne f 0 with hf0 | hf0
  · rw [hf0] at hcup ⊢
    rw [mul_zero, zero_add] at hcup
    have hg0 : g = 0 := ((mul_eq_zero.1 hcup).resolve_left (Units.ne_zero _) |> mul_eq_zero.1
      ).resolve_left (hc.ne_zero _)
    rw [hg0]
    ring
  · have hw := h.F_weight hζ hf0
    have hh := height_add_root (μ := μ) hD (x := a) (b := y.rev) (i := i)
      (by rw [hw, sub_add_cancel])
    have hμ : μ y.rev i = μ a i - 2 := by
      rw [hw, Pi.sub_apply, CartanDatum.weightLattice_rootHom_apply]
      simp [CartanDatum.rootLattice, D.a_self]
    have h1 := hc.height_eq hζ h y.rev
    have h2 := hc.height_eq hζ h a
    rw [Fin.rev_rev] at h1
    have hca := hc.ne_zero a
    have hcy := hc.ne_zero y
    have hcr := hc.ne_zero y.rev
    have hcar := hc.ne_zero a.rev
    have key : ((ζ ^ (-((D.d i : ℤ) * μ y.rev i)) : kˣ) : k) * ((ζ ^ height D μ y.rev : kˣ) : k) =
        ((ζ ^ (-((D.d i : ℤ) * μ a i)) : kˣ) : k) * ((ζ ^ height D μ a : kˣ) : k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, hμ, hh]
      congr 2
      ring
    rw [← h1, ← h2] at key
    have hε := Units.ne_zero ε
    generalize ((ζ ^ (-((D.d i : ℤ) * μ y.rev i)) : kˣ) : k) = Z at key hcup
    generalize ((ζ ^ (-((D.d i : ℤ) * μ a i)) : kˣ) : k) = Z' at key ⊢
    field_simp at key
    field_simp
    refine mul_left_cancel₀ hca ?_
    linear_combination c a.rev * hcup - g * key

/-- The form `capForm` is invariant under the `E i`. -/
lemma IsCup.cap_squareE (hD : D.IsFiniteType) (i : I) :
    capForm e c ∘ₗ squareE D hζ V i = 0 := by
  refine (e.tensorProduct e).ext fun ⟨a, y⟩ => ?_
  rw [Module.Basis.tensorProduct_apply]
  simp only [LinearMap.comp_apply, squareE, LinearMap.add_apply, LinearMap.lTensor_tmul,
    TensorProduct.map_tmul, h.K_basis hζ, map_add, tmul_smul, map_smul, capForm_tmul_left,
    capForm_tmul_right, smul_eq_mul, LinearMap.zero_apply, D.weightPairing_single, one_mul]
  set f := e.repr (genericAction D hζ V (QuantumGroup.E i) (e a)) y.rev with hf
  set g := e.repr (genericAction D hζ V (QuantumGroup.E i) (e y)) a.rev with hg
  have hcup : c a * f * ((ζ ^ (-((D.d i : ℤ) * μ a i)) : kˣ) : k) + c y.rev * g = 0 := by
    have e' := congrArg (fun v => e.repr v a.rev)
      (slice_squareE (D := D) hζ (e := e) i y.rev (cupVector e c))
    rw [show squareE D hζ V i (cupVector e c) = 0 from hc.E_eq_zero i] at e'
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, slice_cupVector, map_smul, map_add,
      Finsupp.coe_add, Pi.add_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Fin.rev_rev, h.K_basis hζ, D.weightPairing_single,
      one_mul] at e'
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Fin.rev_inj, Ne.symm hb]) (by simp)] at e'
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, h.weight_rev, Pi.neg_apply,
      mul_neg] at e'
    linear_combination -e'
  rcases eq_or_ne f 0 with hf0 | hf0
  · rw [hf0] at hcup ⊢
    rw [mul_zero, zero_mul, zero_add] at hcup
    rw [(mul_eq_zero.1 hcup).resolve_left (hc.ne_zero _)]
    ring
  · have hw := h.E_weight hζ hf0
    have hh := height_add_root (μ := μ) hD (x := y.rev) (b := a) (i := i) hw
    have hy : μ y i = -μ a i - 2 := by
      have h1 := congrFun hw i
      rw [h.weight_rev, Pi.neg_apply, Pi.add_apply,
        CartanDatum.weightLattice_rootHom_apply] at h1
      simp [CartanDatum.rootLattice, D.a_self] at h1
      omega
    have h1 := hc.height_eq hζ h y.rev
    have h2 := hc.height_eq hζ h a
    rw [Fin.rev_rev] at h1
    have hca := hc.ne_zero a
    have hcy := hc.ne_zero y
    have hcr := hc.ne_zero y.rev
    have hcar := hc.ne_zero a.rev
    have key : ((ζ ^ ((D.d i : ℤ) * μ y i) : kˣ) : k) * ((ζ ^ height D μ y.rev : kˣ) : k) =
        ((ζ ^ (-((D.d i : ℤ) * μ a i)) : kˣ) : k) * ((ζ ^ height D μ a : kˣ) : k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, hy, hh]
      congr 2
      ring
    rw [← h1, ← h2] at key
    have hε := Units.ne_zero ε
    generalize ((ζ ^ ((D.d i : ℤ) * μ y i) : kˣ) : k) = Z at key ⊢
    generalize ((ζ ^ (-((D.d i : ℤ) * μ a i)) : kˣ) : k) = Z' at key hcup
    field_simp at key
    field_simp
    refine mul_left_cancel₀ hcr ?_
    linear_combination f * key + c y * hcup

/-- An operator that commutes with the quantum group on the square vanishes if it kills the top
vector, the singular vectors below it and the invariant vector. -/
lemma IsCup.eq_zero_of_commute (hD : D.IsFiniteType) (T : Module.End k (V ⊗[k] V))
    (hTE : ∀ i, Commute T (squareE D hζ V i)) (hTF : ∀ i, Commute T (squareF D hζ V i))
    (hTK : ∀ γ, Commute T (squareK D hζ V γ)) (hdim : ∑ b, c b / c b.rev ≠ 0)
    (h0 : T (e 0 ⊗ₜ e 0) = 0)
    (h1 : ∀ a i, ∀ t : k, t ≠ 0 → a ≠ Fin.last (m + 1) →
      genericAction D hζ V (QuantumGroup.F i) (e 0) = t • e a →
        T (e 0 ⊗ₜ e a - ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) • (e a ⊗ₜ e 0)) = 0)
    (h2 : T (cupVector e c) = 0) : T = 0 := by
  classical
  have hF : ∀ i, T ∘ₗ squareF D hζ V i = squareF D hζ V i ∘ₗ T := fun i => (hTF i).eq
  have hFv : ∀ i u, T (squareF D hζ V i u) = squareF D hζ V i (T u) := fun i u =>
    LinearMap.congr_fun (hF i) u
  suffices hall : ∀ y, T (e 0 ⊗ₜ e y) = 0 from (e.tensorProduct e).ext fun ⟨x, y⟩ => by
    rw [Module.Basis.tensorProduct_apply]
    exact h.eq_zero_of_top hζ hD T _ hF (fun _ => True) (fun _ _ _ _ => trivial)
      (fun y _ => hall y) x y trivial
  -- descending induction on the height
  suffices hn : ∀ n : ℕ, ∀ a,
      (Finset.univ.filter fun b => height D μ a < height D μ b).card = n → T (e 0 ⊗ₜ e a) = 0 from
    fun y => hn _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    have higher : ∀ b, height D μ a < height D μ b → T (e 0 ⊗ₜ e b) = 0 := fun b hb =>
      ih _ (hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        omega, fun he => by simpa [hb] using congrArg (b ∈ ·) he⟩)) b rfl
    have above := h.eq_zero_of_top hζ hD T _ hF (fun z => height D μ 0 + height D μ a < z)
      (fun _ _ h1 h2 => lt_of_lt_of_le h2 h1) (fun y hy => higher y (by omega))
    -- the candidates for a top component of a singular vector
    have hlast : a = Fin.last (m + 1) → T (e 0 ⊗ₜ e a) = 0 := by
      rintro rfl
      have hψ : ∀ b, T (e b ⊗ₜ e b.rev) =
          (c b.rev)⁻¹ • c (Fin.last (m + 1)) • T (e 0 ⊗ₜ e (Fin.last (m + 1))) := by
        intro b
        induction b using WellFoundedLT.induction with
        | ind b ihb =>
          rcases eq_or_ne b 0 with rfl | hb
          · rw [Fin.rev_zero, smul_smul, inv_mul_cancel₀ (hc.ne_zero _), one_smul]
          · obtain ⟨i, b', hb', t, ht, hF'⟩ := h.lowering b hb
            have hw := h.weight_of_lowering hζ ht hF'
            have := D.d_pos i
            have hh := height_add_root (μ := μ) hD (b := b) (x := b') (i := i)
              (by rw [hw, sub_add_cancel])
            have hr : μ b'.rev = μ b.rev - D.weightLattice.rootHom (single i 1) := by
              rw [h.weight_rev, h.weight_rev, hw]
              abel
            have hz := congrArg (squareF D hζ V i) (above b' b.rev (by
              have h0 := height_rev h 0
              rw [Fin.rev_zero] at h0
              rw [height_rev h]
              omega))
            rw [map_zero, ← hFv] at hz
            have hcap := LinearMap.congr_fun (hc.cap_squareF hζ h hD i) (e b' ⊗ₜ e b.rev)
            rw [← genericAction_F hζ] at hF'
            simp only [squareF, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
              TensorProduct.map_tmul, hF', h.K_basis hζ, ← smul_tmul', map_add, map_smul,
              LinearMap.zero_apply] at hcap hz
            rw [h.F_basis hζ hr, tmul_smul, map_smul] at hcap hz
            rw [ihb b' hb', capForm_tmul, capForm_tmul, if_pos rfl, if_pos rfl] at *
            simp only [smul_eq_mul] at hcap
            refine smul_right_injective (V ⊗[k] V) ht ?_
            simp only
            rw [eq_neg_of_add_eq_zero_left hz, smul_smul t, eq_neg_of_add_eq_zero_left hcap]
            simp only [smul_smul, ← neg_smul]
            congr 1
            ring
      have e' := h2
      simp only [cupVector, map_sum, map_smul, hψ, smul_smul, ← Finset.sum_smul] at e'
      rw [smul_eq_zero] at e'
      refine e'.resolve_left ?_
      rw [show ∑ b, c b * ((c b.rev)⁻¹ * c (Fin.last (m + 1))) =
        (∑ b, c b / c b.rev) * c (Fin.last (m + 1)) by
          rw [Finset.sum_mul]; simp only [div_eq_mul_inv, mul_assoc]]
      exact mul_ne_zero hdim (hc.ne_zero _)
    rcases eq_or_ne (T (e 0 ⊗ₜ e a)) 0 with hy | hy
    · exact hy
    refine absurd ?_ hy
    set y := T (e 0 ⊗ₜ e a) with hydef
    have hsing : ∀ i, squareE D hζ V i y = 0 := fun i => by
      rw [hydef, ← Module.End.mul_apply, ← (hTE i).eq, Module.End.mul_apply, squareE,
        LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        show genericAction D hζ V (QuantumGroup.E i) (e (0 : Fin _)) = 0 by
          rw [genericAction_E]; exact h.highest i,
        zero_tmul, zero_add, ← e.sum_repr (genericAction D hζ V (QuantumGroup.E i) (e a)),
        tmul_sum, map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [tmul_smul, map_smul, smul_eq_zero, or_iff_not_imp_left]
      intro hne
      have := height_add_root (μ := μ) hD (x := b) (b := a) (h.E_weight hζ hne)
      have := D.d_pos i
      exact higher b (by omega)
    have hcomp : ∀ b, e.repr (slice e 0 y) b ≠ 0 → b = a := fun b hb => by
      refine h.injective (eq_of_repr_ne_zero hζ e h.mem (fun i => ?_) hb)
      have e' := congrArg (slice e 0) (LinearMap.congr_fun (hTK (single i 1)).eq (e 0 ⊗ₜ e a))
      simp only [Module.End.mul_apply, squareK, TensorProduct.map_tmul, h.K_basis hζ,
        smul_tmul_smul, map_smul] at e'
      rw [← squareK, slice_squareK hζ h.mem, ← smul_smul] at e'
      rw [← genericAction_K hζ]
      have := smul_right_injective V (Units.ne_zero _) e'
      rw [← this, D.weightPairing_single, one_mul, zpow_mul, zpow_natCast]
    refine h.eq_zero_of_singular hζ hsing ?_
    have hy0 : slice e 0 y = e.repr (slice e 0 y) a • e a := by
      conv_lhs => rw [← e.sum_repr (slice e 0 y)]
      exact Finset.sum_eq_single a
        (fun b _ hb => by rw [not_not.1 fun h0 => hb (hcomp b h0), zero_smul]) (by simp)
    rw [hy0, smul_eq_zero, or_iff_not_imp_right]
    intro _
    by_contra hγ
    refine hy ?_
    have hcand := h.singular a fun i hi => by
      rw [← genericAction_E hζ]
      have := h.E_slice_zero hζ hD hsing hi
      rw [hy0, map_smul, smul_eq_zero] at this
      exact this.resolve_left hγ
    rcases hcand with ha | ha | ⟨i, t, ht, hF'⟩
    · rw [hydef, ha, h0]
    · exact hlast ha
    · rcases eq_or_ne a (Fin.last (m + 1)) with ha | ha
      · exact hlast ha
      rw [← genericAction_F hζ] at hF'
      have hz := hFv i (e 0 ⊗ₜ e 0)
      rw [h0, LinearMap.map_zero (squareF D hζ V i)] at hz
      simp only [squareF, LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        hF', h.K_basis hζ, ← smul_tmul', tmul_smul, map_add, map_smul, map_neg,
        D.weightPairing_single, one_mul, smul_smul] at hz
      rw [← smul_smul, ← smul_add, smul_eq_zero] at hz
      have hm := h1 a i t ht ha hF'
      rw [map_sub, map_smul, eq_neg_of_add_eq_zero_left (hz.resolve_left ht), smul_neg,
        sub_neg_eq_add, smul_smul, ← hydef] at hm
      nth_rewrite 1 [← one_smul k y] at hm
      rw [← add_smul, smul_eq_zero] at hm
      refine hm.resolve_left fun he => ?_
      rw [← Units.val_mul, ← zpow_add, add_comm, ← eq_neg_iff_add_eq_zero] at he
      have hsq : ζ ^ (2 * (-((D.d i : ℤ) * μ 0 i) + -((D.d i : ℤ) * μ 0 i))) = ζ ^ (0 : ℤ) := by
        refine Units.ext ?_
        rw [two_mul, zpow_add, Units.val_mul, he]
        simp
      have h4 := zpow_injective_of_evalLaurent hζ hsq
      rw [show -((D.d i : ℤ) * μ 0 i) + -((D.d i : ℤ) * μ 0 i) = 0 by omega, zpow_zero,
        Units.val_one] at he
      exact two_ne_zero (α := k) (by linear_combination he)

end Canon.LusztigSpecialisation

end
