import Canon.Soergel.Yification
import Canon.Lemmas.FurtherTheory.Soergel.YificationInvariance
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Yified.Tautological
import Canon.Soergel.TwistedAction.Sanity

/-!
# Tests for y-ifications and tautological operators

The polynomial ring has the zero y-ification, which is equivalent to itself and not to its shift by
one homological degree. The terms of a y-ification that are linear in `y` are homotopies between the
two actions, strict y-ifications correspond to anticommuting ones, a bimodule twisted by a cyclic
permutation tells the permutation from its inverse, and a contractible cone is equivalent to zero.
All y-ifications of the Rouquier complexes of one braid are homotopy equivalent. The strict
y-ification and the tautological operators are computed on pure tensors, the relations between the
operators are recorded, and the y-ification of a crossing has a curvature that is not zero.
-/

namespace Soergel.YificationSanity

noncomputable section

open Soergel BimoduleComplex
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-- The zero y-ification of a complex without differential whose two actions agree. -/
def zeroYification (M : BimoduleComplex k n) (hd : M.d = 0) (hx : ∀ i, M.xl i = M.xr i) :
    Yification M 1 where
  D := 0
  commute_y _ := Commute.zero_right _
  commute_xl _ := Commute.zero_right _
  commute_xr _ := Commute.zero_right _
  D_mem _ _ _ _ := zero_mem _
  constantPart_D t := by rw [LinearMap.zero_apply, map_zero, hd, LinearMap.zero_apply]
  D_mul_D := by
    rw [mul_zero, eq_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Equiv.Perm.one_apply, hx i, sub_self, map_zero, mul_zero]

theorem eq_zero_of_mem_regular {a b : ℤ} (hb : b ≠ 0) {v : (Soergel.regular k n).carrier}
    (hv : v ∈ (Soergel.regular k n).piece a b) : v = 0 :=
  (Submodule.mem_bot k).mp (show v ∈ (⊥ : Submodule k (Soergel.regular k n).carrier) from
    (if_neg hb : (if b = 0 then polyPiece k n a else ⊥) = ⊥) ▸ hv)

/-- The coefficient of `y i` in a sum `∑ y j f j` applied to a constant. -/
theorem coefficient_sum {V : Type} [AddCommGroup V] [Module k V] (f : Fin n → Module.End k V)
    (i : Fin n) (v : V) :
    constantPart (Fin n) V (coeffDeriv V i ((∑ j, coeffMulX V j * scalarEnd (Fin n) (f j) :
      Module.End k (MvPolynomial (Fin n) k ⊗[k] V)) ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v))) = f i v := by
  simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply, scalarEnd_tmul, coeffMulX,
    coeffDeriv, coeffEnd_tmul, constantPart_tmul, LinearMap.mulLeft_apply, mul_one,
    Derivation.coeFn_coe, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- The polynomial ring has a y-ification for the identity, namely zero. -/
theorem regular_has_yification : Nonempty (Yification (Soergel.regular k n) 1) :=
  ⟨zeroYification _ rfl fun _ => rfl⟩

/-- On a complex concentrated in homological degree zero every y-ification is zero. -/
theorem D_eq_zero {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (hM : ∀ a b, b ≠ 0 → M.piece a b = ⊥) (Y : Yification M σ) : Y.D = 0 := by
  refine TensorProduct.ext' fun p v => ?_
  rw [LinearMap.zero_apply]
  have hmono : ∀ (m : Fin n →₀ ℕ) (a b : ℤ) (w : M.carrier),
      w ∈ M.piece a b →
      Y.D (MvPolynomial.monomial m (1 : k) ⊗ₜ[k] w) = 0 := by
    intro m a b w hw
    by_cases hb : b = 0
    · subst hb
      have h := Y.D_mem (a - 2 * m.degree) (2 * m.degree) _
        (monomial_tmul_mem_extensionPiece (P := M.piece) m
          (show w ∈ M.piece (a - 2 * m.degree + 2 * m.degree)
            (2 * m.degree - 2 * m.degree) by rwa [sub_add_cancel, sub_self]))
      rw [show extensionPiece (ι := Fin n) M.piece (a - 2 * m.degree)
        (2 * m.degree + 1) = ⊥ from Submodule.span_eq_bot.mpr (by
          rintro _ ⟨m', v', hv', rfl⟩
          rw [show v' = 0 by rwa [hM _ _ (by omega), Submodule.mem_bot] at hv', TensorProduct.tmul_zero]),
        Submodule.mem_bot] at h
      exact h
    · rw [show w = 0 by rwa [hM a b hb, Submodule.mem_bot] at hw, TensorProduct.tmul_zero, map_zero]
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [show MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : k) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], ← TensorProduct.smul_tmul', map_smul]
    refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2)
      M.isInternal
      (motive := fun w => c • Y.D (MvPolynomial.monomial m (1 : k) ⊗ₜ[k] w) = 0) ?_ ?_ ?_ v
    · rw [TensorProduct.tmul_zero, map_zero, smul_zero]
    · rintro ⟨a, b⟩ w hw
      rw [hmono m a b w hw, smul_zero]
    · intro v w hv hw
      rw [TensorProduct.tmul_add, map_add, smul_add, hv, hw, add_zero]
  | add p q hp hq => rw [TensorProduct.add_tmul, map_add, hp, hq, add_zero]

/-- It has none for another permutation: the curvature would have to vanish. -/
theorem regular_yification_perm [Nontrivial k] {σ : Equiv.Perm (Fin n)}
    (Y : Yification (Soergel.regular k n) σ) : σ = 1 := by
  have hD : Y.D = 0 := D_eq_zero (fun a b hb => if_neg hb) Y
  refine Equiv.ext fun i => by_contra fun hi => ?_
  have h := Y.D_mul_D
  rw [hD, mul_zero] at h
  let o : (Soergel.regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  have h1 := coefficient_sum (fun j => (Soergel.regular k n).xl j - (Soergel.regular k n).xr (σ j))
    i o
  rw [← h, LinearMap.zero_apply, map_zero, map_zero] at h1
  have h2 : (0 : MvPolynomial (Fin n) k) = MvPolynomial.X i * 1 - MvPolynomial.X (σ i) * 1 := h1
  rw [mul_one, mul_one, eq_comm, sub_eq_zero] at h2
  exact hi (MvPolynomial.X_injective h2).symm

/-- A y-ification with zero differential exists only on a complex with zero differential. -/
theorem d_eq_zero_of_D_eq_zero {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (Y : Yification M σ) (hY : Y.D = 0) : M.d = 0 := LinearMap.ext fun v => by
  have h := Y.constantPart_D ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v)
  rw [hY, LinearMap.zero_apply, map_zero, constantPart_tmul, map_one, one_smul] at h
  exact h.symm

/-- A y-ification is homotopy equivalent to itself. -/
theorem homotopyEquivalent_refl {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (A : Yification M σ) : A.HomotopyEquivalent A := by
  refine ⟨LinearMap.id, LinearMap.id, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun a b t ht => by simpa only [LinearMap.id_apply, add_zero] using ht⟩
    | exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ _ _ => by simp⟩
    | (simp only [LinearMap.comp_id, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
       exact LinearMap.ext fun _ => sub_self _)
    | simp

/-- The y-ifications of the polynomial ring and of its shift by one homological degree are not
homotopy equivalent. -/
theorem not_homotopyEquivalent_shift [Nontrivial k]
    (A : Yification (Soergel.regular k n) 1)
    (B : Yification ((Soergel.regular k n).shift 0 1) 1) (hA : A.D = 0) :
    ¬ A.HomotopyEquivalent B := by
  rintro ⟨f, g, h, -, hf, -, -, -, -, -, hgf, -⟩
  let o : (Soergel.regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  let u : MvPolynomial (Fin n) k ⊗[k] (Soergel.regular k n).carrier :=
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] o
  have hu : u ∈ extensionPiece (ι := Fin n) (Soergel.regular k n).piece 0 0 := by
    refine Submodule.subset_span ⟨0, (1 : MvPolynomial (Fin n) k), ?_, rfl⟩
    change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) - 2 * ((0 : Fin n →₀ ℕ).degree : ℤ) = 0
      then polyPiece k n (0 + 2 * ((0 : Fin n →₀ ℕ).degree : ℤ)) else ⊥)
    simpa using one_mem_polyPiece k n
  have hfu : f u = 0 := by
    have h0 := hf.2.2.2 0 0 u hu
    rw [show extensionPiece (ι := Fin n) ((Soergel.regular k n).shift 0 1).piece 0 (0 + 0) = ⊥
      from Submodule.span_eq_bot.mpr (by
        rintro _ ⟨m, v, hv, rfl⟩
        have h1 : v = 0 := eq_zero_of_mem_regular
          (show (0 : ℤ) + 0 - 2 * m.degree - 1 ≠ 0 by omega) hv
        rw [h1, TensorProduct.tmul_zero]), Submodule.mem_bot] at h0
    exact h0
  have h2 := congrArg (constantPart (Fin n) _) (LinearMap.congr_fun hgf u)
  rw [hA] at h2
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hfu, map_zero, LinearMap.id_apply,
    zero_sub, LinearMap.add_apply, LinearMap.zero_apply, add_zero, map_neg, neg_eq_zero, u,
    constantPart_tmul, map_one, one_smul] at h2
  exact one_ne_zero (α := MvPolynomial (Fin n) k) h2

/-- Two y-ifications that are not homotopy equivalent. -/
theorem exists_not_homotopyEquivalent [Nontrivial k] :
    ∃ (A : Yification (Soergel.regular k n) 1)
      (B : Yification ((Soergel.regular k n).shift 0 1) 1), ¬ A.HomotopyEquivalent B :=
  ⟨zeroYification _ rfl fun _ => rfl,
    zeroYification _ (shift_d_eq_zero _ 0 1 rfl) fun _ => rfl,
    not_homotopyEquivalent_shift _ _ rfl⟩

/-- Homotopy equivalence of y-ifications is symmetric. -/
theorem homotopyEquivalent_symm {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    {A : Yification M σ} {B : Yification N σ} (e : A.HomotopyEquivalent B) :
    B.HomotopyEquivalent A := by
  obtain ⟨f, g, h, h', h1, h2, h3, h4, h5, h6, h7, h8⟩ := e
  exact ⟨g, f, h', h, h2, h1, h4, h3, h6, h5, h8, h7⟩

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)

/-- The strict y-ification is `d + ∑ y i ξ i`. -/
theorem yification_tmul (p : MvPolynomial (Fin n) k) (v : M.carrier) :
    T.yification.D (p ⊗ₜ[k] v) =
      p ⊗ₜ[k] M.d v + ∑ i, (MvPolynomial.X i * p) ⊗ₜ[k] T.ξ i v := by
  simp only [TwistedAction.yification, extensionDifferential, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul,
    LinearMap.mulLeft_apply, id]

/-- The tautological operator differentiates in every `y i` with coefficient
`hTwo l (x i) (x' (σ i))`, and adds `u l`. -/
theorem tautological_tmul (l : ℕ) (p : MvPolynomial (Fin n) k) (v : M.carrier) :
    T.tautological l (p ⊗ₜ[k] v) =
      ∑ i, MvPolynomial.pderiv i p ⊗ₜ[k]
        hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i)) v + p ⊗ₜ[k] T.u l v := by
  simp only [TwistedAction.tautological, extensionClass, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul,
    Derivation.coeFn_coe, id]

/-- The operator `F 1` sends `y j ⊗ v` to `v`, up to the term of `u 1`. -/
theorem tautological_one_X (j : Fin n) (v : M.carrier) :
    T.tautological 1 ((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[k] v) =
      1 ⊗ₜ[k] v + (MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[k] T.u 1 v := by
  rw [tautological_tmul, Finset.sum_eq_single j (fun i _ hi => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply, if_neg hi.symm, TensorProduct.zero_tmul])
    (fun h => absurd (Finset.mem_univ j) h), MvPolynomial.pderiv_X_self]
  simp [hTwo]

/-- On the polynomial ring `F 2` sends `y j` to `2 x j`. -/
theorem tautological_two_regular (j : Fin n) :
    (TwistedAction.regular k n).tautological 2
        ((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) =
      1 ⊗ₜ[k] (2 * MvPolynomial.X j : MvPolynomial (Fin n) k) := by
  refine (tautological_tmul (TwistedAction.regular k n) 2 _
    (1 : MvPolynomial (Fin n) k)).trans ?_
  rw [Finset.sum_eq_single j (fun i _ hi => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply, if_neg hi.symm, TensorProduct.zero_tmul])
    (fun h => absurd (Finset.mem_univ j) h), MvPolynomial.pderiv_X_self, hTwo_two]
  change (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] (MvPolynomial.X j * 1 + MvPolynomial.X j * 1) +
    (MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[k] (0 : MvPolynomial (Fin n) k) = _
  rw [TensorProduct.tmul_zero, add_zero, mul_one, two_mul]

/-- The y-ification of a crossing is curved. -/
theorem negative_curved [Nontrivial k] (i : Fin (n - 1)) :
    (TwistedAction.negative k n i).yification.D * (TwistedAction.negative k n i).yification.D
      ≠ 0 := by
  intro h
  rw [(TwistedAction.negative k n i).yification.D_mul_D] at h
  let v : (negativeEH k n i).carrier :=
    ((1 : MvPolynomial (Fin n) k),
      (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k))
  have h1 := coefficient_sum (fun j => (negativeEH k n i).xl j -
    (negativeEH k n i).xr (Braid.BraidGroup.adjSwap n i j)) (lo n i) v
  rw [h, LinearMap.zero_apply, map_zero, map_zero] at h1
  have hs : Braid.BraidGroup.adjSwap n i (lo n i) = hi n i := by
    simp [Braid.BraidGroup.adjSwap, lo, hi]
  rw [hs] at h1
  have h2 : MvPolynomial.X (lo n i) * (1 : MvPolynomial (Fin n) k) -
      MvPolynomial.X (hi n i) * 1 = 0 := congrArg Prod.fst h1.symm
  rw [mul_one, mul_one, sub_eq_zero] at h2
  have h3 : lo n i = hi n i := MvPolynomial.X_injective h2
  simp [lo, hi, Fin.ext_iff] at h3

/-! ### The permutation -/

/-- A complex without differential in which the left variable `i` acts as the right variable
`σ i` is y-ified for `σ` by zero. -/
theorem nonempty_yification_of_xl_eq_xr {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (hd : M.d = 0) (hx : ∀ i, M.xl i = M.xr (σ i)) : Nonempty (Yification M σ) :=
  ⟨{ D := 0
     commute_y := fun _ => Commute.zero_right _
     commute_xl := fun _ => Commute.zero_right _
     commute_xr := fun _ => Commute.zero_right _
     D_mem := fun _ _ _ _ => zero_mem _
     constantPart_D := fun t => by rw [LinearMap.zero_apply, map_zero, hd, LinearMap.zero_apply]
     D_mul_D := by
       rw [mul_zero, eq_comm]
       exact Finset.sum_eq_zero fun i _ => by rw [hx i, sub_self, map_zero, mul_zero] }⟩

/-- If the curved differential is zero, the left variable `i` acts as the right variable `σ i`,
not as the right variable `σ⁻¹ i`. -/
theorem xl_eq_xr_of_D_eq_zero {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (Y : Yification M σ) (hY : Y.D = 0) (i : Fin n) : M.xl i = M.xr (σ i) := by
  refine LinearMap.ext fun v => sub_eq_zero.mp ?_
  have h := coefficient_sum (fun j => M.xl j - M.xr (σ j)) i v
  rw [← Y.D_mul_D, hY, mul_zero, LinearMap.zero_apply, map_zero, map_zero] at h
  exact h.symm

/-- The polynomial ring with the right action permuted: `x i` on the left is `x (τ i)` on the
right. -/
def permutedRegular (k : Type) [CommRing k] (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    BimoduleComplex k n :=
  { Soergel.regular k n with
    xr := fun i => (Soergel.regular k n).xr (τ.symm i)
    xr_comm := fun _ _ => (Soergel.regular k n).xr_comm _ _
    xl_xr_comm := fun _ _ => (Soergel.regular k n).xl_xr_comm _ _
    xr_mem := fun _ => (Soergel.regular k n).xr_mem _
    d_xr := fun _ => (Soergel.regular k n).d_xr _ }

/-- A three-cycle, which is not its own inverse, has the y-ifications of the bimodule it twists;
its inverse has none. -/
theorem yification_threeCycle [Nontrivial k] :
    Nonempty (Yification (permutedRegular k 3 (finRotate 3)) (finRotate 3)) ∧
      IsEmpty (Yification (permutedRegular k 3 (finRotate 3)) (finRotate 3).symm) := by
  refine ⟨nonempty_yification_of_xl_eq_xr rfl fun i => ?_, ⟨fun Y => ?_⟩⟩
  · exact congrArg (Soergel.regular k 3).xr ((finRotate 3).symm_apply_apply i).symm
  · have h := LinearMap.congr_fun (xl_eq_xr_of_D_eq_zero Y
      (D_eq_zero (fun a b hb => if_neg hb) Y) 0) (1 : MvPolynomial (Fin 3) k)
    have h1 : (MvPolynomial.X 0 * 1 : MvPolynomial (Fin 3) k) =
        MvPolynomial.X ((finRotate 3).symm ((finRotate 3).symm 0)) * 1 := h
    rw [mul_one, mul_one] at h1
    exact absurd (MvPolynomial.X_injective h1) (by decide)

/-! ### Strict y-ifications and homotopies -/

/-- The coefficient of `y^m`. -/
def coefficient (m : Fin n →₀ ℕ) (V : Type) [AddCommGroup V] [Module k V] :
    MvPolynomial (Fin n) k ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ LinearMap.rTensor V (MvPolynomial.lcoeff k m)

theorem coefficient_tmul {V : Type} [AddCommGroup V] [Module k V] (m : Fin n →₀ ℕ)
    (p : MvPolynomial (Fin n) k) (v : V) : coefficient m V (p ⊗ₜ[k] v) = p.coeff m • v :=
  rfl

/-- The square of `d + ∑ y i h i` at a constant. -/
theorem extensionDifferential_sq_one {V : Type} [AddCommGroup V] [Module k V]
    (d : Module.End k V) (h : Fin n → Module.End k V) (v : V) :
    (extensionDifferential id d h * extensionDifferential id d h)
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v) =
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] d (d v) +
        (∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k) ⊗ₜ[k] (d (h i v) + h i (d v))) +
        ∑ i, ∑ j, (MvPolynomial.X j * MvPolynomial.X i : MvPolynomial (Fin n) k) ⊗ₜ[k]
          h j (h i v) := by
  have hD : ∀ (p : MvPolynomial (Fin n) k) (w : V), extensionDifferential id d h (p ⊗ₜ[k] w) =
      p ⊗ₜ[k] d w + ∑ i, (MvPolynomial.X i * p) ⊗ₜ[k] h i w := fun p w => by
    simp only [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
      Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, id]
  rw [Module.End.mul_apply, hD, map_add, map_sum, hD]
  simp only [hD, mul_one, Finset.sum_add_distrib, TensorProduct.tmul_add]
  abel

/-- Strict y-ifications correspond to families `h i` with `d h i + h i d = x i - x' (σ i)` whose
members anticommute and square to zero. -/
theorem strict_yification_iff {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (h : Fin n → Module.End k M.carrier) (hl : ∀ i j, Commute (M.xl i : Module.End k M.carrier) (h j))
    (hr : ∀ i j, Commute (M.xr i : Module.End k M.carrier) (h j))
    (hdeg : ∀ i, M.HasBidegree (h i) 2 (-1)) :
    (∃ Y : Yification M σ, Y.D = extensionDifferential id M.d h) ↔
      (∀ i, M.d * h i + h i * M.d = M.xl i - M.xr (σ i)) ∧ (∀ i, h i * h i = 0) ∧
        ∀ i j, h i * h j = -(h j * h i) := by
  classical
  constructor
  · rintro ⟨Y, hY⟩
    have key : ∀ (m : Fin n →₀ ℕ) (v : M.carrier),
        coefficient m M.carrier ((extensionDifferential id M.d h * extensionDifferential id M.d h)
            ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v)) =
          ∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k).coeff m •
            (M.xl i v - M.xr (σ i) v) := fun m v => by
      rw [← hY, Y.D_mul_D, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coeffMulX, coeffEnd_tmul, scalarEnd_tmul, coefficient_tmul, smul_sub]
    have hsingle : ∀ a b : Fin n,
        ¬ (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ).degree = 1 := fun a b => by
      simp [map_add, Finsupp.degree_single]
    have hone : ∀ a c : Fin n,
        ¬ Finsupp.single c 1 = (Finsupp.single a 1 + Finsupp.single a 1 : Fin n →₀ ℕ) :=
      fun a c e => hsingle a a (by rw [← e, Finsupp.degree_single])
    refine ⟨fun a => LinearMap.ext fun v => ?_, fun a => LinearMap.ext fun v => ?_,
      fun a b => LinearMap.ext fun v => ?_⟩
    · have e := key (Finsupp.single a 1) v
      rw [extensionDifferential_sq_one] at e
      simp only [map_add, map_sum, coefficient_tmul, MvPolynomial.coeff_one,
        Finsupp.single_left_inj one_ne_zero, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial, ite_smul, one_smul, zero_smul] at e
      have h2 : ∀ i j : Fin n,
          ¬ (Finsupp.single j 1 + Finsupp.single i 1 : Fin n →₀ ℕ) = Finsupp.single a 1 :=
        fun i j e' => hsingle j i (by rw [e', Finsupp.degree_single])
      simpa [h2, M.d_d_apply, Finsupp.single_eq_zero] using e
    · have e := key (Finsupp.single a 1 + Finsupp.single a 1) v
      rw [extensionDifferential_sq_one] at e
      simp only [map_add, map_sum, coefficient_tmul, MvPolynomial.coeff_one,
        MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial, ite_smul, one_smul, zero_smul] at e
      simp [Finsupp.single_add_single_eq_single_add_single, hone a, M.d_d_apply] at e
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ a) h),
        if_pos ⟨rfl, rfl⟩] at e
      simpa [Module.End.mul_apply] using e
    · rcases eq_or_ne a b with rfl | hab
      · have e := key (Finsupp.single a 1 + Finsupp.single a 1) v
        rw [extensionDifferential_sq_one] at e
        simp only [map_add, map_sum, coefficient_tmul, MvPolynomial.coeff_one,
          MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial, ite_smul, one_smul, zero_smul] at e
        simp [Finsupp.single_add_single_eq_single_add_single, hone a, M.d_d_apply] at e
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx])
            (fun h => absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single a (fun x _ hx => by simp [hx])
            (fun h => absurd (Finset.mem_univ a) h), if_pos ⟨rfl, rfl⟩] at e
        simp [Module.End.mul_apply, e]
      · have hne : ∀ c : Fin n,
            ¬ Finsupp.single c 1 = (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) :=
          fun c e => hsingle a b (by rw [← e, Finsupp.degree_single])
        have h0 : ¬ (0 : Fin n →₀ ℕ) = Finsupp.single a 1 + Finsupp.single b 1 := fun e => by
          have := congrArg Finsupp.degree e
          simp [map_add, Finsupp.degree_single] at this
        have e := key (Finsupp.single a 1 + Finsupp.single b 1) v
        rw [extensionDifferential_sq_one] at e
        simp only [map_add, map_sum, coefficient_tmul, MvPolynomial.coeff_one,
          MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial, ite_smul, one_smul, zero_smul] at e
        simp [Finsupp.single_add_single_eq_single_add_single, hne, h0] at e
        rw [Finset.sum_eq_add a b hab (fun x _ hx => by simp [hx.1, hx.2])
            (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)] at e
        simp [hab, hab.symm] at e
        rw [LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply, eq_neg_iff_add_eq_zero,
          add_comm]
        exact e
  · rintro ⟨hd, hsq, hanti⟩
    refine ⟨{ D := extensionDifferential id M.d h
              commute_y := fun i => commute_coeffMulX_extensionDifferential i _ _ _
              commute_xl := fun i => commute_scalarEnd_extensionDifferential
                (show Commute (M.xl i : Module.End k M.carrier) M.d from (M.d_xl i).symm) (hl i) _
              commute_xr := fun i => commute_scalarEnd_extensionDifferential
                (show Commute (M.xr i : Module.End k M.carrier) M.d from (M.d_xr i).symm) (hr i) _
              D_mem := ?_
              constantPart_D := fun t => ?_
              D_mul_D := ?_ }, rfl⟩
    · intro a b t ht
      rw [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
      refine add_mem ?_ (sum_mem fun i _ => ?_)
      · have := scalarEnd_mem_extensionPiece BimoduleComplex.hasBidegree_d ht
        rwa [add_zero] at this
      · have := coeffMulX_mem_extensionPiece (id i) (scalarEnd_mem_extensionPiece (hdeg i) ht)
        rwa [show a + 2 - 2 = a by ring, show b + -1 + 2 = b + 1 by ring] at this
    · simp [extensionDifferential, LinearMap.sum_apply, constantPart_scalarEnd,
        constantPart_coeffMulX]
    · refine add_sum_mul_self (fun i => coeffMulX M.carrier i) (fun i => scalarEnd (Fin n) (h i))
        (fun i => scalarEnd (Fin n) (M.xl i - M.xr (σ i))) (scalarEnd (Fin n) M.d)
        (by rw [← map_mul, show (M.d : Module.End k M.carrier) * M.d = 0 from M.d_comp_d, map_zero])
        (fun i => by rw [← map_mul, hsq, map_zero])
        (fun i j => by rw [← map_mul, ← map_mul, hanti i j, map_neg])
        (fun i => by rw [← map_mul, ← map_mul, ← map_add, hd])
        (fun i j => commute_coeffMulX _ _) (fun i => commute_coeffEnd_scalarEnd _ _)
        (fun i j => commute_coeffEnd_scalarEnd _ _)

/-! ### Homotopy equivalence -/

/-- The terms of a y-ification that are linear in the variables `y` are dot-sliding homotopies: the
coefficient `h i` of `y i` in the differential of the constants is a homotopy from `x' (σ i)` to
`x i` and commutes with both actions. -/
theorem exists_homotopies {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (Y : Yification M σ) : ∃ h : Fin n → Module.End k M.carrier,
      (∀ i v, constantPart (Fin n) M.carrier
        (coeffDeriv M.carrier i (Y.D ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v))) = h i v) ∧
      (∀ i, M.d * h i + h i * M.d = M.xl i - M.xr (σ i)) ∧
      ∀ i j, Commute (M.xl j : Module.End k M.carrier) (h i) ∧
        Commute (M.xr j : Module.End k M.carrier) (h i) := by
  classical
  let h : Fin n → Module.End k M.carrier := fun i =>
    constantPart (Fin n) M.carrier ∘ₗ coeffDeriv M.carrier i ∘ₗ Y.D ∘ₗ
      TensorProduct.mk k (MvPolynomial (Fin n) k) M.carrier 1
  have hx (f : Module.End k M.carrier) (hf : Commute (scalarEnd (Fin n) f) Y.D) (i : Fin n) :
      Commute f (h i) := LinearMap.ext fun v => by
    show f (constantPart _ _ (coeffDeriv _ i (Y.D (1 ⊗ₜ[k] v)))) =
      constantPart _ _ (coeffDeriv _ i ((Y.D * scalarEnd (Fin n) f) (1 ⊗ₜ[k] v)))
    rw [← hf.eq, ← constantPart_scalarEnd, Module.End.mul_apply]
    exact congrArg _ (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ f).eq.symm _)
  have key (i : Fin n) (t : MvPolynomial (Fin n) k ⊗[k] M.carrier) :
      constantPart (Fin n) M.carrier (coeffDeriv M.carrier i (Y.D t)) =
        h i (constantPart (Fin n) M.carrier t) +
          M.d (constantPart (Fin n) M.carrier (coeffDeriv M.carrier i t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul p v =>
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [show (MvPolynomial.C a : MvPolynomial (Fin n) k) = a • 1 by
          rw [MvPolynomial.smul_eq_C_mul, mul_one]]
        simp [h, ← TensorProduct.smul_tmul', coeffDeriv, coeffEnd_tmul, constantPart_tmul]
      | add p q hp hq =>
        simp only [TensorProduct.add_tmul, map_add, hp, hq]
        abel
      | mul_X p c _ =>
        have e : (p * MvPolynomial.X c) ⊗ₜ[k] v = coeffMulX M.carrier c (p ⊗ₜ[k] v) := by
          rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]
        have hy : Y.D (coeffMulX M.carrier c (p ⊗ₜ[k] v)) =
            coeffMulX M.carrier c (Y.D (p ⊗ₜ[k] v)) :=
          (LinearMap.congr_fun (Y.commute_y c).eq _).symm
        have hc (s : MvPolynomial (Fin n) k ⊗[k] M.carrier) :
            constantPart (Fin n) M.carrier (coeffDeriv M.carrier i (coeffMulX M.carrier c s)) =
              if i = c then constantPart (Fin n) M.carrier s else 0 := by
          rw [← Module.End.mul_apply, coeffDeriv_mul_coeffMulX, LinearMap.add_apply, map_add,
            Module.End.mul_apply, constantPart_coeffMulX, zero_add]
          split_ifs <;> simp
        rw [e, hy, hc, hc, constantPart_coeffMulX, map_zero, zero_add]
        split_ifs
        · exact Y.constantPart_D _
        · rw [map_zero]
  refine ⟨h, fun _ _ => rfl, fun i => LinearMap.ext fun v => ?_, fun i j =>
    ⟨hx _ (Y.commute_xl j) i, hx _ (Y.commute_xr j) i⟩⟩
  have h1 := key i (Y.D ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v))
  rw [← Module.End.mul_apply Y.D, Y.D_mul_D, coefficient_sum, Y.constantPart_D, constantPart_tmul,
    map_one, one_smul] at h1
  exact (add_comm _ _).trans h1.symm

/-- Linear maps of y-ified modules compose. -/
theorem isLinearMap_comp {L M N : BimoduleComplex k n} {p q : ℤ}
    {f : MvPolynomial (Fin n) k ⊗[k] L.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] M.carrier}
    {g : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier}
    (hf : Yification.IsLinearMap L M p f) (hg : Yification.IsLinearMap M N q g) :
    Yification.IsLinearMap L N (p + q) (g ∘ₗ f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun a b t ht => ?_⟩
  · rw [LinearMap.comp_assoc, hf.1, ← LinearMap.comp_assoc, hg.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf.2.1, ← LinearMap.comp_assoc, hg.2.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf.2.2.1, ← LinearMap.comp_assoc, hg.2.2.1, LinearMap.comp_assoc]
  · rw [← add_assoc]
    exact hg.2.2.2 a (b + p) _ (hf.2.2.2 a b t ht)

/-- The sum of two linear maps of the same degree is one. -/
theorem isLinearMap_add {M N : BimoduleComplex k n} {q : ℤ}
    {f g : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier}
    (hf : Yification.IsLinearMap M N q f) (hg : Yification.IsLinearMap M N q g) :
    Yification.IsLinearMap M N q (f + g) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun a b t ht => ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.1, hg.1]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1, hg.2.1]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.2.1, hg.2.2.1]
  · exact add_mem (hf.2.2.2 a b t ht) (hg.2.2.2 a b t ht)

/-- Homotopy equivalence of y-ifications is transitive. -/
theorem homotopyEquivalent_trans {L M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    {A : Yification L σ} {B : Yification M σ} {C : Yification N σ}
    (e : A.HomotopyEquivalent B) (e' : B.HomotopyEquivalent C) : A.HomotopyEquivalent C := by
  obtain ⟨f, g, h, h', hf, hg, hh, hh', ef, eg, egf, efg⟩ := e
  obtain ⟨f₂, g₂, p, p', hf₂, hg₂, hp, hp', ef₂, eg₂, egf₂, efg₂⟩ := e'
  refine ⟨f₂ ∘ₗ f, g ∘ₗ g₂, h + g ∘ₗ p ∘ₗ f, p' + f₂ ∘ₗ h' ∘ₗ g₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isLinearMap_comp hf hf₂
  · simpa using isLinearMap_comp hg₂ hg
  · exact isLinearMap_add hh (by simpa using isLinearMap_comp (isLinearMap_comp hf hp) hg)
  · exact isLinearMap_add hp' (by simpa using isLinearMap_comp (isLinearMap_comp hg₂ hh') hf₂)
  · refine LinearMap.ext fun t => ?_
    simpa using (LinearMap.congr_fun ef₂ (f t)).trans (congrArg f₂ (LinearMap.congr_fun ef t))
  · refine LinearMap.ext fun t => ?_
    simpa using (LinearMap.congr_fun eg (g₂ t)).trans (congrArg g (LinearMap.congr_fun eg₂ t))
  · refine LinearMap.ext fun t => ?_
    have e1 := LinearMap.congr_fun egf t
    have e2 := congrArg g (LinearMap.congr_fun egf₂ (f t))
    have e3 := LinearMap.congr_fun eg (p (f t))
    have e4 := congrArg (fun u => g (p u)) (LinearMap.congr_fun ef t)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      map_sub, map_add] at e1 e2 e3 e4 ⊢
    rw [sub_eq_iff_eq_add] at e1 e2
    rw [e2, e1, ← e3, e4]
    abel
  · refine LinearMap.ext fun t => ?_
    have e1 := LinearMap.congr_fun efg₂ t
    have e2 := congrArg f₂ (LinearMap.congr_fun efg (g₂ t))
    have e3 := LinearMap.congr_fun ef₂ (h' (g₂ t))
    have e4 := congrArg (fun u => f₂ (h' u)) (LinearMap.congr_fun eg₂ t)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      map_sub, map_add] at e1 e2 e3 e4 ⊢
    rw [sub_eq_iff_eq_add] at e1 e2
    rw [e2, e1, ← e3, e4]
    abel

/-- An undeformed y-ification of a contractible complex is homotopy equivalent to every
y-ification of a zero complex, which need not be isomorphic to it. -/
theorem homotopyEquivalent_zero_of_contraction {M N : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (A : Yification M σ) (B : Yification N σ) [Subsingleton N.carrier]
    (s : Module.End k M.carrier) (hs : M.IsHom M (-1) s) (hA : A.D = scalarEnd (Fin n) M.d)
    (hds : M.d * s + s * M.d = 1) : A.HomotopyEquivalent B := by
  have hc : ∀ f : Module.End k M.carrier, ∀ i,
      Commute (coeffMulX M.carrier i) (scalarEnd (Fin n) f) := fun f i =>
    commute_coeffEnd_scalarEnd _ f
  refine ⟨0, 0, -scalarEnd (Fin n) s, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ _ _ => by simp⟩
  · exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ _ _ => by simp⟩
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun a b t ht => ?_⟩
    · rw [LinearMap.neg_comp, LinearMap.comp_neg]
      exact congrArg Neg.neg (hc s i).eq.symm
    · rw [LinearMap.neg_comp, LinearMap.comp_neg]
      exact congrArg Neg.neg ((show Commute s (M.xl i : Module.End k M.carrier) from hs.1 i).map
        (scalarEnd (Fin n))).eq
    · rw [LinearMap.neg_comp, LinearMap.comp_neg]
      exact congrArg Neg.neg ((show Commute s (M.xr i : Module.End k M.carrier) from hs.2.1 i).map
        (scalarEnd (Fin n))).eq
    · have := scalarEnd_mem_extensionPiece (p := 0) (q := -1)
        (fun a b v hv => by simpa using hs.2.2 a b v hv) ht
      rw [add_zero] at this
      exact neg_mem this
  · exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ _ _ => by simp⟩
  · simp
  · simp
  · have e := congrArg (scalarEnd (Fin n)) hds
    rw [map_add, map_mul, map_mul, map_one] at e
    rw [hA, LinearMap.zero_comp]
    refine LinearMap.ext fun t => ?_
    have et := LinearMap.congr_fun e t
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at et
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.id_apply, zero_sub,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    rw [← neg_add, et]
  · have : Subsingleton (MvPolynomial (Fin n) k ⊗[k] N.carrier) := by
      refine subsingleton_of_forall_eq 0 fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul p v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact LinearMap.ext fun t => Subsingleton.elim _ _

/-- The zero complex. -/
def zeroComplex (k : Type) [CommRing k] (n : ℕ) : BimoduleComplex k n where
  carrier := PUnit
  xl _ := 0
  xr _ := 0
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := rfl
  piece _ _ := ⊥
  isInternal := by
    classical
    exact ⟨fun x y _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
      fun x => ⟨DFinsupp.mk ∅ fun _ => 0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  xl_mem _ _ _ _ _ := zero_mem _
  xr_mem _ _ _ _ _ := zero_mem _
  d := 0
  d_xl _ := rfl
  d_xr _ := rfl
  d_mem _ _ _ _ := zero_mem _
  d_comp_d := rfl

/-- The cone of the identity of the polynomial ring. -/
def identityCone (k : Type) [CommRing k] (n : ℕ) : BimoduleComplex k n :=
  BimoduleComplex.cone (Soergel.regular k n) ((Soergel.regular k n).shift 0 1) LinearMap.id
    ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by
      change m ∈ (Soergel.regular k n).piece (a - 0) (b + 1 - 1)
      rwa [sub_zero, add_sub_cancel_right]⟩
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl (shift_d_eq_zero _ 0 1 rfl))

/-- An equivalence that is no isomorphism: the cone of the identity against zero. -/
theorem identityCone_homotopyEquivalent_zero [Nontrivial k] :
    ∃ (A : Yification (identityCone k n) 1) (B : Yification (zeroComplex k n) 1),
      A.HomotopyEquivalent B ∧
        ¬ Nonempty ((identityCone k n).carrier ≃ₗ[k] (zeroComplex k n).carrier) := by
  obtain ⟨A, hA⟩ := (strict_yification_iff (M := identityCone k n) (σ := 1) 0
    (fun _ _ => Commute.zero_right _) (fun _ _ => Commute.zero_right _)
    fun _ => BimoduleComplex.hasBidegree_zero).mpr
      ⟨fun i => by
        rw [Pi.zero_apply, mul_zero, zero_mul, add_zero]
        exact (sub_self _).symm, fun _ => mul_zero _, fun _ _ => by simp⟩
  obtain ⟨B⟩ := nonempty_yification_of_xl_eq_xr (M := zeroComplex k n) (σ := 1) rfl fun _ => rfl
  have : Subsingleton (zeroComplex k n).carrier := inferInstanceAs (Subsingleton PUnit)
  let s : Module.End k (identityCone k n).carrier :=
    ((LinearMap.snd k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)).prod
      (0 : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k) :
      MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[k]
        MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
  refine ⟨A, B, homotopyEquivalent_zero_of_contraction A B s
    ⟨fun i => LinearMap.ext fun p => Prod.ext rfl
        (mul_zero (MvPolynomial.X i : MvPolynomial (Fin n) k)).symm,
      fun i => LinearMap.ext fun p => Prod.ext rfl
        (mul_zero (MvPolynomial.X i : MvPolynomial (Fin n) k)).symm,
      fun a b m hm => ⟨?_, ?_⟩⟩
    ?_ ?_, ?_⟩
  · have h2 : m.2 ∈ (Soergel.regular k n).piece (a - 0) (b - 1) := hm.2
    rw [sub_zero, sub_eq_add_neg] at h2
    exact h2
  · exact zero_mem _
  · rw [hA, extensionDifferential]
    simp
  · have hd : ∀ p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
        (identityCone k n).d p = ((0, p.1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :=
      fun p => Prod.ext rfl (by
        refine (congrArg₂ (α := MvPolynomial (Fin n) k) (β := MvPolynomial (Fin n) k) (· + ·) rfl
          (LinearMap.congr_fun (shift_d_eq_zero (Soergel.regular k n) 0 1 rfl) p.2)).trans ?_
        exact add_zero p.1)
    refine LinearMap.ext fun (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) => ?_
    refine Eq.trans (congrArg₂ (α := MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
      (β := MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) (· + ·)
      (hd (p.2, 0)) (congrArg (fun q => (s q : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k))
        (hd p))) ?_
    exact Prod.ext (zero_add p.1) (add_zero p.2)
  · rintro ⟨e⟩
    exact one_ne_zero (α := MvPolynomial (Fin n) k) (congrArg Prod.fst (e.injective
      (Subsingleton.elim (e ((1 : MvPolynomial (Fin n) k), (0 : MvPolynomial (Fin n) k))) (e 0))))

/-- An undeformed y-ification of a contractible complex is not equivalent to a y-ification with
zero differential of a complex that is not zero: the lift of the contraction bounds every cycle. -/
theorem not_homotopyEquivalent_of_contraction {M N : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (A : Yification M σ) (B : Yification N σ)
    (s : Module.End k M.carrier) (hA : A.D = scalarEnd (Fin n) M.d) (hB : B.D = 0)
    (hds : M.d * s + s * M.d = 1) {v : N.carrier} (hv : v ≠ 0) : ¬ A.HomotopyEquivalent B := by
  rintro ⟨f, g, h, h', -, -, -, -, hf, hg, -, hfg⟩
  let u : MvPolynomial (Fin n) k ⊗[k] N.carrier := (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v
  have hcycle : A.D (g u) = 0 :=
    (LinearMap.congr_fun hg u).trans (by rw [LinearMap.comp_apply, hB, LinearMap.zero_apply, map_zero])
  have hbound : A.D (scalarEnd (Fin n) s (g u)) = g u := by
    have e := congrArg (scalarEnd (Fin n)) hds
    rw [map_add, map_mul, map_mul, map_one, ← hA] at e
    have et := LinearMap.congr_fun e (g u)
    rwa [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hcycle, map_zero,
      add_zero, Module.End.one_apply] at et
  have hfgu : f (g u) = 0 := by
    rw [← hbound, ← LinearMap.comp_apply f A.D, ← hf, LinearMap.comp_apply, hB, LinearMap.zero_apply]
  have e := congrArg (constantPart (Fin n) N.carrier) (LinearMap.congr_fun hfg u)
  simp only [hB, LinearMap.sub_apply, LinearMap.comp_apply, hfgu, LinearMap.id_apply, zero_sub,
    LinearMap.add_apply, LinearMap.zero_apply, map_zero, add_zero, map_neg, neg_eq_zero, u,
    constantPart_tmul, map_one, one_smul] at e
  exact hv e

/-- The cone of the identity is not equivalent to the same bimodules without differential, though
the identity maps are linear of degree zero: they commute with neither differential. -/
theorem not_homotopyEquivalent_identityCone [Nontrivial k] :
    ∃ (N : BimoduleComplex k n) (A : Yification (identityCone k n) 1) (B : Yification N 1),
      N.d = 0 ∧ Nonempty ((identityCone k n).carrier ≃ₗ[k] N.carrier) ∧
        ¬ A.HomotopyEquivalent B := by
  obtain ⟨A, hA⟩ := (strict_yification_iff (M := identityCone k n) (σ := 1) 0
    (fun _ _ => Commute.zero_right _) (fun _ _ => Commute.zero_right _)
    fun _ => BimoduleComplex.hasBidegree_zero).mpr
      ⟨fun i => by
        rw [Pi.zero_apply, mul_zero, zero_mul, add_zero]
        exact (sub_self _).symm, fun _ => mul_zero _, fun _ _ => by simp⟩
  let N : BimoduleComplex k n :=
    { identityCone k n with
      d := 0
      d_xl := fun _ => by simp
      d_xr := fun _ => by simp
      d_mem := fun _ _ _ _ => zero_mem _
      d_comp_d := by simp }
  let s : Module.End k (identityCone k n).carrier :=
    ((LinearMap.snd k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)).prod
      (0 : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k) :
      MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[k]
        MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
  refine ⟨N, A, zeroYification N rfl fun _ => rfl, rfl, ⟨LinearEquiv.refl k _⟩,
    not_homotopyEquivalent_of_contraction A _ s ?_ rfl ?_
      (v := ((1 : MvPolynomial (Fin n) k), (0 : MvPolynomial (Fin n) k))) ?_⟩
  · rw [hA, extensionDifferential]
    simp
  · have hd : ∀ p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
        (identityCone k n).d p = ((0, p.1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :=
      fun p => Prod.ext rfl (by
        refine (congrArg₂ (α := MvPolynomial (Fin n) k) (β := MvPolynomial (Fin n) k) (· + ·) rfl
          (LinearMap.congr_fun (shift_d_eq_zero (Soergel.regular k n) 0 1 rfl) p.2)).trans ?_
        exact add_zero p.1)
    refine LinearMap.ext fun (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) => ?_
    refine Eq.trans (congrArg₂ (α := MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
      (β := MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) (· + ·)
      (hd (p.2, 0)) (congrArg (fun q => (s q : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k))
        (hd p))) ?_
    exact Prod.ext (zero_add p.1) (add_zero p.2)
  · exact fun h => one_ne_zero (α := MvPolynomial (Fin n) k) (congrArg Prod.fst h)

/-! ### The strict y-ification and the operators -/

/-- The y-ification of a tensor product of twisted actions is the tensor product of the
y-ifications, with the variable `y (σ i)` of the second factor identified with `y i`. -/
theorem yification_tensor_tmul {N : BimoduleComplex k n} {τ : Equiv.Perm (Fin n)}
    (S : TwistedAction N τ) (p : MvPolynomial (Fin n) k) (v : M.carrier) (w : N.carrier) :
    (T.tensor S).yification.D (p ⊗ₜ[k] tmul M N v w) =
      p ⊗ₜ[k] (M.tensor N).d (tmul M N v w) + ∑ i, (MvPolynomial.X i * p) ⊗ₜ[k]
        (tmul M N (T.ξ i v) w + tmul M N (M.sign v) (S.ξ (σ i) w)) :=
  yification_tmul (T.tensor S) p _

/-- The y-ification of the Rouquier complex of a braid has curvature
`∑ i, y i (x i - x' (w⁻¹ i))`, with `w` the permutation of the braid. -/
theorem rouquier_curvature (w : List (Fin (n - 1) × Bool)) :
    (rouquierAction k n w).yification.D * (rouquierAction k n w).yification.D =
      ∑ i, coeffMulX (rouquierEH k n w).carrier i * scalarEnd (Fin n)
        ((rouquierEH k n w).xl i - (rouquierEH k n w).xr
          ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ i)) :=
  (rouquierAction k n w).yification.D_mul_D

/-- **Invariance under braid relations.**  Two words of one braid have homotopy equivalent
y-ifications, whichever y-ifications of their Rouquier complexes are taken. -/
theorem rouquier_homotopyEquivalent {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    {σ : Equiv.Perm (Fin n)} (A : Yification (rouquierEH k n w) σ)
    (B : Yification (rouquierEH k n w') σ) : A.HomotopyEquivalent B :=
  FurtherTheory.yification_homotopyEquivalent_of_mk_eq h A B

/-- The coefficient of `y j` in the strict y-ification at a constant is `ξ j`. -/
theorem constantPart_coeffDeriv_yification (j : Fin n) (v : M.carrier) :
    constantPart (Fin n) _ (coeffDeriv _ j (T.yification.D ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] v))) =
      T.ξ j v := by
  rw [yification_tmul, map_add, map_add, map_sum, map_sum, Finset.sum_eq_single j
    (fun i _ hi => by simp [coeffDeriv, coeffEnd_tmul, hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [coeffDeriv, coeffEnd_tmul, constantPart_tmul]

/-- On a negative crossing the coefficient of `y` of the lower strand in the curved differential
is the multiplication map, with sign plus. -/
theorem yification_negative_lo (i : Fin (n - 1)) :
    constantPart (Fin n) _ (coeffDeriv _ (lo n i) ((TwistedAction.negative k n i).yification.D
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[k] ((((0 : MvPolynomial (Fin n) k),
        (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) :
          (negativeEH k n i).carrier))))) =
      (((1 : MvPolynomial (Fin n) k), 0) : (negativeEH k n i).carrier) := by
  refine (constantPart_coeffDeriv_yification _ _ _).trans
    ((TwistedActionSanity.negative_values i 0 _).1.trans ?_)
  exact Prod.ext ((mulMap_tmul k n i 1 1).trans (one_mul 1)) rfl

/-- The tautological operators are chain maps, commute with each other and with the variables `x`,
and their commutator with `y i` is `hTwo l (x i) (x' (σ i))`. -/
theorem tautological_relations (l m : ℕ) (i : Fin n) :
    T.yification.D * T.tautological l = T.tautological l * T.yification.D ∧
      T.tautological l * T.tautological m = T.tautological m * T.tautological l ∧
      Commute (scalarEnd (Fin n) (M.xl i)) (T.tautological l) ∧
      T.tautological l * coeffMulX M.carrier i - coeffMulX M.carrier i * T.tautological l =
        scalarEnd (Fin n) (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) :=
  ⟨(T.commute_tautological_D l).eq.symm, (T.commute_tautological l m).eq,
    T.commute_xl_tautological l i, T.tautological_mul_coeffMulX_sub l i⟩

/-- On the Rouquier complex of every braid `u 1 = 0`, so `F 1` is the sum of the partial
derivatives. -/
theorem tautological_one_rouquier (w : List (Fin (n - 1) × Bool)) :
    (rouquierAction k n w).tautological 1 = ∑ i, coeffDeriv (rouquierEH k n w).carrier i := by
  simp [TwistedAction.tautological, extensionClass,
    show (rouquierAction k n w).u 1 = 0 from TwistedActionSanity.word_u_one w]

/-- In particular `F 1` sends `y j ⊗ v` to `v`, with sign plus. -/
theorem tautological_one_rouquier_X (w : List (Fin (n - 1) × Bool)) (j : Fin n)
    (v : (rouquierEH k n w).carrier) :
    (rouquierAction k n w).tautological 1
        ((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  rw [tautological_one_X, show (rouquierAction k n w).u 1 = 0 from TwistedActionSanity.word_u_one w,
    LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]

/-! ### Actions with finitely many higher homotopies -/

/-- The twisted action that keeps the higher homotopies of index at most `N`. For `N = n` it is
the restriction to the generators of `A_w`. -/
def truncate {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    (N : ℕ) : TwistedAction M σ (N : ℕ∞) where
  ξ := T.ξ
  u l := if l ≤ N then T.u l else 0
  isTwistedAction :=
    { T.isTwistedAction with
      x_u := fun i l => by
        split
        · exact T.isTwistedAction.x_u i l
        · exact Commute.zero_right _
      y_u := fun i l => by
        split
        · exact T.isTwistedAction.y_u i l
        · exact Commute.zero_right _
      u_u := fun l m => by
        split <;> split
        · exact T.isTwistedAction.u_u l m
        all_goals first | exact Commute.zero_right _ | exact Commute.zero_left _
      u_ξ := fun l i => by
        split
        · exact T.isTwistedAction.u_ξ l i
        · exact Commute.zero_left _
      u_zero := by
        split
        · exact T.isTwistedAction.u_zero
        · rfl
      u_eq_zero := fun l hl => if_neg (not_le.mpr (Nat.cast_lt.mp hl))
      u_deg := fun _ => trivial
      d_u := fun l hl => by
        rw [if_pos (Nat.cast_le.mp hl)]
        exact T.isTwistedAction.d_u l le_top }
  hasBidegree_ξ := T.hasBidegree_ξ
  hasBidegree_u l := by
    split
    · exact T.hasBidegree_u l
    · exact BimoduleComplex.hasBidegree_zero

/-- For an action with the generators of `A_w` only, or with any bound, the operators within the
bound are chain maps. -/
theorem commute_tautological_D_of_le {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    {N : ℕ∞} (T : TwistedAction M σ N) {l : ℕ} (hl : (l : ℕ∞) ≤ N) :
    Commute (T.tautological l) T.yification.D := by
  classical
  have h := T.isTwistedAction
  refine commute_extensionClass_extensionDifferential id
    (fun i => (TwistedAction.commute_tautologicalCoeff (fun j => (h.x_d j).symm)
      (fun j => (h.y_d j).symm) l i).symm)
    (fun i j => (TwistedAction.commute_tautologicalCoeff (fun p => (h.x_ξ p j).symm)
      (fun p => (h.y_ξ p j).symm) l i).symm)
    (fun i => h.u_ξ l i) ?_
  rw [h.d_u l hl]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Forgetting the higher homotopies above `N` keeps the operators of index at most `N`; the
operators above it keep only their derivatives. -/
theorem tautological_truncate {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) (N l : ℕ) :
    (l ≤ N → (truncate T N).tautological l = T.tautological l) ∧
      (N < l → ∀ (p : MvPolynomial (Fin n) k) (v : M.carrier),
        (truncate T N).tautological l (p ⊗ₜ[k] v) =
          ∑ i, MvPolynomial.pderiv i p ⊗ₜ[k]
            hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i)) v) := by
  refine ⟨fun hl => ?_, fun hl p v => ?_⟩
  · have hu : (truncate T N).u l = T.u l := if_pos hl
    rw [TwistedAction.tautological, TwistedAction.tautological, hu]
  · have hu : (truncate T N).u l = 0 := if_neg (not_le.mpr hl)
    rw [TwistedAction.tautological, hu]
    simp [extensionClass, coeffDeriv, coeffEnd_tmul, scalarEnd_tmul]

/-- The Rouquier complex of a braid is a module over `A_w` itself, with `u k` for `k ≤ n`; its
operators `F k`, `k ≤ n`, are chain maps on the strict y-ification. -/
theorem rouquier_truncate (w : List (Fin (n - 1) × Bool)) {l : ℕ} (hl : l ≤ n) :
    Commute ((truncate (rouquierAction k n w) n).tautological l)
      (truncate (rouquierAction k n w) n).yification.D :=
  commute_tautological_D_of_le _ (Nat.cast_le.mpr hl)

end

end Soergel.YificationSanity
