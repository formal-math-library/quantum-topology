import Mathlib.RingTheory.TensorProduct.Basic
import Canon.Soergel.Basic

/-!
# The bimodules `B_i`

For the `i`-th simple transposition `s_i` of the variables, `B_i` is the tensor product of two
copies of the polynomial ring over the subring of `s_i`-invariant polynomials, shifted so that
`1 ⊗ 1` has degree `-1`. It is defined here as a complex in homological degree zero,
`Soergel.soergel`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The lower of the two strands crossed by the `i`-th braid generator. -/
def lo (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩

/-- The upper of the two strands crossed by the `i`-th braid generator. -/
def hi (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩

/-- The action of the `i`-th simple transposition on polynomials, exchanging the two variables
`lo i` and `hi i`. -/
def swapVar (i : Fin (n - 1)) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.rename (Equiv.swap (lo n i) (hi n i))

/-- The subalgebra of polynomials invariant under the `i`-th simple transposition. -/
def invariants (i : Fin (n - 1)) : Subalgebra k (MvPolynomial (Fin n) k) :=
  AlgHom.equalizer (swapVar k n i) (AlgHom.id k (MvPolynomial (Fin n) k))

theorem mem_invariants (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k) :
    f ∈ invariants k n i ↔ swapVar k n i f = f := by
  rw [invariants, AlgHom.mem_equalizer]
  rfl

theorem rename_mem_polyPiece (e : Fin n → Fin n) (a : ℤ) (f : MvPolynomial (Fin n) k)
    (hf : f ∈ polyPiece k n a) : MvPolynomial.rename e f ∈ polyPiece k n a := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf ⊢
  rw [← f.support_sum_monomial_coeff, map_sum]
  simp_rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem proj_mem_invariants (i : Fin (n - 1)) (a : ℤ) (f : MvPolynomial (Fin n) k)
    (hf : f ∈ invariants k n i) :
    Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a f ∈ invariants k n i := by
  rw [mem_invariants] at hf ⊢
  have := Internal.proj_comm (polyPiece k n) (isInternal_polyPiece k n)
    (swapVar k n i).toLinearMap (fun a f hf => rename_mem_polyPiece k n _ a f hf) a f
  simp only [AlgHom.toLinearMap_apply] at this
  rw [← this, hf]

/-- The part of internal degree `a` of `R ⊗ R` over the invariants: the span of the pure tensors
of homogeneous polynomials whose degrees add up to `a`. -/
def soergelPiece (i : Fin (n - 1)) (a : ℤ) :
    Submodule k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  Submodule.span k {t | ∃ (p : ℤ) (f g : MvPolynomial (Fin n) k),
    f ∈ polyPiece k n p ∧ g ∈ polyPiece k n (a - p) ∧ f ⊗ₜ[invariants k n i] g = t}

/-- The canonical map from the tensor product over the ground ring to the tensor product over
the invariants. -/
def soergelQuot (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  TensorProduct.mapOfCompatibleSMul (invariants k n i) k k _ _

theorem soergelQuot_tmul (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) k) :
    soergelQuot k n i (f ⊗ₜ[k] g) = f ⊗ₜ[invariants k n i] g := rfl

theorem soergelQuot_surjective (i : Fin (n - 1)) : Function.Surjective (soergelQuot k n i) :=
  TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _

/-- The homogeneous relations defining the tensor product over the invariants. -/
def soergelRelHom (i : Fin (n - 1)) : Set (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :=
  {t | ∃ (e p q : ℤ) (s f g : MvPolynomial (Fin n) k), s ∈ invariants k n i ∧
    s ∈ polyPiece k n e ∧ f ∈ polyPiece k n p ∧ g ∈ polyPiece k n q ∧
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = t}

theorem rel_mem_span_soergelRelHom (i : Fin (n - 1)) (s f g : MvPolynomial (Fin n) k)
    (hs : s ∈ invariants k n i) :
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈ Submodule.span k (soergelRelHom k n i) := by
  -- first the case of a homogeneous invariant `s`
  have key : ∀ (e : ℤ) (s : MvPolynomial (Fin n) k), s ∈ invariants k n i → s ∈ polyPiece k n e →
      ∀ f g, (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈ Submodule.span k (soergelRelHom k n i) := by
    intro e s hs hse f g
    refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
      (motive := fun f => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
        Submodule.span k (soergelRelHom k n i)) ?_ ?_ ?_ f
    · simp
    · intro p f hf
      refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
        (motive := fun g => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
          Submodule.span k (soergelRelHom k n i)) ?_ ?_ ?_ g
      · simp
      · intro q g hg
        exact Submodule.subset_span ⟨e, p, q, s, f, g, hs, hse, hf, hg, rfl⟩
      · intro v w hv hw
        have : (s * f) ⊗ₜ[k] (v + w) - f ⊗ₜ[k] (s * (v + w)) =
            ((s * f) ⊗ₜ[k] v - f ⊗ₜ[k] (s * v)) + ((s * f) ⊗ₜ[k] w - f ⊗ₜ[k] (s * w)) := by
          rw [mul_add, tmul_add, tmul_add]; abel
        rw [this]; exact add_mem hv hw
    · intro v w hv hw
      have : (s * (v + w)) ⊗ₜ[k] g - (v + w) ⊗ₜ[k] (s * g) =
          ((s * v) ⊗ₜ[k] g - v ⊗ₜ[k] (s * g)) + ((s * w) ⊗ₜ[k] g - w ⊗ₜ[k] (s * g)) := by
        rw [mul_add, add_tmul, add_tmul]; abel
      rw [this]; exact add_mem hv hw
  obtain ⟨F, hF⟩ := Internal.exists_finset_sum_proj (polyPiece k n) (isInternal_polyPiece k n) s
  have : (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = ∑ a ∈ F,
      ((Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * f) ⊗ₜ[k] g -
        f ⊗ₜ[k] (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * g)) := by
    rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, ← hF]
  rw [this]
  refine Submodule.sum_mem _ fun a _ => ?_
  exact key a _ (proj_mem_invariants k n i a s hs) (Internal.proj_mem _ _ a s) f g

theorem ker_soergelQuot (i : Fin (n - 1)) :
    LinearMap.ker (soergelQuot k n i) = Submodule.span k (soergelRelHom k n i) := by
  apply le_antisymm
  · -- an additive map back to the quotient by the relations
    let K := Submodule.span k (soergelRelHom k n i)
    let β : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+
        (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) ⧸ K :=
      { toFun := fun f =>
          { toFun := fun g => K.mkQ (f ⊗ₜ[k] g)
            map_zero' := by simp
            map_add' := fun x y => by simp [tmul_add] }
        map_zero' := by ext g; simp
        map_add' := fun x y => by ext g; simp [add_tmul] }
    have hβ : ∀ (r : invariants k n i) (f g : MvPolynomial (Fin n) k),
        β (r • f) g = β f (r • g) := by
      intro r f g
      change K.mkQ ((r • f) ⊗ₜ[k] g) = K.mkQ (f ⊗ₜ[k] (r • g))
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact rel_mem_span_soergelRelHom k n i r.1 f g r.2
    let ψ := TensorProduct.liftAddHom β hβ
    have hψ : ∀ t, ψ (soergelQuot k n i t) = K.mkQ t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    have := hψ t
    rw [ht, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero K).mp this.symm
  · rw [Submodule.span_le]
    rintro _ ⟨e, p, q, s, f, g, hs, -, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, soergelQuot_tmul, soergelQuot_tmul]
    have h1 : s * f = (⟨s, hs⟩ : invariants k n i) • f := rfl
    have h2 : s * g = (⟨s, hs⟩ : invariants k n i) • g := rfl
    rw [h1, h2, TensorProduct.smul_tmul, sub_self]

theorem soergelRelHom_mem (i : Fin (n - 1)) :
    ∀ t ∈ soergelRelHom k n i, ∃ c : ℤ, t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) c := by
  rintro _ ⟨e, p, q, s, f, g, -, hs, hf, hg, rfl⟩
  have hmul : ∀ (a b : ℤ) (u v : MvPolynomial (Fin n) k), u ∈ polyPiece k n a →
      v ∈ polyPiece k n b → u * v ∈ polyPiece k n (a + b) := by
    intro a b u v hu hv
    rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hu hv ⊢
    exact hu.mul hv
  refine ⟨e + p + q, sub_mem ?_ ?_⟩
  · refine Submodule.subset_span ⟨e + p, s * f, g, hmul e p s f hs hf, ?_, rfl⟩
    rwa [show e + p + q - (e + p) = q by ring]
  · refine Submodule.subset_span ⟨p, f, s * g, hf, ?_, rfl⟩
    rw [show e + p + q - p = e + q by ring]
    exact hmul e q s g hs hg

theorem soergelPiece_eq_map (i : Fin (n - 1)) (a : ℤ) :
    soergelPiece k n i a =
      (Internal.tensorPiece (polyPiece k n) (polyPiece k n) a).map (soergelQuot k n i) := by
  rw [Internal.tensorPiece, Submodule.map_span, soergelPiece]
  congr 1
  ext t
  constructor
  · rintro ⟨p, f, g, hf, hg, rfl⟩
    exact ⟨f ⊗ₜ[k] g, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
    exact ⟨p, f, g, hf, hg, rfl⟩

theorem isInternal_soergelPiece (i : Fin (n - 1)) : DirectSum.IsInternal (soergelPiece k n i) := by
  have h := Internal.isInternal_map_of_span _
    (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n) (isInternal_polyPiece k n))
    (soergelQuot k n i) (soergelQuot_surjective k n i) (soergelRelHom k n i)
    (ker_soergelQuot k n i) (soergelRelHom_mem k n i)
  have heq : soergelPiece k n i = fun a =>
      (Internal.tensorPiece (polyPiece k n) (polyPiece k n) a).map (soergelQuot k n i) :=
    funext (soergelPiece_eq_map k n i)
  rw [heq]
  exact h

/-- The bimodule `B_i`: the tensor product of two copies of the polynomial ring over the
subring of polynomials invariant under the transposition of the variables `lo i` and `hi i`,
graded so that `1 ⊗ 1` has internal degree `-1`, placed in homological degree zero with zero
differential.

See more: elias-hogancamp-torus-link-homology p.17
See more: hogancamp-mellit-torus-link-homology p.8
Convention: `i : Fin (n - 1)` stands for the transposition of the `i`-th and `(i + 1)`-st variables, counted from zero. -/
def soergel (i : Fin (n - 1)) : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k
  xl j := LinearMap.mulLeft k (MvPolynomial.X j ⊗ₜ[invariants k n i] 1)
  xr j := LinearMap.mulLeft k (1 ⊗ₜ[invariants k n i] MvPolynomial.X j)
  xl_comm j l := by ext t; simp [mul_left_comm]
  xr_comm j l := by ext t; simp [mul_left_comm]
  xl_xr_comm j l := by ext t; simp [mul_left_comm]
  piece a b := if b = 0 then soergelPiece k n i (a + 1) else ⊥
  isInternal := Internal.isInternal_slice (fun a => soergelPiece k n i (a + 1))
    (Internal.isInternal_comp_equiv (soergelPiece k n i) (isInternal_soergelPiece k n i)
      (Equiv.addRight 1)) 0
  xl_mem j a b t ht := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
        rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        refine Submodule.subset_span ⟨p + 2, _, g, X_mul_mem_polyPiece k n j p f hf, ?_, rfl⟩
        rwa [show a + 2 + 1 - (p + 2) = a + 1 - p by ring]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
      simp [ht]
  xr_mem j a b t ht := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
        rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        refine Submodule.subset_span ⟨p, f, _, hf, ?_, rfl⟩
        rw [show a + 2 + 1 - p = a + 1 - p + 2 by ring]
        exact X_mul_mem_polyPiece k n j _ g hg
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
      simp [ht]
  d := 0
  d_xl j := by simp
  d_xr j := by simp
  d_mem a b m hm := by simp
  d_comp_d := by simp

end Soergel
