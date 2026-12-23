import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Soergel.Basic

/-!
# The bimodule `R ⊗ R` over the polynomials fixed by an automorphism

For an endomorphism `σ` of the polynomial ring `R = k[x_1, …, x_n]` that preserves the internal
degree, the tensor product of two copies of `R` over the subring of the polynomials fixed by `σ`
is a graded bimodule. Shifted so that `1 ⊗ 1` has degree `-1` and placed in homological degree
zero, it is `Soergel.fixedTensor`. For `σ` the exchange of two neighbouring variables it is the
bimodule `Soergel.soergel`; for a simple reflection it is the bimodule `B_s` of Soergel.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- An algebra endomorphism of the polynomial ring preserves the internal degree. -/
def IsDegreePreserving (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) : Prop :=
  ∀ a f, f ∈ polyPiece k n a → σ f ∈ polyPiece k n a

/-- The subalgebra of the polynomials fixed by `σ`. -/
abbrev fixedPoly (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    Subalgebra k (MvPolynomial (Fin n) k) :=
  AlgHom.equalizer σ (AlgHom.id k (MvPolynomial (Fin n) k))

variable {σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k}

theorem mem_fixedPoly {f : MvPolynomial (Fin n) k} : f ∈ fixedPoly σ ↔ σ f = f :=
  Iff.rfl

/-- The homogeneous components of a fixed polynomial are fixed. -/
theorem proj_mem_fixedPoly (hσ : IsDegreePreserving σ) (a : ℤ) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ fixedPoly σ) :
    Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a f ∈ fixedPoly σ := by
  rw [mem_fixedPoly] at hf ⊢
  have := Internal.proj_comm (polyPiece k n) (isInternal_polyPiece k n) σ.toLinearMap
    (fun a f h => hσ a f h) a f
  simp only [AlgHom.toLinearMap_apply] at this
  rw [← this, hf]

variable (σ)

/-- The part of internal degree `a` of `R ⊗ R` over the fixed polynomials: the span of the pure
tensors of homogeneous polynomials whose degrees add up to `a`. -/
def fixedTensorPiece (a : ℤ) :
    Submodule k (MvPolynomial (Fin n) k ⊗[fixedPoly σ] MvPolynomial (Fin n) k) :=
  Submodule.span k {t | ∃ (p : ℤ) (f g : MvPolynomial (Fin n) k),
    f ∈ polyPiece k n p ∧ g ∈ polyPiece k n (a - p) ∧ f ⊗ₜ[fixedPoly σ] g = t}

/-- The map to the tensor product over the fixed polynomials from the one over `k`. -/
def fixedTensorQuot :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[fixedPoly σ] MvPolynomial (Fin n) k :=
  TensorProduct.mapOfCompatibleSMul (fixedPoly σ) k k _ _

/-- The homogeneous relations that define the tensor product over the fixed polynomials. -/
def fixedTensorRel : Set (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :=
  {t | ∃ (e p q : ℤ) (s f g : MvPolynomial (Fin n) k), s ∈ fixedPoly σ ∧
    s ∈ polyPiece k n e ∧ f ∈ polyPiece k n p ∧ g ∈ polyPiece k n q ∧
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = t}

variable {σ}

/-- Every relation is a combination of the homogeneous ones. -/
theorem rel_mem_span_fixedTensorRel (hσ : IsDegreePreserving σ) (s f g : MvPolynomial (Fin n) k)
    (hs : s ∈ fixedPoly σ) :
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈ Submodule.span k (fixedTensorRel σ) := by
  have key : ∀ (e : ℤ) (s : MvPolynomial (Fin n) k), s ∈ fixedPoly σ → s ∈ polyPiece k n e →
      ∀ f g, (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈ Submodule.span k (fixedTensorRel σ) := by
    intro e s hs hse f g
    refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
      (motive := fun f => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
        Submodule.span k (fixedTensorRel σ)) ?_ ?_ ?_ f
    · simp
    · intro p f hf
      refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
        (motive := fun g => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
          Submodule.span k (fixedTensorRel σ)) ?_ ?_ ?_ g
      · simp
      · intro q g hg
        exact Submodule.subset_span ⟨e, p, q, s, f, g, hs, hse, hf, hg, rfl⟩
      · intro v w hv hw
        convert add_mem hv hw using 1
        rw [mul_add, tmul_add, tmul_add]
        abel
    · intro v w hv hw
      convert add_mem hv hw using 1
      rw [mul_add, add_tmul, add_tmul]
      abel
  obtain ⟨F, hF⟩ :=
    Internal.exists_finset_sum_proj (polyPiece k n) (isInternal_polyPiece k n) s
  have hsum : (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = ∑ a ∈ F,
      ((Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * f) ⊗ₜ[k] g -
        f ⊗ₜ[k] (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * g)) := by
    rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, ← hF]
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ =>
    key a _ (proj_mem_fixedPoly hσ a hs) (Internal.proj_mem _ _ a s) f g

/-- The kernel of `fixedTensorQuot` is spanned by the homogeneous relations. -/
theorem ker_fixedTensorQuot (hσ : IsDegreePreserving σ) :
    LinearMap.ker (fixedTensorQuot σ) = Submodule.span k (fixedTensorRel σ) := by
  let K := Submodule.span k (fixedTensorRel σ)
  apply le_antisymm
  · let β : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+
        (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) ⧸ K :=
      { toFun := fun f =>
          { toFun := fun g => K.mkQ (f ⊗ₜ[k] g)
            map_zero' := by simp
            map_add' := fun x y => by simp [tmul_add] }
        map_zero' := by ext g; simp
        map_add' := fun x y => by ext g; simp [add_tmul] }
    have hβ : ∀ (r : fixedPoly σ) (f g : MvPolynomial (Fin n) k),
        β (r • f) g = β f (r • g) := by
      intro r f g
      change K.mkQ ((r • f) ⊗ₜ[k] g) = K.mkQ (f ⊗ₜ[k] (r • g))
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact rel_mem_span_fixedTensorRel hσ r.1 f g r.2
    let ψ := TensorProduct.liftAddHom β hβ
    have hψ : ∀ t, ψ (fixedTensorQuot σ t) = K.mkQ t := by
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
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    change ((⟨s, hs⟩ : fixedPoly σ) • f) ⊗ₜ[fixedPoly σ] g =
      f ⊗ₜ[fixedPoly σ] ((⟨s, hs⟩ : fixedPoly σ) • g)
    exact TensorProduct.smul_tmul _ _ _

/-- The pieces of `R ⊗ R` over the fixed polynomials form an internal direct sum. -/
theorem isInternal_fixedTensorPiece (hσ : IsDegreePreserving σ) :
    DirectSum.IsInternal (fixedTensorPiece σ) := by
  have hhom : ∀ t ∈ fixedTensorRel σ,
      ∃ c : ℤ, t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) c := by
    rintro _ ⟨e, p, q, s, f, g, -, hs, hf, hg, rfl⟩
    refine ⟨e + p + q, sub_mem ?_ ?_⟩
    · refine Submodule.subset_span ⟨e + p, s * f, g, mul_mem_polyPiece k n e p s f hs hf, ?_, rfl⟩
      rwa [show e + p + q - (e + p) = q by ring]
    · refine Submodule.subset_span ⟨p, f, s * g, hf, ?_, rfl⟩
      rw [show e + p + q - p = e + q by ring]
      exact mul_mem_polyPiece k n e q s g hs hg
  have h := Internal.isInternal_map_of_span _
    (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n) (isInternal_polyPiece k n))
    (fixedTensorQuot σ) (TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _)
    (fixedTensorRel σ) (ker_fixedTensorQuot hσ) hhom
  have heq : fixedTensorPiece σ = fun a =>
      (Internal.tensorPiece (polyPiece k n) (polyPiece k n) a).map (fixedTensorQuot σ) := by
    funext a
    rw [Internal.tensorPiece, Submodule.map_span, fixedTensorPiece]
    congr 1
    ext t
    constructor
    · rintro ⟨p, f, g, hf, hg, rfl⟩
      exact ⟨f ⊗ₜ[k] g, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
      exact ⟨p, f, g, hf, hg, rfl⟩
  rw [heq]
  exact h

/-- The graded bimodule `R ⊗ R(1)` over the polynomials fixed by the degree-preserving
endomorphism `σ` of `R`, with `1 ⊗ 1` in internal degree `-1`, in homological degree zero with
zero differential. For a simple reflection `σ` it is Soergel's bimodule `B_s`.

See more: jensen-2-braid-group p.8
Convention: `σ` is any algebra endomorphism preserving degrees, the source's case being a simple reflection; `(1)` lowers degrees by one, so `1 ⊗ 1` has degree `-1`. -/
def fixedTensor (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hσ : IsDegreePreserving σ) : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k ⊗[fixedPoly σ] MvPolynomial (Fin n) k
  xl j := LinearMap.mulLeft k (MvPolynomial.X j ⊗ₜ[fixedPoly σ] 1)
  xr j := LinearMap.mulLeft k (1 ⊗ₜ[fixedPoly σ] MvPolynomial.X j)
  xl_comm j l := by ext t; simp [mul_left_comm]
  xr_comm j l := by ext t; simp [mul_left_comm]
  xl_xr_comm j l := by ext t; simp [mul_left_comm]
  piece a b := if b = 0 then fixedTensorPiece σ (a + 1) else ⊥
  isInternal := Internal.isInternal_slice (fun a => fixedTensorPiece σ (a + 1))
    (Internal.isInternal_comp_equiv (fixedTensorPiece σ) (isInternal_fixedTensorPiece hσ)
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
