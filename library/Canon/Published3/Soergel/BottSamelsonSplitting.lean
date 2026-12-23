import Canon.Soergel.Bimodule
import Canon.Lemmas.Soergel.Demazure
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The bimodule `B_i` as a left and as a right module

Over the polynomials that are invariant under the transposition of `x_i` and `x_(i+1)` the
polynomial ring `R` has the basis `1`, `x_i`. Hence the tensor product of two copies of `R` over the
invariants, which is the bimodule `B_i` without its shift, has a basis with two elements over either
of the factors.

## Main definitions

* `Published3.Soergel.leftSplitting k n i`: the isomorphism `(f, g) ↦ f ⊗ 1 + g ⊗ x_i` of graded
  left modules.
* `Published3.Soergel.rightSplitting k n i`: the isomorphism `(f, g) ↦ 1 ⊗ f + x_i ⊗ g` of graded
  right modules.
-/

open TensorProduct

namespace Published3.Soergel

open _root_.Soergel

/-- An injective linear map that carries the pieces of one grading into those of another one
reflects membership in the pieces. -/
theorem mem_of_map_mem {k V W ι : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [DecidableEq ι] {P : ι → Submodule k V} {Q : ι → Submodule k W}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) {f : V →ₗ[k] W}
    (hf : Function.Injective f) (h : ∀ a, ∀ v ∈ P a, f v ∈ Q a) {a : ι} {v : V} (hv : f v ∈ Q a) :
    v ∈ P a := by
  have h1 : Internal.proj Q hQ a ∘ₗ f = f ∘ₗ Internal.proj P hP a := by
    refine Internal.ext_of_isInternal P hP fun b w hw => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hab : a = b
    · subst hab
      rw [Internal.proj_of_mem P hP hw, Internal.proj_of_mem Q hQ (h a w hw)]
    · rw [Internal.proj_of_mem_ne P hP hab hw, Internal.proj_of_mem_ne Q hQ hab (h b w hw),
        map_zero]
  have h2 := LinearMap.congr_fun h1 v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Internal.proj_of_mem Q hQ hv] at h2
  rw [hf h2]
  exact Internal.proj_mem P hP a v

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

theorem lo_ne_hi : lo n i ≠ hi n i := by
  simp [lo, hi]

/-- `f + g x_i` for two polynomials `f`, `g` that are invariant under the transposition of `x_i` and
`x_(i+1)`. -/
noncomputable def invariantsSum :
    invariants k n i × invariants k n i →ₗ[invariants k n i] MvPolynomial (Fin n) k where
  toFun p :=
    (p.1 : MvPolynomial (Fin n) k) + (p.2 : MvPolynomial (Fin n) k) * MvPolynomial.X (lo n i)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Subalgebra.coe_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Subalgebra.coe_mul, RingHom.id_apply,
      Subalgebra.smul_def]
    ring

theorem invariantsSum_apply (p : invariants k n i × invariants k n i) :
    invariantsSum k n i p =
      (p.1 : MvPolynomial (Fin n) k) + (p.2 : MvPolynomial (Fin n) k) * MvPolynomial.X (lo n i) :=
  rfl

/-- Every polynomial is `f + g x_i` for exactly one pair of invariant polynomials. -/
theorem invariantsSum_bijective : Function.Bijective (invariantsSum k n i) := by
  have hd : ∀ p, demazure (lo n i) (hi n i) (invariantsSum k n i p) = p.2 := fun p => by
    rw [invariantsSum_apply, map_add,
      demazure_of_invariant (lo_ne_hi n i) ((mem_invariants k n i _).mp p.1.2),
      demazure_invariant_mul (lo_ne_hi n i) ((mem_invariants k n i _).mp p.2.2),
      demazure_X_left (lo_ne_hi n i), mul_one, zero_add]
  constructor
  · intro p q h
    have h2 : p.2 = q.2 := Subtype.ext (by rw [← hd p, ← hd q, h])
    refine Prod.ext (Subtype.ext ?_) h2
    rw [invariantsSum_apply, invariantsSum_apply, h2] at h
    exact add_right_cancel h
  · intro f
    exact ⟨(⟨f - demazure (lo n i) (hi n i) f * MvPolynomial.X (lo n i),
        (mem_invariants k n i _).mpr (rename_swap_sub_demazure_mul_X (lo_ne_hi n i) f)⟩,
      ⟨demazure (lo n i) (hi n i) f,
        (mem_invariants k n i _).mpr (rename_swap_demazure (lo_ne_hi n i) f)⟩), sub_add_cancel _ _⟩

/-- The element `f ⊗ 1 + g ⊗ x_i` of `B_i`, for two polynomials `f`, `g`. -/
noncomputable def leftSum :
    MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[MvPolynomial (Fin n) k]
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k where
  toFun p := p.1 ⊗ₜ 1 + p.2 ⊗ₜ MvPolynomial.X (lo n i)
  map_add' p q := by
    rw [Prod.fst_add, Prod.snd_add, add_tmul, add_tmul]
    abel
  map_smul' c p := by
    rw [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_tmul', smul_tmul']

theorem leftSum_bijective : Function.Bijective (leftSum k n i) := by
  let R := MvPolynomial (Fin n) k
  let A := invariants k n i
  let e : (R × R) ≃ₗ[R] R ⊗[A] R :=
    ((TensorProduct.AlgebraTensorModule.rid A R R).symm.prodCongr
      (TensorProduct.AlgebraTensorModule.rid A R R).symm) ≪≫ₗ
      (TensorProduct.prodRight A R R A A).symm ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
        (LinearEquiv.ofBijective _ (invariantsSum_bijective k n i)))
  have he : ∀ p, leftSum k n i p = e p := by
    intro p
    have h1 : (TensorProduct.prodRight A R R A A).symm (p.1 ⊗ₜ[A] (1 : A), p.2 ⊗ₜ[A] (1 : A)) =
        p.1 ⊗ₜ[A] ((1 : A), (0 : A)) + p.2 ⊗ₜ[A] ((0 : A), (1 : A)) := by
      rw [LinearEquiv.symm_apply_eq, map_add, TensorProduct.prodRight_tmul,
        TensorProduct.prodRight_tmul, tmul_zero, tmul_zero, Prod.mk_add_mk, add_zero, zero_add]
    change _ = (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
        (LinearEquiv.ofBijective _ (invariantsSum_bijective k n i)))
          ((TensorProduct.prodRight A R R A A).symm (p.1 ⊗ₜ[A] (1 : A), p.2 ⊗ₜ[A] (1 : A)))
    rw [h1, map_add, TensorProduct.AlgebraTensorModule.congr_tmul,
      TensorProduct.AlgebraTensorModule.congr_tmul]
    simp [leftSum, invariantsSum_apply]
  have : (leftSum k n i : R × R → R ⊗[A] R) = e := funext he
  rw [this]
  exact e.bijective

theorem leftSum_apply (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    leftSum k n i p = p.1 ⊗ₜ 1 + p.2 ⊗ₜ MvPolynomial.X (lo n i) :=
  rfl

theorem leftSum_mem_soergelPiece (a : ℤ) (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k)
    (hp : p ∈ (polyPiece k n a).prod (polyPiece k n (a - 2))) :
    leftSum k n i p ∈ soergelPiece k n i a := by
  rw [leftSum_apply]
  refine add_mem (Submodule.subset_span ⟨a, p.1, 1, hp.1, ?_, rfl⟩)
    (Submodule.subset_span ⟨a - 2, p.2, MvPolynomial.X (lo n i), hp.2, ?_, rfl⟩)
  · rw [sub_self]
    exact one_mem_polyPiece k n
  · rw [sub_sub_cancel]
    exact X_mem_polyPiece k n _

/-- The left coordinates of the homogeneous elements of `B_i`, with `1 ⊗ 1` in degree zero. -/
theorem leftSum_mem_soergelPiece_iff (a : ℤ) (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    leftSum k n i p ∈ soergelPiece k n i a ↔
      p.1 ∈ polyPiece k n a ∧ p.2 ∈ polyPiece k n (a - 2) := by
  refine ⟨fun hp => ?_, fun hp => leftSum_mem_soergelPiece k n i a p hp⟩
  have hP : DirectSum.IsInternal fun a => (polyPiece k n a).prod (polyPiece k n (a - 2)) :=
    Internal.isInternal_prod _ _ (isInternal_polyPiece k n)
      (Internal.isInternal_comp_equiv _ (isInternal_polyPiece k n) (Equiv.subRight 2))
  exact mem_of_map_mem hP (isInternal_soergelPiece k n i) (f := (leftSum k n i).restrictScalars k)
    (leftSum_bijective k n i).1 (leftSum_mem_soergelPiece k n i) hp

/-- The action of the polynomials on the right factor of `B_i`. -/
noncomputable abbrev rightModule :
    Module (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  Algebra.TensorProduct.rightAlgebra.toModule

/-- The element `1 ⊗ f + x_i ⊗ g` of `B_i`, for two polynomials `f`, `g`. -/
noncomputable def rightSum :
    letI := rightModule k n i
    MvPolynomial (Fin n) k × MvPolynomial (Fin n) k →ₗ[MvPolynomial (Fin n) k]
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  letI := rightModule k n i
  { toFun := fun p => 1 ⊗ₜ p.1 + MvPolynomial.X (lo n i) ⊗ₜ p.2
    map_add' := fun p q => by
      rw [Prod.fst_add, Prod.snd_add, tmul_add, tmul_add]
      abel
    map_smul' := fun c p => by
      change _ = (1 ⊗ₜ c) * (1 ⊗ₜ p.1 + MvPolynomial.X (lo n i) ⊗ₜ p.2)
      rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul]
      rfl }

theorem rightSum_eq (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    rightSum k n i p = TensorProduct.comm (invariants k n i) (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k) (leftSum k n i p) :=
  (map_add (TensorProduct.comm (invariants k n i) (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (p.1 ⊗ₜ 1) (p.2 ⊗ₜ MvPolynomial.X (lo n i))).symm

theorem rightSum_bijective : Function.Bijective (rightSum k n i) := by
  rw [funext (rightSum_eq k n i)]
  exact (TensorProduct.comm _ _ _).bijective.comp (leftSum_bijective k n i)

/-- The right coordinates of the homogeneous elements of `B_i`, with `1 ⊗ 1` in degree zero. -/
theorem rightSum_mem_soergelPiece_iff (a : ℤ)
    (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    rightSum k n i p ∈ soergelPiece k n i a ↔
      p.1 ∈ polyPiece k n a ∧ p.2 ∈ polyPiece k n (a - 2) := by
  have hc : ∀ t ∈ soergelPiece k n i a,
      TensorProduct.comm (invariants k n i) (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) t ∈
        soergelPiece k n i a := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
      exact Submodule.subset_span ⟨a - p, g, f, hg, by rwa [sub_sub_cancel], rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      exact ((TensorProduct.comm (invariants k n i) (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k)).restrictScalars k).map_smul c x ▸ Submodule.smul_mem _ c hx
  rw [← leftSum_mem_soergelPiece_iff, rightSum_eq]
  refine ⟨fun h => ?_, hc _⟩
  have h := hc _ h
  rwa [TensorProduct.comm_comm] at h

/-- **The bimodule `B_i` as a graded left module.** The tensor product of two copies of the
polynomial ring `R` over the polynomials invariant under the transposition of `x_i` and `x_(i+1)` is
a free left module of rank two with basis `1 ⊗ 1`, `1 ⊗ x_i`: every element is `f ⊗ 1 + g ⊗ x_i` for
exactly one pair of polynomials `f`, `g`. The basis elements have the degrees `-1` and `1`, so that
this is an isomorphism of graded left modules from `R{-1} ⊕ R{1}`.

See more: elias-khovanov-diagrammatics-soergel p.8
See more: khovanov-triply-graded p.3 -/
noncomputable def leftSplitting :
    {e : (MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
        MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k //
      ∀ (a : ℤ) (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
        e u ∈ (soergel k n i).piece a 0 ↔
          u.1 ∈ polyPiece k n (a + 1) ∧ u.2 ∈ polyPiece k n (a - 1)} :=
  ⟨LinearEquiv.ofBijective (leftSum k n i) (leftSum_bijective k n i), fun a u =>
    (leftSum_mem_soergelPiece_iff k n i (a + 1) u).trans
      (by rw [show a + 1 - 2 = a - 1 by ring])⟩

/-- **The bimodule `B_i` as a graded right module.** The tensor product of two copies of the
polynomial ring `R` over the polynomials invariant under the transposition of `x_i` and `x_(i+1)` is
a free right module of rank two with basis `1 ⊗ 1`, `x_i ⊗ 1`: every element is `1 ⊗ f + x_i ⊗ g`
for exactly one pair of polynomials `f`, `g`. The basis elements have the degrees `-1` and `1`, so that
this is an isomorphism of graded right modules from `R{-1} ⊕ R{1}`.

See more: elias-khovanov-diagrammatics-soergel p.8
See more: khovanov-triply-graded p.3 -/
noncomputable def rightSplitting :
    letI := rightModule k n i
    {e : (MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
        MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k //
      ∀ (a : ℤ) (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k),
        e u ∈ (soergel k n i).piece a 0 ↔
          u.1 ∈ polyPiece k n (a + 1) ∧ u.2 ∈ polyPiece k n (a - 1)} :=
  letI := rightModule k n i
  ⟨LinearEquiv.ofBijective (rightSum k n i) (rightSum_bijective k n i), fun a u =>
    (rightSum_mem_soergelPiece_iff k n i (a + 1) u).trans
      (by rw [show a + 1 - 2 = a - 1 by ring])⟩

end Published3.Soergel
