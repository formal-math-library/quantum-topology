import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Pi
import Canon.RepresentationTheory.Coxeter.Realization
import Canon.Soergel.FixedTensor
import Canon.Soergel.Rouquier

/-!
# Soergel bimodules and Rouquier complexes of a realization

For a realization of a Coxeter system on `h = kⁿ` over a field `k`, the ring `R = Sym(h*)` of
polynomial functions on `h` is the polynomial ring in the coordinate functions `x_1, …, x_n`, in
degree two, and a simple reflection `s` acts by `γ ↦ γ - ⟨α_s^∨, γ⟩ α_s` on linear forms. Soergel's
case is the geometric realization over `ℝ`, with `⟨α_s^∨, α_t⟩ = -2 cos (π / m_st)`; for a Weyl
group one also has the Cartan realizations, `QuantumGroup.CartanDatum.rootRealization`.

* `Soergel.rootReflection`: the action of a simple reflection on `R`.
* `Soergel.reflectionBimodule`: the bimodule `B_s = R ⊗_{R^s} R(1)`.
* `Soergel.cartanBottSamelson`: the Bott–Samelson bimodules.
* `Soergel.IsSoergelComplex`: the bounded complexes of Soergel bimodules.
* `Soergel.rouquierCartan`: the Rouquier complex of a word, with `B_s` in homological degree
  zero; other normalisations are its shifts by multiples of the exponent sum of the word.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

variable (k : Type) [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k))

/-- The root `α_s` as a polynomial: the linear form with the values of `α_s` at the coordinate
vectors as coefficients. -/
def rootPoly (s : B) : MvPolynomial (Fin n) k :=
  ∑ j, P.root s (Pi.single j 1) • X j

/-- The simple reflection `s` on the ring `R = Sym(h*)` of a realization on `h = kⁿ`, the
polynomial ring in the coordinate functions: the algebra endomorphism that sends a linear form
`γ` to `γ - ⟨α_s^∨, γ⟩ α_s`.

See more: jensen-2-braid-group p.8
See more: elias-williamson-soergel-calculus p.21
Convention: any realization on `kⁿ` over a field is allowed, as in the second source; the first takes the geometric one over `ℝ`, where `h` has the coroots as a basis and `⟨α_s^∨, α_t⟩ = -2 cos (π / m_st)`. -/
def rootReflection (s : B) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun j => X j - P.coroot s j • rootPoly k P s

theorem rootPoly_mem_polyPiece (s : B) : rootPoly k P s ∈ polyPiece k n 2 :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (X_mem_polyPiece k n j)

theorem isDegreePreserving_rootReflection (s : B) :
    IsDegreePreserving (rootReflection k P s) := by
  intro a f hf
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at hf ⊢
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rootReflection, aeval_monomial]
  have hg : ∀ j, IsWeightedHomogeneous (fun _ : Fin n => (2 : ℤ))
      (X j - P.coroot s j • rootPoly k P s : MvPolynomial (Fin n) k) 2 := fun j =>
    (mem_weightedHomogeneousSubmodule k _ _ _).1
      (sub_mem (X_mem_polyPiece k n j) (Submodule.smul_mem _ _ (rootPoly_mem_polyPiece k P s)))
  have hprod : IsWeightedHomogeneous (fun _ : Fin n => (2 : ℤ))
      (d.prod fun j e => (X j - P.coroot s j • rootPoly k P s : MvPolynomial (Fin n) k) ^ e)
      (∑ j ∈ d.support, d j • (2 : ℤ)) :=
    IsWeightedHomogeneous.prod _ _ _ fun j _ => (hg j).pow (d j)
  have ha : (∑ j ∈ d.support, d j • (2 : ℤ)) = a := by
    rw [← hf (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum]
  rw [← ha]
  exact hprod.C_mul _

/-- A simple reflection negates its root. -/
theorem rootReflection_rootPoly (s : B) :
    rootReflection k P s (rootPoly k P s) = -rootPoly k P s := by
  have hv : P.root s (P.coroot s) = ∑ j, P.root s (Pi.single j 1) * P.coroot s j := by
    conv_lhs => rw [pi_eq_sum_univ' (P.coroot s)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc rootReflection k P s (rootPoly k P s)
      = rootPoly k P s - (∑ j, P.root s (Pi.single j 1) * P.coroot s j) • rootPoly k P s := by
        conv_lhs => arg 2; rw [rootPoly]
        simp only [map_sum, map_smul, rootReflection, aeval_X, smul_sub, smul_smul,
          Finset.sum_sub_distrib, ← Finset.sum_smul]
        rfl
    _ = -rootPoly k P s := by
        rw [← hv, P.root_coroot, two_smul]
        abel

/-- Soergel's bimodule `B_s = R ⊗_{R^s} R(1)` of the simple reflection `s = s_i`, with `1 ⊗ 1` in
internal degree `-1`, in homological degree zero.

See more: jensen-2-braid-group p.8 -/
def reflectionBimodule (s : B) : BimoduleComplex k n :=
  fixedTensor (rootReflection k P s) (isDegreePreserving_rootReflection k P s)

/-- The multiplication `R ⊗ R → R` over the polynomials fixed by `s_i`. -/
def reflectionMul (s : B) :
    MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k P s)] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k :=
  (Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s))
    (S := MvPolynomial (Fin n) k)).toLinearMap.restrictScalars k

theorem reflectionMul_isHom (s : B) :
    (reflectionBimodule k P s).IsHom ((regular k n).shift (-1) 1) 1 (reflectionMul k P s) := by
  refine ⟨fun j => LinearMap.ext fun (t : MvPolynomial (Fin n) k ⊗[fixedPoly
      (rootReflection k P s)] MvPolynomial (Fin n) k) => ?_,
    fun j => LinearMap.ext fun (t : MvPolynomial (Fin n) k ⊗[fixedPoly
      (rootReflection k P s)] MvPolynomial (Fin n) k) => ?_,
    fun a b (t : MvPolynomial (Fin n) k ⊗[fixedPoly
      (rootReflection k P s)] MvPolynomial (Fin n) k) ht => ?_⟩
  · change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s))
        ((X j : MvPolynomial (Fin n) k) ⊗ₜ (1 : MvPolynomial (Fin n) k) * t) = X j * _
    rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    rfl
  · change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s))
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ (X j : MvPolynomial (Fin n) k) * t) = X j * _
    rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
    rfl
  · change t ∈ (if b = 0 then fixedTensorPiece (rootReflection k P s) (a + 1) else ⊥) at ht
    change reflectionMul k P s t ∈
      (if b + 1 - 1 = 0 then polyPiece k n (a - -1) else ⊥)
    rw [show b + 1 - 1 = b by ring, show a - -1 = a + 1 by ring]
    by_cases hb : b = 0
    · simp only [hb, if_true] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
        change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k P s)) (f ⊗ₜ g) ∈ _
        rw [Algebra.TensorProduct.lmul'_apply_tmul]
        have := mul_mem_polyPiece k n p (a + 1 - p) f g hf hg
        rwa [show p + (a + 1 - p) = a + 1 by ring] at this
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
      simp [ht]

/-- The element `α_s ⊗ 1 + 1 ⊗ α_s` of `R ⊗ R` over the fixed polynomials. -/
def rootUnitElement (s : B) :
    MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k P s)] MvPolynomial (Fin n) k :=
  rootPoly k P s ⊗ₜ 1 + 1 ⊗ₜ rootPoly k P s

/-- A fixed polynomial may be moved through the tensor sign. -/
theorem fixed_tmul_one {s : B} {u : MvPolynomial (Fin n) k}
    (hu : u ∈ fixedPoly (rootReflection k P s)) :
    u ⊗ₜ[fixedPoly (rootReflection k P s)] (1 : MvPolynomial (Fin n) k) = 1 ⊗ₜ u := by
  have h := TensorProduct.smul_tmul (R := fixedPoly (rootReflection k P s))
    (⟨u, hu⟩ : fixedPoly (rootReflection k P s)) (1 : MvPolynomial (Fin n) k)
    (1 : MvPolynomial (Fin n) k)
  have h1 : (⟨u, hu⟩ : fixedPoly (rootReflection k P s)) • (1 : MvPolynomial (Fin n) k) = u :=
    mul_one u
  rwa [h1] at h

variable [CharZero k]

/-- The element `α ⊗ 1 + 1 ⊗ α` is central: both actions of a variable agree on it. -/
theorem X_tmul_one_mul_rootUnitElement (s : B) (j : Fin n) :
    ((X j : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)] 1) *
        rootUnitElement k P s =
      (1 ⊗ₜ X j) * rootUnitElement k P s := by
  let c : k := P.coroot s j / 2
  let α : MvPolynomial (Fin n) k := rootPoly k P s
  let u : MvPolynomial (Fin n) k := X j - c • α
  have hα' : rootReflection k P s α = -α := rootReflection_rootPoly k P s
  have hu : u ∈ fixedPoly (rootReflection k P s) := by
    simp only [u]
    rw [mem_fixedPoly, map_sub, map_smul, hα', rootReflection, aeval_X, smul_neg,
      show P.coroot s j = c + c by simp only [c]; ring, add_smul]
    abel
  have h2 : α * α ∈ fixedPoly (rootReflection k P s) := by
    rw [mem_fixedPoly, map_mul, hα', neg_mul_neg]
  have hX : (X j : MvPolynomial (Fin n) k) = u + c • α := (sub_add_cancel _ _).symm
  have hα : (α ⊗ₜ[fixedPoly (rootReflection k P s)] 1) * rootUnitElement k P s =
      (1 ⊗ₜ α) * rootUnitElement k P s := by
    simp only [rootUnitElement, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [show rootPoly k P s = α from rfl, fixed_tmul_one k P h2, add_comm]
  rw [hX, TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul,
    fixed_tmul_one k P hu, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc,
    smul_mul_assoc, hα]

/-- The map `R → R ⊗ R` over the fixed polynomials with `1 ↦ α ⊗ 1 + 1 ⊗ α`. -/
def reflectionUnit (s : B) :
    MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k P s)] MvPolynomial (Fin n) k where
  toFun f := (f ⊗ₜ[fixedPoly (rootReflection k P s)] 1) * rootUnitElement k P s
  map_add' f g := by rw [add_tmul, add_mul]
  map_smul' c f := by rw [← smul_tmul', smul_mul_assoc]; rfl

theorem reflectionUnit_isHom (s : B) :
    ((regular k n).shift 1 (-1)).IsHom (reflectionBimodule k P s) 1 (reflectionUnit k P s) := by
  refine ⟨fun j => LinearMap.ext fun (f : MvPolynomial (Fin n) k) => ?_,
    fun j => LinearMap.ext fun (f : MvPolynomial (Fin n) k) => ?_,
    fun a b (f : MvPolynomial (Fin n) k) hf => ?_⟩
  · change ((X j * f) ⊗ₜ[fixedPoly (rootReflection k P s)] (1 : MvPolynomial (Fin n) k)) * _ =
      (X j ⊗ₜ 1) * ((f ⊗ₜ 1) * _)
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · change ((X j * f) ⊗ₜ[fixedPoly (rootReflection k P s)] (1 : MvPolynomial (Fin n) k)) * _ =
      (1 ⊗ₜ X j) * ((f ⊗ₜ 1) * _)
    rw [mul_left_comm, ← X_tmul_one_mul_rootUnitElement, mul_left_comm, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · change f ∈ (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥) at hf
    change reflectionUnit k P s f ∈
      (if b + 1 = 0 then fixedTensorPiece (rootReflection k P s) (a + 1) else ⊥)
    rw [show b - -1 = b + 1 by ring] at hf
    by_cases hb : b + 1 = 0
    · simp only [hb, if_true] at hf ⊢
      change (f ⊗ₜ[fixedPoly (rootReflection k P s)] (1 : MvPolynomial (Fin n) k)) * _ ∈ _
      rw [rootUnitElement, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]
      refine add_mem ?_ ?_
      · refine Submodule.subset_span ⟨a + 1, _, 1, ?_, ?_, rfl⟩
        · have h := mul_mem_polyPiece k n (a - 1) 2 f (rootPoly k P s) hf
            (rootPoly_mem_polyPiece k P s)
          rwa [show a - 1 + 2 = a + 1 by ring] at h
        · rw [sub_self]
          exact one_mem_polyPiece k n
      · refine Submodule.subset_span ⟨a - 1, f, _, hf, ?_, rfl⟩
        rw [show a + 1 - (a - 1) = 2 by ring]
        exact rootPoly_mem_polyPiece k P s
    · simp only [hb, if_false, Submodule.mem_bot] at hf ⊢
      simp [hf]

/-- The Bott–Samelson bimodule of a list of simple reflections: the tensor product over `R` of
their bimodules `B_s`, in the order of the list; the empty list gives `R`.

See more: jensen-2-braid-group p.8 -/
def cartanBottSamelson (w : List B) : BimoduleComplex k n :=
  w.foldr (fun s M => BimoduleComplex.tensor (reflectionBimodule k P s) M) (regular k n)

/-- A bounded complex of Soergel bimodules: finitely many homological degrees are non-zero, and
the term in each homological degree `b` is, as a graded bimodule, a direct summand of a finite
direct sum of grading shifts of Bott–Samelson bimodules: there are homomorphisms to and from such
shifts, the composites adding up to the identity on that term.

See more: jensen-2-braid-group p.8
Convention: the complex is the bigraded record `Soergel.BimoduleComplex`; a direct summand is given by maps `ι_t`, `π_t` with `∑ π_t ∘ ι_t` the identity on the term, the shifts placed in homological degree `b`. -/
def IsSoergelComplex (M : BimoduleComplex k n) : Prop :=
  (∃ N : ℕ, ∀ a b : ℤ, (N : ℤ) < |b| → M.piece a b = ⊥) ∧
    ∀ b : ℤ, ∃ (r : ℕ) (w : Fin r → List B) (m : Fin r → ℤ)
      (ι : ∀ t, M.carrier →ₗ[k] ((cartanBottSamelson k P (w t)).shift (m t) b).carrier)
      (π : ∀ t, ((cartanBottSamelson k P (w t)).shift (m t) b).carrier →ₗ[k] M.carrier),
      (∀ t, M.IsHom ((cartanBottSamelson k P (w t)).shift (m t) b) 0 (ι t)) ∧
      (∀ t, ((cartanBottSamelson k P (w t)).shift (m t) b).IsHom M 0 (π t)) ∧
      ∀ a, ∀ x ∈ M.piece a b, ∑ t, π t (ι t x) = x

/-- The Rouquier complex `F_s = (B_s → R(1))` of a simple reflection, with `B_s` in homological
degree zero and the multiplication as differential. -/
def cartanPositive (s : B) : BimoduleComplex k n :=
  BimoduleComplex.cone (reflectionBimodule k P s) ((regular k n).shift (-1) 1)
    (reflectionMul k P s) (reflectionMul_isHom k P s)
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl (BimoduleComplex.shift_d_eq_zero _ _ _ rfl))

/-- The Rouquier complex `F_s⁻¹ = (R(-1) → B_s)`, with `B_s` in homological degree zero and the
differential `1 ↦ α_s ⊗ 1 + 1 ⊗ α_s`. -/
def cartanNegative (s : B) : BimoduleComplex k n :=
  BimoduleComplex.cone ((regular k n).shift 1 (-1)) (reflectionBimodule k P s)
    (reflectionUnit k P s) (reflectionUnit_isHom k P s)
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl)

/-- The Rouquier complex of a word in the letters `s^{±1}`: the tensor product over `R`, in the
order of the word, of `F_s = (B_s → R(1))` and `F_s⁻¹ = (R(-1) → B_s)`, with `B_s` in homological
degree zero in both; the empty word gives `R`.

See more: jensen-2-braid-group p.11
See more: libedinsky-gentle-intro-soergel p.23
Convention: sources differ on the map `R(-1) → B_s`, `1 ↦ ½ (α ⊗ 1 + 1 ⊗ α)` in the first and `1 ↦ α ⊗ 1 + 1 ⊗ α` in the second, which is used here; as `2` is invertible the complexes are isomorphic. A word lists pairs `(s, e)`, `(s, true)` standing for `s` and `(s, false)` for its inverse. -/
def rouquierCartan (w : List (B × Bool)) : BimoduleComplex k n :=
  w.foldr (fun x M => BimoduleComplex.tensor
    (if x.2 then cartanPositive k P x.1 else cartanNegative k P x.1) M) (regular k n)

end Soergel
