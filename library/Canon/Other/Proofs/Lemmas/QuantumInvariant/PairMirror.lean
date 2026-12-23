import Canon.Other.Proofs.Lemmas.Knot.Cable.Symmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror

/-!
# The invariant of a pair read from a mirror image

At a root of unity complex conjugation inverts the variable and the constant `κ`, and fixes `η`.
So the mirror image of a diagram of a surgery link and a link reads the conjugate invariant.

## Main results

* `Canon.conj_bhmvKappa`: `κ` lies on the unit circle;
* `Canon.LinkDiagram.pairValue_mirror`: the conjugate invariant from the mirror image.
-/

noncomputable section

open LaurentPolynomial Finset
open scoped ComplexConjugate

namespace Canon

variable {p : ℕ} {a : ℂˣ}

/-- Conjugation inverts a root of unity. -/
theorem conj_val_eq_inv {n : ℕ} (ha : IsPrimitiveRoot (a : ℂ) n) (hn : n ≠ 0) :
    conj (a : ℂ) = (↑a⁻¹ : ℂ) := by
  rw [Units.val_inv_eq_inv_val, ← Complex.inv_eq_conj (ha.norm'_eq_one hn)]

/-- Conjugation of an evaluated polynomial evaluates at the inverse. -/
theorem conj_bracketEval {n : ℕ} (ha : IsPrimitiveRoot (a : ℂ) n) (hn : n ≠ 0) (P : ℤ[T;T⁻¹]) :
    conj (bracketEval a P) = bracketEval a⁻¹ P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T m c => simp [bracketEval, map_zpow₀, conj_val_eq_inv ha hn]

/-- The constant `η` is real. -/
theorem conj_so3Eta (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : p ≠ 0) :
    conj (LinkDiagram.so3Eta p a) = LinkDiagram.so3Eta p a := by
  simp only [LinkDiagram.so3Eta, map_div₀, map_sub, map_pow, map_inv₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, conj_val_eq_inv ha (by omega), Units.val_inv_eq_inv_val, inv_pow, inv_inv,
    neg_mul, div_neg, ← neg_div, neg_sub]

/-- The constant `κ` lies on the unit circle. -/
theorem conj_bhmvKappa (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    conj (LinkDiagram.bhmvKappa p a) = (LinkDiagram.bhmvKappa p a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have hg : conj (gaussPeriodSum (-a) p) = gaussPeriodSum (-a)⁻¹ p := by
    simp [gaussPeriodSum, map_zpow₀, conj_val_eq_inv ha (by omega : 2 * p ≠ 0)]
  have hs : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have h0 : ((Real.sqrt p : ℂ)) ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hs
    exact (by omega : p ≠ 0) (by exact_mod_cast hs.symm)
  rw [LinkDiagram.bhmvKappa_eq ha hp, map_div₀, map_mul, map_mul, map_zpow₀, Complex.conj_I,
    Complex.conj_ofReal, hg, conj_val_eq_inv ha (by omega), Units.val_inv_eq_inv_val, inv_zpow,
    div_mul_div_comm, mul_mul_mul_comm, gaussPeriodSum_mul_inv ha (by omega),
    mul_inv_cancel₀ (zpow_ne_zero _ a.ne_zero), one_mul]
  rw [div_eq_one_iff_eq (by simp [h0, Complex.I_ne_zero]), ← hs]
  ring_nf
  simp

/-- Negating a matrix, up to renumbering, negates the signature. -/
theorem IntegralForm.signature_eq_neg_of_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℤ} {B : Matrix m m ℤ} (e : n ≃ m)
    (h : ∀ i j, B (e i) (e j) = -A i j) : signature B = -signature A := by
  have hq : realForm B = (-realForm A).comp (LinearMap.funLeft ℝ ℝ e) := by
    refine QuadraticMap.ext fun v => ?_
    simp only [realForm_eq_dotProduct, QuadraticMap.comp_apply, neg_apply, dotProduct,
      Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
      LinearMap.funLeft_apply]
    refine (Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_).symm
    rw [h, Int.cast_neg]
    ring
  have hs : Function.Surjective (LinearMap.funLeft ℝ ℝ e) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ e.injective
  rw [signature, signature, hq, QuadraticForm.sigPos_comp_of_surjective _ _ hs,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hs, sigPos_neg, sigNeg_neg]
  ring

namespace LinkDiagram

variable {D : LinkDiagram} {κ : D.Component ≃ D.mirror.Component}

/-- A matching of the components that follows the visits matches those of the exchanged layers. -/
theorem componentAt_mirror
    (hκ : ∀ v, κ (D.componentAt v) = D.mirror.componentAt ((Symmetry.ofMirror D).visitMap v))
    (c : Fin D.numCrossings) (b : Bool) :
    D.mirror.componentAt (c, b) = κ (D.componentAt (c, !b)) := by
  rw [hκ]
  cases b <;> rfl

/-- Mirroring negates the linking matrix. -/
theorem doubledLinkingMatrix_mirror
    (hκ : ∀ v, κ (D.componentAt v) = D.mirror.componentAt ((Symmetry.ofMirror D).visitMap v))
    (x y : D.Component) :
    D.mirror.doubledLinkingMatrix (κ x) (κ y) = -D.doubledLinkingMatrix x y := by
  have h := componentAt_mirror hκ
  have hsign : ∀ c : Fin D.numCrossings, D.mirror.sign c = -D.sign c := fun c => by
    show (if (!D.isPositive c) = true then (1 : ℤ) else -1) = -(if D.isPositive c = true then 1 else -1)
    cases D.isPositive c <;> rfl
  rw [doubledLinkingMatrix, doubledLinkingMatrix, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun (c : Fin D.numCrossings) _ => ?_
  simp only [hsign, h, EmbeddingLike.apply_eq_iff_eq, Bool.not_true, Bool.not_false]
  rw [neg_mul]
  congr 2
  rw [add_comm]
  congr 1 <;> exact if_congr and_comm rfl rfl

/-- The invariant of a pair read from the mirror image is the complex conjugate. -/
theorem pairValue_mirror (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p)
    (hκ : ∀ v, κ (D.componentAt v) = D.mirror.componentAt ((Symmetry.ofMirror D).visitMap v))
    (S : Finset D.Component) :
    D.mirror.pairValue p a (S.map κ.toEmbedding) = conj (D.pairValue p a S) := by
  let e : S ≃ (S.map κ.toEmbedding : Finset D.mirror.Component) :=
    κ.subtypeEquiv fun x => by simp
  have hsig : D.mirror.subSignature (S.map κ.toEmbedding) = -D.subSignature S := by
    exact IntegralForm.signature_eq_neg_of_equiv e fun x y =>
      doubledLinkingMatrix_mirror hκ x.1 y.1
  have hbr : D.mirror.pairBracket p (S.map κ.toEmbedding) = invert (D.pairBracket p S) := by
    rw [pairBracket, pairBracket, map_sum]
    refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_).symm
    rw [map_mul, map_prod, ← e.prod_comp]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ => by
      simp [invert_unknotColourValue, Equiv.arrowCongr]) ?_
    have hc := (Symmetry.ofMirror D).coloredBracket_eq hκ fun x =>
      if h : x ∈ S then (bhmvColour p (c ⟨x, h⟩) : ℤ) else 1
    rw [if_pos rfl] at hc
    refine hc.symm.trans (congrArg D.mirror.coloredBracket ?_)
    funext y
    by_cases hy : κ.symm y ∈ S
    · rw [Function.comp_apply, dif_pos hy, dif_pos (by simpa using hy)]
      rfl
    · rw [Function.comp_apply, dif_neg hy, dif_neg (by simpa using hy)]
  have hinv : ∀ (z : ℤ), conj (bhmvKappa p a ^ z) = bhmvKappa p a ^ (-z) := fun z => by
    rw [map_zpow₀, conj_bhmvKappa ha hp, inv_zpow, zpow_neg]
  rw [pairValue, pairValue, hsig, hbr, Finset.card_map, bracketEval_invert, map_mul, map_mul,
    map_pow, conj_so3Eta ha (by omega), hinv, conj_bracketEval ha (by omega)]

end LinkDiagram

end Canon

end
