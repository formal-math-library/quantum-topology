import Canon.StandardForms.AnySize.Algebras.Proofs.Balanced
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The zigzag of an algebra and its opposite

Let `A` be an algebra.  As a bimodule, `A ⊗ A` receives on the middle the three fold product of
`A`, its opposite and `A` from either side, once as the unit of the duality between `A` and its
opposite tensored with `A` and once as `A` tensored with the counit.  The product of the two over
the middle algebra is `A` again.

## Main results

* `StandardForms.AnySize.Algebras.exists_zigzag_equiv`: the isomorphism.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace StandardForms.AnySize.Algebras

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]
  {L M N Z : Type u} [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
  {r : L →ₗ[k] M →ₗ[k] L} {l : M →ₗ[k] N →ₗ[k] N} {c : L →ₗ[k] N →ₗ[k] Z}
  (u : A →ₗ[k] A →ₗ[k] L) (v : A →ₗ[k] A →ₗ[k] N) (w : A →ₗ[k] A →ₗ[k] A →ₗ[k] M)

/-- A property that holds on the values of a pairing whose linearisation is surjective and passes
to sums holds everywhere. -/
theorem forall_of_pairing {P : L → Prop} (hu : Function.Surjective (TensorProduct.lift u))
    (zero : P 0) (tmul : ∀ x a, P (u x a)) (add : ∀ z z', P z → P z' → P (z + z')) (z : L) :
    P z := by
  obtain ⟨t, rfl⟩ := hu z
  induction t using TensorProduct.induction_on with
  | zero => simpa using zero
  | tmul x a => simpa using tmul x a
  | add p q hp hq => simpa using add _ _ hp hq

/-- The product of two elementary tensors over the middle algebra depends only on `a y x s`. -/
theorem zigzag_tmul_eq (h : IsBalanced r l c)
    (hr : ∀ x a p q t, r (u x a) (w p q t) = u (q * x * p) (a * t))
    (hl : ∀ p q t s y, l (w p q t) (v s y) = v (p * s) (t * y * q)) (x a s y : A) :
    c (u x a) (v s y) = c (u 1 (a * y * x * s)) (v 1 1) := by
  -- move `x ⊗ a` to the right and the result back to the left
  calc c (u x a) (v s y) = c (u 1 1) (v s (a * y * x)) := by
        rw [← one_mul a, ← mul_one x, ← one_mul (x * 1), ← mul_assoc,
          show u (1 * x * 1) (1 * a) = r (u 1 1) (w 1 x a) by simp [hr], h.balanced, hl]
        simp [mul_assoc]
    _ = c (u s (a * y * x)) (v 1 1) := by
        rw [show v s (a * y * x) = l (w s 1 (a * y * x)) (v 1 1) by simp [hl], ← h.balanced, hr]
        simp
    _ = c (u 1 1) (v 1 (a * y * x * s)) := by
        rw [show u s (a * y * x) = r (u 1 1) (w 1 s (a * y * x)) by simp [hr], h.balanced, hl]
        simp [mul_assoc]
    _ = c (u 1 (a * y * x * s)) (v 1 1) := by
        rw [show v (1 : A) (a * y * x * s) = l (w 1 1 (a * y * x * s)) (v 1 1) by simp [hl],
          ← h.balanced, hr]
        simp

/-- If `L` and `N` are `A ⊗ A` with the actions of `M = A ⊗ A ⊗ A` (the middle factor opposite)
of the unit and the counit of the duality of `A` with its opposite, whiskered by `A`, then their
product over `M` is `A`, by `(x ⊗ a) ⊗ (s ⊗ y) ↦ a y x s`. -/
theorem exists_zigzag_equiv (h : IsBalanced r l c)
    (hu : Function.Bijective (TensorProduct.lift u))
    (hv : Function.Bijective (TensorProduct.lift v))
    (hw : Submodule.span k (Set.range fun p : A × A × A => w p.1 p.2.1 p.2.2) = ⊤)
    (hr : ∀ x a p q t, r (u x a) (w p q t) = u (q * x * p) (a * t))
    (hl : ∀ p q t s y, l (w p q t) (v s y) = v (p * s) (t * y * q)) :
    ∃ e : A ≃ₗ[k] Z, ∀ x a s y, e (a * y * x * s) = c (u x a) (v s y) := by
  let U := LinearEquiv.ofBijective (TensorProduct.lift u) hu
  let V := LinearEquiv.ofBijective (TensorProduct.lift v) hv
  let φ : TensorProduct k A A →ₗ[k] TensorProduct k A A →ₗ[k] A :=
    TensorProduct.lift <| LinearMap.mk₂ k
      (fun x a => TensorProduct.lift (LinearMap.mk₂ k (fun s y => a * y * x * s)
        (fun s s' y => by simp [mul_add]) (fun b s y => by simp [mul_assoc])
        (fun s y y' => by simp [mul_add, add_mul]) (fun b s y => by simp [mul_assoc])))
      (fun x x' a => TensorProduct.ext' fun s y => by simp [mul_add, add_mul])
      (fun b x a => TensorProduct.ext' fun s y => by simp)
      (fun x a a' => TensorProduct.ext' fun s y => by simp [add_mul])
      (fun b x a => TensorProduct.ext' fun s y => by simp)
  let F : L →ₗ[k] N →ₗ[k] A := φ.compl₁₂ U.symm.toLinearMap V.symm.toLinearMap
  have hF : ∀ x a s y, F (u x a) (v s y) = a * y * x * s := fun x a s y => by
    have e₁ : U.symm (u x a) = x ⊗ₜ[k] a := U.symm_apply_eq.2 (TensorProduct.lift.tmul x a).symm
    have e₂ : V.symm (v s y) = s ⊗ₜ[k] y := V.symm_apply_eq.2 (TensorProduct.lift.tmul s y).symm
    simp [F, φ, e₁, e₂]
  have hbal : ∀ m b n, F (r m b) n = F m (l b n) := by
    intro m b n
    refine forall_of_pairing u (P := fun m => F (r m b) n = F m (l b n)) hu.surjective (by simp)
      (fun x a => ?_) (fun p q hp hq => by simp only [map_add, LinearMap.add_apply, hp, hq]) m
    refine forall_of_pairing v (P := fun n => F (r (u x a) b) n = F (u x a) (l b n)) hv.surjective
      (by simp) (fun s y => ?_) (fun p q hp hq => by simp only [map_add, hp, hq]) n
    have hb : b ∈ Submodule.span k (Set.range fun p : A × A × A => w p.1 p.2.1 p.2.2) :=
      hw ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨⟨p, q, t⟩, rfl⟩ := hp
      rw [hr, hl, hF, hF]
      simp [mul_assoc]
    | zero => simp
    | add p q _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul b p _ hp => simp only [map_smul, LinearMap.smul_apply, hp]
  let g : A →ₗ[k] Z := c.flip (v 1 1) ∘ₗ u 1
  have key : ∀ x a s y, c (u x a) (v s y) = g (a * y * x * s) := zigzag_tmul_eq u v w h hr hl
  refine ⟨LinearEquiv.ofLinearMap g (h.lift F hbal) (h.hom_ext fun m n => ?_)
    (LinearMap.ext fun a => ?_),
    fun x a s y => (key x a s y).symm⟩
  · rw [LinearMap.comp_apply, IsBalanced.lift_apply, LinearMap.id_apply]
    refine forall_of_pairing u (P := fun m => g (F m n) = c m n) hu.surjective (by simp)
      (fun x a => ?_) (fun p q hp hq => by simp only [map_add, LinearMap.add_apply, hp, hq]) m
    refine forall_of_pairing v (P := fun n => g (F (u x a) n) = c (u x a) n) hv.surjective
      (by simp) (fun s y => ?_) (fun p q hp hq => by simp only [map_add, hp, hq]) n
    rw [hF, key]
  · simp [g, hF]

end StandardForms.AnySize.Algebras
