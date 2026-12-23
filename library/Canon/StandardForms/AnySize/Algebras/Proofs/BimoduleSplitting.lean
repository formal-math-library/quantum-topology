import Canon.StandardForms.AnySize.Algebras.Proofs.Balanced
import Canon.Frobenius.Separable

/-!
# Bimodules that are retracts of free bimodules

A bimodule `X` over algebras `R` and `R'` is split when it is a retract of `R ⊗ V ⊗ R'` for a
space `V`.  Splittings pass to retracts of finite powers and to relative tensor products with a
bimodule that has a finite dual basis on the right; an algebra that is split as a bimodule over
itself is separable.

## Main definitions and results

* `StandardForms.AnySize.Algebras.BimoduleSplitting l r`: a splitting.
* `StandardForms.AnySize.Algebras.BimoduleSplitting.retract`: retracts of finite powers.
* `StandardForms.AnySize.Algebras.BimoduleSplitting.tensor`: relative tensor products.
* `StandardForms.AnySize.Algebras.BimoduleSplitting.isSeparableAlgebra`: split algebras are
  separable.
-/

universe u

open TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [CommRing k] {R R' X : Type u} [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [AddCommGroup X] [Module k X]

/-- The map `a ⊗ v ⊗ b ↦ a · gen v · b` out of a free bimodule. -/
def sandwich (l : R →ₗ[k] X →ₗ[k] X) (r : X →ₗ[k] R' →ₗ[k] X) {V : Type u} [AddCommGroup V]
    [Module k V] (gen : V →ₗ[k] X) : R ⊗[k] (V ⊗[k] R') →ₗ[k] X :=
  TensorProduct.lift (l.compl₂ (TensorProduct.lift (r ∘ₗ gen)))

/-- The sandwich on pure tensors. -/
@[simp]
theorem sandwich_tmul (l : R →ₗ[k] X →ₗ[k] X) (r : X →ₗ[k] R' →ₗ[k] X) {V : Type u} [AddCommGroup V]
    [Module k V] (gen : V →ₗ[k] X) (a : R) (v : V) (b : R') :
    sandwich l r gen (a ⊗ₜ (v ⊗ₜ b)) = l a (r (gen v) b) :=
  rfl

/-- Multiplication of the left factor of a free bimodule. -/
abbrev freeLeft (R' V : Type u) [AddCommGroup R'] [Module k R'] [AddCommGroup V] [Module k V]
    (a : R) : R ⊗[k] (V ⊗[k] R') →ₗ[k] R ⊗[k] (V ⊗[k] R') :=
  (LinearMap.mulLeft k a).rTensor _

/-- Multiplication of the right factor of a free bimodule. -/
abbrev freeRight (R V : Type u) [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (b : R') : R ⊗[k] (V ⊗[k] R') →ₗ[k] R ⊗[k] (V ⊗[k] R') :=
  ((LinearMap.mulRight k b).lTensor V).lTensor R

/-- A presentation of a bimodule, given by two bilinear actions, as a retract of a free
bimodule: a space of generators and an equivariant section of the map that they define. -/
structure BimoduleSplitting (l : R →ₗ[k] X →ₗ[k] X) (r : X →ₗ[k] R' →ₗ[k] X) where
  /-- The space of generators. -/
  V : Type u
  /-- The additive group structure of the generators. -/
  [addCommGroup : AddCommGroup V]
  /-- The module structure of the generators. -/
  [module : Module k V]
  /-- The generators. -/
  gen : V →ₗ[k] X
  /-- The section. -/
  sec : X →ₗ[k] R ⊗[k] (V ⊗[k] R')
  /-- The section respects the left action. -/
  sec_left : ∀ a x, sec (l a x) = freeLeft R' V a (sec x)
  /-- The section respects the right action. -/
  sec_right : ∀ b x, sec (r x b) = freeRight R V b (sec x)
  /-- The generators recover every element from its section. -/
  total : ∀ x, sandwich l r gen (sec x) = x

variable {l : R →ₗ[k] X →ₗ[k] X} {r : X →ₗ[k] R' →ₗ[k] X}

namespace BimoduleSplitting

instance (P : BimoduleSplitting l r) : AddCommGroup P.V := P.addCommGroup

instance (P : BimoduleSplitting l r) : Module k P.V := P.module

/-- A retract of a finite power of a split bimodule is split. -/
def retract (P : BimoduleSplitting l r) {Z : Type u} [AddCommGroup Z] [Module k Z]
    {lZ : R →ₗ[k] Z →ₗ[k] Z} {rZ : Z →ₗ[k] R' →ₗ[k] Z} {n : ℕ} (θ : Fin n → Z →ₗ[k] X)
    (ζ : Fin n → X →ₗ[k] Z) (hl : ∀ i a z, θ i (lZ a z) = l a (θ i z))
    (hr : ∀ i b z, θ i (rZ z b) = r (θ i z) b) (hl' : ∀ i a x, ζ i (l a x) = lZ a (ζ i x))
    (hr' : ∀ i b x, ζ i (r x b) = rZ (ζ i x) b) (h : ∀ z, ∑ i, ζ i (θ i z) = z) :
    BimoduleSplitting lZ rZ where
  V := Fin n → P.V
  gen := ∑ i, ζ i ∘ₗ P.gen ∘ₗ LinearMap.proj i
  sec := ∑ i, ((LinearMap.single k (fun _ => P.V) i).rTensor R').lTensor R ∘ₗ P.sec ∘ₗ θ i
  sec_left a z := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, hl, P.sec_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize P.sec (θ i z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' y => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  sec_right b z := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, hr, P.sec_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize P.sec (θ i z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v b' => simp
      | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]
  total z := by
    conv_rhs => rw [← h z]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← P.total (θ i z)]
    generalize P.sec (θ i z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v b =>
        simp [hl', hr', Pi.single_apply, apply_ite P.gen, apply_ite (ζ _), map_zero]
      | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]

/-- The relative tensor product of a split bimodule with one that has a finite dual basis on the
right is split. -/
def tensor (P : BimoduleSplitting l r) {R'' U W : Type u} [Ring R''] [Algebra k R'']
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {lU : R' →ₗ[k] U →ₗ[k] U} {rU : U →ₗ[k] R'' →ₗ[k] U} {lW : R →ₗ[k] W →ₗ[k] W}
    {rW : W →ₗ[k] R'' →ₗ[k] W} {c : X →ₗ[k] U →ₗ[k] W} (hc : IsBalanced r lU c)
    (hlW : ∀ a x u, lW a (c x u) = c (l a x) u) (hrW : ∀ b x u, rW (c x u) b = c x (rU u b))
    (hmul : ∀ a b u, lU (a * b) u = lU a (lU b u))
    {n : ℕ} (y : Fin n → U) (g : Fin n → U →ₗ[k] R'') (hg : ∀ i b u, g i (rU u b) = g i u * b)
    (hlr : ∀ a b u, lU a (rU u b) = rU (lU a u) b)
    (hy : ∀ u, ∑ i, rU (y i) (g i u) = u) :
    BimoduleSplitting lW rW :=
  let φ : Fin n → U →ₗ[k] R' →ₗ[k] R'' := fun i => lU.flip.compr₂ (g i)
  let f : X →ₗ[k] U →ₗ[k] R ⊗[k] ((Fin n → P.V) ⊗[k] R'') :=
    ∑ i, (LinearMap.lTensorHom R ∘ₗ TensorProduct.mapBilinear (RingHom.id k) P.V R'
      (Fin n → P.V) R'' (LinearMap.single k (fun _ => P.V) i) ∘ₗ φ i).flip ∘ₗ P.sec
  have hf : ∀ x u, f x u = ∑ i,
      (TensorProduct.map (LinearMap.single k (fun _ => P.V) i) (φ i u)).lTensor R (P.sec x) :=
    fun x u => by simp only [f, LinearMap.sum_apply]; rfl
  { V := Fin n → P.V
    gen := ∑ i, c.flip (y i) ∘ₗ P.gen ∘ₗ LinearMap.proj i
    sec := hc.lift f fun x a u => by
      rw [hf, hf, P.sec_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize P.sec x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a' z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v b' => simp [φ, hmul]
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
      | add s t hs ht => simp only [map_add, hs, ht]
    sec_left := fun a w => by
      induction w using hc.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x u =>
        rw [hlW, hc.lift_apply, hc.lift_apply, hf, hf, map_sum, P.sec_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        generalize P.sec x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a' z => simp
        | add s t hs ht => simp only [map_add, hs, ht]
    sec_right := fun b w => by
      induction w using hc.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
      | tmul x u =>
        rw [hrW, hc.lift_apply, hc.lift_apply, hf, hf, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        generalize P.sec x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a' z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul v b' => simp [φ, hlr, hg]
          | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
        | add s t hs ht => simp only [map_add, hs, ht]
    total := fun w => by
      induction w using hc.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x u =>
        rw [hc.lift_apply, hf, map_sum]
        conv_rhs => rw [← P.total x]
        generalize P.sec x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul v b =>
            rw [sandwich_tmul, ← hlW, hc.balanced, ← hy (lU b u)]
            have hgen : ∀ i, (∑ j, c.flip (y j) ∘ₗ P.gen ∘ₗ LinearMap.proj j)
                (LinearMap.single k (fun _ => P.V) i v) = c (P.gen v) (y i) := fun i => by
              rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
                simp [Pi.single_eq_of_ne hj]) (by simp)]
              simp
            simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, sandwich_tmul, hgen, hrW,
              φ, map_sum, LinearMap.compr₂_apply, LinearMap.flip_apply]
          | add s t hs ht =>
            simp only [tmul_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib, hs, ht]
        | add s t hs ht =>
          simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, hs, ht] }

end BimoduleSplitting

/-- An algebra that is a retract of a free bimodule over itself is separable. -/
theorem BimoduleSplitting.isSeparableAlgebra {l : R →ₗ[k] X →ₗ[k] X} {r : X →ₗ[k] R →ₗ[k] X}
    (P : BimoduleSplitting l r) (Φ : R ≃ₗ[k] X) (hl : ∀ a b, Φ (a * b) = l a (Φ b))
    (hr : ∀ a b, Φ (a * b) = r (Φ a) b) : Frobenius.IsSeparableAlgebra k R := by
  -- Multiply the generator into the left factor.
  let p : P.V →ₗ[k] R := Φ.symm.toLinearMap ∘ₗ P.gen
  let M : R ⊗[k] (P.V ⊗[k] R) →ₗ[k] R ⊗[k] R :=
    (TensorProduct.lift ((LinearMap.mul k R).compl₂ p)).rTensor R ∘ₗ
      (TensorProduct.assoc k R P.V R).symm.toLinearMap
  refine ⟨M (P.sec (Φ 1)), fun w => ?_, ?_⟩
  · have e₁ : ∀ t, M (freeLeft R P.V w t) = (w ⊗ₜ[k] (1 : R)) * M t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v b => simp [M, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
        | add s t hs ht => simp only [tmul_add, map_add, mul_add, hs, ht]
      | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    have e₂ : ∀ t, M (freeRight R P.V w t) = M t * ((1 : R) ⊗ₜ[k] w) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v b => simp [M, Algebra.TensorProduct.tmul_mul_tmul]
        | add s t hs ht => simp only [tmul_add, map_add, add_mul, hs, ht]
      | add s t hs ht => simp only [map_add, add_mul, hs, ht]
    rw [← e₁, ← e₂, ← P.sec_left, ← P.sec_right, ← hl, ← hr, mul_one, one_mul]
  · have e : ∀ t, LinearMap.mul' k R (M t) = Φ.symm (sandwich l r P.gen t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v b =>
          refine Φ.injective ?_
          rw [sandwich_tmul, Φ.apply_symm_apply]
          simp [M, p, mul_assoc, hl]
          rw [← hl (Φ.symm (P.gen v)) b, hr, Φ.apply_symm_apply]
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [e, P.total, Φ.symm_apply_apply]

end StandardForms.AnySize.Algebras
