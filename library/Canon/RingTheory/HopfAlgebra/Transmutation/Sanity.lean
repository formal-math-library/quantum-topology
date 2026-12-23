/-
Tests for the sandwich map and the adjoint action of a Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.Transmutation
import Canon.Hopf.Adjoint
import Canon.Hopf.DualBraided
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.Lemmas.Hopf.AntipodeUnique
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the sandwich map and the adjoint action

The sandwich map on elementary tensors; the adjoint action `ad a . x = a₍₁₎ x S(a₍₂₎)` in
Sweedler's notation; it makes the Hopf algebra a module over itself, fixes the unit up to the
counit, and is given by the counit when the Hopf algebra is commutative; in a group algebra a
group element acts by conjugation, which in the group algebra of the symmetric group on three
letters moves a transposition. It is the adjoint action `Hopf.adjoint` of the library, which
is stated over a commutative semiring of scalars.

The space `F`: it holds exactly the matrix coefficients, it is the whole dual of a
finite-dimensional Hopf algebra, and for the group algebra of the integers the coefficient of
the unit is outside it. The operators `y ⊗ 1` and `1 ⊗ y` on `F`: their values on matrix
coefficients, which determine them; the formulas `⟨y, f₍₁₎⟩ f₍₂₎` and `⟨γ⁻¹(y), f₍₂₎⟩ f₍₁₎`;
they are two commuting representations, under which evaluation at the unit is invariant; they
agree on a central element fixed by the antipode; translations of functions in a group algebra;
and Sweedler's four-dimensional Hopf algebra, where the antipode is not an involution and
`g ⊗ 1 ≠ 1 ⊗ g`.
-/

namespace HopfAlgebra.TransmutationSanity

open Coalgebra TensorProduct

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

/-- On an elementary tensor `a ⊗ b` the sandwich map is `x ↦ a * x * b`. -/
theorem sandwich_tmul (a b x : H) : sandwich (k := k) (a ⊗ₜ b) x = a * x * b := by
  simp [sandwich]

/-- The sandwich map is Mathlib's two-sided multiplication, which writes the second factor in the
opposite algebra. -/
theorem sandwich_tmul_eq_mulLeftRight (a b : H) :
    sandwich (a ⊗ₜ[k] b) = AlgHom.mulLeftRight k H (a ⊗ₜ MulOpposite.op b) := by
  ext x
  simp [sandwich_tmul]

/-- The sandwich maps of elementary tensors compose by multiplying the left factors in the
given order and the right factors in the opposite order. -/
theorem sandwich_tmul_comp (a b c d : H) :
    sandwich (k := k) (a ⊗ₜ b) ∘ₗ sandwich (k := k) (c ⊗ₜ d) =
      sandwich (k := k) ((a * c) ⊗ₜ (d * b)) := by
  ext x
  simp [sandwich_tmul, mul_assoc]

/-- In the group algebra of the symmetric group on three letters, the sandwich map of
`s ⊗ t`, for the transpositions `s = (0 1)` and `t = (1 2)`, sends `1` to `s * t`. -/
theorem sandwich_perm :
    sandwich (k := ℚ) (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ⊗ₜ
        MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ)) 1 =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1 := by
  rw [sandwich_tmul, mul_one, MonoidAlgebra.single_mul_single, mul_one]

/-- The same sandwich map sends the cycle `s * t` to the unit, `s (s t) t = 1`: both factors
act, one on each side. Multiplying the cycle by `s * t` on one side would give its square, and
with the two factors exchanged the value would be `t (s t) s = s * t`. -/
theorem sandwich_perm_cycle :
    sandwich (k := ℚ) (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ⊗ₜ
        MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ))
      (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1) = 1 := by
  rw [sandwich_tmul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.one_def]
  congr 1
  · decide
  · norm_num

/-- The adjoint action in Sweedler's notation: if the coproduct of `a` is `∑ i, l i ⊗ r i`,
then `ad a . x = ∑ i, l i * x * S (r i)`, with `S` the antipode. -/
theorem adjointAction_eq_sum {ι : Type*} (a x : H) (s : Finset ι) (l r : ι → H)
    (h : comul (R := k) a = ∑ i ∈ s, l i ⊗ₜ[k] r i) :
    adjointAction (k := k) a x = ∑ i ∈ s, l i * x * antipode k (r i) := by
  simp [adjointAction, h, map_sum, sandwich_tmul]

/-- The unit acts by the identity. -/
theorem adjointAction_one : adjointAction (k := k) (1 : H) = LinearMap.id := by
  ext x
  simp [adjointAction, sandwich_tmul, Algebra.TensorProduct.one_def]

/-- The adjoint action is an action: `ad (a * b) = ad a ∘ ad b`. -/
theorem adjointAction_mul (a b : H) :
    adjointAction (k := k) (a * b) = adjointAction a ∘ₗ adjointAction b := by
  ext x
  rw [adjointAction_eq_sum (a * b) x _ _ _ ((ℛ k a).mul (ℛ k b)).eq.symm, LinearMap.comp_apply,
    adjointAction_eq_sum b x _ _ _ (ℛ k b).eq.symm, adjointAction_eq_sum a _ _ _ _ (ℛ k a).eq.symm]
  simp [Finset.sum_product, Finset.mul_sum, Finset.sum_mul, mul_assoc, antipode_mul_antidistrib]

/-- The unit of the Hopf algebra is invariant: `ad a . 1 = ε(a) 1`, with `ε` the counit. -/
theorem adjointAction_apply_one (a : H) :
    adjointAction (k := k) a 1 = algebraMap k H (counit a) := by
  rw [adjointAction_eq_sum a 1 _ _ _ (ℛ k a).eq.symm]
  simp only [mul_one]
  exact sum_mul_antipode_eq_algebraMap_counit (ℛ k a)

/-- In a commutative Hopf algebra the adjoint action is given by the counit:
`ad a . x = ε(a) x`. -/
theorem adjointAction_of_comm {A : Type*} [CommRing A] [HopfAlgebra k A] (a x : A) :
    adjointAction (k := k) a x = counit (R := k) a • x := by
  rw [adjointAction_eq_sum a x _ _ _ (ℛ k a).eq.symm]
  have h := sum_mul_antipode_eq_algebraMap_counit (ℛ k a)
  calc ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * x * antipode k ((ℛ k a).right i)
      = x * ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * antipode k ((ℛ k a).right i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = counit (R := k) a • x := by rw [h, Algebra.smul_def, mul_comm]

/-- In a group algebra, a group element acts by conjugation: `ad g . h = g h g⁻¹`. -/
theorem adjointAction_single {G : Type*} [Group G] (g h : G) :
    adjointAction (k := k) (MonoidAlgebra.single g (1 : k)) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h * g⁻¹) 1 := by
  simp [adjointAction, sandwich_tmul]

/-- In the group algebra of the symmetric group on three letters, the cycle
`c = (0 1) (1 2)` sends the transposition `(0 1)` to the transposition `(1 2)`. -/
theorem adjointAction_perm :
    adjointAction (k := ℚ)
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) (1 : ℚ))
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1) =
      MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 := by
  rw [adjointAction_single]
  congr 1
  decide

/-- The adjoint action of that cycle does not fix the transposition `(0 1)`: the action is not
the one through the counit. -/
theorem adjointAction_perm_ne :
    adjointAction (k := ℚ)
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) (1 : ℚ))
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1) ≠
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := by
  rw [adjointAction_perm]
  intro h
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).1 h) (by decide)

/-- Link. The adjoint action is the adjoint action `Hopf.adjoint` of the library, which is
stated over a commutative semiring of scalars and applies the product map to the image of the
coproduct of `a` under `(b ↦ b * x) ⊗ S`: over a field the two bilinear maps are equal. -/
theorem adjointAction_eq_adjoint : adjointAction (k := k) (H := H) = Hopf.adjoint k := by
  ext a x
  have key : ∀ t : H ⊗[k] H, sandwich ((antipode k : H →ₗ[k] H).lTensor H t) x =
      LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k x) (antipode k) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [sandwich_tmul]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  exact key (comul a)

/-- The adjoint action respects the product (ii): `ad a . (x y) = ∑ (ad a₍₁₎ . x) (ad a₍₂₎ . y)`,
so that the Hopf algebra with its product is an algebra in the category of its modules. -/
theorem adjointAction_mul_right (a x y : H) :
    adjointAction (k := k) a (x * y) = ∑ i ∈ (ℛ k a).index,
      adjointAction (k := k) ((ℛ k a).left i) x * adjointAction (k := k) ((ℛ k a).right i) y := by
  simp only [adjointAction_eq_adjoint]
  exact Hopf.adjoint_mul_right a x y

/-- Link. These maps build the dual braided Hopf algebra `U` of a universal R-matrix
`R = ∑ a ⊗ b`: its action is `adjointAction`, and its antipode is
`x ↦ u⁻¹ * sandwich (∑ S b ⊗ a) (S x)`, with `u` the Drinfeld element. -/
theorem dualBraidedHopf_eq {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    (Hopf.dualBraidedHopf hR).1 = adjointAction (k := k) ∧
      ∀ x : H, (Hopf.dualBraidedHopf hR).2.2.2.2 x =
        Ring.inverse (Hopf.drinfeldElement k R) *
          sandwich ((antipode k : H →ₗ[k] H).rTensor H (TensorProduct.comm k H H R))
            (antipode k x) := by
  refine ⟨adjointAction_eq_adjoint.symm, fun x => ?_⟩
  change Hopf.dualBraidedAntipode R x = _
  simp only [Hopf.dualBraidedAntipode, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  congr 1
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  simp [map_sum, LinearMap.sum_apply, sandwich_tmul, antipode_mul_antidistrib, Finset.mul_sum]

section Sweedler

open Hopf Hopf.Sweedler

/-- In Sweedler's four-dimensional Hopf algebra, which is not cocommutative, `Δ x = x ⊗ g + 1 ⊗ x`
and `S x = g x`, and the adjoint action of `x` on the group-like `g` is
`x g S(g) + g S(x) = 2 x`. With the two legs of the coproduct exchanged the value would be
`g g S(x) + x g = 0`. -/
theorem adjointAction_sweedler_x_g :
    adjointAction (k := ℚ) (x : Sweedler ℚ) g = (2 : ℚ) • x := by
  rw [adjointAction_eq_sum (k := ℚ) x g Finset.univ ![x, 1] ![g, x]
    (by simp [Fin.sum_univ_two])]
  ext <;> simp [Fin.sum_univ_two]
  norm_num

end Sweedler

end HopfAlgebra.TransmutationSanity

namespace HopfAlgebra.CoendActionSanity

open Coalgebra TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

/-- A matrix coefficient belongs to `F`. -/
theorem matrixCoefficient_mem (X : FDRep k H) (v : X) (φ : Module.Dual k X) :
    X.matrixCoefficient (v ⊗ₜ φ) ∈ coendSpace k H :=
  mem_coendSpace.2 ⟨X, v, φ, by simp [FDRep.matrixCoefficient]⟩

/-- Every element of `F` is a matrix coefficient. -/
theorem exists_matrixCoefficient_eq (f : coendSpace k H) :
    ∃ (X : FDRep k H) (v : X) (φ : Module.Dual k X),
      X.matrixCoefficient (v ⊗ₜ φ) = (f : Module.Dual k H) := by
  obtain ⟨X, v, φ, h⟩ := mem_coendSpace.1 f.2
  exact ⟨X, v, φ, by rw [← h]; simp [FDRep.matrixCoefficient]⟩

/-- On a matrix coefficient `y ⊗ 1` lets `y` act on the vector. -/
theorem tensorOneAction_matrixCoefficient (X : FDRep k H) (y : H) (v : X)
    (φ : Module.Dual k X) :
    (tensorOneAction y ⟨_, matrixCoefficient_mem X v φ⟩ : Module.Dual k H) =
      X.matrixCoefficient (X.ρ y v ⊗ₜ φ) := by
  ext x
  simp [FDRep.matrixCoefficient, map_mul]

/-- On a matrix coefficient `1 ⊗ γ(z)` lets `z` act on the functional: `φ ↦ φ ∘ ρ(z)`. -/
theorem oneTensorAction_antipode_matrixCoefficient
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (X : FDRep k H) (z : H) (v : X)
    (φ : Module.Dual k X) :
    (oneTensorAction hS (antipode k z) ⟨_, matrixCoefficient_mem X v φ⟩ : Module.Dual k H) =
      X.matrixCoefficient (v ⊗ₜ (φ ∘ₗ X.ρ z)) := by
  ext x
  have hz : (antipodeEquiv hS).symm (antipode k z) = z :=
    (antipodeEquiv hS).symm_apply_apply z
  simp [FDRep.matrixCoefficient, map_mul, hz]

/-- `y ⊗ 1` is the only operator on `F` with these values on matrix coefficients. -/
theorem eq_tensorOneAction_of_matrixCoefficient (y : H) (T : Module.End k (coendSpace k H))
    (hT : ∀ (X : FDRep k H) (v : X) (φ : Module.Dual k X),
      (T ⟨_, matrixCoefficient_mem X v φ⟩ : Module.Dual k H) =
        X.matrixCoefficient (X.ρ y v ⊗ₜ φ)) :
    T = tensorOneAction y := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  obtain ⟨X, v, φ, h⟩ := exists_matrixCoefficient_eq f
  have hf : f = ⟨_, matrixCoefficient_mem X v φ⟩ := Subtype.ext h.symm
  rw [hf, hT, tensorOneAction_matrixCoefficient]

/-- `1 ⊗ γ(z)` is the only operator on `F` with these values on matrix coefficients. -/
theorem eq_oneTensorAction_antipode_of_matrixCoefficient
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (z : H)
    (T : Module.End k (coendSpace k H))
    (hT : ∀ (X : FDRep k H) (v : X) (φ : Module.Dual k X),
      (T ⟨_, matrixCoefficient_mem X v φ⟩ : Module.Dual k H) =
        X.matrixCoefficient (v ⊗ₜ (φ ∘ₗ X.ρ z))) :
    T = oneTensorAction hS (antipode k z) := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  obtain ⟨X, v, φ, h⟩ := exists_matrixCoefficient_eq f
  have hf : f = ⟨_, matrixCoefficient_mem X v φ⟩ := Subtype.ext h.symm
  rw [hf, hT, oneTensorAction_antipode_matrixCoefficient]

/-- `(y ⊗ 1) f = ⟨y, f₍₁₎⟩ f₍₂₎` for the coproduct of the coend, `f (x y) = ∑ f₍₁₎(y) f₍₂₎(x)`. -/
theorem tensorOneAction_eq_sum {ι : Type*} (s : Finset ι) (f : coendSpace k H)
    (f₁ f₂ : ι → Module.Dual k H)
    (hf : ∀ x y, (f : Module.Dual k H) (x * y) = ∑ i ∈ s, f₁ i y * f₂ i x) (y : H) :
    (tensorOneAction y f : Module.Dual k H) = ∑ i ∈ s, f₁ i y • f₂ i := by
  ext x
  simp [hf]

/-- `(1 ⊗ γ(z)) f = ⟨z, f₍₂₎⟩ f₍₁₎` for the coproduct of the coend. -/
theorem oneTensorAction_antipode_eq_sum (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    {ι : Type*} (s : Finset ι) (f : coendSpace k H) (f₁ f₂ : ι → Module.Dual k H)
    (hf : ∀ x y, (f : Module.Dual k H) (x * y) = ∑ i ∈ s, f₁ i y * f₂ i x) (z : H) :
    (oneTensorAction hS (antipode k z) f : Module.Dual k H) = ∑ i ∈ s, f₂ i z • f₁ i := by
  ext x
  have hz : (antipodeEquiv hS).symm (antipode k z) = z :=
    (antipodeEquiv hS).symm_apply_apply z
  simp [hf, hz, mul_comm]

/-- `(1 ⊗ y) f = ⟨γ⁻¹(y), f₍₂₎⟩ f₍₁₎` for the coproduct of the coend. -/
theorem oneTensorAction_eq_sum (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    {ι : Type*} (s : Finset ι) (f : coendSpace k H) (f₁ f₂ : ι → Module.Dual k H)
    (hf : ∀ x y, (f : Module.Dual k H) (x * y) = ∑ i ∈ s, f₁ i y * f₂ i x) (y : H) :
    (oneTensorAction hS y f : Module.Dual k H) =
      ∑ i ∈ s, f₂ i ((antipodeEquiv hS).symm y) • f₁ i := by
  obtain ⟨z, rfl⟩ := hS.2 y
  rw [oneTensorAction_antipode_eq_sum hS s f f₁ f₂ hf z]
  have hz : (antipodeEquiv hS).symm (antipode k z) = z :=
    (antipodeEquiv hS).symm_apply_apply z
  rw [hz]

/-- The operators `y ⊗ 1` form a representation of the algebra `H`. -/
theorem tensorOneAction_mul (y y' : H) :
    tensorOneAction (k := k) (y * y') = tensorOneAction y * tensorOneAction y' := by
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp [mul_assoc]

/-- The operator `1 ⊗ 1`, read as `y ⊗ 1` for `y = 1`, is the identity. -/
theorem tensorOneAction_one : tensorOneAction (k := k) (1 : H) = 1 := by
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp

/-- The operators `1 ⊗ y` form a representation of the algebra `H`. -/
theorem oneTensorAction_mul (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y y' : H) :
    oneTensorAction hS (y * y') = oneTensorAction hS y * oneTensorAction hS y' := by
  obtain ⟨z, rfl⟩ := hS.2 y
  obtain ⟨z', rfl⟩ := hS.2 y'
  have h (w : H) : (antipodeEquiv hS).symm (antipode k w) = w :=
    (antipodeEquiv hS).symm_apply_apply w
  have e : antipode k z * antipode k z' = antipode k (z' * z) :=
    (antipode_mul_antidistrib z' z).symm
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp [e, h, mul_assoc]

/-- The operator `1 ⊗ 1`, read as `1 ⊗ y` for `y = 1`, is the identity. -/
theorem oneTensorAction_one (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    oneTensorAction hS (1 : H) = 1 := by
  have h : (antipodeEquiv hS).symm 1 = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (antipode_one (R := k) (A := H)).symm
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp [h]

/-- The two families of operators commute with each other. -/
theorem tensorOneAction_mul_oneTensorAction
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y y' : H) :
    tensorOneAction y * oneTensorAction hS y' = oneTensorAction hS y' * tensorOneAction y := by
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp [mul_assoc]

/-- The evaluation `F → k`, `f ↦ f 1`, is invariant: for `Δ y = ∑ aᵢ ⊗ bᵢ` the operators
`(aᵢ ⊗ 1) (1 ⊗ bᵢ)` sum to the counit of `y` after evaluation. This is the `H`-linearity of the
evaluation `L ⊗ L∨ → k` that the action through `γ⁻¹` on `L∨` is chosen for. -/
theorem sum_tensorOneAction_oneTensorAction_apply_one
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y : H) {ι : Type*} (s : Finset ι)
    (a b : ι → H) (h : comul (R := k) y = ∑ i ∈ s, a i ⊗ₜ[k] b i) (f : coendSpace k H) :
    ∑ i ∈ s, (tensorOneAction (a i) (oneTensorAction hS (b i) f) : Module.Dual k H) 1 =
      counit (R := k) y * (f : Module.Dual k H) 1 := by
  have key : ∑ i ∈ s, (antipodeEquiv hS).symm (b i) * a i = algebraMap k H (counit y) := by
    apply hS.1
    have h1 := mul_antipode_rTensor_comul_apply (R := k) y
    rw [h, map_sum, map_sum] at h1
    have h2 (w : H) : antipode k ((antipodeEquiv hS).symm w) = w :=
      (antipodeEquiv hS).apply_symm_apply w
    have h3 : antipode k (algebraMap k H (counit y)) = algebraMap k H (counit y) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
    rw [map_sum, h3, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [antipode_mul_antidistrib, h2]
    simp
  calc ∑ i ∈ s, (tensorOneAction (a i) (oneTensorAction hS (b i) f) : Module.Dual k H) 1
      = (f : Module.Dual k H) (∑ i ∈ s, (antipodeEquiv hS).symm (b i) * a i) := by simp
    _ = counit (R := k) y * (f : Module.Dual k H) 1 := by
        rw [key, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- The listed example `T = ν ⊗ 1 = 1 ⊗ ν`: for a central element fixed by the antipode, such as
the ribbon element, the two operators agree. -/
theorem tensorOneAction_eq_oneTensorAction_of_central
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (ν : H) (hc : ∀ x, ν * x = x * ν)
    (hν : antipode k ν = ν) : tensorOneAction ν = oneTensorAction hS ν := by
  have h : (antipodeEquiv hS).symm ν = ν := by
    rw [LinearEquiv.symm_apply_eq]
    exact hν.symm
  refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
  simp [h, hc]

/-- For a finite-dimensional Hopf algebra `F` is the whole dual space: every linear form is a
matrix coefficient of the regular module. -/
theorem mem_coendSpace_of_finite {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (φ : Module.Dual k A) : φ ∈ coendSpace k A :=
  mem_coendSpace.2
    ⟨FDRep.mk A (Algebra.lmul k A), (1 : A), φ, LinearMap.ext fun z => by simp⟩

/-- For the group algebra of the integers the coefficient of the unit is a linear form outside
`F`: `F` is smaller than the dual space. An invertible operator on a finite-dimensional space
cannot move a vector `v` so that `φ` vanishes on all its positive powers applied to `v` and not
on `v` itself. -/
theorem coeff_one_notMem_coendSpace :
    Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∉
      coendSpace k (MonoidAlgebra k (Multiplicative ℤ)) := by
  intro h
  obtain ⟨X, v, φ, hX⟩ := mem_coendSpace.1 h
  set e : Multiplicative ℤ → MonoidAlgebra k (Multiplicative ℤ) :=
    fun g => MonoidAlgebra.single g 1 with he
  set t : Multiplicative ℤ := Multiplicative.ofAdd 1 with ht
  have hval (g : Multiplicative ℤ) : φ (X.ρ (e g) v) = if g = 1 then 1 else 0 := by
    have h1 := LinearMap.congr_fun hX (e g)
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
      LinearMap.applyₗ_apply_apply] at h1
    rw [h1]
    by_cases hg : g = 1 <;> simp [he, hg]
  let W : Submodule k X := Submodule.span k (Set.range fun n : ℕ => X.ρ (e (t ^ (n + 1))) v)
  have hmaps : ∀ x ∈ W, X.ρ (e t) x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine Submodule.subset_span ⟨n + 1, ?_⟩
      simp only [he, ← Module.End.mul_apply, ← map_mul, MonoidAlgebra.single_mul_single,
        ← pow_succ', mul_one]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have hinv : X.ρ (e t⁻¹) * X.ρ (e t) = 1 := by
    rw [← map_mul, he, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one]
  have hinj : Function.Injective (X.ρ (e t)) :=
    Function.LeftInverse.injective (g := X.ρ (e t⁻¹)) fun x => LinearMap.congr_fun hinv x
  have hsurj : Function.Surjective ((X.ρ (e t)).restrict hmaps) :=
    LinearMap.surjective_of_injective fun a b hab =>
      Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨w, hw⟩ := hsurj ⟨_, Submodule.subset_span ⟨0, rfl⟩⟩
  have hwv : (w : X) = v := hinj (by simpa using congrArg Subtype.val hw)
  have hzero : ∀ x ∈ W, φ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine (hval _).trans (if_neg fun hn => ?_)
      have := congrArg Multiplicative.toAdd hn
      simp [ht] at this
      omega
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have h1 := hzero _ w.2
  rw [hwv] at h1
  have h2 := hval 1
  simp [he, ← MonoidAlgebra.one_def, h1] at h2

/-- The equivalence `γ` satisfies the antipode identity `γ(x₍₁₎) x₍₂₎ = ε(x)`. -/
theorem mul_antipodeEquiv_rTensor_comul (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (x : H) :
    LinearMap.mul' k H ((antipodeEquiv hS).toLinearMap.rTensor H (comul x)) =
      algebraMap k H (counit x) :=
  mul_antipode_rTensor_comul_apply (R := k) x

/-- The equivalence `γ` is the only linear equivalence with the antipode identity
`e(x₍₁₎) x₍₂₎ = ε(x)`. -/
theorem eq_antipodeEquiv (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (e : H ≃ₗ[k] H)
    (he : ∀ x, LinearMap.mul' k H (e.toLinearMap.rTensor H (comul x)) =
      algebraMap k H (counit x)) : e = antipodeEquiv hS := by
  apply LinearEquiv.toLinearMap_injective
  refine Hopf.antipode_unique (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · simpa using he x
  · exact mul_antipode_lTensor_comul_apply (R := k) x

section GroupAlgebra

variable {G : Type*} [Group G]

/-- The antipode of a group algebra is bijective: it is an involution. -/
theorem antipode_monoidAlgebra_bijective :
    Function.Bijective (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) := by
  have h : (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) ∘ₗ antipode k =
      LinearMap.id := by
    ext g
    simp
  exact Function.bijective_iff_has_inverse.mpr
    ⟨antipode k, fun x => LinearMap.congr_fun h x, fun x => LinearMap.congr_fun h x⟩

/-- In a group algebra `γ⁻¹(g) = g⁻¹`. -/
theorem antipodeEquiv_symm_single (g : G) :
    (antipodeEquiv (antipode_monoidAlgebra_bijective (k := k) (G := G))).symm
      (MonoidAlgebra.single g 1) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [LinearEquiv.symm_apply_eq]
  simp [antipodeEquiv]

/-- In a group algebra `g ⊗ 1` translates a function on the group on the right. -/
theorem tensorOneAction_single (g h : G) (f : coendSpace k (MonoidAlgebra k G)) :
    (tensorOneAction (MonoidAlgebra.single g (1 : k)) f : Module.Dual k (MonoidAlgebra k G))
        (MonoidAlgebra.single h 1) =
      (f : Module.Dual k (MonoidAlgebra k G)) (MonoidAlgebra.single (h * g) 1) := by
  simp

/-- In a group algebra `1 ⊗ g` translates a function on the group on the left by `g⁻¹`. -/
theorem oneTensorAction_single (g h : G) (f : coendSpace k (MonoidAlgebra k G)) :
    (oneTensorAction antipode_monoidAlgebra_bijective (MonoidAlgebra.single g (1 : k)) f :
        Module.Dual k (MonoidAlgebra k G)) (MonoidAlgebra.single h 1) =
      (f : Module.Dual k (MonoidAlgebra k G)) (MonoidAlgebra.single (g⁻¹ * h) 1) := by
  simp [antipodeEquiv_symm_single]

end GroupAlgebra

/-- In the group algebra of the group of three letters' permutations, with `s = (0 1)` and
`t = (1 2)`, `1 ⊗ s` sends the coefficient of `s t` to a form with value `1` at `t`. -/
theorem oneTensorAction_perm :
    (oneTensorAction antipode_monoidAlgebra_bijective
        (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ))
        ⟨Finsupp.lapply ((Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 1 2) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap, mem_coendSpace_of_finite _⟩ :
        Module.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
      (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1) = 1 := by
  rw [oneTensorAction_single]
  simp

/-- Non-example of `ν ⊗ 1 = 1 ⊗ ν`: in the group algebra of the cyclic group of order three a
generator `g` is central but not fixed by the antipode, and `g ⊗ 1 ≠ 1 ⊗ g`. -/
theorem tensorOneAction_ne_oneTensorAction_zmod3 :
    tensorOneAction (k := ℚ)
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℚ)) ≠
      oneTensorAction antipode_monoidAlgebra_bijective
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) := by
  intro h
  have h1 := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h
    ⟨Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap,
      mem_coendSpace_of_finite _⟩))
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)
  rw [tensorOneAction_single, oneTensorAction_single] at h1
  have h2 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by
    decide
  simp [h2] at h1

/-- Example of `ν ⊗ 1 = 1 ⊗ ν`: in the group algebra of the group of order two the generator is
central and fixed by the antipode. -/
theorem tensorOneAction_eq_oneTensorAction_zmod2 :
    tensorOneAction (k := ℚ)
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) =
      oneTensorAction antipode_monoidAlgebra_bijective
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1) := by
  refine tensorOneAction_eq_oneTensorAction_of_central _ _ (fun x => mul_comm _ _) ?_
  rw [MonoidAlgebra.antipode_single]
  have h : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  simp [h]

section Sweedler

open Hopf Hopf.Sweedler

/-- The antipode of Sweedler's four-dimensional Hopf algebra is bijective: its fourth power is
the identity. -/
theorem antipode_sweedler_bijective :
    Function.Bijective (antipode ℚ : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun a => antipode ℚ (antipode ℚ (antipode ℚ a)), fun a => antipode_pow_four a,
      fun a => antipode_pow_four a⟩

/-- In Sweedler's Hopf algebra `γ(x) = gx`. -/
theorem antipodeEquiv_sweedler_x : antipodeEquiv antipode_sweedler_bijective x = gx :=
  antipode_x

/-- In Sweedler's Hopf algebra `γ⁻¹(x) = -gx`, which is not `γ(x) = gx`: the antipode is not an
involution, and the operators `1 ⊗ y` use its inverse. -/
theorem antipodeEquiv_symm_sweedler_x :
    (antipodeEquiv antipode_sweedler_bijective).symm x = -gx := by
  rw [LinearEquiv.symm_apply_eq]
  change x = antipode ℚ (-gx)
  rw [map_neg, antipode_gx, neg_neg]

/-- In Sweedler's Hopf algebra `(1 ⊗ x) f = -f(gx ·)`. -/
theorem oneTensorAction_sweedler_x (f : coendSpace ℚ (Sweedler ℚ)) (p : Sweedler ℚ) :
    (oneTensorAction antipode_sweedler_bijective x f : Module.Dual ℚ _) p =
      -(f : Module.Dual ℚ _) (gx * p) := by
  simp [antipodeEquiv_symm_sweedler_x]

/-- In Sweedler's Hopf algebra `(x ⊗ 1) f = f(· x)`, which differs from `f(x ·)`: for `f` the
coefficient of `gx`, the value of `(x ⊗ 1) f` at `g` is `f(g x) = 1`, while `f(x g) = -1`. -/
theorem tensorOneAction_sweedler_x_g :
    (tensorOneAction x ⟨(coeffGXLin : Module.Dual ℚ (Sweedler ℚ)),
      mem_coendSpace_of_finite _⟩ : Module.Dual ℚ (Sweedler ℚ)) g = 1 := by
  simp

/-- Non-example of `ν ⊗ 1 = 1 ⊗ ν`: the group-like `g` of Sweedler's Hopf algebra is fixed by the
antipode but not central, and `g ⊗ 1 ≠ 1 ⊗ g`. -/
theorem tensorOneAction_ne_oneTensorAction_sweedler_g :
    tensorOneAction (k := ℚ) (g : Sweedler ℚ) ≠ oneTensorAction antipode_sweedler_bijective g := by
  intro h
  have hg : (antipodeEquiv antipode_sweedler_bijective).symm g = g := by
    rw [LinearEquiv.symm_apply_eq]
    exact (antipode_g (R := ℚ)).symm
  have h1 := LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun h
    ⟨(coeffGXLin : Module.Dual ℚ (Sweedler ℚ)), mem_coendSpace_of_finite _⟩)) x
  simp [hg] at h1
  norm_num at h1

end Sweedler

end HopfAlgebra.CoendActionSanity
