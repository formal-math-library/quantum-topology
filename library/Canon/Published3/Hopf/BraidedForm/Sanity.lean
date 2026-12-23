import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Links3.Hopf.CyclicThreeLine
import Canon.Lemmas.Links3.Hopf.RibbonRep
import Canon.Lemmas.Links3.TensorCat.KreinDagger
import Canon.Lemmas.Links3.TensorCat.KreinDual
import Canon.Lemmas.QuantumGroup.IntegrableBraid
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.YangLee.FibonacciUnitary
import Canon.Published3.Hopf.BraidedForm
import Canon.Published3.Hopf.HopfStarAlgebra
import Canon.Published3.QuantumGroup.TauAntiautomorphism.Sanity
import Canon.QuantumGroup.Shapovalov
import Canon.TensorCat.UnitaryRibbon
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tests for Hermitian ribbon categories and for forms on the representations of a ribbon category

* `braidedForm_tmul`, `braidedForm_comm_eq_inner`, `conj_braidedForm`, `nondegenerate_braidedForm`:
  the values of the braided tensor product; for the flip it is Mathlib's inner product on `E ⊗ F`;
  it is hermitian up to the twist and non-degenerate if the two forms are.
* `isContravariant_braidedForm`, `unitary_braidMap`: over a Hopf *-algebra with a unitary R-matrix
  it is contravariant, and all the braidings are unitary.
* `isContravariant_shapovalov`: the `q`-Shapovalov form is contravariant for the antiautomorphism
  `τ` of the quantum group.
* `braidedForm_swap`: for hermitian forms the braidings in both directions are unitary.
* `isSymm_compl_iff`: a square root of the twist turns the forms into hermitian ones.
* `braidedForm_natBraiding_iff`: the braiding of the natural module of the quantum group of `gl₂` is
  unitary if and only if `|q| = 1`.
* `isUnitaryRibbon_iff`, `dagger_ribbonDim`, `norm_twist`: the unitary ribbon categories are the
  Hermitian ones with a positive trace; in a Hermitian one dimensions are real and twists have
  absolute value one. `isHermitianRibbon_fibonacci`, `isHermitianRibbon_kreinSpace`,
  `not_isUnitaryRibbon_kreinSpace`: examples, the second of which is not unitary.
* `isRibbonHermitian_iff`, `isRibbonHermitian_tensor`: the hermitian forms on the representations of
  a ribbon Hopf *-algebra with a unitary R-matrix, and their tensor products.
* `isRibbonHermitian_unit`, `isRibbonHermitian_characterModule`, `not_isRibbonHermitian_inner`,
  `not_isRibbonHermitian_zero`, `not_isRibbonHermitian_id`: forms on representations of dimension
  one.
-/

namespace Published3.BraidedFormSanity

open TensorProduct
open scoped InnerProductSpace

section Pairing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {I : k →+* k}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (G : V →ₛₗ[I] V →ₗ[k] k) (K : W →ₛₗ[I] W →ₗ[k] k)

/-- The value on a pure tensor. -/
theorem braidedForm_tmul {α : Type*} (s : Finset α) (v : α → V) (w : α → W)
    (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) {b : V ⊗[k] W} (hb : c b = ∑ i ∈ s, w i ⊗ₜ[k] v i)
    (x : V) (y : W) : braidedForm G K c (x ⊗ₜ y) b = ∑ i ∈ s, K y (w i) * G x (v i) := by
  change LinearMap.mul' k k (TensorProduct.map (K y) (G x) (c b)) = _
  simp [hb]

/-- The product of two forms on a tensor product: the case of the flip. -/
noncomputable abbrev productForm : V ⊗[k] W →ₛₗ[I] V ⊗[k] W →ₗ[k] k :=
  braidedForm G K (TensorProduct.comm k V W).toLinearMap

/-- For the flip the braided tensor product is the product of the forms. -/
theorem productForm_tmul (x x' : V) (y y' : W) :
    braidedForm G K (TensorProduct.comm k V W).toLinearMap (x ⊗ₜ y) (x' ⊗ₜ y') =
      G x x' * K y y' := by
  change K y y' * G x x' = _
  exact mul_comm _ _

/-- In general it is the product of the forms after the braiding and the flip. -/
theorem braidedForm_eq (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) (a b : V ⊗[k] W) :
    braidedForm G K c a b = productForm G K a ((TensorProduct.comm k V W).symm (c b)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h']
  | tmul x y =>
    change LinearMap.mul' k k (TensorProduct.map (K y) (G x) (c b)) =
      LinearMap.mul' k k (TensorProduct.map (K y) (G x) (TensorProduct.comm k V W _))
    rw [LinearEquiv.apply_symm_apply]

/-- Exchanging the factors of both arguments exchanges the two forms. -/
theorem productForm_comm_comm (a b : V ⊗[k] W) :
    productForm K G (TensorProduct.comm k V W a) (TensorProduct.comm k V W b) =
      productForm G K a b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => simp only [map_add, h, h']
    | tmul x' y' =>
      rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul, productForm_tmul, productForm_tmul,
        mul_comm]

/-- The braided tensor product is linear in the two forms and in the braiding. -/
theorem braidedForm_smul (r s t : k) (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) :
    braidedForm (r • G) (s • K) (t • c) = (r * s * t) • braidedForm G K c := by
  refine LinearMap.ext fun a => ?_
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => rw [map_add, map_add, h, h']
  | tmul x y =>
    refine LinearMap.ext fun b => ?_
    change LinearMap.mul' k k (TensorProduct.map (s • K y) (r • G x) (t • c b)) =
      (r * s * t) • LinearMap.mul' k k (TensorProduct.map (K y) (G x) (c b))
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, mul_comm s r,
      LinearMap.smul_apply, map_smul, map_smul, map_smul, smul_smul]

/-- For the braiding by an R-matrix the braided tensor product is the form `(a, R b)`. -/
theorem braidedForm_braidMap (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (R : A ⊗[k] A) (a b : V ⊗[k] W) : braidedForm G K (Hopf.braidMap R ρ σ) a b =
      productForm G K a (Hopf.extTensorRep ρ σ R b) := by
  rw [braidedForm_eq]
  exact congrArg _ (LinearEquiv.symm_apply_apply _ _)

end Pairing

/-- For the flip and two inner products it is the inner product of the tensor product. -/
theorem braidedForm_comm_eq_inner {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (a b : E ⊗[ℂ] F) :
    braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (TensorProduct.comm ℂ E F).toLinearMap a b = ⟪a, b⟫_ℂ := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => rw [map_add, LinearMap.add_apply, h, h', inner_add_left]
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => rw [map_add, h, h', inner_add_right]
    | tmul x' y' => rw [TensorProduct.inner_tmul, productForm_tmul]; rfl

section Twist

variable {k : Type*} [CommRing k] [StarRing k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {G : V →ₗ⋆[k] V →ₗ[k] k} {K : W →ₗ⋆[k] W →ₗ[k] k}

/-- The product of two non-degenerate forms is non-degenerate, if one module is free. -/
theorem nondegenerate_productForm [Module.Free k W] (hG : G.Nondegenerate)
    (hK : K.Nondegenerate) : (productForm G K).Nondegenerate := by
  let f := Module.Free.chooseBasis k W
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨v, rfl⟩ := TensorProduct.eq_repr_basis_right f a
    suffices v = 0 by simp [this]
    ext j
    refine hG.1 _ fun x => ?_
    have h0 : v.sum (fun j u => star (G u x) • f j) = 0 := hK.1 _ fun y => by
      have := ha (x ⊗ₜ y)
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, productForm_tmul] at this ⊢
      simpa [starRingEnd_apply] using this
    have h1 := DFunLike.congr_fun (congrArg f.repr h0) j
    by_cases hj : v j = 0
    · simp [hj]
    · simpa [Finsupp.sum, Finsupp.single_apply, Finsupp.finsetSum_apply, hj] using h1
  · obtain ⟨v, rfl⟩ := TensorProduct.eq_repr_basis_right f b
    suffices v = 0 by simp [this]
    ext j
    refine hG.2 _ fun x => ?_
    have h0 : v.sum (fun j u => G x u • f j) = 0 := hK.2 _ fun y => by
      have := hb (x ⊗ₜ y)
      simp only [Finsupp.sum, map_sum, productForm_tmul] at this ⊢
      simpa using this
    have h1 := DFunLike.congr_fun (congrArg f.repr h0) j
    by_cases hj : v j = 0
    · simp [hj]
    · simpa [Finsupp.sum, Finsupp.single_apply, Finsupp.finsetSum_apply, hj] using h1

/-- The braided tensor product of two non-degenerate forms is non-degenerate. -/
theorem nondegenerate_braidedForm [Module.Free k W] (hG : G.Nondegenerate)
    (hK : K.Nondegenerate) (c : V ⊗[k] W ≃ₗ[k] W ⊗[k] V) :
    (braidedForm G K c.toLinearMap).Nondegenerate := by
  have h := nondegenerate_productForm hG hK
  refine ⟨fun a ha => h.1 a fun b => ?_, fun b hb => ?_⟩
  · have := ha (c.symm (TensorProduct.comm k V W b))
    rwa [braidedForm_eq, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] at this
  · have h0 := h.2 ((TensorProduct.comm k V W).symm (c b)) fun a => by
      have := hb a
      rwa [braidedForm_eq] at this
    simpa using h0

/-- The product of two forms that are hermitian up to the twists `θ` and `φ` is hermitian up to
`θ ⊗ φ`. -/
theorem conj_productForm {θ : V ≃ₗ[k] V} {φ : W ≃ₗ[k] W}
    (hG : ∀ x y, starRingEnd k (G y x) = G x (θ.symm y))
    (hK : ∀ x y, starRingEnd k (K y x) = K x (φ.symm y)) (a b : V ⊗[k] W) :
    starRingEnd k (productForm G K (TensorProduct.congr θ φ b) a) = productForm G K a b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul x' y' =>
      rw [TensorProduct.congr_tmul, productForm_tmul, productForm_tmul, map_mul, hG, hK,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The braided tensor product of two forms that are hermitian up to the twists `θ` and `φ` is
hermitian up to the twist of the tensor product, `(θ ⊗ φ) c' c`, if the braiding is unitary. -/
theorem conj_braidedForm {θ : V ≃ₗ[k] V} {φ : W ≃ₗ[k] W}
    (hG : ∀ x y, starRingEnd k (G y x) = G x (θ.symm y))
    (hK : ∀ x y, starRingEnd k (K y x) = K x (φ.symm y)) {c : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    {c' : W ⊗[k] V →ₗ[k] V ⊗[k] W}
    (hc : ∀ a b, braidedForm K G c' (c a) (c b) = braidedForm G K c a b) (a b : V ⊗[k] W) :
    starRingEnd k (braidedForm G K c (TensorProduct.congr θ φ (c' (c b))) a) =
      braidedForm G K c a b := by
  rw [← hc a b, braidedForm_eq G K c, conj_productForm hG hK, braidedForm_eq K G c',
    ← productForm_comm_comm K G, LinearEquiv.apply_symm_apply]
  rfl

/-- For forms that are hermitian up to the twists, if the braiding `c` from `V ⊗ W` to `W ⊗ V` is
unitary, so is the braiding `c'` from `W ⊗ V` to `V ⊗ W`. -/
theorem braidedForm_swap {θ : V ≃ₗ[k] V} {φ : W ≃ₗ[k] W}
    (hG : ∀ x y, starRingEnd k (G y x) = G x (θ.symm y))
    (hK : ∀ x y, starRingEnd k (K y x) = K x (φ.symm y)) {c : V ⊗[k] W ≃ₗ[k] W ⊗[k] V}
    {c' : W ⊗[k] V →ₗ[k] V ⊗[k] W}
    (hθ : ∀ b, c (TensorProduct.congr θ φ b) = TensorProduct.congr φ θ (c b))
    (hc : ∀ a b, braidedForm K G c' (c a) (c b) = braidedForm G K c.toLinearMap a b)
    (a b : W ⊗[k] V) :
    braidedForm G K c.toLinearMap (c' a) (c' b) = braidedForm K G c' a b := by
  have h1 (a b : V ⊗[k] W) : braidedForm G K c.toLinearMap (TensorProduct.congr θ φ (c' (c a)))
      (TensorProduct.congr θ φ (c' (c b))) = braidedForm G K c.toLinearMap a b := by
    rw [← conj_braidedForm hG hK (c := c.toLinearMap) hc a b,
      ← conj_braidedForm hG hK (c := c.toLinearMap) hc _ a, starRingEnd_self_apply]
    rfl
  have h2 (a b : V ⊗[k] W) : braidedForm G K c.toLinearMap (TensorProduct.congr θ φ a)
      (TensorProduct.congr θ φ b) = braidedForm G K c.toLinearMap a b := by
    have h3 (x : W ⊗[k] V) : (TensorProduct.comm k V W).symm (TensorProduct.congr φ θ x) =
        TensorProduct.congr θ φ ((TensorProduct.comm k V W).symm x) :=
      (TensorProduct.map_comm θ.toLinearMap φ.toLinearMap x).symm
    rw [braidedForm_eq G K c.toLinearMap, braidedForm_eq G K c.toLinearMap, LinearEquiv.coe_coe, hθ,
      h3, ← conj_productForm hG hK a, ← starRingEnd_self_apply (productForm G K _ _),
      conj_productForm hG hK]
  obtain ⟨a, rfl⟩ := c.surjective a
  obtain ⟨b, rfl⟩ := c.surjective b
  rw [hc, ← h1 a b, h2]

/-- If `t` is a unitary square root of the twist `θ`, then `⟨-, -⟩` is hermitian up to the twist if
and only if the form `⟨x, t⁻¹ y⟩` is hermitian. -/
theorem isSymm_compl_iff {θ t : V ≃ₗ[k] V} (ht : ∀ x, t (t x) = θ x)
    (hu : ∀ x y, G (t x) (t y) = G x y) :
    (G.compl₂ t.symm.toLinearMap).IsSymm ↔ ∀ x y, starRingEnd k (G y x) = G x (θ.symm y) := by
  have hθ : ∀ y, t.symm (t.symm y) = θ.symm y := fun y => by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, ht, LinearEquiv.apply_symm_apply]
  have hu' : ∀ x y, G (t.symm x) y = G x (t y) := fun x y => by
    rw [← hu, LinearEquiv.apply_symm_apply]
  rw [LinearMap.isSymm_def]
  refine ⟨fun h x y => ?_, fun h x y => ?_⟩
  · have e := h y (t x)
    simp only [LinearMap.compl₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
    rw [e, ← hθ, ← hu x, LinearEquiv.apply_symm_apply]
  · rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, h, hu', ← hθ,
      LinearEquiv.apply_symm_apply]

end Twist

section Star

variable {k A : Type*} [CommRing k] [StarRing k] [Ring A] [StarRing A]

section Algebra

variable [Algebra k A] [StarModule k A] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
  {G : V →ₗ⋆[k] V →ₗ[k] k} {K : W →ₗ⋆[k] W →ₗ[k] k}

/-- For the product of two contravariant forms `∑ aᵢ* ⊗ bᵢ*` is adjoint to `∑ aᵢ ⊗ bᵢ`. -/
theorem productForm_extTensorRep (hG : IsContravariant star ρ ρ G)
    (hK : IsContravariant star σ σ K) (t : A ⊗[k] A) (a b : V ⊗[k] W) :
    productForm G K (Hopf.extTensorRep ρ σ t a) b =
      productForm G K a (Hopf.extTensorRep ρ σ (star t) b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, LinearMap.add_apply, star_add, h, h']
  | tmul u v =>
    rw [star_tmul, Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul]
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul x y =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' h h' => simp only [map_add, h, h']
      | tmul x' y' =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, productForm_tmul, productForm_tmul,
          hG, hK]

/-- Let `R` be unitary, `R* R = 1` for `(x ⊗ y)* = y* ⊗ x*`. Then the braidings by `R` are unitary
for contravariant forms: they carry the braided tensor product of two forms to that in the other
order. -/
theorem unitary_braidMap {R : A ⊗[k] A} (hR : TensorProduct.comm k A A (star R) * R = 1)
    (hG : IsContravariant star ρ ρ G) (hK : IsContravariant star σ σ K) (a b : V ⊗[k] W) :
    braidedForm K G (Hopf.braidMap R σ ρ) (Hopf.braidMap R ρ σ a) (Hopf.braidMap R ρ σ b) =
      braidedForm G K (Hopf.braidMap R ρ σ) a b := by
  have hR' : star R * TensorProduct.comm k A A R = 1 := by
    have h := congrArg (Algebra.TensorProduct.comm k A A) hR
    rw [map_mul, map_one] at h
    exact (congrArg (· * _) ((TensorProduct.comm k A A).symm_apply_apply (star R)).symm).trans h
  have hflip (x : V ⊗[k] W) : Hopf.extTensorRep σ ρ R (TensorProduct.comm k _ _ x) =
      TensorProduct.comm k _ _
        (Hopf.extTensorRep ρ σ (TensorProduct.comm k A A R) x) :=
    (LinearMap.congr_fun (Hopf.comm_comp_extTensorRep_flip ρ σ R) x).symm
  rw [braidedForm_eq K G, braidedForm_eq G K]
  simp only [Hopf.braidMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [hflip, productForm_comm_comm, productForm_extTensorRep hG hK, ← Module.End.mul_apply,
    ← map_mul, hR', map_one]
  rfl

end Algebra

variable [HopfAlgebra k A] [StarModule k A] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
  {G : V →ₗ⋆[k] V →ₗ[k] k} {K : W →ₗ⋆[k] W →ₗ[k] k}

/-- Over a Hopf *-algebra the braided tensor product of two contravariant forms is contravariant,
if the braiding is a homomorphism of representations. -/
theorem isContravariant_braidedForm (h : IsHopfStarAlgebra k A) (hG : IsContravariant star ρ ρ G)
    (hK : IsContravariant star σ σ K) {c : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    (hc : Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ) c) :
    IsContravariant star (Hopf.tensorRep ρ σ) (Hopf.tensorRep ρ σ) (braidedForm G K c) := by
  intro u a b
  have hu : star (Coalgebra.comul (R := k) u) =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) (star u)) := by
    rw [h.comul_star]
    exact ((TensorProduct.comm k A A).symm_apply_apply _).symm
  rw [braidedForm_eq G K c, braidedForm_eq G K c, Hopf.tensorRep_eq_extTensorRep,
    productForm_extTensorRep hG hK, hu, hc.apply, Hopf.tensorRep_eq_extTensorRep]
  congr 1
  apply (TensorProduct.comm k V W).injective
  rw [LinearEquiv.apply_symm_apply]
  refine (LinearMap.congr_fun (Hopf.comm_comp_extTensorRep_flip ρ σ _) _).trans ?_
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

end Star

section Shapovalov

open _root_.QuantumGroup IntegrableModule Published3.QuantumGroup.TauAntiautomorphismSanity
open Udot (indeterminate)

/-- The `q`-Shapovalov form of the integrable highest weight module of a quantum group is
contravariant for the antiautomorphism `τ`. -/
theorem isContravariant_shapovalov {I : Type*} (C : CartanDatum I) (n : I → ℕ) :
    IsContravariant (Published3.QuantumGroup.tau (RootDatum.rootLattice C))
      (RootForm.Carrier.uqRep C n) (RootForm.Carrier.uqRep C n) (Carrier.shapovalov C n) := by
  have hB : Carrier.IsShapovalov C n (Carrier.shapovalov C n) :=
    (Carrier.existsUnique_isShapovalov C n).choose_spec.1
  generalize Carrier.shapovalov C n = B at hB ⊢
  obtain ⟨-, hF, hE, hK⟩ := hB
  suffices h : ∀ ρ : Uq (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (Carrier C n),
      (∀ i, ρ (Uq.E _ indeterminate _ i) = opE C n i) →
      (∀ i, ρ (Uq.F _ indeterminate _ i) = opF C n i) →
      (∀ i, ρ (Uq.K _ indeterminate _ (Finsupp.single i 1)) = opK C n i) →
      (∀ i, ρ (Uq.K _ indeterminate _ (Finsupp.single i (-1))) = opKInv C n i) →
      IsContravariant (Published3.QuantumGroup.tau (RootDatum.rootLattice C)) ρ ρ B from
    h _ (RootForm.uqRep_E C n) (RootForm.uqRep_F C n) (RootForm.uqRep_K_single C n)
      (RootForm.uqRep_K_single_neg C n)
  intro ρ rE rF rK rK'
  obtain ⟨tE, tF, tK⟩ := tau_generators (RootDatum.rootLattice C)
  have hroot : ∀ i, (RootDatum.rootLattice C).root i = Finsupp.single i 1 := fun _ => rfl
  have hd : ∀ i, (((indeterminate ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X ^ C.d i)⁻¹ := fun i => by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rfl
  refine form_tau (RootDatum.rootLattice C) _ _ (fun i x y => ?_) (fun i x y => ?_)
    fun μ x y => ?_
  · rw [tE, map_smul, map_mul, rE, rF, hroot, ← Finsupp.single_neg, rK', hE, hd]
    rfl
  · rw [tF, map_smul, map_mul, rE, rF, hroot, rK, hF, hd]
    rfl
  · rw [tK]
    have hadd : ∀ μ ν, ρ (Uq.K _ indeterminate _ (μ + ν)) =
        ρ (Uq.K _ indeterminate _ μ) * ρ (Uq.K _ indeterminate _ ν) := fun μ ν => by
      rw [← map_mul, Uq.K_mul_K]
    have hneg : ∀ μ x, ρ (Uq.K _ indeterminate _ (-μ)) (ρ (Uq.K _ indeterminate _ μ) x) = x :=
      fun μ x => by
      rw [← Module.End.mul_apply, ← hadd, neg_add_cancel, Uq.K_zero, map_one, Module.End.one_apply]
    have hinv : ∀ μ, (∀ x y, B (ρ (Uq.K _ indeterminate _ μ) x) y =
        B x (ρ (Uq.K _ indeterminate _ (-μ)) y)) → ∀ x y,
        B (ρ (Uq.K _ indeterminate _ (-μ)) x) y = B x (ρ (Uq.K _ indeterminate _ μ) y) :=
      fun μ h x y => by
      have := h (ρ (Uq.K _ indeterminate _ (-μ)) x) (ρ (Uq.K _ indeterminate _ μ) y)
      rw [hneg] at this
      rw [← this]
      congr
      simpa using (hneg (-μ) x)
    induction μ using Finsupp.induction_linear generalizing x y with
    | zero => rw [neg_zero, Uq.K_zero, map_one]; rfl
    | add μ ν hμ hν =>
      rw [neg_add_rev, hadd, hadd, Module.End.mul_apply, Module.End.mul_apply, hμ, hν]
    | single i m =>
      have h1 : ∀ x y, B (ρ (Uq.K _ indeterminate _ (Finsupp.single i 1)) x) y =
          B x (ρ (Uq.K _ indeterminate _ (-Finsupp.single i 1)) y) := fun x y => by
        rw [rK, ← Finsupp.single_neg, rK', hK]
      induction m using Int.induction_on generalizing x y with
      | zero => rw [Finsupp.single_zero, neg_zero, Uq.K_zero, map_one]; rfl
      | succ m h =>
        rw [Finsupp.single_add, neg_add_rev, hadd, hadd, Module.End.mul_apply,
          Module.End.mul_apply, h, h1]
      | pred m h =>
        rw [sub_eq_add_neg, Finsupp.single_add, neg_add_rev, hadd, hadd, Module.End.mul_apply,
          Module.End.mul_apply, h, Finsupp.single_neg, hinv _ h1, neg_neg]

end Shapovalov

section Line

/-- On the line `ℂ` with the braiding `q`: the product of the two forms, times `q`. -/
theorem braidedForm_line (r s q : ℂ) (a b : ℂ ⊗[ℂ] ℂ) :
    braidedForm (r • innerₛₗ ℂ) (s • innerₛₗ ℂ) (q • (TensorProduct.comm ℂ ℂ ℂ).toLinearMap)
      a b = r * s * q * ⟪a, b⟫_ℂ := by
  rw [braidedForm_smul, ← braidedForm_comm_eq_inner a b]
  rfl

/-- On the line every form is a multiple of the inner product. -/
theorem eq_smul_inner_line (K : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) : K = K 1 1 • innerₛₗ ℂ := by
  ext
  simp

/-- These forms are contravariant for the conjugation of the scalars. -/
theorem isContravariant_line (r : ℂ) :
    IsContravariant star (Algebra.lmul ℂ ℂ) (Algebra.lmul ℂ ℂ) (r • innerₛₗ ℂ) := by
  intro a x y
  change r * (y * starRingEnd ℂ (a * x)) = r * (star a * y * starRingEnd ℂ x)
  rw [map_mul, starRingEnd_apply a]
  ring

end Line

section Natural

/-- The natural module of the quantum group of `gl₂`. -/
abbrev E := EuclideanSpace ℂ (Fin 2)

/-- Its standard basis. -/
noncomputable def e : Module.Basis (Fin 2) ℂ E := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- The braiding of the natural module: `eᵢ ⊗ eᵢ ↦ q eᵢ ⊗ eᵢ`, `e₁ ⊗ e₀ ↦ e₀ ⊗ e₁` and
`e₀ ⊗ e₁ ↦ e₁ ⊗ e₀ + (q - q⁻¹) e₀ ⊗ e₁`. -/
noncomputable def natBraiding (q : ℂ) : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E :=
  (e.tensorProduct e).constr ℂ fun p =>
    if p.1 = p.2 then q • (e p.1 ⊗ₜ e p.1)
    else if p.1 < p.2 then e p.2 ⊗ₜ e p.1 + (q - q⁻¹) • (e p.1 ⊗ₜ e p.2)
    else e p.2 ⊗ₜ e p.1

/-- The values on the standard basis. -/
theorem natBraiding_tmul (q : ℂ) (i j : Fin 2) : natBraiding q (e i ⊗ₜ e j) =
    if i = j then q • (e i ⊗ₜ e i)
    else if i < j then e j ⊗ₜ e i + (q - q⁻¹) • (e i ⊗ₜ e j)
    else e j ⊗ₜ e i := by
  have h := (e.tensorProduct e).constr_basis ℂ (fun p : Fin 2 × Fin 2 =>
    if p.1 = p.2 then q • (e p.1 ⊗ₜ e p.1)
    else if p.1 < p.2 then e p.2 ⊗ₜ e p.1 + (q - q⁻¹) • (e p.1 ⊗ₜ e p.2)
    else e p.2 ⊗ₜ[ℂ] e p.1) (i, j)
  rwa [Module.Basis.tensorProduct_apply] at h

/-- The Hecke relation `(c - q) (c + q⁻¹) = 0`. -/
theorem natBraiding_natBraiding {q : ℂ} (hq : q ≠ 0) (b : E ⊗[ℂ] E) :
    natBraiding q (natBraiding q b) = (q - q⁻¹) • natBraiding q b + b := by
  suffices h : natBraiding q ∘ₗ natBraiding q = (q - q⁻¹) • natBraiding q + LinearMap.id from
    LinearMap.congr_fun h b
  refine (e.tensorProduct e).ext fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply]
  fin_cases i <;> fin_cases j <;> simp [natBraiding_tmul] <;> match_scalars <;> field_simp <;> ring

/-- The standard basis is orthonormal. -/
theorem inner_e (i j : Fin 2) : innerₛₗ ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := by
  have h := orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal i j
  simpa [e] using h

/-- The braided tensor product of the inner product with itself: `⟨eᵢ ⊗ eⱼ, b⟩` is the coefficient
of `eⱼ ⊗ eᵢ` in `c(b)`. -/
theorem braidedForm_natBraiding_tmul (q : ℂ) (i j : Fin 2) (b : E ⊗[ℂ] E) :
    braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (natBraiding q) (e i ⊗ₜ e j) b =
      (e.tensorProduct e).repr (natBraiding q b) (j, i) := by
  change LinearMap.mul' ℂ ℂ (TensorProduct.map (innerₛₗ ℂ (e j)) (innerₛₗ ℂ (e i))
    (natBraiding q b)) = _
  generalize natBraiding q b = t
  suffices h : LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (innerₛₗ ℂ (e j)) (innerₛₗ ℂ (e i)) =
      (e.tensorProduct e).coord (j, i) from LinearMap.congr_fun h t
  refine (e.tensorProduct e).ext fun ⟨k, l⟩ => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.tensorProduct_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, inner_e, inner_e,
    Finsupp.single_apply]
  by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]

/-- The coefficients of the products of basis vectors. -/
theorem repr_tmul (i j k l : Fin 2) :
    (e.tensorProduct e).repr (e i ⊗ₜ e j) (k, l) = if i = k ∧ j = l then 1 else 0 := by
  rw [← Module.Basis.tensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

/-- For `|q| = 1` the braiding preserves the braided tensor product of the inner product with
itself. -/
theorem braidedForm_natBraiding {q : ℂ} (hq : star q * q = 1) (a b : E ⊗[ℂ] E) :
    braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (natBraiding q) (natBraiding q a) (natBraiding q b) =
      braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (natBraiding q) a b := by
  let F := braidedForm (innerₛₗ ℂ (E := E)) (innerₛₗ ℂ (E := E)) (natBraiding q)
  suffices h : (F.comp (natBraiding q)).compl₂ (natBraiding q) = F from
    LinearMap.congr_fun (LinearMap.congr_fun h a) b
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hq' : starRingEnd ℂ q = q⁻¹ := eq_inv_of_mul_eq_one_left hq
  refine (e.tensorProduct e).ext fun ⟨i, j⟩ => (e.tensorProduct e).ext fun ⟨k, l⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, F]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [natBraiding_tmul, braidedForm_natBraiding_tmul, hq', hq0]
  all_goals field_simp
  all_goals ring

/-- The braiding of the natural module is unitary if and only if `|q| = 1`. -/
theorem braidedForm_natBraiding_iff {q : ℂ} (hq : q ≠ 0) :
    (∀ a b, braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (natBraiding q) (natBraiding q a)
      (natBraiding q b) = braidedForm (innerₛₗ ℂ) (innerₛₗ ℂ) (natBraiding q) a b) ↔
        ‖q‖ = 1 := by
  have hn : ‖q‖ = 1 ↔ star q * q = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_eq_one,
      pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero]
  rw [hn]
  refine ⟨fun h => ?_, fun h a b => braidedForm_natBraiding h a b⟩
  have h1 := h (e 0 ⊗ₜ e 0) (e 0 ⊗ₜ e 0)
  rw [natBraiding_tmul, if_pos rfl] at h1
  have h2 : q * (star q * q) = q := by
    simpa [braidedForm_natBraiding_tmul, natBraiding_tmul, repr_tmul] using h1
  exact mul_left_cancel₀ hq (h2.trans (mul_one q).symm)

end Natural

section HermitianRibbon

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory
open scoped ComplexOrder

universe v w

/-- A ribbon structure for some choice of the duals is one for every choice. -/
theorem isRibbon_of_isRibbon {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (r s : RightRigidCategory C) (h : @IsRibbon C _ _ _ r θ) :
    @IsRibbon C _ _ _ s θ :=
  ⟨h.1, fun X => @IsRibbon.rightMate_app C _ _ _ r θ h X _ (s.rightDual X).exact⟩

variable {C : LinearRibbonCat.{v, w} ℂ} [DaggerCategory C.Obj]

/-- The unitary ribbon categories are the ribbon categories that are Hermitian for suitable duals,
with `End 𝟙 = ℂ` and a positive trace of `f† f`. -/
theorem isUnitaryRibbon_iff : IsUnitaryRibbon C.twist ↔
    (∃ (r : RightRigidCategory C.Obj) (h : @IsRibbon C.Obj _ _ _ r C.twist),
      IsHermitianRibbon { C with rightRigid := r, isRibbon := h }) ∧
      Function.Bijective (algebraMap ℂ (End (𝟙_ C.Obj))) ∧
      ∀ {X Y : C.Obj} (f : X ⟶ Y), f ≠ 0 →
        ∃ c : ℂ, 0 < c ∧ ribbonTrace C.twist (f ≫ dagger f) = c • 𝟙 (𝟙_ C.Obj) := by
  constructor
  · rintro ⟨⟨_, hu, ht, ha, hl, hc⟩, hr, hθ, hd, hp⟩
    choose D E hD1 hD2 using hd
    let s : RightRigidCategory C.Obj :=
      { rightDual := fun X => { rightDual := D X, exact := E X } }
    exact ⟨⟨s, isRibbon_of_isRibbon C.rightRigid s hr,
      { dagger_tensorHom := ht
        dagger_associator := ha
        dagger_leftUnitor := fun X => (hl X).1
        dagger_rightUnitor := fun X => (hl X).2
        dagger_braiding := hc
        dagger_twist := hθ
        dagger_coevaluation := hD1
        dagger_evaluation := hD2 }⟩, hu, hp⟩
  · rintro ⟨⟨s, hθ, h⟩, hu, hp⟩
    exact ⟨⟨⟨inferInstance, inferInstance⟩, hu, h.dagger_tensorHom, h.dagger_associator,
      fun X => ⟨h.dagger_leftUnitor X, h.dagger_rightUnitor X⟩, h.dagger_braiding⟩,
      C.isRibbon, h.dagger_twist,
      fun X => ⟨_, (s.rightDual X).exact, h.dagger_coevaluation X, h.dagger_evaluation X⟩, hp⟩

/-- The dimensions of a Hermitian ribbon category are real. -/
theorem dagger_ribbonDim (h : IsHermitianRibbon C) (X : C.Obj) :
    dagger (X := 𝟙_ C.Obj) (Y := 𝟙_ C.Obj) (ribbonDim C.twist X) = ribbonDim C.twist X := by
  have h1 : ribbonDim C.twist X = η_ X Xᘁ ≫ dagger (η_ X Xᘁ) := by
    rw [h.dagger_coevaluation, ribbonDim, ribbonTrace_eq_of_exactPairing C.twist X Xᘁ (𝟙 X),
      Category.id_comp]
  rw [h1, dagger_comp, dagger_dagger]

/-- In a Hermitian ribbon category scalar twists have absolute value one. -/
theorem norm_twist (h : IsHermitianRibbon C) (X : C.Obj) (hX : 𝟙 X ≠ 0) (t : ℂ)
    (ht : C.twist.hom.app X = t • 𝟙 X) : ‖t‖ = 1 := by
  have h1 := C.twist.hom_inv_id_app X
  have hd : dagger (𝟙 X) = 𝟙 X := TensorCat.DaggerCategory.dagger_id X
  rw [← h.dagger_twist X, ht, map_smulₛₗ] at h1
  dsimp only [Functor.id_obj] at h1
  rw [hd, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h1
  have h2 : t * starRingEnd ℂ t = 1 := smul_left_injective ℂ hX (h1.trans (one_smul ℂ _).symm)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
  have h3 : ‖t‖ ^ 2 = 1 := by exact_mod_cast h2
  rwa [pow_eq_one_iff_of_nonneg (norm_nonneg t) two_ne_zero] at h3

/-- The Fibonacci category with the conjugate transpose and the twist `e^(4πi/5)` is a Hermitian
ribbon category for suitable duals. -/
theorem isHermitianRibbon_fibonacci :
    ∃ (r : RightRigidCategory (YangLee.FibonacciConjugate (RingHom.id ℂ)).Obj)
      (h : @IsRibbon _ _ _ _ r (YangLee.FibonacciConjugate.twist (RingHom.id ℂ))),
      IsHermitianRibbon
        { YangLee.FibonacciConjugate (RingHom.id ℂ) with rightRigid := r, isRibbon := h } :=
  (isUnitaryRibbon_iff.1 YangLee.FibonacciConjugate.isUnitaryRibbon_id).1

attribute [local instance] KreinSpace.daggerCategory

/-- Duals of the finite-dimensional spaces with an indefinite Hermitian form. -/
noncomputable instance : RightRigidCategory KreinSpace where
  rightDual X := { rightDual := X.dual, exact := X.exactPairing }

/-- The ribbon category of these spaces, with the trivial twist. -/
noncomputable abbrev kreinSpaceRibbon : LinearRibbonCat ℂ where
  Obj := KreinSpace
  monoidalPreadditive := (inferInstance : IsFusion ℂ KreinSpace).monoidalPreadditiveB
  monoidalLinear := (inferInstance : IsFusion ℂ KreinSpace).monoidalLinear
  twist := Iso.refl _
  isRibbon := ⟨fun X Y => by simp [SymmetricCategory.symmetry], fun X => rightAdjointMate_id⟩

/-- The finite-dimensional spaces with an indefinite Hermitian form, with the trivial twist, are a
Hermitian ribbon category. -/
theorem isHermitianRibbon_kreinSpace : IsHermitianRibbon kreinSpaceRibbon where
  dagger_tensorHom := KreinSpace.kreinAdjoint_tensorHom
  dagger_associator := KreinSpace.kreinAdjoint_associator_hom
  dagger_leftUnitor := KreinSpace.kreinAdjoint_leftUnitor_hom
  dagger_rightUnitor := KreinSpace.kreinAdjoint_rightUnitor_hom
  dagger_braiding := KreinSpace.kreinAdjoint_braiding_hom
  dagger_twist X := TensorCat.DaggerCategory.dagger_id X
  dagger_coevaluation X := (KreinSpace.kreinAdjoint_coev X).trans
    ((congrArg (· ≫ (β_ X X.dual).hom ≫ X.ev) (id_whiskerRight X X.dual)).trans
      (Category.id_comp _)).symm
  dagger_evaluation X := by
    have h := congrArg KreinSpace.kreinAdjoint (KreinSpace.kreinAdjoint_coev X)
    rw [KreinSpace.kreinAdjoint_kreinAdjoint, KreinSpace.kreinAdjoint_comp,
      KreinSpace.kreinAdjoint_braiding_hom, Iso.eq_comp_inv,
      SymmetricCategory.braiding_swap_eq_inv_braiding] at h
    exact h.symm.trans (congrArg (X.coev ≫ ·) ((congrArg ((β_ X.dual X).inv ≫ ·)
      (MonoidalCategory.whiskerLeft_id X.dual X)).trans (Category.comp_id _)).symm)

/-- It is not unitary. -/
theorem not_isUnitaryRibbon_kreinSpace : ¬ IsUnitaryRibbon kreinSpaceRibbon.twist := fun h => by
  obtain ⟨X, Y, f, hf, h0⟩ := KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero
  obtain ⟨⟨⟨_, -⟩, hu, -⟩, -, -, -, hp⟩ := h
  obtain ⟨c, hc, ht⟩ := hp (KreinSpace.kreinAdjoint f) fun h1 => h0 <| by
    rw [← KreinSpace.kreinAdjoint_kreinAdjoint f, h1, map_zero]
  have hf' : KreinSpace.kreinAdjoint f ≫ dagger (KreinSpace.kreinAdjoint f) = 0 :=
    (congrArg (KreinSpace.kreinAdjoint f ≫ ·) (KreinSpace.kreinAdjoint_kreinAdjoint f)).trans hf
  rw [hf', ribbonTrace_eq_of_exactPairing _ Y Yᘁ, Limits.zero_comp,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero] at ht
  have h2 : algebraMap ℂ (End (𝟙_ KreinSpace)) c = algebraMap ℂ _ 0 := by
    rw [map_zero]
    exact ht.symm
  exact hc.ne' (hu.1 h2)

end HermitianRibbon

section RibbonCategory

open CategoryTheory MonoidalCategory Hopf
open scoped InnerProductSpace

universe u v

section Ribbon

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- In the ribbon category of a ribbon Hopf algebra the braiding is that of the R-matrix. -/
theorem repBraiding_linearRibbonCat (hv : IsRibbonElement k R v) (M N : FDRep k A) :
    repBraiding (C := FDRep.linearRibbonCat hv) (𝟭 _) M N = braidMap R M.ρ N.ρ :=
  rfl

variable [StarRing k] [StarRing A] [StarModule k A]

/-- Over a ribbon Hopf *-algebra with a unitary R-matrix the hermitian forms are the contravariant
non-degenerate forms that are hermitian up to the ribbon element. -/
theorem isRibbonHermitian_iff (hv : IsRibbonElement k R v)
    (hR : TensorProduct.comm k A A (star R) * R = 1) (M : FDRep k A)
    (B : M.V →ₗ⋆[k] M.V →ₗ[k] k) :
    IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star M B ↔
      IsContravariant star M.ρ M.ρ B ∧ B.Nondegenerate ∧
        ∀ x y, starRingEnd k (B y x) = B x (M.ρ v y) :=
  ⟨fun h => ⟨h.contravariant, h.nondegenerate, h.conj_apply⟩, fun ⟨h1, h2, h3⟩ =>
    { contravariant := h1
      nondegenerate := h2
      conj_apply := h3
      unitary := fun _ _ hK a b => unitary_braidMap hR hK h1 a b }⟩

/-- The braided tensor product of two forms that are hermitian in the ribbon category is again one.
-/
theorem isRibbonHermitian_tensor (h : IsHopfStarAlgebra k A) (hv : IsRibbonElement k R v)
    (hR : TensorProduct.comm k A A (star R) * R = 1) {M N : FDRep k A} {G : M.V →ₗ⋆[k] M.V →ₗ[k] k}
    {K : N.V →ₗ⋆[k] N.V →ₗ[k] k} :
    IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star M G →
      IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star N K →
      IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star (M ⊗ N)
        (braidedForm G K (repBraiding (C := FDRep.linearRibbonCat hv) (𝟭 _) M N)) := by
  rw [isRibbonHermitian_iff hv hR, isRibbonHermitian_iff hv hR, isRibbonHermitian_iff hv hR]
  rintro ⟨hG, hG1, hG2⟩ ⟨hK, hK1, hK2⟩
  refine ⟨isContravariant_braidedForm h hG hK (isRepHom_braidMap hv.toIsUniversalRMatrix M.ρ N.ρ),
    nondegenerate_braidedForm hG1 hK1 (FDRep.braidingEquiv hv.toIsUniversalRMatrix M N),
    fun x y => ?_⟩
  have key := conj_braidedForm (θ := FDRep.twistEquiv hv M) (φ := FDRep.twistEquiv hv N) hG2 hK2
    (unitary_braidMap hR hG hK) x ((M ⊗ N).ρ v y)
  have ht : FDRep.twistEquiv hv (M ⊗ N) ((M ⊗ N).ρ v y) =
      TensorProduct.congr (FDRep.twistEquiv hv M) (FDRep.twistEquiv hv N)
        (braidMap R N.ρ M.ρ (braidMap R M.ρ N.ρ ((M ⊗ N).ρ v y))) :=
    LinearMap.congr_fun (congrArg Subtype.val ((FDRep.ribbonCategory hv).2.1 M N)) _
  rw [← ht] at key
  exact (congrArg (fun z => starRingEnd k (braidedForm G K (braidMap R M.ρ N.ρ) z x))
    ((FDRep.twistEquiv hv (M ⊗ N)).apply_symm_apply y).symm).trans key

end Ribbon

section Examples

attribute [local instance] CyclicThree.starRing CyclicThree.starModule

/-- On the unit object `ℂ` of the representations of a ribbon Hopf *-algebra with a unitary R-matrix
the inner product is hermitian. -/
theorem isRibbonHermitian_unit {A : Type*} [Ring A] [HopfAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
    (h : IsHopfStarAlgebra ℂ A) {R : A ⊗[ℂ] A} {v : A} (hv : IsRibbonElement ℂ R v)
    (hR : TensorProduct.comm ℂ A A (star R) * R = 1) :
    IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star (𝟙_ (FDRep ℂ A))
      (innerₛₗ ℂ (E := ℂ)) := by
  have h0 (x : ℂ) (hx : x * starRingEnd ℂ x = 0) : x = 0 := by simpa using hx
  refine (isRibbonHermitian_iff hv hR _ _).2
    ⟨fun a (x y : ℂ) => ?_, ⟨fun x hx => h0 x (hx x), fun x hx => h0 x (hx x)⟩,
      fun (x y : ℂ) => ?_⟩
  · change y * starRingEnd ℂ (Coalgebra.counit (R := ℂ) a * x) =
      Coalgebra.counit (R := ℂ) (star a) * y * starRingEnd ℂ x
    rw [map_mul, h.counit_star, starRingEnd_apply (Coalgebra.counit (R := ℂ) a)]
    ring
  · change starRingEnd ℂ (x * starRingEnd ℂ y) =
      Coalgebra.counit (R := ℂ) v * y * starRingEnd ℂ x
    rw [map_mul, starRingEnd_self_apply, hv.counit_eq]
    ring

/-- The zero form is not hermitian. -/
theorem not_isRibbonHermitian_zero (hv : IsRibbonElement ℂ (1 : ℂ ⊗[ℂ] ℂ) (1 : ℂ)) :
    ¬ IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) star (𝟙_ (FDRep ℂ ℂ))
      (0 : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) := by
  exact fun h => one_ne_zero (α := ℂ) (h.nondegenerate.1 (1 : ℂ) fun _ => rfl)

/-- The inner product of the line is not contravariant for the identity in place of the
conjugation. -/
theorem not_isRibbonHermitian_id (hv : IsRibbonElement ℂ (1 : ℂ ⊗[ℂ] ℂ) (1 : ℂ)) :
    ¬ IsRibbonHermitian (C := FDRep.linearRibbonCat hv) (𝟭 _) id (𝟙_ (FDRep ℂ ℂ))
      (innerₛₗ ℂ (E := ℂ)) := by
  intro h
  have h1 : (1 : ℂ) * starRingEnd ℂ (Complex.I * 1) = Complex.I * 1 * starRingEnd ℂ 1 :=
    h.contravariant Complex.I (1 : ℂ) (1 : ℂ)
  simp [Complex.ext_iff] at h1
  norm_num at h1

variable {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Let the representations of `ℤ/3` have the braiding `ζ^(a b)`. On the line of the character with
`1 ↦ ζ`, on which the twist is `ζ`, the form `ζ²` times the inner product is hermitian: `ζ²` is a
square root of `ζ`. -/
theorem isRibbonHermitian_characterModule (hs : star ζ = ζ ^ 2) :
    IsRibbonHermitian
      (C := FDRep.linearRibbonCat (CyclicThree.isRibbonElement_drinfeldElement ℂ hζ)) (𝟭 _) star
      (RibbonCompletion.CyclicThree.characterModule hζ) (ζ ^ 2 • innerₛₗ ℂ (E := ℂ)) := by
  have h : ζ ^ 2 ≠ 0 := pow_ne_zero 2 fun h => by simp [h] at hζ
  have h0 (x : ℂ) (hx : ζ ^ 2 * (x * starRingEnd ℂ x) = 0) : x = 0 := by simpa [h] using hx
  refine (isRibbonHermitian_iff _ (CyclicThree.comm_star_rMatrix_mul_rMatrix hζ hs) _ _).2
    ⟨fun a (x y : ℂ) => ?_, ⟨fun x hx => h0 x (hx x), fun x hx => h0 x (hx x)⟩,
      fun (x y : ℂ) => ?_⟩
  · change ζ ^ 2 * (y * starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ _ _ a * x)) =
      ζ ^ 2 * (MonoidAlgebra.lift ℂ ℂ _ _ (star a) * y * starRingEnd ℂ x)
    rw [CyclicThreeLine.lift_character_star hζ hs, map_mul]
    ring
  · change starRingEnd ℂ (ζ ^ 2 * (x * starRingEnd ℂ y)) =
      ζ ^ 2 * (MonoidAlgebra.lift ℂ ℂ _ _ (drinfeldElement ℂ _) * y * starRingEnd ℂ x)
    rw [CyclicThreeLine.lift_character_drinfeldElement hζ, map_mul, map_mul, map_pow,
      starRingEnd_apply ζ, hs, starRingEnd_self_apply]
    ring

/-- The inner product of this line is not hermitian, because the twist is not trivial. -/
theorem not_isRibbonHermitian_inner :
    ¬ IsRibbonHermitian
      (C := FDRep.linearRibbonCat (CyclicThree.isRibbonElement_drinfeldElement ℂ hζ)) (𝟭 _) star
      (RibbonCompletion.CyclicThree.characterModule hζ) (innerₛₗ ℂ (E := ℂ)) := by
  intro h
  have h1 : starRingEnd ℂ (1 * starRingEnd ℂ 1) =
      MonoidAlgebra.lift ℂ ℂ _ _ (drinfeldElement ℂ _) * 1 * starRingEnd ℂ 1 :=
    h.conj_apply (1 : ℂ) (1 : ℂ)
  rw [CyclicThreeLine.lift_character_drinfeldElement hζ] at h1
  have h2 : ζ ^ 2 = 1 := by simpa using h1.symm
  have h3 : ζ = -2 := by linear_combination hζ - h2
  rw [h3] at h2
  norm_num at h2

end Examples

end RibbonCategory

end Published3.BraidedFormSanity
