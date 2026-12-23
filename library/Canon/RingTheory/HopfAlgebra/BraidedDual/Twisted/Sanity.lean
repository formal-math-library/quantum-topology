/-
Tests for the twisted braided duals of a quasitriangular Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.BraidedDual.Twisted
import Canon.RingTheory.HopfAlgebra.BraidedDual.Reflection
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.TwistedBraidedDual
import Canon.Lemmas.Hopf.CubicCharacter

/-!
# Tests for the twisted braided duals

* The operators in the positions `1`, `3` and `1`, `4`, and the values of the product: `(x · y) h` is
  the value of `x ⊗ y` at `∑ (aᵢ ⊗ 1) R (R₂₁ R)ⁿ Δ(h) (1 ⊗ S(bᵢ))`, for `R = ∑ aᵢ ⊗ bᵢ`.
* **The product is associative** for every twist, and the counit is its unit.
* For the twist `0` it is the braided dual `HopfAlgebra.braidedFiniteDualMul`, carried along the
  antipode.
* The properties that the source states next: the twists `n` and `n + 2` are isomorphic by the
  Drinfeld element, and all twists are isomorphic when there is a ribbon element.
* Degenerate cases: for `R = 1 ⊗ 1` the product is that of `H°` for every `n`; for a triangular `R`
  it does not depend on `n`.
* A noncommutative example: a value on Sweedler's algebra.
* On the functions on a finite commutative group with the R-matrix of a bicharacter `χ`, evaluations
  multiply by `[x] · [y] = (χ(x,y) χ(y,x))ⁿ [xy]`; on `ℤ/3` over `𝔽₇` this depends on `n`.
-/

noncomputable section

namespace HopfAlgebra.KTwistedBraidedDualSanity

open TensorProduct WithConv

open kTwistedBraidedDualMul ComplementaryLemmas.TwistedBraidedDual

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-! ### The operators -/

/-- The positions `1`, `3`: both factors multiply the argument from the left. -/
theorem pair_act₁₃ (s X : H ⊗[k] H) (t : finiteDual k H ⊗[k] finiteDual k H) :
    pair (act₁₃ s t) X = pair t (s * X) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, add_mul, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul x y =>
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' hX hX' => simp only [map_add, mul_add, hX, hX']
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        rfl

/-- The positions `1`, `4`: the first factor multiplies the first argument from the left, the
second factor multiplies the second argument from the right through the antipode. -/
theorem pair_act₁₄ (s X : H ⊗[k] H) (t : finiteDual k H ⊗[k] finiteDual k H) :
    pair (act₁₄ s t) X = pair t (ComplementaryLemmas.TwistedBraidedDual.sandwich k H s X) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul x y =>
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' hX hX' => simp only [map_add, hX, hX']
      | tmul c d =>
        rw [sandwich_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl

/-! ### The product in values -/

theorem isUniversalRMatrix (hR : IsQuasitriangular R) : Hopf.IsUniversalRMatrix k R :=
  QuasitriangularSanity.isQuasitriangular_iff_isUniversalRMatrix.1 hR

/-- The double braiding `R₂₁ R`, as an invertible element. -/
def flipMul (hR : IsQuasitriangular R) : (H ⊗[k] H)ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom hR.isUnit.unit * hR.isUnit.unit

theorem val_flipMul (hR : IsQuasitriangular R) :
    (flipMul hR : H ⊗[k] H) = TensorProduct.comm k H H R * R :=
  rfl

/-- `(R R₂₁)ⁿ R = R (R₂₁ R)ⁿ`. -/
theorem doubleBraiding_zpow_mul (hR : IsQuasitriangular R) (n : ℤ) :
    Units.val (doubleBraiding hR ^ n) * R = R * Units.val (flipMul hR ^ n) := by
  have h : doubleBraiding hR = hR.isUnit.unit * flipMul hR * hR.isUnit.unit⁻¹ := by
    rw [doubleBraiding, flipMul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have h' : doubleBraiding hR ^ n * hR.isUnit.unit = hR.isUnit.unit * flipMul hR ^ n := by
    rw [h, conj_zpow, inv_mul_cancel_right]
  exact congrArg Units.val h'

/-- The values of the product: `(x · y) h` is the value of `x ⊗ y` at
`∑ (aᵢ ⊗ 1) R (R₂₁ R)ⁿ Δ(h) (1 ⊗ S(bᵢ))`, for `R = ∑ aᵢ ⊗ bᵢ`. -/
theorem kTwistedBraidedDualMul_apply (hR : IsQuasitriangular R) (n : ℤ) (x y : finiteDual k H)
    (h : H) : (kTwistedBraidedDualMul hR n x y).1.ofConv h =
      pair (x ⊗ₜ y) (braidedComul R (R * Units.val (flipMul hR ^ n)) h) := by
  rw [kTwistedBraidedDualMul, TensorProduct.curry_apply, LinearMap.comp_apply, mul'_apply,
    LinearMap.comp_apply, pair_act₁₃, LinearMap.comp_apply, pair_act₁₃, pair_act₁₄, ← mul_assoc,
    doubleBraiding_zpow_mul]
  rfl

/-! ### An associative product with unit -/

/-- **The twisted braided dual is an associative algebra**, for every twist. -/
theorem kTwistedBraidedDualMul_assoc (hR : IsQuasitriangular R) (n : ℤ) (x y z : finiteDual k H) :
    kTwistedBraidedDualMul hR n (kTwistedBraidedDualMul hR n x y) z =
      kTwistedBraidedDualMul hR n x (kTwistedBraidedDualMul hR n y z) := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  have hc := braidedComul_coassoc (isUniversalRMatrix hR) (val_flipMul hR) n h
  have hv := kTwistedBraidedDualMul_apply hR n
  rw [LinearEquiv.eq_symm_apply] at hc
  refine (hv _ z h).trans (Eq.trans ?_ (hv x _ h).symm)
  generalize braidedComul R (R * Units.val (flipMul hR ^ n)) = P at *
  let τ : (H ⊗[k] H) ⊗[k] H →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (pair (x ⊗ₜ y)) z.1.ofConv
  let τ' : H ⊗[k] (H ⊗[k] H) →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map x.1.ofConv (pair (y ⊗ₜ z))
  have h₁ : ∀ X : H ⊗[k] H, pair (kTwistedBraidedDualMul hR n x y ⊗ₜ z) X = τ (P.rTensor H X) :=
    fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' hX hX' => simp only [map_add, hX, hX']
      | tmul a b => rw [pair_tmul, hv]; rfl
  have h₂ : ∀ X : H ⊗[k] H, pair (x ⊗ₜ kTwistedBraidedDualMul hR n y z) X = τ' (P.lTensor H X) :=
    fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' hX hX' => simp only [map_add, hX, hX']
      | tmul a b => rw [pair_tmul, hv]; rfl
  have h₃ : ∀ X : (H ⊗[k] H) ⊗[k] H, τ X = τ' (TensorProduct.assoc k H H H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul X c =>
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' hX hX' => simp only [add_tmul, map_add, hX, hX']
      | tmul a b => exact mul_assoc _ _ _
  rw [h₁, h₂, h₃, hc]

/-- The counit of `H` is a left unit of every twisted braided dual. -/
theorem one_kTwistedBraidedDualMul (hR : IsQuasitriangular R) (n : ℤ) (y : finiteDual k H) :
    kTwistedBraidedDualMul hR n 1 y = y := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  have h₁ : ∀ X : H ⊗[k] H, pair (1 ⊗ₜ y) X = y.1.ofConv (Hopf.counitLeft k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul a b => simp [LinearMap.convOne_def]
  refine (kTwistedBraidedDualMul_apply hR n 1 y h).trans ?_
  rw [h₁, counitLeft_braidedComul (isUniversalRMatrix hR) (val_flipMul hR)]

/-- The counit of `H` is a right unit of every twisted braided dual. -/
theorem kTwistedBraidedDualMul_one (hR : IsQuasitriangular R) (n : ℤ) (x : finiteDual k H) :
    kTwistedBraidedDualMul hR n x 1 = x := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  have h₁ : ∀ X : H ⊗[k] H, pair (x ⊗ₜ 1) X = x.1.ofConv (Hopf.counitRight k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul a b => simp [LinearMap.convOne_def, mul_comm]
  refine (kTwistedBraidedDualMul_apply hR n x 1 h).trans ?_
  rw [h₁, counitRight_braidedComul (isUniversalRMatrix hR) (val_flipMul hR)]

/-! ### Change of the twist -/

/-- A central `w` with `Δ(w) (R₂₁ R)ᵐ = w ⊗ w` compares the twists `n + m` and `n`. -/
theorem coregularRight_kTwistedBraidedDualMul (hR : IsQuasitriangular R) (n m : ℤ) {w : H}
    (hw : ∀ x : H, w * x = x * w)
    (hwD : Coalgebra.comul (R := k) w * Units.val (flipMul hR ^ m) = w ⊗ₜ[k] w)
    (x y : finiteDual k H) :
    coregularRight k H w (kTwistedBraidedDualMul hR (n + m) x y) =
      kTwistedBraidedDualMul hR n (coregularRight k H w x) (coregularRight k H w y) := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  refine (kTwistedBraidedDualMul_apply hR (n + m) x y (w * h)).trans
    (Eq.trans ?_ (kTwistedBraidedDualMul_apply hR n _ _ h).symm)
  rw [braidedComul_central_mul (isUniversalRMatrix hR) (val_flipMul hR) n m hw hwD, ← pair_act₁₃]
  rfl

/-- The twisted braided duals for `n` and `m` are isomorphic. -/
def Isomorphic (hR : IsQuasitriangular R) (n m : ℤ) : Prop :=
  ∃ e : finiteDual k H ≃ₗ[k] finiteDual k H, ∀ x y,
    e (kTwistedBraidedDualMul hR n x y) = kTwistedBraidedDualMul hR m (e x) (e y)

theorem Isomorphic.symm {hR : IsQuasitriangular R} {n m : ℤ} (h : Isomorphic hR n m) :
    Isomorphic hR m n := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y => by rw [LinearEquiv.symm_apply_eq, he]; simp⟩

theorem Isomorphic.trans {hR : IsQuasitriangular R} {n m l : ℤ} (h : Isomorphic hR n m)
    (h' : Isomorphic hR m l) : Isomorphic hR n l := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y => by simp [he, he']⟩

theorem isomorphic_add (hR : IsQuasitriangular R) (n m : ℤ) {w : H} (hu : IsUnit w)
    (hw : ∀ x : H, w * x = x * w)
    (hwD : Coalgebra.comul (R := k) w * Units.val (flipMul hR ^ m) = w ⊗ₜ[k] w) :
    Isomorphic hR (n + m) n := by
  obtain ⟨w, rfl⟩ := hu
  refine ⟨LinearEquiv.ofLinearMap (coregularRight k H w) (coregularRight k H (w⁻¹ : Hˣ)) ?_ ?_,
    coregularRight_kTwistedBraidedDualMul hR n m hw hwD⟩
  · refine LinearMap.ext fun f => Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
    exact congrArg f.1.ofConv (w.inv_mul_cancel_left h)
  · refine LinearMap.ext fun f => Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
    exact congrArg f.1.ofConv (w.mul_inv_cancel_left h)

/-- **The twists `n + 2` and `n` are isomorphic**, by the Drinfeld element `u`: the isomorphism is
`f ↦ f (u S(u) ·)`. -/
theorem isomorphic_add_two (hR : IsQuasitriangular R) (n : ℤ) : Isomorphic hR (n + 2) n := by
  have h := isUniversalRMatrix hR
  refine isomorphic_add hR n 2 (h.isUnit_drinfeldElement.mul
    (Hopf.isUnit_antipode h.isUnit_drinfeldElement)) h.drinfeldElement_mul_antipode_central ?_
  have e₂ : Units.val (flipMul hR ^ (2 : ℤ)) =
      TensorProduct.comm k H H R * R * (TensorProduct.comm k H H R * R) := by
    rw [zpow_ofNat, pow_two, Units.val_mul, val_flipMul]
  have h₁ := h.comul_drinfeldElement_mul
  have h₂ := h.comm_mul_mul_comul_antipode_drinfeldElement
  have h₃ := h.comm_mul_mul_comul (antipode k (Hopf.drinfeldElement k R))
  rw [e₂, Bialgebra.comul_mul]
  generalize TensorProduct.comm k H H R * R = D at *
  calc Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) *
          Coalgebra.comul (R := k) (antipode k (Hopf.drinfeldElement k R)) * (D * D)
      = Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) *
          (Coalgebra.comul (R := k) (antipode k (Hopf.drinfeldElement k R)) * D) * D := by
        simp only [mul_assoc]
    _ = Coalgebra.comul (R := k) (Hopf.drinfeldElement k R) * D *
          (Coalgebra.comul (R := k) (antipode k (Hopf.drinfeldElement k R)) * D) := by
        rw [← h₃]
        simp only [mul_assoc]
        rw [h₃]
    _ = _ := by rw [h₁, ← h₃, h₂, Algebra.TensorProduct.tmul_mul_tmul]

/-- **All twists are isomorphic** when `H` has a ribbon element. -/
theorem isomorphic_of_isRibbon (hR : IsQuasitriangular R) {v : H} (hv : IsRibbon R v) (n m : ℤ) :
    Isomorphic hR n m := by
  have h₁ : ∀ n : ℤ, Isomorphic hR (n + 1) n := fun n =>
    isomorphic_add hR n 1 hv.isUnit (fun x => (hv.commute x).eq) (by
      rw [zpow_one, val_flipMul, hv.comul_mul])
  have h₀ : ∀ n : ℤ, Isomorphic hR n 0 := fun n => by
    induction n using Int.induction_on with
    | zero => exact ⟨LinearEquiv.refl k _, fun x y => rfl⟩
    | succ n hn => exact (h₁ n).trans hn
    | pred n hn =>
      refine (h₁ (-n - 1)).symm.trans ?_
      rwa [sub_add_cancel]
  exact (h₀ n).trans (h₀ m).symm

/-! ### The twist zero: the braided dual -/

/-- The map `f ↦ f ∘ S` of the restricted dual. -/
def compAntipode (f : finiteDual k H) : finiteDual k H :=
  ⟨toConv (f.1.ofConv ∘ₗ antipode k), by
    obtain ⟨X, v, φ, hf⟩ := f.2
    refine ⟨X.dual, φ, Module.Dual.eval k X v, ofConv_injective (LinearMap.ext fun h => ?_)⟩
    rw [← hf]
    rfl⟩

/-- The operator of the braided dual on pure tensors. -/
theorem map_antipode_sandwich (Q Q' W : H ⊗[k] H) :
    TensorProduct.map (antipode k) (antipode k)
        (ComplementaryLemmas.TwistedBraidedDual.sandwich k H Q (W * Q')) =
      homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map
        (HopfAlgebra.sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
        (HopfAlgebra.sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
            (Algebra.TensorProduct.includeLeft (S := k)) Q' *
          Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
            (Algebra.TensorProduct.includeLeft (S := k))
            (TensorProduct.map (antipode k) (antipode k) Q)))
        (TensorProduct.map (antipode k) (antipode k) W) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]
  | tmul a b =>
    induction Q' using TensorProduct.induction_on with
    | zero => simp
    | add Q₁ Q₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, h₁, h₂]
    | tmul c d =>
      induction W using TensorProduct.induction_on with
      | zero => simp
      | add W₁ W₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
      | tmul w w' =>
        simp [HopfAlgebra.sandwich, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib,
          mul_assoc]

/-- **For the twist `0` this is the braided dual** of the library, carried along the antipode. -/
theorem compAntipode_braidedFiniteDualMul (hR : IsQuasitriangular R) (x y : finiteDual k H) :
    compAntipode (braidedFiniteDualMul hR.isUnit.unit x y) =
      kTwistedBraidedDualMul hR 0 (compAntipode x) (compAntipode y) := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  refine Eq.trans ?_ (kTwistedBraidedDualMul_apply hR 0 _ _ h).symm
  have hu := isUniversalRMatrix hR
  have h₁ : ∀ X : H ⊗[k] H, pair (compAntipode x ⊗ₜ compAntipode y) X =
      LinearMap.mul' k k (TensorProduct.map x.1.ofConv y.1.ofConv
        (TensorProduct.map (antipode k) (antipode k) X)) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul a b => rfl
  rw [zpow_zero, Units.val_one, mul_one, h₁, braidedComul_apply, hu.mul_comul,
    map_antipode_sandwich, hu.map_antipode, ← Hopf.comul_antipode]
  rfl

/-! ### Degenerate cases -/

/-- For a triangular R-matrix the product does not depend on the twist. -/
theorem kTwistedBraidedDualMul_of_triangular (hR : IsQuasitriangular R)
    (h : TensorProduct.comm k H H R * R = 1) (n : ℤ) :
    kTwistedBraidedDualMul hR n = kTwistedBraidedDualMul hR 0 := by
  have hd : doubleBraiding hR = 1 := by
    rw [doubleBraiding, mul_eq_one_iff_eq_inv, eq_comm, inv_eq_iff_mul_eq_one, eq_comm]
    exact Units.ext h.symm
  simp [kTwistedBraidedDualMul, hd]

/-- For `R = 1 ⊗ 1` every twisted braided dual is the restricted dual with its own product. -/
theorem kTwistedBraidedDualMul_one_tmul_one (hR : IsQuasitriangular (1 : H ⊗[k] H)) (n : ℤ)
    (x y : finiteDual k H) : kTwistedBraidedDualMul hR n x y = x * y := by
  rw [kTwistedBraidedDualMul_of_triangular hR (by simp [Algebra.TensorProduct.one_def]) n]
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  refine (kTwistedBraidedDualMul_apply hR 0 x y h).trans
    (Eq.trans ?_ (mul'_apply (x ⊗ₜ y) h).symm)
  rw [braidedComul_apply, zpow_zero, Units.val_one, mul_one, one_mul, Algebra.TensorProduct.one_def,
    sandwich_tmul, antipode_one, ← Algebra.TensorProduct.one_def, one_mul, mul_one]

/-- In the group algebra of any group with `R = 1 ⊗ 1` all twists give the product of the
restricted dual. -/
theorem kTwistedBraidedDualMul_monoidAlgebra (G : Type v) [Group G] (n : ℤ)
    (x y : finiteDual k (MonoidAlgebra k G)) :
    kTwistedBraidedDualMul (QuasitriangularSanity.isQuasitriangular_one_monoidAlgebra k G) n x y =
      x * y :=
  kTwistedBraidedDualMul_one_tmul_one _ n x y

/-! ### A noncommutative example -/

open Hopf.Sweedler in
/-- **Noncommutative example.** On Sweedler's algebra with the R-matrix `R_1` the square of the
coordinate along `x` has the value `2` at `g`. -/
theorem kTwistedBraidedDualMul_sweedler :
    (kTwistedBraidedDualMul isQuasitriangular_sweedler 0 sweedlerCoordinate
      sweedlerCoordinate).1.ofConv g = 2 := by
  rw [kTwistedBraidedDualMul_apply, zpow_zero, Units.val_one, mul_one, braidedComul_apply,
    comul_g (R := ℚ), rMatrix_sweedler]
  simp only [map_add, LinearMap.add_apply, sandwich_tmul, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, sweedlerCoordinate]
  simp
  norm_num

/-! ### The bicharacter example -/

section Bicharacter

open Hadic.FunctionMonoid

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]

theorem coregularRight_evaluation (a : G → k) (x : G) :
    coregularRight k (G → k) a (evaluation x) = a x • evaluation x :=
  rfl

theorem coregularLeft_evaluation (a : G → k) (x : G) :
    coregularLeft k (G → k) a (evaluation x) = a x • evaluation x :=
  Subtype.ext (ofConv_injective (LinearMap.ext fun h => mul_comm (h x) (a x)))

/-- In the positions `1`, `3` a function of two variables acts by its value at `(x, y)`. -/
theorem act₁₃_evaluation (t : (G → k) ⊗[k] (G → k)) (x y : G) :
    act₁₃ t (evaluation x ⊗ₜ evaluation y) = eval₂ k x y t • (evaluation x ⊗ₜ evaluation y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, map_add, add_smul]
  | tmul a b =>
    rw [eval₂_tmul, ← smul_tmul_smul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (coregularRight_evaluation a x) (coregularRight_evaluation b y)

/-- In the positions `1`, `4` a function of two variables acts by its value at `(x, y⁻¹)`. -/
theorem act₁₄_evaluation (t : (G → k) ⊗[k] (G → k)) (x y : G) :
    act₁₄ t (evaluation x ⊗ₜ evaluation y) = eval₂ k x y⁻¹ t • (evaluation x ⊗ₜ evaluation y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, map_add, add_smul]
  | tmul a b =>
    rw [eval₂_tmul, ← smul_tmul_smul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (coregularRight_evaluation a x)
      (coregularLeft_evaluation (antipode k b) y)

/-- **Value.** For the R-matrix of a bicharacter `χ`, the evaluations multiply by
`[x] · [y] = (χ(x,y) χ(y,x))ⁿ [xy]`. -/
theorem kTwistedBraidedDualMul_evaluation {χ χ' : G → G → k}
    (hinv : ∀ x y, χ x y * χ' x y = 1) (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z)
    (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z) (n : ℤ) (x y : G) :
    kTwistedBraidedDualMul (isQuasitriangular_ofFun₂ hinv hl hr) n (evaluation x) (evaluation y) =
      (χ x y * χ y x) ^ n • evaluation (x * y) := by
  have hd : eval₂ k x y
      (Units.val (doubleBraiding (isQuasitriangular_ofFun₂ hinv hl hr) ^ n)) =
        (χ x y * χ y x) ^ n := by
    have h := congrArg Units.val (map_zpow (Units.map (eval₂ k x y).toMonoidHom)
      (doubleBraiding (isQuasitriangular_ofFun₂ hinv hl hr)) n)
    refine h.trans ?_
    rw [Units.val_zpow_eq_zpow_val]
    refine congrArg (· ^ n) ?_
    change eval₂ k x y (ofFun₂ χ * TensorProduct.comm k (G → k) (G → k) (ofFun₂ χ)) = _
    rw [map_mul, eval₂_comm, eval₂_ofFun₂, eval₂_ofFun₂]
  have h1 : χ x y * χ x y⁻¹ = 1 := by
    have h1' : χ x 1 * χ x 1 = χ x 1 * 1 := by rw [← hr, mul_one, mul_one]
    rw [← hr, mul_inv_cancel]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hinv x 1)) h1'
  rw [kTwistedBraidedDualMul, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [act₁₄_evaluation, act₁₃_evaluation, map_smul, LinearMap.mul'_apply, evaluation_mul,
    hd, eval₂_ofFun₂, smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, h1, one_mul]

attribute [local instance] fact_prime_seven

theorem kTwistedBraidedDualMul_gen (n : ℤ) (c : ZMod 7)
    (hc : (cubicChar gen gen * cubicChar gen gen) ^ n = c) :
    kTwistedBraidedDualMul isQuasitriangular_cubicChar n
        (evaluation (k := ZMod 7) gen) (evaluation (k := ZMod 7) gen) =
      c • evaluation (k := ZMod 7) (gen * gen) :=
  (kTwistedBraidedDualMul_evaluation cubicChar_inv cubicChar_mul_left cubicChar_mul_right n
    gen gen).trans (congrArg (fun r : ZMod 7 => r • evaluation (k := ZMod 7) (gen * gen)) hc)

/-- **Example.** On `ℤ/3` over `𝔽₇`, with `g` the generator and `χ(g,g) = 2`: the square of `[g]`
is `[g²]` for `n = 0`, `4 [g²]` for `n = 1` and `2 [g²]` for `n = -1`. -/
theorem kTwistedBraidedDualMul_cubicChar :
    kTwistedBraidedDualMul isQuasitriangular_cubicChar 0
          (evaluation (k := ZMod 7) gen) (evaluation (k := ZMod 7) gen) =
        (1 : ZMod 7) • evaluation (k := ZMod 7) (gen * gen) ∧
      kTwistedBraidedDualMul isQuasitriangular_cubicChar 1
          (evaluation (k := ZMod 7) gen) (evaluation (k := ZMod 7) gen) =
        (4 : ZMod 7) • evaluation (k := ZMod 7) (gen * gen) ∧
      kTwistedBraidedDualMul isQuasitriangular_cubicChar (-1)
          (evaluation (k := ZMod 7) gen) (evaluation (k := ZMod 7) gen) =
        (2 : ZMod 7) • evaluation (k := ZMod 7) (gen * gen) :=
  ⟨kTwistedBraidedDualMul_gen 0 1 (zpow_zero _),
    kTwistedBraidedDualMul_gen 1 4 (by rw [cubicChar_gen, zpow_one]; decide),
    kTwistedBraidedDualMul_gen (-1) 2 (by
      rw [cubicChar_gen, zpow_neg, zpow_one]
      exact (eq_inv_of_mul_eq_one_left (by decide)).symm)⟩

end Bicharacter

end HopfAlgebra.KTwistedBraidedDualSanity

end
