import Canon.Algebra.Lie.Bialgebra.Deformation
import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Published.LieBialgebra.EnvelopingModule

/-!
# Tests for the enveloping algebra as a Drinfeld–Yetter module

* The coaction kills `1`. It is computed at the products with an element of `L` on the left, and on
  the Lie bialgebra it is the negative of the cobracket.
* The module is free on a vector that is killed by the coaction: for such a vector `v` of a
  Drinfeld–Yetter module there is exactly one morphism that sends `1` to `v`.
* There is only one structure of a Drinfeld–Yetter module on the enveloping algebra with the left
  multiplication as action and a coaction that kills `1`.
* The dual of `L` acts on the enveloping algebra as on the Verma module of the double of `L`.
* The coaction is computed for the non-abelian Lie algebra of dimension two with a standard
  cobracket, where the zero map is no coaction, and it vanishes if the cobracket does.
-/

namespace Published.LieBialgebra

namespace EnvelopingModuleTest

open TensorProduct UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-! ### The coaction -/

/-- The action is the left multiplication. -/
theorem lie_eq_mul (x : L) (u : UniversalEnvelopingAlgebra R L) : ⁅x, u⁆ = ι R x * u :=
  rfl

/-- The coaction kills `1`. -/
theorem coaction_one (B : LieBialgebra R L) : (envelopingModule B).coaction 1 = 0 := by
  simp [envelopingModule]

/-- The value of the coaction at the product of an element of `L` and an element of `U(L)`. -/
theorem coaction_ι_mul (B : LieBialgebra R L) (x : L) (u : UniversalEnvelopingAlgebra R L) :
    (envelopingModule B).coaction (ι R x * u) =
      (LieAlgebra.ad R L x).rTensor _ ((envelopingModule B).coaction u) +
        (LinearMap.mulLeft R (ι R x)).lTensor L ((envelopingModule B).coaction u) -
        (LinearMap.mulRight R u ∘ₗ (ι R : L →ₗ⁅R⁆ _).toLinearMap).lTensor L (B.cobracket x) := by
  have h1 : ∀ m : L ⊗[R] UniversalEnvelopingAlgebra R L, ⁅x, m⁆ =
      (LieAlgebra.ad R L x).rTensor _ m + (LinearMap.mulLeft R (ι R x)).lTensor L m := by
    intro m
    induction m with
    | zero => simp
    | tmul a v => rfl
    | add m n hm hn =>
      rw [lie_add, hm, hn, map_add, map_add]
      abel
  have h2 : ∀ t : L ⊗[R] L,
      (actionMap R L _).lTensor L (TensorProduct.assoc R L L _ (t ⊗ₜ[R] u)) =
        (LinearMap.mulRight R u ∘ₗ (ι R : L →ₗ⁅R⁆ _).toLinearMap).lTensor L t := by
    intro t
    induction t with
    | zero => simp
    | tmul a b => rfl
    | add s t hs ht => rw [add_tmul, map_add, map_add, hs, ht, map_add]
  rw [← h1, ← h2]
  exact (envelopingModule B).coaction_lie x u

/-- On `L` the coaction is the negative of the cobracket. -/
theorem coaction_ι (B : LieBialgebra R L) (x : L) :
    (envelopingModule B).coaction (ι R x) =
      -(ι R : L →ₗ⁅R⁆ _).toLinearMap.lTensor L (B.cobracket x) := by
  have h := coaction_ι_mul B x 1
  rwa [coaction_one, map_zero, map_zero, zero_add, zero_sub, mul_one, LinearMap.mulRight_one,
    LinearMap.id_comp] at h

/-! ### Freeness and uniqueness -/

section Free

variable [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- For a vector of a Drinfeld–Yetter module that is killed by the coaction there is exactly one
morphism from the enveloping algebra that sends `1` to this vector. -/
theorem existsUnique_isHom {B : LieBialgebra R L} (M : DrinfeldYetterModule B V) (v : V)
    (hv : M.coaction v = 0) :
    ∃! f : UniversalEnvelopingAlgebra R L →ₗ[R] V,
      DrinfeldYetterModule.IsHom LieHom.id (envelopingModule B) M f ∧ f 1 = v := by
  obtain ⟨f, hf, hf1⟩ : ∃ f : UniversalEnvelopingAlgebra R L →ₗ[R] V,
      (∀ (x : L) (u : UniversalEnvelopingAlgebra R L), f ⁅x, u⁆ = ⁅x, f u⁆) ∧ f 1 = v := by
    refine ⟨LinearMap.applyₗ v ∘ₗ
      (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V)).toLinearMap, fun x u => ?_, ?_⟩
    · rw [lie_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, lift_ι_apply]
      rfl
    · simp
  refine ⟨f, ⟨⟨hf, LinearMap.ext fun u => ?_⟩, hf1⟩, fun g hg => LinearMap.ext fun u => ?_⟩
  · have h1 : ∀ (x : L) (m : L ⊗[R] UniversalEnvelopingAlgebra R L),
        f.lTensor L ⁅x, m⁆ = ⁅x, f.lTensor L m⁆ := by
      intro x m
      induction m with
      | zero => simp
      | tmul a u => simp [TensorProduct.LieModule.lie_tmul_right, hf]
      | add m n hm hn => simp only [lie_add, map_add, hm, hn]
    have h2 : ∀ (t : L ⊗[R] L) (u : UniversalEnvelopingAlgebra R L),
        f.lTensor L ((actionMap R L _).lTensor L (TensorProduct.assoc R L L _ (t ⊗ₜ u))) =
          (actionMap R L V).lTensor L (TensorProduct.assoc R L L V (t ⊗ₜ f u)) := by
      intro t u
      induction t with
      | zero => simp
      | tmul a b => simp [actionMap, hf]
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    change f.lTensor L ((envelopingModule B).coaction u) = M.coaction (f u)
    induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => rw [coaction_one, hf1, hv, map_zero]
    | add a c ha hc => simp only [map_add, ha, hc]
    | smul c a ha => simp only [map_smul, ha]
    | ι_mul x u hu =>
      rw [← lie_eq_mul, (envelopingModule B).coaction_lie, map_sub, h1, h2, hu, hf, M.coaction_lie]
  · induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => rw [hg.2, hf1]
    | add a c ha hc => rw [map_add, map_add, ha, hc]
    | smul c a ha => rw [map_smul, map_smul, ha]
    | ι_mul x u hu => rw [← lie_eq_mul, hf, ← hu, hg.1.map_lie, LieHom.id_apply]

end Free

/-- There is only one structure of a Drinfeld–Yetter module on the enveloping algebra whose coaction
kills `1`. -/
theorem eq_envelopingModule {B : LieBialgebra R L}
    (M : DrinfeldYetterModule B (UniversalEnvelopingAlgebra R L)) (h : M.coaction 1 = 0) :
    M = envelopingModule B := by
  have h1 : M.coaction = (envelopingModule B).coaction := by
    refine LinearMap.ext fun u => ?_
    induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => rw [h, coaction_one]
    | add a c ha hc => rw [map_add, map_add, ha, hc]
    | smul c a ha => rw [map_smul, map_smul, ha]
    | ι_mul x u hu =>
      rw [← lie_eq_mul, M.coaction_lie, (envelopingModule B).coaction_lie, hu]
  cases M
  cases hB : envelopingModule B
  rw [hB] at h1
  cases h1
  rfl

/-- If the cobracket is zero, so is the coaction. -/
theorem coaction_eq_zero (B : LieBialgebra R L) (h : B.cobracket = 0) :
    (envelopingModule B).coaction = 0 := by
  rw [← eq_envelopingModule ⟨0, by simp, by simp [h]⟩ rfl]

/-! ### The Verma module -/

/-- The action of a linear form `f` on `L` on the enveloping algebra, by `u ↦ (f ⊗ 1) (ρ u)` for the
coaction `ρ`. -/
noncomputable def dualAction (B : LieBialgebra R L) (f : Module.Dual R L) :
    Module.End R (UniversalEnvelopingAlgebra R L) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ f.rTensor _ ∘ₗ (envelopingModule B).coaction

/-- The dual of `L` kills `1`. -/
theorem dualAction_one (B : LieBialgebra R L) (f : Module.Dual R L) : dualAction B f 1 = 0 := by
  simp [dualAction, coaction_one]

/-- The operators of the linear forms satisfy the commutation relations of the double of `L` with
the elements of `L`: the bracket of `x` and `f` is `x · f - (1 ⊗ f) (δ x)`. -/
theorem dualAction_ι_mul (B : LieBialgebra R L) (f : Module.Dual R L) (x : L)
    (u : UniversalEnvelopingAlgebra R L) :
    dualAction B f (ι R x * u) = ι R x * dualAction B f u -
      (dualAction B ⁅x, f⁆ u -
        ι R (TensorProduct.rid R L (f.lTensor L (B.cobracket x))) * u) := by
  have h1 : ∀ m : L ⊗[R] UniversalEnvelopingAlgebra R L,
      TensorProduct.lid R _ (f.rTensor _ ((LieAlgebra.ad R L x).rTensor _ m)) =
        -TensorProduct.lid R _ ((⁅x, f⁆ : Module.Dual R L).rTensor _ m) := by
    intro m
    induction m with
    | zero => simp
    | tmul a v => simp
    | add m n hm hn => simp only [map_add, hm, hn, neg_add]
  have h2 : ∀ m : L ⊗[R] UniversalEnvelopingAlgebra R L,
      TensorProduct.lid R _ (f.rTensor _ ((LinearMap.mulLeft R (ι R x)).lTensor L m)) =
        ι R x * TensorProduct.lid R _ (f.rTensor _ m) := by
    intro m
    induction m with
    | zero => simp
    | tmul a v => simp
    | add m n hm hn => simp only [map_add, hm, hn, mul_add]
  have h3 : ∀ t : L ⊗[R] L, TensorProduct.lid R _ (f.rTensor _
      ((LinearMap.mulRight R u ∘ₗ (ι R : L →ₗ⁅R⁆ _).toLinearMap).lTensor L t)) =
        ι R (TensorProduct.rid R L (f.lTensor L (TensorProduct.comm R L L t))) * u := by
    intro t
    induction t with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht, add_mul]
  have h4 := _root_.LieBialgebra.comm_cobracket_eq_neg B x
  simp only [dualAction, LinearMap.comp_apply, LinearEquiv.coe_coe, coaction_ι_mul, map_add,
    map_sub, h1, h2, h3, h4, map_neg, neg_mul]
  abel

/-- The operators of the linear forms represent the Lie algebra dual to the cobracket. -/
theorem dualAction_dualBracket (B : LieBialgebra R L) (f g : Module.Dual R L) :
    dualAction B (B.dualBracket f g) =
      dualAction B f * dualAction B g - dualAction B g * dualAction B f := by
  have h1 : ∀ m : L ⊗[R] UniversalEnvelopingAlgebra R L,
      TensorProduct.lid R _ ((B.dualBracket f g).rTensor _ m) =
        TensorProduct.lid R _ (g.rTensor _ (TensorProduct.lid R _ (f.rTensor _
          (TensorProduct.assoc R L L _ (B.cobracket.rTensor _ m))))) := by
    intro m
    induction m with
    | zero => simp
    | add m n hm hn => simp only [map_add, hm, hn]
    | tmul a v =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      change TensorProduct.dualDistrib R L L (f ⊗ₜ g) (B.cobracket a) • v = _
      induction B.cobracket a with
      | zero => simp
      | add s t hs ht => simp only [map_add, add_smul, add_tmul, hs, ht]
      | tmul p q => simp [mul_smul]
  have h2 : ∀ (f g : Module.Dual R L) (m : L ⊗[R] UniversalEnvelopingAlgebra R L),
      TensorProduct.lid R _ (g.rTensor _ (TensorProduct.lid R _ (f.rTensor _
        ((envelopingModule B).coaction.lTensor L m)))) =
      dualAction B g (TensorProduct.lid R _ (f.rTensor _ m)) := by
    intro f g m
    induction m with
    | zero => simp
    | add m n hm hn => simp only [map_add, hm, hn]
    | tmul a v => simp [dualAction]
  have h3 : ∀ n : L ⊗[R] (L ⊗[R] UniversalEnvelopingAlgebra R L),
      TensorProduct.lid R _ (g.rTensor _ (TensorProduct.lid R _ (f.rTensor _
        (TensorProduct.leftComm R L L _ n)))) =
      TensorProduct.lid R _ (f.rTensor _ (TensorProduct.lid R _ (g.rTensor _ n))) := by
    intro n
    induction n with
    | zero => simp
    | add m n hm hn => simp only [map_add, hm, hn]
    | tmul a m =>
      induction m with
      | zero => simp
      | add m n hm hn => simp only [tmul_add, map_add, hm, hn]
      | tmul b v => simp [smul_smul, mul_comm]
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  change TensorProduct.lid R _ ((B.dualBracket f g).rTensor _ ((envelopingModule B).coaction u)) = _
  have h4 := LinearMap.congr_fun (envelopingModule B).comodule u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply] at h4
  rw [h1, h4, map_sub, map_sub, map_sub, map_sub, h3, h2, h2]
  rfl

/-! ### The non-abelian Lie algebra of dimension two -/

section Affine

open AffineDerivationExample AffineLie

/-- For the Lie algebra with basis `x`, `y` and bracket `⁅x, y⁆ = y`, and the cobracket with
`δ x = 0` and `δ y = x ⊗ y - y ⊗ x`, the coaction at `y`. -/
theorem coaction_standard :
    (envelopingModule standard).coaction (ι ℚ y) = y ⊗ₜ ι ℚ x - x ⊗ₜ ι ℚ y := by
  rw [coaction_ι, standard_cobracket_apply, snd_y, one_smul, wedge, map_sub, neg_sub]
  rfl

/-- In this example, the coaction at the square of `y`. -/
theorem coaction_standard_sq :
    (envelopingModule standard).coaction (ι ℚ y ^ 2) =
      (2 : ℚ) • (y ⊗ₜ (ι ℚ x * ι ℚ y) - x ⊗ₜ (ι ℚ y ^ 2)) := by
  have h1 : ι ℚ y * ι ℚ x = ι ℚ x * ι ℚ y - ι ℚ y := by
    have h := (ι ℚ).map_lie x y
    rw [lie_x_y, LieRing.of_associative_ring_bracket] at h
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← h]
  rw [pow_two, coaction_ι_mul, coaction_standard, standard_cobracket_apply, snd_y, one_smul, wedge]
  simp only [map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieAlgebra.ad_apply, lie_self,
    lie_y_x, LinearMap.mulLeft_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LieHom.coe_toLinearMap, zero_tmul, zero_sub, h1, neg_tmul, tmul_sub, two_smul]
  abel

/-- In this example the zero map is no coaction on the enveloping algebra. -/
theorem coaction_ne_zero
    (M : DrinfeldYetterModule standard (UniversalEnvelopingAlgebra ℚ AffineLie)) :
    M.coaction ≠ 0 := by
  intro h
  have h1 := coaction_standard
  rw [← eq_envelopingModule M (by rw [h, LinearMap.zero_apply]), h, LinearMap.zero_apply] at h1
  have h2 := congrArg (fun m => UniversalEnvelopingAlgebra.lift ℚ (LieAlgebra.ad ℚ AffineLie)
    (TensorProduct.lid ℚ _ (fstL.rTensor _ m)) x) h1
  simp only [map_sub, map_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, fstL_apply, fst_x,
    fst_y, one_smul, zero_smul, zero_sub, map_neg, lift_ι_apply, LinearMap.neg_apply,
    LieAlgebra.ad_apply, lie_y_x, neg_neg, LinearMap.zero_apply] at h2
  exact y_ne_zero h2.symm

end Affine

end EnvelopingModuleTest

end Published.LieBialgebra
