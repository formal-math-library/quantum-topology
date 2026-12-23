import Canon.RepresentationTheory.GeometricLanglands.Oper.MonodromyFree
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.NormNum.Basic

open CategoryTheory Limits MonoidalCategory MonObj TensorProduct

noncomputable section

namespace CategoryTheory.MonodromyFreeSanity

/-- Agreement: for Mathlib bimodules, the balanced tensor product of the two actions is
`Bimod.TensorBimod.X`.
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
theorem balancedTensor_eq_tensorBimodX {C : Type*} [Category C] [MonoidalCategory C]
    [HasCoequalizers C] {R S T : Mon C} (P : Bimod R S) (Q : Bimod S T) :
    balancedTensor P.actRight Q.actLeft = Bimod.TensorBimod.X P Q :=
  rfl

/-- A monoid as a monoid object of `Type`. -/
instance monObjOfMonoid (G : Type) [Monoid G] : MonObj G :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of G)).mon

/-- For a monoid `G`, the map `G ⊗_G G → G` induced by multiplication is bijective. -/
theorem desc_bijective (G : Type) [Monoid G] (actN actM h : G ⊗ G ⟶ G)
    (hN : ∀ x y : G, actN ((x, y) : G ⊗ G) = x * y) (hM : ∀ x y : G, actM ((x, y) : G ⊗ G) = x * y)
    (hh : ∀ x y : G, h ((x, y) : G ⊗ G) = x * y)
    (w : actN ▷ G ≫ h = ((α_ G G G).hom ≫ G ◁ actM) ≫ h) :
    Function.Bijective (coequalizer.desc (f := actN ▷ G) (g := (α_ G G G).hom ≫ G ◁ actM) h w) := by
  set π := coequalizer.π (actN ▷ G) ((α_ G G G).hom ≫ G ◁ actM)
  have hdesc : ∀ p : G ⊗ G, coequalizer.desc h w (π p) = h p := fun p =>
    congrArg (fun f => f p) (coequalizer.π_desc h w)
  have hπ : ∀ x y : G, π ((x, y) : G ⊗ G) = π ((1, x * y) : G ⊗ G) := fun x y => by
    have e := congrArg (fun f => f (((1, x), y) : (G ⊗ G) ⊗ G))
      (coequalizer.condition (actN ▷ G) ((α_ G G G).hom ≫ G ◁ actM))
    change π ((actN ((1, x) : G ⊗ G), y) : G ⊗ G) = π ((1, actM ((x, y) : G ⊗ G)) : G ⊗ G) at e
    rwa [hN, hM, _root_.one_mul] at e
  have hsurj := surjective_of_epi π
  refine ⟨fun a b hab => ?_, fun z => ⟨π ((1, z) : G ⊗ G), by rw [hdesc, hh, _root_.one_mul]⟩⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := hsurj a
  obtain ⟨⟨x', y'⟩, rfl⟩ := hsurj b
  rw [hdesc, hdesc, hh, hh] at hab
  rw [hπ x y, hπ x' y', hab]

/-- Test (the degenerate case `ι = id`, `Op^{mon-free} = Op^mer`): for a monoid `G` acting on
itself, (3.15) `G ⊗_G G → G`, `g ⊗ h ↦ g · h`, is bijective.
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
theorem balancedTensorLift_bijective (G : Type) [Monoid G] :
    Function.Bijective (balancedTensorLift (𝟙 G) μ[G] μ[G] (MonObj.mul_assoc G) (𝟙 G)
      (by simp only [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp])) :=
  desc_bijective G _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _

/-- Characterisation: (3.15) sends the class of `b ⊗ m` to `b · ι^!(m)`.
Catalogue: rt-con-relative-tensor-product-functor-comparing-indcoh-monodromy-f. -/
theorem balancedTensorLift_apply (G : Type) [Monoid G] (b m : G) :
    balancedTensorLift (𝟙 G) μ[G] μ[G] (MonObj.mul_assoc G) (𝟙 G) (by
      simp only [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp])
      ((coequalizer.π _ _ : G ⊗ G ⟶ balancedTensor (G ◁ 𝟙 G ≫ μ[G]) μ[G]) ((b, m) : G ⊗ G)) =
      b * m :=
  congrArg (fun f : G ⊗ G ⟶ G => f ((b, m) : G ⊗ G)) (coequalizer.π_desc _ _)

/-- Test (the toy where `Sph^spec`, `QCoh(LS^reg)` and `IndCoh^*(Op^{mon-free})` are one monoid
`G` acting on itself and `ι_*` the identity): (3.17) `G ⊗_G G → G` is bijective, as the
spherical-quotient equivalence predicts; the unfactored composite `G ⊗ G → G` is not injective.
Catalogue: rt-con-spherical-quotient-comparison-functor-between-qcoh-regular-l. -/
theorem sphericalQuotientComparison_bijective (G : Type) [Monoid G] :
    Function.Bijective (sphericalQuotientComparison μ[G] μ[G] μ[G] (𝟙 G) (by
      simp only [Category.comp_id, Category.assoc]; exact MonObj.mul_assoc G)) :=
  desc_bijective G _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _

/-- Characterisation: (3.17) sends the class of `q ⊗ o` to `ι_*(q · o)`.
Catalogue: rt-con-spherical-quotient-comparison-functor-between-qcoh-regular-l. -/
theorem sphericalQuotientComparison_apply (G : Type) [Monoid G] (q o : G) :
    sphericalQuotientComparison μ[G] μ[G] μ[G] (𝟙 G) (by
      simp only [Category.comp_id, Category.assoc]; exact MonObj.mul_assoc G)
      ((coequalizer.π _ _ : G ⊗ G ⟶ balancedTensor μ[G] μ[G]) ((q, o) : G ⊗ G)) = q * o :=
  congrArg (fun f : G ⊗ G ⟶ G => f ((q, o) : G ⊗ G)) (coequalizer.π_desc _ _)

end CategoryTheory.MonodromyFreeSanity

namespace AlgHom.MonodromyFreeSanity

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Algebra R A]
  [Algebra R B] [Algebra R C]

/-- Degenerate case (`MOp^reg = Op^reg`): the extensions of `ρ` along the identity are `{ρ}`.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
theorem extensionsAlong_id (ρ : A →ₐ[R] C) : extensionsAlong (AlgHom.id R A) ρ = {ρ} :=
  Set.ext fun ρ' => by
    simp only [extensionsAlong, Set.mem_ofPred_eq, AlgHom.comp_id, Set.mem_singleton_iff]

/-- Characterisation: along a surjection `φ` an extension is unique if it exists.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
theorem extensionsAlong_subsingleton (φ : A →ₐ[R] B) (hφ : Function.Surjective φ)
    (ρ : A →ₐ[R] C) : (extensionsAlong φ ρ).Subsingleton := by
  intro ρ₁ h₁ ρ₂ h₂
  have e : ρ₁.comp φ = ρ₂.comp φ := (h₁ : ρ₁.comp φ = ρ).trans (h₂ : ρ₂.comp φ = ρ).symm
  ext b
  obtain ⟨a, rfl⟩ := hφ b
  exact congrArg (fun f : A →ₐ[R] C => f a) e

end AlgHom.MonodromyFreeSanity

namespace Representation.MonodromyFreeSanity

/-- The sign representation of `ℤˣ` on `ℚ`. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun g := ((g : ℤ) : ℚ) • LinearMap.id
  map_one' := LinearMap.ext fun x => by
    change (((1 : ℤˣ) : ℤ) : ℚ) * x = x
    simp only [Units.val_one, Int.cast_one, _root_.one_mul]
  map_mul' g h := LinearMap.ext fun x => by
    change (((g * h : ℤˣ) : ℤ) : ℚ) * x = ((g : ℤ) : ℚ) * (((h : ℤ) : ℚ) * x)
    push_cast
    ring

/-- `sign(g) x = g x`. -/
theorem signRep_apply (g : ℤˣ) (x : ℚ) : signRep g x = ((g : ℤ) : ℚ) * x := rfl

section Induced

variable {k G : Type*} (O : Type*) [CommRing k] [Group G] [CommRing O] [Algebra k O]
  [MulSemiringAction G O] [SMulCommClass G k O]

/-- The sections are the diagonal invariants. -/
theorem mem_inducedSections_iff {W : Type*} [AddCommGroup W] [Module k W]
    (ρW : Representation k G W) (x : O ⊗[k] W) :
    x ∈ inducedSections O ρW ↔ ∀ g, (ofDistribMulAction k G O).tprod ρW g x = x :=
  Iff.rfl

/-- `rid` intertwines `f ⊗ id` with `f`. -/
theorem rid_map_id (f : O →ₗ[k] O) (x : O ⊗[k] k) :
    _root_.TensorProduct.rid k O (TensorProduct.map f LinearMap.id x) =
      f (_root_.TensorProduct.rid k O x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p c =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, _root_.TensorProduct.rid_tmul,
      map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Degenerate case (`W = k` trivial): `rid : O ⊗ k ≅ O` carries the sections onto
`O^G = O(MOp^reg)`.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
theorem inducedSections_trivial_map_rid :
    ((inducedSections O (trivial k G k)).restrictScalars k).map
        (_root_.TensorProduct.rid k O).toLinearMap =
      Subalgebra.toSubmodule (FixedPoints.subalgebra k O G) := by
  have htriv : ∀ g, trivial k G k g = LinearMap.id := fun g => LinearMap.ext fun _ => rfl
  ext y
  change (∃ x, x ∈ inducedSections O (trivial k G k) ∧ _root_.TensorProduct.rid k O x = y) ↔
    ∀ g : G, g • y = y
  simp only [mem_inducedSections_iff, tprod_apply, htriv]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    conv_rhs => rw [← hx g]
    rw [rid_map_id, ofDistribMulAction_apply_apply]
  · intro hy
    refine ⟨(_root_.TensorProduct.rid k O).symm y, fun g => ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    apply (_root_.TensorProduct.rid k O).injective
    rw [rid_map_id, LinearEquiv.apply_symm_apply, ofDistribMulAction_apply_apply, hy g]

end Induced

open _root_.Equiv (Perm swap)

/-- `ℤˣ → Aut(ℚ × ℚ)`, `-1 ↦` the swap of the factors. -/
def swapOfSign : ℤˣ →* RingAut (ℚ × ℚ) where
  toFun u := if u = 1 then 1 else RingEquiv.prodComm
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact RingEquiv.ext fun _ => rfl

/-- `Perm (Fin 2)` acting on `ℚ × ℚ` by ring automorphisms, odd permutations swapping. -/
instance permAction : MulSemiringAction (Perm (Fin 2)) (ℚ × ℚ) :=
  MulSemiringAction.compHom (ℚ × ℚ) (swapOfSign.comp Perm.sign)

/-- The action is `ℚ`-linear. -/
instance : SMulCommClass (Perm (Fin 2)) ℚ (ℚ × ℚ) :=
  ⟨fun g c x => map_rat_smul (swapOfSign (Perm.sign g)) c x⟩

/-- The transposition acts by the swap. -/
theorem swap_smul (x : ℚ × ℚ) : (swap (0 : Fin 2) 1) • x = (x.2, x.1) := by
  change swapOfSign (Perm.sign (swap (0 : Fin 2) 1)) x = _
  rw [Perm.sign_swap (by decide)]
  rfl

/-- The sign representation of `Perm (Fin 2)` on `ℚ`. -/
def signPerm : Representation ℚ (Perm (Fin 2)) ℚ :=
  signRep.comp Perm.sign

/-- The twist is used. For `O = ℚ × ℚ` (odd permutations swapping) and `W = sign`,
`(1, -1) ⊗ 1` is a section: the swap and the sign both negate it.
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
theorem antidiag_tmul_one_mem_inducedSections_sign :
    ((1, -1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∈ inducedSections (ℚ × ℚ) signPerm := by
  intro g
  rw [tprod_apply, TensorProduct.map_tmul, ofDistribMulAction_apply_apply]
  change swapOfSign (Perm.sign g) ((1, -1) : ℚ × ℚ) ⊗ₜ[ℚ] signRep (Perm.sign g) (1 : ℚ) = _
  rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> rw [h, signRep_apply]
  · change ((1, -1) : ℚ × ℚ) ⊗ₜ[ℚ] ((((1 : ℤˣ) : ℤ) : ℚ) * 1) = _
    rw [Units.val_one, Int.cast_one, _root_.one_mul]
  · change ((-1, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((((-1 : ℤˣ) : ℤ) : ℚ) * 1) = _
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      TensorProduct.tmul_neg, ← TensorProduct.neg_tmul, Prod.neg_mk, neg_neg]

/-- Non-instance: for `W = ℚ` trivial, `(1, -1) ⊗ 1` is not a section (the swap moves it).
Catalogue: rt-con-extension-o-opreg-action-wg-crit-o-mopreg-induced-vector-bun. -/
theorem antidiag_tmul_one_not_mem_inducedSections_trivial :
    ((1, -1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∉ inducedSections (ℚ × ℚ) (trivial ℚ (Perm (Fin 2)) ℚ) := by
  intro h
  have e := congrArg (fun t : (ℚ × ℚ) ⊗[ℚ] ℚ => (_root_.TensorProduct.rid ℚ (ℚ × ℚ) t).1)
    (h (swap 0 1))
  simp only [tprod_apply, TensorProduct.map_tmul, ofDistribMulAction_apply_apply, swap_smul,
    trivial_apply, _root_.TensorProduct.rid_tmul, one_smul] at e
  norm_num at e

end Representation.MonodromyFreeSanity

namespace AlgHom.MonodromyFreeSanity

variable {k A U : Type*} [CommRing k] [Ring A] [Ring U] [Algebra k A] [Algebra k U]

/-- Test (BD 5.6.3): `f : U^0/I·U^0 → U_0^♮` is surjective.
Catalogue: rt-con-u-0-identification-z-image-u. -/
theorem imageFactorization_surjective (ψ : A →ₐ[k] U) (J : Ideal A) [J.IsTwoSided]
    (hJ : ∀ a ∈ J, ψ a = 0) : Function.Surjective (ψ.imageFactorization J hJ) := by
  intro y
  obtain ⟨a, ha⟩ := ψ.mem_range.1 y.2
  exact ⟨Ideal.Quotient.mk J a, Subtype.ext ha⟩

/-- Characterisation: when `J` is all of `ker ψ`, `f` is injective (an isomorphism onto `U_0^♮`).
Catalogue: rt-con-u-0-identification-z-image-u. -/
theorem imageFactorization_injective (ψ : A →ₐ[k] U) (J : Ideal A) [J.IsTwoSided]
    (hJ : ∀ a ∈ J, ψ a = 0) (hker : ∀ a, ψ a = 0 → a ∈ J) :
    Function.Injective (ψ.imageFactorization J hJ) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have e : ψ a = ψ b := congrArg Subtype.val hxy
  rw [Ideal.Quotient.eq]
  exact hker _ (by rw [map_sub, e, sub_self])

end AlgHom.MonodromyFreeSanity

namespace Submodule.MonodromyFreeSanity

variable {k U M : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup M] [Module U M]

/-- Degenerate case: every element annihilates the vacuum `0`, so `U_i^♭ = U_i^♮`.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilator_zero (Ui : Submodule k U) : Ui.vacuumAnnihilator (0 : M) = Ui :=
  inf_eq_left.2 fun u _ => show u • (0 : M) = 0 from smul_zero u

/-- Degenerate case: `U_i^♮ = ⊥` gives `U_i^♭ = ⊥`.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilator_bot (v : M) : (⊥ : Submodule k U).vacuumAnnihilator v = ⊥ :=
  bot_inf_eq _

/-- For `ℚ × ℚ` acting on itself with vacuum `(1, 0)` and `U^♮ = ⊤`, `(0, 1)` annihilates
the vacuum and `(1, 0)` does not.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilator_prod :
    ((0, 1) : ℚ × ℚ) ∈ (⊤ : Submodule ℚ (ℚ × ℚ)).vacuumAnnihilator ((1, 0) : ℚ × ℚ) ∧
      ((1, 0) : ℚ × ℚ) ∉ (⊤ : Submodule ℚ (ℚ × ℚ)).vacuumAnnihilator ((1, 0) : ℚ × ℚ) := by
  refine ⟨⟨Submodule.mem_top, show ((0, 1) : ℚ × ℚ) • ((1, 0) : ℚ × ℚ) = 0 by
    ext <;> simp only [smul_eq_mul, Prod.mk_mul_mk, _root_.mul_one, mul_zero, Prod.fst_zero,
      Prod.snd_zero]⟩, fun h => ?_⟩
  have e : ((1, 0) : ℚ × ℚ) • ((1, 0) : ℚ × ℚ) = 0 := h.2
  have e1 := congrArg Prod.fst e
  norm_num at e1

/-- Characterisation: the natural map sends the class of `u ∈ U_1^♭` to the class of `u ∈ U_1^♮`.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilatorQuotientMap_mk (U₀ U₁ : Submodule k U) (v : M)
    (u : U₁.vacuumAnnihilator v) :
    vacuumAnnihilatorQuotientMap U₀ U₁ v (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨u.1, u.2.1⟩ :=
  rfl

/-- Characterisation: the natural map `U_1^♭/U_0^♭ → U_1^♮/U_0^♮` is injective, for all
`U_0`, `U_1` and `v` (its kernel is `(U_1^♭ ∩ U_0^♮)/U_0^♭ = 0`).
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilatorQuotientMap_injective (U₀ U₁ : Submodule k U) (v : M) :
    Function.Injective (vacuumAnnihilatorQuotientMap U₀ U₁ v) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [vacuumAnnihilatorQuotientMap_mk, vacuumAnnihilatorQuotientMap_mk,
    Submodule.Quotient.eq] at hxy
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_comap.2 (Submodule.mem_inf.2 ⟨Submodule.mem_comap.1 hxy, (x - y).2.2⟩)

/-- Degenerate case: for the vacuum `0`, `U_i^♭ = U_i^♮` and the natural map is bijective.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilatorQuotientMap_bijective_zero (U₀ U₁ : Submodule k U) :
    Function.Bijective (vacuumAnnihilatorQuotientMap U₀ U₁ (0 : M)) := by
  refine ⟨vacuumAnnihilatorQuotientMap_injective U₀ U₁ 0, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk ⟨y.1, Submodule.mem_inf.2 ⟨y.2,
    show y.1 • (0 : M) = 0 from smul_zero _⟩⟩, rfl⟩

/-- Characterisation: (292) lifts (291) through the natural map `U_1^♭/U_0^♭ → U_1^♮/U_0^♮`.
Catalogue: rt-con-u-i-vacuum-annihilator-version-u-i-induced-map. -/
theorem vacuumAnnihilatorQuotientMap_cotangentMap {Z : Type*} [CommRing Z] [Algebra k Z]
    {I : Ideal Z} (U₀ U₁ : Submodule k U) (v : M) (m : I.Cotangent →ₗ[k] U₁ ⧸ U₀.comap U₁.subtype)
    (hbij : Function.Bijective (vacuumAnnihilatorQuotientMap U₀ U₁ v)) (x : I.Cotangent) :
    vacuumAnnihilatorQuotientMap U₀ U₁ v (vacuumAnnihilatorCotangentMap U₀ U₁ v m hbij x) = m x :=
  (LinearEquiv.ofBijective _ hbij).apply_symm_apply (m x)

end Submodule.MonodromyFreeSanity
