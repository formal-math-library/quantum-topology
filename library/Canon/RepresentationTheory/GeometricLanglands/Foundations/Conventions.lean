import Canon.RepresentationTheory.Lie.HarishChandraPair
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Instances.ZMod

universe v u

open CategoryTheory Limits TensorProduct

def Field.HasFiniteModPowGaloisCohomology (k : Type u) [Field k] (ℓ : ℕ) : Prop :=
  ∀ k' : IntermediateField k (AlgebraicClosure k), FiniteDimensional k k' → ∀ i n : ℕ,
    Finite (continuousCohomology i (TopRep.of (ContRepresentation.trivial
      (ULift.{u} (ZMod (ℓ ^ n))) (AlgebraicClosure k ≃ₐ[k'] AlgebraicClosure k)
      (ULift.{u} (ZMod (ℓ ^ n))))))

structure CategoryTheory.InternalGroupoid {C : Type u} [Category.{v} C] [HasPullbacks C]
    (S : C) where
  G : C
  l : G ⟶ S
  r : G ⟶ S
  m : pullback r l ⟶ G
  inv : G ⟶ G
  unit : S ⟶ G
  m_l : m ≫ l = pullback.fst r l ≫ l
  m_r : m ≫ r = pullback.snd r l ≫ r
  assoc : ∀ {T : C} (a b c : T ⟶ G) (hab : a ≫ r = b ≫ l) (hbc : b ≫ r = c ≫ l) h₁ h₂,
    pullback.lift (pullback.lift a b hab ≫ m) c h₁ ≫ m =
      pullback.lift a (pullback.lift b c hbc ≫ m) h₂ ≫ m
  unit_l : unit ≫ l = 𝟙 S
  unit_r : unit ≫ r = 𝟙 S
  unit_m : ∀ h, pullback.lift (l ≫ unit) (𝟙 G) h ≫ m = 𝟙 G
  m_unit : ∀ h, pullback.lift (𝟙 G) (r ≫ unit) h ≫ m = 𝟙 G
  inv_l : inv ≫ l = r
  inv_r : inv ≫ r = l
  inv_m : ∀ h, pullback.lift inv (𝟙 G) h ≫ m = r ≫ unit
  m_inv : ∀ h, pullback.lift (𝟙 G) inv h ≫ m = l ≫ unit

abbrev AlgebraicGeometry.Scheme.Groupoid (S : AlgebraicGeometry.Scheme.{u}) :=
  CategoryTheory.InternalGroupoid S

namespace CategoryTheory.InternalGroupoid

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasBinaryProducts C] {S S₁ : C}
  (Γ : InternalGroupoid S) (i : S₁ ⟶ S)

private noncomputable abbrev resG : C := pullback (prod.lift Γ.l Γ.r) (prod.map i i)

private noncomputable def resι : resG Γ i ⟶ Γ.G := pullback.fst _ _

private noncomputable def resL : resG Γ i ⟶ S₁ := pullback.snd _ _ ≫ prod.fst

private noncomputable def resR : resG Γ i ⟶ S₁ := pullback.snd _ _ ≫ prod.snd

private theorem resι_l : resι Γ i ≫ Γ.l = resL Γ i ≫ i := by
  have h := pullback.condition (f := prod.lift Γ.l Γ.r) (g := prod.map i i) =≫ prod.fst
  simp only [Category.assoc, prod.lift_fst, prod.map_fst] at h
  rw [resL, Category.assoc]
  exact h

private theorem resι_r : resι Γ i ≫ Γ.r = resR Γ i ≫ i := by
  have h := pullback.condition (f := prod.lift Γ.l Γ.r) (g := prod.map i i) =≫ prod.snd
  simp only [Category.assoc, prod.lift_snd, prod.map_snd] at h
  rw [resR, Category.assoc]
  exact h

private theorem resι_cancel [Mono i] {T : C} {a b : T ⟶ resG Γ i}
    (h : a ≫ resι Γ i = b ≫ resι Γ i) : a = b :=
  (cancel_mono (pullback.fst (prod.lift Γ.l Γ.r) (prod.map i i))).1 h

private theorem resLift_cond {T : C} (f : T ⟶ Γ.G) (x y : T ⟶ S₁) (hx : f ≫ Γ.l = x ≫ i)
    (hy : f ≫ Γ.r = y ≫ i) : f ≫ prod.lift Γ.l Γ.r = prod.lift x y ≫ prod.map i i := by
  ext <;> simp only [prod.comp_lift, hx, hy, prod.lift_map]

private noncomputable def resLift {T : C} (f : T ⟶ Γ.G) (x y : T ⟶ S₁) (hx : f ≫ Γ.l = x ≫ i)
    (hy : f ≫ Γ.r = y ≫ i) : T ⟶ resG Γ i :=
  pullback.lift f (prod.lift x y) (resLift_cond Γ i f x y hx hy)

private theorem resLift_ι {T : C} (f : T ⟶ Γ.G) (x y : T ⟶ S₁) (hx : f ≫ Γ.l = x ≫ i)
    (hy : f ≫ Γ.r = y ≫ i) : resLift Γ i f x y hx hy ≫ resι Γ i = f :=
  pullback.lift_fst _ _ _

private theorem resLift_l {T : C} (f : T ⟶ Γ.G) (x y : T ⟶ S₁) (hx : f ≫ Γ.l = x ≫ i)
    (hy : f ≫ Γ.r = y ≫ i) : resLift Γ i f x y hx hy ≫ resL Γ i = x := by
  rw [resLift, resL, pullback.lift_snd_assoc, prod.lift_fst]

private theorem resLift_r {T : C} (f : T ⟶ Γ.G) (x y : T ⟶ S₁) (hx : f ≫ Γ.l = x ≫ i)
    (hy : f ≫ Γ.r = y ≫ i) : resLift Γ i f x y hx hy ≫ resR Γ i = y := by
  rw [resLift, resR, pullback.lift_snd_assoc, prod.lift_snd]

private theorem resQ_cond :
    (pullback.fst (resR Γ i) (resL Γ i) ≫ resι Γ i) ≫ Γ.r =
      (pullback.snd (resR Γ i) (resL Γ i) ≫ resι Γ i) ≫ Γ.l := by
  rw [Category.assoc, Category.assoc, resι_r, resι_l, pullback.condition_assoc]

private noncomputable def resQ : pullback (resR Γ i) (resL Γ i) ⟶ pullback Γ.r Γ.l :=
  pullback.lift (pullback.fst _ _ ≫ resι Γ i) (pullback.snd _ _ ≫ resι Γ i) (resQ_cond Γ i)

private theorem lift_resQ {T Z : C} (a b : T ⟶ resG Γ i) (h : a ≫ resR Γ i = b ≫ resL Γ i)
    (X : pullback Γ.r Γ.l ⟶ Z) :
    pullback.lift a b h ≫ resQ Γ i ≫ X = pullback.lift (a ≫ resι Γ i) (b ≫ resι Γ i)
      (by rw [Category.assoc, Category.assoc, resι_r, resι_l, ← Category.assoc, h,
        Category.assoc]) ≫ X := by
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, resQ, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, resQ, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]

private theorem lift_resι (x y : Γ.G ⟶ Γ.G) (hxy : x ≫ Γ.r = y ≫ Γ.l) (u v : resG Γ i ⟶ Γ.G)
    (huv : u ≫ Γ.r = v ≫ Γ.l) (hu : u = resι Γ i ≫ x) (hv : v = resι Γ i ≫ y) :
    pullback.lift u v huv = resι Γ i ≫ pullback.lift x y hxy := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hu]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hv]

private theorem resM_l_cond :
    (resQ Γ i ≫ Γ.m) ≫ Γ.l = (pullback.fst (resR Γ i) (resL Γ i) ≫ resL Γ i) ≫ i := by
  rw [Category.assoc, Γ.m_l, resQ, pullback.lift_fst_assoc, Category.assoc, resι_l,
    Category.assoc]

private theorem resM_r_cond :
    (resQ Γ i ≫ Γ.m) ≫ Γ.r = (pullback.snd (resR Γ i) (resL Γ i) ≫ resR Γ i) ≫ i := by
  rw [Category.assoc, Γ.m_r, resQ, pullback.lift_snd_assoc, Category.assoc, resι_r,
    Category.assoc]

private noncomputable def resM : pullback (resR Γ i) (resL Γ i) ⟶ resG Γ i :=
  resLift Γ i (resQ Γ i ≫ Γ.m) (pullback.fst _ _ ≫ resL Γ i) (pullback.snd _ _ ≫ resR Γ i)
    (resM_l_cond Γ i) (resM_r_cond Γ i)

private theorem resInv_l_cond : (resι Γ i ≫ Γ.inv) ≫ Γ.l = resR Γ i ≫ i := by
  rw [Category.assoc, Γ.inv_l, resι_r]

private theorem resInv_r_cond : (resι Γ i ≫ Γ.inv) ≫ Γ.r = resL Γ i ≫ i := by
  rw [Category.assoc, Γ.inv_r, resι_l]

private noncomputable def resInv : resG Γ i ⟶ resG Γ i :=
  resLift Γ i (resι Γ i ≫ Γ.inv) (resR Γ i) (resL Γ i) (resInv_l_cond Γ i) (resInv_r_cond Γ i)

omit [HasBinaryProducts C] in
private theorem resUnit_l_cond : (i ≫ Γ.unit) ≫ Γ.l = 𝟙 S₁ ≫ i := by
  rw [Category.assoc, Γ.unit_l, Category.comp_id, Category.id_comp]

omit [HasBinaryProducts C] in
private theorem resUnit_r_cond : (i ≫ Γ.unit) ≫ Γ.r = 𝟙 S₁ ≫ i := by
  rw [Category.assoc, Γ.unit_r, Category.comp_id, Category.id_comp]

private noncomputable def resUnit : S₁ ⟶ resG Γ i :=
  resLift Γ i (i ≫ Γ.unit) (𝟙 _) (𝟙 _) (resUnit_l_cond Γ i) (resUnit_r_cond Γ i)

private theorem resM_assoc [Mono i] {T : C} (a b c : T ⟶ resG Γ i)
    (hab : a ≫ resR Γ i = b ≫ resL Γ i) (hbc : b ≫ resR Γ i = c ≫ resL Γ i) h₁ h₂ :
    pullback.lift (pullback.lift a b hab ≫ resM Γ i) c h₁ ≫ resM Γ i =
      pullback.lift a (pullback.lift b c hbc ≫ resM Γ i) h₂ ≫ resM Γ i := by
  apply resι_cancel
  simp only [Category.assoc, resM, resLift_ι, lift_resQ]
  apply Γ.assoc

private theorem resUnit_m [Mono i] (h) :
    pullback.lift (resL Γ i ≫ resUnit Γ i) (𝟙 (resG Γ i)) h ≫ resM Γ i = 𝟙 (resG Γ i) := by
  apply resι_cancel
  simp only [Category.assoc, resM, resUnit, resLift_ι, Category.id_comp, lift_resQ]
  rw [lift_resι Γ i (Γ.l ≫ Γ.unit) (𝟙 _)
    (by rw [Category.assoc, Γ.unit_r, Category.comp_id, Category.id_comp]),
    Category.assoc, Γ.unit_m, Category.comp_id]
  · rw [← Category.assoc, ← resι_l, Category.assoc]
  · rw [Category.comp_id]

private theorem resM_unit [Mono i] (h) :
    pullback.lift (𝟙 (resG Γ i)) (resR Γ i ≫ resUnit Γ i) h ≫ resM Γ i = 𝟙 (resG Γ i) := by
  apply resι_cancel
  simp only [Category.assoc, resM, resUnit, resLift_ι, Category.id_comp, lift_resQ]
  rw [lift_resι Γ i (𝟙 _) (Γ.r ≫ Γ.unit)
    (by rw [Category.assoc, Γ.unit_l, Category.comp_id, Category.id_comp]),
    Category.assoc, Γ.m_unit, Category.comp_id]
  · rw [Category.comp_id]
  · rw [← Category.assoc, ← resι_r, Category.assoc]

private theorem resInv_m [Mono i] (t : resG Γ i ⟶ S₁) (t' : Γ.G ⟶ S) (ht : resι Γ i ≫ t' = t ≫ i)
    (hlaw : ∀ h, pullback.lift Γ.inv (𝟙 Γ.G) h ≫ Γ.m = t' ≫ Γ.unit) (h) :
    pullback.lift (resInv Γ i) (𝟙 (resG Γ i)) h ≫ resM Γ i = t ≫ resUnit Γ i := by
  apply resι_cancel
  simp only [Category.assoc, resM, resInv, resUnit, resLift_ι, Category.id_comp, lift_resQ]
  rw [lift_resι Γ i Γ.inv (𝟙 _) (by rw [Γ.inv_r, Category.id_comp]), Category.assoc, hlaw]
  · rw [← Category.assoc, ht, Category.assoc]
  · rfl
  · rw [Category.comp_id]

private theorem resM_inv [Mono i] (h) :
    pullback.lift (𝟙 (resG Γ i)) (resInv Γ i) h ≫ resM Γ i = resL Γ i ≫ resUnit Γ i := by
  apply resι_cancel
  simp only [Category.assoc, resM, resInv, resUnit, resLift_ι, Category.id_comp, lift_resQ]
  rw [lift_resι Γ i (𝟙 _) Γ.inv (by rw [Γ.inv_l, Category.id_comp]), Category.assoc, Γ.m_inv]
  · simp only [← Category.assoc, resι_l]
  · rw [Category.comp_id]
  · rfl

set_option linter.unusedSimpArgs false in
noncomputable def restrict [Mono i] : InternalGroupoid S₁ where
  G := resG Γ i
  l := resL Γ i
  r := resR Γ i
  m := resM Γ i
  inv := resInv Γ i
  unit := resUnit Γ i
  m_l := resLift_l Γ i _ _ _ _ _
  m_r := resLift_r Γ i _ _ _ _ _
  assoc := resM_assoc Γ i
  unit_l := resLift_l Γ i _ _ _ _ _
  unit_r := resLift_r Γ i _ _ _ _ _
  unit_m := resUnit_m Γ i
  m_unit := resM_unit Γ i
  inv_l := resLift_l Γ i _ _ _ _ _
  inv_r := resLift_r Γ i _ _ _ _ _
  inv_m := resInv_m Γ i _ _ (by simp only [resι_l, resι_r]) Γ.inv_m
  m_inv := resM_inv Γ i

noncomputable def restrictι [Mono i] : (Γ.restrict i).G ⟶ Γ.G :=
  pullback.fst (prod.lift Γ.l Γ.r) (prod.map i i)

end CategoryTheory.InternalGroupoid

abbrev CategoryTheory.Bicategory.OneAut {B : Type u} [Bicategory.{v} B] (a : B) :=
  Aut (𝟙 a)

def Algebra.IsEtaleCovering {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] (f : ∀ i, A →ₐ[k] B i) : Prop :=
  Finite ι ∧ (∀ i, (f i).toRingHom.Etale) ∧
    ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i), PrimeSpectrum.comap (f i).toRingHom q = p

noncomputable def Algebra.TensorProduct.torsorMap {B A P : Type*} [CommRing B] [CommRing A]
    [Algebra B A] (σ : P → (A →ₐ[B] A)) : A ⊗[B] A →ₐ[B] (P → A) :=
  AlgHom.pi fun κ => Algebra.TensorProduct.productMap (AlgHom.id B A) (σ κ)

namespace LieAlgebra

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  (P : HarishChandraPair k g K) (A : Type*) [CommRing A] [Algebra k A]

/-- An action of the Harish-Chandra pair `(𝔤, K)` on the affine scheme `Z = Spec A`: an algebraic
action of the affine group `K` on `Z`, and a homomorphism of Lie algebras from `𝔤` to the vector
fields on `Z` that is compatible with it.  That is, the vector fields of `𝔨 = Lie K ≤ 𝔤` are the
derivative of the action of `K`, and `κ` carries the vector field of `ξ` to that of `Ad κ ξ`.

The group acts on functions by algebra automorphisms from the left, as `(κ f)(z) = f (κ⁻¹ z)`.  When
`𝔤` is infinite-dimensional, the source also asks that `𝔤` acts continuously; this follows, as `𝔨`
is open in `𝔤`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, 1.2.3, unnumbered.
Catalogue: rt-def-action. -/
structure GKAction where
  /-- The vector field of an element of `𝔤`. -/
  vectorField : g →ₗ⁅k⁆ Derivation k A A
  /-- The action of `K` on the functions. -/
  groupAction : K →* (A ≃ₐ[k] A)
  /-- The group acts algebraically, and its derivative is the action of `𝔨 ≤ 𝔤`. -/
  isAlgebraic : P.regular.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp groupAction)
    fun ξ => (vectorField (P.lieEquiv ξ) : A →ₗ[k] A)
  /-- `κ` carries the vector field of `ξ` to that of `Ad κ ξ`. -/
  vectorField_Ad : ∀ κ ξ f, vectorField ((P.Ad κ : Module.End k g) ξ) f =
    groupAction κ (vectorField ξ ((groupAction κ).symm f))

variable {P A}

def GKAction.anchor (a : GKAction P A) : A ⊗[k] g →ₗ[A] Derivation k A A :=
  (a.vectorField : g →ₗ[k] Derivation k A A).liftBaseChange A

namespace GKAction

variable (a : GKAction P A)

set_option hygiene false in
local notation "𝔞" => (a.vectorField.toLinearMap.liftBaseChange A)

noncomputable def bracket (x y : A ⊗[k] g) : A ⊗[k] g :=
  ⁅x, y⁆ + ((𝔞 x : A →ₗ[k] A).rTensor g y - (𝔞 y : A →ₗ[k] A).rTensor g x)

private theorem rTensor_smul (D : Derivation k A A) (f : A) (w : A ⊗[k] g) :
    ((f • D : Derivation k A A) : A →ₗ[k] A).rTensor g w = f • (D : A →ₗ[k] A).rTensor g w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [Derivation.coe_smul_linearMap, map_zero, smul_zero]
  | tmul h ξ =>
    simp only [Derivation.coe_smul_linearMap, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      Derivation.coeFn_coe, smul_eq_mul, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

private theorem rTensor_apply_smul (D : Derivation k A A) (f : A) (w : A ⊗[k] g) :
    (D : A →ₗ[k] A).rTensor g (f • w) = D f • w + f • (D : A →ₗ[k] A).rTensor g w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero, add_zero]
  | tmul h ξ =>
    simp only [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      Derivation.leibniz, add_tmul, mul_comm, add_comm]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

private theorem rTensor_lie (D : Derivation k A A) (y z : A ⊗[k] g) :
    (D : A →ₗ[k] A).rTensor g ⁅y, z⁆ =
      ⁅(D : A →ₗ[k] A).rTensor g y, z⁆ + ⁅y, (D : A →ₗ[k] A).rTensor g z⁆ := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [zero_lie, map_zero, add_zero]
  | add x y hx hy => simp only [add_lie, map_add, hx, hy]; abel
  | tmul f ξ =>
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [lie_zero, map_zero, LinearMap.rTensor_tmul, Derivation.coeFn_coe, add_zero]
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]; abel
    | tmul h η =>
      simp only [ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, add_tmul, mul_comm, add_comm]

private theorem rTensor_commutator (D E : Derivation k A A) (w : A ⊗[k] g) :
    ((⁅D, E⁆ : Derivation k A A) : A →ₗ[k] A).rTensor g w =
      (D : A →ₗ[k] A).rTensor g ((E : A →ₗ[k] A).rTensor g w) -
        (E : A →ₗ[k] A).rTensor g ((D : A →ₗ[k] A).rTensor g w) := by
  rw [Derivation.commutator_coe_linear_map, LieRing.of_associative_ring_bracket,
    LinearMap.rTensor_sub, LinearMap.sub_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp, LinearMap.rTensor_comp]
  rfl

private theorem bracket_add_left (x x' y : A ⊗[k] g) :
    a.bracket (x + x') y = a.bracket x y + a.bracket x' y := by
  simp only [bracket, add_lie, map_add, Derivation.coe_add_linearMap, LinearMap.rTensor_add,
    LinearMap.add_apply]
  abel

private theorem bracket_add_right (x y y' : A ⊗[k] g) :
    a.bracket x (y + y') = a.bracket x y + a.bracket x y' := by
  simp only [bracket, lie_add, map_add, Derivation.coe_add_linearMap, LinearMap.rTensor_add,
    LinearMap.add_apply]
  abel

theorem liftBaseChange_bracket (x y : A ⊗[k] g) :
    𝔞 (a.bracket x y) = ⁅𝔞 x, 𝔞 y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [bracket, zero_lie, map_zero, Derivation.coe_zero_linearMap,
      LinearMap.rTensor_zero, LinearMap.zero_apply, sub_self, add_zero]
  | add x x' hx hx' =>
    rw [bracket_add_left, map_add, hx, hx', map_add, add_lie]
  | tmul f ξ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      simp only [bracket, lie_zero, LinearMap.liftBaseChange_tmul, LieHom.coe_toLinearMap,
        Derivation.coe_smul_linearMap, map_zero, Derivation.coe_zero_linearMap,
        LinearMap.rTensor_zero, LinearMap.zero_apply, sub_self, add_zero]
    | add y y' hy hy' =>
      rw [bracket_add_right, map_add, hy, hy', map_add, lie_add]
    | tmul h η =>
      ext p
      simp only [bracket, ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
        LieHom.coe_toLinearMap, Derivation.coe_smul_linearMap, LinearMap.rTensor_tmul,
        LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul, map_add, LieHom.map_lie,
        map_sub, Derivation.coe_add, Derivation.coe_smul, Derivation.coe_sub, Pi.add_apply,
        Pi.smul_apply, Derivation.commutator_apply, Pi.sub_apply,
        LieRinehartRing.leibniz_smul_right, LieRinehartRing.lie_smul_eq_mul,
        Derivation.bracket_eq_fun, Derivation.leibniz]
      ring

private theorem bracket_self (x : A ⊗[k] g) : a.bracket x x = 0 := by
  simp only [bracket, lie_self, sub_self, add_zero]

private theorem bracket_leibniz (x y z : A ⊗[k] g) :
    a.bracket x (a.bracket y z) = a.bracket (a.bracket x y) z + a.bracket y (a.bracket x z) := by
  have hD (u v w : A ⊗[k] g) : (𝔞 (a.bracket u v) : A →ₗ[k] A).rTensor g w =
      (𝔞 u : A →ₗ[k] A).rTensor g ((𝔞 v : A →ₗ[k] A).rTensor g w) -
        (𝔞 v : A →ₗ[k] A).rTensor g ((𝔞 u : A →ₗ[k] A).rTensor g w) := by
    rw [liftBaseChange_bracket, rTensor_commutator]
  have hb (u v : A ⊗[k] g) : a.bracket u v = ⁅u, v⁆ +
      ((𝔞 u : A →ₗ[k] A).rTensor g v - (𝔞 v : A →ₗ[k] A).rTensor g u) := rfl
  rw [hb x (a.bracket y z), hb (a.bracket x y) z, hb y (a.bracket x z), hD, hD, hD]
  simp only [hb, lie_add, add_lie, lie_sub, sub_lie, map_add, map_sub, rTensor_lie]
  rw [leibniz_lie x y z, ← lie_skew y ((𝔞 z : A →ₗ[k] A).rTensor g x)]
  abel

private theorem bracket_smul (c : k) (x y : A ⊗[k] g) :
    a.bracket x (c • y) = c • a.bracket x y := by
  simp only [bracket, lie_smul, map_smul, LinearMap.map_smul_of_tower,
    Derivation.coe_smul_linearMap, LinearMap.rTensor_smul, LinearMap.smul_apply, smul_add,
    smul_sub]

private theorem bracket_smul_algebra (f : A) (x y : A ⊗[k] g) :
    a.bracket x (f • y) = f • a.bracket x y + 𝔞 x f • y := by
  simp only [bracket, lie_smul, map_smul, rTensor_smul, rTensor_apply_smul, smul_add, smul_sub]
  abel

def Algebroid (_a : GKAction P A) : Type _ := A ⊗[k] g

noncomputable instance : AddCommGroup a.Algebroid := inferInstanceAs (AddCommGroup (A ⊗[k] g))
noncomputable instance : Module A a.Algebroid := inferInstanceAs (Module A (A ⊗[k] g))
noncomputable instance : Module k a.Algebroid := inferInstanceAs (Module k (A ⊗[k] g))
instance : IsScalarTower k A a.Algebroid := inferInstanceAs (IsScalarTower k A (A ⊗[k] g))

noncomputable instance : LieRing a.Algebroid where
  bracket := a.bracket
  add_lie := a.bracket_add_left
  lie_add := a.bracket_add_right
  lie_self := a.bracket_self
  leibniz_lie := a.bracket_leibniz

noncomputable instance : LieAlgebra k a.Algebroid where
  lie_smul := a.bracket_smul

noncomputable instance : LieRingModule a.Algebroid A where
  bracket x f := 𝔞 x f
  add_lie (x y : A ⊗[k] g) f := by
    show 𝔞 (x + y) f = 𝔞 x f + 𝔞 y f
    rw [map_add, Derivation.add_apply]
  lie_add x f h := map_add _ f h
  leibniz_lie (x y : A ⊗[k] g) f := by
    show 𝔞 x (𝔞 y f) = 𝔞 (a.bracket x y) f + 𝔞 y (𝔞 x f)
    rw [liftBaseChange_bracket, Derivation.commutator_apply]
    abel

instance : LieRinehartRing A a.Algebroid where
  lie_smul_eq_mul' f h (x : A ⊗[k] g) := by
    show 𝔞 (f • x) h = f * 𝔞 x h
    rw [map_smul, Derivation.smul_apply, smul_eq_mul]
  leibniz_mul_right' (x : A ⊗[k] g) f h := by
    show 𝔞 x (f * h) = f • 𝔞 x h + 𝔞 x f * h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm h]
  leibniz_smul_right' (x y : A ⊗[k] g) f := a.bracket_smul_algebra f x y

instance : LieRinehartAlgebra k A a.Algebroid where
  smul_lie c (x : A ⊗[k] g) f := by
    show 𝔞 (c • x) f = c • 𝔞 x f
    rw [LinearMap.map_smul_of_tower, Derivation.smul_apply]
  lie_smul c (x : A ⊗[k] g) f := (𝔞 x).map_smul c f

end GKAction

def GKAction.IsTransitive (a : GKAction P A) : Prop :=
  Function.Surjective a.anchor

end LieAlgebra

namespace ComplementaryLemmas

open LieAlgebra

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]

/-- The regular functions on `K` with values in a vector space `V`: the finite sums of regular
functions times vectors. -/
def RegularFunctions.valued (S : RegularFunctions k K) (V : Type*) [AddCommGroup V] [Module k V] :
    Submodule k (K → V) :=
  Submodule.span k {φ | ∃ (f : S.Ring) (v : V), φ = fun κ => S.eval κ f • v}

/-- The open subspace of `𝔤` of the elements of `𝔨 = Lie K` that kill finitely many regular
functions `T` on `K`.  These subspaces are a basis of the neighbourhoods of zero in `𝔤`. -/
noncomputable def openSubspace (P : HarishChandraPair k g K) (T : Finset P.regular.Ring) :
    Submodule k g :=
  (⨅ f ∈ T, LinearMap.ker ((HopfAlgebra.PointDerivation.toForm k P.regular.Ring).flip f)).map
    (P.lieAlgebra.toSubmodule.subtype ∘ₗ (P.lieEquiv : _ →ₗ[k] P.lieAlgebra))

/-- An action of the Harish-Chandra pair `(𝔤, K)` on `Z = Spec A` is **formally free and
transitive** when the vector fields of `𝔤` give an isomorphism of topological `A`-modules from the
completed tensor product of `𝔤` and `A` to the vector fields on `Z`.

The topology of `A ⊗ 𝔤` has as neighbourhoods of zero the `A ⊗ U` for the open subspaces `U` of `𝔤`,
and that of the vector fields, which is complete, the vector fields that kill finitely many
functions.  So the condition says that the image of `A ⊗ 𝔤` is dense and that its topology is the
induced one.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, 2.6.4, unnumbered (condition (ii)).
Catalogue: rt-def-structure-variety-x. -/
structure IsFormallyFreeTransitive {P : HarishChandraPair k g K} {A : Type*} [CommRing A]
    [Algebra k A] (a : GKAction P A) : Prop where
  /-- Every vector field agrees on given finitely many functions with a combination of those of
  `𝔤`. -/
  dense : ∀ (D : Derivation k A A) (s : Finset A), ∃ x, ∀ f ∈ s, a.anchor x f = D f
  /-- A combination whose vector field kills enough functions lies in `A ⊗ U`. -/
  embedding : ∀ T : Finset P.regular.Ring, ∃ s : Finset A, ∀ x : A ⊗[k] g,
    (∀ f ∈ s, a.anchor x f = 0) → x ∈ LinearMap.range ((openSubspace P T).subtype.lTensor A)

end ComplementaryLemmas

namespace LieAlgebra

variable {k l K : Type*} [Field k] [LieRing l] [LieAlgebra k l] [Group K]
  (P : HarishChandraPair k l K) (A B : Type*) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- An `(𝔩, P)`-structure on the affine scheme `X = Spec B`, for a Harish-Chandra pair of the Lie
algebra `𝔩` and the affine group `P`: a scheme `X^ = Spec A` over `X` with an action of `(𝔩, P)`
such that
* `X^` is a `P`-torsor over `X`;
* the action of `𝔩` on `X^` is formally free and transitive.

The group may have any dimension, also an infinite one.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, 2.6.4, unnumbered.
Catalogue: rt-def-structure-variety-x. -/
structure LPStructure where
  /-- The projection of `X^` to `X`, as a map of functions. -/
  proj : B →ₐ[k] A
  /-- The action of the pair on `X^`. -/
  action : GKAction P A
  /-- The group moves the points of `X^` along the fibres. -/
  fibrewise : ∀ κ b, action.groupAction κ (proj b) = proj b
  /-- `X^` covers `X`. -/
  faithfullyFlat : letI := proj.toRingHom.toAlgebra; Module.FaithfullyFlat B A
  /-- Two points of the same fibre differ by one element of the group: the functions on pairs of
  such points are the regular functions on the group with values in `A`. -/
  torsor : letI := proj.toRingHom.toAlgebra
    let τ := Algebra.TensorProduct.torsorMap fun κ =>
      ({ (action.groupAction κ : A →ₐ[k] A) with commutes' := fibrewise κ } : A →ₐ[B] A)
    Function.Injective τ ∧ Set.range τ = P.regular.valued A
  /-- The Lie algebra acts formally freely and transitively. -/
  formallyFreeTransitive : ComplementaryLemmas.IsFormallyFreeTransitive action

end LieAlgebra
