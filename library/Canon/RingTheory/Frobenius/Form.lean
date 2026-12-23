import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Cardinality

universe u v w

open CategoryTheory TensorProduct

namespace LinearMap

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- For a `B`-linear map `t : A → B` on a ring `A` over `B` and `a : A`, the `B`-linear map
`t̂(a) : A → B` that sends `a'` to `t(a' a)`. -/
def frobeniusHat (t : A →ₗ[B] B) (a : A) : A →ₗ[B] B where
  toFun a' := t (a' * a)
  map_add' x y := by simp only [add_mul, map_add]
  map_smul' b x := by simp only [smul_mul_assoc, map_smul, RingHom.id_apply]

@[simp] theorem frobeniusHat_apply (t : A →ₗ[B] B) (a a' : A) :
    t.frobeniusHat a a' = t (a' * a) := rfl

end LinearMap

/-- A Frobenius form on a ring `A` over a ring `B`, where `B` acts on `A` on the left through
`b ↦ b • 1` and on the right through `a (b • 1)`: a morphism `t : A → B` of `(B, B)`-bimodules
such that `A` is a finitely generated projective left `B`-module and the map `t̂` from `A` to
the `B`-linear maps `A → B`, which sends `a` to `a' ↦ t(a' a)`, is bijective.
See more: rouquier-2-kac-moody p.15 -/
structure FrobeniusForm (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A]
    [IsScalarTower B A A] where
  /-- The form, a map of left `B`-modules. -/
  toLinearMap : A →ₗ[B] B
  /-- The form is a map of right `B`-modules. -/
  map_mul_smul_one (a : A) (b : B) : toLinearMap (a * (b • 1)) = toLinearMap a * b
  /-- `A` is a projective left `B`-module. -/
  projective : Module.Projective B A
  /-- `A` is a finitely generated left `B`-module. -/
  finite : Module.Finite B A
  /-- The map `t̂` is bijective. -/
  bijective_frobeniusHat : Function.Bijective toLinearMap.frobeniusHat

namespace FrobeniusForm

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The bijection `t̂` of a Frobenius form `t` from `A` to its `B`-dual, the `B`-linear maps
`A → B`: it sends `a` to the map `a' ↦ t(a' a)`. -/
noncomputable def dualEquiv (t : FrobeniusForm B A) : A ≃ (A →ₗ[B] B) :=
  Equiv.ofBijective _ t.bijective_frobeniusHat

def mulLeftForm (t : FrobeniusForm B A)
    (a : Subring.centralizer (Set.range fun b : B => b • (1 : A))) : A →ₗ[B] B where
  toFun a' := t.toLinearMap (a * a')
  map_add' x y := by simp only [mul_add, map_add]
  map_smul' b x := by
    have hb : (b • (1 : A)) * a = a * (b • 1) := Subring.mem_centralizer_iff.1 a.2 _ ⟨b, rfl⟩
    simp only [RingHom.id_apply]
    rw [← smul_one_mul b x, ← mul_assoc, ← hb, mul_assoc, smul_one_mul, map_smul]

section Plumbing

theorem apply_mul_dualEquiv_symm_apply (t : FrobeniusForm B A) (f : A →ₗ[B] B) (y : A) :
    t.toLinearMap (y * t.dualEquiv.symm f) = f y :=
  LinearMap.congr_fun (t.dualEquiv.apply_symm_apply f) y

omit [IsScalarTower B A A] in
theorem sum_smul_generator {n : ℕ} (F : (Fin n → B) →ₗ[B] A) (s : A →ₗ[B] Fin n → B)
    (hs : F ∘ₗ s = LinearMap.id) (y : A) : ∑ i, s y i • F (Pi.single i 1) = y := by
  have h2 := (Pi.basisFun B (Fin n)).sum_repr (s y)
  simp only [Pi.basisFun_repr, Pi.basisFun_apply] at h2
  calc ∑ i, s y i • F (Pi.single i 1) = F (∑ i, s y i • Pi.single i 1) := by
        simp only [map_sum, map_smul]
    _ = F (s y) := by rw [h2]
    _ = y := LinearMap.congr_fun hs y

theorem eq_zero_of_forall_apply_mul (t : FrobeniusForm B A) {x : A}
    (h : ∀ y, t.toLinearMap (x * y) = 0) : x = 0 := by
  have := t.finite
  have := t.projective
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' B A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property F LinearMap.id hF
  rw [← sum_smul_generator F s hs x]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := t.apply_mul_dualEquiv_symm_apply (LinearMap.proj i ∘ₗ s) x
  rw [h, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval] at hi
  rw [← hi, zero_smul]

theorem sum_dualEquiv_symm_mul_smul_one (t : FrobeniusForm B A) {n : ℕ}
    (F : (Fin n → B) →ₗ[B] A) (s : A →ₗ[B] Fin n → B) (hs : F ∘ₗ s = LinearMap.id) (y : A) :
    ∑ i, t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) *
      (t.toLinearMap (F (Pi.single i 1) * y) • (1 : A)) = y := by
  apply t.dualEquiv.injective
  refine LinearMap.ext fun z => ?_
  change t.toLinearMap (z * _) = t.toLinearMap (z * y)
  simp only [Finset.mul_sum, map_sum, ← mul_assoc, t.map_mul_smul_one,
    t.apply_mul_dualEquiv_symm_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval]
  conv_rhs => rw [← sum_smul_generator F s hs z, Finset.sum_mul]
  simp only [map_sum, smul_mul_assoc, map_smul, smul_eq_mul]

theorem eq_dualEquiv_symm_mulLeftForm_iff (t : FrobeniusForm B A)
    (c : Subring.centralizer (Set.range fun b : B => b • (1 : A))) (x : A) :
    x = t.dualEquiv.symm (t.mulLeftForm c) ↔
      ∀ y, t.toLinearMap (y * x) = t.toLinearMap (c * y) := by
  rw [Equiv.eq_symm_apply, LinearMap.ext_iff]
  exact Iff.rfl

theorem dualEquiv_symm_mulLeftForm_mem (t : FrobeniusForm B A)
    (a : Subring.centralizer (Set.range fun b : B => b • (1 : A))) :
    t.dualEquiv.symm (t.mulLeftForm a) ∈
      Subring.centralizer (Set.range fun b : B => b • (1 : A)) := by
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ ⟨b, rfl⟩
  have h : ∀ y, t.toLinearMap (y * t.dualEquiv.symm (t.mulLeftForm a)) =
      t.toLinearMap (a * y) := fun y =>
    LinearMap.congr_fun (t.dualEquiv.apply_symm_apply (t.mulLeftForm a)) y
  refine t.dualEquiv.injective (LinearMap.ext fun y => ?_)
  change t.toLinearMap (y * ((b • 1) * _)) = t.toLinearMap (y * (_ * (b • 1)))
  rw [← mul_assoc, ← mul_assoc, t.map_mul_smul_one, h, h, ← mul_assoc, t.map_mul_smul_one]

theorem dualEquiv_symm_mulLeftForm_injective (t : FrobeniusForm B A)
    (a c : Subring.centralizer (Set.range fun b : B => b • (1 : A)))
    (h : t.dualEquiv.symm (t.mulLeftForm a) = t.dualEquiv.symm (t.mulLeftForm c)) : a = c := by
  have ha := (t.eq_dualEquiv_symm_mulLeftForm_iff a _).1 rfl
  have hc := (t.eq_dualEquiv_symm_mulLeftForm_iff c _).1 rfl
  refine Subtype.ext <| sub_eq_zero.1 <| t.eq_zero_of_forall_apply_mul fun y => ?_
  rw [sub_mul, map_sub, ← ha, ← hc, h, sub_self]

theorem dualEquiv_symm_mulLeftForm_surjective (t : FrobeniusForm B A)
    (c : Subring.centralizer (Set.range fun b : B => b • (1 : A))) :
    ∃ a : Subring.centralizer (Set.range fun b : B => b • (1 : A)),
      t.dualEquiv.symm (t.mulLeftForm a) = c := by
  have := t.finite
  have := t.projective
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' B A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property F LinearMap.id hF
  set a : A := ∑ i, t.toLinearMap (t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) * c) •
    F (Pi.single i 1) with ha
  have key : ∀ y, t.toLinearMap (a * y) = t.toLinearMap (y * c) := fun y => by
    conv_rhs => rw [← t.sum_dualEquiv_symm_mul_smul_one F s hs y]
    simp only [ha, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb : (t.toLinearMap (F (Pi.single i 1) * y) • (1 : A)) * c =
        c * (t.toLinearMap (F (Pi.single i 1) * y) • 1) :=
      Subring.mem_centralizer_iff.1 c.2 _ ⟨_, rfl⟩
    rw [mul_assoc, hb, ← mul_assoc, t.map_mul_smul_one]
  have hmem : a ∈ Subring.centralizer (Set.range fun b : B => b • (1 : A)) := by
    refine Subring.mem_centralizer_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    refine (sub_eq_zero.1 <| t.eq_zero_of_forall_apply_mul fun y => ?_).symm
    rw [sub_mul, map_sub, mul_assoc, key, mul_assoc, mul_assoc, smul_one_mul, smul_one_mul,
      map_smul, map_smul, key, sub_self]
  exact ⟨⟨a, hmem⟩, ((t.eq_dualEquiv_symm_mulLeftForm_iff _ c).2 fun y => (key y).symm).symm⟩

theorem center_smul_one_mem (z : Subring.center B) :
    (z : B) • (1 : A) ∈ Subring.centralizer (Set.range fun b : B => b • (1 : A)) := by
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ ⟨b, rfl⟩
  rw [smul_one_mul, smul_one_mul, smul_smul, smul_smul, Subring.mem_center_iff.1 z.2 b]

end Plumbing

noncomputable instance centralizerAlgebra :
    Algebra (Subring.center B) (Subring.centralizer (Set.range fun b : B => b • (1 : A))) :=
  RingHom.toAlgebra'
    { toFun := fun z => ⟨(z : B) • (1 : A), center_smul_one_mem z⟩
      map_one' := Subtype.ext (one_smul B (1 : A))
      map_mul' := fun z w => Subtype.ext <| by
        change ((z : B) * w) • (1 : A) = ((z : B) • (1 : A)) * ((w : B) • (1 : A))
        rw [smul_one_mul, smul_smul]
      map_zero' := Subtype.ext (zero_smul B (1 : A))
      map_add' := fun z w => Subtype.ext (add_smul (z : B) (w : B) (1 : A)) }
    fun z x => Subtype.ext (Subring.mem_centralizer_iff.1 x.2 _ ⟨(z : B), rfl⟩)

noncomputable def nakayama (t : FrobeniusForm B A) :
    Subring.centralizer (Set.range fun b : B => b • (1 : A)) ≃ₐ[Subring.center B]
      Subring.centralizer (Set.range fun b : B => b • (1 : A)) :=
  AlgEquiv.ofBijective
    { toFun := fun a => ⟨t.dualEquiv.symm (t.mulLeftForm a), t.dualEquiv_symm_mulLeftForm_mem a⟩
      map_one' := Subtype.ext <| ((t.eq_dualEquiv_symm_mulLeftForm_iff 1 1).2 fun y => by
        rw [Subring.coe_one, mul_one, one_mul]).symm
      map_mul' := fun a c => Subtype.ext <| ((t.eq_dualEquiv_symm_mulLeftForm_iff (a * c)
          (t.dualEquiv.symm (t.mulLeftForm a) * t.dualEquiv.symm (t.mulLeftForm c))).2 fun y => by
        have ha := (t.eq_dualEquiv_symm_mulLeftForm_iff a _).1 rfl
        have hc := (t.eq_dualEquiv_symm_mulLeftForm_iff c _).1 rfl
        rw [← mul_assoc, hc, ← mul_assoc, ha, Subring.coe_mul, mul_assoc]).symm
      map_zero' := Subtype.ext <| ((t.eq_dualEquiv_symm_mulLeftForm_iff 0 0).2 fun y => by
        rw [Subring.coe_zero, mul_zero, zero_mul]).symm
      map_add' := fun a c => Subtype.ext <| ((t.eq_dualEquiv_symm_mulLeftForm_iff (a + c)
          (t.dualEquiv.symm (t.mulLeftForm a) + t.dualEquiv.symm (t.mulLeftForm c))).2 fun y => by
        have ha := (t.eq_dualEquiv_symm_mulLeftForm_iff a _).1 rfl
        have hc := (t.eq_dualEquiv_symm_mulLeftForm_iff c _).1 rfl
        rw [mul_add, map_add, ha, hc, Subring.coe_add, add_mul, map_add]).symm
      commutes' := fun z => Subtype.ext <| ((t.eq_dualEquiv_symm_mulLeftForm_iff
          (algebraMap (Subring.center B) _ z) ((z : B) • (1 : A))).2 fun y => by
        change t.toLinearMap (y * ((z : B) • 1)) = t.toLinearMap (((z : B) • 1) * y)
        rw [t.map_mul_smul_one, smul_one_mul, map_smul, smul_eq_mul]
        exact Subring.mem_center_iff.1 z.2 _).symm }
    ⟨fun a c h => t.dualEquiv_symm_mulLeftForm_injective a c (congrArg Subtype.val h),
      fun c => (t.dualEquiv_symm_mulLeftForm_surjective c).imp fun _ h => Subtype.ext h⟩

def IsSymmetric (t : FrobeniusForm B A) : Prop :=
  t.nakayama = AlgEquiv.refl

end FrobeniusForm

namespace Module

variable (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

abbrev Induced (M : Type w) [AddCommGroup M] [Module B M] : Type (max v w) :=
  (A ⊗[ℤ] M) ⧸ Submodule.span A
    (Set.range fun p : A × B × M => (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))

noncomputable def Induced.mul : Induced B A A →ₗ[A] A :=
  Submodule.liftQ _ (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => LinearMap.mulLeft ℤ a
      map_add' := fun x y => LinearMap.ext fun z => by
        simp only [LinearMap.mulLeft_apply, add_mul, LinearMap.add_apply]
      map_smul' := fun c x => LinearMap.ext fun z => by
        simp only [smul_eq_mul, LinearMap.mulLeft_mul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulLeft_apply, RingHom.id_apply, LinearMap.smul_apply] })
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, a'⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgebraTensorModule.lift_apply, map_sub,
        lift.tmul, LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.mulLeft_mul, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        smul_one_mul, sub_self])

end Module

noncomputable def ModuleCat.induction (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A]
    [IsScalarTower B A A] : ModuleCat.{w} B ⥤ ModuleCat.{max v w} A where
  obj M := ModuleCat.of A (Module.Induced B A M)
  map {M N} g := ModuleCat.ofHom <| Submodule.mapQ _ _
    (TensorProduct.AlgebraTensorModule.lTensor A A g.hom.toAddMonoidHom.toIntLinearMap)
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, m⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨(a, b, g.hom m), ?_⟩
      simp only [AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
        AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul])
  map_id _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl
  map_comp _ _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl

namespace FrobeniusForm

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

noncomputable def tensorOneAux (t : FrobeniusForm B A) : A ⊗[ℤ] A →ₗ[ℤ] A :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y => t.toLinearMap x • y)
    (fun x x' y => by rw [map_add, add_smul])
    (fun c x y => by rw [map_zsmul, smul_assoc])
    (fun x y y' => smul_add _ _ _)
    (fun c x y => smul_comm _ _ _))

section Plumbing

theorem tensorOneAux_smul_eq_zero (t : FrobeniusForm B A) {z : A ⊗[ℤ] A}
    (hz : z ∈ Submodule.span A (Set.range fun p : A × B × A =>
      (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))) :
    ∀ a : A, t.tensorOneAux (a • z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨x, b, y⟩, rfl⟩ := hx
    intro a
    rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, ← mul_assoc, map_sub]
    change t.toLinearMap (a * x * (b • 1)) • y - t.toLinearMap (a * x) • (b • y) = 0
    rw [t.map_mul_smul_one, mul_smul, sub_self]
  | zero => intro a; rw [smul_zero, map_zero]
  | add x y _ _ hx hy => intro a; rw [smul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => intro a; rw [smul_smul]; exact hx _

end Plumbing

noncomputable def tensorOne (t : FrobeniusForm B A) : Module.Induced B A A →ₗ[ℤ] A :=
  ((Submodule.span A (Set.range fun p : A × B × A =>
      (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))).restrictScalars ℤ).liftQ
    t.tensorOneAux (fun z hz => LinearMap.mem_ker.2 <| by
      simpa using t.tensorOneAux_smul_eq_zero ((Submodule.restrictScalars_mem ℤ _ _).1 hz) 1) ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toLinearMap

section Plumbing

theorem tensorOne_smul_one_smul (t : FrobeniusForm B A) (b : B) (z : Module.Induced B A A) :
    t.tensorOne ((b • (1 : A)) • z) = b • t.tensorOne z := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, smul_zero, map_zero, smul_zero]
  | tmul x y =>
    rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul]
    change t.toLinearMap ((b • (1 : A)) * x) • y = b • (t.toLinearMap x • y)
    rw [smul_one_mul, map_smul, smul_eq_mul, mul_smul]
  | add w w' hw hw' =>
    rw [Submodule.Quotient.mk_add, smul_add, map_add, map_add, hw, hw', smul_add]

end Plumbing

noncomputable def tensorHat (t : FrobeniusForm B A) : Module.Induced B A A →+ (A →ₗ[B] A) where
  toFun z :=
    { toFun := fun a' => t.tensorOne (a' • z)
      map_add' := fun a a' => by rw [add_smul, map_add]
      map_smul' := fun b a' => by
        rw [← smul_one_mul b a', mul_smul, tensorOne_smul_one_smul, RingHom.id_apply] }
  map_zero' := LinearMap.ext fun a' => by
    simp only [smul_zero, map_zero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  map_add' z w := LinearMap.ext fun a' => by
    simp only [smul_add, map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]

section Plumbing

theorem tensorHat_mk (t : FrobeniusForm B A) (x y a' : A) :
    t.tensorHat (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) a' = t.toLinearMap (a' * x) • y := by
  change t.tensorOne (a' • Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) = _
  rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul]
  rfl

theorem tensorHat_mk_sum (t : FrobeniusForm B A) {n : ℕ} (x y : Fin n → A) (a' : A) :
    t.tensorHat (Submodule.Quotient.mk (∑ i, x i ⊗ₜ[ℤ] y i)) a' =
      ∑ i, t.toLinearMap (a' * x i) • y i := by
  rw [← Submodule.mkQ_apply, map_sum, map_sum, LinearMap.sum_apply]
  simp only [Submodule.mkQ_apply, tensorHat_mk]

theorem tensorHat_mk_dualBasis (t : FrobeniusForm B A) {n : ℕ} (F : (Fin n → B) →ₗ[B] A)
    (s : A →ₗ[B] Fin n → B) (hs : F ∘ₗ s = LinearMap.id) (φ : A →ₗ[B] A) :
    t.tensorHat (Submodule.Quotient.mk
      (∑ i, t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) ⊗ₜ[ℤ] φ (F (Pi.single i 1)))) = φ :=
  LinearMap.ext fun a' => by
    simp only [tensorHat_mk_sum, apply_mul_dualEquiv_symm_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_proj, Function.eval]
    conv_rhs => rw [← sum_smul_generator F s hs a']
    rw [map_sum]
    simp only [map_smul]

theorem tensorHat_bijective (t : FrobeniusForm B A) : Function.Bijective t.tensorHat := by
  have := t.finite
  have := t.projective
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' B A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property F LinearMap.id hF
  let Ψ : (A →ₗ[B] A) → Module.Induced B A A := fun φ => Submodule.Quotient.mk
    (∑ i, t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) ⊗ₜ[ℤ] φ (F (Pi.single i 1)))
  have hΨadd : ∀ φ ψ, Ψ (φ + ψ) = Ψ φ + Ψ ψ := fun φ ψ => by
    simp only [Ψ, LinearMap.add_apply, tmul_add, Finset.sum_add_distrib,
      Submodule.Quotient.mk_add]
  have left : ∀ z, Ψ (t.tensorHat z) = z := fun z => by
    refine Submodule.Quotient.induction_on _ z fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero =>
      simp only [Ψ, Submodule.Quotient.mk_zero, map_zero, LinearMap.zero_apply, tmul_zero,
        Finset.sum_const_zero]
    | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, hΨadd, hw, hw']
    | tmul x y =>
      simp only [Ψ, tensorHat_mk]
      rw [← Submodule.mkQ_apply, map_sum]
      have h : ∀ i, Submodule.mkQ _ (t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) ⊗ₜ[ℤ]
          (t.toLinearMap (F (Pi.single i 1) * x) • y)) = (Submodule.Quotient.mk
          ((t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) *
            (t.toLinearMap (F (Pi.single i 1) * x) • (1 : A))) ⊗ₜ[ℤ] y) :
            Module.Induced B A A) := fun i =>
        ((Submodule.Quotient.eq _).2 (Submodule.subset_span (Set.mem_range_self
          (f := fun p : A × B × A =>
            (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))
          (t.dualEquiv.symm (LinearMap.proj i ∘ₗ s), t.toLinearMap (F (Pi.single i 1) * x),
            y)))).symm
      rw [Finset.sum_congr rfl fun i _ => h i]
      conv_rhs => rw [← t.sum_dualEquiv_symm_mul_smul_one F s hs x, sum_tmul,
        ← Submodule.mkQ_apply, map_sum]
      rfl
  exact ⟨fun z w h => by rw [← left z, ← left w, h],
    fun φ => ⟨Ψ φ, t.tensorHat_mk_dualBasis F s hs φ⟩⟩

end Plumbing

noncomputable def tensorHatEquiv (t : FrobeniusForm B A) :
    Module.Induced B A A ≃+ (A →ₗ[B] A) :=
  AddEquiv.ofBijective t.tensorHat t.tensorHat_bijective

section Plumbing

theorem tensorHatEquiv_smul (t : FrobeniusForm B A) (c : A) (z : Module.Induced B A A) (a' : A) :
    t.tensorHatEquiv (c • z) a' = t.tensorHatEquiv z (a' * c) := by
  change t.tensorOne (a' • c • z) = t.tensorOne ((a' * c) • z)
  rw [mul_smul]

end Plumbing

noncomputable def adjunctionUnit (t : FrobeniusForm B A) : A →ₗ[A] Module.Induced B A A where
  toFun a := t.tensorHatEquiv.symm (LinearMap.mulRight B a)
  map_add' a c := by
    try dsimp only
    rw [← map_add]
    congr 1
    exact LinearMap.ext fun y => mul_add y a c
  map_smul' c a := t.tensorHatEquiv.injective <| LinearMap.ext fun y => by
    try dsimp only
    rw [RingHom.id_apply, tensorHatEquiv_smul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
    exact (mul_assoc y c a).symm

noncomputable def casimir (t : FrobeniusForm B A) : Module.Induced B A A :=
  t.adjunctionUnit 1

end FrobeniusForm
