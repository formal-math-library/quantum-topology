import Canon.CategoryTheory.Monoidal.Semisimplification
import Canon.RepresentationTheory.Semisimplification
import Canon.RepresentationTheory.QuantumGroup.Verlinde
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.TensorProduct.Maps

universe u v

open scoped TensorProduct

namespace QuantumGroup

variable (k : Type u) [Field k] (q : kˣ)

/-- A finite-dimensional representation of the `k`-algebra `A` on which every `s ∈ S` acts
semisimply with eigenvalues in `q^ℤ` (a type-1 weight representation).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
structure WeightRep (A : Type v) [Ring A] [Algebra k A] (S : Set A) where
  /-- The underlying space. -/
  V : Type u
  /-- The additive group structure of the underlying space. -/
  [instAddCommGroup : AddCommGroup V]
  /-- The `k`-vector space structure of the underlying space. -/
  [instModule : Module k V]
  /-- The underlying space is finite-dimensional. -/
  [instFiniteDimensional : FiniteDimensional k V]
  /-- The action of `A`. -/
  ρ : A →ₐ[k] Module.End k V
  /-- Each `s ∈ S` is diagonalisable with eigenvalues in `q^ℤ`. -/
  iSup_eigenspace : ∀ s ∈ S, ⨆ m : ℤ, Module.End.eigenspace (ρ s) ((q : k) ^ m) = ⊤

attribute [instance] WeightRep.instAddCommGroup WeightRep.instModule
  WeightRep.instFiniteDimensional

namespace WeightRep

variable {k q} {A : Type v} [Ring A] [Algebra k A] {S : Set A}

/-- The morphisms `X ⟶ Y` of `WeightRep`: the `k`-linear maps intertwining the actions of `A`, as a
`k`-subspace of `X →ₗ[k] Y`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
def Hom (X Y : WeightRep k q A S) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | ∀ a, f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f}
  add_mem' {f f'} hf hf' a := by rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hf' a]
  zero_mem' a := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c f hf a := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

/-- The category of weight representations: morphisms `WeightRep.Hom`, composition and identities
those of linear maps.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance category : CategoryTheory.Category.{u} (WeightRep k q A S) where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.id, fun a => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f f' := ⟨f'.1 ∘ₗ f.1, fun a => by
    rw [LinearMap.comp_assoc, f.2 a, ← LinearMap.comp_assoc, f'.2 a, LinearMap.comp_assoc]⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.1)
  comp_id f := Subtype.ext (LinearMap.id_comp f.1)
  assoc f f' f'' := Subtype.ext (LinearMap.comp_assoc f.1 f'.1 f''.1).symm

/-- Two morphisms of weight representations are equal if their underlying linear maps are
(obligation of the ext API of `WeightRep.category`, used by `WeightRep.isoOfLinearEquiv`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
@[ext]
theorem hom_ext {X Y : WeightRep k q A S} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Weight representations form a preadditive category: morphisms are added as linear maps.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance preadditive : CategoryTheory.Preadditive (WeightRep k q A S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- Weight representations form a `k`-linear category: scalars act on morphisms as on linear maps.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance linear : CategoryTheory.Linear k (WeightRep k q A S) where
  homModule X Y := inferInstanceAs (Module k (Hom X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

/-- The forgetful functor from weight representations to `k`-vector spaces.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
def forget : CategoryTheory.Functor (WeightRep k q A S) (ModuleCat.{u} k) where
  obj X := ModuleCat.of k X.V
  map f := ModuleCat.ofHom f.1

/-- An isomorphism of weight representations from a linear isomorphism intertwining the actions.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
def isoOfLinearEquiv {X Y : WeightRep k q A S} (e : X.V ≃ₗ[k] Y.V)
    (he : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, fun a => LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    have h := LinearMap.congr_fun (he a) x
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h ⊢
    rw [← h, e.symm_apply_apply, e.symm_apply_apply]⟩
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

end WeightRep

section Tensor

variable {k q}

/-- If `f` and `g` are diagonalisable with eigenvalues in `q^ℤ`, so is `f ⊗ g` (obligation of
`WeightRep.tensorObj`, its eigenvalue condition).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem iSup_eigenspace_map {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {f : Module.End k M} {g : Module.End k N}
    (hf : ⨆ m : ℤ, Module.End.eigenspace f ((q : k) ^ m) = ⊤)
    (hg : ⨆ m : ℤ, Module.End.eigenspace g ((q : k) ^ m) = ⊤) :
    ⨆ m : ℤ, Module.End.eigenspace (TensorProduct.map f g) ((q : k) ^ m) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul x y =>
    have hx : x ∈ ⨆ m : ℤ, Module.End.eigenspace f ((q : k) ^ m) := hf ▸ Submodule.mem_top
    have hy : y ∈ ⨆ m : ℤ, Module.End.eigenspace g ((q : k) ^ m) := hg ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy =>
        refine Submodule.mem_iSup_of_mem (a + b) (Module.End.mem_eigenspace_iff.2 ?_)
        rw [TensorProduct.map_tmul, Module.End.mem_eigenspace_iff.1 hx,
          Module.End.mem_eigenspace_iff.1 hy, TensorProduct.smul_tmul_smul,
          zpow_add₀ (Units.ne_zero q)]
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'

variable {A : Type v} [Ring A] [Algebra k A]

/-- The action of `A ⊗ A` on `M ⊗ N` given by actions of `A` on `M` and on `N`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def act₂ {A₁ A₂ M N : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρ₁ : A₁ →ₐ[k] Module.End k M) (ρ₂ : A₂ →ₐ[k] Module.End k N) :
    A₁ ⊗[k] A₂ →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ₁ ρ₂)

variable {M N P M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- `a ⊗ b` acts on `M ⊗ N` by `ρ₁ a ⊗ ρ₂ b` (obligation of `WeightRep.tensorObj`, the action of
the grouplike `s ⊗ s`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
theorem act₂_tmul {A₁ A₂ : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    (ρ₁ : A₁ →ₐ[k] Module.End k M) (ρ₂ : A₂ →ₐ[k] Module.End k N) (a : A₁) (b : A₂) :
    act₂ ρ₁ ρ₂ (a ⊗ₜ b) = TensorProduct.map (ρ₁ a) (ρ₂ b) :=
  TensorProduct.ext' fun _ _ => rfl

end Tensor

namespace WeightRep

section Monoidal

open CategoryTheory MonoidalCategory

variable {k q} {A : Type v} [Ring A] [Bialgebra k A] {S : Set A}

/-- The tensor product `X ⊗ Y` of weight representations over a bialgebra whose distinguished
elements are grouplike: `A` acts on `X ⊗ Y` through the coproduct.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def tensorObj (hS : ∀ s ∈ S, IsGroupLikeElem k s) (X Y : WeightRep k q A S) :
    WeightRep k q A S where
  V := X.V ⊗[k] Y.V
  ρ := (act₂ X.ρ Y.ρ).comp (Bialgebra.comulAlgHom k A)
  iSup_eigenspace s hs := by
    rw [AlgHom.comp_apply, show Bialgebra.comulAlgHom k A s = s ⊗ₜ s from
      (hS s hs).comul_eq_tmul_self, act₂_tmul]
    exact iSup_eigenspace_map (X.iSup_eigenspace s hs) (Y.iSup_eigenspace s hs)

/-- The unit object: `k`, on which `A` acts through the counit.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def tensorUnit (hS : ∀ s ∈ S, IsGroupLikeElem k s) : WeightRep k q A S where
  V := k
  ρ := (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k A)
  iSup_eigenspace s hs := by
    refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 ?_
    rw [Module.End.mem_eigenspace_iff, AlgHom.comp_apply,
      show Bialgebra.counitAlgHom k A s = 1 from (hS s hs).counit_eq_one, map_one, zpow_zero,
      one_smul, Module.End.one_apply]

end Monoidal

end WeightRep

/-- The generators `g`, `g⁻¹`, `E` of `H_q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
inductive HqGen
  /-- The grouplike generator `g`. -/
  | g
  /-- The inverse `g⁻¹`, adjoined as a generator. -/
  | gInv
  /-- The skew-primitive generator `E`. -/
  | E

open FreeAlgebra in
/-- The relations of `H_q`: `g g⁻¹ = g⁻¹ g = 1` and `g E g⁻¹ = q E`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
inductive HqRel : FreeAlgebra k HqGen → FreeAlgebra k HqGen → Prop
  | /-- `g g⁻¹ = 1`. -/ g_gInv : HqRel (ι k .g * ι k .gInv) 1
  | /-- `g⁻¹ g = 1`. -/ gInv_g : HqRel (ι k .gInv * ι k .g) 1
  | /-- `g E = q E g`. -/ g_E : HqRel (ι k .g * ι k .E) ((q : k) • (ι k .E * ι k .g))

/-- The algebra `H_q` generated by a grouplike `g` and `E` with `g E g⁻¹ = q E`; its Hopf structure
is `Hq.comul`, `Hq.character 1` (counit) and `Hq.antipode`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
abbrev Hq : Type u := RingQuot (HqRel k q)

namespace Hq

variable {k q}

/-- A generator of `H_q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
abbrev gen (x : HqGen) : Hq k q := RingQuot.mkAlgHom k (HqRel k q) (FreeAlgebra.ι k x)

/-- The grouplike `g` as a unit of `H_q`, with inverse `g⁻¹`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
def gUnit : (Hq k q)ˣ where
  val := gen .g
  inv := gen .gInv
  val_inv := (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k HqRel.g_gInv).trans (map_one _))
  inv_val := (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k HqRel.gInv_g).trans (map_one _))

/-- The coproduct of `H_q`: `Δ g = g ⊗ g` (grouplike) and `Δ E = E ⊗ g + 1 ⊗ E`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
noncomputable def comul : Hq k q →ₐ[k] Hq k q ⊗[k] Hq k q :=
  have hgE : (gen .g : Hq k q) * gen .E = (q : k) • (gen .E * gen .g) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (HqRel.g_E (k := k) (q := q))
  have hgi : (gen .g : Hq k q) * gen .gInv = 1 := gUnit.val_inv
  have hig : (gen .gInv : Hq k q) * gen .g = 1 := gUnit.inv_val
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => gen .g ⊗ₜ gen .g
    | .gInv => gen .gInv ⊗ₜ gen .gInv
    | .E => gen .E ⊗ₜ gen .g + 1 ⊗ₜ gen .E, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_one, map_smul, FreeAlgebra.lift_ι_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, mul_one, one_mul, smul_add,
        Algebra.TensorProduct.one_def, hgi, hig, hgE,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]⟩

/-- The algebra character `H_q → k` with `g ↦ a` and `E ↦ 0`. The counit of `H_q` is
`character 1`; the character `χ` of EO §5.2 (`χ(g) = q`, generating the characters of the cyclic
group generated by `g`) is `character q`, restricted to `K_q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-con-commutative-cocommutative-hopf-subalgebra-k-q-character. -/
noncomputable def character (a : kˣ) : Hq k q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => (a : k) | .gInv => ((a⁻¹ : kˣ) : k) | .E => 0, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_one, map_smul, FreeAlgebra.lift_ι_apply, Units.mul_inv,
        Units.inv_mul, mul_zero, zero_mul, smul_zero]⟩

/-- The antipode of `H_q`, an anti-homomorphism `H_q → H_qᵐᵒᵖ`: `S g = g⁻¹`, `S E = -E g⁻¹`
(so `S² E = g E g⁻¹ = q E`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
noncomputable def antipode : Hq k q →ₐ[k] (Hq k q)ᵐᵒᵖ :=
  have hgE : (gen .g : Hq k q) * gen .E = (q : k) • (gen .E * gen .g) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (HqRel.g_E (k := k) (q := q))
  have hgi : (gen .g : Hq k q) * gen .gInv = 1 := gUnit.val_inv
  have hig : (gen .gInv : Hq k q) * gen .g = 1 := gUnit.inv_val
  have h : (gen .E : Hq k q) * gen .gInv = (q : k) • (gen .gInv * gen .E) := by
    calc (gen .E : Hq k q) * gen .gInv = gen .gInv * (gen .g * gen .E) * gen .gInv := by
          rw [← mul_assoc (gen .gInv), hig, one_mul]
      _ = _ := by
          rw [hgE, mul_smul_comm, smul_mul_assoc]
          simp only [mul_assoc, hgi, mul_one]
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => .op (gen .gInv)
    | .gInv => .op (gen .g)
    | .E => .op ((-1 : k) • (gen .E * gen .gInv)), by
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective <;>
      simp only [map_mul, map_one, map_smul, FreeAlgebra.lift_ι_apply, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_one, MulOpposite.unop_smul, hgi, hig]
    simp only [h, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm]⟩

/-- `H_q` is a bialgebra with coproduct `Hq.comul` and counit `Hq.character 1`: coassociativity and
the counit laws hold on the generators `g`, `g⁻¹`, `E`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-hopf-algebra-h-q. -/
noncomputable instance : Bialgebra k (Hq k q) :=
  Bialgebra.ofAlgHom comul (character 1)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [comul, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.assoc_tmul,
          map_add, TensorProduct.add_tmul, map_one, Algebra.TensorProduct.one_def, add_assoc,
          TensorProduct.tmul_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [character, Units.val_one, inv_one, comul, AlgHom.coe_comp,
          Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.lid_symm_apply, map_add, TensorProduct.zero_tmul, map_one,
          zero_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [character, Units.val_one, inv_one, comul, AlgHom.coe_comp,
          Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.rid_symm_apply, map_add, TensorProduct.tmul_zero, add_zero])

/-- The subalgebra `K_q ⊂ H_q` generated by `g^{±1}` and `E^n`. When `q` has order `n` it is a
commutative Hopf subalgebra, with `Δ(E^n) = E^n ⊗ g^n + 1 ⊗ E^n` (`E^n` is skew-primitive); only
its image in `H_q/(g^n - 1)` (`HqRoot.Kq`) is cocommutative, with `E^n` primitive.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-con-commutative-cocommutative-hopf-subalgebra-k-q-character. -/
def Kq (n : ℕ) : Subalgebra k (Hq k q) := Algebra.adjoin k {gen .g, gen .gInv, gen .E ^ n}

end Hq

/-- The category `C_q` of finite-dimensional `H_q`-modules on which `g` acts semisimply with
eigenvalues powers of `q` (its tensor product `WeightRep.tensorObj` through `Hq.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
abbrev GLqCq : Type (u + 1) := WeightRep k q (Hq k q) {Hq.gen .g}

section GLqCqTensor

variable {k q}

/-- The generator `g` of `H_q` is grouplike: `Δ g = g ⊗ g` and `ε g = 1` (obligation of
`GLqCq.tensorObj` and `GLqCq.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
theorem Hq.isGroupLikeElem_g : IsGroupLikeElem k (Hq.gen .g : Hq k q) where
  counit_eq_one := by
    change Hq.character 1 (Hq.gen .g : Hq k q) = 1
    simp only [Hq.character, Units.val_one, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
  comul_eq_tmul_self := by
    change Hq.comul (Hq.gen .g : Hq k q) = _
    simp only [Hq.comul, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The distinguished elements `{g}` of `C_q` are grouplike (obligation of `GLqCq.tensorObj` and
`GLqCq.tensorUnit`, the hypothesis of `WeightRep.tensorObj` and `WeightRep.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
theorem Hq.groupLike_S : ∀ s ∈ ({Hq.gen .g} : Set (Hq k q)), IsGroupLikeElem k s := by
  rintro s rfl; exact Hq.isGroupLikeElem_g

/-- The tensor product `X ⊗ Y` of `C_q`: `H_q` acts on `X ⊗ Y` through `Hq.comul`
(`WeightRep.tensorObj`, `g` being grouplike).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def GLqCq.tensorObj (X Y : GLqCq k q) : GLqCq k q :=
  WeightRep.tensorObj Hq.groupLike_S X Y

variable (k q) in
/-- The unit object of `C_q`: `k`, on which `H_q` acts through the counit `Hq.character 1`
(`WeightRep.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def GLqCq.tensorUnit : GLqCq k q :=
  WeightRep.tensorUnit Hq.groupLike_S

end GLqCqTensor

/-- The components `X ≅ X**`, `v ↦ (φ ↦ φ (g v))`, on underlying spaces, of the pivotal structure
of `C_q` given by `g` (its naturality and monoidality, and the duals of `C_q`, are not encoded).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def GLqCq.pivotal {k : Type u} [Field k] {q : kˣ} (X : GLqCq k q) :
    X.V ≃ₗ[k] Module.Dual k (Module.Dual k X.V) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map X.ρ.toMonoidHom Hq.gUnit)).trans
    (Module.evalEquiv k X.V)

section Equiv

variable {k q}

/-- The relation `g E = q E g` in `H_q` (obligation of `GLqCq.toHqRep`, the field `g_mul_E`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem Hq.g_mul_E :
    (Hq.gen .g : Hq k q) * Hq.gen .E = (q : k) • (Hq.gen .E * Hq.gen .g) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (HqRel.g_E (k := k) (q := q))

/-- `g⁻¹` acts as the inverse of `g` in every representation of `H_q` (obligation of
`Hq.intertwines`, hence of `GLqCq.toHqRep` being full and of `HqRep.toCqRoot`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem Hq.rho_gInv {U : Type*} [AddCommGroup U] [Module k U]
    (ρ : Hq k q →ₐ[k] Module.End k U) :
    ρ (Hq.gen .gInv) ∘ₗ ρ (Hq.gen .g) = LinearMap.id ∧
      ρ (Hq.gen .g) ∘ₗ ρ (Hq.gen .gInv) = LinearMap.id :=
  ⟨by rw [← Module.End.mul_eq_comp, ← map_mul,
      show (Hq.gen .gInv : Hq k q) * Hq.gen .g = 1 from Hq.gUnit.inv_val, map_one]; rfl,
    by rw [← Module.End.mul_eq_comp, ← map_mul,
      show (Hq.gen .g : Hq k q) * Hq.gen .gInv = 1 from Hq.gUnit.val_inv, map_one]; rfl⟩

/-- A linear map commuting with the actions of `g` and `E` commutes with the action of all of
`H_q` (obligation of the `Full` instance of `GLqCq.toHqRep` and of `HqRep.toCqRoot`'s action on
morphisms).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem Hq.intertwines {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ₁ : Hq k q →ₐ[k] Module.End k V) (ρ₂ : Hq k q →ₐ[k] Module.End k W)
    (f : V →ₗ[k] W) (hg : f ∘ₗ ρ₁ (Hq.gen .g) = ρ₂ (Hq.gen .g) ∘ₗ f)
    (hE : f ∘ₗ ρ₁ (Hq.gen .E) = ρ₂ (Hq.gen .E) ∘ₗ f) (a : Hq k q) : f ∘ₗ ρ₁ a = ρ₂ a ∘ₗ f := by
  have hinv₁ := Hq.rho_gInv ρ₁
  have hinv₂ := Hq.rho_gInv ρ₂
  have hgInv : f ∘ₗ ρ₁ (Hq.gen .gInv) = ρ₂ (Hq.gen .gInv) ∘ₗ f := by
    calc f ∘ₗ ρ₁ (Hq.gen .gInv)
        = (ρ₂ (Hq.gen .gInv) ∘ₗ ρ₂ (Hq.gen .g)) ∘ₗ f ∘ₗ ρ₁ (Hq.gen .gInv) := by
          rw [hinv₂.1, LinearMap.id_comp]
      _ = ρ₂ (Hq.gen .gInv) ∘ₗ (f ∘ₗ ρ₁ (Hq.gen .g)) ∘ₗ ρ₁ (Hq.gen .gInv) := by
          rw [hg]; rfl
      _ = ρ₂ (Hq.gen .gInv) ∘ₗ f := by
          simp only [LinearMap.comp_assoc, hinv₁.2, LinearMap.comp_id]
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (HqRel k q) a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 x => cases x <;> assumption
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- On an object of `C_q` (`HqRep`) the action of `g` is invertible: it is diagonalisable with
nonzero eigenvalues `q^m` (obligation of `GLqCq.ofHqRep`, the image of `g⁻¹`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem HqRep.isUnit_g (Y : HqRep k q) : IsUnit Y.g := by
  rw [Module.End.isUnit_iff]
  have hinj : Function.Injective Y.g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have h0 : v ∈ Module.End.eigenspace Y.g 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hv
    have hle : ⨆ m : ℤ, Module.End.eigenspace Y.g ((q : k) ^ m) ≤
        ⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace Y.g μ :=
      iSup_le fun m => le_iSup₂_of_le ((q : k) ^ m) (zpow_ne_zero m q.ne_zero) le_rfl
    exact (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep Y.g 0) v h0
      (hle (Y.iSup_eigenspace ▸ Submodule.mem_top))).symm ▸ Submodule.zero_mem _
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- For `q^n = 1`, `g^n` acts by `1` on every object of `C_q` (obligation of `HqRep.toCqRoot`,
the descent of the action to `H_q/(g^n - 1)`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
private theorem HqRep.g_pow_eq_one (Y : HqRep k q) {n : ℕ} (hq : q ^ n = 1) : Y.g ^ n = 1 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ m : ℤ, Module.End.eigenspace Y.g ((q : k) ^ m) :=
    Y.iSup_eigenspace ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    rw [Module.End.mem_eigenspace_iff] at hv
    have hj : ∀ j : ℕ, (Y.g ^ j) v = ((q : k) ^ m) ^ j • v := fun j => by
      induction j with
      | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
    rw [hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← Units.val_pow_eq_pow_val, hq, Units.val_one, one_zpow, one_smul, Module.End.one_apply]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

namespace GLqCq

open CategoryTheory

/-- The functor `C_q → HqRep`, `X ↦ (X, ρ g, ρ E)`, from weight representations of `H_q` to the
category `HqRep` of `Canon.RepresentationTheory.QuantumGroup.Verlinde` (both realise `C_q`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
def toHqRep : GLqCq k q ⥤ HqRep k q where
  obj X :=
    { V := X.V
      g := X.ρ (Hq.gen .g)
      E := X.ρ (Hq.gen .E)
      g_mul_E := by rw [← map_mul, Hq.g_mul_E, map_smul, map_mul]
      iSup_eigenspace := X.iSup_eigenspace _ rfl }
  map f := ⟨f.1, f.2 _, f.2 _⟩

/-- The object of `GLqCq` given by an object `(V, g, E)` of `HqRep`: `H_q` acts by `g ↦ g`,
`g⁻¹ ↦ g⁻¹` (`g` is invertible, `HqRep.isUnit_g`), `E ↦ E`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable abbrev ofHqRep (Y : HqRep k q) : GLqCq k q where
  V := Y.V
  ρ := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
      | .g => Y.g | .gInv => ((Y.isUnit_g.unit⁻¹ : (Module.End k Y.V)ˣ) : Module.End k Y.V)
      | .E => Y.E, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_one, map_smul, FreeAlgebra.lift_ι_apply, IsUnit.mul_val_inv,
        IsUnit.val_inv_mul, Y.g_mul_E]⟩
  iSup_eigenspace := by
    rintro s rfl
    simpa only [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply] using
      Y.iSup_eigenspace

/-- `g` acts on `ofHqRep Y` as on `Y` (obligation of `HqRep.toCqRoot`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem ofHqRep_ρ_g (Y : HqRep k q) : (ofHqRep Y).ρ (Hq.gen .g) = Y.g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `E` acts on `ofHqRep Y` as on `Y` (obligation of `HqRep.toCqRoot`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
private theorem ofHqRep_ρ_E (Y : HqRep k q) : (ofHqRep Y).ρ (Hq.gen .E) = Y.E :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `GLqCq.toHqRep` is faithful: it does not change the underlying linear maps.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance : (toHqRep (k := k) (q := q)).Faithful where
  map_injective {X Y} _ _ h := by
    ext v; exact congrArg (fun φ : toHqRep.obj X ⟶ toHqRep.obj Y => φ.1 v) h

/-- `GLqCq.toHqRep` is full: a map commuting with `g` and `E` commutes with all of `H_q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance : (toHqRep (k := k) (q := q)).Full where
  map_surjective {X Y} φ :=
    ⟨⟨φ.1, Hq.intertwines X.ρ Y.ρ φ.1 φ.2.1 φ.2.2⟩, rfl⟩

/-- `GLqCq.toHqRep` is essentially surjective: `Y ≅ toHqRep (ofHqRep Y)`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance : (toHqRep (k := k) (q := q)).EssSurj where
  mem_essImage Y := ⟨ofHqRep Y, ⟨
    { hom := ⟨LinearMap.id, by
          simp only [toHqRep, ofHqRep, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
          rfl, by
          simp only [toHqRep, ofHqRep, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
          rfl⟩
      inv := ⟨LinearMap.id, by
          simp only [toHqRep, ofHqRep, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
          rfl, by
          simp only [toHqRep, ofHqRep, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
          rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩

/-- `GLqCq.toHqRep` is an equivalence.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
instance : (toHqRep (k := k) (q := q)).IsEquivalence where

/-- The two carriers of `C_q` agree: `GLqCq k q ≌ HqRep k q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5, unnumbered (p. 21).
Catalogue: rt-def-category-c-q-pivotal-structure. -/
noncomputable def equivHqRep : GLqCq k q ≌ HqRep k q := toHqRep.asEquivalence

end GLqCq

end Equiv

/-- `H_q/(g^n - 1)`, for `q` a root of unity of order `n`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
abbrev HqRoot (n : ℕ) : Type u := RingQuot fun a b : Hq k q => a = Hq.gen .g ^ n ∧ b = 1

namespace HqRoot

variable {k q} {n : ℕ}

/-- The quotient map `H_q → H_q/(g^n - 1)`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
abbrev mk (n : ℕ) : Hq k q →ₐ[k] HqRoot k q n := RingQuot.mkAlgHom k _

/-- `g^n = 1` in `H_q/(g^n - 1)` (obligation of `HqRoot.comul`, `HqRoot.counit` and
`HqRoot.antipode`, the descent through the relation `g^n = 1`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
theorem mk_g_pow : mk n (Hq.gen .g ^ n : Hq k q) = 1 :=
  (RingQuot.mkAlgHom_rel k (s := fun a b : Hq k q => a = Hq.gen .g ^ n ∧ b = 1)
    ⟨rfl, rfl⟩).trans (map_one _)

/-- The coproduct of `H_q/(g^n - 1)`, descended from `Hq.comul` (`Δ(g^n) = g^n ⊗ g^n`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable def comul : HqRoot k q n →ₐ[k] HqRoot k q n ⊗[k] HqRoot k q n :=
  RingQuot.liftAlgHom k ⟨(Algebra.TensorProduct.map (mk n) (mk n)).comp Hq.comul, by
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Hq.comul, AlgHom.coe_comp, Function.comp_apply, map_pow,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.one_def]
    rw [(map_pow (mk n) (Hq.gen .g : Hq k q) n).symm.trans mk_g_pow]⟩

/-- The counit of `H_q/(g^n - 1)`, descended from `Hq.character 1`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable def counit : HqRoot k q n →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨Hq.character 1, by
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Hq.character, Units.val_one, inv_one, map_pow, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, one_pow, map_one]⟩

/-- The antipode of `H_q/(g^n - 1)`, descended from `Hq.antipode` (`S(g^n) = g^{-n}`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable def antipode : HqRoot k q n →ₐ[k] (HqRoot k q n)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨(AlgHom.op (mk n)).comp Hq.antipode, by
    rintro _ _ ⟨rfl, rfl⟩
    apply MulOpposite.unop_injective
    have h0 : (Hq.gen .gInv : Hq k q) ^ n * Hq.gen .g ^ n = 1 := by
      have := congrArg Units.val (show (Hq.gUnit (k := k) (q := q))⁻¹ ^ n * Hq.gUnit ^ n = 1 by
        rw [inv_pow, inv_mul_cancel])
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    have h : mk n ((Hq.gen .gInv : Hq k q) ^ n) * mk n (Hq.gen .g ^ n) = 1 := by
      rw [← map_mul, h0, map_one]
    rw [mk_g_pow, mul_one] at h
    simpa only [Hq.antipode, MulOpposite.op_smul, MulOpposite.op_mul, AlgHom.coe_comp,
      Function.comp_apply, map_pow, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      AlgHom.op_apply_apply, MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.op_pow,
      map_one, MulOpposite.unop_one, MulOpposite.op_one] using h⟩

/-- `H_q/(g^n - 1)` is a bialgebra, with the descended coproduct and counit.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable instance : Bialgebra k (HqRoot k q n) :=
  Bialgebra.ofAlgHom comul counit
    (RingQuot.ringQuot_ext' _ _ _ <| RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <|
      funext fun x => by
        cases x <;>
          simp only [comul, Hq.comul, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
            Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.assoc_tmul, map_add, map_one, TensorProduct.add_tmul,
            Algebra.TensorProduct.one_def, add_assoc, TensorProduct.tmul_add])
    (RingQuot.ringQuot_ext' _ _ _ <| RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <|
      funext fun x => by
        cases x <;>
          simp only [counit, Hq.character, Units.val_one, inv_one, comul, Hq.comul,
            AlgHom.coe_comp, Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
            FreeAlgebra.lift_ι_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_symm_apply, map_add, map_one,
            TensorProduct.zero_tmul, zero_add])
    (RingQuot.ringQuot_ext' _ _ _ <| RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <|
      funext fun x => by
        cases x <;>
          simp only [counit, Hq.character, Units.val_one, inv_one, comul, Hq.comul,
            AlgHom.coe_comp, Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
            FreeAlgebra.lift_ι_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply, map_add, map_one,
            TensorProduct.tmul_zero, add_zero])

/-- The image of `K_q` in `H_q/(g^n - 1)`, the source's `K_q/(g^n - 1)`: a commutative and
cocommutative Hopf subalgebra when `q` has order `n` (`E^n` primitive).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-con-commutative-cocommutative-hopf-subalgebra-k-q-character. -/
def Kq (n : ℕ) : Subalgebra k (HqRoot k q n) := (Hq.Kq n).map (mk n)

end HqRoot

/-- `C_q := Rep(H_q/(g^n - 1))` for `q` a root of unity of order `n`: all finite-dimensional
representations of the quotient (no condition on `g`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
abbrev CqRoot (n : ℕ) : Type (u + 1) := WeightRep k q (HqRoot k q n) ∅

namespace HqRep

open CategoryTheory

variable {k q}

/-- For `q^n = 1`, an object of `C_q` (`HqRep`) as a representation of `H_q/(g^n - 1)`: `g^n`
acts by `1` (`HqRep.g_pow_eq_one`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable abbrev toCqRootObj {n : ℕ} (hq : q ^ n = 1) (Y : HqRep k q) : CqRoot k q n where
  V := (GLqCq.ofHqRep Y).V
  ρ := RingQuot.liftAlgHom k ⟨(GLqCq.ofHqRep Y).ρ, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_pow, map_one, GLqCq.ofHqRep_ρ_g]
    exact Y.g_pow_eq_one hq⟩
  iSup_eigenspace := fun _ h => h.elim

/-- `H_q/(g^n - 1)` acts on `toCqRootObj hq Y` through `H_q` (obligation of `HqRep.toCqRoot`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
private theorem toCqRootObj_ρ {n : ℕ} (hq : q ^ n = 1) (Y : HqRep k q) (a : Hq k q) :
    (toCqRootObj (n := n) hq Y).ρ (HqRoot.mk n a) = (GLqCq.ofHqRep Y).ρ a :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- For `q^n = 1`, the functor `C_q → Rep(H_q/(g^n - 1))` (`HqRep k q ⥤ CqRoot k q n`), identity
on underlying spaces and maps; it is fully faithful. It is an equivalence when `q` has order `n`
(every `g` with `g^n = 1` is then semisimple with eigenvalues in `q^ℤ`), which is not encoded.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 22).
Catalogue: rt-def-c-q-quotient-category-when-q-root-unity. -/
noncomputable def toCqRoot {n : ℕ} (hq : q ^ n = 1) : HqRep k q ⥤ CqRoot k q n where
  obj := toCqRootObj hq
  map {X Y} f := ⟨f.1, fun a => by
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
    rw [toCqRootObj_ρ, toCqRootObj_ρ]
    refine Hq.intertwines (GLqCq.ofHqRep X).ρ (GLqCq.ofHqRep Y).ρ
      (f.1 : (GLqCq.ofHqRep X).V →ₗ[k] (GLqCq.ofHqRep Y).V) ?_ ?_ b
    · rw [GLqCq.ofHqRep_ρ_g, GLqCq.ofHqRep_ρ_g]; exact f.2.1
    · rw [GLqCq.ofHqRep_ρ_E, GLqCq.ofHqRep_ρ_E]; exact f.2.2⟩

end HqRep

/-- `ν(V(m, d)) = 2m - d + 1 ∈ ℤ/2n` on the label `(m, d)` of the simple object `V(m, d)` of `C_q`,
`m < n`, `n ∤ d` (its value on objects is `CqRoot.nuObj`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-def-invariant-z-2n-simple-object-c-q. -/
def CqRoot.nu (n : ℕ) (p : {p : Fin n × ℕ // ¬ n ∣ p.2}) : ZMod (2 * n) :=
  2 * ((p.1.1 : ℕ) : ZMod (2 * n)) - (p.1.2 : ZMod (2 * n)) + 1

/-- The objects of `C_q` isomorphic to some `V(m, d) = HqRep.rootOfUnitySimple q n (m, d)`. For
`q` of order `n` these are the non-negligible indecomposables of `C_q`, the simple objects of its
semisimplification; `V(m, d)` with `d ≥ 2` is not simple in `C_q` itself (the tail of its
`E`-string is a proper subobject).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-def-invariant-z-2n-simple-object-c-q. -/
def CqRoot.IsLabelled (n : ℕ) : CategoryTheory.ObjectProperty (HqRep k q) :=
  fun X => ∃ p, Nonempty (X ≅ HqRep.rootOfUnitySimple q n p)

/-- `ν(X)` for an object `X ≅ V(m, d)` of `C_q` (`CqRoot.IsLabelled`): `ν` of a label of `X`,
chosen; independent of the choice for `q` of order `n`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-def-invariant-z-2n-simple-object-c-q. -/
noncomputable def CqRoot.nuObj {k : Type u} [Field k] {q : kˣ} (n : ℕ) (X : HqRep k q)
    (hX : CqRoot.IsLabelled k q n X) : ZMod (2 * n) :=
  CqRoot.nu n hX.choose

/-- The labels `(m, d)` with `ν(V(m, d)) = 0`, those of the simple objects spanning `C_q^0`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-con-tensor-subcategory-c-q-0-trivial-objects. -/
def CqRoot.trivialLabels (n : ℕ) : Set {p : Fin n × ℕ // ¬ n ∣ p.2} := {p | CqRoot.nu n p = 0}

open CategoryTheory in
/-- `C_q^0` on objects, as a full subcategory of `C_q`: the objects `X` whose every split summand
`V(m, d)` (a pair `i : V(m, d) ⟶ X`, `r : X ⟶ V(m, d)` with `i ≫ r = 𝟙`) has `ν(V(m, d)) = 0`, i.e.
whose image in the semisimplification lies in the span of the simple objects with `ν = 0`. It is
closed under direct sums and summands.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (p. 23).
Catalogue: rt-con-tensor-subcategory-c-q-0-trivial-objects. -/
def CqRoot.trivialPart (n : ℕ) : CategoryTheory.ObjectProperty (HqRep k q) :=
  fun X => ∀ p : {p : Fin n × ℕ // ¬ n ∣ p.2}, ∀ (i : HqRep.rootOfUnitySimple q n p ⟶ X)
    (r : X ⟶ HqRep.rootOfUnitySimple q n p), i ≫ r = 𝟙 _ → p ∈ CqRoot.trivialLabels n

/-- The generators `g₁, g₁⁻¹, g₂, g₂⁻¹, e, f` of `U_q(gl₂)`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
inductive Uqgl2Gen
  /-- The grouplike generator `g₁`. -/
  | g₁
  /-- The inverse `g₁⁻¹`, adjoined as a generator. -/
  | g₁Inv
  /-- The grouplike generator `g₂`. -/
  | g₂
  /-- The inverse `g₂⁻¹`, adjoined as a generator. -/
  | g₂Inv
  /-- The raising generator `e`. -/
  | e
  /-- The lowering generator `f`. -/
  | f

open FreeAlgebra in
/-- The relations of `U_q(gl₂)`: `g₁, g₂` commuting invertibles, `g₁ e g₁⁻¹ = q e`,
`g₁ f g₁⁻¹ = q⁻¹ f`, `g₂ e g₂⁻¹ = q⁻¹ e`, `g₂ f g₂⁻¹ = q f`,
`[e, f] = (q - q⁻¹)⁻¹ (g₁ g₂⁻¹ - g₂ g₁⁻¹)`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
inductive Uqgl2Rel : FreeAlgebra k Uqgl2Gen → FreeAlgebra k Uqgl2Gen → Prop
  | /-- `g₁ g₁⁻¹ = 1`. -/ g₁_inv : Uqgl2Rel (ι k .g₁ * ι k .g₁Inv) 1
  | /-- `g₁⁻¹ g₁ = 1`. -/ inv_g₁ : Uqgl2Rel (ι k .g₁Inv * ι k .g₁) 1
  | /-- `g₂ g₂⁻¹ = 1`. -/ g₂_inv : Uqgl2Rel (ι k .g₂ * ι k .g₂Inv) 1
  | /-- `g₂⁻¹ g₂ = 1`. -/ inv_g₂ : Uqgl2Rel (ι k .g₂Inv * ι k .g₂) 1
  | /-- `g₁ g₂ = g₂ g₁`. -/ g₁_g₂ : Uqgl2Rel (ι k .g₁ * ι k .g₂) (ι k .g₂ * ι k .g₁)
  | /-- `g₁ e = q e g₁`. -/ g₁_e : Uqgl2Rel (ι k .g₁ * ι k .e) ((q : k) • (ι k .e * ι k .g₁))
  | /-- `g₁ f = q⁻¹ f g₁`. -/
    g₁_f : Uqgl2Rel (ι k .g₁ * ι k .f) (((q⁻¹ : kˣ) : k) • (ι k .f * ι k .g₁))
  | /-- `g₂ e = q⁻¹ e g₂`. -/
    g₂_e : Uqgl2Rel (ι k .g₂ * ι k .e) (((q⁻¹ : kˣ) : k) • (ι k .e * ι k .g₂))
  | /-- `g₂ f = q f g₂`. -/ g₂_f : Uqgl2Rel (ι k .g₂ * ι k .f) ((q : k) • (ι k .f * ι k .g₂))
  | /-- `[e, f] = (g₁ g₂⁻¹ - g₂ g₁⁻¹) / (q - q⁻¹)`. -/
    e_f : Uqgl2Rel (ι k .e * ι k .f - ι k .f * ι k .e)
      (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (ι k .g₁ * ι k .g₂Inv - ι k .g₂ * ι k .g₁Inv))

/-- The algebra `U_q(gl₂)`, whose weight representations realise `Rep GL_q(2)`; its bialgebra
structure is `Uqgl2.comul` (`Δ e = e ⊗ g₁g₂⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + g₂g₁⁻¹ ⊗ f`, `g₁, g₂`
grouplike) and `Uqgl2.counit`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
abbrev Uqgl2 : Type u := RingQuot (Uqgl2Rel k q)

namespace Uqgl2

variable {k q}

/-- A generator of `U_q(gl₂)`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
abbrev gen (x : Uqgl2Gen) : Uqgl2 k q := RingQuot.mkAlgHom k (Uqgl2Rel k q) (FreeAlgebra.ι k x)

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem rel {x y : FreeAlgebra k Uqgl2Gen} (h : Uqgl2Rel k q x y) :
    RingQuot.mkAlgHom k (Uqgl2Rel k q) x = RingQuot.mkAlgHom k (Uqgl2Rel k q) y :=
  RingQuot.mkAlgHom_rel k h

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁_g₁Inv : (gen .g₁ : Uqgl2 k q) * gen .g₁Inv = 1 := by
  simpa only [map_mul, map_one] using rel (q := q) .g₁_inv

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁Inv_g₁ : (gen .g₁Inv : Uqgl2 k q) * gen .g₁ = 1 := by
  simpa only [map_mul, map_one] using rel (q := q) .inv_g₁

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂_g₂Inv : (gen .g₂ : Uqgl2 k q) * gen .g₂Inv = 1 := by
  simpa only [map_mul, map_one] using rel (q := q) .g₂_inv

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂Inv_g₂ : (gen .g₂Inv : Uqgl2 k q) * gen .g₂ = 1 := by
  simpa only [map_mul, map_one] using rel (q := q) .inv_g₂

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁_g₂ : (gen .g₁ : Uqgl2 k q) * gen .g₂ = gen .g₂ * gen .g₁ := by
  simpa only [map_mul] using rel (q := q) .g₁_g₂

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁_e : (gen .g₁ : Uqgl2 k q) * gen .e = (q : k) • (gen .e * gen .g₁) := by
  simpa only [map_mul, map_smul] using rel (q := q) .g₁_e

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁_f : (gen .g₁ : Uqgl2 k q) * gen .f = ((q⁻¹ : kˣ) : k) • (gen .f * gen .g₁) := by
  simpa only [map_mul, map_smul] using rel (q := q) .g₁_f

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂_e : (gen .g₂ : Uqgl2 k q) * gen .e = ((q⁻¹ : kˣ) : k) • (gen .e * gen .g₂) := by
  simpa only [map_mul, map_smul] using rel (q := q) .g₂_e

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂_f : (gen .g₂ : Uqgl2 k q) * gen .f = (q : k) • (gen .f * gen .g₂) := by
  simpa only [map_mul, map_smul] using rel (q := q) .g₂_f

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem e_f : (gen .e : Uqgl2 k q) * gen .f - gen .f * gen .e =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .g₁ * gen .g₂Inv - gen .g₂ * gen .g₁Inv) := by
  simpa only [map_mul, map_smul, map_sub] using rel (q := q) .e_f

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂Inv_g₁ : (gen .g₂Inv : Uqgl2 k q) * gen .g₁ = gen .g₁ * gen .g₂Inv := by
  calc (gen .g₂Inv : Uqgl2 k q) * gen .g₁ = gen .g₂Inv * gen .g₁ * (gen .g₂ * gen .g₂Inv) := by
        rw [g₂_g₂Inv, mul_one]
    _ = gen .g₂Inv * (gen .g₁ * gen .g₂) * gen .g₂Inv := by simp only [mul_assoc]
    _ = _ := by rw [g₁_g₂, ← mul_assoc, g₂Inv_g₂, one_mul]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁Inv_g₂ : (gen .g₁Inv : Uqgl2 k q) * gen .g₂ = gen .g₂ * gen .g₁Inv := by
  calc (gen .g₁Inv : Uqgl2 k q) * gen .g₂ = gen .g₁Inv * gen .g₂ * (gen .g₁ * gen .g₁Inv) := by
        rw [g₁_g₁Inv, mul_one]
    _ = gen .g₁Inv * (gen .g₂ * gen .g₁) * gen .g₁Inv := by simp only [mul_assoc]
    _ = _ := by rw [← g₁_g₂, ← mul_assoc, g₁Inv_g₁, one_mul]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁_g₂_g₁Inv : (gen .g₁ : Uqgl2 k q) * (gen .g₂ * gen .g₁Inv) = gen .g₂ := by
  rw [← mul_assoc, g₁_g₂, mul_assoc, g₁_g₁Inv, mul_one]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂_g₁_g₂Inv : (gen .g₂ : Uqgl2 k q) * (gen .g₁ * gen .g₂Inv) = gen .g₁ := by
  rw [← mul_assoc, ← g₁_g₂, mul_assoc, g₂_g₂Inv, mul_one]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁Inv_e :
    (gen .g₁Inv : Uqgl2 k q) * gen .e = ((q⁻¹ : kˣ) : k) • (gen .e * gen .g₁Inv) := by
  calc (gen .g₁Inv : Uqgl2 k q) * gen .e = ((q⁻¹ : kˣ) : k) • (gen .g₁Inv * ((q : k) • (gen .e *
        gen .g₁)) * gen .g₁Inv) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
        simp only [mul_assoc, g₁_g₁Inv, mul_one]
    _ = _ := by rw [← g₁_e, ← mul_assoc, g₁Inv_g₁, one_mul]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂Inv_f :
    (gen .g₂Inv : Uqgl2 k q) * gen .f = ((q⁻¹ : kˣ) : k) • (gen .f * gen .g₂Inv) := by
  calc (gen .g₂Inv : Uqgl2 k q) * gen .f = ((q⁻¹ : kˣ) : k) • (gen .g₂Inv * ((q : k) • (gen .f *
        gen .g₂)) * gen .g₂Inv) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
        simp only [mul_assoc, g₂_g₂Inv, mul_one]
    _ = _ := by rw [← g₂_f, ← mul_assoc, g₂Inv_g₂, one_mul]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem K'_e : (gen .g₂ : Uqgl2 k q) * gen .g₁Inv * gen .e =
    (((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k)) • (gen .e * (gen .g₂ * gen .g₁Inv)) := by
  rw [mul_assoc, g₁Inv_e, mul_smul_comm, ← mul_assoc, g₂_e, smul_mul_assoc, smul_smul, mul_assoc]

/-- A relation of `U_q(gl₂)` in the form used by `Uqgl2.comul` (obligation of `Uqgl2.comul`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem K_f : (gen .g₁ : Uqgl2 k q) * gen .g₂Inv * gen .f =
    (((q⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k)) • (gen .f * (gen .g₁ * gen .g₂Inv)) := by
  rw [mul_assoc, g₂Inv_f, mul_smul_comm, ← mul_assoc, g₁_f, smul_mul_assoc, smul_smul, mul_assoc]

/-- The coproduct of `U_q(gl₂)`: `g₁, g₂` (and their inverses) grouplike,
`Δ e = e ⊗ g₁g₂⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + g₂g₁⁻¹ ⊗ f`; it respects
`[e, f] = (g₁g₂⁻¹ - g₂g₁⁻¹)/(q - q⁻¹)` for every `q` (including the value `0⁻¹ = 0` at `q² = 1`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable def comul : Uqgl2 k q →ₐ[k] Uqgl2 k q ⊗[k] Uqgl2 k q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g₁ => gen .g₁ ⊗ₜ gen .g₁
    | .g₁Inv => gen .g₁Inv ⊗ₜ gen .g₁Inv
    | .g₂ => gen .g₂ ⊗ₜ gen .g₂
    | .g₂Inv => gen .g₂Inv ⊗ₜ gen .g₂Inv
    | .e => gen .e ⊗ₜ (gen .g₁ * gen .g₂Inv) + 1 ⊗ₜ gen .e
    | .f => gen .f ⊗ₜ 1 + (gen .g₂ * gen .g₁Inv) ⊗ₜ gen .f, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, mul_one, one_mul, smul_add,
        Algebra.TensorProduct.one_def, g₁_g₁Inv, g₁Inv_g₁, g₂_g₂Inv, g₂Inv_g₂, g₁_g₂,
        TensorProduct.smul_tmul']
    · rw [g₁_e, mul_assoc _ _ (gen .g₁), g₂Inv_g₁, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    · rw [g₁_f, g₁_g₂_g₁Inv, mul_assoc _ _ (gen .g₁), g₁Inv_g₁, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    · rw [g₂_e, g₂_g₁_g₂Inv, mul_assoc _ _ (gen .g₂), g₂Inv_g₂, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    · rw [g₂_f, mul_assoc _ _ (gen .g₂), g₁Inv_g₂, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    · rw [K'_e, K_f, TensorProduct.smul_tmul]
      calc _ = (gen .e * gen .f - gen .f * gen .e) ⊗ₜ[k] (gen .g₁ * gen .g₂Inv) +
            (gen .g₂ * gen .g₁Inv) ⊗ₜ[k] (gen .e * gen .f - gen .f * gen .e) := by
            rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
        _ = _ := by
            rw [e_f, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
              TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            congr 1; abel⟩

/-- The counit of `U_q(gl₂)`: `g₁^{±1}, g₂^{±1} ↦ 1`, `e, f ↦ 0`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable def counit : Uqgl2 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g₁ => 1 | .g₁Inv => 1 | .g₂ => 1 | .g₂Inv => 1 | .e => 0 | .f => 0, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply, mul_one,
        mul_zero, smul_zero, sub_self]⟩

/-- `g₂⁻¹ e = q e g₂⁻¹` in `U_q(gl₂)` (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂Inv_e :
    (gen .g₂Inv : Uqgl2 k q) * gen .e = (q : k) • (gen .e * gen .g₂Inv) := by
  calc (gen .g₂Inv : Uqgl2 k q) * gen .e = (q : k) • (gen .g₂Inv * (((q⁻¹ : kˣ) : k) • (gen .e *
        gen .g₂)) * gen .g₂Inv) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]
        simp only [mul_assoc, g₂_g₂Inv, mul_one]
    _ = _ := by rw [← g₂_e, ← mul_assoc, g₂Inv_g₂, one_mul]

/-- `g₁⁻¹ f = q f g₁⁻¹` in `U_q(gl₂)` (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₁Inv_f :
    (gen .g₁Inv : Uqgl2 k q) * gen .f = (q : k) • (gen .f * gen .g₁Inv) := by
  calc (gen .g₁Inv : Uqgl2 k q) * gen .f = (q : k) • (gen .g₁Inv * (((q⁻¹ : kˣ) : k) • (gen .f *
        gen .g₁)) * gen .g₁Inv) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]
        simp only [mul_assoc, g₁_g₁Inv, mul_one]
    _ = _ := by rw [← g₁_f, ← mul_assoc, g₁Inv_g₁, one_mul]

/-- `g₁⁻¹` and `g₂⁻¹` commute (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem g₂Inv_g₁Inv :
    (gen .g₂Inv : Uqgl2 k q) * gen .g₁Inv = gen .g₁Inv * gen .g₂Inv := by
  calc (gen .g₂Inv : Uqgl2 k q) * gen .g₁Inv
        = gen .g₁Inv * (gen .g₁ * gen .g₂Inv) * gen .g₁Inv := by
        rw [← mul_assoc, g₁Inv_g₁, one_mul]
    _ = _ := by rw [← g₂Inv_g₁, mul_assoc, mul_assoc, g₁_g₁Inv, mul_one]

/-- A commutation `a b = s (b a)` inside a product (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem swap_assoc {a b : Uqgl2 k q} {s : k} (h : a * b = s • (b * a)) (x : Uqgl2 k q) :
    a * (b * x) = s • (b * (a * x)) := by
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]

/-- A commutation `a b = b a` inside a product (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem comm_assoc {a b : Uqgl2 k q} (h : a * b = b * a) (x : Uqgl2 k q) :
    a * (b * x) = b * (a * x) := by
  rw [← mul_assoc, h, mul_assoc]

/-- A cancellation `a b = 1` inside a product (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem cancel_assoc {a b : Uqgl2 k q} (h : a * b = 1) (x : Uqgl2 k q) :
    a * (b * x) = x := by
  rw [← mul_assoc, h, one_mul]

/-- `f e = e f - (g₁g₂⁻¹ - g₁⁻¹g₂)/(q - q⁻¹)` (obligation of `Uqgl2.antipode`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
private theorem f_mul_e : (gen .f : Uqgl2 k q) * gen .e = gen .e * gen .f -
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .g₁ * gen .g₂Inv - gen .g₁Inv * gen .g₂) := by
  rw [g₁Inv_g₂, ← e_f, sub_sub_cancel]

/-- See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable def antipode : Uqgl2 k q →ₐ[k] (Uqgl2 k q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g₁ => .op (gen .g₁Inv)
    | .g₁Inv => .op (gen .g₁)
    | .g₂ => .op (gen .g₂Inv)
    | .g₂Inv => .op (gen .g₂)
    | .e => .op ((-1 : k) • (gen .e * (gen .g₂ * gen .g₁Inv)))
    | .f => .op ((-1 : k) • (gen .g₁ * gen .g₂Inv * gen .f)), by
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective <;>
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply,
        MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one, MulOpposite.unop_smul,
        MulOpposite.unop_sub] <;>
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_one, one_mul,
        g₁_g₁Inv, g₁Inv_g₁, g₂_g₂Inv, g₂Inv_g₂, cancel_assoc g₁_g₁Inv, cancel_assoc g₁Inv_g₁,
        cancel_assoc g₂_g₂Inv, cancel_assoc g₂Inv_g₂, g₁_g₂.symm, g₁Inv_g₂.symm, g₂Inv_g₁,
        g₂Inv_g₁Inv, comm_assoc g₁_g₂.symm, comm_assoc g₁Inv_g₂.symm, comm_assoc g₂Inv_g₁,
        comm_assoc g₂Inv_g₁Inv, g₁_e, g₁Inv_e, g₂_e, g₂Inv_e, g₁_f, g₁Inv_f, g₂_f, g₂Inv_f,
        swap_assoc g₁_e, swap_assoc g₁Inv_e, swap_assoc g₂_e, swap_assoc g₂Inv_e,
        swap_assoc g₁_f, swap_assoc g₁Inv_f, swap_assoc g₂_f, swap_assoc g₂Inv_f]
    all_goals first
      | rfl
      | (rw [f_mul_e]; simp only [smul_sub, smul_smul, Units.val_inv_eq_inv_val]
         match_scalars <;> field_simp <;> ring)
      | (congr 1; simp only [Units.val_inv_eq_inv_val]; field_simp)⟩

/-- `U_q(gl₂)` is a bialgebra with coproduct `Uqgl2.comul` and counit `Uqgl2.counit`
(coassociativity and the counit laws checked on generators).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable instance : Bialgebra k (Uqgl2 k q) :=
  Bialgebra.ofAlgHom comul counit
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [comul, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.assoc_tmul,
          map_add, map_mul, TensorProduct.add_tmul, map_one, Algebra.TensorProduct.one_def,
          add_assoc, TensorProduct.tmul_add, Algebra.TensorProduct.tmul_mul_tmul])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [counit, comul, AlgHom.coe_comp, Function.comp_apply,
          RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.lid_symm_apply, map_add, map_mul, TensorProduct.zero_tmul,
          map_one, zero_add, mul_one])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [counit, comul, AlgHom.coe_comp, Function.comp_apply,
          RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.rid_symm_apply, map_add, map_mul, TensorProduct.tmul_zero,
          map_one, add_zero, mul_one])

end Uqgl2

/-- `Rep GL_q(2)`: finite-dimensional `U_q(gl₂)`-modules on which `g₁, g₂` act semisimply with
eigenvalues powers of `q`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
abbrev RepGLq2 : Type (u + 1) := WeightRep k q (Uqgl2 k q)
  {RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .g₁), RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .g₂)}

section RepGLq2Tensor

variable {k q}

/-- The generator `g₁` of `U_q(gl₂)` is grouplike (obligation of `RepGLq2.tensorObj` and
`RepGLq2.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
theorem Uqgl2.isGroupLikeElem_g₁ : IsGroupLikeElem k (Uqgl2.gen .g₁ : Uqgl2 k q) where
  counit_eq_one := by
    change Uqgl2.counit (Uqgl2.gen .g₁ : Uqgl2 k q) = 1
    simp only [Uqgl2.counit, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  comul_eq_tmul_self := by
    change Uqgl2.comul (Uqgl2.gen .g₁ : Uqgl2 k q) = _
    simp only [Uqgl2.comul, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The generator `g₂` of `U_q(gl₂)` is grouplike (obligation of `RepGLq2.tensorObj` and
`RepGLq2.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
theorem Uqgl2.isGroupLikeElem_g₂ : IsGroupLikeElem k (Uqgl2.gen .g₂ : Uqgl2 k q) where
  counit_eq_one := by
    change Uqgl2.counit (Uqgl2.gen .g₂ : Uqgl2 k q) = 1
    simp only [Uqgl2.counit, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  comul_eq_tmul_self := by
    change Uqgl2.comul (Uqgl2.gen .g₂ : Uqgl2 k q) = _
    simp only [Uqgl2.comul, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The distinguished elements `{g₁, g₂}` of `Rep GL_q(2)` are grouplike (obligation of
`RepGLq2.tensorObj` and `RepGLq2.tensorUnit`, the hypothesis of `WeightRep.tensorObj` and
`WeightRep.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
theorem Uqgl2.groupLike_S :
    ∀ s ∈ ({RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .g₁),
      RingQuot.mkAlgHom k _ (FreeAlgebra.ι k .g₂)} : Set (Uqgl2 k q)), IsGroupLikeElem k s := by
  rintro s (rfl | rfl)
  exacts [Uqgl2.isGroupLikeElem_g₁, Uqgl2.isGroupLikeElem_g₂]

/-- The tensor product `X ⊗ Y` of `Rep GL_q(2)`: `U_q(gl₂)` acts on `X ⊗ Y` through `Uqgl2.comul`
(`WeightRep.tensorObj`, `g₁` and `g₂` being grouplike).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable def RepGLq2.tensorObj (X Y : RepGLq2 k q) : RepGLq2 k q :=
  WeightRep.tensorObj Uqgl2.groupLike_S X Y

variable (k q) in
/-- The unit object of `Rep GL_q(2)`: `k`, on which `U_q(gl₂)` acts through the counit
`Uqgl2.counit` (`WeightRep.tensorUnit`).
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.1, unnumbered (p. 22).
Catalogue: rt-def-quantum-general-linear-group-gl-q. -/
noncomputable def RepGLq2.tensorUnit : RepGLq2 k q :=
  WeightRep.tensorUnit Uqgl2.groupLike_S

end RepGLq2Tensor

end QuantumGroup
