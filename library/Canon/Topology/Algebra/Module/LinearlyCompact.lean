import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.UniformSpace.Cauchy

open CategoryTheory TensorProduct Topology
universe u v w v₁ v₂ w₁ w₂
variable (k : Type u) [Field k]

class IsCompleteLinearTopology (V : Type v) [AddCommGroup V] [Module k V] [UniformSpace V]
    [IsUniformAddGroup V] : Prop extends IsLinearTopology k V, T2Space V, CompleteSpace V

structure TopVect where
  carrier : Type v
  [addCommGroup : AddCommGroup carrier] [module : Module k carrier]
  [uniformSpace : UniformSpace carrier] [isUniformAddGroup : IsUniformAddGroup carrier]
  [isCompleteLinearTopology : IsCompleteLinearTopology k carrier]

attribute [instance] TopVect.addCommGroup TopVect.module TopVect.uniformSpace
  TopVect.isUniformAddGroup TopVect.isCompleteLinearTopology

instance TopVect.instCategory : Category (TopVect.{u, v} k) where
  Hom V W := V.carrier →L[k] W.carrier
  id V := ContinuousLinearMap.id k V.carrier
  comp f g := g.comp f

instance TopVect.instConcreteCategory :
    ConcreteCategory (TopVect.{u, v} k) fun V W => V.carrier →L[k] W.carrier where
  hom f := f
  ofHom f := f

instance TopVect.instHasForget₂ModuleCat : HasForget₂ (TopVect.{u, v} k) (ModuleCat.{v} k) where
  forget₂ :=
    { obj V := ModuleCat.of k V.carrier
      map f := ModuleCat.ofHom (ConcreteCategory.hom f).toLinearMap }

@[instance_reducible] def Submodule.linearTopologyOf {M : Type v} [AddCommGroup M] [Module k M]
    (P : Submodule k M → Prop) : TopologicalSpace M :=
  .generateFrom {S | ∃ L, P L ∧ ∃ m : M, S = {x | x - m ∈ L}}

section DefinitionObligations

theorem Submodule.isTopologicalAddGroup_linearTopologyOf {M : Type w} [AddCommGroup M]
    [Module k M] (P : Submodule k M → Prop) :
    @IsTopologicalAddGroup M (Submodule.linearTopologyOf k P) _ := by
  let _ := Submodule.linearTopologyOf k P
  have hb : ∀ L, P L → ∀ m : M, IsOpen {x | x - m ∈ L} := fun L hL m =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, hL, m, rfl⟩
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨L, hL, m, rfl⟩
    refine isOpen_iff_forall_mem_open.2 fun p hp => ⟨{x | x - p.1 ∈ L} ×ˢ {y | y - p.2 ∈ L},
      fun q hq => ?_, (hb L hL _).prod (hb L hL _), by simp only [Set.mem_prod,
        Set.mem_ofPred_eq, sub_self, L.zero_mem, and_self]⟩
    have := L.add_mem (L.add_mem hq.1 hq.2) hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at this ⊢
    convert this using 1
    abel
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨L, hL, m, rfl⟩
    convert hb L hL (-m) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> convert L.neg_mem h using 1 <;> abel

private theorem Submodule.isLinearTopology_linearTopologyOf {M : Type w} [AddCommGroup M]
    [Module k M] (P : Submodule k M → Prop) :
    letI := Submodule.linearTopologyOf k P
    IsLinearTopology k M := by
  let _ := Submodule.linearTopologyOf k P
  have key : ∀ u : Set M, IsOpen u → ∀ a ∈ u,
      ∃ N : Submodule k M, IsOpen (N : Set M) ∧ ∀ x, x - a ∈ N → x ∈ u := by
    intro u hu
    induction hu with
    | basic s hs =>
      obtain ⟨L, hL, m, rfl⟩ := hs
      intro a ha
      refine ⟨L, TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, hL, 0, by
        simp only [sub_zero]; rfl⟩, fun x hx => ?_⟩
      have := L.add_mem hx ha
      rwa [sub_add_sub_cancel] at this
    | univ =>
      exact fun a _ => ⟨⊤, by simp only [Submodule.top_coe, isOpen_univ], fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      rintro a ⟨has, hat⟩
      obtain ⟨N₁, h₁, hs₁⟩ := ihs a has
      obtain ⟨N₂, h₂, hs₂⟩ := iht a hat
      exact ⟨N₁ ⊓ N₂, h₁.inter h₂, fun x hx => ⟨hs₁ x hx.1, hs₂ x hx.2⟩⟩
    | sUnion S _ ih =>
      rintro a ⟨s, hs, has⟩
      obtain ⟨N, hN, hsub⟩ := ih s hs a has
      exact ⟨N, hN, fun x hx => ⟨s, hs, hsub x hx⟩⟩
  refine ⟨Filter.HasBasis.mk fun t =>
    ⟨fun ht => ?_, fun ⟨N, hN, hsub⟩ => Filter.mem_of_superset hN hsub⟩⟩
  obtain ⟨u, hut, hu, h0⟩ := mem_nhds_iff.1 ht
  obtain ⟨N, hN, hsub⟩ := key u hu 0 h0
  exact ⟨N, hN.mem_nhds N.zero_mem, fun x hx => hut (hsub x (by rwa [sub_zero]))⟩

theorem IsLinearTopology.continuousConstSMul_of_field {M : Type w} [AddCommGroup M] [Module k M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [IsLinearTopology k M] :
    ContinuousConstSMul k M := by
  refine ⟨fun c => ?_⟩
  refine continuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom M c) ?_
  rw [ContinuousAt, map_zero]
  exact (IsLinearTopology.tendsto_smul_zero k (fun _ : M => c) id Filter.tendsto_id).congr
    fun _ => rfl

private theorem UniformSpace.Completion.isLinearTopology_of_field {M : Type w} [AddCommGroup M]
    [Module k M] [UniformSpace M] [IsUniformAddGroup M] [UniformContinuousConstSMul k M]
    [IsLinearTopology k M] : IsLinearTopology k (UniformSpace.Completion M) := by
  let ι : M →ₗ[k] UniformSpace.Completion M :=
    { UniformSpace.Completion.toCompl with
      map_smul' := fun c x => UniformSpace.Completion.coe_smul c x }
  have hd := UniformSpace.Completion.isDenseInducing_coe (α := M)
  refine IsLinearTopology.mk_of_hasBasis' k (S := Submodule k (UniformSpace.Completion M))
    (ι := Submodule k M) (p := fun N => IsOpen (N : Set M))
    (s := fun N => (N.map ι).topologicalClosure) ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
    fun s r m hm => s.smul_mem r hm
  · obtain ⟨s, ⟨hs, hsc⟩, hst⟩ := (closed_nhds_basis (0 : UniformSpace.Completion M)).mem_iff.1 ht
    have hpre : ((↑) : M → UniformSpace.Completion M) ⁻¹' s ∈ 𝓝 (0 : M) :=
      (UniformSpace.Completion.continuous_coe M).continuousAt.preimage_mem_nhds
        (by rwa [UniformSpace.Completion.coe_zero])
    obtain ⟨N, hN, hNs⟩ := (IsLinearTopology.hasBasis_open_submodule k).mem_iff.1 hpre
    refine ⟨N, hN, ?_⟩
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe]
    exact (closure_minimal (Set.image_subset_iff.2 hNs) hsc).trans hst
  · rintro ⟨N, hN, hNt⟩
    refine Filter.mem_of_superset ?_ hNt
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe]
    have := hd.closure_image_mem_nhds (hN.mem_nhds N.zero_mem)
    rwa [UniformSpace.Completion.coe_zero] at this

end DefinitionObligations

noncomputable def TopVect.completion (M : Type w) [AddCommGroup M] [Module k M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [IsLinearTopology k M] : TopVect.{u, w} k :=
  letI := IsTopologicalAddGroup.rightUniformSpace M
  haveI := isUniformAddGroup_of_addCommGroup (G := M)
  haveI := IsLinearTopology.continuousConstSMul_of_field k (M := M)
  haveI : UniformContinuousConstSMul k M := ⟨fun c =>
    uniformContinuous_addMonoidHom_of_continuous (f := DistribSMul.toAddMonoidHom M c)
      (continuous_const_smul c)⟩
  haveI := UniformSpace.Completion.isLinearTopology_of_field k (M := M)
  { carrier := UniformSpace.Completion M
    isCompleteLinearTopology := {} }

section Dual
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]

def Module.topDual : Submodule k (Module.Dual k V) where
  carrier := {f | IsOpen (LinearMap.ker f : Set V)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, LinearMap.ker_zero, Submodule.top_coe, isOpen_univ]
  add_mem' {f g} hf hg := Submodule.isOpen_mono (U := LinearMap.ker f ⊓ LinearMap.ker g)
    (fun v hv => by
      simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
      simp only [LinearMap.mem_ker, LinearMap.add_apply, hv.1, hv.2, add_zero])
    (by simp only [Submodule.coe_inf]; exact hf.inter hg)
  smul_mem' c f hf := Submodule.isOpen_mono (fun v hv => by
      simp only [LinearMap.mem_ker] at hv
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, hv, smul_zero]) hf

instance Module.topDual.instTopologicalSpace : TopologicalSpace (Module.topDual k V) :=
  Submodule.linearTopologyOf k fun L => ∀ U : Submodule k V, IsOpen (U : Set V) →
    ∃ S : Finset V, ∀ f : Module.topDual k V, U ≤ LinearMap.ker f.1 → (∀ s ∈ S, f.1 s = 0) → f ∈ L

instance Module.topDual.instIsTopologicalAddGroup : IsTopologicalAddGroup (Module.topDual k V) :=
  Submodule.isTopologicalAddGroup_linearTopologyOf k _

instance Module.topDual.instIsLinearTopology : IsLinearTopology k (Module.topDual k V) :=
  Submodule.isLinearTopology_linearTopologyOf k _

noncomputable def Module.completedTopDual : TopVect.{u, max u v} k :=
  TopVect.completion k (Module.topDual k V)

end Dual

section Tensor
variable {k} (V₁ : Type v₁) (V₂ : Type v₂) [AddCommGroup V₁] [Module k V₁] [TopologicalSpace V₁]
  [IsTopologicalAddGroup V₁] [AddCommGroup V₂] [Module k V₂] [TopologicalSpace V₂]
  [IsTopologicalAddGroup V₂]

@[instance_reducible] def TensorProduct.shriekTopology : TopologicalSpace (V₁ ⊗[k] V₂) :=
  Submodule.linearTopologyOf k fun L => ∃ (U₁ : Submodule k V₁) (U₂ : Submodule k V₂),
    IsOpen (U₁ : Set V₁) ∧ IsOpen (U₂ : Set V₂) ∧ ∀ x y, (x ∈ U₁ ∨ y ∈ U₂) → x ⊗ₜ[k] y ∈ L

@[instance_reducible] def TensorProduct.arrowTopology : TopologicalSpace (V₁ ⊗[k] V₂) :=
  Submodule.linearTopologyOf k fun L =>
    (∃ U₂ : Submodule k V₂, IsOpen (U₂ : Set V₂) ∧ ∀ x, ∀ y ∈ U₂, x ⊗ₜ[k] y ∈ L) ∧
    ∀ y, ∃ U₁ : Submodule k V₁, IsOpen (U₁ : Set V₁) ∧ ∀ x ∈ U₁, x ⊗ₜ[k] y ∈ L

@[instance_reducible] def TensorProduct.starTopology : TopologicalSpace (V₁ ⊗[k] V₂) :=
  Submodule.linearTopologyOf k fun L =>
    (∃ (U₁ : Submodule k V₁) (U₂ : Submodule k V₂), IsOpen (U₁ : Set V₁) ∧ IsOpen (U₂ : Set V₂) ∧
      ∀ x ∈ U₁, ∀ y ∈ U₂, x ⊗ₜ[k] y ∈ L) ∧
    (∀ x, ∃ U₂ : Submodule k V₂, IsOpen (U₂ : Set V₂) ∧ ∀ y ∈ U₂, x ⊗ₜ[k] y ∈ L) ∧
    ∀ y, ∃ U₁ : Submodule k V₁, IsOpen (U₁ : Set V₁) ∧ ∀ x ∈ U₁, x ⊗ₜ[k] y ∈ L

variable (k) in
noncomputable def TensorProduct.completedShriek : TopVect.{u, max v₁ v₂} k :=
  letI := TensorProduct.shriekTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  haveI : IsLinearTopology k (V₁ ⊗[k] V₂) := Submodule.isLinearTopology_linearTopologyOf k _
  TopVect.completion k (V₁ ⊗[k] V₂)

variable (k) in
noncomputable def TensorProduct.completedArrow : TopVect.{u, max v₁ v₂} k :=
  letI := TensorProduct.arrowTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  haveI : IsLinearTopology k (V₁ ⊗[k] V₂) := Submodule.isLinearTopology_linearTopologyOf k _
  TopVect.completion k (V₁ ⊗[k] V₂)

variable (k) in
noncomputable def TensorProduct.completedStar : TopVect.{u, max v₁ v₂} k :=
  letI := TensorProduct.starTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  haveI : IsLinearTopology k (V₁ ⊗[k] V₂) := Submodule.isLinearTopology_linearTopologyOf k _
  TopVect.completion k (V₁ ⊗[k] V₂)

end Tensor

class IsTopologicalAssocAlgebra (A : Type v) [Ring A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] : Prop extends IsCompleteLinearTopology k A where
  isLinearTopology_left : IsLinearTopology A A
  continuous_mul_right (a : A) : Continuous (· * a)

structure DiscreteAction (V : Type v) (W₁ : Type w₁) (W₂ : Type w₂) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂]
    [Module k W₂] where
  toLinearMap : V →ₗ[k] W₁ →ₗ[k] W₂
  isOpen_ker (w : W₁) : IsOpen (LinearMap.ker (toLinearMap.flip w) : Set V)

abbrev DiscreteModuleCat (A : Type v) [Ring A] [TopologicalSpace A] [IsTopologicalRing A] :=
  ObjectProperty.FullSubcategory fun X : ModuleCat.{w} A => ∀ x : X, IsOpen {a : A | a • x = 0}

structure DiscreteActionCat (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] where
  carrier : ModuleCat.{w} k
  action : DiscreteAction k V carrier carrier

structure DiscreteActionCat.Hom {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (X Y : DiscreteActionCat.{u, v, w} k V) where
  hom : X.carrier →ₗ[k] Y.carrier
  comm (v : V) (x : X.carrier) : hom (X.action.toLinearMap v x) = Y.action.toLinearMap v (hom x)

instance DiscreteActionCat.instCategory (V : Type v) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] :
    Category (DiscreteActionCat.{u, v, w} k V) where
  Hom := DiscreteActionCat.Hom k
  id X := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun v x => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The topology on the endomorphisms of a functor `F` whose values have an underlying set, such as
a forgetful functor to vector spaces: that of pointwise convergence on vectors. It is the coarsest
one for which `η ↦ η(x)` is continuous for every `X` and every `x ∈ F(X)`, the set `F(X)` being
discrete: two endomorphisms are near each other when they agree on a given finite set of vectors.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
proof of Corollary 22.7.1 (p. 143). -/
@[instance_reducible] def CategoryTheory.Functor.endTopology {C : Type u} [Category.{v₁} C]
    {D : Type w} [Category.{v₂} D] {FD : D → D → Type w₁} {CD : D → Type w₂}
    [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD] (F : C ⥤ D) :
    TopologicalSpace (End F) :=
  .induced (fun η (p : Σ X, ToType (F.obj X)) => η.app p.1 p.2)
    (@Pi.topologicalSpace _ _ fun _ => ⊥)

open Limits Triangulated in
structure CategoryTheory.Triangulated.TStructure.FiberFunctor {C : Type u} [Category.{v₁} C]
    [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] [SymmetricCategory C] {D : Type w} [Category.{v₂} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [MonoidalCategory D] [SymmetricCategory D] (tC : TStructure C) (tD : TStructure D) where
  functor : C ⥤ D
  [commShift : functor.CommShift ℤ] [isTriangulated : functor.IsTriangulated]
  [braided : functor.Braided] [reflectsIsomorphisms : functor.ReflectsIsomorphisms]
  le_zero (X : C) : tC.le 0 X → tD.le 0 (functor.obj X)
  ge_zero (X : C) : tC.ge 0 X → tD.ge 0 (functor.obj X)
