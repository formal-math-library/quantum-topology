/-
The tensor product of representations of a connected reductive group.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.Hopf.Representation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The symmetric monoidal category `Rep(G)`

On the tensor product of two objects of `Rep(G)` the enveloping algebra `U(𝔤)` acts through its
coproduct; with the trivial module as unit and the exchange of the factors as braiding, `Rep(G)`
is a symmetric monoidal category.

## Main definitions

* `QuantumGroup.ClassicalRep.monoidalCategory`: the monoidal structure.
* `QuantumGroup.ClassicalRep.symmetricCategory`: the symmetry.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

open ReductiveDatum ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

namespace ClassicalRep

variable {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

/-- The forgetful functor from `Rep(G)` to vector spaces. -/
def forget : ClassicalRep G k ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k V.V
  map f := ModuleCat.ofHom f.1

instance : (forget (G := G) (k := k)).Faithful where
  map_injective h := hom_ext (ModuleCat.hom_ext_iff.mp h)

variable (G k) in
/-- The trivial object `k`, on which `U(𝔤)` acts through its counit. -/
def trivial : ClassicalRep G k where
  V := k
  ρ := Hopf.trivialRep k (G.envelopingAlgebra k)
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstanceAs (Module.Finite k (⊤ : Submodule k k)),
    fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := top_le_iff.1 (le_iSup_of_le 0 fun v _ =>
    mem_weightSpace.2 fun μ => by
      rw [Hopf.trivialRep_apply, counit_ι, zero_mul, map_zero, Int.cast_zero, zero_smul])

/-- An element of the Lie algebra acts on a tensor product by the Leibniz rule. -/
theorem tensorRep_ι (V W : ClassicalRep G k) (x : G.lieAlgebra k) (v : V.V) (w : W.V) :
    Hopf.tensorRep V.ρ W.ρ (ι G k x) (v ⊗ₜ[k] w) =
      V.ρ (ι G k x) v ⊗ₜ[k] w + v ⊗ₜ[k] W.ρ (ι G k x) w := by
  rw [Hopf.tensorRep_of_comul_eq (g := 1) V.ρ W.ρ (comul_ι G k x), map_one, LinearMap.add_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul, Module.End.one_apply, LinearMap.id_apply]

/-- A tensor product of two objects is locally finite-dimensional. -/
theorem exists_finite_tensor (V W : ClassicalRep G k) (t : V.V ⊗[k] W.V) :
    ∃ N : Submodule k (V.V ⊗[k] W.V),
      t ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, Hopf.tensorRep V.ρ W.ρ a w ∈ N := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.zero_mem _, inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot k).1 hw, map_zero]; exact Submodule.zero_mem _⟩
  | tmul v w =>
    obtain ⟨N, hvN, hN, hNρ⟩ := V.locallyFinite v
    obtain ⟨M, hwM, hM, hMρ⟩ := W.locallyFinite w
    refine ⟨LinearMap.range (TensorProduct.map N.subtype M.subtype),
      ⟨(⟨v, hvN⟩ : N) ⊗ₜ[k] (⟨w, hwM⟩ : M), rfl⟩,
      Module.Finite.range _, fun a u hu => ?_⟩
    obtain ⟨u, rfl⟩ := hu
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | tmul n m =>
      rw [TensorProduct.map_tmul, Hopf.tensorRep_eq_sum, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ =>
        ⟨⟨_, hNρ _ n n.2⟩ ⊗ₜ[k] ⟨_, hMρ _ m m.2⟩, rfl⟩
    | add s s' hs hs' => rw [map_add, map_add]; exact Submodule.add_mem _ hs hs'
  | add s t hs ht =>
    obtain ⟨N, hsN, hN, hNρ⟩ := hs
    obtain ⟨M, htM, hM, hMρ⟩ := ht
    refine ⟨N ⊔ M, Submodule.add_mem _ (Submodule.mem_sup_left hsN)
      (Submodule.mem_sup_right htM), Submodule.finite_sup N M, fun a u hu => ?_⟩
    obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hNρ a n hn))
      (Submodule.mem_sup_right (hMρ a m hm))

/-- The weight spaces of a tensor product span it. -/
theorem iSup_weightSpace_tensor (V W : ClassicalRep G k) :
    ⨆ z, weightSpace G k (Hopf.tensorRep V.ρ W.ρ) z = ⊤ := by
  have hin : ∀ (x : Λ) (v : V.V), v ∈ V.weight x → ∀ w : W.V,
      v ⊗ₜ[k] w ∈ ⨆ z, weightSpace G k (Hopf.tensorRep V.ρ W.ρ) z := by
    intro x v hv w
    have hw : w ∈ ⨆ y, W.weight y := W.iSup_weightSpace ▸ Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem y w hw =>
      refine Submodule.mem_iSup_of_mem (x + y) (mem_weightSpace.2 fun μ => ?_)
      rw [tensorRep_ι, mem_weightSpace.1 hv μ, mem_weightSpace.1 hw μ, map_add, Int.cast_add,
        add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h h'
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul v w =>
    have hv : v ∈ ⨆ x, V.weight x := V.iSup_weightSpace ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv => exact hin x v hv w
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add v v' _ _ h h' => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h h'
  | add s t hs ht => exact Submodule.add_mem _ hs ht

/-- The tensor product, with `U(𝔤)` acting through the coproduct. -/
def tensorObj (V W : ClassicalRep G k) : ClassicalRep G k where
  V := V.V ⊗[k] W.V
  ρ := Hopf.tensorRep V.ρ W.ρ
  locallyFinite := exists_finite_tensor V W
  iSup_weightSpace := iSup_weightSpace_tensor V W

/-- The isomorphism of objects of `Rep(G)` given by an equivariant linear equivalence. -/
def isoOfLinearEquiv {X Y : ClassicalRep G k} (e : X.V ≃ₗ[k] Y.V)
    (he : Hopf.IsRepHom X.ρ Y.ρ e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, he.symm⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- The tensor product, unit and constraints of `Rep(G)`, those of vector spaces. -/
@[instance_reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct (ClassicalRep G k) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := ⟨TensorProduct.map LinearMap.id f.1, (Hopf.IsRepHom.id X.ρ).tensor f.2⟩
  whiskerRight f Y := ⟨TensorProduct.map f.1 LinearMap.id, f.2.tensor (Hopf.IsRepHom.id Y.ρ)⟩
  tensorHom f g := ⟨TensorProduct.map f.1 g.1, f.2.tensor g.2⟩
  tensorUnit := trivial G k
  associator X Y Z := isoOfLinearEquiv (TensorProduct.assoc k X.V Y.V Z.V)
    (Hopf.isRepHom_assoc X.ρ Y.ρ Z.ρ)
  leftUnitor X := isoOfLinearEquiv (TensorProduct.lid k X.V) (Hopf.isRepHom_lid X.ρ)
  rightUnitor X := isoOfLinearEquiv (TensorProduct.rid k X.V) (Hopf.isRepHom_rid X.ρ)

/-- `Rep(G)` is a monoidal category, by the tensor product of vector spaces on which `U(𝔤)`
acts through its coproduct, the unit being the trivial module `k` and the constraints those of
vector spaces.

See more: standard textbooks
Convention: the tensor product of representations of the Lie algebra, on the category `Rep(G)` of `QuantumGroup.ClassicalRep`. -/
instance monoidalCategory : MonoidalCategory (ClassicalRep G k) :=
  letI := monoidalCategoryStruct (G := G) (k := k)
  Monoidal.induced forget
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by simp; rfl
      whiskerRight_eq := fun _ _ => by simp; rfl
      tensorHom_eq := fun _ _ => by simp; rfl
      associator_eq := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- The exchange of the two factors commutes with `U(𝔤)`, because the coproduct is
cocommutative on `𝔤`, which generates. -/
theorem isRepHom_comm (X Y : ClassicalRep G k) :
    Hopf.IsRepHom (Hopf.tensorRep X.ρ Y.ρ) (Hopf.tensorRep Y.ρ X.ρ)
      (TensorProduct.comm k X.V Y.V).toLinearMap := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_range_ιLinear G k) fun a ha => ?_
  obtain ⟨x, rfl⟩ := ha
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ιLinear_apply, tensorRep_ι]
  simp only [LinearEquiv.coe_coe, map_add, TensorProduct.comm_tmul]
  rw [tensorRep_ι, add_comm]

/-- `Rep(G)` is symmetric monoidal: the braiding exchanges the tensor factors.

See more: standard textbooks
Convention: the symmetry of the representations of a cocommutative Hopf algebra, on `QuantumGroup.ClassicalRep`. -/
instance symmetricCategory : SymmetricCategory (ClassicalRep G k) where
  braiding X Y := isoOfLinearEquiv (TensorProduct.comm k X.V Y.V) (isRepHom_comm X Y)
  braiding_naturality_right _ _ _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  braiding_naturality_left _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  hexagon_forward _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  hexagon_reverse _ _ _ :=
    hom_ext (TensorProduct.ext (LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl))
  symmetry _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

end ClassicalRep

end QuantumGroup

end
