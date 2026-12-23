/-
The tensor product of the category `Rep_q(G)` of a connected reductive group.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tensor product of `Rep_q(G)`

The quantum group `U_q(𝔤)` over `ℚ(X)` is a Hopf algebra, with coproduct

`Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,

and the coproduct of an element of Lusztig's integral form over `ℤ[X, X⁻¹]` is a sum of tensors
of elements of the integral form, in one way only, since the integral form is a free module.
Through it the integral form, with scalars extended to a commutative ring `k` along `X ↦ q`,
acts on the tensor product of two of its modules.  This makes the tensor product of two objects
of `Rep_q(G)` an object of `Rep_q(G)`, and `Rep_q(G)` a monoidal category with the trivial object
as unit; the objects that are free of finite rank form a monoidal subcategory.

## Main definitions

* `QuantumGroup.LusztigRep.trivial G k q`: the trivial object, the module `k` in degree `0` on
  which the quantum group acts through its counit.
* `QuantumGroup.LusztigRep.tensorObj V W`: the tensor product of two objects.
* `QuantumGroup.LusztigRep.monoidalCategory`: the monoidal category `Rep_q(G)`; it is monoidal
  preadditive and monoidal linear over `k`, and so is its full subcategory
  `QuantumGroup.FreeLusztigRep G k q` of the objects that are free of finite rank.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace LusztigRep

variable (G k q) in
/-- The trivial object of `Rep_q(G)`: the module `k`, all of it in degree `0`, on which the
quantum group acts through its counit: `K_μ` acts as the identity, the divided powers `E_i^(r)`
and `F_i^(r)` with `r ≠ 0` act by zero, and the binomial element `[K_i; c choose t]` multiplies
by the Gaussian binomial coefficient `[c choose t]` at `q ^ d i`.  It is the unit of the tensor
product. -/
def trivial : LusztigRep G k q where
  V := k
  ρ := RestrictedUq.trivialRep G.latticeDatum k q
  weight := singleDegree k k 0
  iSupIndep_weight := iSupIndep_singleDegree k k 0
  iSup_weight := iSup_singleDegree k k 0
  K_apply := fun μ x v hv => by
    rw [RestrictedUq.trivialRep_K, Module.End.one_apply]
    by_cases hx : x = 0
    · rw [hx, map_zero, zpow_zero, Units.val_one, one_smul]
    · rw [eq_zero_of_mem_singleDegree k k hx hv, smul_zero]
  kBinomial_apply := fun i c t x v hv => by
    rw [RestrictedUq.trivialRep_kBinomial, LinearMap.smul_apply, Module.End.one_apply]
    by_cases hx : x = 0
    · rw [hx, map_zero, zero_add]
    · rw [eq_zero_of_mem_singleDegree k k hx hv, smul_zero, smul_zero]
  E_mem := fun i r x v hv => by
    rw [RestrictedUq.trivialRep_E]
    split_ifs with h
    · rw [h, zero_smul, add_zero]
      exact hv
    · exact zero_mem _
  F_mem := fun i r x v hv => by
    rw [RestrictedUq.trivialRep_F]
    split_ifs with h
    · rw [h, zero_smul, sub_zero]
      exact hv
    · exact zero_mem _
  finite_E := fun i v => (Set.finite_singleton 0).subset fun r hr => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hr (by rw [RestrictedUq.trivialRep_E, if_neg h, LinearMap.zero_apply])
  finite_F := fun i v => (Set.finite_singleton 0).subset fun r hr => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hr (by rw [RestrictedUq.trivialRep_F, if_neg h, LinearMap.zero_apply])

/-- The **tensor product** `V ⊗ W` of two objects of `Rep_q(G)`: the tensor product of the two
modules over `k`, on which the quantum group acts through its coproduct

`Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,

so that `K_μ` acts as `K_μ ⊗ K_μ` and the divided powers act as

`∑ s, q_i^(-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)` and
`∑ s, q_i^(s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`, with `q_i = q ^ d i`;

the piece of degree `x` is spanned by the tensors `v ⊗ w` with `v` of degree `a`, `w` of degree
`b` and `a + b = x`.  In general an element `u` of the integral form acts as
`∑ ρ_V (u₁) ⊗ ρ_W (u₂)`, where `∑ u₁ ⊗ u₂` is the coproduct of `u` in the quantum group over
`ℚ(X)`, which lies in the tensor square of the integral form over `ℤ[X, X⁻¹]`.

See more: egno-tensor-categories p.109
Convention: the tensor product of modules over a bialgebra, `ρ_(V ⊗ W) (a) = (ρ_V ⊗ ρ_W) (Δ a)`, for the coproduct of Theorem 5.7.2 of the cited book, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, restricted to the integral form and extended to `k`; `K_i = K_(d_i α_i^∨)`; the degrees add. -/
def tensorObj (V W : LusztigRep G k q) : LusztigRep G k q where
  V := V.V ⊗[k] W.V
  ρ := RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ
  weight := Submodule.tensorGrading V.weight W.weight
  iSupIndep_weight := by
    classical
    exact Submodule.iSupIndep_tensorGrading
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top V.iSupIndep_weight
        V.iSup_weight)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top W.iSupIndep_weight
        W.iSup_weight)
  iSup_weight := Submodule.iSup_tensorGrading V.iSup_weight W.iSup_weight
  K_apply := fun μ _ _ ht => tensorRep_K_apply V W μ ht
  kBinomial_apply := fun i c t _ _ hu => tensorRep_kBinomial_apply V W i c t hu
  E_mem := fun i r _ _ ht => tensorRep_E_mem V W i r ht
  F_mem := fun i r _ _ ht => tensorRep_F_mem V W i r ht
  finite_E := finite_tensorRep_E V W
  finite_F := finite_tensorRep_F V W

/-- The isomorphism of objects of `Rep_q(G)` given by a linear equivalence that commutes with
the action of the quantum group and preserves the degree in both directions. -/
def isoOfLinearEquiv {X Y : LusztigRep G k q} (e : X.V ≃ₗ[k] Y.V)
    (he : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap)
    (hw : ∀ x, ∀ v ∈ X.weight x, e v ∈ Y.weight x)
    (hw' : ∀ x, ∀ w ∈ Y.weight x, e.symm w ∈ X.weight x) : X ≅ Y where
  hom := ⟨e.toLinearMap, he, hw⟩
  inv := ⟨e.symm.toLinearMap,
    fun a => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (he a) (e.symm v)).symm), hw'⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- The tensor product of two linear maps that commute with the action of the quantum group
commutes with its action on the tensor products. -/
theorem isRepHom_map_tensorObj {X X' Y Y' : LusztigRep G k q} {f : X.V →ₗ[k] X'.V}
    {g : Y.V →ₗ[k] Y'.V} (hf : Hopf.IsRepHom X.ρ X'.ρ f) (hg : Hopf.IsRepHom Y.ρ Y'.ρ g) :
    Hopf.IsRepHom (tensorObj X Y).ρ (tensorObj X' Y').ρ (TensorProduct.map f g) :=
  RestrictedUq.isRepHom_map_tensorRep G.isFiniteType hf hg

/-- The associativity isomorphism of the tensor product of modules commutes with the action of
the quantum group on `(X ⊗ Y) ⊗ Z` and on `X ⊗ (Y ⊗ Z)`: the coproduct is coassociative. -/
theorem isRepHom_assoc_tensorObj (X Y Z : LusztigRep G k q) :
    Hopf.IsRepHom (tensorObj (tensorObj X Y) Z).ρ (tensorObj X (tensorObj Y Z)).ρ
      (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap :=
  RestrictedUq.isRepHom_assoc_tensorRep G.isFiniteType X.ρ Y.ρ Z.ρ

/-- The isomorphism `c ⊗ v ↦ c • v` commutes with the action of the quantum group on the tensor
product of the trivial object with `X` and on `X`: the counit is a left unit of the coproduct. -/
theorem isRepHom_lid_tensorObj (X : LusztigRep G k q) :
    Hopf.IsRepHom (tensorObj (trivial G k q) X).ρ X.ρ (TensorProduct.lid k X.V).toLinearMap :=
  RestrictedUq.isRepHom_lid_tensorRep G.isFiniteType X.ρ

/-- The isomorphism `v ⊗ c ↦ c • v` commutes with the action of the quantum group on the tensor
product of `X` with the trivial object and on `X`: the counit is a right unit of the
coproduct. -/
theorem isRepHom_rid_tensorObj (X : LusztigRep G k q) :
    Hopf.IsRepHom (tensorObj X (trivial G k q)).ρ X.ρ (TensorProduct.rid k X.V).toLinearMap :=
  RestrictedUq.isRepHom_rid_tensorRep G.isFiniteType X.ρ

/-- The tensor product, the tensor product of morphisms, the unit and the associativity and unit
isomorphisms of `Rep_q(G)`: the tensor product of objects is `LusztigRep.tensorObj`, the unit is
`LusztigRep.trivial`, and the morphisms are those of the tensor product of modules. -/
@[instance_reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct (LusztigRep G k q) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := ⟨TensorProduct.map LinearMap.id f.1,
    isRepHom_map_tensorObj (Hopf.IsRepHom.id X.ρ) f.2.1,
    fun _ _ ht => Submodule.map_mem_tensorGrading (fun _ _ hv => hv) f.2.2 ht⟩
  whiskerRight f Y := ⟨TensorProduct.map f.1 LinearMap.id,
    isRepHom_map_tensorObj f.2.1 (Hopf.IsRepHom.id Y.ρ),
    fun _ _ ht => Submodule.map_mem_tensorGrading f.2.2 (fun _ _ hw => hw) ht⟩
  tensorHom f g := ⟨TensorProduct.map f.1 g.1, isRepHom_map_tensorObj f.2.1 g.2.1,
    fun _ _ ht => Submodule.map_mem_tensorGrading f.2.2 g.2.2 ht⟩
  tensorUnit := trivial G k q
  associator X Y Z :=
    isoOfLinearEquiv (TensorProduct.assoc k X.V Y.V Z.V) (isRepHom_assoc_tensorObj X Y Z)
      (fun _ _ ht => Submodule.assoc_mem_tensorGrading ht)
      (fun _ _ ht => Submodule.assoc_symm_mem_tensorGrading ht)
  leftUnitor X :=
    isoOfLinearEquiv (TensorProduct.lid k X.V) (isRepHom_lid_tensorObj X)
      (fun _ _ ht => Submodule.lid_mem_of_mem_tensorGrading
        (fun _ ha => singleDegree_of_ne k k ha) ht)
      (fun _ _ hv => Submodule.lid_symm_mem_tensorGrading (singleDegree_self k k 0) hv)
  rightUnitor X :=
    isoOfLinearEquiv (TensorProduct.rid k X.V) (isRepHom_rid_tensorObj X)
      (fun _ _ ht => Submodule.rid_mem_of_mem_tensorGrading
        (fun _ ha => singleDegree_of_ne k k ha) ht)
      (fun _ _ hv => Submodule.rid_symm_mem_tensorGrading (singleDegree_self k k 0) hv)

instance : (forget (G := G) (k := k) (q := q)).Faithful where
  map_injective h := hom_ext (ModuleCat.hom_ext_iff.mp h)

/-- The **monoidal category** `Rep_q(G)`: the category of modules over a bialgebra with its
tensor product, for Lusztig's integral form of the quantum group with scalars extended to `k`.

* The tensor product of two objects is `QuantumGroup.LusztigRep.tensorObj`: the tensor product
  of the two modules over `k`, on which the quantum group acts through its coproduct.
* The tensor product of two morphisms is the tensor product of the two linear maps.
* The unit object is the module `k`, all of it in degree `0`, on which the quantum group acts
  through its counit: `K_μ` acts as the identity and the divided powers `E_i^(r)`, `F_i^(r)`
  with `r ≠ 0` act by zero.
* The associativity and unit isomorphisms are those of the tensor product of modules over `k`:
  `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`, `c ⊗ v ↦ c • v` and `v ⊗ c ↦ c • v`.

See more: egno-tensor-categories p.109
Convention: the monoidal category of the modules over a bialgebra, for the objects of `Rep_q(G)`: the modules, graded by the weight lattice, over the integral form of the quantum group with the coproduct of Theorem 5.7.2 of the cited book; the unit object lies in degree `0`; the degrees of a tensor product add. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory (LusztigRep G k q) :=
  letI := monoidalCategoryStruct (G := G) (k := k) (q := q)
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

instance instMonoidalCategory : MonoidalCategory (LusztigRep G k q) :=
  monoidalCategory

/-- The module of a tensor product of two objects is the tensor product of their modules, and
the linear map of a tensor product of two morphisms is the tensor product of their linear
maps. -/
theorem tensorHom_val {X Y X' Y' : LusztigRep G k q} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).1 = TensorProduct.map f.1 g.1 :=
  rfl

/-- The quantum group acts on a tensor product of two objects through the tensor product of
their actions. -/
theorem tensor_ρ (X Y : LusztigRep G k q) :
    (X ⊗ Y).ρ = RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ :=
  rfl

/-- The piece of degree `x` of a tensor product of two objects is spanned by the tensors of a
vector of degree `a` and a vector of degree `b` with `a + b = x`. -/
theorem tensor_weight (X Y : LusztigRep G k q) :
    (X ⊗ Y).weight = Submodule.tensorGrading X.weight Y.weight :=
  rfl

/-- The linear map of the associativity isomorphism is that of the tensor product of modules. -/
theorem associator_hom_val (X Y Z : LusztigRep G k q) :
    (α_ X Y Z).hom.1 = (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap :=
  rfl

/-- The linear map of the left unit isomorphism is that of the tensor product of modules. -/
theorem leftUnitor_hom_val (X : LusztigRep G k q) :
    (λ_ X).hom.1 = (TensorProduct.lid k X.V).toLinearMap :=
  rfl

/-- The linear map of the right unit isomorphism is that of the tensor product of modules. -/
theorem rightUnitor_hom_val (X : LusztigRep G k q) :
    (ρ_ X).hom.1 = (TensorProduct.rid k X.V).toLinearMap :=
  rfl

instance monoidalPreadditive : MonoidalPreadditive (LusztigRep G k q) where
  whiskerLeft_zero := hom_ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := hom_ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.map_add_left _ _ _)

instance monoidalLinear : MonoidalLinear k (LusztigRep G k q) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (TensorProduct.map_smul_right _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (TensorProduct.map_smul_left _ _ _)

/-- The tensor product of two objects of `Rep_q(G)` that are free of finite rank is free of
finite rank, and so is the trivial object: these objects form a monoidal subcategory of
`Rep_q(G)`, with the same tensor product, unit and structure isomorphisms. -/
instance isMonoidal_finite_free : (isFiniteFree G k q).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite k k), inferInstanceAs (Module.Free k k)⟩
  prop_tensor X Y hX hY := by
    have := hX.1
    have := hX.2
    have := hY.1
    have := hY.2
    exact ⟨inferInstanceAs (Module.Finite k (X.V ⊗[k] Y.V)),
      inferInstanceAs (Module.Free k (X.V ⊗[k] Y.V))⟩

end LusztigRep

namespace FreeLusztigRep

instance instMonoidalCategory : MonoidalCategory (FreeLusztigRep G k q) :=
  ObjectProperty.fullMonoidalSubcategory _

instance instMonoidalPreadditive : MonoidalPreadditive (FreeLusztigRep G k q) :=
  monoidalPreadditive_of_faithful (LusztigRep.isFiniteFree G k q).ι

instance instMonoidalLinear : MonoidalLinear k (FreeLusztigRep G k q) :=
  .ofFaithful k (LusztigRep.isFiniteFree G k q).ι

end FreeLusztigRep

end QuantumGroup

end
