import Canon.ReshetikhinTuraev.StateSpace
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.ReshetikhinTuraev.StateSpaceFusionRules
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.SimpleClassBiproduct
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.TensorCat.Invertible
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the state spaces of the Reshetikhin–Turaev theory

* The object `H` and the state spaces do not depend, up to isomorphism, on the representatives
  of the simple objects, on their duals, nor on the direct sum taken.
* The multiplicities of the simple objects in `H` are given by the fusion rules, and the
  dimension of `H` in a pre-modular category is the sum of the squares of the dimensions of
  the simple objects.
* In a braided fusion category `H` is isomorphic to its dual, so that `H` and its tensor powers
  are dual to themselves; the pairing of two vectors of the state space by such a duality
  identifies the state space with its dual.
* Cutting a handle: the dimension of the state space of genus `g + 1` is a sum over the classes
  of simple objects.
* The state space has dimension `1` in genus `0` and the number of classes of simple objects in
  genus `1`; in a pointed category with `n` classes it has dimension `n ^ g` in genus `g`.
* In a modular category the dimension in genus `g` is given by the Verlinde formula.
* For vector spaces graded by a finite group `G`, with any associativity constraint, `H` is the
  sum of the `δ_g ⊗ δ_{g⁻¹}` and the state space of genus `g` has dimension `|G| ^ g`; for the
  group with three elements the dimensions are `1`, `3`, `9` in genus `0`, `1`, `2`.
* A modular example: complex vector spaces graded by the group with three elements, braided and
  twisted by a primitive cube root of unity; its state space of genus `g` has dimension `3 ^ g`.
* A category that is not pointed: in a Fibonacci category the state spaces of genus `0`, `1`,
  `2`, `3` have dimensions `1`, `2`, `5`, `15`.
-/

namespace ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [HasFiniteBiproducts C]

/-- The object `H` can be computed on any system of representatives of the simple objects,
with any right duals and any direct sum: for a finite family `V` of simple objects, pairwise
non-isomorphic and containing an isomorphic copy of every simple object, and right duals `W i`
of the `V i`, it is isomorphic to every direct sum of the `V i ⊗ W i`. -/
theorem nonempty_handleObject_iso [Finite (SimpleClass C)] {ι : Type w} [Finite ι]
    (V W : ι → C) [∀ i, Simple (V i)] [∀ i, ExactPairing (V i) (W i)]
    (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i))
    (b : Bicone fun i => V i ⊗ W i) (hb : b.IsBilimit) :
    Nonempty (handleObject C ≅ b.pt) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_biproduct_out_iso V hinj hsurj (fun X : C => X ⊗ (Xᘁ : C))
    fun X Y h => nonempty_tensor_dual_iso_of_iso h
  exact ⟨e ≪≫ (biproduct.mapIso fun i =>
    (nonempty_tensor_dual_iso_of_iso (X' := ((V i)ᘁ : C)) (Y' := W i) ⟨Iso.refl (V i)⟩).some) ≪≫
      (biproduct.uniqueUpToIso _ hb).symm⟩

/-- The state spaces can be computed on any system of representatives of the simple objects
and with any right duals, up to a linear isomorphism. -/
theorem nonempty_stateSpace_linearEquiv [Finite (SimpleClass C)] {ι : Type w} [Finite ι]
    (V W : ι → C) [∀ i, Simple (V i)] [∀ i, ExactPairing (V i) (W i)]
    (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) (g : ℕ) :
    Nonempty (stateSpace k C g ≃ₗ[k] (𝟙_ C ⟶ BraidRep.tensorPow (⨁ fun i => V i ⊗ W i) g)) := by
  obtain ⟨e⟩ := nonempty_handleObject_iso V W hinj hsurj (biproduct.bicone fun i => V i ⊗ W i)
    (biproduct.isBilimit fun i => V i ⊗ W i)
  exact ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (BraidRep.tensorPowCongr e g)⟩

/-- In genus `0` the state space is the space of endomorphisms of the unit object. -/
theorem nonempty_stateSpace_zero_linearEquiv [Finite (SimpleClass C)] :
    Nonempty (stateSpace k C 0 ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C)) :=
  ⟨LinearEquiv.refl k (𝟙_ C ⟶ 𝟙_ C)⟩

/-- In genus `0` the state space of a tensor category has dimension `1`. -/
theorem finrank_stateSpace_zero [Finite (SimpleClass C)] [IsTensor k C] :
    finrank k (stateSpace k C 0) = 1 := by
  have h := IsTensor.unit_end (k := k) (C := C)
  exact ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) h).finrank_eq.symm.trans
    (finrank_self k))

/-- The multiplicity of a simple object in `H` is given by the fusion rules: the class `a`
occurs `∑ N_{b b*}^a` times, the sum over the classes `b` of simple objects
(Bartlett, formula (5.34)). -/
theorem finrank_out_hom_handleObject [Fintype (SimpleClass C)] [IsFusion k C]
    (a : SimpleClass C) :
    finrank k (a.out ⟶ handleObject C) =
      ∑ b : SimpleClass C, fusionCoeff k b.out (SimpleClass.dual k b).out a.out := by
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact congrFun (Semisimple.finrank_hom_handle_eq_handleClass (k := k)
    (V := fun a : SimpleClass C => a.out) (dual := SimpleClass.dual k)
    (W := fun a : SimpleClass C => (a.outᘁ : C))
    fun b => (SimpleClass.nonempty_dual_out_iso k b (b.outᘁ : C)).some.symm) a

/-- In a pre-modular category the dimension of `H` is the sum of the squares of the
dimensions of the simple objects. -/
theorem ribbonScalarDim_handleObject [BraidedCategory C] [Finite (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular k θ) :
    ribbonScalarDim k θ (handleObject C) = premodularDim k θ := by
  have := Fintype.ofFinite (SimpleClass C)
  rw [hθ.premodularDim_eq_sum k]
  obtain ⟨hC, hrib⟩ := hθ
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact hrib.ribbonScalarDim_biproduct_tensor_dual k IsTensor.unit_end
    (fun a : SimpleClass C => a.out) (fun a : SimpleClass C => (a.outᘁ : C))

variable (k) in
/-- In a braided fusion category the object `H` is isomorphic to its dual, `H ≃ H*`: the
summand `V ⊗ V*` of a class of simple objects is dual to the summand of the dual class. -/
theorem nonempty_handleObject_iso_rightDual [BraidedCategory C] [Finite (SimpleClass C)]
    [IsFusion k C] : Nonempty (handleObject C ≅ ((handleObject C)ᘁ : C)) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have hp : ∀ a : SimpleClass C, Nonempty (ExactPairing (a.out ⊗ (a.outᘁ : C))
      ((SimpleClass.dual k a).out ⊗ (((SimpleClass.dual k a).out)ᘁ : C))) := fun a => by
    obtain ⟨e⟩ := nonempty_tensor_dual_iso_of_iso (X' := (((SimpleClass.dual k a).out)ᘁ : C))
      (Y' := (((a.outᘁ : C))ᘁ : C)) (SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C))
    exact ⟨exactPairingCongrRight (e ≪≫ β_ _ _)⟩
  have (a : SimpleClass C) := (hp a).some
  have hinv := SimpleClass.dual_involutive k (C := C)
  have hsum : ∑ a : SimpleClass C,
      biproduct.π (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) (SimpleClass.dual k a) ≫
        biproduct.ι (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) (SimpleClass.dual k a) =
      𝟙 (handleObject C) :=
    (Equiv.sum_comp (Function.Involutive.toPerm _ hinv) fun a =>
      biproduct.π (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) a ≫
        biproduct.ι (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) a).trans
      (IsBilimit.total (biproduct.isBilimit _))
  have pH : ExactPairing (handleObject C) (handleObject C) := exactPairingOfDecomposition
    (Z := fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C))
    (W := fun a : SimpleClass C =>
      (SimpleClass.dual k a).out ⊗ (((SimpleClass.dual k a).out)ᘁ : C))
    (biproduct.ι _) (biproduct.π _)
    (fun a => biproduct.ι (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) (SimpleClass.dual k a))
    (fun a => biproduct.π (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) (SimpleClass.dual k a))
    (fun a => biproduct.ι_π_self _ a) (fun a b h => biproduct.ι_π_ne _ h)
    (IsBilimit.total (biproduct.isBilimit _))
    (fun a => biproduct.ι_π_self _ _) (fun a b h => biproduct.ι_π_ne _ (hinv.injective.ne h))
    hsum
  exact ⟨rightDualIso pH inferInstance⟩

variable (k) in
/-- In a braided fusion category the object `H` is dual to itself: there are an evaluation
`H ⊗ H ⟶ 𝟙` and a coevaluation `𝟙 ⟶ H ⊗ H` satisfying the two triangle identities. -/
theorem nonempty_exactPairing_handleObject [BraidedCategory C] [Finite (SimpleClass C)]
    [IsFusion k C] : Nonempty (ExactPairing (handleObject C) (handleObject C)) := by
  obtain ⟨e⟩ := nonempty_handleObject_iso_rightDual k (C := C)
  exact ⟨exactPairingCongrRight e⟩

variable (k) in
/-- In a braided fusion category every tensor power `H ⊗ ⋯ ⊗ H` is dual to itself. -/
theorem nonempty_exactPairing_tensorPow_handleObject [BraidedCategory C]
    [Finite (SimpleClass C)] [IsFusion k C] (g : ℕ) :
    Nonempty (ExactPairing (BraidRep.tensorPow (handleObject C) g)
      (BraidRep.tensorPow (handleObject C) g)) := by
  obtain ⟨pH⟩ := nonempty_exactPairing_handleObject k (C := C)
  induction g with
  | zero => exact ⟨exactPairingUnit⟩
  | succ n ih =>
    obtain ⟨pn⟩ := ih
    have p : ExactPairing (handleObject C ⊗ BraidRep.tensorPow (handleObject C) n)
        (BraidRep.tensorPow (handleObject C) n ⊗ handleObject C) := ExactPairing.tensor
    exact ⟨exactPairingCongrRight (X := handleObject C ⊗ BraidRep.tensorPow (handleObject C) n)
      (β_ (handleObject C) (BraidRep.tensorPow (handleObject C) n))⟩

/-- The state space of a fusion category is dual to itself: for every duality of the power
`P = H ⊗ ⋯ ⊗ H` with itself, with evaluation `ε : P ⊗ P ⟶ 𝟙`, the pairing that sends two
vectors `φ`, `ψ` of the state space to the scalar of the endomorphism `(φ ⊗ ψ) ≫ ε` of the unit
object is perfect: it is given by a linear isomorphism of the state space with its dual, as
in `Z(-Σ) ≃ Z(Σ)*`. The pairing of Bartlett's formula (5.29) is of this form up to the scalar
`D ^ (-g)`. -/
theorem exists_stateSpace_linearEquiv_dual [Finite (SimpleClass C)] [IsFusion k C] (g : ℕ)
    [ExactPairing (BraidRep.tensorPow (handleObject C) g)
      (BraidRep.tensorPow (handleObject C) g)] :
    ∃ e : stateSpace k C g ≃ₗ[k] Module.Dual k (stateSpace k C g),
      ∀ φ ψ : stateSpace k C g,
        (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ε_ (BraidRep.tensorPow (handleObject C) g)
          (BraidRep.tensorPow (handleObject C) g) = e φ ψ • 𝟙 (𝟙_ C) :=
  exists_linearEquiv_dual_unit_hom _ _

/-- Cutting a handle: the dimension of the state space of genus `g + 1` of a fusion category is
the sum, over the classes of simple objects `V`, of the dimensions of the spaces of morphisms
`𝟙 ⟶ (V ⊗ V*) ⊗ (H ⊗ ⋯ ⊗ H)`, with `g` factors `H`. -/
theorem finrank_stateSpace_succ [Fintype (SimpleClass C)] [IsFusion k C] (g : ℕ) :
    finrank k (stateSpace k C (g + 1)) = ∑ a : SimpleClass C,
      finrank k (𝟙_ C ⟶ (a.out ⊗ (a.outᘁ : C)) ⊗ BraidRep.tensorPow (handleObject C) g) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact Semisimple.finrank_hom_tensorPow_succ (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C))
    (𝟙_ C) g

/-- In genus `1` the dimension of the state space of a fusion category over an algebraically
closed field is the number of isomorphism classes of simple objects. -/
theorem finrank_stateSpace_one [IsAlgClosed k] [Finite (SimpleClass C)] [IsFusion k C] :
    finrank k (stateSpace k C 1) = rank C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsLocallyFinite.hasKernels k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [rank, Nat.card_eq_fintype_card]
  exact Semisimple.finrank_unit_hom_tensorPow_one_of_finrank_end_eq_one
    (fun a : SimpleClass C => a.out) (fun a : SimpleClass C => (a.outᘁ : C))
    fun a => finrank_endomorphism_simple_eq_one k a.out

/-- The space of morphisms from the unit object to `H`, in a fusion category over an
algebraically closed field, has one dimension for each isomorphism class of simple objects. -/
theorem finrank_unit_hom_handleObject [IsAlgClosed k] [Finite (SimpleClass C)] [IsFusion k C] :
    finrank k (𝟙_ C ⟶ handleObject C) = rank C :=
  (Linear.homCongr k (Iso.refl (𝟙_ C)) (ρ_ (handleObject C))).finrank_eq.symm.trans
    finrank_stateSpace_one

/-- In a pointed tensor category, where every simple object is invertible, the state space of
genus `g` has dimension `n ^ g`, with `n` the number of isomorphism classes of simple
objects. -/
theorem finrank_stateSpace_of_isPointed [Finite (SimpleClass C)] [IsTensor k C]
    (h : IsPointed C) (g : ℕ) : finrank k (stateSpace k C g) = rank C ^ g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := Fintype.ofFinite (SimpleClass C)
  have hf : ∀ a : SimpleClass C, Nonempty (a.out ⊗ (a.outᘁ : C) ≅ 𝟙_ C) := fun a => by
    obtain ⟨Y, hY, -, hη⟩ := h a.out inferInstance
    exact ⟨(whiskerLeftIso a.out (rightDualIso inferInstance hY)) ≪≫ (asIso (η_ a.out Y)).symm⟩
  have h1 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsTensor.unit_end (k := k) (C := C))).finrank_eq.symm.trans (finrank_self k)
  rw [rank, Nat.card_eq_fintype_card]
  exact (Semisimple.finrank_hom_tensorPow_of_iso_unit
    (fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) hf (𝟙_ C) g).trans (by rw [h1, mul_one])

/-- The Verlinde formula: in a modular category over an algebraically closed field, with `D` a
square root of the sum of the squares of the dimensions of the simple objects, the state space
of genus `g` has dimension `∑ (D / d(a)) ^ (2 g - 2)` in `k`, the sum over the classes `a` of
simple objects (Bartlett, formula (5.35)). -/
theorem natCast_finrank_stateSpace_of_isModular [IsAlgClosed k] [BraidedCategory C]
    [Fintype (SimpleClass C)] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k)
    (hD : D ^ 2 = premodularDim k θ) (g : ℕ) :
    (finrank k (stateSpace k C g) : k) =
      ∑ a : SimpleClass C, (D / ribbonScalarDim k θ a.out) ^ (2 * (g : ℤ) - 2) :=
  hθ.natCast_finrank_unit_hom_tensorPow k hD g

end General

section Model

/-- In the category of vector spaces graded by a finite group `G`, with the associativity
constraint of a 3-cocycle `ω`, the object `H` is the sum of the `δ_g ⊗ δ_{g⁻¹}` over the
elements `g` of `G`, where `δ_g` is the one-dimensional space of degree `g`. -/
theorem nonempty_handleObject_vecG_iso (k : Type) [Field k] {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    Nonempty (handleObject (VecG k ω) ≅
      ⨁ fun g : G => VecG.single k ω g ⊗ VecG.single k ω g⁻¹) :=
  VecG.nonempty_biproduct_out_iso (fun X : VecG k ω => X ⊗ (Xᘁ : VecG k ω))
    fun _ _ h => nonempty_tensor_dual_iso_of_iso h

/-- In the category of vector spaces graded by a finite group `G`, twisted by any 3-cocycle,
the state space of genus `g` has dimension `|G| ^ g`. -/
theorem finrank_stateSpace_vecG (k : Type) [Field k] {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (g : ℕ) :
    finrank k (stateSpace k (VecG k ω) g) = Nat.card G ^ g := by
  obtain ⟨e⟩ := nonempty_handleObject_vecG_iso k ω
  exact (Linear.homCongr k (Iso.refl _) (BraidRep.tensorPowCongr e g)).finrank_eq.trans
    (VecG.finrank_unit_hom_tensorPow_biproduct_single_tensor_inv g)

/-- For rational vector spaces graded by the group with three elements, with any associativity
constraint, the space of morphisms from the unit object to `H` has dimension `3`: each of the
three summands `δ_g ⊗ δ_{g⁻¹}` of `H` contributes one dimension. -/
theorem finrank_unit_hom_handleObject_vecG_three
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ) :
    finrank ℚ (𝟙_ (VecG ℚ ω) ⟶ handleObject (VecG ℚ ω)) = 3 := by
  obtain ⟨e⟩ := nonempty_handleObject_vecG_iso ℚ ω
  rw [(Linear.homCongr ℚ (Iso.refl _) e).finrank_eq,
    VecG.finrank_unit_hom_biproduct_single_tensor fun g => g⁻¹, Nat.card_eq_fintype_card]
  decide

/-- For rational vector spaces graded by the group with three elements, the state space of
the sphere has dimension `1`. -/
theorem finrank_stateSpace_zero_vecG_three
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ) :
    finrank ℚ (stateSpace ℚ (VecG ℚ ω) 0) = 1 := by
  rw [finrank_stateSpace_vecG, pow_zero]

/-- For rational vector spaces graded by the group with three elements, the state space of
the torus has dimension `3`. -/
theorem finrank_stateSpace_one_vecG_three
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ) :
    finrank ℚ (stateSpace ℚ (VecG ℚ ω) 1) = 3 := by
  rw [finrank_stateSpace_vecG, pow_one, Nat.card_eq_fintype_card]
  rfl

/-- For rational vector spaces graded by the group with three elements, the state space of
genus `2` has dimension `9`. -/
theorem finrank_stateSpace_two_vecG_three
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ) :
    finrank ℚ (stateSpace ℚ (VecG ℚ ω) 2) = 9 := by
  rw [finrank_stateSpace_vecG, Nat.card_eq_fintype_card]
  rfl

open groupCohomology in
/-- A modular example, with every ingredient of the Verlinde formula. Complex vector spaces
graded by the group with three elements carry an abelian 3-cocycle `ζ` and a twist `θ` for which
they form a modular category; it has three classes of simple objects, each of dimension `1`, so
that `D ^ 2 = 3`; its object `H` is the sum of the three `δ_g ⊗ δ_{g⁻¹}`, and its state space of
genus `g` has dimension `3 ^ g = ∑ (D / 1) ^ (2 g - 2)`. -/
theorem exists_isModular_finrank_stateSpace_vecG_three :
    ∃ (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)
      (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ≅
        𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))),
      IsModular ℂ θ ∧ rank (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) = 3 ∧
        (∀ a : SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)),
          ribbonScalarDim ℂ θ a.out = 1) ∧
        premodularDim ℂ θ = 3 ∧
        Nonempty (handleObject (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ≅
          ⨁ fun g : Multiplicative (ZMod 3) =>
            VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g ⊗
              VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g⁻¹) ∧
        ∀ g : ℕ,
          finrank ℂ (stateSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) g) = 3 ^ g := by
  have hprim : IsPrimitiveRoot
      ((Complex.isPrimitiveRoot_exp 3 three_ne_zero).isUnit three_ne_zero).unit 3 :=
    IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 3 three_ne_zero)
  have h₁ := (pow_mul' _ 2 3).trans ((congrArg (· ^ 2) hprim.pow_eq_one).trans (one_pow 2))
  have h₂ := (pow_mul _ 3 3).trans ((congrArg (· ^ 3) hprim.pow_eq_one).trans (one_pow 3))
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 :=
    Nat.card_eq_fintype_card.trans (by rw [Fintype.card_multiplicative, ZMod.card])
  refine ⟨mulAbelianCocycles₃.cyclic _ h₁ h₂, VecG.twist _,
    (VecG.isModular_twist_cyclic_iff _ h₁ h₂).2
      (hprim.pow_of_coprime 2 (by decide)).eq_orderOf.symm,
    (VecG.rank_eq _ _).trans hcard, fun a => ?_, ?_, nonempty_handleObject_vecG_iso ℂ _,
    fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := (VecG.simpleClassEquiv ℂ _).surjective a
    exact VecG.ribbonScalarDim_twist_out _ x
  · rw [VecG.premodularDim_twist, hcard, Nat.cast_ofNat]
  · rw [finrank_stateSpace_vecG, hcard]

end Model

section Fibonacci

open FSymbol.Fibonacci

/-- A category that is not pointed. A Fibonacci category has two classes of simple objects,
that of the unit object and that of an object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ`, each dual to itself, so
that `H ≅ 𝟙 ⊗ 𝟙 ⊕ τ ⊗ τ ≅ 𝟙 ⊕ 𝟙 ⊕ τ`. Whatever the duals chosen, its state spaces of genus `0`,
`1`, `2`, `3` have dimensions `1`, `2`, `5`, `15`: not the powers `2 ^ g` of the number of
classes, but the values `∑ (D / d) ^ (2 g - 2)` of the Verlinde formula for the dimensions
`1` and `φ` of the simple objects, with `φ` the golden ratio and `D ^ 2 = 1 + φ ^ 2`. -/
theorem finrank_stateSpace_fib {k : Type v} [Field k] (d : Datum k)
    [RightRigidCategory (Fib d)] :
    finrank k (stateSpace k (Fib d) 0) = 1 ∧ finrank k (stateSpace k (Fib d) 1) = 2 ∧
      finrank k (stateSpace k (Fib d) 2) = 5 ∧ finrank k (stateSpace k (Fib d) 3) = 15 := by
  have := Fib.isFusion d
  have h := fun g => show finrank k (stateSpace k (Fib d) g) = _ from
    finrank_unit_hom_tensorPow_eq_classPowLeft (Fib.hasFusionRules d)
      (fun s f => ⟨(Fib.realization d).coeff s f, (Fib.realization d).eq_coeff_smul s f⟩) id
      (by decide) g
  exact ⟨(h 0).trans (by decide), (h 1).trans (by decide), (h 2).trans (by decide),
    (h 3).trans (by decide)⟩

/-- The Fibonacci category over the complex numbers with the inverse golden ratio
`2 cos (π / 5) - 1` as its parameter has duals, and its state space of genus `2` has
dimension `5`. -/
theorem exists_rightRigidCategory_finrank_stateSpace_two_fib_complex :
    ∃ _ : RightRigidCategory (Fib complexDatum),
      finrank ℂ (stateSpace ℂ (Fib complexDatum) 2) = 5 := by
  let _ := (Fib.nonempty_rigidCategory complexDatum).some
  exact ⟨inferInstance, (finrank_stateSpace_fib complexDatum).2.2.1⟩

end Fibonacci

end ReshetikhinTuraev
