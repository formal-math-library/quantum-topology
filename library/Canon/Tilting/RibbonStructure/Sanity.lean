/-
Tests for the ribbon structure on the category of tilting modules.
-/
import Canon.Tilting.RibbonStructure
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.Ribbon.RootStructure
import Canon.Lemmas.Tilting.Ribbon.RootTwist
import Canon.Lemmas.Tilting.Ribbon.Structure
import Canon.Lemmas.Tilting.Ribbon.SymplecticRoot
import Canon.Lemmas.Tilting.Spherical
import Canon.Lemmas.Tilting.Character.QuantumDimension
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RankOneExamples
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RibbonExistence
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.Tilting.RankOneBraided
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.Tilting.RankZero
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.RestrictedBraidingBijective
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedDualFinite
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.KMatrix.Xi
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.Tilting.TypeA.VectorModule
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Tests for the ribbon structure on the category of tilting modules

* The category: the tensor product of two tilting modules is a module through the coproduct and
  the unit is the trivial module; the dual is the space of linear functionals with the action
  through the antipode, with the evaluation `f ⊗ v ↦ f v` and the coevaluation
  `1 ↦ ∑ v_j ⊗ v^j` for every basis; the pivotal isomorphism sends `v` to `f ↦ f (K_{2ρ} v)`,
  and the map that closes the twist sends `v ⊗ f` to `f (K_{2ρ} v)`; so the quantum dimension is
  the trace of `K_{2ρ}`, it is multiplicative in tensor products, and on a Weyl module it is
  Weyl's quotient of products, the value of the source.
* The modified form: on every tilting module the weight projections are orthogonal idempotents
  adding up to the identity, a divided power of `E_j` or `F_j` moves the one of `x` to that of
  `x ± r α_j`, and morphisms commute with them; so tilting modules and their morphisms are
  modules and morphisms of Lusztig's modified form, and of Sawin's completion, where the weight
  idempotents act by these projections.
* The other form of the coproduct: the coproduct of the restricted quantum group is
  `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, and its elements
  `E = E_i K_i⁻¹` and `F = K_i F_i` are generators of the other usual form:
  `Δ E = E ⊗ 1 + K⁻¹ ⊗ E`, `Δ F = F ⊗ K + 1 ⊗ F`, `S E = -K E`, `S F = -F K⁻¹`,
  `ε E = ε F = 0`.
* The weight lattice: on every tilting module there is exactly one action of the `K_ν`, `ν` a
  weight, by `q^(ν, x)` on the weight `x`; it extends the root lattice, satisfies the relations
  with `E` and `F`, commutes with morphisms and is group-like on tensor products, and the
  diagonal factor carries a term `E^(t) ⊗ F^(t)` of the R-matrix to one of `E K⁻¹` and `K F`.
* The twist: the twist of the ribbon structure, the braiding of a module with itself closed on
  the right by the map `v ⊗ f ↦ f (K_{2ρ} v)`, is the twist of the pivotal structure of `K_{2ρ}`
  and acts on every tilting module as the inverse of the ribbon element.
* The theorem: the data form a ribbon category: the isomorphisms are natural and satisfy the
  hexagon laws, and the twist is compatible with them and with duals.  Conversely, a braiding
  and an automorphism of the identity functor that act as the R-matrix followed by the exchange
  of the factors and as the inverse of the ribbon element are the ribbon structure.
* Uniqueness: two sets of isomorphisms with automorphisms of the identity functor that are both
  the ribbon structure are equal.
* The laws of a ribbon structure on the modules: the twist of the tensor product of two tilting
  modules is the braiding of the R-matrix applied twice, followed by the tensor product of the
  two twists, and the twist of the dual of a tilting module is the transpose of the twist of
  the module.
* Every type and every root of `q`: on a vector `m` of highest weight `x` of a tilting module the
  twist is `q^(x, x + 2ρ)`, and the braiding sends `m ⊗ u`, `u` of weight `y`, to `q^(x, y) u ⊗ m`,
  where `q^(x, y) = s ^ (L (x, y))` at `q = s ^ L`; so the twist has the value of the source on the
  highest weight of `T(x)`.
* Type `A_n`: on the vector module the braiding is, for every reduced word of the longest
  element, the R-matrix of the vector representation, one root vector for each pair `a < b`.
* Existence: for every Cartan datum of finite type and every unit `s` of a field of
  characteristic zero, roots of unity included, the ribbon structure exists, and the pivotal
  structure of `K_{2ρ}` is spherical.  The case of the source: a simple Lie algebra and a
  complex root of unity.
* The root of `q`: the structure exists at `q = s ^ L` for every `L ≥ 1` such that `L (x, y)` is an
  integer for all weights.  The determinant `D` of the Cartan matrix is such a number, and for it
  the braiding is `QuantumGroup.RestrictedUq.braiding`.  For `sp(4)`, where `D = 2`, the number
  `L = 1` will do, and the structure exists over a field without a square root of `q`.
* The source's own field: over `ℚ[s]`, a cyclotomic field, the structure exists, and for a simple
  datum the exponents of `s` in the braiding are `D` times the form with short roots of square
  length `2`.
* Every field: the Hopf algebra structure of the definition has the values of the source on `K_μ`,
  `E_i` and `F_i`; for every Cartan datum of finite type, every root of `q` and every field of any
  characteristic the ribbon structure exists, is unique and makes the tilting modules a ribbon
  category.  In characteristic zero the definition speaks of the category of the tilting modules
  `Tilting.isTilting` and its own tensor products and duals.
* Quantum `sl₂` over every field: the natural module is a tilting module, with twist `s ^ 3` and the
  Hecke relation below; in characteristic two at `s = 1` its tensor square is indecomposable.
* Rank zero: on the empty index set the braiding is the exchange of the factors and the twist
  is the identity.
* Quantum `sl₂` at `q = s ^ 2`: on the natural module the twist is the scalar
  `s ^ 3 = q^(3/2)` and the braiding `c` satisfies `c ∘ c = (s - s⁻³) c + s⁻² 1`; on a vector of
  weight `x` that the divided powers of `E` kill, the twist is the scalar
  `s ^ (x (x + 2)) = q^(x, x + 2ρ)`; the identity is not the twist when `s ^ 3 ≠ 1`; the
  braiding multiplies the tensor square of the highest weight vector by `s`, and the quantum
  dimension of the natural module is `[2]`.
-/

namespace Tilting

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace RibbonStructureSanity

open QuantumGroup CategoryTheory MonoidalCategory
open QuantumGroup.CartanDatum.FiniteTypes (typeC isFiniteType_typeC)

universe v u

section Structure

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType]

/-- The tensor product of the category of tilting modules: the tensor product of two modules
is a module through the coproduct. -/
theorem tensorObj_ρ (X Y : (isTilting C ζ).FullSubcategory) :
    (X ⊗ Y).obj.ρ = Hopf.tensorRep X.obj.ρ Y.obj.ρ :=
  rfl

/-- The unit of the category of tilting modules is the trivial module: the field, on which the
quantum group acts through the counit. -/
theorem tensorUnit_ρ (a : RestrictedUq (RootDatum.rootLattice C) k ζ) (c : k) :
    (𝟙_ (isTilting C ζ).FullSubcategory).obj.ρ a c = Coalgebra.counit a * c :=
  rfl

/-- The dual of a tilting module is the space of its linear functionals, on which the quantum
group acts through the antipode: `(a f) v = f (S a v)`. -/
theorem rightDual_ρ (X : (isTilting C ζ).FullSubcategory)
    (a : RestrictedUq (RootDatum.rootLattice C) k ζ) (f : Module.Dual k X.obj.V) :
    (Xᘁ).obj.ρ a f = f ∘ₗ X.obj.ρ (HopfAlgebra.antipode k a) :=
  rfl

/-- The evaluation `V* ⊗ V ⟶ 𝟙` of a tilting module sends `f ⊗ v` to `f v`. -/
theorem evaluation_apply_tmul (X : (isTilting C ζ).FullSubcategory)
    (f : Module.Dual k X.obj.V) (v : X.obj.V) :
    (ε_ X Xᘁ).hom.1 (f ⊗ₜ[k] v) = f v :=
  contractLeft_apply f v

/-- The coevaluation `𝟙 ⟶ V ⊗ V*` of a tilting module sends `1` to `∑ v_j ⊗ v^j`, for every
basis `(v_j)` of the module with dual basis `(v^j)`. -/
theorem coevaluation_apply_one (X : (isTilting C ζ).FullSubcategory) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k X.obj.V) :
    (η_ X Xᘁ).hom.1 (1 : k) = ∑ j, b j ⊗ₜ[k] b.coord j := by
  apply LinearMap.tensorDualToEnd_injective (k := k) (V := X.obj.V)
  refine (LinearMap.tensorDualToEnd_coevaluation (k := k) (V := X.obj.V)).trans ?_
  refine LinearMap.ext fun w => ?_
  rw [map_sum, LinearMap.sum_apply]
  simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
  exact (b.sum_repr w).symm

/-- The pivotal isomorphism `V ⟶ V**` of a tilting module sends `v` to the functional
`f ↦ f (K_{2ρ} v)`. -/
theorem pivotalIso_hom_val (X : (isTilting C ζ).FullSubcategory) :
    (PivotalCategoryB.pivotalIso X).hom.hom.1 = Module.Dual.eval k X.obj.V ∘ₗ
      X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) :=
  rfl

/-- The map `V ⊗ V* ⟶ 𝟙` that closes the twist, the pivotal isomorphism of `V` followed by the
evaluation of `V*` with `V**`, sends `v ⊗ f` to `f (K_{2ρ} v)`. -/
theorem pivotalIso_whiskerRight_comp_evaluation_apply_tmul (X : (isTilting C ζ).FullSubcategory)
    (v : X.obj.V) (f : Module.Dual k X.obj.V) :
    ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ).hom.1 (v ⊗ₜ[k] f) =
      f (X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) v) :=
  rfl

/-- The quantum dimension of the source: the coevaluation of a tilting module followed by the map
that closes the twist is the trace `qdim V = tr K_{2ρ}` on the module. -/
theorem quantumDim_eq_trace (X : (isTilting C ζ).FullSubcategory) :
    ((η_ X Xᘁ) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ).hom.1 (1 : k) =
      LinearMap.trace k X.obj.V
        (X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
  let b := Module.finBasis k X.obj.V
  change ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ).hom.1
    ((η_ X Xᘁ).hom.1 (1 : k)) = _
  rw [coevaluation_apply_one C ζ X b, map_sum, LinearMap.trace_eq_matrix_trace k b]
  exact Finset.sum_congr rfl fun j _ => (LinearMap.toMatrix_apply b b _ j j).symm

/-- The quantum dimension is multiplicative, `qdim (V ⊗ W) = qdim V · qdim W`: `K_{2ρ}` acts on a
tensor product as `K_{2ρ} ⊗ K_{2ρ}`. -/
theorem quantumDim_tensorObj (X Y : (isTilting C ζ).FullSubcategory) :
    ((η_ (X ⊗ Y) (X ⊗ Y)ᘁ) ≫ (PivotalCategoryB.pivotalIso (X ⊗ Y)).hom ▷ (X ⊗ Y)ᘁ ≫
        ε_ (X ⊗ Y)ᘁ ((X ⊗ Y)ᘁ)ᘁ).hom.1 (1 : k) =
      LinearMap.trace k X.obj.V
          (X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) *
        LinearMap.trace k Y.obj.V
          (Y.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
  rw [quantumDim_eq_trace C ζ (X ⊗ Y), ← LinearMap.trace_tensorProduct']
  refine congrArg (LinearMap.trace k _) (TensorProduct.ext' fun v w => ?_)
  rw [show (X ⊗ Y).obj.ρ = Hopf.tensorRep X.obj.ρ Y.obj.ρ from rfl]
  simp [Hopf.tensorRep, RestrictedUq.comul_K, Module.endTensorEndAlgHom_apply]
  rfl

omit [Algebra ℚ k] in
/-- The quantum dimension of the source: on the Weyl module of a dominant weight `x` the trace of
`K_{2ρ}` times Weyl's product at `ρ` is Weyl's product at `x + ρ`, so `qdim` is the quotient
`∏ [(α, x + ρ)] / ∏ [(α, ρ)]` over the positive roots wherever the divisor is not zero. -/
theorem quantumDim_weylModule [DecidableEq I] {x : I → ℤ} (hx : C.IsDominant x) :
    LinearMap.trace k (WeylModule C k ζ x)
        (WeylModule.action C k ζ x (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) *
      C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) :=
  trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq C ζ Fact.out hx
    (character_weylModule C ζ Fact.out hx)

/-- Weyl's formula for the quantum dimension in the category of tilting modules: a tilting module
that is a Weyl module has `qdim · ∏ [(α, ρ)] = ∏ [(α, x + ρ)]`. -/
theorem quantumDim_of_equiv_weylModule [DecidableEq I] {x : I → ℤ} (hx : C.IsDominant x)
    (X : (isTilting C ζ).FullSubcategory) (e : X.obj.V ≃ₗ[k] WeylModule C k ζ x)
    (he : ∀ a, e.conj (X.obj.ρ a) = WeylModule.action C k ζ x a) :
    ((η_ X Xᘁ) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ).hom.1 (1 : k) *
      C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) := by
  rw [quantumDim_eq_trace C ζ X, ← LinearMap.trace_conj' _ e, he]
  exact quantumDim_weylModule C ζ hx

end Structure

section Modified

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

open RestrictedUq (weightProj)

/-- The weight projections of a tilting module are orthogonal idempotents and finitely many of
them add up to the identity: they are the idempotents `1_λ` of Lusztig's modified form, through
which the representation is a unital module of it. -/
theorem exists_weight_idempotents (X : (isTilting C ζ).FullSubcategory) :
    (∀ x, weightProj X.obj.ρ x * weightProj X.obj.ρ x = weightProj X.obj.ρ x) ∧
    (∀ x y, x ≠ y → weightProj X.obj.ρ x * weightProj X.obj.ρ y = 0) ∧
    ∃ S : Finset (I → ℤ), ∑ x ∈ S, weightProj X.obj.ρ x = 1 :=
  ⟨X.property.1.weightProj_mul_self, fun _ _ h => X.property.1.weightProj_mul_of_ne h,
    X.property.1.exists_finset_sum_weightProj_eq_one⟩

/-- The relation `E_j^(r) 1_x = 1_(x + r α_j) E_j^(r)` of the modified form on a tilting
module, the weights in fundamental weight coordinates. -/
theorem E_mul_weightProj (X : (isTilting C ζ).FullSubcategory) (j : I) (r : ℕ) (x : I → ℤ) :
    X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r) * weightProj X.obj.ρ x =
      weightProj X.obj.ρ (fun l => x l + C.cartan l j * (r : ℤ)) *
        X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r) := by
  classical
  have h := X.property.1
  refine LinearMap.ext fun v => ?_
  refine h.induction (p := fun v => (X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r) *
      weightProj X.obj.ρ x) v = (weightProj X.obj.ρ (fun l => x l + C.cartan l j * (r : ℤ)) *
        X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ j r)) v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun y v hv => ?_) v
  rw [Module.End.mul_apply, Module.End.mul_apply, h.weightProj_apply_eq_ite hv x,
    h.weightProj_apply_eq_ite (RestrictedUq.E_apply_mem_weightSpace_add hv j r)]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx, if_neg (fun he => hyx (funext fun l => add_right_cancel (congrFun he l))),
      map_zero]

/-- The relation `F_j^(r) 1_x = 1_(x - r α_j) F_j^(r)` of the modified form on a tilting
module, the weights in fundamental weight coordinates. -/
theorem F_mul_weightProj (X : (isTilting C ζ).FullSubcategory) (j : I) (r : ℕ) (x : I → ℤ) :
    X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ j r) * weightProj X.obj.ρ x =
      weightProj X.obj.ρ (fun l => x l - C.cartan l j * (r : ℤ)) *
        X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ j r) := by
  classical
  have h := X.property.1
  refine LinearMap.ext fun v => ?_
  refine h.induction (p := fun v => (X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ j r) *
      weightProj X.obj.ρ x) v = (weightProj X.obj.ρ (fun l => x l - C.cartan l j * (r : ℤ)) *
        X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ j r)) v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun y v hv => ?_) v
  rw [Module.End.mul_apply, Module.End.mul_apply, h.weightProj_apply_eq_ite hv x,
    h.weightProj_apply_eq_ite (RestrictedUq.F_apply_mem_weightSpace_sub hv j r)]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx, if_neg (fun he => hyx (funext fun l => sub_left_injective (congrFun he l))),
      map_zero]

/-- A morphism of tilting modules commutes with the weight projections, so it is a morphism of
modules of the modified form. -/
theorem hom_comp_weightProj {X Y : (isTilting C ζ).FullSubcategory} (f : X ⟶ Y) (x : I → ℤ) :
    f.hom.1 ∘ₗ weightProj X.obj.ρ x = weightProj Y.obj.ρ x ∘ₗ f.hom.1 := by
  classical
  refine LinearMap.ext fun v => ?_
  refine X.property.1.induction (p := fun v => (f.hom.1 ∘ₗ weightProj X.obj.ρ x) v =
      (weightProj Y.obj.ρ x ∘ₗ f.hom.1) v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun y v hv => ?_) v
  have hfv : f.hom.1 v ∈ RestrictedUq.weightSpace Y.obj.ρ y := fun i => by
    have hc : ∀ a, Y.obj.ρ a (f.hom.1 v) = f.hom.1 (X.obj.ρ a v) := fun a =>
      (LinearMap.congr_fun (f.hom.2 a) v).symm
    exact ⟨by rw [hc, (hv i).1, map_smul], fun t => by rw [hc, (hv i).2 t, map_smul]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, X.property.1.weightProj_apply_eq_ite hv x,
    Y.property.1.weightProj_apply_eq_ite hfv x]
  split_ifs <;> simp

end Modified

section Generators

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

open TensorProduct RestrictedUq

omit [Algebra ℚ B] in
/-- The product of two pure tensors in the tensor square of the restricted quantum group. -/
theorem tmul_mul_tmul (a b c d : RestrictedUq R B ζ) :
    (a ⊗ₜ[B] b) * (c ⊗ₜ[B] d) = (a * c) ⊗ₜ[B] (b * d) :=
  @Algebra.TensorProduct.tmul_mul_tmul B (RestrictedUq R B ζ) (RestrictedUq R B ζ) _
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring Algebra.toModule _ _
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring Algebra.toModule _ _ a c b d

/-- The coproduct of the element `E = E_i K_i⁻¹`, a generator of the other usual form of the
quantum group: `Δ E = E ⊗ 1 + K_i⁻¹ ⊗ E`. -/
theorem comul_E_mul_K (i : I) :
    Coalgebra.comul (R := B) (E R B ζ i 1 * K R B ζ (-R.root i)) =
      (E R B ζ i 1 * K R B ζ (-R.root i)) ⊗ₜ[B] 1 +
        K R B ζ (-R.root i) ⊗ₜ[B] (E R B ζ i 1 * K R B ζ (-R.root i)) := by
  rw [Bialgebra.comul_mul, comul_E_one, comul_K, add_mul, tmul_mul_tmul, tmul_mul_tmul,
    K_mul_K, add_neg_cancel, K_zero, one_mul]

/-- The coproduct of the element `F = K_i F_i`, a generator of the other usual form of the
quantum group: `Δ F = F ⊗ K_i + 1 ⊗ F`. -/
theorem comul_K_mul_F (i : I) :
    Coalgebra.comul (R := B) (K R B ζ (R.root i) * F R B ζ i 1) =
      (K R B ζ (R.root i) * F R B ζ i 1) ⊗ₜ[B] K R B ζ (R.root i) +
        1 ⊗ₜ[B] (K R B ζ (R.root i) * F R B ζ i 1) := by
  rw [Bialgebra.comul_mul, comul_F_one, comul_K, mul_add, tmul_mul_tmul, tmul_mul_tmul,
    K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- The antipode of the element `E = E_i K_i⁻¹`: `S E = -K_i E`. -/
theorem antipode_E_mul_K (i : I) :
    HopfAlgebra.antipode B (E R B ζ i 1 * K R B ζ (-R.root i)) =
      -(K R B ζ (R.root i) * (E R B ζ i 1 * K R B ζ (-R.root i))) := by
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_E_one, antipode_K, neg_neg, mul_neg]

/-- The antipode of the element `F = K_i F_i`: `S F = -F K_i⁻¹`. -/
theorem antipode_K_mul_F (i : I) :
    HopfAlgebra.antipode B (K R B ζ (R.root i) * F R B ζ i 1) =
      -((K R B ζ (R.root i) * F R B ζ i 1) * K R B ζ (-R.root i)) := by
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_F_one, antipode_K, neg_mul]

/-- The counit kills the element `E = E_i K_i⁻¹`. -/
theorem counit_E_mul_K (i : I) :
    Coalgebra.counit (R := B) (E R B ζ i 1 * K R B ζ (-R.root i)) = 0 := by
  rw [Bialgebra.counit_mul, counit_E, if_neg one_ne_zero, zero_mul]

/-- The counit kills the element `F = K_i F_i`. -/
theorem counit_K_mul_F (i : I) :
    Coalgebra.counit (R := B) (K R B ζ (R.root i) * F R B ζ i 1) = 0 := by
  rw [Bialgebra.counit_mul, counit_F, if_neg one_ne_zero, mul_zero]

end Generators

section WeightLattice

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

omit [Fintype I] [DecidableEq I] in
/-- In the coordinates of the fundamental weights, moving a weight by `t α_j` adds `t a l j`. -/
theorem add_smul_simpleRoot_eq (x : I → ℤ) (j : I) (t : ℤ) :
    x + t • C.simpleRoot j = fun l => x l + C.cartan l j * t :=
  funext fun l => by simp [CartanDatum.simpleRoot, mul_comm]

/-- Two linear maps on a tilting module that agree on every weight vector are equal. -/
theorem linearMap_ext_weight {V : Type u} [AddCommGroup V] [Module k V]
    (X : (isTilting C (s ^ C.index)).FullSubcategory) {f g : X.obj.V →ₗ[k] V}
    (h : ∀ x, ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x, f v = g v) : f = g :=
  LinearMap.ext fun v => X.property.1.induction (p := fun v => f v = g v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) h v

/-- The group-like elements of the weight lattice act on a tilting module, and in one way only:
there is exactly one family of operators `Kw ν`, one for every weight `ν`, with `Kw ν` the scalar
`q^(ν, x)` on the vectors of every weight `x`. -/
theorem existsUnique_weightLattice_action (X : (isTilting C (s ^ C.index)).FullSubcategory) :
    ∃! Kw : (I → ℤ) → Module.End k X.obj.V, ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x,
      Kw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v := by
  classical
  obtain ⟨S, hS⟩ := X.property.1.exists_finset_sum_weightProj_eq_one
  refine ⟨fun ν => ∑ z ∈ S,
    ((s ^ C.scaledWeightForm ν z : kˣ) : k) • RestrictedUq.weightProj X.obj.ρ z, ?_, ?_⟩
  · intro ν x v hv
    have h1 := LinearMap.congr_fun hS v
    simp only [LinearMap.sum_apply, Module.End.one_apply, X.property.1.weightProj_apply_eq_ite hv,
      LinearMap.smul_apply, smul_ite, smul_zero, Finset.sum_ite_eq] at h1 ⊢
    split_ifs at h1 ⊢ with hx
    · rfl
    · rw [← h1, smul_zero]
  · intro Kw hKw
    funext ν
    refine linearMap_ext_weight C s X fun x v hv => ?_
    have h1 := LinearMap.congr_fun hS v
    simp only [LinearMap.sum_apply, Module.End.one_apply, X.property.1.weightProj_apply_eq_ite hv,
      LinearMap.smul_apply, smul_ite, smul_zero, Finset.sum_ite_eq] at h1 ⊢
    rw [hKw ν x v hv]
    split_ifs at h1 ⊢ with hx
    · rfl
    · rw [← h1, smul_zero]

/-- The action of the weight lattice on a tilting module extends that of the root lattice and
satisfies the relations of the `K_μ`: it is multiplicative in the weight, and the divided powers
`E_j^(r)` and `F_j^(r)` pass it at the price `q^(±r (ν, α_j))`. -/
theorem weightLattice_action_relations (X : (isTilting C (s ^ C.index)).FullSubcategory)
    (Kw : (I → ℤ) → Module.End k X.obj.V)
    (hKw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x,
      Kw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v) :
    (∀ μ : I →₀ ℤ, Kw (C.toWeight μ) =
      X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) μ)) ∧
    (∀ ν ν', Kw (ν + ν') = Kw ν * Kw ν') ∧
    (∀ ν j (r : ℕ), Kw ν * X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) j r) =
      ((s ^ ((r : ℤ) * C.scaledWeightForm ν (C.simpleRoot j)) : kˣ) : k) •
        (X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) j r) * Kw ν)) ∧
    ∀ ν j (r : ℕ), Kw ν * X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) j r) =
      ((s ^ (-((r : ℤ) * C.scaledWeightForm ν (C.simpleRoot j))) : kˣ) : k) •
        (X.obj.ρ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) j r) * Kw ν) := by
  refine ⟨fun μ => linearMap_ext_weight C s X fun x v hv => ?_,
    fun ν ν' => linearMap_ext_weight C s X fun x v hv => ?_,
    fun ν j r => linearMap_ext_weight C s X fun x v hv => ?_,
    fun ν j r => linearMap_ext_weight C s X fun x v hv => ?_⟩
  · rw [hKw _ x v hv, RestrictedUq.K_apply_of_mem_weightSpace hv μ,
      C.scaledWeightForm_toWeight, zpow_mul]
  · rw [hKw _ x v hv, Module.End.mul_apply, hKw ν' x v hv, map_smul, hKw ν x v hv, smul_smul,
      C.scaledWeightForm_add_left, zpow_add, Units.val_mul, mul_comm]
  · have h := RestrictedUq.E_apply_mem_weightSpace_add hv j r
    rw [← add_smul_simpleRoot_eq] at h
    rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hKw ν x v hv,
      hKw ν _ _ h, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      C.scaledWeightForm_add_right, C.scaledWeightForm_smul_right, add_comm]
  · have h := RestrictedUq.F_apply_mem_weightSpace_sub hv j r
    have e : (fun l => x l - C.cartan l j * (r : ℤ)) = x + (-(r : ℤ)) • C.simpleRoot j := by
      rw [add_smul_simpleRoot_eq]
      funext l
      ring
    rw [e] at h
    rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hKw ν x v hv,
      hKw ν _ _ h, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      C.scaledWeightForm_add_right, C.scaledWeightForm_smul_right, neg_mul, add_comm]

/-- The action of the weight lattice commutes with the morphisms of tilting modules, so that a
morphism of tilting modules is a morphism for the larger torus. -/
theorem hom_comp_weightLattice_action {X Y : (isTilting C (s ^ C.index)).FullSubcategory}
    (f : X ⟶ Y) (Kw : (I → ℤ) → Module.End k X.obj.V) (Lw : (I → ℤ) → Module.End k Y.obj.V)
    (hKw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x,
      Kw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v)
    (hLw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace Y.obj.ρ x,
      Lw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v) (ν : I → ℤ) :
    f.hom.1 ∘ₗ Kw ν = Lw ν ∘ₗ f.hom.1 := by
  refine linearMap_ext_weight C s X fun x v hv => ?_
  have hfv : f.hom.1 v ∈ RestrictedUq.weightSpace Y.obj.ρ x := fun i => by
    have hc : ∀ a, Y.obj.ρ a (f.hom.1 v) = f.hom.1 (X.obj.ρ a v) := fun a =>
      (LinearMap.congr_fun (f.hom.2 a) v).symm
    exact ⟨by rw [hc, (hv i).1, map_smul], fun t => by rw [hc, (hv i).2 t, map_smul]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hKw ν x v hv, map_smul, hLw ν x _ hfv]

/-- The elements of the weight lattice are group-like on tensor products of tilting modules:
`K_ν` of `V ⊗ W` is `K_ν ⊗ K_ν`. -/
theorem weightLattice_action_tmul [(isTilting C (s ^ C.index)).IsMonoidal]
    (X Y : (isTilting C (s ^ C.index)).FullSubcategory)
    (Kw : (I → ℤ) → Module.End k X.obj.V) (Lw : (I → ℤ) → Module.End k Y.obj.V)
    (Mw : (I → ℤ) → Module.End k (X ⊗ Y).obj.V)
    (hKw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x,
      Kw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v)
    (hLw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace Y.obj.ρ x,
      Lw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v)
    (hMw : ∀ ν x, ∀ v ∈ RestrictedUq.weightSpace (X ⊗ Y).obj.ρ x,
      Mw ν v = ((s ^ C.scaledWeightForm ν x : kˣ) : k) • v)
    (ν : I → ℤ) (v : X.obj.V) (w : Y.obj.V) :
    Mw ν (v ⊗ₜ[k] w) = Kw ν v ⊗ₜ[k] Lw ν w := by
  refine X.property.1.induction (p := fun v => ∀ w : Y.obj.V,
    Mw ν (v ⊗ₜ[k] w) = Kw ν v ⊗ₜ[k] Lw ν w) (fun w => ?_) (fun a b ha hb w => ?_)
    (fun x v hv w => ?_) v w
  · rw [map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    exact map_zero _
  · rw [TensorProduct.add_tmul, map_add (Kw ν), TensorProduct.add_tmul, ← ha, ← hb]
    exact map_add _ _ _
  refine Y.property.1.induction (p := fun w =>
    Mw ν (v ⊗ₜ[k] w) = Kw ν v ⊗ₜ[k] Lw ν w) ?_ (fun a b ha hb => ?_) (fun y w hw => ?_) w
  · rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact map_zero _
  · rw [TensorProduct.tmul_add, map_add (Lw ν), TensorProduct.tmul_add, ← ha, ← hb]
    exact map_add _ _ _
  refine (hMw ν (x + y) _ (RestrictedUq.tmul_mem_weightSpace hv hw)).trans ?_
  rw [hKw ν x v hv, hLw ν y w hw, TensorProduct.smul_tmul_smul,
    C.scaledWeightForm_add_right, zpow_add, Units.val_mul]

omit [Algebra ℚ k] in
/-- The R-matrix in the generators of the other form: the diagonal factor passes a term
`E^(t) ⊗ F^(t)` of a simple root turning it into `E^(t) K⁻ᵗ ⊗ Kᵗ F^(t)`, a term made of `E K⁻¹`
and `K F`.  Thus `f ∘ Π = Θ ∘ f`, for `f` the multiplication by `q^(x, y)`, with `Θ` in the
positive and the negative parts of those generators. -/
theorem diagonal_smul_E_tmul_F {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W)
    {x y : I → ℤ} {v : V} {w : W} (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hw : w ∈ RestrictedUq.weightSpace σ y) (j : I) (t : ℕ) :
    ((s ^ C.scaledWeightForm (x + (t : ℤ) • C.simpleRoot j) (y + (-(t : ℤ)) • C.simpleRoot j) :
        kˣ) : k) •
      (ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) j t) v ⊗ₜ[k]
        σ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) j t) w) =
    ((s ^ C.scaledWeightForm x y : kˣ) : k) •
      (ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) j t *
          RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index)
            (Finsupp.single j (-(t : ℤ)))) v ⊗ₜ[k]
        σ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (Finsupp.single j (t : ℤ)) *
          RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) j t) w) := by
  have hw' := RestrictedUq.F_apply_mem_weightSpace_sub hw j t
  have hwt : ∀ (z : I → ℤ) (n : ℤ), C.weight z (Finsupp.single j n) = n * ((C.d j : ℤ) * z j) :=
    fun z n => by simp [CartanDatum.weight]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    RestrictedUq.K_apply_of_mem_weightSpace hv, map_smul,
    RestrictedUq.K_apply_of_mem_weightSpace hw', TensorProduct.smul_tmul_smul, smul_smul,
    ← zpow_mul, ← zpow_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    hwt, hwt, C.scaledWeightForm_add_left, C.scaledWeightForm_add_right x,
    C.scaledWeightForm_add_right ((t : ℤ) • C.simpleRoot j), C.scaledWeightForm_smul_right,
    C.scaledWeightForm_smul_left, C.scaledWeightForm_smul_left, C.scaledWeightForm_smul_right,
    C.scaledWeightForm_simpleRoot_right, C.scaledWeightForm_simpleRoot_left,
    C.scaledWeightForm_simpleRoot_right]
  congr 3
  rw [show C.simpleRoot j j = 2 from C.cartan_diag j, C.cartan_diag]
  ring

end WeightLattice

section Link

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ) [Fact C.IsFiniteType]
  {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
    𝟭 (isTilting C (s ^ C.index)).FullSubcategory}

/-- The theorem on these data: they make the category of tilting modules a ribbon category.  The
isomorphisms are the braiding of a braided category, natural and satisfying both hexagon laws,
and `θ` is a twist for it, `θ_{V ⊗ W} = (θ_V ⊗ θ_W) ∘ c_{W,V} ∘ c_{V,W}`, whose component at the
dual of a module is the dual of its component at the module. -/
theorem exists_braidedCategory_isRibbon (h : IsRibbonStructure C s c θ) :
    ∃ b : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory,
      (∀ X Y, @BraidedCategory.braiding _ _ _ b X Y = c X Y) ∧
        @TensorCat.IsRibbon _ _ _ b _ θ :=
  h.exists_braidedCategory_isRibbon

/-- The twist of the ribbon structure is the twist of the pivotal structure of `K_{2ρ}`: the
automorphism `θ` of the identity functor of a braided pivotal category with `ψ_V = u_V ∘ θ_V`,
where `ψ` is the pivotal structure and `u` the Drinfeld morphism. -/
theorem eq_pivotalTwist [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ) :
    θ = TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
      pivotalIso pivotalIso_naturality := by
  exact h.eq_pivotalTwist

/-- The twist of the ribbon structure acts on every tilting module as the inverse of the ribbon
element: the endomorphism `∑ β K_{2ρ} α` for the R-matrix `∑ α ⊗ β` of the module with itself,
along every reduced word of the longest element. -/
theorem twist_hom_val (h : IsRibbonStructure C s c θ) {w : List I} (hw : C.IsLongestWord w)
    (X : (isTilting C (s ^ C.index)).FullSubcategory) :
    (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w := by
  obtain ⟨b, hb, -⟩ := h.exists_braidedCategory_isRibbon
  obtain rfl : (fun X Y => @BraidedCategory.braiding _ _ _ b X Y) = c :=
    funext fun X => funext fun Y => hb X Y
  exact @IsRibbonStructure.twist_hom_val _ _ _ C _ _ _ s _ b θ h w hw X

/-- For a braiding of the category of tilting modules that is the braiding of the R-matrix,
the twist of the pivotal structure of `K_{2ρ}` completes it to the ribbon structure. -/
theorem isRibbonStructure_pivotalTwist
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (hβ : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w) :
    IsRibbonStructure C s (fun X Y => β_ X Y)
      (TensorCat.pivotalTwist (isTilting C (s ^ C.index)).FullSubcategory
        pivotalIso pivotalIso_naturality) :=
  Tilting.isRibbonStructure_pivotalTwist C s hβ

/-- The form through the ribbon element: a braiding and an automorphism `θ` of the identity
functor are the ribbon structure exactly when, along every reduced word of the longest element,
the braiding of two tilting modules is the action of the R-matrix followed by the exchange of
the factors and the component of `θ` at a tilting module is the action of the inverse of the
ribbon element. -/
theorem isRibbonStructure_iff [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory) :
    IsRibbonStructure C s (fun X Y => β_ X Y) θ ↔
      ∀ w : List I, C.IsLongestWord w →
        ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
          (∀ t : TensorProduct k X.obj.V Y.obj.V,
            (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
          ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x :=
  isRibbonStructure_iff_forall_isLongestWord C s

/-- The ribbon structure is unique: two families of isomorphisms `X ⊗ Y ≅ Y ⊗ X` of tilting
modules, each with an automorphism of the identity functor, that are both the ribbon structure
are equal, and so are the automorphisms. -/
theorem isRibbonStructure_unique
    (c₁ c₂ : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
    (θ₁ θ₂ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory)
    (h₁ : IsRibbonStructure C s c₁ θ₁) (h₂ : IsRibbonStructure C s c₂ θ₂) :
    c₁ = c₂ ∧ θ₁ = θ₂ := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  refine ⟨funext fun X => funext fun Y => ?_, ?_⟩
  · exact Iso.ext (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext
      ((h₁.hom_val hw X Y).trans (h₂.hom_val hw X Y).symm)))
  · ext X
    apply Hopf.FDRep.hom_ext
    exact (twist_hom_val C s h₁ hw X).trans (twist_hom_val C s h₂ hw X).symm

/-- The twist of the ribbon structure at a tensor product: along every reduced word of the
longest element, the twist of `V ⊗ W` is the braiding of the R-matrix of `V` with `W`, then
that of `W` with `V`, then the tensor product of the twists of `V` and of `W`. -/
theorem twist_app_tensorObj_hom_val
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ) {w : List I} (hw : C.IsLongestWord w)
    (X Y : (isTilting C (s ^ C.index)).FullSubcategory) :
    (θ.hom.app (X ⊗ Y)).hom.1 =
      TensorProduct.map (θ.hom.app X).hom.1 (θ.hom.app Y).hom.1 ∘ₗ
        RestrictedUq.braiding C s Y.obj.ρ X.obj.ρ w ∘ₗ
          RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w := by
  rw [← h.braiding_hom_val hw X Y, ← h.braiding_hom_val hw Y X]
  exact congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => f.hom.1) (h.isRibbon.1 X Y)

/-- The twist of the ribbon structure at a dual: the twist of the dual `V*` of a tilting module
is the transpose of the twist of `V`, the map `f ↦ f ∘ θ_V` of the linear functionals. -/
theorem twist_app_rightDual_hom_val
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    (X : (isTilting C (s ^ C.index)).FullSubcategory) :
    (θ.hom.app Xᘁ).hom.1 = Module.Dual.transpose (R := k) (θ.hom.app X).hom.1 :=
  (congrArg (fun f : Xᘁ ⟶ Xᘁ => f.hom.1) (h.isRibbon.2 X)).symm.trans
    (Hopf.FDRep.rightAdjointMate_val _)

/-- The tilting modules are a ribbon category: a braiding of the category of tilting modules
and an automorphism `θ` of its identity functor that act, along every reduced word of the
longest element, as the R-matrix followed by the exchange of the factors and as the inverse of
the ribbon element are a ribbon structure in the sense of `TensorCat.IsRibbon`. -/
theorem isRibbon_of_forall_isLongestWord
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (h : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (∀ t : TensorProduct k X.obj.V Y.obj.V,
          (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
        ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x) :
    TensorCat.IsRibbon θ :=
  ((isRibbonStructure_iff C s θ).2 h).isRibbon

end Link

section Existence

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- The ribbon structure exists, and the tilting modules are a spherical pivotal category: for
a Cartan datum of finite type and every unit `s` of a field of characteristic zero, roots of
unity included, the category of tilting modules at `q = s ^ D` has isomorphisms `c` and an
automorphism `θ` of its identity functor that are the ribbon structure, and the pivotal
structure of `K_{2ρ}` is spherical. -/
theorem exists_isRibbonStructure (hC : C.IsFiniteType) (s : kˣ) :
    haveI : Fact C.IsFiniteType := ⟨hC⟩
    ∃ (c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s c θ ∧ IsSpherical (isTilting C (s ^ C.index)).FullSubcategory := by
  have hF : Fact C.IsFiniteType := ⟨hC⟩
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hP : ∀ M, isTilting C (s ^ C.index) M → RestrictedUq.IsTypeOne M.ρ := fun _ h => h.1
  let br := RestrictedUq.braidedCategoryOfIsLongestWord C s (isTilting C (s ^ C.index)) hP hw₀
  exact ⟨fun X Y => br.braiding X Y, TensorCat.pivotalTwist _ pivotalIso pivotalIso_naturality,
    Tilting.isRibbonStructure_pivotalTwist C s fun w hw X Y =>
      RestrictedUq.braiding_eq_of_isLongestWord C s (hP _ X.property) (hP _ Y.property) hw₀ hw,
    RestrictedUq.isSpherical_fullSubcategory_of_isTypeOne C s (isTilting C (s ^ C.index)) hP⟩

/-- The ribbon structure exists for every root of `q` that the source allows: for every positive
integer `L` such that `L (x, y)` is an integer for all weights `x`, `y`, and every unit `s`, the
category of tilting modules at `q = s ^ L` has it. -/
theorem exists_isRibbonStructure_root (hC : C.IsFiniteType) (s : kˣ) {L : ℤ} (hL : 0 < L)
    (hD : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) :
    haveI : Fact C.IsFiniteType := ⟨hC⟩
    ∃ (c : ∀ X Y : (isTilting C (s ^ L)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting C (s ^ L)).FullSubcategory ≅ 𝟭 (isTilting C (s ^ L)).FullSubcategory),
      IsRibbonStructure C s c θ := by
  have hF : Fact C.IsFiniteType := ⟨hC⟩
  exact FurtherTheory.TiltingRibbon.exists_isRibbonStructure_of_dvd ⟨hL, hD⟩

/-- The root of `q` of order `L` may exist where a root of the order `D` of the determinant of the
Cartan matrix does not.  For `sp(4)`, where `D = 2`, the form is integral on weights, so `L = 1`
will do: in the field that a primitive sixteenth root of unity `q` generates over `ℚ` there is no
`s` with `s ^ D = q`, but the tilting modules at `q` have the ribbon structure for `L = 1`. -/
theorem exists_isRibbonStructure_typeC_two [IsCyclotomicExtension {16} ℚ k] (q : kˣ)
    (hq : IsPrimitiveRoot q 16) :
    haveI : Fact (typeC 2).IsFiniteType := ⟨isFiniteType_typeC 2⟩
    (∀ s : kˣ, s ^ (typeC 2).index ≠ q) ∧
    ∃ (c : ∀ X Y : (isTilting (typeC 2) (q ^ (1 : ℤ))).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting (typeC 2) (q ^ (1 : ℤ))).FullSubcategory ≅
        𝟭 (isTilting (typeC 2) (q ^ (1 : ℤ))).FullSubcategory),
      IsRibbonStructure (typeC 2) q c θ :=
  ⟨SymplecticRoot.zpow_index_ne hq, exists_isRibbonStructure_root _ (isFiniteType_typeC 2) q one_pos
    fun x y => by
      rw [one_mul]
      exact SymplecticRoot.index_dvd_scaledWeightForm x y⟩

/-- The case of the source: for the Cartan datum of a simple Lie algebra and a nonzero complex
number `s` such that `q = s ^ D` is a root of unity, the category of tilting modules at `q`
has the ribbon structure, and it is a spherical pivotal category. -/
theorem exists_isRibbonStructure_of_isSimple (hC : C.IsSimple) (s : ℂˣ)
    (_hq : IsOfFinOrder (s ^ C.index)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s c θ ∧ IsSpherical (isTilting C (s ^ C.index)).FullSubcategory :=
  exists_isRibbonStructure C hC.1 s

/-- The setting of the source itself: for the Cartan datum of a simple Lie algebra, `L ≥ 1` with
`L (x, y)` integral on weights, and the field `K = ℚ[s]` that a primitive root of unity `s` of order
`l L` generates over `ℚ`, the tilting modules at `q = s ^ L`, a primitive root of unity of order
`l`, have the ribbon structure. -/
theorem exists_isRibbonStructure_cyclotomic (hC : C.IsSimple) {l L : ℕ} [NeZero (L * l)]
    (hD : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) {K : Type u} [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {L * l} ℚ K] (s : Kˣ) (hs : IsPrimitiveRoot s (L * l)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    IsPrimitiveRoot (s ^ (L : ℤ)) l ∧
    ∃ (c : ∀ X Y : (isTilting C (s ^ (L : ℤ))).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting C (s ^ (L : ℤ))).FullSubcategory ≅
        𝟭 (isTilting C (s ^ (L : ℤ))).FullSubcategory), IsRibbonStructure C s c θ := by
  have h0 : 0 < L * l := Nat.pos_of_neZero _
  refine ⟨?_, exists_isRibbonStructure_root C hC.1 s
    (Int.natCast_pos.2 (Nat.pos_of_mul_pos_right h0)) hD⟩
  rw [zpow_natCast]
  exact hs.pow h0 rfl

/-- The normalisation of the source: for the datum of a simple Lie algebra the exponent
`scaledWeightForm x y` of `s` in the diagonal factor of the braiding is `D` times the invariant
form `(x, y)` in which the short roots have square length `2`, so that the factor is
`q^(x, y)` for `q = s ^ D`. -/
theorem scaledWeightForm_eq_index_mul_weightForm (hC : C.IsSimple) (x y : I → ℤ) :
    (C.scaledWeightForm x y : ℚ) = C.index * C.weightForm x y :=
  (hC.index_mul_weightForm x y).symm

end Existence

section HighestWeights

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ) {L : ℤ} [Fact C.IsFiniteType]
  {c : ∀ X Y : (isTilting C (s ^ L)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 (isTilting C (s ^ L)).FullSubcategory ≅ 𝟭 (isTilting C (s ^ L)).FullSubcategory}

/-- For every root the twist of the ribbon structure multiplies a vector `m` of weight `x` of a
tilting module, above whose weight there is no other, by `q^(x, x + 2ρ)`.  At `q = s ^ L` the scalar
is `s ^ n` for the integer `n = L (x, x + 2ρ)`, which is given by `D n = L (D (x, x + 2ρ))`. -/
theorem twist_app_apply_of_maximal (h : IsRibbonStructure C s c θ)
    (X : (isTilting C (s ^ L)).FullSubcategory) {x : I → ℤ} {n : ℤ}
    (hn : C.index * n = L * (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho)) {m : X.obj.V}
    (hm : m ∈ RestrictedUq.weightSpace X.obj.ρ x)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace X.obj.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x) :
    (θ.hom.app X).hom.1 m = ((s ^ n : kˣ) : k) • m := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  exact (LinearMap.congr_fun (FurtherTheory.TiltingRibbon.hom_app_eq_rootTwist h hw X) m).trans
    (FurtherTheory.TiltingRibbon.rootTwist_apply_of_maximal Fact.out h.1.1.2 X.property.1 hw hn hm
      hmax)

/-- The value of the twist in the source: on a non-zero vector of the highest weight `x` of an
indecomposable tilting module `T(x)` it is the scalar `q^(x, x + 2ρ)`. -/
theorem exists_twist_app_indecomposable (h : IsRibbonStructure C s c θ)
    (T : (isTilting C (s ^ L)).FullSubcategory) {x : I → ℤ}
    (hT : IsIndecomposableTilting C (s ^ L) x T.obj) {n : ℤ}
    (hn : C.index * n = L * (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho)) :
    ∃ m ∈ RestrictedUq.weightSpace T.obj.ρ x, m ≠ 0 ∧
      (θ.hom.app T).hom.1 m = ((s ^ n : kˣ) : k) • m := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.2.2.1
  exact ⟨m, hm, hm0, twist_app_apply_of_maximal C s h T hn hm fun y hy hyx =>
    ((Fact.out : C.IsFiniteType).eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm⟩

/-- For every root the braiding of the ribbon structure sends `m ⊗ u` to `q^(x, y) u ⊗ m`, for `m`
of a weight `x` with no other weight of its module above it and `u` of weight `y`: only the diagonal
factor acts, with its positive exponent.  At `q = s ^ L` the scalar is `s ^ n` for the integer
`n = L (x, y)`, which is given by `D n = L (D (x, y))`. -/
theorem braiding_tmul_of_maximal (h : IsRibbonStructure C s c θ)
    (X Y : (isTilting C (s ^ L)).FullSubcategory) {x y : I → ℤ} {n : ℤ}
    (hn : C.index * n = L * C.scaledWeightForm x y) {m : X.obj.V} {u : Y.obj.V}
    (hm : m ∈ RestrictedUq.weightSpace X.obj.ρ x) (hu : u ∈ RestrictedUq.weightSpace Y.obj.ρ y)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace X.obj.ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    (c X Y).hom.hom.1 (m ⊗ₜ[k] u) = ((s ^ n : kˣ) : k) • (u ⊗ₜ[k] m) := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  exact (h.1.2 w hw X Y).apply_tmul_of_maximal Fact.out X.property.1 Y.property.1 hw hn hm hu hmax

end HighestWeights

section TypeA

/-- Type `A_n` at a complex `s` whose alcove contains the first fundamental weight: there is an
indecomposable tilting module with a basis `e_0, …, e_n` of weight vectors on which the braiding
of every ribbon structure is that of the vector representation,
`e_a ⊗ e_b ↦ s⁻¹ (q^[a = b] e_b ⊗ e_a + (q - q⁻¹)[b < a] e_a ⊗ e_b)`, the R-matrix of the
`n (n + 1) / 2` root vectors in the order of the word. -/
theorem exists_braiding_vectorModule (n : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    [Fact (CartanDatum.typeA n).IsFiniteType]
    (hx : CartanDatum.typeAWeight n (Pi.single 0 1) ∈ (CartanDatum.typeA n).alcove
      (orderOf ((s ^ (CartanDatum.typeA n).index) ^ 2)))
    {c : ∀ X Y : (isTilting (CartanDatum.typeA n)
        (s ^ (CartanDatum.typeA n).index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 (isTilting (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index)).FullSubcategory ≅
      𝟭 (isTilting (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index)).FullSubcategory}
    (h : IsRibbonStructure (CartanDatum.typeA n) s c θ) :
    ∃ (T : (isTilting (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index)).FullSubcategory)
      (e : Module.Basis (Fin (n + 1)) ℂ T.obj.V),
      (∀ a, e a ∈ RestrictedUq.weightSpace T.obj.ρ
        (CartanDatum.typeAWeight n (Pi.single a 1))) ∧
      ∀ a b, (c T T).hom.hom.1 (e a ⊗ₜ[ℂ] e b) =
        ((s⁻¹ : ℂˣ) : ℂ) •
          ((if a = b then ((s ^ (CartanDatum.typeA n).index : ℂˣ) : ℂ) else 1) •
              e b ⊗ₜ[ℂ] e a +
            (if b < a then ((s ^ (CartanDatum.typeA n).index : ℂˣ) : ℂ) -
                ((s ^ (CartanDatum.typeA n).index : ℂˣ) : ℂ)⁻¹ else 0) • e a ⊗ₜ[ℂ] e b) := by
  obtain ⟨T, hT, e, -, -, hwt, hc⟩ := exists_vectorModule n s hn hx
  obtain ⟨w, hw⟩ := (Fact.out : (CartanDatum.typeA n).IsFiniteType).exists_isLongestWord
  refine ⟨⟨T, hT.1⟩, e, hwt, fun a b => ?_⟩
  refine (LinearMap.congr_fun ((h.hom_val hw ⟨T, hT.1⟩ ⟨T, hT.1⟩).trans (hc w hw)) _).trans ?_
  exact TypeAVector.vectorBraiding_apply e _ _ a b

/-- The hypotheses of the previous test hold for quantum `𝔰𝔩₃` at a root of unity: there is a
complex `s`, for which `q²` has order `4`, with a ribbon structure and an indecomposable vector
module whose braiding sends `e_1 ⊗ e_0` to `s⁻¹ (e_0 ⊗ e_1 + (q - q⁻¹) e_1 ⊗ e_0)`, `q ≠ q⁻¹`. -/
theorem exists_braiding_vectorModule_typeA_two :
    haveI : Fact (CartanDatum.typeA 2).IsFiniteType :=
      ⟨(CartanDatum.isSimple_typeA (by norm_num : 1 ≤ 2)).1⟩
    ∃ (s : ℂˣ) (c : ∀ X Y : (isTilting (CartanDatum.typeA 2)
          (s ^ (CartanDatum.typeA 2).index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting (CartanDatum.typeA 2)
          (s ^ (CartanDatum.typeA 2).index)).FullSubcategory ≅
        𝟭 (isTilting (CartanDatum.typeA 2) (s ^ (CartanDatum.typeA 2).index)).FullSubcategory)
      (T : (isTilting (CartanDatum.typeA 2) (s ^ (CartanDatum.typeA 2).index)).FullSubcategory)
      (e : Module.Basis (Fin 3) ℂ T.obj.V),
      orderOf ((s ^ (CartanDatum.typeA 2).index) ^ 2) = 4 ∧
      IsRibbonStructure (CartanDatum.typeA 2) s c θ ∧
      (c T T).hom.hom.1 (e 1 ⊗ₜ[ℂ] e 0) = ((s⁻¹ : ℂˣ) : ℂ) • (e 0 ⊗ₜ[ℂ] e 1 +
        (((s ^ (CartanDatum.typeA 2).index : ℂˣ) : ℂ) -
          ((s ^ (CartanDatum.typeA 2).index : ℂˣ) : ℂ)⁻¹) • e 1 ⊗ₜ[ℂ] e 0) := by
  have hF : Fact (CartanDatum.typeA 2).IsFiniteType :=
    ⟨(CartanDatum.isSimple_typeA (by norm_num : 1 ≤ 2)).1⟩
  have hp := Complex.isPrimitiveRoot_exp 24 (by norm_num)
  let s : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (24 : ℕ))) (Complex.exp_ne_zero _)
  have hs : orderOf s = 24 := by
    rw [← orderOf_units]
    exact hp.eq_orderOf.symm
  have hord : orderOf ((s ^ (CartanDatum.typeA 2).index) ^ 2) = 4 := by
    have e : (CartanDatum.typeA 2).index = 3 := by
      rw [CartanDatum.index_typeA]
      norm_num
    rw [e, show ((s ^ (3 : ℤ)) ^ 2 : ℂˣ) = s ^ 6 by
      rw [← zpow_natCast (s ^ (3 : ℤ)), ← zpow_mul]; rfl, orderOf_pow' s (by norm_num), hs]
    norm_num
  obtain ⟨c, θ, h, -⟩ := exists_isRibbonStructure (CartanDatum.typeA 2) hF.out s
  obtain ⟨T, e, -, he⟩ := exists_braiding_vectorModule 2 (by norm_num) s
    (by rw [hord]; exact typeAWeight_single_mem_alcove (by norm_num) (by norm_num)) h
  refine ⟨s, c, θ, T, e, hord, h, (he 1 0).trans ?_⟩
  norm_num

end TypeA

section EveryField

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k]

/-- The Hopf algebra structure of the definition has the values of the source over every field:
`Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,
`S E_i = -E_i K_i⁻¹` and `S F_i = -K_i F_i`. -/
theorem hopfAlgebra_values (hC : C.IsFiniteType) (ζ : kˣ) (i : I) (μ : I →₀ ℤ) :
    letI R := RootDatum.rootLattice C
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType R k ζ hC
    Coalgebra.comul (R := k) (RestrictedUq.K R k ζ μ) =
        RestrictedUq.K R k ζ μ ⊗ₜ[k] RestrictedUq.K R k ζ μ ∧
      Coalgebra.comul (R := k) (RestrictedUq.E R k ζ i 1) =
        RestrictedUq.E R k ζ i 1 ⊗ₜ[k] RestrictedUq.K R k ζ (R.root i) +
          1 ⊗ₜ[k] RestrictedUq.E R k ζ i 1 ∧
      Coalgebra.comul (R := k) (RestrictedUq.F R k ζ i 1) =
        RestrictedUq.F R k ζ i 1 ⊗ₜ[k] 1 +
          RestrictedUq.K R k ζ (-R.root i) ⊗ₜ[k] RestrictedUq.F R k ζ i 1 ∧
      HopfAlgebra.antipode k (RestrictedUq.E R k ζ i 1) =
        -(RestrictedUq.E R k ζ i 1 * RestrictedUq.K R k ζ (-R.root i)) ∧
      HopfAlgebra.antipode k (RestrictedUq.F R k ζ i 1) =
        -(RestrictedUq.K R k ζ (R.root i) * RestrictedUq.F R k ζ i 1) :=
  ⟨RestrictedUq.comul_K_ofIsFiniteType _ hC k ζ μ,
    RestrictedUq.comul_E_one_ofIsFiniteType _ hC k ζ i,
    RestrictedUq.comul_F_one_ofIsFiniteType _ hC k ζ i,
    RestrictedUq.antipode_E_one_ofIsFiniteType _ hC k ζ i,
    RestrictedUq.antipode_F_one_ofIsFiniteType _ hC k ζ i⟩

variable [DecidableEq I] (s : kˣ) [Fact C.IsFiniteType]

/-- Over a field of characteristic zero the definition speaks of the category of the tilting
modules `Tilting.isTilting` with its tensor products, duals and pivotal structure.  When `L` is the
determinant `D` of the Cartan matrix, its braiding is `QuantumGroup.RestrictedUq.braiding`. -/
theorem isRibbonStructure_iff_isTilting [Algebra ℚ k]
    (c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
    (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory) :
    IsRibbonStructure C s c θ ↔
      (∀ w : List I, C.IsLongestWord w → ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (c X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w) ∧
      ∀ X : (isTilting C (s ^ C.index)).FullSubcategory,
        θ.hom.app X = (ρ_ X).inv ≫ X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ (c X X).hom ▷ Xᘁ ≫
          (α_ X X Xᘁ).hom ≫ X ◁ ((pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) ≫ (ρ_ X).hom :=
  IsRibbonStructure.index_iff

attribute [local instance 2000] Bialgebra.toAlgebra

variable {L : ℤ} [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))]
  [hH : Fact (H =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ L) Fact.out)]
  {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L)))}
  [hT : Fact (T = IsRibbonStructure.tiltingModules C (s ^ L))]

/-- The ribbon structure exists over every field and for every root: for every Cartan datum of
finite type, every `L` such that `L (x, y)` is an integer for all weights `x`, `y`, and every unit
`s`, roots of unity included, in every characteristic. -/
theorem exists_isRibbonStructure_of_field (hL : 0 < L)
    (hD : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) :
    ∃ (c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory), IsRibbonStructure C s c θ :=
  FurtherTheory.TiltingRibbon.exists_isRibbonStructure_of_dvd ⟨hL, hD⟩

/-- Over every field and for every root the ribbon structure is unique: two families of isomorphisms
`X ⊗ Y ≅ Y ⊗ X` of tilting modules, each with an automorphism of the identity functor, that are
both the ribbon structure are equal, and so are the automorphisms. -/
theorem isRibbonStructure_unique_of_field
    (c₁ c₂ : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
    (θ₁ θ₂ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory)
    (h₁ : IsRibbonStructure C s c₁ θ₁) (h₂ : IsRibbonStructure C s c₂ θ₂) :
    c₁ = c₂ ∧ θ₁ = θ₂ := by
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  obtain rfl : c₁ = c₂ := funext fun X => funext fun Y => Iso.ext (ObjectProperty.hom_ext _
    (Hopf.FDRep.hom_ext ((h₁.hom_eq_crossingMap hw X Y).trans (h₂.hom_eq_crossingMap hw X Y).symm)))
  refine ⟨rfl, ?_⟩
  ext X : 3
  exact (h₁.2 X).trans (h₂.2 X).symm

/-- Over every field and for every root the data make the tilting modules a ribbon category: the
isomorphisms are the braiding of a braided category, natural and satisfying both hexagon laws, and
`θ` is a twist for it whose component at the dual of a module is the dual of its component at the
module. -/
theorem exists_braidedCategory_isRibbon_of_field {c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory} (h : IsRibbonStructure C s c θ) :
    letI := T.rightRigidFullSubcategory IsRibbonStructure.fact_rightDual.out
    ∃ b : BraidedCategory T.FullSubcategory,
      (∀ X Y, @BraidedCategory.braiding _ _ _ b X Y = c X Y) ∧
        @TensorCat.IsRibbon _ _ _ b _ θ :=
  FurtherTheory.TiltingRibbon.exists_braidedCategory_isRibbon h

end EveryField

section RankOneEveryField

variable {k : Type u} [Field k] (s : kˣ)

/-- The Hopf algebra structure of quantum `sl₂` at `q = s ^ 2`, over an arbitrary field. -/
noncomputable local instance hopfAlgebraTypeAOne :
    HopfAlgebra k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index)) :=
  RestrictedUq.hopfAlgebraOfIsFiniteType _ k _ Fact.out

local instance fact_hopfAlgebraTypeAOne : Fact (hopfAlgebraTypeAOne s =
    RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) Fact.out) :=
  ⟨rfl⟩

/-- The tilting modules of quantum `sl₂` at `q = s ^ 2`, over an arbitrary field. -/
abbrev tiltingModulesTypeAOne : ObjectProperty (Hopf.FDRep k (RestrictedUq
    (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index))) :=
  IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)

local instance fact_tiltingModulesTypeAOne : Fact (tiltingModulesTypeAOne s =
    IsRibbonStructure.tiltingModules (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) :=
  ⟨rfl⟩

/-- Over every field the natural module of quantum `sl₂`, the Weyl module of highest weight `1`, is
a tilting module. -/
theorem tiltingModules_natural : tiltingModulesTypeAOne s
    (rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1) := by
  have : Fact (@CartanDatum.IsFiniteType _ (CartanDatum.typeA 1) Unique.fintype) :=
    ⟨(Fact.out : (CartanDatum.typeA 1).IsFiniteType)⟩
  exact FurtherTheory.TiltingRibbon.tiltingModules_rankOneWeyl_one _ _

/-- The natural module of quantum `sl₂` over an arbitrary field, as an object of the category of
tilting modules. -/
noncomputable abbrev fieldNatural : (tiltingModulesTypeAOne s).FullSubcategory :=
  ⟨_, tiltingModules_natural s⟩

variable {c : ∀ X Y : (tiltingModulesTypeAOne s).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 (tiltingModulesTypeAOne s).FullSubcategory ≅
    𝟭 (tiltingModulesTypeAOne s).FullSubcategory}

/-- Over every field the twist of the ribbon structure at the natural module of quantum `sl₂` is
the scalar `s ^ 3 = q^(3/2)`. -/
theorem twist_app_fieldNatural (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (θ.hom.app (fieldNatural s)).hom.1 = (s : k) ^ 3 • LinearMap.id :=
  (FurtherTheory.TiltingRibbon.hom_app_val h (CartanDatum.isLongestWord_singleton _ 0)
    (fieldNatural s)).trans (RestrictedUq.twist_typeA_one_natural k s _ Nat.cast_one)

/-- Over every field the braiding `c` of the natural module of quantum `sl₂` with itself satisfies
`c ∘ c = (s - s⁻³) c + s⁻² 1`. -/
theorem braiding_fieldNatural_hecke (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (c (fieldNatural s) (fieldNatural s)).hom.hom.1 ∘ₗ
        (c (fieldNatural s) (fieldNatural s)).hom.hom.1 =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (c (fieldNatural s) (fieldNatural s)).hom.hom.1 +
        ((s⁻¹ : kˣ) : k) ^ 2 • LinearMap.id := by
  rw [h.hom_val (CartanDatum.isLongestWord_singleton _ 0) (fieldNatural s) (fieldNatural s)]
  exact RestrictedUq.braiding_typeA_one_natural_hecke k s _ Nat.cast_one

/-- In characteristic two at `s = 1` the tensor square of the natural module, a tilting module, is
indecomposable: its only idempotent endomorphisms are `0` and the identity. -/
theorem eq_zero_or_eq_id_of_idempotent_of_charP_two [CharP k 2]
    (e : fieldNatural (1 : kˣ) ⊗ fieldNatural 1 ⟶ fieldNatural 1 ⊗ fieldNatural 1)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 _ :=
  (FurtherTheory.TiltingRibbon.eq_zero_or_eq_id_of_idempotent_tensorSquare (CartanDatum.typeA 1)
    (Fact.out : (CartanDatum.typeA 1).IsFiniteType) _
    (by rw [one_zpow, one_pow, Units.val_one, one_pow, CharTwo.neg_eq]) e.hom
    (congrArg (fun f => f.hom) he)).imp (ObjectProperty.hom_ext _) (ObjectProperty.hom_ext _)

end RankOneEveryField

section RankZero

variable {I : Type v} [Fintype I] [DecidableEq I] [IsEmpty I] (C : CartanDatum I) {k : Type u}
  [Field k] [Algebra ℚ k] (s : kˣ) [Fact C.IsFiniteType]
  {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
    𝟭 (isTilting C (s ^ C.index)).FullSubcategory}

/-- In rank zero, where the restricted quantum group consists of the scalars and the modules
are the vector spaces, the braiding of the ribbon structure is the exchange of the factors. -/
theorem braiding_hom_val_of_isEmpty (h : IsRibbonStructure C s c θ)
    (X Y : (isTilting C (s ^ C.index)).FullSubcategory) :
    (c X Y).hom.hom.1 = (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap :=
  (h.hom_val (C.isLongestWord_of_isEmpty []) X Y).trans
    (RestrictedUq.braiding_of_isEmpty C s _ _ [])

/-- In rank zero the twist of the ribbon structure is the identity. -/
theorem eq_refl_of_isEmpty (h : IsRibbonStructure C s c θ) : θ = Iso.refl _ := by
  ext X
  apply Hopf.FDRep.hom_ext
  exact (twist_hom_val C s h (C.isLongestWord_of_isEmpty []) X).trans
    (RestrictedUq.twist_of_isEmpty C s _ [])

end RankZero

section RankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The natural module of quantum `sl₂` at `q = s ^ 2`, the Weyl module of highest weight `1`,
as an object of the category of tilting modules. -/
noncomputable abbrev natural :
    (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory :=
  ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
    isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k _ _ 1 rfl,
    isTilting_natural (CartanDatum.typeA 1) k _ _ Nat.cast_one⟩

variable {c : ∀ X Y : (isTilting (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
  {θ : 𝟭 (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory ≅
    𝟭 (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory}

/-- For quantum `sl₂` at `q = s ^ 2`, the twist of the ribbon structure at the natural module
is the scalar `s ^ 3 = q^(3/2)`, the value `q^(x, x + 2ρ)` at its highest weight, and not its
inverse. -/
theorem twist_app_natural (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (θ.hom.app (natural s)).hom.1 = (s : k) ^ 3 • LinearMap.id :=
  (twist_hom_val (CartanDatum.typeA 1) s h (CartanDatum.isLongestWord_singleton _ 0)
    (natural s)).trans (RestrictedUq.twist_typeA_one_natural k s _ Nat.cast_one)

/-- For quantum `sl₂` at `q = s ^ 2`, the braiding `c` of the ribbon structure of the natural
module with itself satisfies the Hecke relation `c ∘ c = (s - s⁻³) c + s⁻² 1`, that is
`(c - s) (c + s⁻³) = 0`: its eigenvalues are `s = q^(1/2)` and `-s⁻³ = -q^(-3/2)`, not their
inverses. -/
theorem braiding_natural_hecke (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (c (natural s) (natural s)).hom.hom.1 ∘ₗ (c (natural s) (natural s)).hom.hom.1 =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (c (natural s) (natural s)).hom.hom.1 +
        ((s⁻¹ : kˣ) : k) ^ 2 • LinearMap.id := by
  rw [h.hom_val (CartanDatum.isLongestWord_singleton _ 0) (natural s) (natural s)]
  exact RestrictedUq.braiding_typeA_one_natural_hecke k s _ Nat.cast_one

/-- For quantum `sl₂` at `q = s ^ 2`, the braiding of the ribbon structure multiplies `v₀ ⊗ v₀`,
for the highest weight vector `v₀` of the natural module, by `s = q^(1/2)`, the value `q^(x, x)`
of the diagonal factor, and not by its inverse. -/
theorem braiding_natural_hw_hw (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (c (natural s) (natural s)).hom.hom.1
        (WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) =
      (s : k) • (WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) := by
  rw [h.hom_val (CartanDatum.isLongestWord_singleton _ 0) (natural s) (natural s)]
  exact RestrictedUq.braiding_typeA_one_natural_hw_hw k s _ Nat.cast_one

/-- For quantum `sl₂` at `q = s ^ 2`, the braiding of the ribbon structure sends `v₁ ⊗ v₀` to
`s⁻¹ v₀ ⊗ v₁ + (s - s⁻³) v₁ ⊗ v₀`, the term `q^(1/2) (1 - q⁻²)` of the root vectors included,
and `v₀ ⊗ v₁` to `s⁻¹ v₁ ⊗ v₀` alone. -/
theorem braiding_natural_mixed (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ) :
    (c (natural s) (natural s)).hom.hom.1
        (WeylModule.lowVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) =
      ((s⁻¹ : kˣ) : k) • (WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.lowVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) +
        ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (WeylModule.lowVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ∧
    (c (natural s) (natural s)).hom.hom.1
        (WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.lowVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) =
      ((s⁻¹ : kˣ) : k) • (WeylModule.lowVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[k]
          WeylModule.highestWeightVector (CartanDatum.typeA 1) k
            (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) := by
  rw [h.hom_val (CartanDatum.isLongestWord_singleton _ 0) (natural s) (natural s)]
  exact ⟨RestrictedUq.braiding_typeA_one_natural_low_hw k s _ Nat.cast_one,
    RestrictedUq.braiding_typeA_one_natural_hw_low k s _ Nat.cast_one⟩

/-- For quantum `sl₂` at `q = s ^ 2` with `q ≠ 1`, the braiding of the ribbon structure is no
symmetry: applied twice to the natural module with itself it is not the identity. -/
theorem doubleBraiding_natural_ne_id (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ)
    (hs : (s : k) ^ 2 ≠ 1) :
    (c (natural s) (natural s)).hom.hom.1 ∘ₗ (c (natural s) (natural s)).hom.hom.1 ≠
      LinearMap.id := fun e => by
  let v : (natural s).obj.V := WeylModule.highestWeightVector (CartanDatum.typeA 1) k
    (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))
  have hb : (c (natural s) (natural s)).hom.hom.1 (v ⊗ₜ[k] v) = (s : k) • (v ⊗ₜ[k] v) :=
    braiding_natural_hw_hw s h
  have e' : (c (natural s) (natural s)).hom.hom.1
      ((c (natural s) (natural s)).hom.hom.1 (v ⊗ₜ[k] v)) = v ⊗ₜ[k] v :=
    LinearMap.congr_fun e (v ⊗ₜ[k] v)
  rw [hb, map_smul, hb, smul_smul, ← sq] at e'
  have h1 : ((s : k) ^ 2 - 1) • (v ⊗ₜ[k] v) = 0 := by rw [sub_smul, one_smul, e', sub_self]
  let φ : TensorProduct k (natural s).obj.V (natural s).obj.V →ₗ[k] k :=
    WeylModule.naturalTensorCoord (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one 0 0
  have hv : φ (v ⊗ₜ[k] v) = 1 := by
    refine (WeylModule.naturalTensorCoord_tmul _ k _ _ Nat.cast_one 0 0 _ _).trans ?_
    rw [WeylModule.naturalCoord_highestWeightVector]
    simp
  have h2 := congrArg φ h1
  rw [map_smul, hv, map_zero, smul_eq_mul, mul_one] at h2
  exact sub_ne_zero.2 hs h2

/-- The quantum dimension of the natural module of quantum `sl₂`: the coevaluation followed by
the map that closes the twist is `[2]_q = q + q⁻¹`, the trace of `K_{2ρ}`. -/
theorem quantumDim_natural :
    ((η_ (natural s) (natural s)ᘁ) ≫ (pivotalIso (natural s)).hom ▷ (natural s)ᘁ ≫
        ε_ (natural s)ᘁ ((natural s)ᘁ)ᘁ).hom.1 (1 : k) =
      qInt (s ^ (CartanDatum.typeA 1).index) (((1 : ℕ) : ℤ) + 1) := by
  let b := Module.finBasis k (natural s).obj.V
  change ((pivotalIso (natural s)).hom ▷ (natural s)ᘁ ≫ ε_ (natural s)ᘁ ((natural s)ᘁ)ᘁ).hom.1
    ((η_ (natural s) (natural s)ᘁ).hom.1 (1 : k)) = _
  rw [coevaluation_apply_one (CartanDatum.typeA 1) _ (natural s) b, map_sum]
  have h := quantumTrace_K_twoRho_typeA_one (s ^ (CartanDatum.typeA 1).index)
    (natural s).obj (𝟙 (natural s).obj)
  have e := (h.trans (congrArg (LinearMap.trace k _) (LinearMap.comp_id _))).trans
    (trace_antipode_K_twoRho_rankOneWeyl (s ^ (CartanDatum.typeA 1).index) 1)
  rw [Hopf.quantumTraceB] at e
  rw [← e, LinearMap.trace_eq_matrix_trace k b]
  exact Finset.sum_congr rfl fun j _ => (LinearMap.toMatrix_apply b b _ j j).symm

/-- For quantum `sl₂` at `q = s ^ 2`, the twist of the ribbon structure multiplies a vector of
weight `x` of a tilting module that the divided powers `E^(t)`, `t ≠ 0`, kill by
`s ^ (x (x + 2)) = q^(x, x + 2ρ)`. -/
theorem twist_app_apply_of_highestWeight (h : IsRibbonStructure (CartanDatum.typeA 1) s c θ)
    (X : (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory)
    {x : Fin 1 → ℤ} {v : X.obj.V} (hv : v ∈ RestrictedUq.weightSpace X.obj.ρ x)
    (hE : ∀ t, t ≠ 0 → X.obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) 0 t) v = 0) :
    (θ.hom.app X).hom.1 v = ((s ^ (x 0 * (x 0 + 2)) : kˣ) : k) • v := by
  rw [twist_hom_val (CartanDatum.typeA 1) s h (CartanDatum.isLongestWord_singleton _ 0) X]
  exact RestrictedUq.twist_typeA_one_apply_of_highestWeight s X.property.1 hv hE

/-- For quantum `sl₂` at `q = s ^ 2` with `s ^ 3 ≠ 1`, the identity automorphism of the
identity functor is not the twist of the ribbon structure, for any braiding: at the natural
module, which is not zero, the twist is the scalar `s ^ 3`. -/
theorem not_isRibbonStructure_refl (hs : (s : k) ^ 3 ≠ 1) :
    ¬ IsRibbonStructure (CartanDatum.typeA 1) s c (Iso.refl _) := fun h => by
  have e := twist_app_natural s h
  have : Nontrivial (natural s).obj.V := nontrivial_rankOneWeyl _ _ 1
  obtain ⟨v, hv⟩ := exists_ne (0 : (natural s).obj.V)
  have e' : v = (s : k) ^ 3 • v := congrFun (congrArg DFunLike.coe e) v
  have h1 : (1 - (s : k) ^ 3) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact e'
  exact hv ((smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hs)))

end RankOne

section RankOneExistence

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- Quantum `sl₂` has the ribbon structure on its tilting modules at `q = s ^ 2`, for every unit
`s`, roots of unity included. -/
theorem exists_isRibbonStructure_typeA_one (s : kˣ) :
    ∃ (c : ∀ X Y : (isTilting (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
      (θ : 𝟭 (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory ≅
        𝟭 (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory),
      IsRibbonStructure (CartanDatum.typeA 1) s c θ := by
  obtain ⟨c, θ, h, -⟩ := exists_isRibbonStructure (CartanDatum.typeA 1) Fact.out s
  exact ⟨c, θ, h⟩

end RankOneExistence

end RibbonStructureSanity

end Tilting
