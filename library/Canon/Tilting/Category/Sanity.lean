import Canon.Tilting.Category
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneSummandDual
import Canon.Lemmas.Tilting.RankOneParity
import Canon.Lemmas.Tilting.RankOneUnique
import Canon.Lemmas.Tilting.RankOneSquare
import Canon.Lemmas.Tilting.RankOneSquareExact
import Canon.Lemmas.Tilting.RankOneExistence
import Canon.Lemmas.Tilting.RankOneAndersen
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.Tilting.PivotalInverse
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.Tilting.General.Existence
import Mathlib.Data.Complex.Basic

/-!
# Tests for the category of tilting modules

General properties of tilting modules of the restricted quantum group, which hold at every value
of the parameter: the zero module is tilting, tilting modules are closed under isomorphisms and
direct sums, an indecomposable tilting module is not zero and is not the direct sum of a nonzero
module with itself, and for a Cartan datum of finite type its highest weight is determined by
the module and is maximal among its weights; every dominant weight is one.

Examples: in rank one the unit object, the trivial representation, is the indecomposable
tilting module of highest weight `0`, at every value of the parameter, and of no other highest
weight; the natural module, the Weyl module of highest weight `1`, is the indecomposable
tilting module of highest weight `1`, at every value of the parameter, and it is not one of
highest weight `-1`, its lowest weight; more generally the Weyl module of highest weight `n` is
the indecomposable tilting module of highest weight `n` when the quantum factorial `[n]!` does
not vanish, as it is for `n < ℓ` when `ξ_i ^ 2` has order `ℓ`; the Weyl module of highest
weight `2` is not a tilting module at a parameter `ξ` with `ξ_i ^ 2 = -1`, for instance at the
complex number `i` in type `A₁`, since it has no dual Weyl filtration, and neither is its dual,
which has a dual Weyl filtration and no Weyl filtration; a sign representation in
which some `K_i` acts by `-1` is not a tilting module when `-1` is not a power of the
parameter.

For a Cartan datum of finite type the dual of a tilting module is a tilting module, so the
closure under duals that the duals and the pivotal structure of the category ask for holds; and
a representation of type 1 is a tilting module exactly when it and its dual both have Weyl
filtrations.
In rank one the tensor product of two tilting modules is a tilting module, at every value of
the parameter, so the tilting modules form a monoidal subcategory; the tensor square of the
natural module is a tilting module.  In rank one a direct sum of two representations is a
tilting module if and only if both summands are: direct summands of tilting modules are tilting
modules, and no direct sum with the Weyl module of highest weight `2` is a tilting module at a
parameter with `ξ_i ^ 2 = -1`.

For a Cartan datum of finite type the pivotal isomorphism of a finite-dimensional
representation sends `m` to the evaluation at `K_{2ρ} m`, its right and left traces are the
quantum traces at `K_{2ρ}` and at its inverse, and the dimension is the trace of the inverse of
`K_{2ρ}`.  In type `A₁`, a datum of finite type, `K_{2ρ}` is `K_α`, a pivotal element at every
value of the parameter; its inverse `K_{-2ρ}` is a pivotal element exactly when `ξ ^ 4 = 1`;
the pivotal isomorphism of the natural module sends the lowest weight vector to `ξ⁻¹` times the
evaluation at it; and the dimension of the Weyl module of highest weight `n` is the quantum
integer `[n + 1]`, which is `ξ + ξ⁻¹` for the natural module.
When `ξ ^ 2` has order `ℓ ≥ 2` and `n < ℓ`, this dimension
is not zero exactly when `n` lies in the alcove at `ℓ`, that is, for `n ≤ ℓ - 2`: the criterion
of Andersen in the smallest case.  At the complex number `i` the natural module has dimension
`0`.  On the full subcategory on a class of representations closed under tensor products and
duals, such as the tilting modules when they are, the pivotal isomorphisms, traces and
dimensions are those of the underlying representations: the pivotal isomorphism is the
evaluation at `K_{2ρ} m`.  The class of all representations gives the pivotal structure of
`K_{2ρ}` on every representation back, and the finite sums of weight spaces, the modules of the
source, are such a class, which contains the tilting modules.

Such a subcategory is rigid.  The right dual of an object is the dual representation, on which
the quantum group acts through the antipode; its evaluation is `φ ⊗ m ↦ φ m` and its
coevaluation corresponds to the identity map; the mate of a morphism is the mate of the
underlying one; and these right duals are the ones that the general construction on full
monoidal subcategories gives.  The left dual of an object is the same dual representation,
whose evaluation sends `m ⊗ φ` to `φ (K_{2ρ} m)`; the left dual of a tensor product is
isomorphic to the tensor product of the left duals in the opposite order; the left trace, the
right trace and the dimension are the composites formed with the coevaluations and the
evaluations of the two duals.  On the class of all representations the right duals are the
duals of the representations.  In rank one the tilting modules are such a class at every value
of the parameter, and the right dual of the natural module is its dual representation, a
tilting module again.  In type `A₁` the left dual of a tilting module is a tilting module, the
evaluation of the left dual of the natural module sends `v ⊗ φ` to `ξ⁻¹ φ v` for the lowest
weight vector `v`, and for `ξ ≠ 1` the pairing `v ⊗ φ ↦ φ v`, without `K_{2ρ}`, is not that
evaluation.  At a parameter with `ξ ^ 2 = -1`, where the inverse `K_{-2ρ}` is a pivotal element
too and multiplies `v` by `ξ`, the pivotal isomorphism of the natural module sends `v` to `-ξ`
times the evaluation at `v`, and the evaluation of its left dual sends `v ⊗ φ` to `-ξ φ v`.
The finite sums of weight spaces, the modules of the source, form such a rigid category.  Closure under duals is a condition: in rank one, where `ξ_i ^ 2 = -1`, the
representations of type 1 with a Weyl filtration contain the Weyl module of highest weight `2`
but not its dual, so that the duals cannot be given on that class.

Maximal and highest weights, in rank one: the weights of an indecomposable representation of
type 1 differ by even integers, so a weight with no weight above it is the greatest weight; an
indecomposable tilting module of highest weight `x` is therefore the same as a nonzero
indecomposable tilting module with a vector of maximal weight `x`, the wording of the source.

Extensions, in rank one and at every value of the parameter: a short exact sequence of
finite-dimensional representations whose outer terms are tilting modules and whose middle term
is of type 1 splits, that is, the first extension group of two tilting modules vanishes (from
Lemma 6 of the source).

Uniqueness, in rank one and at every value of the parameter: two indecomposable tilting modules
of the same highest weight are isomorphic (Proposition 4 of the source), also when the weight
is only known to be maximal in each.  So when the quantum factorial `[n]!` does not vanish the
indecomposable tilting modules of highest weight `n` are exactly the representations isomorphic
to the Weyl module of highest weight `n`, and those of highest weight `0` are exactly the
representations isomorphic to the unit object.  A nonzero tilting module with no idempotent
endomorphisms but `0` and `1` is an indecomposable tilting module of highest weight `x` for
exactly one `x`, and every tilting module is a direct sum of indecomposable tilting modules,
stated as an induction principle (Corollary 5 of the source).  At a parameter with
`ξ_i ^ 2 = -1`, where the Weyl module of highest weight `2` is not a tilting module, the tensor
square of the natural module is an indecomposable tilting module of highest weight `2`, and the
indecomposable tilting modules of highest weight `2` are the representations isomorphic to it;
no Weyl module is one there, and at the other parameters the tensor square is not one.

Existence, in rank one and at every value of the parameter: there is an indecomposable tilting
module of highest weight `x` exactly when `x` is dominant.

The tensor square of the natural module of type `A₁` has dimension `(ξ + ξ⁻¹) ^ 2`.  At a
parameter with `ξ ^ 2 = -1`, where `ℓ = 2`, it is the indecomposable tilting module of highest
weight `2`, a weight outside the alcove, and its dimension is zero, as in the criterion of
Andersen.

The criterion of Andersen for quantum `sl₂`, at every parameter with `ξ ^ 2` of order `ℓ ≥ 2`:
for every dominant weight there is an indecomposable tilting module of that highest weight; its
dimension in the category of tilting modules is not zero exactly when the weight lies in the
alcove at `ℓ`; and outside the alcove it is negligible: its identity lies in the tensor ideal
of negligible morphisms of the tilting modules, and every endomorphism of it has left and right
trace zero.
-/

namespace Tilting.CategorySanity

universe u

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The zero representation is a tilting module. -/
theorem isTilting_of_subsingleton
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) [Subsingleton M.V] :
    isTilting C ζ M := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  exact ⟨Subsingleton.elim _ _, hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩

/-- A representation isomorphic to a tilting module is a tilting module. -/
theorem isTilting_of_iso {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (e : M ≅ N) (h : isTilting C ζ M) : isTilting C ζ N := by
  obtain ⟨h1, h2, h3⟩ := h
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  refine ⟨?_, ?_, ?_⟩
  · exact h1.of_surjective e.hom.2 (Hopf.FDRep.linearEquivOfIso e).surjective
  · exact HasFiltration.of_linearEquiv
      (Hopf.FDRep.isRepHom_linearEquivOfIso e).toLinearEquiv h2
  · exact HasFiltration.of_linearEquiv
      (Hopf.FDRep.isRepHom_linearEquivOfIso e).toLinearEquiv h3

/-- The direct sum of two tilting modules is a tilting module. -/
theorem isTilting_prod {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) : isTilting C ζ (Hopf.FDRep.prod M N) := by
  obtain ⟨h1, h2, h3⟩ := hM
  obtain ⟨h1', h2', h3'⟩ := hN
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Hopf.FDRep.prod M N).V :=
    Module.compHom (M.V × N.V) (Hopf.prodRep M.ρ N.ρ).toRingHom
  refine ⟨h1.prod h1', ?_, ?_⟩
  · exact HasFiltration.of_linearEquiv (Hopf.prodRepLinearEquiv M.ρ N.ρ)
      (HasFiltration.prod h2 h2')
  · exact HasFiltration.of_linearEquiv (Hopf.prodRepLinearEquiv M.ρ N.ρ)
      (HasFiltration.prod h3 h3')

section Indecomposable

/-- The zero representation is not an indecomposable tilting module. -/
theorem not_isIndecomposableTilting_of_subsingleton (x : I → ℤ)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) [Subsingleton M.V] :
    ¬ IsIndecomposableTilting C ζ x M :=
  fun h => not_nontrivial M.V h.2.1.1

/-- For a Cartan datum of finite type the highest weight of an indecomposable tilting module is
determined by the module. -/
theorem eq_of_isIndecomposableTilting [Fintype I] (hC : C.IsFiniteType) {x y : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hx : IsIndecomposableTilting C ζ x M) (hy : IsIndecomposableTilting C ζ y M) : x = y := by
  obtain ⟨β, hβ, h1⟩ := C.mem_closure_range_simpleRoot_iff.1 (hx.2.2.2 y hy.2.2.1)
  obtain ⟨γ, hγ, h2⟩ := C.mem_closure_range_simpleRoot_iff.1 (hy.2.2.2 x hx.2.2.1)
  have h0 : C.toWeight β + C.toWeight γ = 0 := by rw [← h1, ← h2]; abel
  have := (C.eq_zero_of_toWeight_add_eq_zero hC hβ hγ h0).1
  rw [this, C.toWeight_zero] at h1
  exact sub_eq_zero.1 h1

/-- For a Cartan datum of finite type the highest weight `x` of an indecomposable tilting module
is maximal among its weights: a weight of the module that is `x` plus a sum of simple roots is
`x` itself. -/
theorem eq_of_isIndecomposableTilting_of_sub_mem_closure [Fintype I] (hC : C.IsFiniteType)
    {x y : I → ℤ} {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hx : IsIndecomposableTilting C ζ x M) (hy : RestrictedUq.weightSpace M.ρ y ≠ ⊥)
    (hyx : y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : y = x := by
  obtain ⟨β, hβ, h1⟩ := C.mem_closure_range_simpleRoot_iff.1 (hx.2.2.2 y hy)
  obtain ⟨γ, hγ, h2⟩ := C.mem_closure_range_simpleRoot_iff.1 hyx
  have h0 : C.toWeight β + C.toWeight γ = 0 := by rw [← h1, ← h2]; abel
  have := (C.eq_zero_of_toWeight_add_eq_zero hC hβ hγ h0).2
  rw [this, C.toWeight_zero] at h2
  exact sub_eq_zero.1 h2

/-- The direct sum of a nonzero representation with itself is not an indecomposable tilting
module: the projection onto the first summand is an idempotent other than `0` and `1`. -/
theorem not_isIndecomposableTilting_prod_self (x : I → ℤ)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) [Nontrivial M.V] :
    ¬ IsIndecomposableTilting C ζ x (Hopf.FDRep.prod M M) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  rcases h.2.1.2 (Hopf.FDRep.prodFst M M) (Hopf.FDRep.hom_ext (by
    refine LinearMap.ext fun p => ?_
    rfl)) with h0 | h1
  · have := LinearMap.congr_fun (congrArg Subtype.val h0) (v, 0)
    exact hv (congrArg Prod.fst this)
  · have := LinearMap.congr_fun (congrArg Subtype.val h1) (0, v)
    exact hv (congrArg Prod.snd this).symm

/-- A representation isomorphic to an indecomposable tilting module of highest weight `x` is
one. -/
theorem isIndecomposableTilting_of_iso {x : I → ℤ}
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (e : M ≅ N)
    (h : IsIndecomposableTilting C ζ x M) : IsIndecomposableTilting C ζ x N := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have hmap : ∀ y : I → ℤ, RestrictedUq.weightSpace N.ρ y ≠ ⊥ →
      RestrictedUq.weightSpace M.ρ y ≠ ⊥ := by
    intro y hy h0
    obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hy
    have hmem : (Hopf.FDRep.linearEquivOfIso e.symm) n ∈ RestrictedUq.weightSpace M.ρ y :=
      RestrictedUq.map_weightSpace_le e.inv.2 y ⟨n, hn, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    exact hn0 ((Hopf.FDRep.linearEquivOfIso e.symm).map_eq_zero_iff.1 hmem)
  refine ⟨isTilting_of_iso C ζ e h1, ⟨?_, ?_⟩, ?_, fun y hy => h5 y (hmap y hy)⟩
  · have := h2
    exact (Hopf.FDRep.linearEquivOfIso e).injective.nontrivial
  · intro f hf
    have hidem : (e.hom ≫ f ≫ e.inv) ≫ (e.hom ≫ f ≫ e.inv) = e.hom ≫ f ≫ e.inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hf]
    rcases h3 _ hidem with h0 | h1
    · left
      have : f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by simp
      rw [this, h0]
      simp
    · right
      have : f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by simp
      rw [this, h1]
      simp
  · intro h0
    obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 h4
    have hmem : (Hopf.FDRep.linearEquivOfIso e) m ∈ RestrictedUq.weightSpace N.ρ x :=
      RestrictedUq.map_weightSpace_le e.hom.2 x ⟨m, hm, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    exact hm0 ((Hopf.FDRep.linearEquivOfIso e).map_eq_zero_iff.1 hmem)

end Indecomposable

section Unit

/-- For every Cartan datum the unit object, the trivial representation, is a tilting module: it
is the Weyl module of highest weight `0` and also its dual. -/
theorem isTilting_unit :
    isTilting C ζ (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  ⟨isTypeOne_trivialRep C k ζ, isTilting_trivialRep C k ζ⟩

/-- The unit object is an indecomposable tilting module of highest weight `0`, for every Cartan
datum and at every value of the parameter. -/
theorem isIndecomposableTilting_unit :
    IsIndecomposableTilting C ζ 0
      (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) := by
  refine ⟨isTilting_unit C ζ, ⟨(inferInstance : Nontrivial k), fun e he => ?_⟩, ?_,
    fun y hy => ?_⟩
  · have h1 := Hopf.FDRep.unit_end_val e
    have hc : e.1 (1 : k) * e.1 (1 : k) = e.1 (1 : k) := by
      have h2 := LinearMap.congr_fun (congrArg Subtype.val he) (1 : k)
      rw [Hopf.FDRep.comp_val, LinearMap.comp_apply] at h2
      have h3 : e.1 (e.1 (1 : k)) = e.1 (1 : k) * e.1 (1 : k) := by
        conv_lhs => rw [← mul_one (e.1 (1 : k)), ← smul_eq_mul, map_smul, smul_eq_mul]
      rw [← h3]
      exact h2
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h0 | h0
    · left
      rw [h1, h0, zero_smul]
    · right
      rw [h1, h0, one_smul]
  · exact fun h => top_ne_bot ((weightSpace_trivialRep_zero C k ζ).symm.trans h)
  · rw [eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy, sub_zero]
    exact zero_mem _

/-- The unit object is not an indecomposable tilting module of a highest weight other than
`0`. -/
theorem not_isIndecomposableTilting_unit {x : I → ℤ} (hx : x ≠ 0) :
    ¬ IsIndecomposableTilting C ζ x
      (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  fun h => hx (eq_zero_of_weightSpace_trivialRep_ne_bot C ζ h.2.2.1)

end Unit

section Dual

/-- For a Cartan datum of finite type the tilting modules are closed under duals: the dual of a
tilting module, the dual space on which the restricted quantum group acts through the antipode,
is of type 1 and has a Weyl filtration and a dual Weyl filtration. -/
theorem isTilting_rightDual [Fintype I] (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (h : isTilting C ζ M) :
    isTilting C ζ Mᘁ :=
  ⟨RestrictedUq.IsTypeOne.dualRep h.1, isTilting_dualRep C ζ M.ρ hC h.2⟩

/-- For a Cartan datum of finite type a representation is a tilting module exactly when it is
of type 1 and both it and its dual representation have Weyl filtrations: a dual Weyl filtration
of a module amounts to a Weyl filtration of its dual. -/
theorem isTilting_iff_hasWeylFiltration_rightDual [Fintype I] (hC : C.IsFiniteType)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    isTilting C ζ M ↔ RestrictedUq.IsTypeOne M.ρ ∧
      (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
          Module.compHom M.V M.ρ.toRingHom;
        HasWeylFiltration C k ζ M.V) ∧
      (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Mᘁ).V :=
          Module.compHom (Mᘁ).V (Mᘁ).ρ.toRingHom;
        HasWeylFiltration C k ζ (Mᘁ).V) :=
  and_congr_right fun _ => and_congr_right fun _ =>
    hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ M.ρ hC

/-- For a Cartan datum of finite type, the closure under duals that the duals and the pivotal
structure of the category of tilting modules ask for holds. -/
theorem fact_isTilting_rightDual [Fintype I] (hC : C.IsFiniteType) :
    Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
  ⟨fun _ h => isTilting_rightDual C ζ hC h⟩

end Dual

section Existence

/-- For a Cartan datum of finite type, at every value of the parameter, every dominant weight is the
highest weight of an indecomposable tilting module.  The weights of the module for a fundamental
weight differ from it by simple roots, the columns of the Cartan matrix; in type `B₂` its rows
generate another lattice. -/
theorem exists_isIndecomposableTilting [Fintype I] (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x M :=
  exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC hx

end Existence

section TypeATwo

/-- In type `A₂`, at every value of the parameter, there is an indecomposable tilting module of
highest weight the first fundamental weight `ω₁ = (1, 0)`. Its weight `ω₁ - α₁ = (-1, 1)` is
below `ω₁` in the order by sums of simple roots, though not coordinatewise. -/
theorem exists_isIndecomposableTilting_typeA_two (ζ : kˣ) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) k ζ),
      IsIndecomposableTilting (CartanDatum.typeA 2) ζ ![1, 0] M :=
  exists_isIndecomposableTilting_of_isDominant_of_isFiniteType (CartanDatum.typeA 2) ζ
    (CartanDatum.isFiniteType_typeA 2) (by decide)

end TypeATwo

section Natural

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one the natural module, the Weyl module of highest weight `1`, is a tilting module,
at every value of the parameter: it is of type 1, it is a Weyl module, and it is isomorphic to
its own dual by an invariant pairing. -/
theorem isTilting_rankOneWeyl_one : isTilting D ξ (rankOneWeyl D ξ 1) :=
  ⟨isTypeOne_weylModule_of_unique D F ξ _ 1 rfl, isTilting_natural D F ξ _ Nat.cast_one⟩

/-- In rank one the natural module is an indecomposable tilting module of highest weight `1`,
the fundamental weight, at every value of the parameter: its endomorphisms are the scalars, and
its weights are `1` and `-1 = 1 - α`. -/
theorem isIndecomposableTilting_rankOneWeyl_one :
    IsIndecomposableTilting D ξ (fun _ => 1) (rankOneWeyl D ξ 1) := by
  refine ⟨isTilting_rankOneWeyl_one D ξ, ⟨nontrivial_rankOneWeyl D ξ 1, fun e he => ?_⟩, ?_,
    fun y hy => ?_⟩
  · rcases eq_zero_or_eq_id_of_isRepHom_natural D F ξ _ Nat.cast_one e.2
      (congrArg Subtype.val he) with h | h
    · exact Or.inl (Hopf.FDRep.hom_ext h)
    · exact Or.inr (Hopf.FDRep.hom_ext h)
  · exact weightSpace_natural_ne_bot D F ξ _ Nat.cast_one
  · rcases weight_natural_eq_or D F ξ _ Nat.cast_one hy with h | h
    · have hy1 : y = fun _ => 1 := funext fun i => by rw [Unique.eq_default i, h]
      rw [hy1, sub_self]
      exact zero_mem _
    · have hy1 : (fun _ => 1 : J → ℤ) - y = D.simpleRoot default := by
        rw [simpleRoot_of_unique]
        funext i
        rw [Pi.sub_apply, Unique.eq_default i, h]
        norm_num
      rw [hy1]
      exact AddSubmonoid.subset_closure (Set.mem_range_self _)

/-- The natural module is not an indecomposable tilting module of highest weight `-1`: that is
its lowest weight, and the weight `1` is not `-1` minus a sum of simple roots. -/
theorem not_isIndecomposableTilting_rankOneWeyl_one_neg :
    ¬ IsIndecomposableTilting D ξ (fun _ => -1) (rankOneWeyl D ξ 1) := by
  intro h
  have h1 := nonneg_of_mem_closure_simpleRoot D
    (h.2.2.2 (fun _ => 1) (weightSpace_natural_ne_bot D F ξ _ Nat.cast_one))
  norm_num at h1

/-- In rank one the Weyl module of highest weight `n` is a tilting module when the quantum
factorial `[n]!` at `ξ_i` is not zero, as it is for `n < ℓ` when `ξ_i ^ 2` has order `ℓ`: it is
of type 1, it is a Weyl module, and it is isomorphic to its own dual by an invariant pairing. -/
theorem isTilting_rankOneWeyl (n : ℕ) (h : qFactorial (ξ ^ D.d default) n ≠ 0) :
    isTilting D ξ (rankOneWeyl D ξ n) :=
  ⟨isTypeOne_weylModule_of_unique D F ξ _ n rfl,
    isTilting_weylModule_of_qFactorial_ne_zero D F ξ _ n rfl h⟩

/-- In rank one the Weyl module of highest weight `n` is the indecomposable tilting module of
highest weight `n` when the quantum factorial `[n]!` at `ξ_i` is not zero: its endomorphisms
are the scalars, and its weights are `n, n - 2, …, -n`, each of them `n` minus a multiple of
the simple root. -/
theorem isIndecomposableTilting_rankOneWeyl (n : ℕ) (h : qFactorial (ξ ^ D.d default) n ≠ 0) :
    IsIndecomposableTilting D ξ (fun _ => (n : ℤ)) (rankOneWeyl D ξ n) := by
  refine ⟨isTilting_rankOneWeyl D ξ n h, ⟨nontrivial_rankOneWeyl D ξ n, fun e he => ?_⟩, ?_,
    fun y hy => ?_⟩
  · rcases eq_zero_or_eq_id_of_isRepHom_weylModule D F ξ _ n rfl e.2
      (congrArg Subtype.val he) with h | h
    · exact Or.inl (Hopf.FDRep.hom_ext h)
    · exact Or.inr (Hopf.FDRep.hom_ext h)
  · have h0 := weightSpace_weylModule_ne_bot D F ξ (fun _ => (n : ℤ)) n rfl 0
    have e0 : (fun _ => (n : ℤ) - 2 * (((0 : Fin (n + 1)) : ℕ) : ℤ) : J → ℤ) =
        fun _ => (n : ℤ) := by
      funext i
      simp
    rw [e0] at h0
    exact h0
  · obtain ⟨j, hj⟩ :=
      exists_eq_of_weightSpace_weylModule_ne_bot D F ξ (fun _ => (n : ℤ)) n rfl hy
    have hy1 : (fun _ => (n : ℤ) : J → ℤ) - y = (j : ℕ) • D.simpleRoot default := by
      rw [simpleRoot_of_unique]
      funext i
      rw [Pi.sub_apply, Unique.eq_default i, hj, Pi.smul_apply, nsmul_eq_mul]
      ring
    rw [hy1]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self _)) _

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, the Weyl module of highest weight `2` is
not a tilting module: it is of type 1 and it is a Weyl module, but it has no dual Weyl
filtration. -/
theorem not_isTilting_rankOneWeyl_two (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    ¬ isTilting D ξ (rankOneWeyl D ξ 2) :=
  fun h => not_isTilting_weylModule_two D F ξ _ Nat.cast_ofNat hξ h.2

/-- For the quantum group of type `A₁` over the complex numbers at the fourth root of unity
`i`, the Weyl module of highest weight `2` is not a tilting module. -/
theorem not_isTilting_rankOneWeyl_two_complex :
    ¬ isTilting (CartanDatum.typeA 1) (Units.mk0 Complex.I Complex.I_ne_zero)
      (rankOneWeyl (CartanDatum.typeA 1) (Units.mk0 Complex.I Complex.I_ne_zero) 2) :=
  not_isTilting_rankOneWeyl_two _ _ (by
    change (Complex.I ^ 1) ^ 2 = -1
    rw [pow_one, Complex.I_sq])

/-- In rank one, for a datum of finite type and at a parameter with `ξ_i ^ 2 = -1`, the dual of
the Weyl module of highest weight `2` is not a tilting module: it is of type 1 and it has a dual
Weyl filtration, but it has no Weyl filtration, as its dual, the Weyl module again, would then
have a dual Weyl filtration. -/
theorem not_isTilting_rightDual_rankOneWeyl_two (hD : D.IsFiniteType)
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    ¬ isTilting D ξ (rankOneWeyl D ξ 2)ᘁ := fun h =>
  haveI : Fact D.IsFiniteType := ⟨hD⟩
  not_isTilting_rankOneWeyl_two D ξ hξ
    (isTilting_of_iso D ξ (PivotalCategoryB.pivotalIso (rankOneWeyl D ξ 2)).symm
      (isTilting_rightDual D ξ hD h))

/-- For the quantum group of type `A₁` over the complex numbers at the fourth root of unity
`i`, the dual of the Weyl module of highest weight `2` is not a tilting module. -/
theorem not_isTilting_rightDual_rankOneWeyl_two_complex :
    ¬ isTilting (CartanDatum.typeA 1) (Units.mk0 Complex.I Complex.I_ne_zero)
      (rankOneWeyl (CartanDatum.typeA 1) (Units.mk0 Complex.I Complex.I_ne_zero) 2)ᘁ :=
  not_isTilting_rightDual_rankOneWeyl_two _ _ CartanDatum.isFiniteType_typeA_one (by
    change (Complex.I ^ 1) ^ 2 = -1
    rw [pow_one, Complex.I_sq])

end Natural

section Sign

/-- The one-dimensional representation of the restricted quantum group given by the sign
character of an additive map `s` on the root lattice: `K_μ` acts by `(-1) ^ s μ` and the
divided powers `E_i^(n)`, `F_i^(n)`, `n ≠ 0`, act by zero. -/
noncomputable abbrev signRep (s : (I →₀ ℤ) →+ ℤ) :
    Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ) where
  V := k
  ρ := (Algebra.lmul k k).comp (RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s)

/-- Something that is not a tilting module: when `-1` is not a power of `ζ`, as for `ζ = 1` or
for a root of unity of odd order, a sign representation in which some `K_i` acts by `-1` has no
weights, so it is not of type 1. -/
theorem not_isTilting_signRep (hζ : ∀ m : ℤ, ((ζ ^ m : kˣ) : k) ≠ -1) (s : (I →₀ ℤ) →+ ℤ) (i : I)
    (hs : Odd (s ((RootDatum.rootLattice C).root i))) : ¬ isTilting C ζ (signRep C ζ s) := by
  intro h
  have h1 : RestrictedUq.IsTypeOne (signRep C ζ s).ρ := h.1
  have h2 : ∃ y : I → ℤ, RestrictedUq.weightSpace (signRep C ζ s).ρ y ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    have : (⨆ y : I → ℤ, RestrictedUq.weightSpace (signRep C ζ s).ρ y) = ⊥ := by
      simp [hcon]
    rw [RestrictedUq.IsTypeOne, this] at h1
    exact bot_ne_top h1
  obtain ⟨y, hy⟩ := h2
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
  have h3 := (hv i).1
  change RestrictedUq.signHom (RootDatum.rootLattice C) k ζ s
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) * v =
    (((ζ ^ C.d i) ^ y i : kˣ) : k) * v at h3
  rw [RestrictedUq.signHom_K, hs.neg_one_zpow] at h3
  have h4 := mul_right_cancel₀ hv0 h3
  refine hζ ((C.d i : ℤ) * y i) ?_
  rw [zpow_mul, zpow_natCast, ← h4]
  simp

end Sign

section Pivotal

variable [Fintype I] [Fact C.IsFiniteType]

/-- The pivotal isomorphism of a finite-dimensional representation of the restricted quantum
group of a Cartan datum of finite type sends `m` to the evaluation at `K_{2ρ} m`. -/
theorem pivotalIso_hom_apply (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (m : M.V) (φ : Module.Dual k M.V) :
    (show Module.Dual k (Module.Dual k M.V) from (PivotalCategoryB.pivotalIso M).hom.1 m) φ =
      φ (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) m) :=
  rfl

/-- The right trace of an endomorphism `f` of a representation is the quantum trace
`Tr (K_{2ρ} ∘ f)`. -/
theorem rightTrace_eq {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (f : M ⟶ M) :
    PivotalCategoryB.rightTrace f =
      Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) f.1 •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  Hopf.FDRep.rightTrace_eq (RestrictedUq.isPivotalElem_K_twoRho C ζ Fact.out) f

/-- The left trace of an endomorphism `f` of a representation is the quantum trace at the
inverse of `K_{2ρ}`, `Tr (S K_{2ρ} ∘ f)`. -/
theorem leftTrace_eq {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (f : M ⟶ M) :
    PivotalCategoryB.leftTrace f =
      Hopf.quantumTraceB M.ρ
          (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) f.1 •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  Hopf.FDRep.leftTrace_eq (RestrictedUq.isPivotalElem_K_twoRho C ζ Fact.out) f

/-- The dimension of a representation is the trace of the action of the inverse of `K_{2ρ}`. -/
theorem dim_eq (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    PivotalCategoryB.dim M =
      LinearMap.trace k M.V (M.ρ
          (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))) •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) := by
  have h := leftTrace_eq C ζ (𝟙 M)
  rw [Hopf.quantumTraceB] at h
  exact h

end Pivotal

section Subcategory

variable (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)]

variable [Fintype I] [Fact C.IsFiniteType]

/-- The pivotal isomorphism of an object of the subcategory sends `m` to the evaluation at
`K_{2ρ} m`. -/
theorem pivotalIso_hom_hom_apply (T : P.FullSubcategory) (m : T.obj.V)
    (φ : Module.Dual k T.obj.V) :
    (show Module.Dual k (Module.Dual k T.obj.V) from
        (PivotalCategoryB.pivotalIso T).hom.hom.1 m) φ =
      φ (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) m) :=
  rfl

/-- The pivotal isomorphism of an object of the subcategory is the pivotal isomorphism that
`K_{2ρ}` gives on the underlying representation. -/
theorem pivotalIso_hom_hom (T : P.FullSubcategory) :
    (PivotalCategoryB.pivotalIso T).hom.hom = (PivotalCategoryB.pivotalIso T.obj).hom :=
  rfl

/-- The right trace of an endomorphism `f` of an object of the subcategory is the quantum
trace `Tr (K_{2ρ} ∘ f)`. -/
theorem rightTrace_hom (T : P.FullSubcategory) (f : T ⟶ T) :
    (PivotalCategoryB.rightTrace f).hom =
      Hopf.quantumTraceB T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)
          f.hom.1 •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  rightTrace_eq C ζ f.hom

/-- The left trace of an endomorphism `f` of an object of the subcategory is the quantum trace
at the inverse of `K_{2ρ}`. -/
theorem leftTrace_hom (T : P.FullSubcategory) (f : T ⟶ T) :
    (PivotalCategoryB.leftTrace f).hom =
      Hopf.quantumTraceB T.obj.ρ
          (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))
          f.hom.1 •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  leftTrace_eq C ζ f.hom

/-- The dimension of an object of the subcategory is the trace of the action of the inverse of
`K_{2ρ}` on the underlying representation. -/
theorem dim_hom (T : P.FullSubcategory) :
    (PivotalCategoryB.dim T).hom =
      LinearMap.trace k T.obj.V (T.obj.ρ
          (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))) •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  dim_eq C ζ T.obj

end Subcategory

section RightDualExample

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one, at every value of the parameter, the tilting modules contain the trivial
representation, tensor products and duals, so that the category of tilting modules has duals:
the right dual of a tilting module in the category of tilting modules is its dual
representation, which is a tilting module. -/
theorem rightDual_obj_isTilting (T : (isTilting D ξ).FullSubcategory) :
    (Tᘁ).obj = Hopf.FDRep.dual T.obj ∧ isTilting D ξ (Hopf.FDRep.dual T.obj) :=
  ⟨rfl, (Tᘁ).property⟩

/-- In rank one the right dual of the natural module, the Weyl module of highest weight `1`, in
the category of tilting modules is the dual representation of the natural module. -/
theorem rightDual_rankOneWeyl_one :
    ((⟨rankOneWeyl D ξ 1, isTilting_rankOneWeyl_one D ξ⟩ :
        (isTilting D ξ).FullSubcategory)ᘁ).obj = (rankOneWeyl D ξ 1)ᘁ :=
  rfl

/-- The representations of type 1 whose underlying module has a Weyl filtration. -/
def weylFiltered : ObjectProperty (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :=
  fun M =>
    letI : Module (RestrictedUq (RootDatum.rootLattice D) F ξ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration D F ξ M.V

omit [Algebra ℚ F] in
/-- In rank one the Weyl module of highest weight `2` is of type 1 and has a Weyl filtration. -/
theorem weylFiltered_rankOneWeyl_two : weylFiltered D ξ (rankOneWeyl D ξ 2) :=
  ⟨isTypeOne_weylModule_of_unique D F ξ _ 2 rfl,
    hasWeylFiltration_weylModule D F ξ fun _ => Nat.cast_nonneg 2⟩

/-- Closure under duals is a condition on a class of representations.  In rank one, for a datum
of finite type and at a parameter with `ξ_i ^ 2 = -1`, the dual of the Weyl module of highest
weight `2` has no Weyl filtration: the representations of type 1 with a Weyl filtration contain
a module whose dual they do not contain. -/
theorem not_weylFiltered_rightDual_rankOneWeyl_two (hD : D.IsFiniteType)
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    ¬ weylFiltered D ξ (rankOneWeyl D ξ 2)ᘁ := fun h =>
  not_isTilting_rightDual_rankOneWeyl_two D ξ hD hξ
    ⟨h.1, h.2, hasDualWeylFiltration_dualRep D ξ (rankOneWeyl D ξ 2).ρ
      (hasWeylFiltration_weylModule D F ξ fun _ => Nat.cast_nonneg 2)⟩

/-- The duals cannot be given on the representations of type 1 with a Weyl filtration, in rank
one for a datum of finite type at a parameter with `ξ_i ^ 2 = -1`: whether or not that class is
closed under tensor products, it is not closed under duals, so that no instance arguments give
its full subcategory the rigid structure with the duals of the representations. -/
theorem not_exists_fact_weylFiltered [hD : Fact D.IsFiniteType]
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    ¬ ∃ (_ : (weylFiltered D ξ).IsMonoidal)
        (_ : Fact (∀ M, weylFiltered D ξ M → weylFiltered D ξ Mᘁ)),
        ∀ T : (weylFiltered D ξ).FullSubcategory,
          letI := (RestrictedUq.rigidCategory D ξ (weylFiltered D ξ)).toRightRigidCategory
          (Tᘁ).obj = Hopf.FDRep.dual T.obj := by
  rintro ⟨_, h, -⟩
  exact not_weylFiltered_rightDual_rankOneWeyl_two D ξ hD.out hξ
    (h.out _ (weylFiltered_rankOneWeyl_two D ξ))

end RightDualExample

section Rigid

open TensorProduct

variable (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)]

variable [Fintype I] [Fact C.IsFiniteType]

/-- The right duals of the rigid structure of the subcategory are those that the construction
on full monoidal subcategories closed under duals gives from the duals of the
representations. -/
theorem rigidCategory_toRightRigidCategory :
    (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory =
      P.rightRigidFullSubcategory Fact.out :=
  rfl

/-- The right dual of an object of the subcategory is the dual of the underlying
representation. -/
theorem rightDual_obj (T : P.FullSubcategory) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (Tᘁ).obj = Hopf.FDRep.dual T.obj :=
  rfl

/-- The quantum group acts on the right dual of an object of the subcategory through the
antipode: `(a • φ) m = φ (S a • m)`. -/
theorem rightDual_obj_ρ_apply (T : P.FullSubcategory)
    (a : RestrictedUq (RootDatum.rootLattice C) k ζ) (φ : Module.Dual k T.obj.V) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (Tᘁ).obj.ρ a φ = φ ∘ₗ T.obj.ρ (HopfAlgebra.antipode k a) :=
  rfl

/-- The coevaluation of an object of the subcategory with its right dual is that of the
underlying representation. -/
theorem coevaluation_hom (T : P.FullSubcategory) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (η_ T Tᘁ).hom = η_ T.obj (T.obj)ᘁ :=
  rfl

/-- The evaluation of an object of the subcategory with its right dual is that of the
underlying representation. -/
theorem evaluation_hom (T : P.FullSubcategory) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (ε_ T Tᘁ).hom = ε_ T.obj (T.obj)ᘁ :=
  rfl

/-- The evaluation of an object of the subcategory with its right dual sends `φ ⊗ m` to
`φ m`. -/
theorem evaluation_hom_tmul (T : P.FullSubcategory) (φ : Module.Dual k T.obj.V) (m : T.obj.V) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (ε_ T Tᘁ).hom.1 (φ ⊗ₜ[k] m) = φ m :=
  contractLeft_apply φ m

/-- The coevaluation of an object of the subcategory with its right dual sends `1` to the
element of `T ⊗ T*` that corresponds to the identity map of `T`. -/
theorem tensorDualToEnd_coevaluation_hom (T : P.FullSubcategory) :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    LinearMap.tensorDualToEnd k T.obj.V ((η_ T Tᘁ).hom.1 1) = LinearMap.id :=
  LinearMap.tensorDualToEnd_coevaluation

/-- The right mate of a morphism of the subcategory is the mate of the underlying morphism of
representations. -/
theorem rightAdjointMate_hom {T T' : P.FullSubcategory} (f : T ⟶ T') :
    letI := (RestrictedUq.rigidCategory C ζ P).toRightRigidCategory
    (rightAdjointMate f).hom = rightAdjointMate f.hom :=
  rfl

/-- The rigid structure of the subcategory is the one that the general construction on
pivotal categories gives from its right duals and its pivotal structure. -/
theorem rigidCategory_eq :
    RestrictedUq.rigidCategory C ζ P = PivotalCategoryB.rigidCategory P.FullSubcategory :=
  rfl

/-- The left dual of an object of the subcategory is its right dual. -/
theorem leftDual_eq_rightDual (T : P.FullSubcategory) : (ᘁT : P.FullSubcategory) = Tᘁ :=
  rfl

/-- The left dual of an object of the subcategory is the dual of the underlying representation,
on which the quantum group acts through the antipode. -/
theorem leftDual_obj (T : P.FullSubcategory) :
    (ᘁT : P.FullSubcategory).obj = Hopf.FDRep.dual T.obj :=
  rfl

/-- The left dual of a tensor product of two objects of the subcategory is isomorphic to the
tensor product of their left duals in the opposite order: as representations, the dual of
`T ⊗ T'` is isomorphic to the tensor product of the dual of `T'` and the dual of `T`. -/
theorem nonempty_leftDual_tensorObj_iso (T T' : P.FullSubcategory) :
    Nonempty ((ᘁ(T ⊗ T') : P.FullSubcategory).obj ≅
        (ᘁT' : P.FullSubcategory).obj ⊗ (ᘁT : P.FullSubcategory).obj) ∧
      (ᘁ(T ⊗ T') : P.FullSubcategory).obj = Hopf.FDRep.dual (T.obj ⊗ T'.obj) :=
  ⟨⟨P.ι.mapIso (leftDualTensorIso T T')⟩, rfl⟩

/-- The evaluation of the left dual of an object `T` of the subcategory sends `m ⊗ φ` to
`φ (K_{2ρ} m)`. -/
theorem leftDual_evaluation_hom_tmul (T : P.FullSubcategory) (m : T.obj.V)
    (φ : Module.Dual k T.obj.V) :
    (ε_ (ᘁT : P.FullSubcategory) T).hom.1 (m ⊗ₜ[k] φ) =
      φ (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) m) :=
  rfl

/-- The coevaluation of the left dual of an object `T`, followed by the pivotal isomorphism of
`T` on the second factor, is the coevaluation of the dual of `T`. -/
theorem leftDual_coevaluation_comp_pivotalIso (T : P.FullSubcategory) :
    η_ (ᘁT : P.FullSubcategory) T ≫
        (ᘁT : P.FullSubcategory) ◁ (PivotalCategoryB.pivotalIso T).hom =
      η_ (Tᘁ : P.FullSubcategory) ((Tᘁ : P.FullSubcategory)ᘁ : P.FullSubcategory) := by
  change (η_ (Tᘁ : P.FullSubcategory) ((Tᘁ : P.FullSubcategory)ᘁ : P.FullSubcategory) ≫
    (Tᘁ : P.FullSubcategory) ◁ (PivotalCategoryB.pivotalIso T).inv) ≫
      (Tᘁ : P.FullSubcategory) ◁ (PivotalCategoryB.pivotalIso T).hom = _
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The left trace of an endomorphism `f` of an object `T` of the subcategory is the composite
of the coevaluation of the left dual of `T`, the morphism `f` on the second factor, and the
evaluation of the right dual of `T`. -/
theorem leftTrace_eq_leftDual (T : P.FullSubcategory) (f : T ⟶ T) :
    PivotalCategoryB.leftTrace f =
      η_ (ᘁT : P.FullSubcategory) T ≫ (ᘁT : P.FullSubcategory) ◁ f ≫
        ε_ T (Tᘁ : P.FullSubcategory) := by
  change _ = (η_ (Tᘁ : P.FullSubcategory) ((Tᘁ : P.FullSubcategory)ᘁ : P.FullSubcategory) ≫
    (Tᘁ : P.FullSubcategory) ◁ (PivotalCategoryB.pivotalIso T).inv) ≫ _
  simp only [PivotalCategoryB.leftTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- The right trace of an endomorphism `f` of an object `T` of the subcategory is the composite
of the coevaluation of the right dual of `T`, the morphism `f` on the first factor, and the
evaluation of the left dual of `T`. -/
theorem rightTrace_eq_leftDual (T : P.FullSubcategory) (f : T ⟶ T) :
    PivotalCategoryB.rightTrace f =
      η_ T (Tᘁ : P.FullSubcategory) ≫ f ▷ (Tᘁ : P.FullSubcategory) ≫
        ε_ (ᘁT : P.FullSubcategory) T := by
  change _ = _ ≫ _ ≫ ((PivotalCategoryB.pivotalIso T).hom ▷ (Tᘁ : P.FullSubcategory) ≫
        ε_ (Tᘁ : P.FullSubcategory) ((Tᘁ : P.FullSubcategory)ᘁ : P.FullSubcategory))
  simp only [PivotalCategoryB.rightTrace, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The dimension of an object `T` of the subcategory is the coevaluation of its left dual
followed by the evaluation of its right dual. -/
theorem dim_eq_leftDual (T : P.FullSubcategory) :
    PivotalCategoryB.dim T = η_ (ᘁT : P.FullSubcategory) T ≫ ε_ T (Tᘁ : P.FullSubcategory) := by
  rw [PivotalCategoryB.dim, leftTrace_eq_leftDual, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end Rigid

section AllRepresentations

/-- The class of all finite-dimensional representations contains the trivial representation and
is closed under tensor products. -/
local instance : (⊤ : ObjectProperty
    (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))).IsMonoidal where
  prop_unit := True.intro
  prop_tensor _ _ _ _ := True.intro

/-- The class of all finite-dimensional representations is closed under duals. -/
local instance : Fact (∀ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
    (⊤ : ObjectProperty _) M → (⊤ : ObjectProperty _) Mᘁ) :=
  ⟨fun _ _ => True.intro⟩

variable [Fintype I] [Fact C.IsFiniteType]

/-- On the class of all finite-dimensional representations the right duals are the duals of the
representations: a representation `M`, seen in the full subcategory of all representations,
has the dual `M*`. -/
theorem rightDual_top (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    letI := (RestrictedUq.rigidCategory C ζ (⊤ : ObjectProperty
      (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))).toRightRigidCategory
    ((⟨M, True.intro⟩ : (⊤ : ObjectProperty
        (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))).FullSubcategory)ᘁ).obj =
      Mᘁ :=
  rfl

/-- On the class of all finite-dimensional representations the pivotal structure is the one
that `K_{2ρ}` gives on every representation: a representation `M`, seen in the full
subcategory of all representations, has the pivotal isomorphism of `M`. -/
theorem pivotalIso_top (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    (PivotalCategoryB.pivotalIso (⟨M, True.intro⟩ : (⊤ : ObjectProperty
        (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))).FullSubcategory)).hom.hom =
      (PivotalCategoryB.pivotalIso M).hom :=
  rfl

end AllRepresentations

section TypeOne

/-- The finite-dimensional representations of type 1: the finite sums of weight spaces, the
modules of the source. -/
def typeOne : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  fun M => RestrictedUq.IsTypeOne M.ρ

/-- The representations of type 1 contain the trivial representation and are closed under
tensor products. -/
local instance : (typeOne C ζ).IsMonoidal where
  prop_unit := isTypeOne_trivialRep C k ζ
  prop_tensor _ _ hM hN := RestrictedUq.isTypeOne_tensorRep hM hN

/-- The dual of a representation of type 1 is of type 1. -/
theorem typeOne_rightDual (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (h : typeOne C ζ M) : typeOne C ζ Mᘁ :=
  RestrictedUq.IsTypeOne.dualRep h

/-- Closure of the representations of type 1 under duals, as a fact. -/
local instance : Fact (∀ M, typeOne C ζ M → typeOne C ζ Mᘁ) :=
  ⟨typeOne_rightDual C ζ⟩

variable [Fintype I] [Fact C.IsFiniteType]

/-- The finite sums of weight spaces, the modules of the source, form a class that contains
the trivial representation, tensor products and duals, for every Cartan datum of finite type
and at every value of the parameter; in their pivotal category the isomorphism from a module
to its double dual sends `m` to the evaluation at `K_{2ρ} m`, the action of `q^{2ρ}`, and every
tilting module is such a module. -/
theorem pivotalIso_hom_hom_apply_typeOne (T : (typeOne C ζ).FullSubcategory) (m : T.obj.V)
    (φ : Module.Dual k T.obj.V) :
    (show Module.Dual k (Module.Dual k T.obj.V) from
        (PivotalCategoryB.pivotalIso T).hom.hom.1 m) φ =
      φ (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) m) ∧
      isTilting C ζ ≤ typeOne C ζ :=
  ⟨rfl, fun _ h => h.1⟩

open TensorProduct in
/-- The finite sums of weight spaces, the modules of the source, form a rigid category, for
every Cartan datum of finite type and at every value of the parameter: the left dual of a
module `V`, like its right dual, is its dual `V*`, on which the quantum group acts through the
antipode, and the evaluation of the left dual sends `m ⊗ φ` to `φ (K_{2ρ} m)`, the pairing
through the source's isomorphism of `V` and `V**`, the action of `q^{2ρ}`. -/
theorem leftDual_typeOne (T : (typeOne C ζ).FullSubcategory) (m : T.obj.V)
    (φ : Module.Dual k T.obj.V) :
    (ᘁT : (typeOne C ζ).FullSubcategory).obj = Hopf.FDRep.dual T.obj ∧
      (Tᘁ : (typeOne C ζ).FullSubcategory).obj = Hopf.FDRep.dual T.obj ∧
      (ε_ (ᘁT : (typeOne C ζ).FullSubcategory) T).hom.1 (m ⊗ₜ[k] φ) =
        φ (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) m) :=
  ⟨rfl, rfl, rfl⟩

end TypeOne

section PivotalExample

variable {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- For the quantum group of type `A₁` the element `K_{2ρ}`, which is the element `K_α` of the
simple root, is a pivotal element at every value of the parameter. -/
theorem isPivotalElem_K_twoRho_typeA_one :
    Hopf.IsPivotalElem F (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
      (CartanDatum.typeA 1).twoRho) :=
  RestrictedUq.isPivotalElem_K_twoRho (CartanDatum.typeA 1) ξ CartanDatum.isFiniteType_typeA_one

/-- In type `A₁` the inverse `K_{-2ρ}` of `K_{2ρ}` is not a pivotal element unless `ξ ^ 4 = 1`:
on the natural module the square of the antipode of `E` is `ξ ^ 2` times `E`, and the conjugate
of `E` by `K_{-2ρ}` is `ξ ^ (-2)` times `E`. -/
theorem not_isPivotalElem_K_neg_twoRho_typeA_one (hξ : (ξ : F) ^ 4 ≠ 1) :
    ¬ Hopf.IsPivotalElem F (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
      (-(CartanDatum.typeA 1).twoRho)) := by
  intro hg
  have hx : (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) default = 1 := Nat.cast_one
  have h1 := (isPivotalElem_K_twoRho_typeA_one ξ).antipode_antipode
    (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ 0 1)
  have h2 := hg.antipode_antipode
    (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ 0 1)
  rw [h1, RestrictedUq.antipode_K, RestrictedUq.antipode_K, neg_neg,
    CartanDatum.twoRho_typeA_one] at h2
  have h3 := congrArg (fun a => WeylModule.naturalCoord (CartanDatum.typeA 1) F ξ
    (fun _ => ((1 : ℕ) : ℤ)) hx
    (a • WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ))) 0) h2
  beta_reduce at h3
  rw [← smul_smul, ← smul_smul, ← smul_smul, ← smul_smul] at h3
  rw [WeylModule.naturalCoord_K_root_smul, naturalCoord_E_one_smul, naturalCoord_K_neg_root_smul,
    naturalCoord_K_neg_root_smul, naturalCoord_E_one_smul, WeylModule.naturalCoord_K_root_smul,
    WeylModule.naturalCoord_lowVector] at h3
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have e0 : (1 : ℤ) - 2 * (((0 : Fin 2) : ℕ) : ℤ) = 1 := rfl
  have e1 : (1 : ℤ) - 2 * (((1 : Fin 2) : ℕ) : ℤ) = -1 := rfl
  rw [hd, pow_one, e0, e1, neg_neg, zpow_one, zpow_neg_one] at h3
  simp only [Matrix.cons_val_zero, Pi.single_eq_same, mul_one] at h3
  refine hξ ?_
  calc (ξ : F) ^ 4 = (ξ : F) * ξ * (ξ * ξ) := by ring
    _ = ((ξ⁻¹ : Fˣ) : F) * ((ξ⁻¹ : Fˣ) : F) * (ξ * ξ) := by rw [h3]
    _ = ((ξ⁻¹ : Fˣ) : F) * ξ * (((ξ⁻¹ : Fˣ) : F) * ξ) := by ring
    _ = 1 := by rw [Units.inv_mul, mul_one]

/-- In type `A₁` the inverse `K_{-2ρ}` of `K_{2ρ}` is a pivotal element exactly when
`ξ ^ 4 = 1`: then `K_{4ρ}` is central. -/
theorem isPivotalElem_K_neg_twoRho_typeA_one_iff :
    Hopf.IsPivotalElem F (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
      (-(CartanDatum.typeA 1).twoRho)) ↔ (ξ : F) ^ 4 = 1 := by
  refine ⟨fun h => by_contra fun hξ => not_isPivotalElem_K_neg_twoRho_typeA_one ξ hξ h,
    fun hξ => RestrictedUq.isPivotalElem_K_neg_twoRho (CartanDatum.typeA 1) ξ
      CartanDatum.isFiniteType_typeA_one fun i => Units.ext ?_⟩
  have hd : ((CartanDatum.typeA 1).d i : ℤ) = 1 := rfl
  rw [hd, mul_one, Units.val_zpow_eq_zpow_val, Units.val_one]
  exact_mod_cast hξ

/-- The trace of the action of the inverse of `K_{2ρ}` on the natural module of type `A₁` is
`ξ + ξ⁻¹`, the quantum integer `[2]`. -/
theorem trace_antipode_K_twoRho_rankOneWeyl_one :
    LinearMap.trace F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V
        ((rankOneWeyl (CartanDatum.typeA 1) ξ 1).ρ (HopfAlgebra.antipode F
          (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
            (CartanDatum.typeA 1).twoRho))) =
      (ξ : F) + ((ξ⁻¹ : Fˣ) : F) := by
  have hx : (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) default = 1 := Nat.cast_one
  rw [RestrictedUq.antipode_K, CartanDatum.twoRho_typeA_one]
  change LinearMap.trace F (WeylModule (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ))
    (WeylModule.action (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ))
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) = _
  rw [LinearMap.trace_eq_matrix_trace F
      (Module.Basis.ofEquivFun (WeylModule.naturalCoord (CartanDatum.typeA 1) F ξ _ hx)),
    Matrix.trace_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, ← WeylModule.smul_eq_action, naturalCoord_K_neg_root_smul,
    LinearEquiv.apply_symm_apply, Pi.single_eq_same, mul_one]
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have e0 : -((1 : ℤ) - 2 * (((0 : Fin 2) : ℕ) : ℤ)) = -1 := rfl
  have e1 : -((1 : ℤ) - 2 * (((1 : Fin 2) : ℕ) : ℤ)) = 1 := rfl
  rw [hd, pow_one, e0, e1, zpow_neg_one, zpow_one, add_comm]

/-- In type `A₁` the weight `n` lies in the alcove at `ℓ` exactly when `n + 2 ≤ ℓ`. -/
theorem mem_alcove_typeA_one (n ℓ : ℕ) :
    (fun _ => (n : ℤ)) ∈ (CartanDatum.typeA 1).alcove ℓ ↔ n + 2 ≤ ℓ := by
  have h1 : (CartanDatum.typeA 1).corootPairing ![1]
      ((fun _ => (n : ℤ)) + (CartanDatum.typeA 1).rho) = (n : ℤ) + 1 := by
    have h3 : (CartanDatum.typeA 1).form ![1]
        ((fun _ => (n : ℤ)) + (CartanDatum.typeA 1).rho) = (n : ℤ) + 1 := by
      simp [CartanDatum.form, CartanDatum.typeA, CartanDatum.ofSymm, CartanDatum.rho]
    have h4 : (CartanDatum.typeA 1).rootNorm ![1] = 2 := by decide
    rw [CartanDatum.corootPairing, h3, h4]
    omega
  rw [CartanDatum.alcove, CartanDatum.typeA1_lacingNumber, if_pos (one_dvd _), Nat.div_one,
    CartanDatum.alcoveOf, CartanDatum.typeA1_highestRoot, Set.mem_ofPred_eq, h1]
  constructor
  · rintro ⟨-, -, -, h2⟩
    omega
  · intro h2
    exact ⟨CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1,
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2,
      fun _ => Int.natCast_nonneg n, by omega⟩

/-- The pivotal isomorphism of the natural module of type `A₁` sends the lowest weight vector
to `ξ⁻¹` times the evaluation at it: `K_{2ρ} = K_α` multiplies this vector by `ξ⁻¹`, and its
inverse would multiply it by `ξ`. -/
theorem pivotalIso_hom_lowVector [Fact (CartanDatum.typeA 1).IsFiniteType]
    (φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) :
    (show Module.Dual F (Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) from
        (PivotalCategoryB.pivotalIso (rankOneWeyl (CartanDatum.typeA 1) ξ 1)).hom.1
          (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ))) φ =
      ((ξ⁻¹ : Fˣ) : F) *
        φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) := by
  have hx : (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) default = 1 := Nat.cast_one
  have hK : RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
        (CartanDatum.typeA 1).twoRho •
      WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) =
      ((ξ⁻¹ : Fˣ) : F) •
        WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) := by
    apply (WeylModule.naturalCoord (CartanDatum.typeA 1) F ξ _ hx).injective
    funext j
    have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    rw [CartanDatum.twoRho_typeA_one, WeylModule.naturalCoord_K_root_smul, map_smul,
      WeylModule.naturalCoord_lowVector, hd, pow_one]
    fin_cases j
    · simp
    · have e1 : (1 : ℤ) - 2 * (((1 : Fin 2) : ℕ) : ℤ) = -1 := rfl
      change ((ξ ^ ((1 : ℤ) - 2 * (((1 : Fin 2) : ℕ) : ℤ)) : Fˣ) : F) *
          (Pi.single (1 : Fin 2) (1 : F) : Fin 2 → F) 1 =
        (((ξ⁻¹ : Fˣ) : F) • (Pi.single (1 : Fin 2) (1 : F) : Fin 2 → F)) 1
      rw [e1, zpow_neg_one, Pi.smul_apply, smul_eq_mul]
  refine (pivotalIso_hom_apply (CartanDatum.typeA 1) ξ (rankOneWeyl (CartanDatum.typeA 1) ξ 1)
    _ φ).trans ?_
  change φ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
      (CartanDatum.typeA 1).twoRho •
    WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ))) = _
  rw [hK]
  exact LinearMap.map_smul φ _ _

/-- The datum of type `A₁` is of finite type, as an instance for the examples below. -/
local instance : Fact (CartanDatum.typeA 1).IsFiniteType :=
  ⟨CartanDatum.isFiniteType_typeA_one⟩

/-- The dimension of the natural module of type `A₁` is `ξ + ξ⁻¹`, the quantum integer `[2]`,
at every value of the parameter. -/
theorem dim_rankOneWeyl_one :
    PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ 1) =
      ((ξ : F) + ((ξ⁻¹ : Fˣ) : F)) •
        𝟙 (𝟙_ (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ))) := by
  rw [dim_eq, trace_antipode_K_twoRho_rankOneWeyl_one]

/-- The dimension of the Weyl module of highest weight `n` of type `A₁` is the quantum integer
`[n + 1]`, at every value of the parameter. -/
theorem dim_rankOneWeyl (n : ℕ) :
    PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ n) =
      qInt ξ ((n : ℤ) + 1) •
        𝟙 (𝟙_ (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ))) := by
  rw [dim_eq, trace_antipode_K_twoRho_rankOneWeyl]

/-- In type `A₁` the dimension of the Weyl module of highest weight `n` is zero exactly when
the quantum integer `[n + 1]` vanishes. -/
theorem dim_rankOneWeyl_eq_zero_iff (n : ℕ) :
    PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ n) = 0 ↔
      qInt ξ ((n : ℤ) + 1) = 0 := by
  rw [dim_rankOneWeyl]
  constructor
  · intro h0
    by_contra hc
    exact Hopf.FDRep.id_unit_ne_zero (by
      have := congrArg (fun f => (qInt ξ ((n : ℤ) + 1))⁻¹ • f) h0
      simpa [smul_smul, inv_mul_cancel₀ hc] using this)
  · intro h0
    rw [h0, zero_smul]

/-- The criterion of Andersen in type `A₁` for the highest weights below `ℓ`, the order of
`ξ ^ 2`, with `ℓ ≥ 2`: for `n < ℓ` the Weyl module of highest weight `n` is the indecomposable
tilting module of highest weight `n`, and its dimension is not zero exactly when `n` lies in the
alcove at `ℓ`, that is, when `n ≤ ℓ - 2`.  The module of highest weight `ℓ - 1` has dimension
`[ℓ] = 0`. -/
theorem isIndecomposableTilting_and_dim_ne_zero_iff_mem_alcove (hℓ : 2 ≤ orderOf (ξ ^ 2))
    {n : ℕ} (hn : n < orderOf (ξ ^ 2)) :
    IsIndecomposableTilting (CartanDatum.typeA 1) ξ (fun _ => (n : ℤ))
        (rankOneWeyl (CartanDatum.typeA 1) ξ n) ∧
      (PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ n) ≠ 0 ↔
        (fun _ => (n : ℤ)) ∈ (CartanDatum.typeA 1).alcove (orderOf (ξ ^ 2))) := by
  have hq : qFactorial (ξ ^ (CartanDatum.typeA 1).d default) n ≠ 0 := by
    have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    rw [hd, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf ξ hℓ hn
  refine ⟨isIndecomposableTilting_rankOneWeyl (CartanDatum.typeA 1) ξ n hq, ?_⟩
  rw [Ne, dim_rankOneWeyl_eq_zero_iff ξ n, mem_alcove_typeA_one,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    qInt_natCast_eq_zero_iff_orderOf_dvd ξ hℓ]
  constructor
  · intro h2
    by_contra h3
    exact h2 (by rw [show n + 1 = orderOf (ξ ^ 2) by omega])
  · intro h2 h3
    have := Nat.le_of_dvd (Nat.succ_pos n) h3
    omega

/-- For the quantum group of type `A₁` over the complex numbers at the fourth root of unity
`i`, where `ξ ^ 2 = -1` has order `2`, the natural module, the indecomposable tilting module of
highest weight `1 = ℓ - 1`, has dimension `i + i⁻¹ = 0`. -/
theorem dim_rankOneWeyl_one_complex :
    PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1)
        (Units.mk0 Complex.I Complex.I_ne_zero) 1) = 0 := by
  rw [dim_rankOneWeyl_one]
  have h : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) +
      (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) = 0 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, add_neg_cancel]
  rw [h, zero_smul]

/-- In type `A₁` the tilting modules are closed under tensor products and duals, at every value
of the parameter, so they form a pivotal category; in it the dimension of the Weyl module of
highest weight `n`, a tilting module when `[n]!` does not vanish at `ξ`, is the quantum integer
`[n + 1]`. -/
theorem dim_hom_rankOneWeyl (n : ℕ)
    (h : qFactorial (ξ ^ (CartanDatum.typeA 1).d default) n ≠ 0) :
    (PivotalCategoryB.dim (⟨rankOneWeyl (CartanDatum.typeA 1) ξ n,
        isTilting_rankOneWeyl (CartanDatum.typeA 1) ξ n h⟩ :
        (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory)).hom =
      qInt ξ ((n : ℤ) + 1) •
        𝟙 (𝟙_ (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ))) := by
  rw [dim_hom, trace_antipode_K_twoRho_rankOneWeyl]

end PivotalExample

section RigidExample

open TensorProduct

variable {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In type `A₁`, at every value of the parameter, the tilting modules contain the trivial
representation, tensor products and duals, so that the category of tilting modules is rigid:
the left dual of a tilting module in it is its dual representation, a tilting module. -/
theorem leftDual_obj_isTilting (T : (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory) :
    (ᘁT : (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory).obj = Hopf.FDRep.dual T.obj ∧
      isTilting (CartanDatum.typeA 1) ξ (Hopf.FDRep.dual T.obj) :=
  ⟨rfl, (ᘁT : (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory).property⟩

/-- In type `A₁` the evaluation of the left dual of the natural module sends `v ⊗ φ` to
`ξ⁻¹ φ v` for the lowest weight vector `v`, on every class of representations closed under
tensor products and duals that contains the natural module: the element `K_{2ρ} = K_α`
multiplies this vector by `ξ⁻¹`, where its inverse would multiply it by `ξ`. -/
theorem leftDual_evaluation_lowVector_of_mem [Fact (CartanDatum.typeA 1).IsFiniteType]
    (P : ObjectProperty
      (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (h : P (rankOneWeyl (CartanDatum.typeA 1) ξ 1))
    (φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) :
    (ε_ (ᘁ(⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1, h⟩ : P.FullSubcategory) : P.FullSubcategory)
        (⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1, h⟩ : P.FullSubcategory)).hom.1
        (WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[F] φ) =
      ((ξ⁻¹ : Fˣ) : F) *
        φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) :=
  pivotalIso_hom_lowVector ξ φ

/-- In type `A₁` at a parameter `ξ` with `ξ ^ 2 = -1`, where the natural module has dimension
zero, the pivotal isomorphism of the natural module sends its lowest weight vector `v` to `-ξ`
times the evaluation at `v`, in every class of representations closed under tensor products
and duals that contains the natural module: `K_{2ρ}` multiplies `v` by `ξ⁻¹ = -ξ`.  At such a
parameter the inverse `K_{-2ρ}` is a pivotal element too, and multiplies `v` by `ξ`. -/
theorem pivotalIso_hom_hom_lowVector_of_sq_eq_neg_one (hξ : (ξ : F) ^ 2 = -1)
    [Fact (CartanDatum.typeA 1).IsFiniteType]
    (P : ObjectProperty
      (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (h : P (rankOneWeyl (CartanDatum.typeA 1) ξ 1))
    (φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) :
    (show Module.Dual F (Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) from
        (PivotalCategoryB.pivotalIso
          (⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1, h⟩ : P.FullSubcategory)).hom.hom.1
          (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ))) φ =
      -(ξ : F) * φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) := by
  have h1 : ((ξ⁻¹ : Fˣ) : F) = -(ξ : F) := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hξ)
  exact (pivotalIso_hom_lowVector ξ φ).trans (by rw [h1])

/-- In type `A₁` at a parameter `ξ` with `ξ ^ 2 = -1` the evaluation of the left dual of the
natural module sends `v ⊗ φ` to `-ξ φ v` for the lowest weight vector `v`, on every class of
representations closed under tensor products and duals that contains the natural module.  At
such a parameter the inverse `K_{-2ρ}` is a pivotal element too, and the pairing through it
sends `v ⊗ φ` to `ξ φ v`. -/
theorem leftDual_evaluation_lowVector_of_sq_eq_neg_one (hξ : (ξ : F) ^ 2 = -1)
    [Fact (CartanDatum.typeA 1).IsFiniteType]
    (P : ObjectProperty
      (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (h : P (rankOneWeyl (CartanDatum.typeA 1) ξ 1))
    (φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) :
    (ε_ (ᘁ(⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1, h⟩ : P.FullSubcategory) : P.FullSubcategory)
        (⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1, h⟩ : P.FullSubcategory)).hom.1
        (WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[F] φ) =
      -(ξ : F) * φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) :=
  pivotalIso_hom_hom_lowVector_of_sq_eq_neg_one ξ hξ P h φ

/-- In type `A₁` the evaluation of the left dual of the natural module, in the category of
tilting modules, sends `v ⊗ φ` to `ξ⁻¹ φ v` for the lowest weight vector `v`: the element
`K_{2ρ} = K_α` multiplies this vector by `ξ⁻¹`. -/
theorem leftDual_evaluation_lowVector
    (φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V) :
    (ε_ (ᘁ(⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1,
          isTilting_rankOneWeyl_one (CartanDatum.typeA 1) ξ⟩ :
          (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory) :
          (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory)
        (⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1,
          isTilting_rankOneWeyl_one (CartanDatum.typeA 1) ξ⟩ :
          (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory)).hom.1
        (WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[F] φ) =
      ((ξ⁻¹ : Fˣ) : F) *
        φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) :=
  pivotalIso_hom_lowVector ξ φ

/-- The pairing `v ⊗ φ ↦ φ v` without `K_{2ρ}` is not the evaluation of the left dual: in type
`A₁` at a parameter `ξ ≠ 1`, on the natural module there is a functional `φ` for which the
evaluation of the left dual does not send `v ⊗ φ` to `φ v`, for the lowest weight vector
`v`. -/
theorem exists_leftDual_evaluation_lowVector_ne (hξ : ξ ≠ 1) :
    ∃ φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V,
      (ε_ (ᘁ(⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1,
            isTilting_rankOneWeyl_one (CartanDatum.typeA 1) ξ⟩ :
            (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory) :
            (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory)
          (⟨rankOneWeyl (CartanDatum.typeA 1) ξ 1,
            isTilting_rankOneWeyl_one (CartanDatum.typeA 1) ξ⟩ :
            (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory)).hom.1
          (WeylModule.lowVector (CartanDatum.typeA 1) F ξ (fun _ => ((1 : ℕ) : ℤ)) ⊗ₜ[F] φ) ≠
        φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) := by
  have hx : (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) default = 1 := Nat.cast_one
  have h1 : ((LinearMap.proj (1 : Fin 2)).comp
      (WeylModule.naturalCoord (CartanDatum.typeA 1) F ξ _ hx).toLinearMap)
      (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) = 1 := by
    change (WeylModule.naturalCoord (CartanDatum.typeA 1) F ξ _ hx
      (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ))) 1 = 1
    rw [WeylModule.naturalCoord_lowVector]
    simp
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F (rankOneWeyl (CartanDatum.typeA 1) ξ 1).V,
      φ (WeylModule.lowVector (CartanDatum.typeA 1) F ξ fun _ => ((1 : ℕ) : ℤ)) = 1 := ⟨_, h1⟩
  refine ⟨φ, fun h => hξ ?_⟩
  have h2 := (leftDual_evaluation_lowVector ξ φ).symm.trans h
  rw [hφ, mul_one] at h2
  exact inv_eq_one.1 (Units.ext h2)

end RigidExample

section RankOneClosure

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one, over a field of characteristic zero and at every value of the parameter, roots
of unity included, the tensor product of two tilting modules is a tilting module: it is of
type 1 and has a Weyl filtration and a dual Weyl filtration. -/
theorem isTilting_tensorObj_of_unique
    {M N : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)}
    (hM : isTilting D ξ M) (hN : isTilting D ξ N) : isTilting D ξ (M ⊗ N) :=
  isTilting_tensorObj D ξ hM hN

/-- In rank one the tilting modules contain the unit object and are closed under tensor
products, at every value of the parameter: they form a monoidal subcategory. -/
theorem isMonoidal_isTilting_of_unique : (isTilting D ξ).IsMonoidal :=
  inferInstance

/-- In rank one the tensor product of two objects of the category of tilting modules is the
tensor product of the underlying representations. -/
theorem tensorObj_obj_of_unique (T T' : (isTilting D ξ).FullSubcategory) :
    (T ⊗ T').obj = T.obj ⊗ T'.obj :=
  rfl

/-- In rank one the tensor square of the natural module is a tilting module at every value of
the parameter: also where `ξ_i ^ 2 = -1`, at which the Weyl module of highest weight `2`, of
the same highest weight, is not a tilting module. -/
theorem isTilting_rankOneWeyl_one_tensor_self :
    isTilting D ξ (rankOneWeyl D ξ 1 ⊗ rankOneWeyl D ξ 1) :=
  isTilting_tensorObj D ξ (isTilting_rankOneWeyl_one D ξ) (isTilting_rankOneWeyl_one D ξ)

/-- Direct summands, in rank one, over a field of characteristic zero and at every value of the
parameter: the direct sum of two finite-dimensional representations is a tilting module if and
only if both summands are tilting modules. -/
theorem isTilting_prod_iff_of_unique
    (M N : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    isTilting D ξ (Hopf.FDRep.prod M N) ↔ isTilting D ξ M ∧ isTilting D ξ N :=
  isTilting_prod_iff D ξ M N

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, no direct sum of the Weyl module of highest
weight `2` with a finite-dimensional representation is a tilting module. -/
theorem not_isTilting_prod_rankOneWeyl_two (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1)
    (N : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    ¬ isTilting D ξ (Hopf.FDRep.prod (rankOneWeyl D ξ 2) N) :=
  fun h => not_isTilting_rankOneWeyl_two D ξ hξ ((isTilting_prod_iff D ξ _ N).1 h).1

end RankOneClosure

section RankOneMaximal

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one a representation is an indecomposable tilting module of highest weight `x` if
and only if it is a nonzero indecomposable tilting module in which `x` is a maximal weight: a
weight such that no weight is `x` plus a nonzero sum of simple roots.  The weights of an
indecomposable representation of type 1 differ by even integers, so a maximal weight is the
greatest weight. -/
theorem isIndecomposableTilting_iff_maximal (x : J → ℤ)
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    IsIndecomposableTilting D ξ x M ↔
      isTilting D ξ M ∧ (Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) ∧
        RestrictedUq.weightSpace M.ρ x ≠ ⊥ ∧
        ∀ z : J → ℤ, RestrictedUq.weightSpace M.ρ z ≠ ⊥ →
          z - x ∈ AddSubmonoid.closure (Set.range D.simpleRoot) → z = x := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, fun z hz hzx =>
      eq_of_isIndecomposableTilting_of_sub_mem_closure D ξ (isFiniteType_of_unique D) h hz hzx⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun y hy => Tilting.sub_mem_closure_simpleRoot_of_maximal h1.1
      (fun e he hee => (h2.2 ⟨e, he⟩ (Hopf.FDRep.hom_ext hee)).imp
        (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h) h3 h4 hy⟩

end RankOneMaximal

section RankOneExtension

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one the first extension group of a tilting module by a tilting module vanishes, at
every value of the parameter: for a short exact sequence `0 → N → B → M → 0` of
finite-dimensional representations in which `M` and `N` are tilting modules and `B` is of
type 1, the epimorphism `B → M` has a section. -/
theorem exists_comp_eq_id_of_isTilting
    {M N B : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)}
    (hM : isTilting D ξ M) (hN : isTilting D ξ N) (hB : RestrictedUq.IsTypeOne B.ρ)
    (i : N ⟶ B) (p : B ⟶ M) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : Function.Exact i p) : ∃ s : M ⟶ B, s ≫ p = 𝟙 M :=
  Tilting.exists_comp_eq_id_of_isTilting D ξ hM hN hB i p hi hp hip

end RankOneExtension

section RankOneUnique

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- Proposition 4 of the source, in rank one and at every value of the parameter: two
indecomposable tilting modules of the same highest weight are isomorphic. -/
theorem nonempty_iso_of_isIndecomposableTilting {x : J → ℤ}
    {M M' : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)}
    (h : IsIndecomposableTilting D ξ x M) (h' : IsIndecomposableTilting D ξ x M') :
    Nonempty (M ≅ M') :=
  Tilting.nonempty_iso_of_isIndecomposableTilting D ξ h h'

/-- The same with the hypothesis of the source: two nonzero indecomposable tilting modules in
each of which `x` is a maximal weight, a weight such that no weight is `x` plus a nonzero sum
of simple roots, are isomorphic. -/
theorem nonempty_iso_of_maximal {x : J → ℤ}
    {M M' : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)}
    (hM : isTilting D ξ M) (hM' : isTilting D ξ M')
    (hind : Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M)
    (hind' : Nontrivial M'.V ∧ ∀ e : M' ⟶ M', e ≫ e = e → e = 0 ∨ e = 𝟙 M')
    (hx : RestrictedUq.weightSpace M.ρ x ≠ ⊥) (hx' : RestrictedUq.weightSpace M'.ρ x ≠ ⊥)
    (hmax : ∀ z : J → ℤ, RestrictedUq.weightSpace M.ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range D.simpleRoot) → z = x)
    (hmax' : ∀ z : J → ℤ, RestrictedUq.weightSpace M'.ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range D.simpleRoot) → z = x) :
    Nonempty (M ≅ M') :=
  Tilting.nonempty_iso_of_isIndecomposableTilting D ξ
    ((isIndecomposableTilting_iff_maximal D ξ x M).2 ⟨hM, hind, hx, hmax⟩)
    ((isIndecomposableTilting_iff_maximal D ξ x M').2 ⟨hM', hind', hx', hmax'⟩)

/-- In rank one, when the quantum factorial `[n]!` does not vanish, the indecomposable tilting
modules of highest weight `n` are exactly the representations isomorphic to the Weyl module of
highest weight `n`. -/
theorem isIndecomposableTilting_iff_nonempty_iso_rankOneWeyl (n : ℕ)
    (h : qFactorial (ξ ^ D.d default) n ≠ 0)
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    IsIndecomposableTilting D ξ (fun _ => (n : ℤ)) M ↔ Nonempty (M ≅ rankOneWeyl D ξ n) :=
  ⟨fun hM => Tilting.nonempty_iso_of_isIndecomposableTilting D ξ hM
      (isIndecomposableTilting_rankOneWeyl D ξ n h),
    fun ⟨e⟩ => isIndecomposableTilting_of_iso D ξ e.symm
      (isIndecomposableTilting_rankOneWeyl D ξ n h)⟩

/-- In rank one the indecomposable tilting modules of highest weight `0` are exactly the
representations isomorphic to the unit object, at every value of the parameter. -/
theorem isIndecomposableTilting_zero_iff_nonempty_iso_unit
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    IsIndecomposableTilting D ξ 0 M ↔
      Nonempty (M ≅ 𝟙_ (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ))) :=
  ⟨fun hM => Tilting.nonempty_iso_of_isIndecomposableTilting D ξ hM
      (isIndecomposableTilting_unit D ξ),
    fun ⟨e⟩ => isIndecomposableTilting_of_iso D ξ e.symm (isIndecomposableTilting_unit D ξ)⟩

/-- In rank one a nonzero tilting module whose only idempotent endomorphisms are `0` and the
identity is an indecomposable tilting module of highest weight `x` for exactly one `x`. -/
theorem existsUnique_isIndecomposableTilting
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) (hM : isTilting D ξ M)
    (hind : Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    ∃! x : J → ℤ, IsIndecomposableTilting D ξ x M := by
  obtain ⟨x, hx⟩ := Tilting.exists_isIndecomposableTilting D ξ hM hind.1 hind.2
  exact ⟨x, hx, fun y hy => eq_of_isIndecomposableTilting D ξ (isFiniteType_of_unique D) hy hx⟩

/-- In rank one every tilting module is a direct sum of indecomposable tilting modules, at
every value of the parameter: a property of finite-dimensional representations that holds for
the zero representations and for the indecomposable tilting modules of every highest weight,
and that passes to direct sums and to isomorphic representations, holds for every tilting
module. -/
theorem isTilting_induction
    (P : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ) → Prop)
    (h0 : ∀ M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ),
      Subsingleton M.V → P M)
    (hT : ∀ (x : J → ℤ) (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)),
      IsIndecomposableTilting D ξ x M → P M)
    (hprod : ∀ M N : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ),
      P M → P N → P (Hopf.FDRep.prod M N))
    (hiso : ∀ M N : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ),
      Nonempty (M ≅ N) → P M → P N)
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) (hM : isTilting D ξ M) :
    P M :=
  Tilting.isTilting_induction D ξ P h0 hT hprod hiso M hM

end RankOneUnique

section RankOneSquare

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, the tensor square of the natural module is
an indecomposable tilting module of highest weight `2`: it is a tilting module, it is not zero,
its only idempotent endomorphisms are `0` and the identity, `2` is a weight of it, and each of
its weights is `2` minus a multiple of the simple root. -/
theorem isIndecomposableTilting_rankOneWeyl_one_tensor_self
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    IsIndecomposableTilting D ξ (fun _ => 2) (rankOneWeyl D ξ 1 ⊗ rankOneWeyl D ξ 1) :=
  Tilting.isIndecomposableTilting_tensorSquare D ξ hξ

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, the indecomposable tilting modules of
highest weight `2` are exactly the representations isomorphic to the tensor square of the
natural module. -/
theorem isIndecomposableTilting_two_iff_nonempty_iso_tensor_self
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1)
    (M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) :
    IsIndecomposableTilting D ξ (fun _ => 2) M ↔
      Nonempty (M ≅ rankOneWeyl D ξ 1 ⊗ rankOneWeyl D ξ 1) :=
  ⟨fun hM => Tilting.nonempty_iso_of_isIndecomposableTilting D ξ hM
      (Tilting.isIndecomposableTilting_tensorSquare D ξ hξ),
    fun ⟨e⟩ => isIndecomposableTilting_of_iso D ξ e.symm
      (Tilting.isIndecomposableTilting_tensorSquare D ξ hξ)⟩

/-- In rank one the tensor square of the natural module is an indecomposable tilting module of
highest weight `2` exactly at the parameters with `ξ_i ^ 2 = -1`: at the others the Weyl module
of highest weight `2` is one, and it is not isomorphic to the tensor square. -/
theorem isIndecomposableTilting_rankOneWeyl_one_tensor_self_iff :
    IsIndecomposableTilting D ξ (fun _ => 2) (rankOneWeyl D ξ 1 ⊗ rankOneWeyl D ξ 1) ↔
      ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1 := by
  refine ⟨fun hT => ?_, Tilting.isIndecomposableTilting_tensorSquare D ξ⟩
  by_contra hξ
  have h2 : qFactorial (ξ ^ D.d default) 2 ≠ 0 := by
    rw [qFactorial_two]
    intro h0
    have h1 : ((ξ ^ D.d default : Fˣ) : F) * (((ξ ^ D.d default)⁻¹ : Fˣ) : F) = 1 :=
      Units.mul_inv _
    exact hξ (by linear_combination ((ξ ^ D.d default : Fˣ) : F) * h0 - h1)
  exact Tilting.not_nonempty_iso_tensorSquare_rankOneWeyl_two D ξ
    (Tilting.nonempty_iso_of_isIndecomposableTilting D ξ hT
      (isIndecomposableTilting_rankOneWeyl D ξ 2 h2))

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, no Weyl module is an indecomposable
tilting module of highest weight `2`: such a Weyl module would have highest weight `2`, and the
Weyl module of highest weight `2` is not a tilting module there. -/
theorem not_isIndecomposableTilting_two_rankOneWeyl
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) (n : ℕ) :
    ¬ IsIndecomposableTilting D ξ (fun _ => 2) (rankOneWeyl D ξ n) := by
  intro h
  have h0 := weightSpace_weylModule_ne_bot D F ξ (fun _ => (n : ℤ)) n rfl 0
  have h1 := nonneg_of_mem_closure_simpleRoot D (h.2.2.2 _ h0)
  obtain ⟨j, hj⟩ :=
    exists_eq_of_weightSpace_weylModule_ne_bot D F ξ (fun _ => (n : ℤ)) n rfl h.2.2.1
  have hn : n = 2 := by
    simp only [Pi.sub_apply, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h1
    omega
  subst hn
  exact not_isTilting_rankOneWeyl_two D ξ hξ h.1

/-- In rank one, at a parameter with `ξ_i ^ 2 = -1`, the tilting modules are not semisimple: the
Weyl module of highest weight `2` embeds in the tensor square of the natural module, a tilting
module, and the embedding has no retraction. -/
theorem exists_injective_isTilting_forall_comp_ne_id
    (hξ : ((ξ ^ D.d default : Fˣ) : F) ^ 2 = -1) :
    ∃ (S T : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ)) (f : S ⟶ T),
      isTilting D ξ T ∧ Function.Injective f ∧ ∀ r : T ⟶ S, f ≫ r ≠ 𝟙 S := by
  have hT := isIndecomposableTilting_rankOneWeyl_one_tensor_self D ξ hξ
  obtain ⟨f, _, hf, _, hinj, _, _⟩ :=
    exists_exact_weylModule_tensorSquare D ξ (fun _ => ((1 : ℕ) : ℤ)) rfl
      (fun _ => ((2 : ℕ) : ℤ)) rfl
  let f' : rankOneWeyl D ξ 2 ⟶ rankOneWeyl D ξ 1 ⊗ rankOneWeyl D ξ 1 := ⟨f, hf⟩
  refine ⟨_, _, f', hT.1, hinj, fun r hr => ?_⟩
  rcases hT.2.1.2 (r ≫ f') (by rw [Category.assoc, ← Category.assoc f' r f', hr, Category.id_comp])
    with h | h
  · have := nontrivial_rankOneWeyl D ξ 2
    obtain ⟨v, hv⟩ := exists_ne (0 : (rankOneWeyl D ξ 2).V)
    apply hv
    have h1 : f' ≫ r ≫ f' ≫ r = 𝟙 (rankOneWeyl D ξ 2) := by
      rw [← Category.assoc, hr, Category.id_comp]
    have h2 : (r ≫ f').1 (f'.1 v) = 0 := by rw [h]; rfl
    have h3 : r.1 ((r ≫ f').1 (f'.1 v)) = v := congrArg (fun g => g.1 v) h1
    rw [h2, map_zero] at h3
    exact h3.symm
  · exact not_isTilting_rankOneWeyl_two D ξ hξ
      (isTilting_of_iso D ξ { hom := r, inv := f', hom_inv_id := h, inv_hom_id := hr } hT.1)

end RankOneSquare

section RankOneExistence

variable {J : Type} [Unique J] (D : CartanDatum J) {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- In rank one, at every value of the parameter, there is an indecomposable tilting module of
highest weight `x` if and only if the weight `x` is dominant. -/
theorem exists_isIndecomposableTilting_iff_isDominant (x : J → ℤ) :
    (∃ M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice D) F ξ),
      IsIndecomposableTilting D ξ x M) ↔ D.IsDominant x :=
  ⟨fun ⟨_, h⟩ => Tilting.isDominant_of_isIndecomposableTilting D ξ h,
    Tilting.exists_isIndecomposableTilting_of_isDominant D ξ⟩

end RankOneExistence

section RankOneAndersen

variable {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- The datum of type `A₁` is of finite type, as an instance for the examples below. -/
local instance : Fact (CartanDatum.typeA 1).IsFiniteType :=
  ⟨CartanDatum.isFiniteType_typeA_one⟩

/-- In type `A₁` the dimension of the tensor square of the natural module is `(ξ + ξ⁻¹) ^ 2`,
the square of the dimension of the natural module, at every value of the parameter. -/
theorem dim_rankOneWeyl_one_tensor_self :
    PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ 1 ⊗
        rankOneWeyl (CartanDatum.typeA 1) ξ 1) =
      ((ξ : F) + ((ξ⁻¹ : Fˣ) : F)) ^ 2 •
        𝟙 (𝟙_ (Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ))) := by
  have hg : IsGroupLikeElem F (HopfAlgebra.antipode F
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
        (CartanDatum.typeA 1).twoRho)) := by
    rw [RestrictedUq.antipode_K]
    exact RestrictedUq.isGroupLikeElem_K _ F ξ _
  rw [dim_eq]
  congr 1
  change LinearMap.trace F _ (Hopf.tensorRep (rankOneWeyl (CartanDatum.typeA 1) ξ 1).ρ
    (rankOneWeyl (CartanDatum.typeA 1) ξ 1).ρ _) = _
  rw [Hopf.tensorRep_of_isGroupLikeElem _ _ hg, LinearMap.trace_tensorProduct',
    trace_antipode_K_twoRho_rankOneWeyl_one, sq]

/-- The criterion of Andersen in type `A₁` at a parameter with `ξ ^ 2 = -1`, where `ξ ^ 2` has
order `ℓ = 2`, for the highest weight `2`, which does not lie in the alcove at `ℓ`: the tensor
square of the natural module is an indecomposable tilting module of highest weight `2`, and its
dimension `(ξ + ξ⁻¹) ^ 2` is zero. -/
theorem isIndecomposableTilting_and_dim_eq_zero_rankOneWeyl_one_tensor_self
    (hξ : (ξ : F) ^ 2 = -1) :
    IsIndecomposableTilting (CartanDatum.typeA 1) ξ (fun _ => 2)
        (rankOneWeyl (CartanDatum.typeA 1) ξ 1 ⊗ rankOneWeyl (CartanDatum.typeA 1) ξ 1) ∧
      PivotalCategoryB.dim (rankOneWeyl (CartanDatum.typeA 1) ξ 1 ⊗
        rankOneWeyl (CartanDatum.typeA 1) ξ 1) = 0 ∧
      orderOf (ξ ^ 2) = 2 ∧
      (fun _ => ((2 : ℕ) : ℤ)) ∉ (CartanDatum.typeA 1).alcove (orderOf (ξ ^ 2)) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have hord : orderOf (ξ ^ 2) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime (Units.ext ?_) fun h1 => ?_
    · rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hξ, Units.val_one]
      norm_num
    · have : CharZero F := algebraRat.charZero F
      have h2 := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, hξ, Units.val_one] at h2
      norm_num at h2
  refine ⟨isIndecomposableTilting_rankOneWeyl_one_tensor_self (CartanDatum.typeA 1) ξ
    (by rw [hd, pow_one]; exact hξ), ?_, hord, ?_⟩
  · have h0 : (ξ : F) + ((ξ⁻¹ : Fˣ) : F) = 0 := by
      have h1 : (ξ : F) * ((ξ⁻¹ : Fˣ) : F) = 1 := Units.mul_inv _
      linear_combination ((ξ⁻¹ : Fˣ) : F) * hξ - (ξ : F) * h1
    rw [dim_rankOneWeyl_one_tensor_self, h0, zero_pow two_ne_zero, zero_smul]
  · rw [hord, mem_alcove_typeA_one]
    norm_num

/-- The criterion of Andersen for quantum `sl₂`, over every field of characteristic zero and at
every parameter `ξ` with `ξ ^ 2` of order `ℓ ≥ 2`.  The tilting modules form a pivotal monoidal
category; for every dominant weight `x` there is an indecomposable tilting module of highest
weight `x`; the dimension of such a module in the category of tilting modules is not zero
exactly when `x` lies in the alcove at `ℓ`; and when `x` lies outside the alcove, the module is
negligible: its identity belongs to the tensor ideal of negligible morphisms of the tilting
modules, and every endomorphism of the module has left and right trace zero. -/
theorem dim_ne_zero_iff_mem_alcove_typeA_one (hℓ : 2 ≤ orderOf (ξ ^ 2)) :
    ∃ (_ : Fact (∀ M, isTilting (CartanDatum.typeA 1) ξ M → isTilting (CartanDatum.typeA 1) ξ Mᘁ))
      (_ : (isTilting (CartanDatum.typeA 1) ξ).IsMonoidal),
      ∀ x : Fin 1 → ℤ, (CartanDatum.typeA 1).IsDominant x →
        (∃ T : (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory,
          IsIndecomposableTilting (CartanDatum.typeA 1) ξ x T.obj) ∧
        ∀ T : (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory,
          IsIndecomposableTilting (CartanDatum.typeA 1) ξ x T.obj →
            (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ (CartanDatum.typeA 1).alcove (orderOf (ξ ^ 2))) ∧
            (x ∉ (CartanDatum.typeA 1).alcove (orderOf (ξ ^ 2)) →
              𝟙 T ∈ (TensorIdeal.negligible F
                (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory).hom T T ∧
              ∀ f : T ⟶ T,
                PivotalCategoryB.leftTrace f = 0 ∧ PivotalCategoryB.rightTrace f = 0) := by
  refine ⟨inferInstance, inferInstance, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x default = n :=
    ⟨(x default).toNat, (Int.toNat_of_nonneg (hx default)).symm⟩
  have hxn : x = fun _ => (n : ℤ) := funext fun i => by rw [Unique.eq_default i, hn]
  refine ⟨?_, fun T hT => ?_⟩
  · obtain ⟨M, hM⟩ :=
      Tilting.exists_isIndecomposableTilting_of_isDominant (CartanDatum.typeA 1) ξ hx
    exact ⟨⟨M, hM.1⟩, hM⟩
  · rw [hxn] at hT ⊢
    rw [mem_alcove_typeA_one]
    by_cases hn2 : n + 2 ≤ orderOf (ξ ^ 2)
    · refine ⟨⟨fun _ => hn2, fun _ hdim => ?_⟩, fun h => absurd hn2 h⟩
      have h1 := dim_hom (CartanDatum.typeA 1) ξ (isTilting (CartanDatum.typeA 1) ξ) T
      rw [hdim, Tilting.trace_antipode_K_twoRho_of_isIndecomposableTilting ξ hℓ (by omega) hT]
        at h1
      have hq : qInt ξ ((n : ℤ) + 1) ≠ 0 := by
        rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Ne,
          qInt_natCast_eq_zero_iff_orderOf_dvd ξ hℓ]
        intro hdvd
        have := Nat.le_of_dvd (Nat.succ_pos n) hdvd
        omega
      exact Hopf.FDRep.id_unit_ne_zero (by
        have := congrArg (fun f => (qInt ξ ((n : ℤ) + 1))⁻¹ • f) h1
        simpa [smul_smul, inv_mul_cancel₀ hq] using this.symm)
    · have hneg := Tilting.quantumTrace_eq_zero_of_isIndecomposableTilting ξ hℓ
        (by omega : orderOf (ξ ^ 2) ≤ n + 1) hT
      have hleft : ∀ f : T ⟶ T, PivotalCategoryB.leftTrace f = 0 := by
        intro f
        ext
        rw [leftTrace_hom, ← Tilting.quantumTrace_K_twoRho_typeA_one, hneg, zero_smul]
        rfl
      have hright : ∀ f : T ⟶ T, PivotalCategoryB.rightTrace f = 0 := by
        intro f
        ext
        rw [rightTrace_hom, hneg, zero_smul]
        rfl
      have h1 : IsSpherical (Hopf.FDRep F
          (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)) :=
        isSpherical_typeA_one ξ _
      have h2 : IsSpherical (isTilting (CartanDatum.typeA 1) ξ).FullSubcategory :=
        (isTilting (CartanDatum.typeA 1) ξ).isSpherical_fullSubcategory Fact.out
      refine ⟨⟨fun hdim => absurd (hleft (𝟙 T)) hdim, fun h => absurd h hn2⟩,
        fun _ => ⟨?_, fun f => ⟨hleft f, hright f⟩⟩⟩
      rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
      intro g
      rw [Category.id_comp]
      exact hleft g

end RankOneAndersen

end Tilting.CategorySanity
