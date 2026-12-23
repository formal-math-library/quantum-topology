/-
Tests of the highest weight vector of a Weyl module.
-/
import Canon.Published3.QuantumGroup.WeylVector
import Canon.Lemmas.QuantumGroup.RestrictedVerma
import Canon.Lemmas.Tilting.General.WeylNontrivial
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.WeylIntegrable
import Canon.Lemmas.Tilting.WeylModule

/-!
# The highest weight vector of a Weyl module, tested

It has the weight `x`, it is killed by the divided powers of the `E_i`, and by those of `F_i` above
`x i`; it generates the Weyl module, which makes it the image of the highest weight vector of the
Verma module, the class of `1`.  In the Weyl module of highest weight `0`, a copy of the base ring,
it is `1`.  For a dominant weight of a datum of finite type it is not zero.  In rank one the vectors
`F^(r) v`, `r ≤ n`, are a basis of the Weyl module of highest weight `n`.
-/

namespace Published3

namespace WeylVectorSanity

open QuantumGroup

section General

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- The highest weight vector of the Weyl module of highest weight `x` has the weight `x`. -/
theorem mem_weightSpace :
    weylVector C B ζ x ∈ RestrictedUq.weightSpace (Tilting.WeylModule.action C B ζ x) x :=
  Tilting.WeylModule.highestWeightVector_mem_weightSpace C B ζ x

/-- The divided powers `E_i^(r)`, `r ≥ 1`, kill the highest weight vector. -/
theorem E_smul (i : I) {r : ℕ} (hr : r ≠ 0) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • weylVector C B ζ x = 0 :=
  Tilting.WeylModule.E_smul_highestWeightVector C B ζ x i hr

/-- If `x i = n ≥ 0`, the divided powers `F_i^(r)` with `r > n` kill the highest weight vector. -/
theorem F_smul (i : I) {n : ℕ} (hn : x i = n) {r : ℕ} (hr : n < r) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • weylVector C B ζ x = 0 :=
  Tilting.F_smul_highestWeightVector_eq_zero_of_lt C B ζ x i hn hr

/-- The highest weight vector generates the Weyl module. -/
theorem span_eq_top :
    Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ) {weylVector C B ζ x} = ⊤ :=
  Tilting.WeylModule.span_highestWeightVector C B ζ x

/-- The Weyl module is a quotient of the Verma module `M(x)`, itself a quotient of the quantum
group, in which the class of `1` is the highest weight vector. -/
theorem exists_quotient :
    ∃ π : RestrictedUq.VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
        Tilting.WeylModule C B ζ x,
      Function.Surjective π ∧ π (RestrictedUq.VermaModule.vector C B ζ x) = weylVector C B ζ x := by
  have h := RestrictedUq.VermaModule.lift_vector (weylVector C B ζ x)
    (fun i r hr => E_smul C B ζ x i hr)
    (Tilting.WeylModule.K_smul_highestWeightVector C B ζ x)
    (Tilting.WeylModule.kBinomial_smul_highestWeightVector C B ζ x)
  refine ⟨_, ?_, h⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_eq_top C B ζ x, Submodule.span_singleton_le_iff_mem]
  exact ⟨_, h⟩

/-- The Weyl module of highest weight `0` is a copy of the base ring in which the highest weight
vector is `1`. -/
theorem exists_equiv_zero :
    ∃ e : Tilting.WeylModule C B ζ 0 ≃ₗ[B] B, e (weylVector C B ζ 0) = 1 :=
  ⟨_, Tilting.weylZeroEquiv_highestWeightVector C B ζ⟩

/-- For a Cartan datum of finite type the highest weight vector of a dominant weight is not zero. -/
theorem ne_zero_of_isDominant [Fintype I] {k : Type*} [Field k] (ζ : kˣ) (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x) : weylVector C k ζ x ≠ 0 :=
  Tilting.WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx

end General

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- In rank one the vectors `F^(r) v`, `0 ≤ r ≤ n`, for the highest weight vector `v`, are a basis
of the Weyl module of highest weight `n`, at every unit `ζ` of every commutative ring. -/
theorem exists_basis_F_smul (n : ℕ) (hx : x default = n) :
    ∃ b : Module.Basis (Fin (n + 1)) B (Tilting.WeylModule C B ζ x), ∀ r : Fin (n + 1),
      b r = RestrictedUq.F (RootDatum.rootLattice C) B ζ default (r : ℕ) • weylVector C B ζ x := by
  refine ⟨Module.Basis.ofEquivFun (Tilting.WeylModule.rankOneCoord C B ζ x n hx), fun r => ?_⟩
  apply (Tilting.WeylModule.rankOneCoord C B ζ x n hx).injective
  rw [weylVector, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply,
    Tilting.WeylModule.rankOneCoord_F_smul, Tilting.WeylModule.rankOneCoord_highestWeightVector,
    Sl2Weyl.FDiv_mulVec_single_zero _ _ _ r.2]

end RankOne

end WeylVectorSanity

end Published3
