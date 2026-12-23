/-
Harish-Chandra pairs of a subgroup and of a subalgebra.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Harish-Chandra pairs of a subgroup and of a subalgebra

A subgroup `H` of `K` and a Harish-Chandra pair `(h, K)` give the pair `(h, H)`, in which the Lie
algebra of `H` is a subalgebra of `𝔨`. A subalgebra `𝔞` of `h` that contains `𝔨` and is stable under
`Ad` gives the pair `(𝔞, K)`.

## Main definitions

* `ComplementaryLemmas.HarishChandraPair.ofSubgroup`: the pair `(h, H)`.
* `ComplementaryLemmas.HarishChandraPair.ofSubalgebra`: the pair `(𝔞, K)`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandraPair

variable {k h : Type*} [Field k] [LieRing h] [LieAlgebra k h] {K : Type*} [Group K]
  (P : LieAlgebra.HarishChandraPair k h K)

/-- The Harish-Chandra pair `(h, H)` of a subgroup `H` of `K`: the regular functions and `Ad` are
restricted to `H`, and the Lie algebra of `H` is a subalgebra of `𝔨`. -/
def ofSubgroup (H : Subgroup K) : LieAlgebra.HarishChandraPair k h H :=
  let j : HopfAlgebra.PointDerivation k (P.regular.restrict H).Ring →ₗ⁅k⁆ h :=
    P.lieAlgebra.incl.comp
      (P.lieEquiv.toLieHom.comp (RegularFunctions.subgroupDifferential P.regular H))
  have hj : Function.Injective j := Subtype.val_injective.comp
    (P.lieEquiv.injective.comp (RegularFunctions.subgroupDifferential_injective P.regular H))
  { regular := P.regular.restrict H
    Ad := P.Ad.comp H.subtype
    map_lie κ := P.map_lie κ
    lieAlgebra := j.range
    lieEquiv := LieEquiv.ofInjective j hj
    lieEquiv_adjoint κ ξ := by
      have e := RegularFunctions.differential_adjoint H.subtype
        (RegularFunctions.comp_subtype_mem P.regular H) κ ξ
      exact (congrArg (fun ζ ↦ (P.lieEquiv ζ : h)) e).trans (P.lieEquiv_adjoint κ _)
    exists_hasDerivative x hx := by
      obtain ⟨ℓ, hℓ, h⟩ := P.exists_hasDerivative x hx
      exact ⟨ℓ, hℓ, h.comp_hom H.subtype (RegularFunctions.comp_subtype_mem P.regular H)⟩ }

/-- The Lie algebra of `H` in `h` consists of the elements of `𝔨` that, as point derivations of the
regular functions on `K`, kill the functions vanishing on `H`. -/
theorem mem_lieAlgebra_ofSubgroup {H : Subgroup K} {x : h} :
    x ∈ (ofSubgroup P H).lieAlgebra ↔ ∃ ξ, (P.lieEquiv ξ : h) = x ∧
      ∀ f : P.regular.Ring, (∀ κ ∈ H, P.regular.eval κ f = 0) →
        HopfAlgebra.PointDerivation.toForm k P.regular.Ring ξ f = 0 := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, rfl, RegularFunctions.mem_range_subgroupDifferential.1 ⟨ξ, rfl⟩⟩
  · rintro ⟨ξ, rfl, hξ⟩
    obtain ⟨η, rfl⟩ := RegularFunctions.mem_range_subgroupDifferential.2 hξ
    exact ⟨η, rfl⟩

/-- The Harish-Chandra pair `(𝔞, K)` of a subalgebra `𝔞` of `h` that contains `𝔨` and is stable
under `Ad`. -/
def ofSubalgebra (𝔞 : LieSubalgebra k h) (h𝔞 : P.lieAlgebra ≤ 𝔞)
    (hAd : ∀ κ, ∀ x ∈ 𝔞, (P.Ad κ : Module.End k h) x ∈ 𝔞) :
    LieAlgebra.HarishChandraPair k 𝔞 K where
  regular := P.regular
  Ad := MonoidHom.toHomUnits
    { toFun κ := (P.Ad κ : Module.End k h).restrict (hAd κ)
      map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [LinearMap.coe_restrict_apply, map_one]; rfl
      map_mul' κ κ' := LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [LinearMap.coe_restrict_apply, map_mul]; rfl }
  map_lie κ x y := Subtype.ext (P.map_lie κ x y)
  lieAlgebra := LieSubalgebra.ofLe h𝔞
  lieEquiv := P.lieEquiv.trans (LieSubalgebra.equivOfLe h𝔞)
  lieEquiv_adjoint κ ξ := Subtype.ext (P.lieEquiv_adjoint κ ξ)
  exists_hasDerivative x hx := by
    obtain ⟨ℓ, hℓ, h⟩ := P.exists_hasDerivative x fun h0 ↦ hx (Subtype.ext h0)
    exact ⟨ℓ ∘ₗ 𝔞.toSubmodule.subtype, hℓ, h.comp (fun _ _ ↦ rfl) fun _ _ ↦ rfl⟩

end ComplementaryLemmas.HarishChandraPair
