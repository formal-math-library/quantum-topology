import Canon.RingTheory.FormalGroup.FormalAModule.Endomorphism
import Canon.RingTheory.FormalGroup.TateModule

noncomputable section

open scoped NNReal

namespace FormalGroup

variable {A : Type*} [CommRing A]

section Galois

variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

attribute [local instance] AlgebraicClosure.spectralValued

/-- The Galois group `Γ = Gal(K_sc/K)` acts on the points `F(K_sc)` by `x ↦ γ(x)`: `γ` preserves
`v` (Mathlib's `spectralNorm_eq_of_equiv`), hence `𝓂[K_sc]`. Through `Pi.mulAction` this is the
coordinatewise action `γ(x_0, x_1, …) = (γx_0, γx_1, …)` on the sequences of `T(F)` and `V(F)`.
See more: Hazewinkel, Formal Groups and Applications, (35.4.1).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
instance Points.instMulAction (F : FormalGroup A) :
    MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (F.Points (AlgebraicClosure K)) where
  smul γ x :=
    have hv (y : AlgebraicClosure K) : Valued.v (γ y) = Valued.v y :=
      NNReal.eq (spectralNorm_eq_of_equiv γ y).symm
    have hx : Valued.v (x.val : AlgebraicClosure K) < 1 :=
      Valuation.Integer.not_isUnit_iff_valuation_lt_one.1
        (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 x.mem))
    ⟨⟨γ x.val, (hv _).trans_le hx.le⟩, (IsLocalRing.mem_maximalIdeal _).2
      (mem_nonunits_iff.2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2
        ((hv (x.val : AlgebraicClosure K)).trans_lt hx)))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Galois

section Topology

variable (L : Type*) [Field L] [Valued L ℝ≥0] [Algebra A (Valued.integer L)]

/-- The topology on `V(F)` defined by the subgroups `U_n = {(0, …, 0, x_{n+1}, x_{n+2}, …)}`: since
`+_F` is coordinatewise, `x + U_n` is the set of sequences agreeing with `x` in the coordinates
`0, …, n`, so it is the topology induced from `∏_n F(L)` with each factor discrete (the
inverse-limit topology with `Λ(F)` discrete), not the valuation topology of `K_sc`.
See more: Hazewinkel, Formal Groups and Applications, (35.4.1).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
instance rationalTateModule.instTopologicalSpace (F : FormalGroup A) (p : ℕ) :
    TopologicalSpace (F.rationalTateModule L p) :=
  .induced (fun x ↦ (x : ℕ → F.Points L)) (@Pi.topologicalSpace ℕ (fun _ ↦ F.Points L) fun _ ↦ ⊥)

/-- The topology on `T(F)` (sequences with `x_0 = 0`): the subspace topology of `T(F) ⊂ V(F)`,
the inverse-limit topology with each `F(L)` discrete.
See more: Hazewinkel, Formal Groups and Applications, (35.4.1).
Catalogue: ht-con-the-galois-action-and-topology-on-t-f-and-v-f. -/
instance tateModuleLimit.instTopologicalSpace (F : FormalGroup A) (p : ℕ) :
    TopologicalSpace (F.tateModuleLimit L p) :=
  .induced (fun x ↦ (x : ℕ → F.Points L)) (@Pi.topologicalSpace ℕ (fun _ ↦ F.Points L) fun _ ↦ ⊥)

/-- The field `K(Λ(F))` obtained from `K` by adjoining all torsion points `Λ(F) ⊂ K_sc` (here
inside any valued extension `L` of `K`, the source's `L = K_sc`). The kernel of the Galois
representation `Γ → GL(V(F))` is its fixing subgroup `Γ_1 = Gal(K_sc/K(Λ(F)))`.
See more: Hazewinkel, Formal Groups and Applications, (35.6.1).
Catalogue: ht-con-galois-representation-on-the-tate-module-of-a-formal-group-l. -/
def torsionField (K : Type*) [Field K] [Algebra K L] (F : FormalGroup A) : IntermediateField K L :=
  IntermediateField.adjoin K ((fun x : F.Points L ↦ (x.val : L)) '' F.torsionPoints L)

/-- `HOM(F, G) = FG_{A(K_sc)}(F, G)`: the homomorphisms of the base changes of `F`, `G` to the
valuation ring `A(L) = 𝒪[L]` (the source's `L = K_sc`), power series with coefficients in `𝒪[L]`.
See more: Hazewinkel, Formal Groups and Applications, (35.5.1).
Catalogue: ht-def-hom-and-end-over-k-sc. -/
abbrev IntegerHom (F G : FormalGroup A) : Type _ :=
  (F.map (algebraMap A (Valued.integer L))).Hom (G.map (algebraMap A (Valued.integer L)))

/-- `END(F) = HOM(F, F)`, the endomorphisms of `F` over `A(K_sc)`; by (23.2.8) the
absolute endomorphism ring `FormalGroup.AbsoluteEnd`, which is a statement.
See more: Hazewinkel, Formal Groups and Applications, (35.5.1).
Catalogue: ht-def-hom-and-end-over-k-sc. -/
abbrev IntegerEnd (F : FormalGroup A) : Type _ := F.IntegerHom L F

open scoped Classical in
/-- `α(x) ∈ G(L)` for a homomorphism `α : F → G` over `A` and `x ∈ F(L)`: the series `α`
(coefficients mapped to `𝒪[L]`) evaluated at `x` by Mathlib's `MvPowerSeries.eval₂`. That value is
returned when it lies in `𝓂[L]`, and the value is `0` only when it does not. Where the series
converges (in `K_sc`, in the complete field `K(x)`: a statement) it lies in `𝓂[L]`; where the series
diverges, `eval₂` returns an unspecified element (the limit of a non-convergent filter), which is
returned as it is, not `0`, whenever it happens to lie in `𝓂[L]`.
See more: Hazewinkel, Formal Groups and Applications, (31.2.7) Isogenies.
Catalogue: ht-con-isogeny-of-formal-groups. -/
def Hom.evalPoint {F G : FormalGroup A} (α : F.Hom G) (x : F.Points L) : G.Points L :=
  let y : Valued.integer L := MvPowerSeries.eval₂ (RingHom.id _) (fun _ ↦ x.val)
    (PowerSeries.map (algebraMap A (Valued.integer L)) α.toPowerSeries)
  if h : y ∈ Valued.maximalIdeal L then ⟨y, h⟩ else 0

/-- `T(α)` and `V(α)`: the coordinatewise map `(x_n) ↦ (α(x_n))` of sequences in `F(L)`, sending
`T(F)` to `T(G)` and `V(F)` to `V(G)` (statements; `V(α)` an isomorphism for `α ≠ 0`).
See more: Hazewinkel, Formal Groups and Applications, (31.2.7) Isogenies.
Catalogue: ht-con-isogeny-of-formal-groups. -/
def Hom.tateMap {F G : FormalGroup A} (α : F.Hom G) (x : ℕ → F.Points L) : ℕ → G.Points L :=
  fun n ↦ α.evalPoint L (x n)

/-- The image `α_* T(F) = V(α)(T(F)) ⊂ V(G)` of `T(F)` under an isogeny `α : F → G`: a sublattice
of `T(G)` (a statement); `L ↦ V(α)⁻¹ L` matches isogenies out of `F` with superlattices of `T(F)`.
See more: Hazewinkel, Formal Groups and Applications, (31.2.7) Isogenies.
Catalogue: ht-con-isogeny-of-formal-groups. -/
def Hom.tateImage {F G : FormalGroup A} (α : F.Hom G) (p : ℕ) : Set (ℕ → G.Points L) :=
  α.tateMap L '' F.tateModuleLimit L p

end Topology

section Absolute

variable {B : Type*} [CommRing B]

/-- The absolute endomorphism ring `END(F)` of a formal group law `F` over `B` (ring of integers
of `L`): the endomorphisms `α(X) ∈ C[[X]]` of `F`, with `C` coming from an extension of `L`; all
such `C` lie in the integral closure of `B` in an algebraic closure `Ω`, so `END(F)` is taken to
be the endomorphisms of `F` over that integral closure.
Here `Ω` is any algebraically closed field with `algebraMap B Ω` injective (`FaithfulSMul B Ω`):
it contains an algebraic closure of `Frac B`, where all integral elements lie, so `END(F)` does
not depend on `Ω`. Without injectivity `Ω` may have characteristic `2` over `B = ℤ_2`, making the
Frobenius `X ^ 2` an endomorphism of `Ĝ_a`.
See more: Hazewinkel, Formal Groups and Applications, (23.2.8).
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
abbrev AbsoluteEnd (F : FormalGroup B) (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra B Ω]
    [FaithfulSMul B Ω] : Type _ :=
  (F.map (algebraMap B (integralClosure B Ω))).Hom (F.map (algebraMap B (integralClosure B Ω)))

end Absolute

end FormalGroup

/-- The absolute endomorphism ring `END(F)` of a formal `A`-module `F` over `B`: `A-End_C(F)` for
`C` the integral closure of `B` in an algebraic closure `Ω` of `L = Frac B` (a ring). As for
`FormalGroup.AbsoluteEnd`, `Ω` is any algebraically closed field with `algebraMap B Ω` injective.
See more: Hazewinkel, Formal Groups and Applications, (23.2.8).
Catalogue: ht-def-absolute-endomorphism-ring-end-f-x-y. -/
abbrev FormalAModule.AbsoluteEnd {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : FormalAModule A B) (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra B Ω]
    [FaithfulSMul B Ω] [Algebra A Ω] [IsScalarTower A B Ω] : Type _ :=
  M.End (integralClosure B Ω)
