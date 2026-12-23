import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

universe u

open CategoryTheory

namespace Rep

variable {k G G' : Type u} [CommRing k] [Group G] [Group G']

/-- Let `M` be a `G`-module and `M'` a `G'`-module. A homomorphism `α : G' → G` and a `k`-linear
map `β : M → M'` are compatible if `β(α(g)m) = g(β(m))` for all `g ∈ G'`, `m ∈ M`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, Definition 1.8.1, Proposition 1.8.2; Sharifi,
Algebraic Number Theory, Definition A.8.1.
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
structure IsCompatiblePair (M : Rep.{u} k G) (M' : Rep.{u} k G') (α : G' →* G)
    (β : M →ₗ[k] M') : Prop where
  /-- Compatibility: `β(α(g)m) = g(β(m))`. -/
  map_ρ : ∀ (g : G') (m : M), β (M.ρ (α g) m) = M'.ρ g (β m)

namespace IsCompatiblePair

variable {M : Rep.{u} k G} {M' : Rep.{u} k G'} {α : G' →* G} {β : M →ₗ[k] M'}

/-- A compatible pair `(α, β)` is the same as a `G'`-module map `β : Res_α(M) ⟶ M'`, where
`Res_α(M)` is `M` with `G'` acting through `α`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, Definition 1.8.1, Proposition 1.8.2; Sharifi,
Algebraic Number Theory, Definition A.8.1.
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
noncomputable def hom (h : IsCompatiblePair M M' α β) : res α M ⟶ M' :=
  ConcreteCategory.ofHom (C := Rep.{u} k G') ⟨β, fun g => LinearMap.ext (h.map_ρ g)⟩

/-- The homomorphism of cochain complexes `C^•(G,M) → C^•(G',M')`, `φ ↦ β ∘ φ ∘ αʳ`, defined by a
compatible pair.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, Definition 1.8.1, Proposition 1.8.2; Sharifi,
Algebraic Number Theory, Definition A.8.1.
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
noncomputable def cochainsMap (h : IsCompatiblePair M M' α β) :
    groupCohomology.inhomogeneousCochains M ⟶ groupCohomology.inhomogeneousCochains M' :=
  groupCohomology.cochainsMap α h.hom

/-- The homomorphism `Hʳ(G,M) → Hʳ(G',M')` induced by a compatible pair, given by
`groupCohomology.map`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, Proposition 1.8.2; Sharifi, Algebraic Number Theory.
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
noncomputable def cohomologyMap (h : IsCompatiblePair M M' α β) (r : ℕ) :
    groupCohomology M r ⟶ groupCohomology M' r :=
  groupCohomology.map α h.hom r

end IsCompatiblePair

end Rep

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (S : Subgroup G) [S.FiniteIndex]

/-- The relative norm `Nm_{G/S} : M^S → M^G` for a subgroup `S` of finite index in `G`:
`Nm_{G/S}(m) = Σ_{s} s·m`, the sum taken over the left cosets `sS`, one representative `s`
for each (the summand `s·m` depends only on the coset, as `m` is `S`-invariant); it lands in
`M^G`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Snowden, Math 776: Group cohomology, §6, Proposition 6.1.
Catalogue: nt-def-relative-norm-map-for-a-finite-index-subgroup. -/
noncomputable def relNorm : (invariants (ρ.comp S.subtype)) →ₗ[k] ρ.invariants :=
  let _ := S.fintypeQuotientOfFiniteIndex
  LinearMap.codRestrict ρ.invariants
    (∑ q : G ⧸ S, Quotient.liftOn' q (fun g => ρ g ∘ₗ (invariants (ρ.comp S.subtype)).subtype)
      fun a b hab => by
        ext m
        have hm := m.2 ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, MonoidHom.comp_apply,
          Subgroup.subtype_apply] at hm ⊢
        rw [← mul_inv_cancel_left a b, map_mul, Module.End.mul_apply, hm])
    fun m => (mem_invariants _ _).2 fun h => by
      simp only [LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H g =>
        change ρ h (ρ g m) = ρ (h * g) m
        rw [map_mul, Module.End.mul_apply]

end Representation

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]

open scoped Classical in
/-- The canonical `G`-module map `Ind_S^G(M) → M`, `φ ↦ Σ_{s} s·φ(s⁻¹)` (`s` running over left coset
representatives of `S`), for `S` of finite index; `Ind_S^G(M)` is Mathlib's
`Coind_S^G(Res M) = {φ : G → M | φ(tg) = tφ(g), t ∈ S}`, with `G` acting by right translation.
It is the counit of the adjunction `Coind_S^G ⊣ Res_S` (Mathlib's `coindResAdjunction`).
Original citation: Milne, Class Field Theory, Chapter II.
See more: Snowden, Math 776: Group cohomology, §6, Proposition 6.1.
Catalogue: nt-def-corestriction-map. -/
noncomputable def coindNorm : coind S.subtype (res S.subtype M) ⟶ M :=
  (coindResAdjunction k S).counit.app M

end Rep

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex]

/-- The corestriction `Cor : Hⁿ(S,M) → Hⁿ(G,M)` for `S` of finite index in `G`: the inverse of
Shapiro's isomorphism `Hⁿ(G, Ind_S^G M) ≅ Hⁿ(S, M)` followed by the map induced by the canonical
`G`-map `Ind_S^G(M) → M`, `φ ↦ Σ_s s·φ(s⁻¹)` (`Rep.coindNorm`).
Original citation: Milne, Class Field Theory, Chapter II.
See more: Snowden, Math 776: Group cohomology, §6, Proposition 6.1.
Catalogue: nt-def-corestriction-map. -/
noncomputable def cores (n : ℕ) :
    groupCohomology (Rep.res S.subtype M) n ⟶ groupCohomology M n :=
  (coindIso (Rep.res S.subtype M) n).inv ≫ map (MonoidHom.id G) (M.coindNorm S) n

end groupCohomology
