import Canon.RepresentationTheory.FiniteReductive.Automorphism
import Canon.RepresentationTheory.FiniteReductive.TypeD.Regular
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

noncomputable section

attribute [local instance] arrowAction

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- A torus `S ≤ G = Spec H`: a closed embedding `Spec k[Λ] ↪ G`, `Λ ≅ ℤ^r` the character lattice,
as a surjection of coordinate bialgebras (over `k = k̄` every torus is split).
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
See more: malle-spath-odd-degree, §3, unnumbered (introduced by reference to [BM92]).
Catalogue: rt-con-sylow-d-torus. -/
structure ClosedTorus (k : Type*) [Field k] (H : Type*) [CommRing H] [HopfAlgebra k H]
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] where
  /-- The comorphism `k[G] → k[S] = k[Λ]` of `S ↪ G`. -/
  incl : H →ₐc[k] AddMonoidAlgebra k Λ
  /-- `S ↪ G` is a closed embedding. -/
  surjective : Function.Surjective incl

namespace ClosedTorus

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (S : ClosedTorus k H Λ)

/-- The subgroup `S(k) ≤ G(k)`, the image of `S(k) → G(k)`.
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
See more: malle-spath-odd-degree, §3, unnumbered (introduced by reference to [BM92]).
Catalogue: rt-con-sylow-d-torus. -/
def points : Subgroup (Points k H k) := (pointsComap S.incl k).range

variable [IsAlgClosed k] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : ReductiveGroupWithFrobenius k H ι X Y)

/-- `S` is a `d`-torus (`Φ_d`-torus) of `(G, F)`: `F`-stable (`F^*` descends to some `F_S^*` on
`k[Λ]`) with order polynomial `Φ_d^a`, i.e. `|S^{F^m}| = Φ_d(q^m)^a` (`a = 0` for `S = 1`).
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
See more: malle-spath-odd-degree, §3, unnumbered (introduced by reference to [BM92]).
Catalogue: rt-con-sylow-d-torus. -/
def IsDTorus (d : ℕ) : Prop :=
  ∃ FS : AddMonoidAlgebra k Λ →ₐc[k] AddMonoidAlgebra k Λ,
    (S.incl : H →ₐ[k] AddMonoidAlgebra k Λ).comp (G.frobenius : H →ₐ[k] H) =
      (FS : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ).comp S.incl ∧
    ∃ a : ℕ, IsOrderPolynomial FS G.q (Polynomial.cyclotomic d ℤ ^ a)

/-- `S` is a Sylow `d`-torus: a `d`-torus maximal among the `d`-tori of `(G, F)`
(`S ⊆ S'` iff `ker ι_{S'} ≤ ker ι_S`).
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
See more: malle-spath-odd-degree, §3, unnumbered (introduced by reference to [BM92]).
Catalogue: rt-con-sylow-d-torus. -/
def IsSylowDTorus (d : ℕ) : Prop :=
  S.IsDTorus G d ∧ ∀ (Λ' : Type) [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    (S' : ClosedTorus k H Λ'), S'.IsDTorus G d → RingHom.ker S'.incl ≤ RingHom.ker S.incl →
      RingHom.ker S.incl = RingHom.ker S'.incl

/-- `N = N_{G^F}(S)`: the `F`-fixed `k`-points of `G` normalising `S(k)`.
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
See more: malle-spath-odd-degree, §3, unnumbered (introduced by reference to [BM92]).
Catalogue: rt-con-sylow-d-torus. -/
def normalizerN : Subgroup (Points k H k) :=
  fixedPointSubgroup G.frobenius ⊓ Subgroup.normalizer (S.points : Set (Points k H k))

variable {H' : Type*} [CommRing H'] [HopfAlgebra k H'] {ι' X' Y' : Type*} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
  (R : RegularEmbedding k H H' ι X Y ι' X' Y') {E : Type*} [Group E]
  (φ : E →* MulAut (Points k H' k))

/-- `S̃(k) ≤ G̃(k)`: the image of `S(k)` under `G(k) → G̃(k)` for a regular embedding `G ≤ G̃`.
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
Catalogue: rt-con-sylow-d-torus. -/
def pointsTilde : Subgroup (Points k H' k) := S.points.map (pointsComap R.comorphism k)

/-- `Ñ = N_{G̃^F}(S)`, the `F̃`-fixed points of `G̃(k)` normalising `S̃(k)`, inside the ambient
group `G̃(k) ⋊ E` of conditions `A(d)`, `B(d)` (`E` acting on `G̃(k)` by `φ`).
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
Catalogue: rt-con-sylow-d-torus. -/
def normalizerNt : Subgroup (Points k H' k ⋊[φ] E) :=
  (fixedPointSubgroup R.target.frobenius ⊓
    Subgroup.normalizer (S.pointsTilde R : Set (Points k H' k))).map SemidirectProduct.inl

/-- `C = C_{G̃^F}(S)`, the `F̃`-fixed points of `G̃(k)` centralising `S̃(k)`, inside `G̃(k) ⋊ E`.
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
Catalogue: rt-con-sylow-d-torus. -/
def centralizerC : Subgroup (Points k H' k ⋊[φ] E) :=
  (fixedPointSubgroup R.target.frobenius ⊓
    Subgroup.centralizer (S.pointsTilde R : Set (Points k H' k))).map SemidirectProduct.inl

/-- `N̂ = N_{G^F E}(S)`: the elements of `G^F E ≤ G̃(k) ⋊ E` (`G^F` through `G(k) → G̃(k)`, `E`
through `inr`; `E` is meant to stabilise `G^F`) normalising `S̃(k)`.
See more: cabanes-spath-mckay, §2.D, unnumbered, p. 14, prose.
Catalogue: rt-con-sylow-d-torus. -/
def normalizerNh : Subgroup (Points k H' k ⋊[φ] E) :=
  ((fixedPointSubgroup R.source.frobenius).map
      (SemidirectProduct.inl.comp (pointsComap R.comorphism k)) ⊔ SemidirectProduct.inr.range) ⊓
    Subgroup.normalizer
      (((S.pointsTilde R).map (SemidirectProduct.inl (φ := φ)) : Subgroup _) :
        Set (Points k H' k ⋊[φ] E))

end ClosedTorus

/-- `s ∈ G(k)` is quasi-isolated: `C_G(s)` lies in no proper Levi subgroup, the Levi subgroups of
connected reductive `G` being the centralisers `C_G(S)` of its tori (tested on `k`-points).
See more: malle-spath-odd-degree, p. 31, prose (recalled just before Lemma 8.6).
Catalogue: rt-def-quasi-isolated-element. -/
def IsQuasiIsolated (s : Points k H k) : Prop :=
  ∀ (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (S : ClosedTorus k H Λ),
    Subgroup.centralizer {s} ≤ Subgroup.centralizer (S.points : Set (Points k H k)) →
      Subgroup.centralizer (S.points : Set (Points k H k)) = ⊤

end HopfAlgebra

namespace Subgroup

variable {X : Type*} [Group X]

/-- `Irr(N)`, extended by `0` off `N`: the characters `n ↦ tr(ρ n)` of the irreducible
finite-dimensional complex representations `ρ` of `N`.
See more: cabanes-spath-mckay, 2.19.
Catalogue: rt-def-condition. -/
def irrChars (N : Subgroup X) : Set (X → ℂ) :=
  {χ | (∀ x ∉ N, χ x = 0) ∧ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : FiniteDimensional ℂ V) (ρ : Representation ℂ N V), ρ.IsIrreducible ∧
      ∀ n : N, ρ.character n = χ n}

/-- The stabiliser `K_χ = {g ∈ K | χ^g = χ}`, `χ^g(x) = χ(g⁻¹xg)`.
See more: cabanes-spath-mckay, 2.19.
See more: cabanes-spath-mckay, §4.D, unnumbered (opening paragraph).
Catalogue: rt-def-condition. -/
def charStabilizer (K : Subgroup X) (χ : X → ℂ) : Subgroup X :=
  K ⊓ (MulAction.stabilizer (ConjAct X) χ).comap ConjAct.toConjAct.toMonoidHom

/-- Condition `A` for `N ⊴ Nt, Nh`: some `Nh`-stable `Nt`-transversal `M ⊆ Irr(N)` (one character
in each `Nt`-orbit), each `χ ∈ M` extending to `Nh_χ`. `A(d)`: `N, Ñ, N̂` the normalisers of a
Sylow `d`-torus in `G^F, G̃^F, G^F E(G^F)`; `A(∞)`: `G^F, G̃^F, G^F E(G^F)` (`S = 1`).
See more: cabanes-spath-mckay, 2.19.
See more: cabanes-spath-mckay, 2.17.
See more: cabanes-spath-mckay, §1.E, unnumbered condition A(d), p. 5.
See more: cabanes-spath-mckay, §1.E, unnumbered condition A(∞), p. 5.
Catalogue: rt-def-condition. -/
def IsConditionA (N Nt Nh : Subgroup X) : Prop :=
  ∃ M ⊆ N.irrChars, (∀ χ ∈ N.irrChars, ∃ g ∈ Nt, ConjAct.toConjAct g • χ ∈ M) ∧
    (∀ χ ∈ M, ∀ g ∈ Nt, ConjAct.toConjAct g • χ ∈ M → ConjAct.toConjAct g • χ = χ) ∧
    (∀ g ∈ Nh, ∀ χ ∈ M, ConjAct.toConjAct g • χ ∈ M) ∧
    ∀ χ ∈ M, ∃ ψ ∈ (Nh.charStabilizer χ).irrChars, ∀ n ∈ N, ψ n = χ n

open Pointwise in
/-- Condition `A(∞)`, stabiliser form, for `N ≤ Nt, Nh`: every `χ ∈ Irr(N)` has an
`Nt`-conjugate `χ₀` with `(Nt ⊔ Nh)_{χ₀} = Nt_{χ₀} Nh_{χ₀}` (the source's
`(G̃E)_χ = G̃_χ (GE)_χ`) extending to `Nh_{χ₀}`. For `N ⊴ Nt, Nh` it is equivalent to the
transversal form `IsConditionA` ([S23a, Lem. 2.4]).
See more: cabanes-spath-mckay, §1.E, unnumbered condition A(∞), p. 5.
Catalogue: rt-def-condition-4. -/
def IsConditionAStabilizer (N Nt Nh : Subgroup X) : Prop :=
  ∀ χ ∈ N.irrChars, ∃ g ∈ Nt,
    (((Nt ⊔ Nh).charStabilizer (ConjAct.toConjAct g • χ) : Subgroup X) : Set X) =
        ((Nt.charStabilizer (ConjAct.toConjAct g • χ) : Subgroup X) : Set X) *
          ((Nh.charStabilizer (ConjAct.toConjAct g • χ) : Subgroup X) : Set X) ∧
      ∃ ψ ∈ (Nh.charStabilizer (ConjAct.toConjAct g • χ)).irrChars,
        ∀ n ∈ N, ψ n = (ConjAct.toConjAct g • χ) n

/-- Condition `B(d)` for `N, C ⊴ Nt` (`Nh` acting), over `G ≤ Gt`: (a) every `χ ∈ Irr(N) ∪ Irr(C)`
extends to `Nt_χ`; (b) a `Lin(G̃/G) ⋊ Nh`-equivariant extension map `Λ` for `C ◁ Nt`:
`Λ χ ∈ Irr(Nt_χ)` extends `χ`, `Λ(χ^x) = (Λ χ)^x` (`x ∈ Nh`), `Λ(μχ) = μ Λ χ` (`μ ∈ Irr(Gt)`
linear, trivial on `G`).
See more: cabanes-spath-mckay, 2.20.
See more: cabanes-spath-mckay, §1.E, unnumbered condition B(d), p. 5.
Catalogue: rt-def-condition-b. -/
def IsConditionB (G Gt N Nt Nh C : Subgroup X) : Prop :=
  (∀ K ∈ ({N, C} : Set (Subgroup X)), ∀ χ ∈ K.irrChars,
      ∃ ψ ∈ (Nt.charStabilizer χ).irrChars, ∀ n ∈ K, ψ n = χ n) ∧
    ∃ Λ : (X → ℂ) → X → ℂ, ∀ χ ∈ C.irrChars, Λ χ ∈ (Nt.charStabilizer χ).irrChars ∧
      (∀ c ∈ C, Λ χ c = χ c) ∧
      (∀ x ∈ Nh, Λ (ConjAct.toConjAct x • χ) = ConjAct.toConjAct x • Λ χ) ∧
      ∀ μ ∈ Gt.irrChars, μ 1 = 1 → (∀ g ∈ G, μ g = 1) → Λ (μ * χ) = μ * Λ χ

end Subgroup

namespace ComplementaryLemmas

open Subgroup

variable {X : Type*} [Group X] (T : Subgroup X) (σ : X →* X) (θ : X → ℂ)

/-- The group `N_{G^σ}(T, θ)`: the elements of `G^σ` that normalise `T` and fix `θ` under
conjugation, for a character `θ` of `T^σ`, extended by `0`.
See more: cabanes-spath-mckay, §4.D, unnumbered (opening paragraph).
Catalogue: rt-def-relative-weyl-group. -/
def characterNormalizer : Subgroup X :=
  (σ.eqLocus (MonoidHom.id X) ⊓ normalizer (T : Set X)).charStabilizer θ

/-- The elements of `T^σ` form a normal subgroup of `N_{G^σ}(T, θ)`.
See more: cabanes-spath-mckay, §4.D, unnumbered (opening paragraph).
Catalogue: rt-def-relative-weyl-group. -/
instance normal_fixedPoints_subgroupOf :
    ((T ⊓ σ.eqLocus (MonoidHom.id X)).subgroupOf (characterNormalizer T σ θ)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨hσ, hT⟩ := mem_inf.1 (mem_inf.1 g.2).1
  obtain ⟨hnT, hnσ⟩ := mem_inf.1 (mem_subgroupOf.1 hn)
  exact mem_subgroupOf.2 (mem_inf.2
    ⟨(mem_normalizer_iff.1 hT _).1 hnT, mul_mem (mul_mem hσ hnσ) (inv_mem hσ)⟩)

end ComplementaryLemmas

/-- The relative Weyl group `W(θ) = N_{G^σ}(T, θ) / T^σ` (`σ = uF`) of a maximal torus `T` and a
character `θ ∈ Irr(T^σ)`, extended by `0`: the elements of `G^σ` that normalise `T` and fix `θ`
under conjugation, modulo those of `T`.
See more: cabanes-spath-mckay, §4.D, unnumbered (opening paragraph).
Catalogue: rt-def-relative-weyl-group. -/
abbrev Subgroup.relativeWeylGroup {X : Type*} [Group X] (T : Subgroup X) (σ : X →* X)
    (θ : X → ℂ) : Type _ :=
  ComplementaryLemmas.characterNormalizer T σ θ ⧸
    (T ⊓ σ.eqLocus (MonoidHom.id X)).subgroupOf (ComplementaryLemmas.characterNormalizer T σ θ)

namespace ChevalleyGroup

variable {G : Type*} [Group G]

/-- Hypothesis 5.11: `ε = 1` or `{|Z_1|, |Z_2|} ≠ {4}` (`Z_i` the groups of Lemma 5.3).
See more: cabanes-spath-mckay, Hypothesis 5.11.
Catalogue: rt-def-hypothesis-5-11. -/
def CentreOrderGeneric (ε : ℤˣ) (Z₁ Z₂ : Subgroup G) : Prop :=
  ε = 1 ∨ ¬(Nat.card Z₁ = 4 ∧ Nat.card Z₂ = 4)

/-- Hypothesis 5.15: `ε = -1` and `{|Z_1|, |Z_2|} = {4}`, the complement of Hypothesis 5.11.
See more: cabanes-spath-mckay, Hypothesis 5.15.
Catalogue: rt-def-hypothesis-5-15. -/
def CentreOrderExceptional (ε : ℤˣ) (Z₁ Z₂ : Subgroup G) : Prop :=
  ε = -1 ∧ Nat.card Z₁ = 4 ∧ Nat.card Z₂ = 4

/-- Assumption 6.1: `d ≥ 3` is doubly regular for `(G_j, νF_q)`, `G_j^{νF_q} ≅ D^{ε_j}_{l_j,sc}(q)`,
for some `j` (index `0, 1` for the source's `1, 2`) with `l_j ≥ 4`.
See more: cabanes-spath-mckay, Assumption 6.1.
Catalogue: rt-def-assumption-6-1-doubly-regular-sylow-d-torus-setup-sections-6. -/
def IsDoublyRegularForBlock (l : Fin 2 → ℕ) (ε : Fin 2 → ℤˣ) (d : ℕ) : Prop :=
  ∃ j, 4 ≤ l j ∧ IsDoublyRegular (l j) (ε j) d

end ChevalleyGroup
