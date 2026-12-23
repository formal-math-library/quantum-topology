import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Finset.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

noncomputable section

open Multiplicative commutatorElement

namespace ChevalleyGroup

/-- The basis vector `e_{n+1}` of `ℤ^l` (zero when `n ≥ l`).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-root-systems-type-d-b. -/
def unitVec (l n : ℕ) : Fin l → ℤ := fun j => if (j : ℕ) = n then 1 else 0

/-- `Φ = {±e_i ± e_j | i ≠ j}`, the roots of type `D_l`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-root-systems-type-d-b. -/
def rootsD (l : ℕ) : Set (Fin l → ℤ) :=
  {v | ∃ i j : ℕ, i < l ∧ j < l ∧ i ≠ j ∧ ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    v = a • unitVec l i + b • unitVec l j}

/-- `Φ̄ = Φ ∪ {±e_i}`, the roots of type `B_l`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-root-systems-type-d-b. -/
def rootsB (l : ℕ) : Set (Fin l → ℤ) :=
  rootsD l ∪ {v | ∃ i < l, v = unitVec l i ∨ v = -unitVec l i}

/-- The base `Δ` of `Φ`: `α_1 = e_1 + e_2`, `α_i = e_i - e_{i-1}` (`i ≥ 2`); index `i` is `α_{i+1}`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-root-systems-type-d-b. -/
def simpleRootD (l : ℕ) (i : Fin l) : Fin l → ℤ :=
  if (i : ℕ) = 0 then unitVec l 0 + unitVec l 1 else unitVec l i - unitVec l (i - 1)

/-- The base `Δ̄` of `Φ̄`: `ᾱ_1 = e_1`, `ᾱ_i = α_i` (`i ≥ 2`).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-root-systems-type-d-b. -/
def simpleRootB (l : ℕ) (i : Fin l) : Fin l → ℤ :=
  if (i : ℕ) = 0 then unitVec l 0 else simpleRootD l i

/-- `Ψ ∩ ⟨e_i | i ∈ I⟩_ℤ` (vectors supported on `I`, 0-based): `R̄_I = rootsOn (rootsB l) I`,
`R_I = Φ ∩ R̄_I = rootsOn (rootsD l) I`.
See more: cabanes-spath-mckay, Notation 3.1, p. 16.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
def rootsOn {l : ℕ} (Ψ : Set (Fin l → ℤ)) (I : Set ℕ) : Set (Fin l → ℤ) :=
  Ψ ∩ {v | ∀ j : Fin l, (j : ℕ) ∉ I → v j = 0}

variable {F : Type*} [Field F] {l : ℕ} {G : Type*} [Group G]

/-- `n_α(t) = x_α(t) x_{-α}(-t⁻¹) x_α(t)`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
def weylElt (x : (Fin l → ℤ) → Multiplicative F →* G) (α : Fin l → ℤ) (t : Fˣ) : G :=
  x α (ofAdd (t : F)) * x (-α) (ofAdd (-((t⁻¹ : Fˣ) : F))) * x α (ofAdd (t : F))

/-- `h_α(t) = n_α(t) n_α(1)⁻¹`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
def torusElt (x : (Fin l → ℤ) → Multiplicative F →* G) (α : Fin l → ℤ) (t : Fˣ) : G :=
  weylElt x α t * (weylElt x α 1)⁻¹

open scoped Classical in
/-- A Chevalley system in `G` (base `Δ`, root strings of length `≤ 2`): `x_α(t)` trivial off `Φ`,
injective on `Φ`, generating `G`; Steinberg's relations (`N_{α,β} = ±(r+1)`, rank one, `h_α`
multiplicative); `(t_i) ↦ ∏ h_{α_i}(t_i)` injective (simply connected). `Φ = Φ̄`: `B_{l,sc}(F)`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
structure System (F : Type*) [Field F] {l : ℕ} (Φ : Set (Fin l → ℤ)) (Δ : Fin l → Fin l → ℤ)
    (G : Type*) [Group G] where
  /-- The root elements `t ↦ x_α(t)`. -/
  x : (Fin l → ℤ) → Multiplicative F →* G
  x_eq_one : ∀ α ∉ Φ, x α = 1
  x_injective : ∀ α ∈ Φ, Function.Injective (x α)
  closure_eq_top : Subgroup.closure (⋃ α ∈ Φ, Set.range (x α)) = ⊤
  commutator : ∀ α ∈ Φ, ∀ β ∈ Φ, α + β ≠ 0 → ∃ c₁ c₂ c₃ : ℤˣ, ∀ t u : F,
    ⁅x α (ofAdd t), x β (ofAdd u)⁆ =
      x (α + β) (ofAdd (((c₁ : ℤ) * if β - α ∈ Φ then 2 else 1 : ℤ) * t * u)) *
      x (2 • α + β) (ofAdd ((c₂ : ℤ) * t ^ 2 * u)) * x (α + 2 • β) (ofAdd ((c₃ : ℤ) * t * u ^ 2))
  weyl_conj : ∀ α ∈ Φ, ∀ (t : Fˣ) (u : F), weylElt x α t * x α (ofAdd u) * (weylElt x α t)⁻¹ =
    x (-α) (ofAdd (-((t⁻¹ : Fˣ) : F) ^ 2 * u))
  torusElt_mul : ∀ α ∈ Φ, ∀ t u : Fˣ, torusElt x α (t * u) = torusElt x α t * torusElt x α u
  simplyConnected : ∀ t : Fin l → Fˣ, (List.ofFn fun i => torusElt x (Δ i) (t i)).prod = 1 → t = 1

namespace System

variable {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ} (S : System F Φ Δ G)

/-- The maximal torus `T = ⟨h_α(t)⟩` (its `F`-points for `F` algebraically closed).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
def torus : Subgroup G := Subgroup.closure (⋃ α ∈ Φ, Set.range (torusElt S.x α))

/-- `N̄ = ⟨n_α(t)⟩ = N_Ḡ(T)`, as `⟨n_α(t)⟩ ∩ N_Ḡ(T)` (the intersection is redundant).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
abbrev weylNormalizer : Subgroup G :=
  Subgroup.closure (⋃ α ∈ Φ, Set.range (weylElt S.x α)) ⊓ Subgroup.normalizer (S.torus : Set G)

/-- `T ∩ A` is normal in `A ⊓ N_G(T)`, so `N/T` is a group for `N ≤ N_G(T)`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
instance normal_subgroupOf_inf_normalizer (T A : Subgroup G) :
    (T.subgroupOf (A ⊓ Subgroup.normalizer (T : Set G))).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right

/-- The Weyl group `W̄ = N̄/T`; `ρ̄ : N̄ → W̄` is `QuotientGroup.mk'`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
abbrev WeylGroup := S.weylNormalizer ⧸ S.torus.subgroupOf S.weylNormalizer

variable (S : System F (rootsB l) (simpleRootB l) G)

/-- `G = ⟨X_α | α ∈ Φ⟩ = D_{l,sc}(F) = Spin_{2l}(F)` inside `Ḡ = B_{l,sc}(F)`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
def typeDSubgroup : Subgroup G := Subgroup.closure (⋃ α ∈ rootsD l, Set.range (S.x α))

/-- `N = N_G(T)`, as `G ∩ N̄`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
abbrev typeDNormalizer : Subgroup G := (S.typeDSubgroup ⊓ Subgroup.closure
  (⋃ α ∈ rootsB l, Set.range (weylElt S.x α))) ⊓ Subgroup.normalizer (S.torus : Set G)

/-- The Weyl group `W = N/T` of `G`; `ρ : N → W` is `QuotientGroup.mk'`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
abbrev TypeDWeylGroup := S.typeDNormalizer ⧸ S.torus.subgroupOf S.typeDNormalizer

/-- `h_I(ζ) = ∏_{i ∈ I} h_{e_i}(ζ)` (in increasing order of `i`).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
def torusEltOn (I : Finset (Fin l)) (ζ : Fˣ) : G :=
  (((List.finRange l).filter fun i => i ∈ I).map fun i => torusElt S.x (unitVec l i) ζ).prod

/-- `n°_1 = n_{e_1}(ϖ)` for a fixed `ϖ ∈ F^×` with `ϖ² = -1` (forcing `ϖ = 1` when `p = 2`).
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
def graphWeylElt (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) : G := weylElt S.x (unitVec l 0) ϖ

/-- The adjoint quotient `π : G → H = G/Z(G)` (`= G_ad(F)` for `F` algebraically closed).
See more: cabanes-spath-mckay, Notation 3.1, p. 16.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
def adjointQuotient : S.typeDSubgroup →* S.typeDSubgroup ⧸ Subgroup.center S.typeDSubgroup :=
  QuotientGroup.mk' _

/-- `π_SO : Spin_{2l}(F) → SO_{2l}(F) = G/⟨h_0⟩`, `h_0 = h_{e_1}(-1)` (central in `Ḡ`).
See more: cabanes-spath-mckay, Notation 3.1, p. 16.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
def orthogonalQuotient : S.typeDSubgroup →* S.typeDSubgroup ⧸
    (Subgroup.normalClosure {torusElt S.x (unitVec l 0) (-1)}).subgroupOf S.typeDSubgroup :=
  QuotientGroup.mk' _

/-- `T_I = T ∩ ⟨X_α | α ∈ R̄_I⟩` (so `T_{{i}} = h_{e_i}(F^×)`).
See more: cabanes-spath-mckay, Notation 3.1, p. 16.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
def torusOn (I : Set ℕ) : Subgroup G :=
  S.torus ⊓ Subgroup.closure (⋃ α ∈ rootsOn (rootsB l) I, Set.range (S.x α))

/-- `G_I = ⟨T_I, X_α | α ∈ R_I⟩`; `D_{k,sc}(F) = G_k = G_{[k]}` (Notation 3.15), `[k] = {i < k}`.
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
def levelSubgroup (I : Set ℕ) : Subgroup G :=
  S.torusOn I ⊔ Subgroup.closure (⋃ α ∈ rootsOn (rootsD l) I, Set.range (S.x α))

/-- A standard Frobenius `F_q : x_α(t) ↦ x_α(t^q)` of `Ḡ`, `q > 1` (for `F = F̄_p`, `q = p^f`,
`f ≥ 1`; `q = 1` would give the identity).
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
structure StandardFrobenius (q : ℕ) where
  /-- The endomorphism `F_q`. -/
  toHom : G →* G
  map_x : ∀ α (t : F), toHom (S.x α (ofAdd t)) = S.x α (ofAdd (t ^ q))
  one_lt : 1 < q

/-- `D^ε_{k,sc}(q) = G_k^F`, `F = F_q` (`ε = 1`) or `γF_q` (`ε = -1`), `γ` conjugation by `n°_1`.
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
def smallRankFinite (k : ℕ) {q : ℕ} (φ : S.StandardFrobenius q) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1})
    (ε : ℤˣ) : Subgroup G := S.levelSubgroup {i | i < k} ⊓ MonoidHom.eqLocus (MonoidHom.id G)
  (if ε = 1 then φ.toHom else (MulAut.conj (S.graphWeylElt ϖ)).toMonoidHom.comp φ.toHom)

/-- `G_i = G_{J_i}` for `J_1 = [l_1]`, `J_2 = l̲ \ J_1` (`= T_i = T_{J_i}` if `l_i = 1`, else
`⟨X_α | α ∈ R_i⟩`); the index `i = 0, 1` is the source's `1, 2`.
See more: cabanes-spath-mckay, Notation 5.1, p. 38.
Catalogue: rt-not-subgroups-g1-g2-t1-t2-g-d-l-sc. -/
def blockSubgroup (l₁ : ℕ) (i : Fin 2) : Subgroup G :=
  S.levelSubgroup (if i = 0 then {j | j < l₁} else {j | l₁ ≤ j})

end System
end ChevalleyGroup
