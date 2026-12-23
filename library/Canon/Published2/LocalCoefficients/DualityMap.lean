import Canon.Lemmas.Links2.LocalCoefficients.CapSubspace
import Canon.Lemmas.Links2.LocalCoefficients.Classes

/-!
# The duality map with local coefficients

Let `S` and `T` be subspaces of a space `X`.  The cap product with a fixed chain `z` that is a cycle
relative to `S` and `T` gives a map from the cohomology of the pair `(X, S)` to the homology of the
pair `(X, T)`.  If `X` is a compact manifold whose boundary is divided into `S` and `T`, and `z`
represents its fundamental class, this is the map of Poincaré–Lefschetz duality.

## Main definitions

* `Published2.LocalCoefficients.triadCycles M S T n`: the `n`-cycles relative to `S` and `T`.
* `Published2.LocalCoefficients.dualityMap L h z`: the map `H^q(X, S; L) → H_p(X, T; L ⊗ M)`.
-/

universe u v w w'

open Published2.Algebra

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The module of the **cycles relative to two subspaces** `S` and `T` of a space `X`, with
coefficients in the system `M` on `X`: the singular chains whose boundary is the sum of a chain of
`S` and a chain of `T`. In degree zero every chain is one.

See more: fnop-foundations-four-manifolds p.135 -/
def triadCycles (M : LocalSystem.{u, v, w} R X) (S T : Set X) : (n : ℕ) → Submodule R (Chain M n)
  | 0 => ⊤
  | n + 1 => (chainsIn M S n ⊔ chainsIn M T n).comap (boundary M n)

/-- The boundary of a cycle relative to two subspaces. -/
private theorem exists_add_eq_boundary {M : LocalSystem.{u, v, w} R X} {S T : Set X} {n : ℕ}
    {z : Chain M (n + 1)} (hz : z ∈ triadCycles M S T (n + 1)) :
    ∃ s ∈ chainsIn M S n, ∃ t ∈ chainsIn M T n, s + t = boundary M n z :=
  Submodule.mem_sup.1 hz

variable (L : LocalSystem.{u, v, w} R X) {M : LocalSystem.{u, v, w'} R X} {S T : Set X} {p q n : ℕ}

variable {L} in
/-- The cap product of a relative cocycle of `(X, S)` with a cycle relative to `S` and `T` is a
relative cycle of `(X, T)`. -/
theorem cap_mem_relativeCycles (h : p + q = n) {z : Chain M n} (hz : z ∈ triadCycles M S T n)
    {c : Cochain L q} (hc : c ∈ relativeCocycles L S q) :
    cap L M h c z ∈ relativeCycles (tensor L M) T p := by
  cases p with
  | zero => trivial
  | succ p =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨s, hs, t, ht, e⟩ := exists_add_eq_boundary hz
    change boundary _ p _ ∈ chainsIn _ T p
    rw [boundary_cap, ← e, map_add, cap_eq_zero _ hc.1 hs, LinearMap.mem_ker.1 hc.2, map_zero,
      LinearMap.zero_apply, smul_zero, zero_add, add_zero]
    exact cap_mem_chainsIn _ c ht

variable {L} in
/-- The cap product of a relative coboundary with a cycle relative to `S` and `T` is a boundary up
to a chain of `T`. -/
private theorem exists_boundary_sub_cap (h : p + q = n) {z : Chain M n}
    (hz : z ∈ triadCycles M S T n) {c : relativeCocycles L S q}
    (hc : relativeCocycleClass L S q c = 0) :
    ∃ d, boundary (tensor L M) p d - cap L M h c z ∈ chainsIn (tensor L M) T p := by
  cases q with
  | zero =>
    refine ⟨0, ?_⟩
    rw [(relativeCocycleClass_zero_eq_zero_iff L S c).1 hc, map_zero, map_zero,
      LinearMap.zero_apply, sub_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨e, he, hc⟩ := (relativeCocycleClass_succ_eq_zero_iff L S c).1 hc
    obtain ⟨s, hs, t, ht, hz⟩ := exists_add_eq_boundary hz
    refine ⟨(-1 : ℤ) ^ (p + 1) • cap L M (p := p + 1) (q := q) (by omega) e z, ?_⟩
    rw [map_zsmul, boundary_cap, ← hc, ← hz, map_add, cap_eq_zero _ he hs, zero_add, smul_add,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, add_sub_cancel_right]
    exact zsmul_mem (cap_mem_chainsIn _ e ht) _

/-- The **duality map** `H^q(X, S; L) → H_p(X, T; L ⊗ M)`, for `p + q = n`, given by an `n`-chain
`z` with coefficients in `M` that is a cycle relative to the subspaces `S` and `T`: it sends the
class of a relative cocycle `c` to the class of the cap product `c ∩ z`.

See more: fnop-foundations-four-manifolds p.135
Convention: `R` is commutative, `M` is any system and `⊗` is over `R`; in the source `L` is a bimodule over any ring and the fundamental group, `M` is `ℤ` and `⊗` is over `ℤ`, which for commutative `R` is the case `M = R` here. -/
def dualityMap (h : p + q = n) (z : triadCycles M S T n) :
    relativeCohomology L S q →ₗ[R] relativeHomology (tensor L M) T p :=
  factor (surjective_relativeCocycleClass L S q)
    (relativeCycleClass (tensor L M) T p ∘ₗ
      ((cap L M h).flip z.1).restrict fun _ => cap_mem_relativeCycles h z.2)
    fun _ hc =>
      (relativeCycleClass_eq_zero_iff (tensor L M) T _).2 (exists_boundary_sub_cap h z.2 hc)

end Published2.LocalCoefficients
