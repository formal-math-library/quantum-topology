import Canon.RingTheory.ClusterAlgebra.QuantumSeed
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible
import Canon.Skein.MultiCurve.DehnThurston
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Canon.RingTheory.Filtration.AssociatedGraded
import Canon.Skein.QuantumTorus.Based
import Canon.AlgebraicGeometry.Group.LatticeTorus
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace ClusterAlgebra

/-- A feed `i = (I, ε, d)`: an exchange matrix of integers on a finite index set `I`, together with
a positive integer multiplier `d_a` for each index, for which `ε̂_ab = ε_ab / d_b` is skew-symmetric.
A feed carries no variables and has no frozen indices: all entries of `ε` are integers.

See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the feed (I, ε, d) of section 2.1, in the version without frozen indices; the skew symmetry of `ε̂` is written with the denominators cleared, `ε_ab d_a = −ε_ba d_b`. -/
@[ext] structure Feed (I : Type*) [Finite I] where
  /-- The exchange matrix `ε`. -/
  ε : Matrix I I ℤ
  /-- The multipliers `d_a`. -/
  d : I → ℤ
  d_pos : ∀ a, 0 < d a
  /-- `ε̂_ab = ε_ab d_b⁻¹` is skew-symmetric (denominators cleared). -/
  skew : ∀ a b, ε a b * d a = -(ε b a * d b)

namespace Feed

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The feed `σ · i` to which a bijection `σ` of the index set carries a feed `i`, so that `σ` is
an isomorphism of feeds from `i` to it: `ε'_{σa σb} = ε_ab` and `d'_{σa} = d_a`.  The bijection is
an automorphism of `i` exactly when `σ · i = i`.  A mutation along a bijection `µ_k` is the
mutation followed by this transport along `µ_k`.

See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the index set is fixed, so the bijection is a permutation of it, applied on the left: the new entry at `(σa, σb)` is the old one at `(a, b)`. -/
def relabel (σ : Equiv.Perm I) (i : Feed I) : Feed I where
  ε := i.ε.submatrix σ.symm σ.symm
  d := i.d ∘ σ.symm
  d_pos _ := i.d_pos _
  skew _ _ := i.skew _ _

/-- The mutation `μ_k(i)` of a feed in the direction `k`: the multipliers stay, the entries in the
row and in the column of `k` change sign, and any other entry changes from `ε_ab` to
`ε_ab + |ε_ak| ε_kb` where `ε_ak ε_kb > 0` and stays otherwise.  The last two cases are written
as one formula, `ε_ab + [ε_ak]₊[ε_kb]₊ − [−ε_ak]₊[−ε_kb]₊`.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-moduli-local-systems p.153
Convention: the standard setting without frozen vertices (`I₀ = ∅`), so all entries and multipliers are integers as for feeds; the printed bijection `µ_k : I → I′` is the identity. -/
def mutate (i : Feed I) (k : I) : Feed I where
  ε := Matrix.of fun a b => if a = k ∨ b = k then -i.ε a b else
    i.ε a b + max (i.ε a k) 0 * max (i.ε k b) 0 - max (-i.ε a k) 0 * max (-i.ε k b) 0
  d := i.d
  d_pos := i.d_pos
  skew a b := by
    have key : ∀ x y c e : ℤ, 0 ≤ c → 0 ≤ e → x * c = -(y * e) →
        max x 0 * c = max (-y) 0 * e ∧ max (-x) 0 * c = max y 0 * e := fun x y c e hc he h => by
      rw [max_mul_of_nonneg _ _ hc, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ hc,
        max_mul_of_nonneg _ _ he, zero_mul, zero_mul, neg_mul, neg_mul, h, neg_neg]
      exact ⟨rfl, rfl⟩
    have hd : ∀ a, 0 ≤ i.d a := fun a => by linarith [i.d_pos a]
    obtain ⟨e1, e2⟩ := key _ _ _ _ (hd a) (hd k) (i.skew a k)
    obtain ⟨e3, e4⟩ := key _ _ _ _ (hd k) (hd b) (i.skew k b)
    by_cases hc : a = k ∨ b = k
    · simp only [Matrix.of_apply, if_pos hc, if_pos hc.symm]
      linear_combination -i.skew a b
    · simp only [Matrix.of_apply, if_neg hc, if_neg (fun h : b = k ∨ a = k => hc h.symm)]
      linear_combination i.skew a b + max (i.ε k b) 0 * e1 - max (-i.ε k b) 0 * e2 +
        max (-i.ε k a) 0 * e3 - max (i.ε k a) 0 * e4

variable {K : Type*} [Field K]
/-- The mutation `μ_k : X_i → X_{μ_k i}` of feed X-tori, by its pullbacks of coordinates:
`μ_k^* X'_k = X_k⁻¹`, `μ_k^* X'_a = X_a (1 + X_k^{−sgn ε_ak})^{−ε_ak}`;
the printed `µ_k : I → I′` is taken as the identity of `I`.
`x` are the coordinates of the source torus `X_i`; the output is the pullbacks of those of
`X_{μ_k i}`; since `0⁻¹ = 0`, values at `x k = 0` or `1 + (x k)^{±1} = 0` are junk.
See more: fock-goncharov-quantum-dilogarithm, §2.1, unnumbered, formula (17).
Catalogue: qt-def-cluster-mutation.
Convention: total in `x`, with the field's `0⁻¹ = 0`: where `x k = 0` or `1 + (x k)^{±1} = 0`, outside the rational map's domain, the value is junk; no hypothesis excludes these points. -/
def mutateXCluster (i : Feed I) (k : I) (x : I → K) : I → K :=
  fun a => if a = k then (x k)⁻¹ else x a * (1 + x k ^ (-(i.ε a k).sign)) ^ (-i.ε a k)

/-- The mutation `μ_k : A_i → A_{μ_k i}` of feed A-tori, FG (18), by its pullback of coordinates:
`μ_k^* A'_a = A_a` (`a ≠ k`), `μ_k^* A'_k = A_k⁻¹(∏_{ε_kb>0} A_b^{ε_kb} + ∏_{ε_kb<0} A_b^{−ε_kb})`;
automorphisms act by `σ^* A'_{σa} = A_a`, i.e. `x ∘ σ.symm`.
`µ_k : I → I′` is identified with the identity on `I`. Total in `x`: where `x k = 0`, outside
the torus, `(x k)⁻¹ = 0` and the new `k`-coordinate is the junk value `0`; no hypothesis
`x k ≠ 0` is carried.
See more: fock-goncharov-quantum-dilogarithm, §2.1, unnumbered, formula (18).
Catalogue: qt-con-a-cluster-mutation-formula-exchange-relation.
Convention: total in `x`, with the field's `0⁻¹ = 0`: where `x k = 0`, outside the torus, the new `k`-th coordinate is the junk value `0`; no hypothesis `x k ≠ 0` is carried. -/
def mutateACluster (i : Feed I) (k : I) (x : I → K) : I → K :=
  Function.update x k ((x k)⁻¹ * (∏ b, x b ^ (i.ε k b).toNat + ∏ b, x b ^ (-i.ε k b).toNat))

/-- Cluster equivalence of feeds: a cluster transformation, a finite composite of mutations and
of isomorphisms of feeds, carries `i` to `j`.  The class `|i|` is `{j | i.ClusterEquivalent j}`.
For a nonempty index set this is also the relation generated by the mutations alone when each is
allowed any bijection `µ_k` of the indices.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: feeds on one index set, as any two related feeds have index sets in bijection (across index sets: `Cluster.RationalFeed.IsClusterEquivalent`); a mutation along a bijection `µ_k` is `mutate k` then a relabelling, so every relabelling is a step. -/
def ClusterEquivalent : Feed I → Feed I → Prop :=
  Relation.ReflTransGen fun i j => (∃ k, j = i.mutate k) ∨ ∃ σ, j = i.relabel σ

end Feed

end ClusterAlgebra

/-- The affine closure `Spec O(Y)` of a scheme `Y`, `O(Y) = Γ(Y, ⊤)` its ring of regular functions.
See more: fock-goncharov-quantum-dilogarithm, §2.1, unnumbered (recalled standard notion).
Catalogue: qt-def-affine-closure-relative-spec-of-global-sections. -/
def AlgebraicGeometry.Scheme.affineClosure (Y : Scheme) : Scheme := Spec Γ(Y, ⊤)

namespace ClusterAlgebra.Feed

variable {I : Type} [Fintype I]

/-- The canonical map `p* : Λ_X → Λ*_X` of a feed in coordinates: `e_a ↦ ∑_b ε_ab f_b`, the
character map of `p : A_i → X_i`, `p^* X_a = ∏_b A_b^{ε_ab}`.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (38).
Catalogue: qt-def-the-cluster-ensemble-tori-hx-and-ha. -/
def ensembleMap (i : Feed I) : (I → ℤ) →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun v => Matrix.vecMul v i.ε) fun v w => Matrix.add_vecMul i.ε v w

/-- The cluster ensemble torus `H_X := Hom(Ker p*, G_m)`.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (38).
Catalogue: qt-def-the-cluster-ensemble-tori-hx-and-ha. -/
def ensembleTorusX (i : Feed I) : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice i.ensembleMap.ker

/-- The cluster ensemble torus `H_A := Hom(Coker p*, G_m)`.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (38).
Catalogue: qt-def-the-cluster-ensemble-tori-hx-and-ha. -/
def ensembleTorusA (i : Feed I) : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice ((I → ℤ) ⧸ i.ensembleMap.range)

end ClusterAlgebra.Feed
