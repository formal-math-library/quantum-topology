import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Integration along the fibres of a homomorphism of groups

For a surjection `p : E →* G` with kernel `K`, the coinvariants under `K` of the bar resolution
of `E` form a complex of free `G`-modules whose homology is that of `K`: in degree `n` it has
the basis `G × Eⁿ`.  When the homology of `K` vanishes above degree two and its degree two part
has trivial action, a class of `H₂(K)` fixed by `G` lifts to a map of complexes from the bar
resolution of `G`, raised by two degrees, to these chains, unique up to homotopy.  Evaluating
cocycles of `E` on this map is integration along the fibre, `H^(n+2)(E) → H^n(G)`, as soon as
the class generates `H₂(K)` freely: in spectral sequence terms it is the edge map to
`H^n(G, H²(K))` followed by the identification of `H²(K)` with the coefficients by this class.

## Main definitions

* `StableMappingClass.fibreBoundary p n`: the boundary of the chains with basis `G × Eⁿ`.
* `StableMappingClass.IsTransfer p T`: `T` is a map of complexes from the bar resolution of `G`
  raised by two degrees to these chains.
* `StableMappingClass.IsFibreValue p e z r`: the two-class `e` takes the value `r` on the
  two-chain `z` of the fibre.
* `StableMappingClass.IsFibreIntegral p T a b`: the class `b` is the integral of `a` along the
  fibre, for the transfer `T` starting at a generator of the second homology of the fibre.
-/

universe u

open groupCohomology

namespace StableMappingClass

variable (k : Type u) [CommRing k] (G E : Type u) [Group G] [Group E]

/-- The chains of degree `n` of the fibre of a homomorphism `E →* G`: the free module on
`G × Eⁿ`, the pair `(γ, [x₁ | … | xₙ])` standing for `γ ⊗ [x₁ | … | xₙ]` in the tensor product
over `E` of the group ring of `G` with the bar resolution of `E`. -/
abbrev FibreChain (n : ℕ) : Type u :=
  (G × (Fin n → E)) →₀ k

variable {k G E} (p : E →* G)

/-- The **boundary of the chains of the fibre** of `p : E →* G`, the differential of the bar
resolution of `E` after the tensor product over `E` with the group ring of `G`: it sends
`(γ, [x₁ | … | xₙ₊₁])` to `(γ p(x₁), [x₂ | … | xₙ₊₁])`, plus the sum over `j` of `(-1)^j` times
the basis element with `xⱼ xⱼ₊₁` in place of the two entries, the last entry being dropped for
`j = n + 1`.

Original citation: Brown, Cohomology of Groups.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.4.1 -/
noncomputable def fibreBoundary (n : ℕ) : FibreChain k G E (n + 1) →ₗ[k] FibreChain k G E n :=
  Finsupp.lsum k fun b => LinearMap.toSpanSingleton k (FibreChain k G E n)
    (Finsupp.single (b.1 * p (b.2 0), fun i => b.2 i.succ) 1 +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        Finsupp.single (b.1, Fin.contractNth j (· * ·) b.2) 1)

/-- Translation of the chains of the fibre by an element of `G`. -/
noncomputable def translate {n : ℕ} (h : G) : FibreChain k G E n →ₗ[k] FibreChain k G E n :=
  Finsupp.lmapDomain k k fun b => (h * b.1, b.2)

/-- The family `T` is a **transfer** for `p : E →* G`: a map of complexes of `G`-modules, given
on the basis `[g₁ | … | gₙ]`, from the bar resolution of `G` to the chains of the fibre two
degrees up.  So `T₀` is a cycle of degree two and the boundary of `Tₙ₊₁ [g₁ | … | gₙ₊₁]` is
`g₁ · Tₙ [g₂ | … | gₙ₊₁]` plus the values of `Tₙ` on the other faces with alternating signs.

See more: standard textbooks
Convention: degrees are raised by two, an even number, so the shift inserts no sign. -/
def IsTransfer (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) : Prop :=
  (∀ g, fibreBoundary p 1 (T 0 g) = 0) ∧
    ∀ (n : ℕ) (g : Fin (n + 1) → G), fibreBoundary p (n + 2) (T (n + 1) g) =
      translate (g 0) (T n fun i => g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • T n (Fin.contractNth j (· * ·) g)

/-- The value of a cochain of `E` on a chain of the fibre. -/
noncomputable def chainEval {n : ℕ} (f : (Fin n → E) → k) : FibreChain k G E n →ₗ[k] k :=
  Finsupp.lsum k fun b => LinearMap.toSpanSingleton k k (f b.2)

/-- The class `e ∈ H²(E, k)` **takes the value `r` on the two-chain `z` of the fibre** of
`p : E →* G`: `z` is a cycle and some cocycle of class `e` sums to `r` on it, each pair
`(γ, [x | y])` counting with its coefficient.  On a cycle all cocycles of `e` give one value.

See more: standard textbooks -/
def IsFibreValue (e : groupCohomology (Rep.trivial k E k) 2) (z : FibreChain k G E 2) (r : k) :
    Prop :=
  fibreBoundary p 1 z = 0 ∧
    ∃ f : cocycles (Rep.trivial k E k) 2, π (Rep.trivial k E k) 2 f = e ∧
      chainEval (iCocycles (Rep.trivial k E k) 2 f) z = r

/-- The class `b` is the value of `a` on the transfer `T`: a cocycle of class `a`, evaluated on
the chains `Tₙ [g₁ | … | gₙ]`, gives a cocycle of class `b`. No condition is put on the chain
`T₀` from which `T` starts. -/
def IsTransferIntegral (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2))
    (b : groupCohomology (Rep.trivial k G k) n) : Prop :=
  IsTransfer p T ∧
    ∃ (f : cocycles (Rep.trivial k E k) (n + 2)) (w : cocycles (Rep.trivial k G k) n),
      π (Rep.trivial k E k) (n + 2) f = a ∧ π (Rep.trivial k G k) n w = b ∧
      ∀ g, iCocycles (Rep.trivial k G k) n w g =
        chainEval (iCocycles (Rep.trivial k E k) (n + 2) f) (T n g)

/-- The class `b ∈ H^n(G, k)` is the **integral along the fibre** of `a ∈ H^(n+2)(E, k)`, for the
transfer `T` of `p : E →* G`: the chain `T₀` is a fundamental class of the fibre with
coefficients `k`, each cycle of degree two of the fibre being homologous to exactly one multiple
of it, and a cocycle of class `a`, evaluated on the chains `Tₙ [g₁ | … | gₙ]`, gives a cocycle of
class `b`.

See more: Grigoriev, Relations among characteristic classes of manifold bundles, arXiv:1310.6804, §2.1
and Appendix B (after Morita, 1987)
Convention: the cocycle is evaluated on the transfer with no sign, the fibre having even dimension; the fundamental class, a free generator of the fibre's second homology, is fixed only up to a unit of `k`; independence of the rest of `T` needs `p` onto and no fibre homology above degree two. -/
def IsFibreIntegral (T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)) {n : ℕ}
    (a : groupCohomology (Rep.trivial k E k) (n + 2))
    (b : groupCohomology (Rep.trivial k G k) n) : Prop :=
  (∀ z : FibreChain k G E 2, fibreBoundary p 1 z = 0 →
      ∃ (c : k) (d : FibreChain k G E 3), fibreBoundary p 2 d = z - c • T 0 ![]) ∧
    (∀ (c : k) (d : FibreChain k G E 3), fibreBoundary p 2 d = c • T 0 ![] → c = 0) ∧
      IsTransferIntegral p T a b

end StableMappingClass
