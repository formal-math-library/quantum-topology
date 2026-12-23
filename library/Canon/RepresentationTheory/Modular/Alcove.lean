import Canon.RepresentationTheory.Modular.LusztigConjecture
import Canon.RepresentationTheory.Lie.IntegralWeight

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]

namespace Base

section Integral

variable {P : RootPairing ι ℤ M N} (b : P.Base)

/-- A reflection hyperplane `H ∈ ℌ` of `W_p` (dot action): `⟨ν + ρ, α(H)^∨⟩ = r p` for a positive
root `α(H)` and an integer `r`. The pair is recorded, not the set of points: the hyperplane
determines it for `p > 0` and `P` reduced (the source's case); for `p = 0` every `r` gives the same
points.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.4, unnumbered, p. 158.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
structure DotHyperplane where
  /-- The positive root `α(H)`. -/
  root : ι
  /-- `α(H)` is positive. -/
  isPos : b.IsPos root
  /-- The integer `r` of the equation `⟨ν + ρ, α(H)^∨⟩ = r p`. -/
  level : ℤ

variable {b}

/-- The weights `ν ∈ X` on `H`: `⟨ν + ρ, α(H)^∨⟩ = r p`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.4, unnumbered, p. 158.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
def DotHyperplane.points (H : b.DotHyperplane) (p : ℕ) : Set M :=
  {ν | b.shiftedPairing ν H.root = H.level * p}

/-- `ν < H`: `⟨ν + ρ, α(H)^∨⟩ < r p`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.4, unnumbered, p. 158.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
def DotHyperplane.Below (H : b.DotHyperplane) (p : ℕ) (ν : M) : Prop :=
  b.shiftedPairing ν H.root < H.level * p

/-- `ν > H`: `⟨ν + ρ, α(H)^∨⟩ > r p`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.4, unnumbered, p. 158.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
def DotHyperplane.Above (H : b.DotHyperplane) (p : ℕ) (ν : M) : Prop :=
  H.level * p < b.shiftedPairing ν H.root

variable (b)

/-- `ℌ(β)`: the hyperplanes `H ∈ ℌ` with `s_β α(H) < 0` (the source takes `β ∈ R⁺`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.4, unnumbered, p. 158.
Catalogue: rt-def-reflection-hyperplanes-affine-weyl-group-w-p-order-relations. -/
def flippedHyperplanes (β : ι) : Set b.DotHyperplane :=
  {H | ¬ b.IsPos (P.reflectionPerm β H.root)}

/-- Auxiliary: `ν + nβ`, `n > 0` least with `⟨ν + ρ, β^∨⟩ ≡ -n (mod p)`, i.e.
`n = p - (⟨ν + ρ, β^∨⟩ mod p) ∈ {1, …, p}`: the letter of AJS p. 85. For `p = 0` it is the dot
reflection `s_β·ν`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, Introduction to §§8-10, prose, p. 85 (auxiliary; the
printed notion is `Base.upTranslate`).
Catalogue: rt-def-wall-crossing-operation. -/
noncomputable def wallCross (p : ℕ) (β : ι) (ν : M) : M :=
  ν + ((p : ℤ) - b.shiftedPairing ν β % p) • P.root β

/-- The first dominant alcove for `W_p`: `0 < ⟨ν + ρ, α^∨⟩ < p` for every `α > 0`; `λ_0(k)` is any
of its elements. Empty for `p ≤ 1` when there is a root.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §16.1, unnumbered, p. 213.
Catalogue: rt-def-base-weight-0-first-dominant-alcove-w-p. -/
def firstDotAlcove (p : ℕ) : Set M :=
  {ν | ∀ α, b.IsPos α → 0 < b.shiftedPairing ν α ∧ b.shiftedPairing ν α < p}

/-- The index set `{w ∈ W_p | w·0 dominant}`, dominant meaning `⟨w·0, α^∨⟩ ≥ 0` for `α > 0`.
The source's set lies in `W_a`, which acts through `W_p` (`s_{β,m} ↦ s_{β,mp}`, AJS §6.7), and is
taken for `p > h`. Neither `p > h` nor the isomorphism `W_a ≅ W_p` is part of the definition: a
statement comparing two levels (AJS Theorem 4) has to supply the latter.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, Introduction, unnumbered, p. 5.
Catalogue: rt-def-index-set-w-wa-w-0-dominant. -/
def dominantDotIndex (p : ℕ) : Set (b.dotAffineWeylGroup p) :=
  {w | ∀ α, b.IsPos α → 0 ≤ P.coroot' α ((w : M ≃ᵃ[ℤ] M) 0)}

/-- Auxiliary: the chains of `ModifiedLinkageClosed` for an arbitrary set `S` of roots
(Jantzen's `μ ↑ ν` with only the dot reflections `s_{β,np}`, `β ∈ S`, `n ∈ ℤ`): a chain
`μ = μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_m = ν`, `μ_{j+1} = s_{β,np}·μ_j`, `≤` the dominance order.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §7.13, prose (unnumbered), p. 83 (auxiliary; the
printed notion is `ModifiedLinkageClosed`).
Catalogue: rt-def-modified-order-relation-x. -/
def ModifiedLinkage (p : ℕ) (S : Set ι) : M → M → Prop :=
  Relation.ReflTransGen fun x y => (∃ β ∈ S, ∃ n : ℤ,
    y = P.affineReflection β (n * p - b.rhoPairing β) x) ∧
      y - x ∈ AddSubmonoid.closure (P.root '' b.support)

/-- The order `μ ↑_F ν` of AJS §7.13 (Jantzen's `μ ↑ ν` with only the dot reflections
`s_{β,np}`, `β ∈ S`, `n ∈ ℤ`), for a set `S` of roots stable under its own reflections
(`s_α β ∈ S` for `α, β ∈ S`, so `-α ∈ S`): a chain `μ = μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_m = ν`,
`μ_{j+1} = s_{β,np}·μ_j`, `≤` the dominance order. The source has `S = R_π` (`A = F` a field).
Not claimed: that `R_π` meets the hypothesis, nor that the `s_{β,np}`, `β ∈ S`, are all the
reflections of `W_{π,p}`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §7.13, prose (unnumbered), p. 83.
Catalogue: rt-def-modified-order-relation-x. -/
def ModifiedLinkageClosed (p : ℕ) (S : Set ι)
    (_hS : ∀ α ∈ S, ∀ β ∈ S, P.reflectionPerm α β ∈ S) : M → M → Prop :=
  b.ModifiedLinkage p S

open scoped Classical in
/-- The length function `δ(ν) = Σ_{α > 0} ⌊⟨ν + ρ, α^∨⟩ / p⌋` (Lusztig's alcove length, `0` on the
first dominant alcove), read on weights. The source fixes `δ` on regular weights only and up to a
constant; on a wall weight this is the value on the alcove above the wall, and for `p = 0` it is
`0` (`x / 0 = 0` in `ℤ`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §17.1, unnumbered, p. 233.
Catalogue: rt-def-length-function-regular-weights. -/
noncomputable def alcoveLength (p : ℕ) (ν : M) : ℤ :=
  ∑ α ∈ Finset.univ.filter b.IsPos, b.shiftedPairing ν α / p

/-- `χ ∈ h* = Hom(Y, k)` is unramified: for every coroot, `⟨α^∨, χ + ρ⟩ = 0` or `⟨α^∨, χ⟩ ∉ 𝔽_p`.
`𝔽_p` is the image of `ℤ` in `k`: the prime field when `k` has characteristic `p` (the source's
case). No characteristic is assumed.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, proof of Theorem 5.1.1, p. 25, unnumbered.
Catalogue: rt-def-unramified-weight. -/
def IsUnramified {k : Type*} [Field k] (χ : N →+ k) : Prop :=
  ∀ α, χ (P.coroot α) + b.rhoPairing α = 0 ∨ χ (P.coroot α) ∉ Set.range (Int.cast : ℤ → k)

end Integral

section Real

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
  {P : RootPairing ι K M N} (b : P.Base)

/-- The fundamental alcove `A₀ = {x | 0 < ⟨x, α̌⟩ < 1 for every positive coroot α̌}`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
def fundamentalAlcove : Set M :=
  {x | ∀ α, b.IsPos α → 0 < P.coroot' α x ∧ P.coroot' α x < 1}

/-- The alcove box `{x | n_α < ⟨x, α̌⟩ < n_α + 1, α > 0}`; the nonempty ones are the alcoves.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4.3, unnumbered, p. 45.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
def alcove (n : ι → ℤ) : Set M :=
  {x | ∀ α, b.IsPos α → (n α : K) < P.coroot' α x ∧ P.coroot' α x < n α + 1}

/-- Auxiliary: the alcoves `A` with `(λ + ρ)/p ∈ A` for some `λ ∈ Λ` with `⟨λ, α̌⟩ = 0`, `α ∈ L`,
for an arbitrary subgroup `Λ`. For `p = 0` the point `(λ + ρ)/p` is `0` (`0⁻¹ = 0`).
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4.3, unnumbered, p. 45 (auxiliary; the
printed notion is `parabolicAlcovesTied`).
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
def parabolicAlcoves (p : ℕ) (Λ : AddSubgroup M) (L : Set ι) : Set (Set M) :=
  {A | ∃ n, A = b.alcove n ∧ ∃ l ∈ Λ, (∀ α ∈ L, P.coroot' α l = 0) ∧ (p : K)⁻¹ • (l + b.rho) ∈ A}

/-- `Alc_P`: the alcoves `A` with `(λ + ρ)/p ∈ A` for some integral `λ ∈ Λ_P`,
`Λ_P = {λ ∈ Λ | ⟨λ, α̌⟩ = 0, α ∈ L}`, `L` the Levi roots of `P` (a standard Levi in the source),
for a weight lattice `Λ` that contains the roots and pairs integrally with every coroot (BM's
`Λ = X*(H)` of a split reductive `G`). The source has `p > h`; for `p = 0` the point `(λ + ρ)/p`
is `0` (`0⁻¹ = 0`), a junk value: the set is empty when there is a positive root. Not claimed: that
`L` comes from a standard parabolic.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4.3, unnumbered, p. 45.
Catalogue: rt-def-set-alc-p-alcoves-indexing-t-structures-4-2. -/
def parabolicAlcovesTied (p : ℕ) (Λ : AddSubgroup M)
    (_hΛ : Λ ≤ P.integralWeights Set.univ ∧ ∀ α, P.root α ∈ Λ) (L : Set ι) : Set (Set M) :=
  b.parabolicAlcoves p Λ L

end Real

end Base

section Regular

variable {K : Type*} [Field K] [CharZero K] [Module K M] [Module K N] (P : RootPairing ι K M N)

/-- BD's affine Weyl group on `h♭* = h* × K`: generated by the reflections
`(x, c) ↦ (s_α x + n c ν(α̌), c)` in the real coroots, `ν = P.CoPolarization : h → h*` the
Killing-form map `y ↦ Σ_α ⟨α, y⟩ α` of BD §7.15.1. It is `W ⋉ ℤΦ^∨` (BD's `G` is simply connected).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
def levelAffineWeylGroup : Subgroup ((M × K) ≃ₗ[K] (M × K)) :=
  Subgroup.closure (Set.range fun im : ι × ℤ ↦ (LinearEquiv.prodComm K M K).trans
    (((LinearEquiv.refl K K).skewProd (P.reflection im.1)
      (LinearMap.toSpanSingleton K M ((im.2 : K) • P.CoPolarization (P.coroot im.1)))).trans
        (LinearEquiv.prodComm K K M)))

/-- `χ ∈ h♭*` is regular: the stabiliser of `χ + ρ`, `ρ = (ρ₀, 1/2)`, in `W_aff` is trivial
(`W_aff = P.levelAffineWeylGroup`, built on the Killing-form map, in whose units `ρ` is stated).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
def Base.IsRegularCharacter {P : RootPairing ι K M N} (b : P.Base) (χ : M × K) : Prop :=
  ∀ g ∈ P.levelAffineWeylGroup, g (χ + (b.rho, 1 / 2)) = χ + (b.rho, 1 / 2) → g = 1

end Regular

end RootPairing
