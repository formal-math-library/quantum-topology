import Canon.GroupTheory.Coxeter.Subexpression
import Canon.RepresentationTheory.Modular.MomentGraph.BottSamelson
import Canon.RepresentationTheory.Modular.Alcove
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Dual.BaseChange

open TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {B : Type*} {C : CoxeterMatrix B}

section Datum

variable (P : RootPairing ι ℤ M N)

/-- The image `(α_i + nδ) ⊗ 1 ∈ Y_K = X̂ ⊗_ℤ K` of the affine root `α_i + nδ = (α_i, n)` of
`X̂ = X ⊕ ℤδ`; the edge `x = s_{α_i,m} y` of `Ĝ` carries the label `±(α_i - mδ)`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 3.9 (p. 12).
Catalogue: rt-def-gkm-pair-associated-sequence. -/
def affineRootTensor (K : Type*) [Field K] (i : ι) (n : ℤ) : K ⊗[ℤ] (M × ℤ) :=
  (1 : K) ⊗ₜ (P.root i, n)

/-- `(K, J)` is a GKM-pair, `J ⊆ Ŵ`: the labels of any two edges `x — y`, `x — y'` (`y ≠ y'`) of
the full sub-moment graph `Ĝ_J` are linearly independent in `Y_K`, `α(E) ∉ K α(E')`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 3.9 (p. 12).
Catalogue: rt-def-gkm-pair-associated-sequence. -/
def IsGKMPair (K : Type*) [Field K] (J : Set P.flip.affineWeylGroup) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → ∀ (i j : ι) (m n : ℤ),
    (x : N ≃ᵃ[ℤ] N) = P.flip.affineReflection i m * (y : N ≃ᵃ[ℤ] N) →
    (x : N ≃ᵃ[ℤ] N) = P.flip.affineReflection j n * (y' : N ≃ᵃ[ℤ] N) →
    ∀ c : K, P.affineRootTensor K i (-m) ≠ c • P.affineRootTensor K j (-n)

/-- `(K, s)` is a GKM-pair, `s = (s_1, …, s_l)` a sequence in `Ŝ`: `(K, J(s))` is one, `J(s)` the
elements below some subword of `s_1 ⋯ s_l`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 3.9 (p. 12).
Catalogue: rt-def-gkm-pair-associated-sequence. -/
def IsGKMPairSeq (K : Type*) [Field K] (cs : CoxeterSystem C P.flip.affineWeylGroup)
    (s : List B) : Prop :=
  P.IsGKMPair K (cs.belowSubwords s)

/-- AMRW's realization `h = (V, {α_s^∨}, {α_s})` of the affine Weyl group `(W, S)` of a simply
connected semisimple `G` (`M = X^*(T)`, `N = X_*(T)`): the simple reflections of `cs` are the
reflections in the walls of the fundamental alcove `{v | 0 < ⟨α, v⟩ < 1, α > 0}`, i.e. `s_{α,0}`
for `α` simple and `s_{γ,1}` for `γ` a maximal root (the highest root of an irreducible
component); `V = k ⊗_ℤ X_*(T)`; for `s = s_{α,0}`, `α` simple, `α_s`, `α_s^∨` are the images of
`α`, `α^∨`; for `s = s_{γ,1}`, `γ` positive, they are those of `-γ`, `-γ^∨`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §7.1, unnumbered
(prose) (p. 43).
Catalogue: rt-con-realization-affine-weyl-group-semisimple-simply-connected-gr. -/
def IsAffineRealization (b : P.Base) (cs : CoxeterSystem C P.flip.affineWeylGroup)
    (k : Type*) [CommRing k] [Module.Free k (k ⊗[ℤ] N)] [Module.Finite k (k ⊗[ℤ] N)]
    (h : C.Realization k (k ⊗[ℤ] N)) : Prop :=
  Set.range (fun s ↦ (cs.simple s : N ≃ᵃ[ℤ] N)) =
      (fun i ↦ P.flip.affineReflection i 0) '' b.support ∪
        (fun γ ↦ P.flip.affineReflection γ 1) '' {γ | ∀ j,
          P.root j - P.root γ ∈ AddSubmonoid.closure (P.root '' b.support) → j = γ} ∧
    ∀ s : B,
    (∀ i ∈ b.support, (cs.simple s : N ≃ᵃ[ℤ] N) = P.flip.affineReflection i 0 →
      h.root s = Module.Dual.baseChange k (P.root' i) ∧ h.coroot s = (1 : k) ⊗ₜ P.coroot i) ∧
    (∀ γ, b.IsPos γ → (cs.simple s : N ≃ᵃ[ℤ] N) = P.flip.affineReflection γ 1 →
      h.root s = -Module.Dual.baseChange k (P.root' γ) ∧ h.coroot s = -((1 : k) ⊗ₜ P.coroot γ))

namespace Base

variable {P} (b : P.Base)

/-- `R̂⁺_J`: the positive affine roots `α_i + nδ` (`n > 0`, or `n = 0` and `α_i > 0`) labelling an
edge `x = s_{α_i,-n} y` of the full sub-moment graph `Ĝ_J`; `R̂⁺_s` is `J = J(s)`
(`cs.belowSubwords s`) and `R̂⁺_{≤w}` is `J = {x | x ≤ w}`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered (p. 13).
Catalogue: rt-con-roots-labelling-moment-subgraphs-s-w. -/
def momentGraphLabels (J : Set P.flip.affineWeylGroup) : Set (ι × ℤ) :=
  {a | (0 < a.2 ∨ (a.2 = 0 ∧ b.IsPos a.1)) ∧ ∃ x ∈ J, ∃ y ∈ J,
    (x : N ≃ᵃ[ℤ] N) = P.flip.affineReflection a.1 (-a.2) * (y : N ≃ᵃ[ℤ] N)}

/-- The height `ht(α_i + nδ) = ht(α_i) + n ht(δ)`, `ht(δ) = ht(γ) + 1` (`δ = γ + (-γ + δ)`), for
the highest root `γ`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered (p. 14).
Catalogue: rt-con-numbers-n-n. -/
noncomputable def affineHeight (γ : ι) (a : ι × ℤ) : ℤ :=
  b.height a.1 + a.2 * (b.height γ + 1)

/-- The largest height `max {ht(α) | α ∈ R̂⁺_J}` of a label of `Ĝ_J`, in `ℕ∞` (`0` if none).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered (p. 14).
Catalogue: rt-con-numbers-n-n. -/
noncomputable def maxLabelHeight (γ : ι) (J : Set P.flip.affineWeylGroup) : ℕ∞ :=
  ⨆ a ∈ b.momentGraphLabels J, ((b.affineHeight γ a).toNat : ℕ∞)

/-- `N(s) = max {ht(α) | α ∈ R̂⁺_s}` for a sequence `s` in `Ŝ`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered (p. 14).
Catalogue: rt-con-numbers-n-n. -/
noncomputable def labelHeightBound (γ : ι) (cs : CoxeterSystem C P.flip.affineWeylGroup)
    (s : List B) : ℕ∞ :=
  b.maxLabelHeight γ (cs.belowSubwords s)

/-- `N(w) = max {ht(α) | α ∈ R̂⁺_{≤w}}` for `w ∈ Ŵ`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered (p. 14).
Catalogue: rt-con-numbers-n-n. -/
noncomputable def labelHeightBoundBelow (γ : ι) (cs : CoxeterSystem C P.flip.affineWeylGroup)
    (w : P.flip.affineWeylGroup) : ℕ∞ :=
  b.maxLabelHeight γ {x | cs.BruhatLE x w}

end Base

end Datum

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
  {P : RootPairing ι K M N}

/-- The anti-fundamental box `Π⁻ = {v | -1 < ⟨α, v⟩ < 0 for every simple root α}` in `N`
(Fiebig's `V*`); `-Π⁻` is the fundamental box.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §1.3, unnumbered / §2.11, unnumbered (p. 2).
Catalogue: rt-def-element-0-lowest-alcove-anti-fundamental-box. -/
def Base.antiFundamentalBox (b : P.Base) : Set N :=
  {v | ∀ i ∈ b.support, -1 < P.root' i v ∧ P.root' i v < 0}

/-- `w = ŵ₀`: the alcove `A_w = w(A_e)`, `A_e = {v | 0 < ⟨α, v⟩ < 1, α > 0}`, lies in the
anti-fundamental box, and `w` is Bruhat-greatest (for the alcove Coxeter system `cs`) among such:
every `u` with `u(A_e) ⊆ Π⁻` has `u ≤ w` (`Ŵ^{res,-} ⊆ {w ≤ ŵ₀}`); `A_{ŵ₀}` is the smallest
alcove of `Π⁻` in the generic order.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §1.3, unnumbered / §2.11, unnumbered (p. 2).
Catalogue: rt-def-element-0-lowest-alcove-anti-fundamental-box. -/
def Base.IsLowestAntiFundamentalBoxElement (b : P.Base)
    (cs : CoxeterSystem C P.flip.affineWeylGroup) (w : P.flip.affineWeylGroup) : Prop :=
  (w : N ≃ᵃ[K] N) '' {v | ∀ i, b.IsPos i → 0 < P.root' i v ∧ P.root' i v < 1} ⊆
      b.antiFundamentalBox ∧
    ∀ u : P.flip.affineWeylGroup, (u : N ≃ᵃ[K] N) ''
      {v | ∀ i, b.IsPos i → 0 < P.root' i v ∧ P.root' i v < 1} ⊆ b.antiFundamentalBox →
        cs.BruhatLE u w

end Field

end RootPairing
