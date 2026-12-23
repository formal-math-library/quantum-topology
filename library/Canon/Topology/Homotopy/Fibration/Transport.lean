import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv

universe u v

open Metric Set

local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "𝔻" n:max => closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "∂𝔻" n:max =>
  (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
    ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace ContinuousMap

section HomotopyAut

variable (X : Type u) [TopologicalSpace X]

/-- `Aut(X)`: the self-maps of `X` that are homotopy equivalences, as a subspace of the mapping
space `C(X, X)` (compact-open topology). It is a monoid under composition, not a group.
See more: May, A concise course in algebraic topology, §6, unnumbered (p. 54).
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
def HomotopyAut : Type u :=
  {f : C(X, X) // ∃ e : ContinuousMap.HomotopyEquiv X X, e.toFun = f}

namespace HomotopyAut

variable {X}

/-- The topology of `Aut(X)`: the subspace topology from the mapping space `C(X, X)`.
See more: May, A concise course in algebraic topology, §6, unnumbered (p. 54).
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
instance : TopologicalSpace (HomotopyAut X) := instTopologicalSpaceSubtype

/-- The monoid structure of `Aut(X)`: `f * g = f ∘ g`, unit the identity. A composite of
homotopy equivalences is one (`HomotopyEquiv.trans`).
See more: May, A concise course in algebraic topology, §6, unnumbered (p. 54).
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
instance : Monoid (HomotopyAut X) where
  mul f g := ⟨f.1.comp g.1, by
    obtain ⟨e, he⟩ := f.2
    obtain ⟨e', he'⟩ := g.2
    exact ⟨e'.trans e, by rw [← he, ← he']; rfl⟩⟩
  one := ⟨ContinuousMap.id X, ⟨.refl X, rfl⟩⟩
  mul_assoc f g h := Subtype.ext (ContinuousMap.comp_assoc _ _ _)
  one_mul f := Subtype.ext (ContinuousMap.id_comp _)
  mul_one f := Subtype.ext (ContinuousMap.comp_id _)

/-- For locally compact `X`, composition on `Aut(X)` is continuous, so `Aut(X)` is a topological
monoid (May: for all compactly generated `X`, with the k-ified function-space topology).
See more: May, A concise course in algebraic topology, §6, unnumbered (p. 54).
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
instance [LocallyCompactSpace X] : ContinuousMul (HomotopyAut X) :=
  ⟨continuous_induced_rng.2 <| ContinuousMap.continuous_comp'.comp <|
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)⟩

end HomotopyAut

end HomotopyAut

section Evaluation

variable (n : ℕ) (X : Type u) [TopologicalSpace X]

/-- The evaluation map `p : X^{Sⁿ} → X`, `f ↦ f(e₀)`, at the basepoint `e₀` of `Sⁿ`; May shows it
is a fibration since `{e₀} → Sⁿ` is a cofibration.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (p. 68).
Catalogue: ht-con-free-mapping-space-evaluation-fibration. -/
noncomputable def sphereEval : C(C(𝕊 n, X), X) :=
  ⟨fun f => f ⟨EuclideanSpace.single 0 1,
    by simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩,
    continuous_eval_const _⟩

/-- The fiber `Fₓ = p⁻¹(x)` of the evaluation map `X^{Sⁿ} → X`: the based maps
`(Sⁿ, e₀) → (X, x)`, i.e. `ΩⁿX` at `x`, as a subspace of the mapping space.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (p. 68).
Catalogue: ht-con-free-mapping-space-evaluation-fibration. -/
def sphereEvalFiber (x : X) : Set C(𝕊 n, X) :=
  sphereEval n X ⁻¹' {x}

variable {X} {K : Type v} [TopologicalSpace K]

/-- The space `(X, A)^{(K, L)}` of maps of pairs `(K, L) → (X, A)`: the subspace of `C(K, X)` of
maps sending `L` into `A`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (pp. 68-69).
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
def mapsOfPairs (L : Set K) (A : Set X) : Set C(K, X) :=
  {f | MapsTo f L A}

/-- Evaluation `(X, A)^{(K, L)} → A` at a point `k₀ ∈ L`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (pp. 68-69).
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
def evalOfPairs {L : Set K} (A : Set X) {k₀ : K} (hk₀ : k₀ ∈ L) : C(mapsOfPairs L A, A) :=
  ⟨fun f => ⟨f.1 k₀, f.2 hk₀⟩,
    ((continuous_eval_const k₀).comp continuous_subtype_val).subtype_mk _⟩

/-- The relative evaluation fibration `p : (X, A)^{(Dⁿ⁺¹, Sⁿ)} → A` at `e₀ ∈ Sⁿ`, with
`(Dⁿ⁺¹, Sⁿ) ≅ (CSⁿ, Sⁿ)`; `π₀` of its fiber over `a` is `πₙ₊₁(X, A, a)`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (pp. 68-69).
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
noncomputable def diskEvalOfPairs (A : Set X) : C(mapsOfPairs (∂𝔻 n) A, A) :=
  evalOfPairs A
    (k₀ := ⟨EuclideanSpace.single 0 1,
      by simp only [mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one, le_refl]⟩)
    (by simp only [mem_preimage, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one])

/-- The fiber `Fₐ = p⁻¹(a)` of the relative evaluation fibration: maps `Dⁿ⁺¹ → X` sending `Sⁿ`
into `A` and `e₀` to `a`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (pp. 68-69).
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
def diskEvalOfPairsFiber (A : Set X) (a : A) : Set (mapsOfPairs (∂𝔻 n) A) :=
  diskEvalOfPairs n A ⁻¹' {a}

end Evaluation

end ContinuousMap

namespace HomotopyGroup

variable (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X)

/-- Homotopy relative to `Sⁿ` on the maps of pairs `(Dⁿ⁺¹, Sⁿ) → (X, {x})` (`Dⁿ⁺¹ ≅ CSⁿ`).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 69).
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
def coneSetoid : Setoid (ContinuousMap.mapsOfPairs (∂𝔻 n) ({x} : Set X)) where
  r f g := (f : C(𝔻 n, X)).HomotopicRel g (∂𝔻 n)
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩

/-- `πₙ₊₁(X, x)` in the cone model: homotopy classes rel `Sⁿ` of maps `(CSⁿ, Sⁿ) → (X, x)`,
with `CSⁿ` modelled by `Dⁿ⁺¹`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 69).
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
def ConeClasses : Type u :=
  Quotient (coneSetoid n X x)

end HomotopyGroup
