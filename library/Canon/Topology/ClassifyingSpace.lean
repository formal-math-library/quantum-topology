/-
The classifying space of a topological group as the orbit space of the universal space, after
Davis and Kirk, Lecture notes in algebraic topology, §8.6.
-/
import Canon.Lemmas.Topology.CompactlyGeneratedTopology
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The classifying space of a topological group

For a topological group `G`, the universal space `EG` realizes geometrically the simplicial
space `n ↦ G^{n+1}`: a point of `EG` is a point `x` of a simplex `[g₀, …, gₙ]`, and for a
monotone map `θ : {0, …, m} → {0, …, n}` the point `x` of the simplex `[g_{θ 0}, …, g_{θ m}]` is
the point `θ_* x` of `[g₀, …, gₙ]`.  The injective `θ` delete entries (faces), the surjective
ones repeat entries (degeneracies).  The group acts on `EG` on the left, by
`g • [g₀, …, gₙ] = [g g₀, …, g gₙ]`, and the classifying space `BG` is the orbit space.

## Main definitions

* `UniversalSpace G`: the space `EG`, with its topology and the left action of `G`.
* `UniversalSpace.simplex g`: the simplex `[g₀, …, gₙ]` of `EG`.
* `ClassifyingSpace G`: the space `BG = EG / G`.
* `ClassifyingSpace.proj G`: the projection `EG → BG`.
* `ClassifyingSpace.bar g`: the simplex `[g₁ | ⋯ | gₙ]` of `BG`.
* `ClassifyingSpace.map f`: the map `Bf : BG → BH` of a continuous homomorphism `f : G → H`.
-/

universe u

open TopologicalSpace Topology

/-- The disjoint union `⊔ₙ G^{n+1} × Δⁿ` of the simplices of the universal space: a point is a
point `x` of the standard `n`-simplex with a sequence `(g₀, …, gₙ)`. -/
abbrev UniversalSpace.Cells (G : Type u) : Type u :=
  Σ n : ℕ, (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1))

/-- The gluing of the simplices of the universal space: for a monotone map
`θ : {0, …, m} → {0, …, n}`, the point `x` of the simplex `[g_{θ 0}, …, g_{θ m}]` is glued to
the point `θ_* x` of the simplex `[g₀, …, gₙ]`. -/
def UniversalSpace.Rel (G : Type u) (a b : UniversalSpace.Cells G) : Prop :=
  ∃ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (g : Fin (n + 1) → G)
    (x : stdSimplex ℝ (Fin (m + 1))), a = ⟨m, g ∘ θ, x⟩ ∧ b = ⟨n, g, stdSimplex.map θ x⟩

/-- The universal space `EG` of `G`: the quotient `(⊔ₙ G^{n+1} × Δⁿ) / ∼` that realizes the
simplicial space `n ↦ G^{n+1}`, whose faces delete an entry and whose degeneracies repeat one. -/
def UniversalSpace (G : Type u) : Type u :=
  Quot (UniversalSpace.Rel G)

namespace UniversalSpace

variable {G : Type u}

/-- The point of the universal space given by a point of one of its simplices. -/
def mk (a : Cells G) : UniversalSpace G :=
  Quot.mk (Rel G) a

/-- The topology of the universal space: the quotient topology of the disjoint union
`⊔ₙ G^{n+1} × Δⁿ`, formed in compactly generated spaces. -/
instance instTopologicalSpace [TopologicalSpace G] : TopologicalSpace (UniversalSpace G) :=
  TopologicalSpace.coinduced mk (compactlyGenerated.{u} (Cells G))

/-- The left action of `G` on the universal space: `g • [g₀, …, gₙ] = [g g₀, …, g gₙ]`, the
point of the simplex being kept. -/
instance instMulAction [Monoid G] : MulAction G (UniversalSpace G) where
  smul g := Quot.map (fun a ↦ ⟨a.1, fun i ↦ g * a.2.1 i, a.2.2⟩) (by
    rintro _ _ ⟨m, n, θ, σ, x, rfl, rfl⟩
    refine ⟨m, n, θ, _, x, ?_, rfl⟩
    rfl)
  one_smul := Quot.ind fun a ↦ congrArg (Quot.mk _)
    (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i ↦ by simp) rfl)))
  mul_smul g h := Quot.ind fun a ↦ congrArg (Quot.mk _)
    (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i ↦ by simp [mul_assoc]) rfl)))

/-- The quotient map from the disjoint union of the simplices, with its compactly generated
topology, is continuous. -/
theorem continuous_mk [TopologicalSpace G] :
    Continuous[compactlyGenerated.{u} (Cells G), _] (mk : Cells G → UniversalSpace G) :=
  continuous_coinduced_rng

/-- The simplex `[g₀, …, gₙ]` of the universal space. -/
def simplex [TopologicalSpace G] {n : ℕ} (g : Fin (n + 1) → G) :
    C(stdSimplex ℝ (Fin (n + 1)), UniversalSpace G) where
  toFun x := mk ⟨n, g, x⟩
  continuous_toFun := by
    have h : Continuous fun x : stdSimplex ℝ (Fin (n + 1)) ↦ (⟨n, g, x⟩ : Cells G) :=
      (continuous_sigmaMk (σ := fun n : ℕ ↦ (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)))
        (i := n)).comp (continuous_const.prodMk continuous_id)
    have hc := @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Cells G)) _ _ _
      continuous_mk (continuous_compactlyGenerated_of_compactSpace'.{u} h)
    exact hc

variable {H : Type u}

/-- The map `Ef : EG → EH` of a continuous homomorphism `f : G → H`: it carries the point `x` of
the simplex `[g₀, …, gₙ]` to the point `x` of `[f g₀, …, f gₙ]`. -/
def map [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H] (f : G →ₜ* H) :
    C(UniversalSpace G, UniversalSpace H) where
  toFun := Quot.map (fun a ↦ ⟨a.1, f ∘ a.2.1, a.2.2⟩) (by
    rintro _ _ ⟨m, n, θ, σ, x, rfl, rfl⟩
    exact ⟨m, n, θ, f ∘ σ, x, rfl, rfl⟩)
  continuous_toFun := by
    have h : Continuous fun a : Cells G ↦ (⟨a.1, f ∘ a.2.1, a.2.2⟩ : Cells H) :=
      continuous_sigma fun n ↦
        (continuous_sigmaMk (σ := fun n : ℕ ↦ (Fin (n + 1) → H) × stdSimplex ℝ (Fin (n + 1)))
          (i := n)).comp (((continuous_pi fun i ↦ f.continuous_toFun.comp
            (continuous_apply i)).comp continuous_fst).prodMk continuous_snd)
    have hc := @Continuous.comp _ _ _ (compactlyGenerated.{u} (Cells G))
      (compactlyGenerated.{u} (Cells H)) _ _ _ continuous_mk
      (continuous_compactlyGenerated_map.{u} h)
    exact continuous_coinduced_dom.2 hc

end UniversalSpace

/-- The classifying space `BG` of a topological group `G`: the orbit space `EG / G`, with the
quotient topology, of the left action `g • [g₀, …, gₙ] = [g g₀, …, g gₙ]` of `G` on its
universal space `EG`.  Here `EG = (⊔ₙ G^{n+1} × Δⁿ) / ∼` realizes the simplicial space
`n ↦ G^{n+1}` (the powers with the product topology), whose `i`-th face deletes `gᵢ` and whose
`j`-th degeneracy repeats `gⱼ`; the quotient is formed in compactly generated spaces.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.231.
See more: Cohen, Bundles, Manifolds, and Homotopy, Ch. 5 §4.2; Miller, Lectures on Algebraic Topology
Convention: the gluing is stated for all monotone maps θ of index sets at once: the point x of the simplex of (g_θ0, …, g_θm) is the point θ_* x of that of (g_0, …, g_n); injective θ give faces, surjective θ degeneracies. Defined for any group with a topology; the usual G is a topological group. -/
def ClassifyingSpace (G : Type u) [Group G] [TopologicalSpace G] : TopCat.{u} :=
  TopCat.of (MulAction.orbitRel.Quotient G (UniversalSpace G))

namespace ClassifyingSpace

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The projection `EG → BG` of the universal space onto the classifying space. -/
def proj : C(UniversalSpace G, ClassifyingSpace G) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

variable {G}

/-- The simplex `[g₁ | g₂ | ⋯ | gₙ]` of the classifying space, in the bar notation: the image
of the simplex `[e, g₁, g₁ g₂, …, g₁ ⋯ gₙ]` of the universal space. -/
def bar {n : ℕ} (g : Fin n → G) : C(stdSimplex ℝ (Fin (n + 1)), ClassifyingSpace G) :=
  (proj G).comp (UniversalSpace.simplex (Fin.partialProd g))

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- The map `Bf : BG → BH` of a continuous homomorphism `f : G → H`: it carries the point with
coordinate `t` of the simplex `[g₁ | ⋯ | gₙ]` to the point with coordinate `t` of
`[f g₁ | ⋯ | f gₙ]`. -/
def map (f : G →ₜ* H) : C(ClassifyingSpace G, ClassifyingSpace H) where
  toFun := Quotient.map' (UniversalSpace.map f) (by
    rintro a b ⟨g, rfl⟩
    refine ⟨f g, ?_⟩
    induction b using Quot.ind with | _ b => ?_
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext
      (funext fun i ↦ by simp) rfl))))
  continuous_toFun := (UniversalSpace.map f).continuous.quotient_map' _

end ClassifyingSpace
