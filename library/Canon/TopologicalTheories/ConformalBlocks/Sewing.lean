/-
The sewing of covariantly constant sections of vacua along plumbed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.TopologicalTheories.ConformalBlocks.SectionSpace

/-!
# Sewing of vacua

Near a node the vacua of the plumbed curves are sums over the weights `μ` of the vacua with `μ`
and `μ†` at the two branches, each summed against the sewing elements of the pair of modules:
`Φ_t(u) = h(t) ∑ t ^ (Δ μ + d) Ψ_μ(u ⊗ γ μ d)`.  The function `h`, with `h(0) = 1`, compares the
frames of the abelian vacua and is the same for all labels and sections.

## Main definitions

* `FarTopology.ConformalBlocks.conformalWeight`: the lowest energy of the module of a weight.
* `FarTopology.ConformalBlocks.IsSewingElements`: the sewing elements of two modules.
* `FarTopology.ConformalBlocks.sewnTerm`: a term of the sewn series of forms.
* `FarTopology.ConformalBlocks.IsSewing`: glueing isomorphisms which are sewing.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT LieAlgebra ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The conformal weight `(λ, λ + 2ρ) / (2 (K + N))` of a weight `λ` of `sl(N)` at level `K`, in the
coordinates of `λ` at the simple coroots, by the inverse `min i j - i j / N` of the Cartan matrix.
It is the eigenvalue of `L₀` on the highest vector of the module with the highest weight `λ`:
`FarTopology.ConformalBlocks.sugawaraOperator_zero_slHighestVector`.

See more: standard textbooks
Convention: the form has `(θ, θ) = 2`, and the indices `i`, `j` run from one. -/
def conformalWeight (w : Weight N K) : ℝ :=
  (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
    (((min i.val j.val + 1 : ℕ) : ℝ) - ((i.val + 1) * (j.val + 1) : ℕ) / (N : ℝ)) *
      (w.1 i : ℝ) * ((w.1 j : ℝ) + 2)) / (2 * ((K : ℝ) + N))

variable (hN) in
/-- **Sewing elements** of the modules of two weights: a sequence `γ` in their tensor product,
zero in negative degree and not in degree zero, with `γ d` of energy `Δ + d` in the first factor,
such that the mode `n` on the first factor of `γ (d + n)` and the mode `-n` on the second of `γ d`
cancel.  For a weight and its dual these are the elements `γ d = ∑ vᵢ ⊗ vⁱ` of dual bases for an
invariant pairing of the modules
(`FarTopology.ConformalBlocks.isSewingElements_iff_exists_dualBases`).  Two labels that are not dual
have no sewing elements (`FarTopology.ConformalBlocks.exists_isSewingElements_iff`).

See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Section 14.4, (79)–(80); Definition 12.1 (after Tsuchiya, Ueno, Yamada, 1989)
Convention: the pairing, and with it the elements, is taken up to one scalar; the invariance is `(J n v, v') + (v, J (-n) v') = 0`, without a further sign. -/
def IsSewingElements (w w' : Weight N K)
    (γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w') : Prop :=
  (∀ d < 0, γ d = 0) ∧ γ 0 ≠ 0 ∧
    (∀ d, (sugawaraOperator hN w 0).rTensor (slModule hN w') (γ d) =
      ((conformalWeight w : ℂ) + d) • γ d) ∧
    ∀ n d x, (AffineLaurent.modeMap (slRep hN w) n x).rTensor (slModule hN w') (γ (d + n)) +
      (AffineLaurent.modeMap (slRep hN w') (-n) x).lTensor (slModule hN w) (γ d) = 0

section Insert

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)]

/-- A tensor of the modules at two indices, put there into the pure tensor of `u`. -/
def insertPair {i j : ι} (hij : i ≠ j) (u : ∀ k, H k) : H i ⊗[ℂ] H j →ₗ[ℂ] ⨂[ℂ] k, H k :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b => PiTensorProduct.tprod ℂ (Function.update (Function.update u i a) j b))
    (fun a a' b => by
      simp only [Function.update_comm hij, MultilinearMap.map_update_add])
    (fun r a b => by
      simp only [Function.update_comm hij, MultilinearMap.map_update_smul])
    (fun a b b' => MultilinearMap.map_update_add _ _ _ _ _)
    (fun r a b => MultilinearMap.map_update_smul _ _ _ _ _)

end Insert

/-- A family of sewing elements, one sequence for each label `μ`, of the modules of `μ` and
`μ̂`. -/
abbrev SewingFamily (hN : 2 ≤ N) (K : ℕ) : Type :=
  ∀ a : LevelLabel hN K, ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (LabelSet.dual a).weight

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The tensor `γ μ d` put at `p` and `q` into the pure tensor of `u`, for the labels
`(μ, μ̂, l)`. -/
def sewingTensor (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m :=
  haveI := Classical.decEq (PointIndex S m)
  insertPair (fun h => G.isGlueingMap.1 (Sum.inl_injective h)) u
    (TensorProduct.map
      (moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
          (Sum.inl p))
        (congrArg LevelLabel.weight (G.label_left l μ).symm)).toLinearMap
      (moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
          (Sum.inl q))
        (congrArg LevelLabel.weight (G.label_right l μ).symm)).toLinearMap
      (γ μ d))

/-- The coefficient `h(t) t ^ (Δ + d)` of the degree `d` of sewing with a weight `w`. -/
def sewingCoefficient (h : ℂ → ℂ) (w : Weight N K) (t : ℝ) (d : ℕ) : ℂ :=
  h t * ((t ^ (conformalWeight w + d) : ℝ) : ℂ)

/-- The term `h(t) t ^ (Δ μ + d) Ψ_μ(u ⊗ γ μ d)` of the sewn series of forms `Ψ`. -/
def sewnTerm (G : S.Glueing p q g S') (γ : SewingFamily hN K) (h : ℂ → ℂ)
    (l : S'.points → LevelLabel hN K) (c : PointedCurve S m)
    (Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))))
    (u : ∀ μ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (t : ℝ) (i : LevelLabel hN K × ℕ) : ℂ :=
  sewingCoefficient h i.1.weight t i.2 * Ψ i.1 m c (sewingTensor G γ l i.1 i.2 (u i.1))

/-- The forms `Φ` of the glued surface are **sewn at `t`** from the forms `Ψ` near the curve `c`:
with the factor `h`, for every curve plumbed from `c` with parameter `t`, on every tensor, the
value of `Φ` is the sum of the series of the `Ψ μ` against the sewing elements. -/
def IsSewnAt (G : S.Glueing p q g S') (γ : SewingFamily hN K) (h : ℂ → ℂ) (t : ℝ)
    (l : S'.points → LevelLabel hN K) (c : PointedCurve S m)
    (Φ : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l)))
    (Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))) : Prop :=
  ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G c t c' →
    ∀ (u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
      (u : ∀ μ i, slModule hN
        (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast hN
          (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
          (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
            u' (Sum.inl y)) →
      (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
        HasSum (sewnTerm G γ h l c Ψ u t) (Φ m c' (PiTensorProduct.tprod ℂ u'))

/-- A factor of sewing: the germ at zero of a holomorphic function with the value one there. -/
def IsSewingFactor (h : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ h 0 ∧ h 0 = 1

/-- The forms `Φ i` are **sewn near `c`** from the forms `Ψ i`: one factor serves all the indices,
and for all small parameters `t > 0` each `Φ i` is sewn at `t` from the `Ψ i`. -/
def IsSewnNear (G : S.Glueing p q g S') (γ : SewingFamily hN K) (c : PointedCurve S m)
    {ι : Type*} (l : ι → S'.points → LevelLabel hN K)
    (Φ : ∀ i, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' (l i))))
    (Ψ : ∀ i μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label (l i) μ)))) :
    Prop :=
  ∃ h, IsSewingFactor h ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, IsSewnAt G γ h t (l i) c (Φ i) (Ψ i)

/-- **The glueing isomorphisms are sewing.**  For sewing elements `γ`, one family for all
surfaces, and for each glueing and each adapted curve on the surface which is glued there is a
germ `h` with `h(0) = 1`, common to all labels and sections, such that for all small parameters
`t > 0` each section of the glued surface is sewn at `t` from the components of its image under
the glueing isomorphism. This determines the glueing isomorphisms on sections up to one scalar for
each label: `FarTopology.ConformalBlocks.IsSewing.iff_exists_smul`.

See more: andersen-ueno-rt-from-cft p.6
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Section 7
See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Section 14.4, (79)–(80); Definition 12.1 (after Tsuchiya, Ueno, Yamada, 1989)
Convention: the flat sewn vacua are read in the preferred frames of the abelian vacua of the two surfaces, whose comparison is the germ `h`; the exponents are `Δ μ + d`. -/
def IsSewing (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V) :
    Prop :=
  ∃ γ : SewingFamily hN K, (∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a)) ∧
    ∀ (S S' : MarkedSurface) (p q : S.points)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
        IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
          (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1

end FarTopology.ConformalBlocks

end
