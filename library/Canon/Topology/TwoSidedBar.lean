import Canon.Lemmas.Topology.CompactlyGeneratedSigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The two-sided bar construction of a topological group and the space `EG`

For a topological group `G`, a space `H` with a right action of `G` and a space `F` with a left
action of `G`, the simplicial bar construction `B_•(H, G, F)` has the space `H × G^n × F` of
`n`-simplices; its faces multiply neighbouring entries and its degeneracies insert the identity
of `G`. Its geometric realization, formed in compactly generated spaces, is the two-sided bar
construction `B(H, G, F)`. The space `EG` is `B(G, G, ∗)`, on which `G` acts through left
multiplication on the first factor.

## Main definitions

* `MulAction.TwoSidedBar H G F`: the space `B(H, G, F)`, the quotient of the disjoint union of
  the spaces `H × G^n × F × Δ^n` by the identifications of the geometric realization, with
  `MulAction.TwoSidedBar.pull`, the simplicial operators of `B_•(H, G, F)`.
* `MulAction.EG G`: the space `B(G, G, ∗)` with its left action of `G`.
-/

universe u

open MulOpposite

namespace MulAction

/-- The simplicial operator `θ^* : B_n(H, G, F) → B_m(H, G, F)` of the bar construction, for a
monotone map `θ : [m] → [n]`. With `P j = g_1 ⋯ g_j` the partial products of
`(h, g_1, …, g_n, x)`, it sends this simplex to `(h · P (θ 0), …, (P (θ (i - 1)))⁻¹ · P (θ i),
…, ((P (θ m))⁻¹ · P n) • x)`: the entries `g_j` with `j ≤ θ 0` are multiplied into `h`, those
with `θ (i - 1) < j ≤ θ i` are multiplied together, and those with `θ m < j` act on `x`. -/
def TwoSidedBar.pull {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F] {m n : ℕ}
    (θ : Fin (m + 1) →o Fin (n + 1)) (b : H × (Fin n → G) × F) : H × (Fin m → G) × F :=
  (op (Fin.partialProd b.2.1 (θ 0)) • b.1,
    fun i => (Fin.partialProd b.2.1 (θ i.castSucc))⁻¹ * Fin.partialProd b.2.1 (θ i.succ),
    ((Fin.partialProd b.2.1 (θ (Fin.last m)))⁻¹ * Fin.partialProd b.2.1 (Fin.last n)) • b.2.2)

/-- The identifications of the geometric realization of the bar construction: a point
`(θ^* b, s)` of `B_m(H, G, F) × Δ^m` is identified with the point `(b, θ_* s)` of
`B_n(H, G, F) × Δ^n`, for every monotone map `θ : [m] → [n]`. -/
def TwoSidedBar.Rel (H G F : Type u) [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]
    (p q : Σ n : ℕ, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1))) : Prop :=
  ∃ θ : Fin (p.1 + 1) →o Fin (q.1 + 1),
    p.2.1 = TwoSidedBar.pull θ q.2.1 ∧ q.2.2 = stdSimplex.map θ p.2.2

/-- The two-sided bar construction `B(H, G, F)` of a group `G`, a right `G`-space `H` and a left
`G`-space `F`: the geometric realization of the simplicial bar construction, the quotient of
the disjoint union of the spaces `H × G^n × F × Δ^n` by the identifications
`(θ^* b, s) ∼ (b, θ_* s)`. -/
def TwoSidedBar (H G F : Type u) [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F] : Type u :=
  Quot (TwoSidedBar.Rel H G F)

/-- The two-sided bar construction carries the quotient topology of the disjoint union of the
products `H × G^n × F × Δ^n`, formed in compactly generated spaces: the disjoint union of the
product topologies is refined to its compactly generated topology. -/
instance TwoSidedBar.instTopologicalSpace (H G F : Type u) [Group G] [MulAction Gᵐᵒᵖ H]
    [MulAction G F] [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace F] :
    TopologicalSpace (TwoSidedBar H G F) :=
  TopologicalSpace.coinduced (Quot.mk (TwoSidedBar.Rel H G F))
    (TopologicalSpace.compactlyGenerated.{u}
      (Σ n : ℕ, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1))))

/-- The class in `B(H, G, F)` of a point of `H × G^n × F × Δ^n`. -/
def TwoSidedBar.mk {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F] {n : ℕ}
    (b : H × (Fin n → G) × F) (s : stdSimplex ℝ (Fin (n + 1))) : TwoSidedBar H G F :=
  Quot.mk _ ⟨n, b, s⟩

variable {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]

section SMul

variable {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H]

/-- Acting on the first factor commutes with the simplicial operators. -/
theorem TwoSidedBar.pull_smul (γ : Γ) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (b : H × (Fin n → G) × F) :
    TwoSidedBar.pull θ (γ • b.1, b.2) =
      (γ • (TwoSidedBar.pull θ b).1, (TwoSidedBar.pull θ b).2) :=
  Prod.ext (smul_comm γ _ b.1).symm rfl

/-- Acting on the first factor preserves the identifications of the realization. -/
theorem TwoSidedBar.Rel.smul (γ : Γ)
    {p q : Σ n : ℕ, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1))}
    (h : TwoSidedBar.Rel H G F p q) :
    TwoSidedBar.Rel H G F ⟨p.1, (γ • p.2.1.1, p.2.1.2), p.2.2⟩
      ⟨q.1, (γ • q.2.1.1, q.2.1.2), q.2.2⟩ := by
  obtain ⟨θ, h₁, h₂⟩ := h
  refine ⟨θ, ?_, h₂⟩
  change (γ • p.2.1.1, p.2.1.2) = TwoSidedBar.pull θ (γ • q.2.1.1, q.2.1.2)
  rw [TwoSidedBar.pull_smul, ← h₁]

/-- An action on `H` which commutes with the right action of `G` acts on `B(H, G, F)`, through
the first factor: `γ • [h, g_1, …, g_n, x; s] = [γ • h, g_1, …, g_n, x; s]`. -/
instance TwoSidedBar.instSMul {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]
    {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] : SMul Γ (TwoSidedBar H G F) where
  smul γ := Quot.map (fun p => ⟨p.1, (γ • p.2.1.1, p.2.1.2), p.2.2⟩)
    fun _ _ h => TwoSidedBar.Rel.smul γ h

/-- The action of `1` on `B(H, G, F)` is trivial and the action of a product is the composite
of the actions. -/
instance TwoSidedBar.instMulAction {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H]
    [MulAction G F] {Γ : Type*} [Monoid Γ] [MulAction Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] :
    MulAction Γ (TwoSidedBar H G F) where
  one_smul p := Quot.inductionOn p fun p =>
    congrArg (Quot.mk _) (by dsimp only; rw [one_smul])
  mul_smul γ γ' p := Quot.inductionOn p fun p =>
    congrArg (Quot.mk _) (by dsimp only; rw [mul_smul])

end SMul

section Continuity

variable [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace F]

/-- A map from `B(H, G, F)` is continuous as soon as its composites with the classes of the
continuous maps from compact Hausdorff spaces to the spaces `H × G^n × F × Δ^n` are
continuous. -/
theorem TwoSidedBar.continuous_of_forall_compHaus {Y : Type*} [TopologicalSpace Y]
    {f : TwoSidedBar H G F → Y}
    (h : ∀ (n : ℕ) (S : CompHaus.{u})
      (g : C(S, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)))),
      Continuous fun s => f (TwoSidedBar.mk (g s).1 (g s).2)) :
    Continuous f :=
  continuous_coinduced_dom.2 (continuous_compactlyGenerated_sigma_dom h)

/-- The class of a point of `H × G^n × F × Δ^n` which depends continuously on a point of a
compactly generated space depends continuously on it. -/
theorem TwoSidedBar.continuous_mk {Z : Type*} [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] {n : ℕ} {b : Z → H × (Fin n → G) × F}
    {s : Z → stdSimplex ℝ (Fin (n + 1))} (hb : Continuous b) (hs : Continuous s) :
    Continuous fun z => TwoSidedBar.mk (b z) (s z) :=
  @Continuous.comp Z (Σ n : ℕ, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)))
    (TwoSidedBar H G F) _ (TopologicalSpace.compactlyGenerated.{u} _) _ _ _
    continuous_coinduced_rng
    (Continuous.compactlyGenerated_rng (continuous_sigmaMk.comp (hb.prodMk hs)))

/-- An action on `H` by continuous maps, commuting with the right action of `G`, acts on
`B(H, G, F)` by continuous maps. -/
theorem TwoSidedBar.continuous_const_smul {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H]
    [ContinuousConstSMul Γ H] (γ : Γ) : Continuous fun p : TwoSidedBar H G F => γ • p :=
  TwoSidedBar.continuous_of_forall_compHaus fun _ _ g =>
    TwoSidedBar.continuous_mk
      (((continuous_fst.comp (continuous_fst.comp g.continuous)).const_smul γ).prodMk
        (continuous_snd.comp (continuous_fst.comp g.continuous)))
      (continuous_snd.comp g.continuous)

end Continuity

/-- The space `EG` of a topological group `G`: the two-sided bar construction `B(G, G, ∗)` of
`G` acting on itself by right multiplication and on a one-point space, that is, the geometric
realization of the simplicial space with `n`-simplices `G × G^n`, faces
`d_0 (h, g_1, …, g_n) = (h g_1, g_2, …, g_n)`,
`d_i (h, g_1, …, g_n) = (h, g_1, …, g_i g_{i + 1}, …, g_n)` for `0 < i < n` and
`d_n (h, g_1, …, g_n) = (h, g_1, …, g_{n - 1})`, and degeneracies inserting the identity of `G`;
together with the left action of `G` by left multiplication on the first factor,
`g • [h, g_1, …, g_n; s] = [g h, g_1, …, g_n; s]`. It is an object of the category of spaces
with an action of `G`, that is, of functors from `G`, as a category with one object, to spaces.
Convention: the realization is the quotient of the disjoint union of the G × G^n × Δ^n, with its compactly generated topology, by (θ^* b, s) ∼ (b, θ_* s) for all monotone θ : {0, …, m} → {0, …, n} (faces and degeneracies generate these); the action is given by its maps ρ(g), joint continuity being a property.
See more: standard textbooks -/
def EG (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Action TopCat.{u} G where
  V := TopCat.of (TwoSidedBar G G PUnit.{u + 1})
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun p => g • p, TwoSidedBar.continuous_const_smul g⟩
      map_one' := TopCat.ext fun p => one_smul G p
      map_mul' g g' := TopCat.ext fun p => mul_smul g g' p }

end MulAction
