/-
Conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.OpenConeScale
import Canon.Topology.Stratified.CZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Minimal

/-!
# Conically smooth stratified spaces

A basic is a product `E × C(L)` of a Euclidean space and the open cone of a stratified space `L`;
its cone-locus is `E × {apex}`. A conically smooth stratified space is a `C⁰` stratified space with
a maximal atlas of basics whose links are compact conically smooth stratified spaces of smaller
depth. The definition is by induction on the rank (the depth plus one, and `0` for the empty poset);
the rank of a space may be infinite, those of the links are finite. Conical smoothness of a map
between basics joins the derivative along the cone-locus with a recursion on the links; it is
carried out over a `Topology.ConicalLevel`, a supply of structured spaces, each with a rank and with
charts whose links have smaller rank.

## Main definitions

* `Topology.IsStratifiedOpenEmbedding s t f`: an open embedding over a map of posets which keeps
  different strata apart.
* `Topology.ConicallyContDiffAlong k U g`: `g`, defined on `U`, is `C^k` along the cone-locus.
* `Topology.ConicalLevel.SmoothOn`: conical smoothness between the basics of a level.
* `Topology.ConicalLevel.upTo r`: the level of all structures of rank less than `r`.
* `Topology.ConicallySmoothStructure X`: a conically smooth structure on `X`.
* `Topology.ConicallySmoothStratifiedSpace`: the bundled spaces.
* `Topology.conicallySmoothLevel`: the level of all conically smooth structures; its recursion
  gives conical smoothness between arbitrary basics.
* `Topology.IsConicallySmoothAtlas X A`: `A` is a maximal atlas of `X`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- An open embedding of stratified spaces: it lies over a continuous map of the posets, and this
map takes different non-empty strata to different strata. -/
def IsStratifiedOpenEmbedding {X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PartialOrder P] [PartialOrder Q] (s : C(X, WithUpper P)) (t : C(Y, WithUpper Q))
    (f : X → Y) : Prop :=
  IsOpenEmbedding f ∧
    ∃ φ : StratifiedHom s t, ⇑φ.toContinuousMap = f ∧ InjOn φ.base (range s)

namespace StratifiedSpace

/-- The stratification of the basic `E × C(L)` over the left cone of the poset of `L`: it only
looks at the cone coordinate. -/
def basicStrat (E : Type) [TopologicalSpace E] (L : StratifiedSpace.{0}) :
    C(E × OpenCone L.carrier, WithUpper (WithBot L.poset)) :=
  ⟨fun x => L.openConeStrat x.2, L.continuous_openConeStrat.comp continuous_snd⟩

/-- The poset of `X` has chains of `n` elements exactly for `n ≤ r`; for `r = d + 1` this says that
the depth of `X` is `d`, for `r = 0` that the poset is empty, and for `r = ⊤` that it has chains of
every length. -/
def HasRank (X : StratifiedSpace.{0}) (r : ℕ∞) : Prop :=
  ∀ n : ℕ, (∃ c : LTSeries X.poset, c.length = n) ↔ n < r

theorem HasRank.unique {X : StratifiedSpace.{0}} {r r' : ℕ∞} (h : X.HasRank r)
    (h' : X.HasRank r') : r = r' := by
  have key : ∀ {r r' : ℕ∞}, X.HasRank r → X.HasRank r' → ¬ r < r' := by
    intro r r' h h' hlt
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    exact lt_irrefl _ ((h n).1 ((h' n).2 hlt))
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem HasRank.exists_length_eq {X : StratifiedSpace.{0}} {r s : ℕ∞} (h : X.HasRank r)
    (hs : s < r) : ∃ c : LTSeries X.poset, (c.length : ℕ∞) = s := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hs)
  exact ((h n).2 hs).imp fun _ => congrArg _

theorem HasRank.lt_of_exists {X : StratifiedSpace.{0}} {r s : ℕ∞} (h : X.HasRank r)
    (hs : ∃ c : LTSeries X.poset, (c.length : ℕ∞) = s) : s < r := by
  obtain ⟨c, rfl⟩ := hs
  exact (h _).1 ⟨c, rfl⟩

theorem HasRank.of_nat {X : StratifiedSpace.{0}} {m : ℕ}
    (h : ∀ n : ℕ, (∃ c : LTSeries X.poset, c.length = n) ↔ n < m) : X.HasRank m :=
  fun n => (h n).trans Nat.cast_lt.symm

/-- A strictly monotone map of posets does not lower the rank. -/
theorem HasRank.le_of_strictMono {X Y : StratifiedSpace.{0}} {r s : ℕ∞} (hX : X.HasRank r)
    (hY : Y.HasRank s) {u : X.poset → Y.poset} (hu : StrictMono u) : r ≤ s := by
  refine not_lt.1 fun h => ?_
  obtain ⟨c, hc⟩ := hX.exists_length_eq h
  exact lt_irrefl s (hY.lt_of_exists ⟨c.map u hu, hc⟩)

/-- A strictly monotone map on the cone poset raises a finite rank. -/
theorem HasRank.lt_of_strictMono {X Y : StratifiedSpace.{0}} {r s : ℕ∞} (hX : X.HasRank r)
    (htop : r ≠ ⊤) (hY : Y.HasRank s) {u : WithBot X.poset → Y.poset} (hu : StrictMono u) :
    r < s := by
  refine hY.lt_of_exists ?_
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 htop
  rcases n with _ | n
  · exact ⟨RelSeries.singleton _ (u ⊥), rfl⟩
  · obtain ⟨c, hc⟩ := (hX n).2 (Nat.cast_lt.2 n.lt_succ_self)
    let c' : LTSeries (WithBot X.poset) :=
      (c.map WithBot.some fun _ _ h => WithBot.coe_lt_coe.2 h).cons ⊥ (WithBot.bot_lt_coe _)
    have hcl : c'.length = c.length + 1 := by
      simp [c', RelSeries.cons, LTSeries.map]
    exact ⟨c'.map u hu, congrArg _ (hcl.trans (congrArg _ hc))⟩

/-- A finite poset has finite rank. -/
theorem HasRank.ne_top {X : StratifiedSpace.{0}} [Finite X.poset] {r : ℕ∞} (h : X.HasRank r) :
    r ≠ ⊤ := by
  rintro rfl
  obtain ⟨c, hc⟩ := (h (Nat.card X.poset)).2 (ENat.natCast_lt_top _)
  have hle := Nat.card_le_card_of_injective c.toFun c.strictMono.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hc] at hle
  omega

/-- Every stratified space has a rank. -/
theorem exists_hasRank (X : StratifiedSpace.{0}) : ∃ r, X.HasRank r := by
  classical
  have hmono : ∀ {m n : ℕ}, m ≤ n → (∃ c : LTSeries X.poset, c.length = n) →
      ∃ c : LTSeries X.poset, c.length = m := by
    rintro m n hmn ⟨c, rfl⟩
    exact ⟨c.take ⟨m, Nat.lt_succ_of_le hmn⟩, rfl⟩
  by_cases h : ∀ n : ℕ, ∃ c : LTSeries X.poset, c.length = n
  · exact ⟨⊤, fun n => iff_of_true (h n) (ENat.natCast_lt_top n)⟩
  · push Not at h
    refine ⟨(Nat.find h : ℕ), fun n => ?_⟩
    rw [Nat.cast_lt]
    constructor
    · intro hn
      by_contra hle
      obtain ⟨c, hc⟩ := hmono (not_lt.1 hle) hn
      exact Nat.find_spec h c hc
    · intro hn
      simpa using Nat.find_min h hn

end StratifiedSpace

/-- The map `γ` that moves towards the cone-locus: at time `t` the tangent datum `((p, v), c)`
goes to `(p + t v, t c)`. -/
def coneRay {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0 × ((E × E) × OpenCone Y)) : E × OpenCone Y :=
  (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, OpenCone.scale q.1 q.2.2)

/-- The difference quotient of `g` along the cone-locus: the conjugate `γ⁻¹ ∘ g ∘ γ` at time `t`,
the base point left out. -/
def coneQuotient {E F Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × OpenCone Y → F × OpenCone Z)
    (q : ℝ≥0 × ((E × E) × OpenCone Y)) : F × OpenCone Z :=
  (((q.1 : ℝ))⁻¹ • ((g (coneRay q)).1 - (g (q.2.1.1, OpenCone.apex)).1),
    OpenCone.scale q.1⁻¹ (g (coneRay q)).2)

/-- The map `g`, defined on `U`, is `C^k` along the cone-locus. For `k = 0`: it is continuous on
`U`. For `k + 1`: it is continuous, it takes the cone-locus in `U` into the cone-locus, and the
quotients `γ⁻¹ ∘ g ∘ γ`, taken for `t > 0` wherever they are defined, extend continuously to
`t = 0` by a derivative on the tangents at `U` which is `C^k` along its own cone-locus. -/
def ConicallyContDiffAlong {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] :
    ℕ → ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F], Set (E × OpenCone Y) → (E × OpenCone Y → F × OpenCone Z) → Prop
  | 0 => fun _ _ _ _ _ _ U g => ContinuousOn g U
  | k + 1 => fun E F _ _ _ _ U g =>
    ContinuousOn g U ∧ (∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
    ∃ Dg : (E × E) × OpenCone Y → (F × F) × OpenCone Z,
      ConicallyContDiffAlong k (E × E) (F × F) {x | (x.1.1, OpenCone.apex) ∈ U} Dg ∧
      ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
        (Dg x).1.1 = (g (x.1.1, OpenCone.apex)).1 ∧
        Tendsto (coneQuotient g)
          (𝓝[{q | 0 < q.1 ∧ (q.2.1.1, OpenCone.apex) ∈ U ∧ coneRay q ∈ U}] (0, x))
          (𝓝 ((Dg x).1.2, (Dg x).2))

/-- A chart of a space `X` by a basic, the link carrying a datum of type `Str`: a dimension, a
link with its datum, and a map of the basic into the space. -/
abbrev BasicChart (Str : StratifiedSpace.{0} → Type 1) (X : StratifiedSpace.{0}) : Type 1 :=
  Σ (n : ℕ) (L : StratifiedSpace.{0}),
    Str L × (EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier)

namespace BasicChart

variable {Str Str' : StratifiedSpace.{0} → Type 1} {X : StratifiedSpace.{0}}

/-- The dimension of the cone-locus. -/
abbrev dim (φ : BasicChart Str X) : ℕ := φ.1

/-- The link. -/
abbrev link (φ : BasicChart Str X) : StratifiedSpace.{0} := φ.2.1

/-- The datum of the link. -/
abbrev str (φ : BasicChart Str X) : Str φ.link := φ.2.2.1

/-- The map of the basic into the space. -/
abbrev map (φ : BasicChart Str X) :
    EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier → X.carrier := φ.2.2.2

/-- The same chart with another datum on the link. -/
def mapStr (u : ∀ L, Str L → Str' L) (φ : BasicChart Str X) : BasicChart Str' X :=
  ⟨φ.dim, φ.link, u φ.link φ.str, φ.map⟩

/-- The chart of a basic `E × C(X)` off its cone-locus given by a chart `φ` of `X`:
`((p, s, v), c) ↦ (p, (exp s, φ (v, c)))`, the half-line being read as the line by `exp`. -/
def coneChart (E : Type) (φ : BasicChart Str X) :
    (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier → E × OpenCone X.carrier :=
  fun a => (a.1.1, OpenCone.mk (Real.toNNReal (Real.exp a.1.2.1)) (φ.map (a.1.2.2, a.2)))

end BasicChart

/-- A supply of structured stratified spaces for the inductive definition: a type of structures
on each space, a rank, and charts by basics on structured spaces of smaller rank. -/
abbrev ConicalLevel : Type 2 :=
  Σ' (Str : StratifiedSpace.{0} → Type 1) (rank : ∀ X, Str X → ℕ∞)
    (charts : ∀ X, Str X → Set (BasicChart Str X)),
    ∀ X a, ∀ φ ∈ charts X a, rank φ.link φ.str < rank X a

namespace ConicalLevel

/-- The structures of a level on a space. -/
abbrev Str (L : ConicalLevel) : StratifiedSpace.{0} → Type 1 := L.1

/-- The rank of a structure. -/
abbrev rank (L : ConicalLevel) {X : StratifiedSpace.{0}} (a : L.Str X) : ℕ∞ := L.2.1 X a

/-- The charts of a structure. -/
abbrev charts (L : ConicalLevel) {X : StratifiedSpace.{0}} (a : L.Str X) :
    Set (BasicChart L.Str X) := L.2.2.1 X a

/-- Links have smaller rank. -/
theorem rank_link_lt (L : ConicalLevel) {X : StratifiedSpace.{0}} (a : L.Str X)
    (φ : BasicChart L.Str X) (hφ : φ ∈ L.charts a) : L.rank φ.str < L.rank a :=
  L.2.2.2 X a φ hφ

variable (L : ConicalLevel)

/-- Conical smoothness on `U ⊆ E × C(Y)` of a map `g` into `F × C(Z)`, by recursion on the ranks
of `Y` and `Z`. The map is continuous on `U`; near each point of the cone-locus in `U` that it
takes into the cone-locus it is `C^k` along the cone-locus for every `k` (in particular it takes
all nearby points of the cone-locus into the cone-locus); it is conically smooth in each chart
of the source off the cone-locus; and so it is in each chart of the target off the cone-locus,
on the part of `U` that lands there. -/
def SmoothOn {Y Z : StratifiedSpace.{0}} (a : L.Str Y) (b : L.Str Z) (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (E × OpenCone Y.carrier))
    (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier) : Prop :=
  ContinuousOn g U ∧
    (∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex →
      ∃ W, IsOpen W ∧ (p, OpenCone.apex) ∈ W ∧ ∀ k, ConicallyContDiffAlong k E F (U ∩ W) g) ∧
    (∀ ψ, ψ ∈ L.charts a →
      SmoothOn ψ.str b (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) F
        (ψ.coneChart E ⁻¹' U) (g ∘ ψ.coneChart E)) ∧
    ∀ χ, χ ∈ L.charts b → ∀ h : E × OpenCone Y.carrier →
        (F × ℝ × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier,
      EqOn (χ.coneChart F ∘ h) g (U ∩ g ⁻¹' range (χ.coneChart F)) →
        SmoothOn a χ.str E (F × ℝ × EuclideanSpace ℝ (Fin χ.dim))
          (U ∩ g ⁻¹' range (χ.coneChart F)) h
termination_by (L.rank a, L.rank b)
decreasing_by
  · exact Prod.Lex.left _ _ (L.rank_link_lt a ψ ‹_›)
  · exact Prod.Lex.right _ (L.rank_link_lt b χ ‹_›)

/-- A conically smooth isomorphism of a whole basic onto an open part of another: an open
embedding which is conically smooth and whose inverse is conically smooth on the image. Between
two charts of a stratified space such a map keeps the strata, as both charts do. -/
def IsSmoothOpenEmbedding {Y Z : StratifiedSpace.{0}} (a : L.Str Y) (b : L.Str Z)
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier) : Prop :=
  IsOpenEmbedding g ∧
    L.SmoothOn a b E F univ g ∧
    ∀ h : F × OpenCone Z.carrier → E × OpenCone Y.carrier,
      Function.LeftInverse h g → L.SmoothOn b a F E (range g) h

/-- The first two conditions on an atlas of a space of rank `r`, the links coming from the level:
the charts are open embeddings of stratified spaces from basics with compact links of rank less
than `r`, their images form a basis of the topology, and the transition maps are conically
smooth isomorphisms onto their images. -/
def IsPreAtlas (r : ℕ∞) (X : StratifiedSpace.{0}) (A : Set (BasicChart L.Str X)) : Prop :=
  (∀ φ ∈ A, CompactSpace φ.link.carrier) ∧
    (∀ φ ∈ A, L.rank φ.str < r) ∧
    (∀ φ ∈ A, IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
    TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
    ∀ φ ∈ A, ∀ ψ ∈ A,
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        ψ.map ∘ g = φ.map →
          L.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) g

variable {L} {r : ℕ∞} {X : StratifiedSpace.{0}} {A : Set (BasicChart L.Str X)}

theorem IsPreAtlas.compactSpace (h : L.IsPreAtlas r X A) :
    ∀ φ ∈ A, CompactSpace φ.link.carrier :=
  h.1

theorem IsPreAtlas.rank_lt (h : L.IsPreAtlas r X A) : ∀ φ ∈ A, L.rank φ.str < r :=
  h.2.1

theorem IsPreAtlas.isStratifiedOpenEmbedding (h : L.IsPreAtlas r X A) :
    ∀ φ ∈ A, IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map :=
  h.2.2.1

theorem IsPreAtlas.isTopologicalBasis (h : L.IsPreAtlas r X A) :
    TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) :=
  h.2.2.2.1

theorem IsPreAtlas.transition (h : L.IsPreAtlas r X A) :
    ∀ φ ∈ A, ∀ ψ ∈ A,
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        ψ.map ∘ g = φ.map →
          L.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) g :=
  h.2.2.2.2

end ConicalLevel

namespace ConicalLevel

/-- The structures of rank exactly `r` over a level: a `C⁰` stratified space of that rank with a
maximal atlas by charts from the level. The rank is the depth of the poset plus one, so the space
determines it (`Topology.StratifiedSpace.HasRank.unique`), and `⊤` if the poset has chains of every
length. For the levels `upTo r` these atlases are exactly the maximal atlases of basics of Ayala,
Francis and Tanaka, with their conically smooth transition maps
(`Topology.existsUnique_charts_eq_iff`,
`Topology.ConicallySmoothStratifiedSpace.exists_equiv_maximalAtlas`). -/
def Atlas (L : ConicalLevel) (r : ℕ∞) (X : StratifiedSpace.{0}) : Type 1 :=
  {A : Set (BasicChart L.Str X) //
    X.HasRank r ∧ IsCZeroStratified X ∧ Maximal (L.IsPreAtlas r X) A}

namespace Atlas

variable {L : ConicalLevel} {r : ℕ∞} {X : StratifiedSpace.{0}}

/-- The charts of an atlas. -/
abbrev charts (A : L.Atlas r X) : Set (BasicChart L.Str X) := A.1

theorem hasRank (A : L.Atlas r X) : X.HasRank r := A.2.1

theorem isCZeroStratified (A : L.Atlas r X) : IsCZeroStratified X := A.2.2.1

theorem maximal (A : L.Atlas r X) : Maximal (L.IsPreAtlas r X) A.charts := A.2.2.2

/-- The links of the charts have smaller rank. -/
theorem rank_lt (A : L.Atlas r X) : ∀ φ ∈ A.charts, L.rank φ.str < r := A.maximal.1.rank_lt

end Atlas

/-- The level which adds to `L` the structures of rank `r` over it. The charts of a new structure
with links of rank `≥ r` do not occur, by the definition of an atlas. -/
def extend (L : ConicalLevel) (r : ℕ∞) : ConicalLevel :=
  ⟨fun X => L.Str X ⊕ L.Atlas r X,
    fun _ => Sum.elim L.rank fun _ => r,
    fun _ => Sum.elim (fun a => BasicChart.mapStr (fun _ => Sum.inl) '' L.charts a)
      fun A => BasicChart.mapStr (fun _ => Sum.inl) '' A.charts,
    fun X a φ hφ => by
      rcases a with a | A
      · obtain ⟨ψ, hψ, rfl⟩ := hφ
        exact L.rank_link_lt a ψ hψ
      · obtain ⟨ψ, hψ, rfl⟩ := hφ
        exact A.rank_lt ψ hψ⟩

/-- The level of the structures of rank less than the number `n`; the first one has none. -/
def stage : ℕ → ConicalLevel
  | 0 => ⟨fun _ => PEmpty, fun _ a => a.elim, fun _ a => a.elim, fun _ a => a.elim⟩
  | n + 1 => (stage n).extend n

/-- A structure of rank less than `n`, with its rank. -/
def stageRank : ∀ (n : ℕ) {X : StratifiedSpace.{0}}, (stage n).Str X →
    Σ r : ℕ, (stage r).Atlas r X
  | 0, _, a => a.elim
  | n + 1, _, .inl a => stageRank n a
  | _ + 1, _, .inr A => ⟨_, A⟩

theorem fst_stageRank : ∀ (n : ℕ) {X : StratifiedSpace.{0}} (a : (stage n).Str X),
    ((stageRank n a).1 : ℕ∞) = (stage n).rank a
  | 0, _, a => a.elim
  | n + 1, _, .inl a => fst_stageRank n a
  | _ + 1, _, .inr _ => rfl

/-- The level of the structures of finite rank. -/
def finite : ConicalLevel :=
  ⟨fun X => Σ r : ℕ, (stage r).Atlas r X, fun _ a => a.1,
    fun _ a => BasicChart.mapStr (fun _ => stageRank a.1) '' a.2.charts,
    fun X a φ hφ => by
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      exact (fst_stageRank a.1 ψ.str).trans_lt (a.2.rank_lt ψ hψ)⟩

/-- The level of the structures of rank less than `r`. -/
def upTo : ℕ∞ → ConicalLevel
  | (n : ℕ) => stage n
  | ⊤ => finite

end ConicalLevel

open ConicalLevel

/-- A conically smooth structure on a stratified space: its rank `r` and a maximal atlas whose
links carry structures of rank less than `r`, so of finite rank. The space is `C⁰` and its poset has
rank `r`, so `r` is determined by the space. -/
def ConicallySmoothStructure (X : StratifiedSpace.{0}) : Type 1 :=
  Σ r : ℕ∞, (upTo r).Atlas r X

/-- A structure of rank less than `r` as a conically smooth structure. -/
def ConicalLevel.toStructure : ∀ (r : ℕ∞) {X : StratifiedSpace.{0}},
    (upTo r).Str X → ConicallySmoothStructure X
  | (n : ℕ), _, a => ⟨(stageRank n a).1, (stageRank n a).2⟩
  | ⊤, _, a => ⟨a.1, a.2⟩

theorem ConicalLevel.fst_toStructure : ∀ (r : ℕ∞) {X : StratifiedSpace.{0}} (a : (upTo r).Str X),
    (toStructure r a).1 = (upTo r).rank a
  | (n : ℕ), _, a => fst_stageRank n a
  | ⊤, _, _ => rfl

namespace ConicallySmoothStructure

variable {X : StratifiedSpace.{0}}

/-- The charts of a structure, their links carrying conically smooth structures. -/
def charts (a : ConicallySmoothStructure X) : Set (BasicChart ConicallySmoothStructure X) :=
  BasicChart.mapStr (fun _ => toStructure a.1) '' a.2.charts

end ConicallySmoothStructure

/-- The level of all conically smooth structures. Its recursion defines conical smoothness
between basics with arbitrary conically smooth links. -/
@[reducible]
def conicallySmoothLevel : ConicalLevel :=
  ⟨ConicallySmoothStructure, fun _ a => a.1, fun _ => ConicallySmoothStructure.charts,
    fun X a φ hφ => by
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      show (toStructure a.1 ψ.str).1 < a.1
      rw [fst_toStructure]
      exact a.2.rank_lt ψ hψ⟩

/-- A conically smooth stratified space: a `C⁰` stratified space with a conically smooth atlas,
defined by induction on the depth. The depth of the links is finite, that of the space need not be:
`ℕ` stratified by itself is such a space
(`Topology.exists_conicallySmoothStructure_orderedNaturals`). These spaces correspond exactly to the
maximal atlases of basics of Ayala, Francis and Tanaka
(`Topology.ConicallySmoothStratifiedSpace.exists_equiv_maximalAtlas`): for every transition map `f`
each `f_ψ` lies in the atlas of the target, and the limits (1.1.1) that define `D f` exist to all
orders, as limits of maps. With limits along each ray by itself this would be false
(`Topology.not_maximal_isAtlasAlongRays`), and conically smooth maps would not compose
(`Topology.exists_not_isTransitionAlongRays_comp`). It would also be false without the condition on
the inverse of a transition map (`Topology.exists_maximal_isAtlasOneWay`), or if of an embedding
that misses the cone-locus only the composites with the charts of the link had to belong to the
atlas (`Topology.exists_maximal_isAtlasByLinkCharts`).

Convention: posets have the upper topology; open embeddings keep different non-empty strata apart; along the cone-locus the limit defining the derivative is a continuous extension in time and tangent jointly, as in the definition of a conically smooth map, and transition maps have conically smooth inverses on their images.

The structure consists of the rank of the poset (the depth plus one; `0` when the poset is empty and
`⊤` when it has chains of every length) and a maximal set of open embeddings of basics `ℝ^i × C(Z)`,
where each `Z` is a compact conically smooth stratified space of smaller rank, whose images form a
basis of the topology and whose transition maps are conically smooth isomorphisms onto their images.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.7 -/
structure ConicallySmoothStratifiedSpace : Type 1 where
  /-- The underlying stratified space. -/
  toStratifiedSpace : StratifiedSpace.{0}
  /-- The conically smooth structure. -/
  str : ConicallySmoothStructure toStratifiedSpace

namespace ConicallySmoothStratifiedSpace

/-- The rank of a space: its depth plus one, `0` when its poset is empty, and `⊤` when this has
chains of every length. -/
def rank (X : ConicallySmoothStratifiedSpace) : ℕ∞ :=
  X.str.1

/-- The underlying points. -/
abbrev carrier (X : ConicallySmoothStratifiedSpace) : Type :=
  X.toStratifiedSpace.carrier

/-- The charts of the atlas of a space. -/
def charts (X : ConicallySmoothStratifiedSpace) :
    Set (BasicChart ConicallySmoothStructure X.toStratifiedSpace) :=
  X.str.charts

end ConicallySmoothStratifiedSpace

/-- A conically smooth atlas on a `C⁰` stratified space `X`: a maximal set of open embeddings
into `X` of basics `ℝ^i × C(Z)`, each `Z` a compact conically smooth stratified space of depth
smaller than that of `X`, such that the images form a basis of the topology and every map of
basics over `X` is a conically smooth isomorphism onto its image.

See more: ayala-francis-tanaka-stratified p.7
See more: ayala-francis-tanaka-stratified p.8
See more: ayala-francis-tanaka-stratified p.7
Convention: as for `ConicallySmoothStratifiedSpace`, the links have depth smaller than that of `X`: the poset of `X` has a strictly increasing sequence longer than every one in the poset of a link, and the open embeddings keep different non-empty strata apart. -/
def IsConicallySmoothAtlas (X : StratifiedSpace.{0})
    (A : Set (BasicChart ConicallySmoothStructure X)) : Prop :=
  IsCZeroStratified X ∧
    Maximal (fun B : Set (BasicChart ConicallySmoothStructure X) =>
      (∀ φ ∈ B, CompactSpace φ.link.carrier ∧
        (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
        IsStratifiedOpenEmbedding
          (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
      TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' B) ∧
      ∀ φ ∈ B, ∀ ψ ∈ B,
        ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
            EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
          ψ.map ∘ g = φ.map →
            conicallySmoothLevel.IsSmoothOpenEmbedding φ.str ψ.str
              (EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin ψ.dim)) g) A

end Topology
