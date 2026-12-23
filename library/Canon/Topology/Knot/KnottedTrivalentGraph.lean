import Canon.Topology.Knot.LocalMove
import Canon.Skein.Web.Kuperberg

/-!
# Ribbon trivalent graphs in a space, and Kuperberg webs

`RibbonTrivalentGraph X` carries examples and local moves to `Knot.KnottedTrivalentGraph`;
`Kuperberg.Web` is a labelled trivalent graph in a manifold with its vertex types.
-/


open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A ribbon trivalent graph in a topological space `X`, given by vertex discs, edge bands and
closed bands with a collar of the whole ribbon. The knotted trivalent graphs of the 3-sphere are
`Knot.KnottedTrivalentGraph`; those with a collar are the images of these graphs. -/
structure RibbonTrivalentGraph where
  nV : ℕ
  nE : ℕ
  nC : ℕ
  ends : Fin nE × Bool → Fin nV
  card_ends : ∀ v, Nat.card {p // ends p = v} = 3
  disc : Fin nV → ℝ × ℝ → X
  band : Fin nE → ℝ × ℝ → X
  ring : Fin nC → ℝ × ℝ → X
  twist : Fin nC → ℤˣ
  continuousOn_disc : ∀ v, ContinuousOn (disc v) (closedBall 0 1)
  continuousOn_band : ∀ i, ContinuousOn (band i) (Icc 0 1 ×ˢ Icc (-1) 1)
  continuous_ring : ∀ j, Continuous (ring j)
  ring_periodic : ∀ j t s, ring j (t + 1, s) = ring j (t, ((twist j : ℤ) : ℝ) * s)
  band_end : ∀ i b, ∀ s ∈ Icc (-1 : ℝ) 1,
    band i (if b then 1 else 0, s) ∈ disc (ends (i, b)) '' sphere 0 1
  injOn_end : InjOn (fun q : (Fin nE × Bool) × ℝ ↦ band q.1.1 (if q.1.2 then 1 else 0, q.2))
    (univ ×ˢ Icc (-1) 1)
  injOn : InjOn (fun q : (Fin nV ⊕ Fin nE ⊕ Fin nC) × (ℝ × ℝ) ↦ Sum.elim disc (Sum.elim band ring)
    q.1 q.2) {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall 0 1) (Sum.elim (fun _ ↦ Ioo 0 1 ×ˢ Icc (-1) 1)
      (fun _ ↦ Ico 0 1 ×ˢ Icc (-1) 1)) q.1}
  tame : ∃ (D : Fin nV → (ℝ × ℝ) × ℝ → X) (B : Fin nE → (ℝ × ℝ) × ℝ → X)
    (R : Fin nC → (ℝ × ℝ) × ℝ → X), (∀ v, ContinuousOn (D v) (closedBall 0 1 ×ˢ Icc (-1) 1)) ∧
    (∀ i, ContinuousOn (B i) ((Icc 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1)) ∧ (∀ j, Continuous (R j)) ∧
    (∀ j t s u, R j ((t + 1, s), u) = R j ((t, ((twist j : ℤ) : ℝ) * s), ((twist j : ℤ) : ℝ) * u)) ∧
    (∀ v p, D v (p, 0) = disc v p) ∧ (∀ i p, B i (p, 0) = band i p) ∧
    (∀ j p, R j (p, 0) = ring j p) ∧
    InjOn (fun q : (Fin nV ⊕ Fin nE ⊕ Fin nC) × ((ℝ × ℝ) × ℝ) ↦ Sum.elim D (Sum.elim B R) q.1 q.2)
      {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall 0 1) (Sum.elim (fun _ ↦ Ioo 0 1 ×ˢ Icc (-1) 1)
        (fun _ ↦ Ico 0 1 ×ˢ Icc (-1) 1)) q.1 ×ˢ Icc (-1) 1}

namespace RibbonTrivalentGraph

abbrev Sphere : Type := RibbonTrivalentGraph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def discs (Γ : RibbonTrivalentGraph X) : Set X := ⋃ v, Γ.disc v '' closedBall 0 1

def ribbon (Γ : RibbonTrivalentGraph X) : Set X :=
  Γ.discs ∪ (⋃ i, Γ.band i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∪ ⋃ j, Γ.ring j '' (univ ×ˢ Icc (-1) 1)

def Isotopic (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  ∃ h : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X ↦ h p.1 p.2) ∧
    h 0 = Homeomorph.refl X ∧ h 1 '' Γ.ribbon = Γ'.ribbon ∧ h 1 '' Γ.discs = Γ'.discs

def flat (S : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := S ×ˢ {0}

def stubs : Set (ℝ × ℝ) :=
  (Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ (Icc 0 (1 / 4) ∪ Icc (3 / 4) 1)

def bars : Set (ℝ × ℝ) := Icc (1 / 8) (7 / 8) ×ˢ (Icc (1 / 4) (3 / 8) ∪ Icc (5 / 8) (3 / 4))

def ReplacesIn (e : (ℝ × ℝ) × ℝ → X) (P D P' D' : Set (ℝ × ℝ))
    (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  IsOpenEmbedding e ∧ Γ.ribbon ∩ e '' LocalMove.box = e '' flat P ∧
    Γ.discs ∩ e '' LocalMove.box = e '' flat D ∧ Γ'.ribbon ∩ e '' LocalMove.box = e '' flat P' ∧
    Γ'.discs ∩ e '' LocalMove.box = e '' flat D' ∧
    Γ.ribbon \ e '' LocalMove.box = Γ'.ribbon \ e '' LocalMove.box ∧
    Γ.discs \ e '' LocalMove.box = Γ'.discs \ e '' LocalMove.box

/-- The band sum move on ribbon graphs in a space `X`.  In a chart `e` whose plane `x = 1/2`
separates the ribbon of `Γ`, the two strips of `Γ` in the box are cut and their four ends are
joined in pairs by the two bars.  No vertex is made. -/
def IsBandSumMove (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  ∃ e, Γ.ribbon ⊆ e '' {p | p.1.1 ≠ 1 / 2} ∧
    ReplacesIn e ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc 0 1) ∅ (stubs ∪ bars) ∅ Γ Γ'

/-- The unzip move on ribbon graphs in a space `X`.  In the box of a chart `e` the two bars,
which are vertex discs of `Γ`, the square between them and the four stubs are replaced by two
strips without vertices. -/
def IsUnzipMove (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  ∃ e, ReplacesIn e (stubs ∪ bars ∪ Icc (3 / 8) (5 / 8) ×ˢ Icc (3 / 8) (5 / 8)) bars
    ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc 0 1) ∅ Γ Γ'

/-- The bubbling move on ribbon graphs in a space `X`.  In the box of a chart `e` the middle
part of a strip of `Γ` is replaced by the two bars, which are vertex discs of `Γ'`, and the two
squares between them. -/
def IsBubblingMove (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  ∃ e, ReplacesIn e (Icc (3 / 8) (5 / 8) ×ˢ Icc 0 1) ∅
    (Icc (3 / 8) (5 / 8) ×ˢ (Icc 0 (1 / 4) ∪ Icc (3 / 4) 1) ∪ bars ∪
      (Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8) (5 / 8)) bars Γ Γ'

/-- The unknot move on ribbon graphs in a space `X`.  The ribbon of `Γ` is empty, and in the
box of a chart `e` the ribbon of `Γ'` is a flat square annulus without vertices. -/
def IsUnknotMove (Γ Γ' : RibbonTrivalentGraph X) : Prop :=
  Γ.ribbon = ∅ ∧ ∃ e, ReplacesIn e ∅ ∅
    (Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \ Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)) ∅ Γ Γ'

end RibbonTrivalentGraph

namespace Kuperberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Λ : Type*}
  {τ : Λ → Λ} {Ω : Type*}

variable (I M τ) in
structure Web (σ : Ω → Multiset Λ) (B : Set M) extends LabeledManifoldGraph I M Λ τ where
  extVertices_eq : toManifoldGraph.extVertices = B
  gen : ↥(V \ I.boundary M) → Ω
  gen_type : ∀ v, ∃ e : Fin 3 ≃ {p : Fin nE × Bool // edge p.1 (if p.2 then 1 else 0) = v.1},
    σ (gen v) = ↑(List.ofFn fun k ↦ label (.inl (e k).1.1) (e k).1.2)

end Kuperberg
