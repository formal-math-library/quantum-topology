import Canon.Topology.Knot.Clasper.Basic


noncomputable section

open Set unitInterval
open scoped ContDiff
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def handlebodyModel (g : ℕ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ g + 1 ∧ (∀ k : Fin g, 1 / 4 ≤ ‖p.1 - ((2 * k + 1 - g : ℝ) : ℂ)‖) ∧ |p.2| ≤ 1}

variable (𝓜 M) in
/-- A disjoint union of finitely many handlebodies in the interior of the three-manifold `M`, each
the image of a model under an embedding.

See more: habiro-claspers p.12
Convention: the union may be empty, and the embeddings are topological. -/
structure HandlebodyUnion where
  ι : Type
  [fintype : Fintype ι]
  genus : ι → ℕ
  toFun : ∀ i, C(handlebodyModel (genus i), M)
  injective : Function.Injective fun x : Σ i, handlebodyModel (genus i) => toFun x.1 x.2
  mem_interior : ∀ i x, toFun i x ∈ 𝓜.interior M

def HandlebodyUnion.carrier (V : HandlebodyUnion 𝓜 M) : Set M := ⋃ i, range (V.toFun i)

/-- The set `V` is a *regular neighbourhood* of `S`: it is compact, contains `S` in its interior,
and outside of `S` it is a collar of its frontier, whose lines end on `S`.

See more: habiro-claspers p.12
Convention: the end of a collar line depends continuously on its beginning, so `V` is `S` with the
mapping cylinder of a map from the frontier to `S`; in a three-manifold only tame complexes have
such a neighbourhood. -/
def IsRegularNbhd {X : Type*} [TopologicalSpace X] (V S : Set X) : Prop :=
  IsCompact V ∧ S ⊆ interior V ∧ ∃ h : frontier V × Ico (0 : ℝ) 1 ≃ₜ ↥(V \ S),
    ∀ x, (h (x, ⟨0, left_mem_Ico.2 one_pos⟩) : X) = x ∧
      ∃ y ∈ S, Filter.Tendsto (fun p => (h p : X)) (nhds x ×ˢ Filter.comap (↑) (nhds (1 : ℝ)))
        (nhds y)

namespace Clasper

variable {P : LinkPattern 𝓜 M} {γ γ' : P.Link} [IsManifold 𝓜 ∞ M] (G : Clasper γ)
    [FiniteDimensional ℝ E] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
        (o : ManifoldOrientation 𝓜 M)

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def IsSimpleDiskLeaf (c : G.Constituent) : Prop :=
  G.kind c = .diskLeaf ∧ ∃ p, range (G.piece c) ∩ range γ.toFun = {p}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def IsTrivialDiskLeaf (c : G.Constituent) : Prop :=
  G.kind c = .diskLeaf ∧ Disjoint (range (G.piece c)) (range γ.toFun)

/-- The clasper `G` is *tame* in the union `V` of handlebodies: it lies in the interior of `V`, and
surgery on it gives back `V`, by a homeomorphism that fixes the boundary of `V`.

See more: habiro-claspers p.12
Convention: the homeomorphism is written on all of `M`, as the identity outside the interior of `V`,
so it preserves the orientations. -/
structure TameIn (V : HandlebodyUnion 𝓜 M) where
  repl : G.BasicReplacement o
  nbhd_subset : repl.nbhd ⊆ interior V.carrier
  link_mem : ∀ x, γ.toFun x ∈ repl.link.tubeExterior
  homeo : M ≃ₜ repl.Surgery
  homeo_eq : ∀ x ∉ interior V.carrier,
    ∃ h : x ∈ repl.link.tubeExterior, homeo x = Quot.mk _ (.inl ⟨x, h⟩)

variable {G o} in
/-- The outcome of surgery on a clasper that is tame in `V`: the link seen in the surgered manifold,
carried back to `M`.

See more: habiro-claspers p.12 -/
def TameIn.result {V : HandlebodyUnion 𝓜 M} (T : G.TameIn o V) : C(P.Source, M) :=
  (⟨T.homeo.symm, T.homeo.symm.continuous⟩ : C(_, M)).comp
    ⟨fun x => Quot.mk _ (.inl ⟨γ.toFun x, T.link_mem x⟩),
      continuous_quot_mk.comp (continuous_inl.comp (γ.toFun.continuous.subtype_mk _))⟩

def IsTame : Prop :=
  ∃ V : HandlebodyUnion 𝓜 M, IsRegularNbhd V.carrier G.surface ∧ Nonempty (G.TameIn o V)

def SurgeryEquiv (G' : Clasper γ') : Prop :=
  ∃ (V V' : HandlebodyUnion 𝓜 M) (T : G.TameIn o V) (T' : G'.TameIn o V'),
    IsRegularNbhd V.carrier G.surface ∧ IsRegularNbhd V'.carrier G'.surface ∧
    ∃ φ : C(M, M), (ContinuousMap.id M).HomotopicWith φ
      (fun f => (∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧ ∀ x ∈ 𝓜.boundary M, f x = x) ∧
      φ.comp T.result = T'.result

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
/-- The part of the surface of the clasper `G` formed by its constituents of one of the four kinds
leaf, disk-leaf, node and box: the union of the images of the constituents of the kind `k`.  The
four parts are disjoint, and with the edges they make up the surface.

See more: habiro-claspers p.10 -/
def kindSet (k : ConstituentKind) : Set M := ⋃ (c) (_ : G.kind c = k), range (G.piece c)

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
/-- The part of the surface of the clasper `G` formed by its edges: the union of the images of the
bands.

See more: habiro-claspers p.10 -/
def edgeSet : Set M := ⋃ e, range (G.band e).toFun

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
/-- The output ends of the boxes of the clasper `G`: for every box the distinguished one of its
three incident ends, the arc in which its output edge meets it.  Empty when there is no box.

See more: habiro-claspers p.11 -/
def outputSet : Set M :=
  ⋃ c, range fun t : I => (G.band (G.output c).1).toFun (if (G.output c).2 then 1 else 0, t)

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def AgreeOutside (U : Set M) (G' : Clasper γ') : Prop :=
  (∀ x, γ.toFun x ∉ U → γ'.toFun x = γ.toFun x) ∧
    (∀ x, γ'.toFun x ∉ U → γ.toFun x = γ'.toFun x) ∧ G.edgeSet \ U = G'.edgeSet \ U ∧
    G.outputSet \ U = G'.outputSet \ U ∧ ∀ k, G.kindSet k \ U = G'.kindSet k \ U

def FigureEquiv (U : Set M) (G' : Clasper γ') : Prop :=
  G.AgreeOutside U G' ∧ G.SurgeryEquiv o G'

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
/-- A picture of a part of a link and of a clasper in the standard cube: the points of the link, of
the edges, of the output ends of the boxes and of the constituents of each kind.

See more: habiro-claspers p.14
See more: habiro-claspers p.15 -/
structure MovePicture where
  strands : Set SkeinCube
  edges : Set SkeinCube
  outputs : Set SkeinCube
  constituents : ConstituentKind → Set SkeinCube

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def Shows (A : MovePicture) (β : C(SkeinCube, M)) : Prop :=
  β ⁻¹' range γ.toFun = A.strands ∧ β ⁻¹' G.edgeSet = A.edges ∧
    β ⁻¹' G.outputSet = A.outputs ∧ ∀ k, β ⁻¹' G.kindSet k = A.constituents k

def IsLocalMove (A : MovePicture × MovePicture) (β : C(SkeinCube, M)) (G' : Clasper γ') :
    Prop :=
  β ∈ SkeinCube.orientedCharts o ∧ Function.Injective β ∧ G.AgreeOutside (range β) G'
      ∧ G.Shows A.1 β ∧
    G'.Shows A.2 β

/-- Two claspers with their links are related by one of Habiro's moves, in one of the two
directions: they show the two pictures of a move in a ball and agree outside of it.

See more: habiro-claspers p.14
See more: habiro-claspers p.15
Convention: the twelve moves are given by figures, so their pairs of pictures are a parameter. -/
def RelatedByMoves (moves : Fin 12 → Set (MovePicture × MovePicture)) (G' : Clasper γ') :
    Prop :=
  ∃ k, ∃ A ∈ moves k, ∃ β, G.IsLocalMove o A β G' ∨ G'.IsLocalMove o A β G

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
structure MovePicture.LeafFilling (A : MovePicture) where
  ι : Type
  disc : ι → C(Metric.closedBall (0 : ℂ) 1, SkeinCube)
  injective : Function.Injective fun x : Σ _ : ι, Metric.closedBall (0 : ℂ) 1 => disc x.1 x.2
  collar_subset : ∀ i, disc i '' {z | 1 / 2 ≤ ‖(z : ℂ)‖} ⊆ A.constituents .leaf
  isOpen_collar : ∀ i, IsOpen (((↑) : A.constituents .leaf → SkeinCube) ⁻¹'
    (disc i '' {z | 1 / 2 ≤ ‖(z : ℂ)‖}))
  inner_disjoint : ∀ i, Disjoint (disc i '' {z | ‖(z : ℂ)‖ < 1 / 2})
    (A.edges ∪ A.outputs ∪ ⋃ k, A.constituents k)

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def MovePicture.fillLeaves (A : MovePicture) (F : A.LeafFilling) : MovePicture where
  strands := A.strands
  edges := A.edges
  outputs := A.outputs
  constituents
    | .leaf => A.constituents .leaf \ ⋃ i, range (F.disc i)
    | .diskLeaf => A.constituents .diskLeaf ∪ ⋃ i, range (F.disc i)
    | k => A.constituents k

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
structure MovePicture.DiskLeafCollar (A : MovePicture) where
  ι : Type
  disc : ι → C(Metric.closedBall (0 : ℂ) 1, SkeinCube)
  injective : Function.Injective fun x : Σ _ : ι, Metric.closedBall (0 : ℂ) 1 => disc x.1 x.2
  range_subset : ∀ i, range (disc i) ⊆ A.constituents .diskLeaf
  isOpen_range : ∀ i, IsOpen (((↑) : A.constituents .diskLeaf → SkeinCube) ⁻¹' range (disc i))
  strands_inter : ∀ i, A.strands ∩ range (disc i) ⊆ disc i '' {z | ‖(z : ℂ)‖ < 1 / 2}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def MovePicture.collarDiskLeaves (A : MovePicture) (C : A.DiskLeafCollar) : MovePicture where
  strands := A.strands
  edges := A.edges
  outputs := A.outputs
  constituents
    | .leaf => A.constituents .leaf ∪ ⋃ i, C.disc i '' {z | 1 / 2 ≤ ‖(z : ℂ)‖}
    | .diskLeaf => A.constituents .diskLeaf \ ⋃ i, range (C.disc i)
    | k => A.constituents k

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def MovePicture.diskLeafReadings (A : MovePicture) : Set MovePicture :=
  {B | ∃ (C : A.DiskLeafCollar) (F : (A.collarDiskLeaves C).LeafFilling),
    B = (A.collarDiskLeaves C).fillLeaves F}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def diskLeafMoves (moves : Fin 12 → Set (MovePicture × MovePicture)) (k : Fin 12) :
    Set (MovePicture × MovePicture) :=
  {B | ∃ A ∈ moves k, B.1 ∈ A.1.diskLeafReadings ∧ B.2 ∈ A.2.diskLeafReadings}

def RelatedByDiskLeafMoves (moves : Fin 12 → Set (MovePicture × MovePicture)) (G' : Clasper γ') :
    Prop :=
  G.RelatedByMoves o (diskLeafMoves moves) G'

end Clasper
