import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.GroupTheory.CoprodI
import Canon.Skein.Stated.MarkedSurface
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Algebra.Group.Commutator
import Mathlib.CategoryTheory.Groupoid.Subgroupoid


noncomputable section

open Set unitInterval CategoryTheory Topology FundamentalGroupoid commutatorElement

local notation "D²" => Metric.closedBall (0 : ℂ) 1
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

structure StandardSurfacePresentation (g : ℕ) (G : Type*) [Group G] where
  gen : Fin g ⊕ Fin g → G
  surjective : Function.Surjective (FreeGroup.lift gen)
  ker_eq : (FreeGroup.lift gen).ker = Subgroup.normalClosure {(List.ofFn fun i : Fin g =>
    ⁅(FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (.inr i)⁆).prod}

def combSurface (g : ℕ) : Set ℂ :=
  D² \ ⋃ k : Fin g, Metric.ball ((2 * ((k : ℕ) + 1 : ℝ) / (g + 1) - 1 : ℝ) : ℂ) (1 / (2 * (g + 1)))

variable {S : Type*} [TopologicalSpace S]

structure GeometricSymplecticBasis (S : Type*) [TopologicalSpace S] (g : ℕ) where
  (a b : Fin g → Circle × I → S)
  isEmbedding : ∀ i, IsEmbedding (a i) ∧ IsEmbedding (b i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (a i)) (range (a j)) ∧
    Disjoint (range (b i)) (range (b j))
  disjoint_a_b : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (b j))
  inter_eq_disc : ∀ i, ∃ e : D² → S, IsEmbedding e ∧ range e = range (a i) ∩ range (b i)
  geometricIntersection_core : ∀ i,
    geometricIntersection (range fun z => a i (z, ½)) (range fun z => b i (z, ½)) = 1

def GeometricSymplecticBasis.IsCompatible {g : ℕ} (B : GeometricSymplecticBasis S g) {H : Type*}
    [TopologicalSpace H] (ι : S → H) : Prop :=
  ∀ i, ∃ d : D² → H, IsEmbedding d ∧
    ∀ (p : Circle × I) (z : D²), (z : ℂ) = ((1 + p.2 : ℝ) / 2 : ℂ) * p.1 → d z = ι (B.b i p)

def combAngle (g : ℕ) (k : Fin g ⊕ Fin g) (t : Fin 2) (s : I) : ℝ :=
  ((Sum.elim (fun i : Fin g => 4 * (i : ℕ)) (fun i : Fin g => 4 * (i : ℕ) + 1) k +
    2 * (t : ℕ) : ℕ) + (if t = 0 then (s : ℝ) else 1 - s) / 2) / (4 * g)

structure HandleCombPresentation (S : Type*) [TopologicalSpace S] [T2Space S] (g : ℕ) where
  disc : D² → S
  band : Fin g ⊕ Fin g → I × I → S
  isEmbedding : IsEmbedding disc ∧ ∀ k, IsEmbedding (band k)
  union_eq : range disc ∪ ⋃ k, range (band k) = univ
  pairwise_disjoint : Pairwise fun k l => Disjoint (range (band k)) (range (band l))
  mem_range_disc : ∀ k p, band k p ∈ range disc ↔ p.2 = 0 ∨ p.2 = 1
  attach : ∀ k t s (z : D²), (z : ℂ) = Circle.exp (2 * Real.pi * combAngle g k t s) →
    band k (s, ![0, 1] t) = disc z

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
namespace FundamentalGroupoid

def arrowOfPath {x y : X} (p : Path x y) : Σ c d : FundamentalGroupoid X, c ⟶ d :=
  ⟨⟨x⟩, ⟨y⟩, fromPath (Path.Homotopic.Quotient.mk p)⟩

def Generates (V : Set X) (G : Set (Σ c d : FundamentalGroupoid X, c ⟶ d)) : Prop :=
  (∀ f ∈ G, f.1.as ∈ V ∧ f.2.1.as ∈ V) ∧ Subgroupoid.full {c | c.as ∈ V} ≤
    Subgroupoid.generated (fun c d => {f | ⟨c, d, f⟩ ∈ G}) ⊔ Subgroupoid.discrete

end FundamentalGroupoid


section Korinman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

abbrev PuncturedSurface.Carrier (P : PuncturedSurface 𝓜 F) : Type _ :=
  {x : F // x ∉ P.punctures}

def PuncturedSurface.IsPeripheral (P : PuncturedSurface 𝓜 F) (p : F) {x : P.Carrier}
    (γ : Path x x) : Prop :=
  ∃ e : D² → F, IsEmbedding e ∧ range e ∩ (P.punctures : Set F) = {p} ∧
    ∀ (t : I) (z : D²), (z : ℂ) = Circle.exp (2 * Real.pi * t) → e z = γ t

def PuncturedSurface.IsCornerArc (P : PuncturedSurface 𝓜 F) (q : F) {x y : P.Carrier}
    (α : Path x y) : Prop :=
  ∃ h : I × I → F, Continuous h ∧ InjOn h (Ioo 0 1 ×ˢ univ) ∧ h (½, 0) = q ∧
    range h ∩ (P.punctures : Set F) = {q} ∧ (∀ s, h (s, 0) ∈ 𝓜.boundary F) ∧
    (∀ s, h (s, 1) = (α s : F)) ∧ ∀ t, h (0, t) = x ∧ h (1, t) = y

structure StandardGroupoidGenerators (P : PuncturedSurface 𝓜 F) {n : ℕ}
    (v : Fin (n + 1) → P.Carrier) {Y : Type*} [TopologicalSpace Y] [T2Space Y] (ι : C(F, Y))
    (g r : ℕ) where
  v_mem_boundary : ∀ i, (v i : F) ∈ 𝓜.boundary F
  existsUnique_mem_arc : ∀ x ∈ 𝓜.boundary F, x ∉ P.punctures →
    ∃! i, (v i : F) ∈ connectedComponentIn (𝓜.boundary F \ P.punctures) x
  connecting : Fin r → Σ k : Fin (n + 1), Path (v 0) (v k)
  connecting_notMem : ∀ j,
    (v (connecting j).1 : F) ∉ connectedComponentIn (𝓜.boundary F) (v 0)
  existsUnique_connecting : ∀ x ∈ 𝓜.boundary F, x ∉ connectedComponentIn (𝓜.boundary F) (v 0) →
    ∃! j, (v (connecting j).1 : F) ∈ connectedComponentIn (𝓜.boundary F) x
  cap : Fin r → D² → Y
  isEmbedding : IsEmbedding ι ∧ ∀ j, IsEmbedding (cap j)
  pairwise_disjoint : Pairwise fun j k => Disjoint (range (cap j)) (range (cap k))
  union_eq : range ι ∪ ⋃ j, range (cap j) = univ
  inter_eq : ∀ j, range (cap j) ∩ range ι = cap j '' {z | ‖(z : ℂ)‖ = 1} ∧
    cap j '' {z | ‖(z : ℂ)‖ = 1} = ι '' connectedComponentIn (𝓜.boundary F) (v (connecting j).1)
  (longitude meridian : Fin g → Path (v 0) (v 0))
  bijective_lift : Function.Bijective (FreeGroup.lift (Sum.elim
    (fun i => FundamentalGroup.Concat.mk
      ((longitude i).map (ι.continuous.comp continuous_subtype_val)))
    (fun i => FundamentalGroup.Concat.mk
      ((meridian i).map (ι.continuous.comp continuous_subtype_val)))))
  peripheral : {p // p ∈ P.punctures ∧ p ∉ 𝓜.boundary F} → Path (v 0) (v 0)
  isPeripheral : ∀ p, P.IsPeripheral p.1 (peripheral p)
  corner : {q // q ∈ P.punctures ∧ q ∈ 𝓜.boundary F} → Σ i j : Fin (n + 1), Path (v i) (v j)
  isCornerArc : ∀ q, P.IsCornerArc q.1 (corner q).2.2
  closure_eq_top : Subgroup.closure (range (fun i => FundamentalGroup.Concat.mk (longitude i)) ∪
      range (fun i => FundamentalGroup.Concat.mk (meridian i)) ∪
      range (fun p => FundamentalGroup.Concat.mk (peripheral p)) ∪
      {f | FundamentalGroup.toArrow f.unop ∈ (Subgroupoid.generated fun c d =>
        {f | ⟨c, d, f⟩ ∈ range (fun q => arrowOfPath (corner q).2.2) ∪
          range (fun j => arrowOfPath (connecting j).2)}).arrows ⟨v 0⟩ ⟨v 0⟩}) = ⊤

def StandardGroupoidGenerators.toSet {P : PuncturedSurface 𝓜 F} {n : ℕ}
    {v : Fin (n + 1) → P.Carrier} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : C(F, Y)}
    {g r : ℕ} (G : StandardGroupoidGenerators P v ι g r) :
    Set (Σ c d : FundamentalGroupoid P.Carrier, c ⟶ d) :=
  range (fun i => arrowOfPath (G.longitude i)) ∪ range (fun i => arrowOfPath (G.meridian i)) ∪
    range (fun p => arrowOfPath (G.peripheral p)) ∪
    range (fun q => arrowOfPath (G.corner q).2.2) ∪ range (fun j => arrowOfPath (G.connecting j).2)

end Korinman
