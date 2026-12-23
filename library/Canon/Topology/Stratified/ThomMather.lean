import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.LocallyFinite

open Set
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace ThomMather

/-- The map collapsing the added point and `Y × {0}` to `none`, the relation of the open cone.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def OpenCone.collapse (Y : Type u) : Unit ⊕ Y × Ico (0 : ℝ) 1 → Option (Y × Ico (0 : ℝ) 1) :=
  Sum.elim (fun _ => none) fun p => if (p.2 : ℝ) = 0 then none else some p

/-- The open cone `c_0(Y) = Y × [0, 1) / Y × {0}` with the quotient topology, built from
`pt ⊔ Y × [0, 1)` so that the cone point `*` exists also for `Y = ∅`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def OpenCone (Y : Type u) : Type u := Quotient (Setoid.ker (OpenCone.collapse Y))

/-- The quotient topology on the open cone.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
instance (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (OpenCone Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (OpenCone.collapse Y))))

namespace OpenCone

variable {Y : Type u}

/-- The cone point `*`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def apex : OpenCone Y := Quotient.mk _ (Sum.inl ())

/-- The class `[(y, t)]` of a point of `Y × [0, 1)`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def mk (y : Y) (t : Ico (0 : ℝ) 1) : OpenCone Y := Quotient.mk _ (Sum.inr (y, t))

/-- The decomposition of `c_0(Y)` induced by `s : Y → κ`: the cone point is the stratum `none`,
and `S_β × (0, 1)` is the stratum `some β`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-con-open-cone-on-a-space. -/
def strat {κ : Type v} (s : Y → κ) : OpenCone Y → Option κ :=
  Quotient.lift (fun a => (collapse Y a).map fun p => s p.1) fun _ _ h => congrArg _ h

end OpenCone

/-- The open unit ball `B^n` of `ℝ^n`, as an open subset (so a smooth manifold).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 2.2, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def unitBall (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The open interval `(0, 1)`, the cone parameter off the cone point, as an open subset of `ℝ`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def unitIoo : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

end ThomMather

open ThomMather

/-- A manifold decomposition `Y = ⊔_α S_α`: `strat` sends a point to its stratum
`S_α = strat⁻¹{α}`; strata are nonempty, locally finite, locally closed, satisfy the axiom of the
frontier (each closure is a union of strata) and are smooth manifolds of dimension `dim α`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
structure ManifoldDecomposition (Y : Type u) [TopologicalSpace Y] (ι : Type v) where
  /-- The stratum containing a point. -/
  strat : Y → ι
  surjective_strat : Function.Surjective strat
  locallyFinite : LocallyFinite fun α => strat ⁻¹' {α}
  isLocallyClosed : ∀ α, IsLocallyClosed (strat ⁻¹' {α})
  frontier_axiom : ∀ α, ∃ T : Set ι, closure (strat ⁻¹' {α}) = strat ⁻¹' T
  /-- The dimension of a stratum. -/
  dim : ι → ℕ
  /-- The charts of a stratum. -/
  chartedSpace : ∀ α, ChartedSpace (EuclideanSpace ℝ (Fin (dim α))) (strat ⁻¹' {α})
  isManifold : ∀ α, letI := chartedSpace α; IsManifold (𝓡 (dim α)) ∞ (strat ⁻¹' {α})

namespace ManifoldDecomposition

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v}

/-- A homeomorphism `e : W ≃ₜ B × c_0(L)` from `W ⊆ Y` is a cone trivialisation along `S_α` if
it carries `W ∩ S_α` onto `B × {*}` and the strata `B × S_β × (0, 1)` of the model onto the traces
on `W` of strata of `Y`, distinct model strata onto distinct strata (stratum-preserving: `σ` is
injective).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 2.2, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def IsConeTrivialization (D : ManifoldDecomposition Y ι) (α : ι) {W : Set Y} {B : Type*}
    {L : Type u} [TopologicalSpace B] [TopologicalSpace L] {κ : Type v}
    (DL : ManifoldDecomposition L κ) (e : W ≃ₜ B × OpenCone L) : Prop :=
  (∀ w : W, D.strat w = α ↔ (e w).2 = OpenCone.apex) ∧
    ∃ σ : Option κ → ι, Function.Injective σ ∧
      ∀ w : W, D.strat w = σ (OpenCone.strat DL.strat (e w).2)

/-- `V` is a distinguished neighbourhood of `x ∈ S_α` with link `(L, DL)`: `V` is open and there
is a stratum-preserving homeomorphism `e : V ≅ B^s × c_0(L)`, `s = dim S_α`, `B^s` the open unit
ball, taking `x` to `(0, *)` and `V ∩ S_α` to `B^s × {*}`, which is smooth on each stratum: `e⁻¹`
restricted to `B^s × {*}` and to each `B^s × S_β × (0, 1)` is a `C^∞` map `f` into a stratum of
`Y`, with a `C^∞` inverse `g` on the trace of `V` (a diffeomorphism onto that trace).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 2.2, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def IsDistinguishedNbhd (D : ManifoldDecomposition Y ι) {L : Type u} [TopologicalSpace L]
    {κ : Type v} (DL : ManifoldDecomposition L κ) (x : Y) (V : Set Y) : Prop :=
  IsOpen V ∧ ∃ (hx : x ∈ V) (e : V ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (D.dim (D.strat x)))) 1 × OpenCone L),
    e ⟨x, hx⟩ = (⟨0, Metric.mem_ball_self one_pos⟩, OpenCone.apex) ∧
      D.IsConeTrivialization (D.strat x) DL e ∧
      (letI := D.chartedSpace (D.strat x)
        ∃ (f : unitBall (D.dim (D.strat x)) → D.strat ⁻¹' {D.strat x})
          (g : D.strat ⁻¹' {D.strat x} → unitBall (D.dim (D.strat x))),
          (∀ b, (f b : Y) = e.symm (⟨b, b.2⟩, OpenCone.apex)) ∧
          (∀ p : D.strat ⁻¹' {D.strat x}, (p : Y) ∈ V → f (g p) = p) ∧
          ContMDiff (𝓡 (D.dim (D.strat x))) (𝓡 (D.dim (D.strat x))) ∞ f ∧
          ContMDiffOn (𝓡 (D.dim (D.strat x))) (𝓡 (D.dim (D.strat x))) ∞ g {p | (p : Y) ∈ V}) ∧
      ∀ β, ∃ γ, letI := DL.chartedSpace β; letI := D.chartedSpace γ
        ∃ (f : unitBall (D.dim (D.strat x)) × DL.strat ⁻¹' {β} × unitIoo → D.strat ⁻¹' {γ})
          (g : D.strat ⁻¹' {γ} → unitBall (D.dim (D.strat x)) × DL.strat ⁻¹' {β} × unitIoo),
          (∀ p, (f p : Y) =
            e.symm (⟨p.1, p.1.2⟩, OpenCone.mk p.2.1 ⟨p.2.2, Ioo_subset_Ico_self p.2.2.2⟩)) ∧
          (∀ q : D.strat ⁻¹' {γ}, (q : Y) ∈ V → f (g q) = q) ∧
          ContMDiff ((𝓡 (D.dim (D.strat x))).prod ((𝓡 (DL.dim β)).prod 𝓘(ℝ, ℝ)))
            (𝓡 (D.dim γ)) ∞ f ∧
          ContMDiffOn (𝓡 (D.dim γ)) ((𝓡 (D.dim (D.strat x))).prod ((𝓡 (DL.dim β)).prod 𝓘(ℝ, ℝ)))
            ∞ g {q | (q : Y) ∈ V}

/-- Every stratum `S_α` has a link: a compact Hausdorff space `L` with a manifold decomposition
satisfying `P`, such that every point of `S_α` has a distinguished neighbourhood with link `L`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 2.2, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def HasLinks (P : ∀ {L : Type u} [TopologicalSpace L] {κ : Type v},
    ManifoldDecomposition L κ → Prop) (D : ManifoldDecomposition Y ι) : Prop :=
  ∀ α, ∃ (L : Type u) (_ : TopologicalSpace L) (_ : CompactSpace L) (_ : T2Space L)
    (κ : Type v) (DL : ManifoldDecomposition L κ),
      P DL ∧ ∀ x, D.strat x = α → ∃ V, D.IsDistinguishedNbhd DL x V

/-- Stratified sets, inductively on the dimension: a stratified set of dimension `< 0` is empty;
one of dimension `< k + 1` has strata of dimension `≤ k` whose links are stratified sets of
dimension `< k`. A smooth manifold with a single stratum is the base case (its link is `∅`).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-def-stratified-sets-defined-inductively. -/
def IsStratifiedDimLT {X : Type u} [TopologicalSpace X] {κ : Type v}
    (D : ManifoldDecomposition X κ) : ℕ → Prop
  | 0 => IsEmpty X
  | k + 1 => (∀ α, D.dim α ≤ k) ∧ D.HasLinks fun DL => DL.IsStratifiedDimLT k

/-- A Thom–Mather stratification (Definition 2.2): a manifold decomposition each of whose strata
has a compact stratified link and distinguished neighbourhoods `V_x ≅ B^s × c_0(L_α)`.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 2.2, p. 558.
Catalogue: nt-def-stratification-thom-mather-style. -/
def IsThomMather (D : ManifoldDecomposition Y ι) : Prop :=
  D.HasLinks fun DL => ∃ k, DL.IsStratifiedDimLT k

/-- A regular stratification: along each stratum `S_α` one compact stratified link `L_α` serves
both for the distinguished neighbourhoods `V_x ≅ B^s × c_0(L_α)` of the points of `S_α` (so the
stratification is Thom–Mather) and as the fibre of a bundle: an open `T ⊇ S_α` with a continuous
retraction `π : T → S_α` and, over opens `S_α ∩ O` around each point, stratum-preserving
trivialisations `T ∩ π⁻¹(O) ≅ (S_α ∩ O) × c_0(L_α)` over `π`. The bundle trivialisations are
homeomorphisms (`C^0`), since the source leaves their regularity unstated.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §2.6, prose, p. 558.
Catalogue: nt-def-regular-stratification. -/
def IsRegular (D : ManifoldDecomposition Y ι) : Prop :=
  ∀ α, ∃ (L : Type u) (_ : TopologicalSpace L) (_ : CompactSpace L) (_ : T2Space L) (κ : Type v)
    (DL : ManifoldDecomposition L κ), (∃ k, DL.IsStratifiedDimLT k) ∧
    (∀ x, D.strat x = α → ∃ V, D.IsDistinguishedNbhd DL x V) ∧
    ∃ (T : Set Y) (π : Y → Y), IsOpen T ∧ D.strat ⁻¹' {α} ⊆ T ∧ ContinuousOn π T ∧
      MapsTo π T (D.strat ⁻¹' {α}) ∧ (∀ y, D.strat y = α → π y = y) ∧
      ∀ x, D.strat x = α → ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧
        ∃ e : (T ∩ π ⁻¹' O : Set Y) ≃ₜ (D.strat ⁻¹' {α} ∩ O : Set Y) × OpenCone L,
          (∀ w, ((e w).1 : Y) = π w) ∧ D.IsConeTrivialization α DL e

end ManifoldDecomposition
