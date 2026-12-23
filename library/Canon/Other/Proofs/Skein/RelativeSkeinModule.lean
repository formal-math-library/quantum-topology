import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Relative Kauffman bracket skein modules

Fix a region `M` of a smooth manifold `W` and finitely many framed points on the boundary of the
region. A relative framed link consists of framed loops in the interior of the region and of
framed arcs whose ends are the given framed points. The relative skein module is the free module
on their isotopy classes, isotopy fixing the ends, modulo the two Kauffman bracket relations in
balls inside the region.

Regions with corners, such as a surface with boundary times a closed interval, are allowed, so
that no smoothing of corners is needed.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

variable (I) in
/-- The interior of a region of a manifold: the points in its topological interior that are no
boundary points of the manifold. -/
def regionInterior (M : Set W) : Set W := interior M ∩ I.interior W

variable (I) in
/-- The boundary of a region of a manifold: the points of the region outside its interior. -/
def regionBoundary (M : Set W) : Set W := M \ regionInterior I M

theorem regionInterior_mono {M M' : Set W} (h : M ⊆ M') :
    regionInterior I M ⊆ regionInterior I M' :=
  inter_subset_inter_left _ (interior_mono h)

/-- The velocity of an arc parametrised by the unit interval, taken within that interval. -/
def intervalVelocity (I : ModelWithCorners ℝ E H) (γ : ℝ → W) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t (1 : ℝ)

variable [IsManifold I ∞ W]

variable (I) in
/-- A framed point in the boundary of a region: a point there with a non-zero vector along it,
namely the velocity of a smooth curve in the boundary, which spans an interval in the boundary.


-/
def IsBoundaryFramedPoint (M : Set W) (x : TangentBundle I W) : Prop :=
  x.2 ≠ 0 ∧ ∃ γ : ℝ → W, ContMDiff 𝓘(ℝ) I ∞ γ ∧ (∀ t, γ t ∈ regionBoundary I M) ∧
    γ 0 = x.proj ∧ (curveVelocity I γ 0 : E) = x.2

/-- The conditions on the loops and arcs of a relative framed link in the region `M` with ends at
the framed points `x`. Arcs are considered on `[0,1]` only. The loops form a framed link in the
interior; the arcs are disjoint embedded arcs, disjoint from the loops, in the interior except at
their ends; the framing is nowhere tangent; the ends of the arcs are the given framed points,
each once.


-/
structure IsRelativeLinkBand (M : Set W) {k : ℕ} (x : Fin k → TangentBundle I W) {n m : ℕ}
    (loop : Fin n → ℝ → TangentBundle I W) (arc : Fin m → ℝ → TangentBundle I W) : Prop where
  loops : IsFramedLinkBand loop
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (arc i) (Icc 0 1)
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j ∧ s = t
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc j t).proj
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ (M := E) ![intervalVelocity I (fun u => (arc i u).proj) t, (arc i t).2]
  loop_mem : ∀ i t, (loop i t).proj ∈ regionInterior I M
  arc_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (arc i t).proj ∈ regionInterior I M
  ends : ∃ σ : Fin m ⊕ Fin m ≃ Fin k,
    ∀ i, arc i 0 = x (σ (.inl i)) ∧ arc i 1 = x (σ (.inr i))

/-- A relative framed link in the region `M` with ends the framed points `x`: finitely many
framed loops in the interior and framed arcs, embedded with all but their ends in the interior,
whose ends are exactly those points with their vectors. If `x` consists of framed points in the
boundary of the region, as in the sources, the arcs are properly embedded.


-/
structure RelativeLink (M : Set W) {k : ℕ} (x : Fin k → TangentBundle I W) where
  /-- The number of loops. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The loops, each a point with its framing vector. -/
  loop : Fin numLoops → ℝ → TangentBundle I W
  /-- The arcs, each a point with its framing vector. -/
  arc : Fin numArcs → ℝ → TangentBundle I W
  isRelativeLinkBand : IsRelativeLinkBand M x loop arc

namespace RelativeLink

variable {M M' : Set W} {k : ℕ} {x : Fin k → TangentBundle I W}

/-- The set of framed points of a relative link. -/
def support (L : RelativeLink M x) : Set (TangentBundle I W) :=
  (⋃ i, range (L.loop i)) ∪ ⋃ i, L.arc i '' Icc 0 1

/-- One step of isotopy: a smooth family of relative links, with the given framed ends at every
stage, so that the ends stay fixed, begins at the first link and ends at the second, up to
numbering and direction of components. -/
def IsotopyStep (L L' : RelativeLink M x) : Prop :=
  ∃ (e : Fin L.numLoops ≃ Fin L'.numLoops) (r : Fin L.numLoops → Bool)
    (e' : Fin L.numArcs ≃ Fin L'.numArcs) (r' : Fin L.numArcs → Bool)
    (Φ : Fin L.numLoops → ℝ × ℝ → TangentBundle I W)
    (Ψ : Fin L.numArcs → ℝ × ℝ → TangentBundle I W),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsRelativeLinkBand M x (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = L.loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = L.arc i t) ∧
    (∀ i t, Φ i (1, t) = L'.loop (e i) (if r i then -t else t)) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = L'.arc (e' i) (if r' i then 1 - t else t)

/-- Isotopy of unoriented relative framed links fixing the boundary.


-/
def IsIsotopic (L L' : RelativeLink M x) : Prop := Relation.EqvGen IsotopyStep L L'

variable (M x) in
/-- Isotopy as a setoid on relative links. -/
def isotopySetoid : Setoid (RelativeLink M x) :=
  ⟨IsIsotopic, Relation.EqvGen.is_equivalence IsotopyStep⟩

/-- A relative link in a region, regarded in a larger region. -/
def inclusion (h : M ⊆ M') (L : RelativeLink M x) : RelativeLink M' x where
  numLoops := L.numLoops
  numArcs := L.numArcs
  loop := L.loop
  arc := L.arc
  isRelativeLinkBand :=
    { L.isRelativeLinkBand with
      loop_mem := fun i t => regionInterior_mono h (L.isRelativeLinkBand.loop_mem i t)
      arc_mem := fun i t ht => regionInterior_mono h (L.isRelativeLinkBand.arc_mem i t ht) }

theorem IsotopyStep.inclusion {L L' : RelativeLink M x} (hL : L.IsotopyStep L') (h : M ⊆ M') :
    (L.inclusion h).IsotopyStep (L'.inclusion h) := by
  obtain ⟨e, r, e', r', Φ, Ψ, h₁, h₂, h₃, h₄⟩ := hL
  exact ⟨e, r, e', r', Φ, Ψ, h₁, h₂,
    fun s => { h₃ s with
      loop_mem := fun i t => regionInterior_mono h ((h₃ s).loop_mem i t)
      arc_mem := fun i t ht => regionInterior_mono h ((h₃ s).arc_mem i t ht) }, h₄⟩

theorem IsIsotopic.inclusion {L L' : RelativeLink M x} (hL : L.IsIsotopic L') (h : M ⊆ M') :
    (L.inclusion h).IsIsotopic (L'.inclusion h) := by
  induction hL with
  | rel _ _ h' => exact .rel _ _ (h'.inclusion h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

end RelativeLink

/-- An isotopy class of relative framed links, framed by vector fields.

-/
abbrev RelativeLinkClass (M : Set W) {k : ℕ} (x : Fin k → TangentBundle I W) : Type _ :=
  Quotient (RelativeLink.isotopySetoid M x)

/-- The isotopy class of a relative framed link. -/
def RelativeLinkClass.mk {M : Set W} {k : ℕ} {x : Fin k → TangentBundle I W}
    (L : RelativeLink M x) : RelativeLinkClass M x :=
  Quotient.mk _ L

/-- The map of isotopy classes induced by an inclusion of regions. -/
def RelativeLinkClass.inclusion {M M' : Set W} {k : ℕ} {x : Fin k → TangentBundle I W}
    (h : M ⊆ M') : RelativeLinkClass M x → RelativeLinkClass M' x :=
  Quotient.map (RelativeLink.inclusion h) fun _ _ hL => RelativeLink.IsIsotopic.inclusion hL h

variable [FiniteDimensional ℝ E]

namespace Skein

variable {M : Set W} {k : ℕ} {x : Fin k → TangentBundle I W}

/-- Outside the image of the cube the relative link is the fixed set `K` of framed points, and
inside it is the given model with vertical framing. -/
def RelativeAgreesWith (φ : EuclideanSpace ℝ (Fin 3) → W) (K : Set (TangentBundle I W))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (L : RelativeLink M x) : Prop :=
  Disjoint (Bundle.TotalSpace.proj '' K) (φ '' modelBox) ∧ L.support = K ∪ localPiece φ S

/-- Three relative links are the same outside a ball inside the region and are a crossing and
its A- and B-smoothings inside it. -/
def IsRelativeKauffmanTriple (o : ManifoldOrientation I W) (L LA LB : RelativeLink M x) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → W) (K : Set (TangentBundle I W)),
    IsPositiveEmbedding o φ ∧ range φ ⊆ regionInterior I M ∧
      RelativeAgreesWith φ K crossingModel L ∧ RelativeAgreesWith φ K smoothingModelA LA ∧
        RelativeAgreesWith φ K smoothingModelB LB

/-- The relative link `L'` is `L` and a trivial circle in a ball inside the region that misses
`L`. -/
def IsRelativeCircleExtension (o : ManifoldOrientation I W) (L L' : RelativeLink M x) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W,
    IsPositiveEmbedding o φ ∧ range φ ⊆ regionInterior I M ∧
      RelativeAgreesWith φ L.support unknotModel L'

/-- The submodule of Kauffman bracket skein relations between relative links, supported in
balls inside the region.


-/
def relativeRelations (o : ManifoldOrientation I W) (M : Set W) (x : Fin k → TangentBundle I W)
    (R : Type*) [CommRing R] (A : Rˣ) : Submodule R (RelativeLinkClass M x →₀ R) :=
  Submodule.span R
    ({y | ∃ L LA LB, IsRelativeKauffmanTriple o L LA LB ∧
        y = Finsupp.single (RelativeLinkClass.mk L) 1
          - Finsupp.single (RelativeLinkClass.mk LA) (A : R)
          - Finsupp.single (RelativeLinkClass.mk LB) (↑A⁻¹ : R)} ∪
      {y | ∃ L L', IsRelativeCircleExtension o L L' ∧
        y = Finsupp.single (RelativeLinkClass.mk L') 1 +
          Finsupp.single (RelativeLinkClass.mk L) ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)})

end Skein

/-- The relative Kauffman bracket skein module of a region `M` of an oriented manifold with
respect to framed points `x` on its boundary: the free module on isotopy classes of relative
framed links modulo `[L] = A [L_A] + A⁻¹ [L_B]` and `[L ⊔ O] = -(A² + A⁻²) [L]`.


-/
abbrev RelativeSkeinModule (o : ManifoldOrientation I W) (M : Set W) {k : ℕ}
    (x : Fin k → TangentBundle I W) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  (RelativeLinkClass M x →₀ R) ⧸ Skein.relativeRelations o M x R A

namespace RelativeSkeinModule

variable {o : ManifoldOrientation I W} {M M' : Set W} {k : ℕ} {x : Fin k → TangentBundle I W}
  {R : Type*} [CommRing R] {A : Rˣ}

variable (o R A) in
/-- The class of a relative framed link in the relative skein module.

-/
def mk (L : RelativeLink M x) : RelativeSkeinModule o M x R A :=
  Submodule.Quotient.mk (Finsupp.single (RelativeLinkClass.mk L) 1)

variable (o R A x) in
/-- The linear map of relative skein modules that regards a relative link in a region as one in a
larger region with the same framed points. -/
def inclusion (h : M ⊆ M') :
    RelativeSkeinModule o M x R A →ₗ[R] RelativeSkeinModule o M' x R A :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (RelativeLinkClass.inclusion h)) <| by
    rw [Skein.relativeRelations, Submodule.span_le]
    rintro y (⟨L, LA, LB, ⟨φ, K, hφ, hr, hL, hA, hB⟩, rfl⟩ | ⟨L, L', ⟨φ, hφ, hr, hL⟩, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      exact Submodule.subset_span (.inl ⟨L.inclusion h, LA.inclusion h, LB.inclusion h,
        ⟨φ, K, hφ, hr.trans (regionInterior_mono h), hL, hA, hB⟩, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, map_add, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      exact Submodule.subset_span (.inr ⟨L.inclusion h, L'.inclusion h,
        ⟨φ, hφ, hr.trans (regionInterior_mono h), hL⟩, rfl⟩)

theorem inclusion_mk (h : M ⊆ M') (L : RelativeLink M x) :
    inclusion o x R A h (mk o R A L) = mk o R A (L.inclusion h) := by
  simp only [inclusion, mk, Submodule.mapQ_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

end RelativeSkeinModule

end Canon
