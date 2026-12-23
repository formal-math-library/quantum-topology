import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Separation.Hausdorff

/-!
# Surfaces with corners, their framings and orientations

A surface with corners is a smooth manifold modelled on the quadrant, so locally on
`ℝ², ℝ × [0, ∞)` or `[0, ∞)²`. It is of finite type when it has a finite good cover, and it may
carry a framing or an orientation.
-/

open Module Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- The model of surfaces with corners: the closed quadrant in the plane.

-/
noncomputable abbrev surfaceModel :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanQuadrant 2) :=
  modelWithCornersEuclideanQuadrant 2

/-- A finitary surface with boundary or corners: a Hausdorff space with a finite open cover such
that every non-empty intersection of members is homeomorphic to the plane or to the closed half
plane.


-/
def IsFinitarySurface (M : Type*) [TopologicalSpace M] : Prop :=
  T2Space M ∧ ∃ (ι : Type) (_ : Fintype ι) (U : ι → Opens M), (⨆ i, U i) = ⊤ ∧
    ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
      Nonempty (((s.inf U : Opens M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
        Nonempty (((s.inf U : Opens M) : Set M) ≃ₜ EuclideanHalfSpace 2)

/-- The two structures on surfaces for which factorization homology is defined.

-/
inductive SurfaceStructureKind
  /-- Framed surfaces. -/
  | framed
  /-- Oriented surfaces. -/
  | oriented

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]

/-- A framing of a surface: two continuous vector fields which are a basis of every tangent space,
at the boundary and at the corners too.


-/
structure SurfaceFraming [IsManifold surfaceModel ∞ M] where
  /-- The two vector fields. -/
  vec : Fin 2 → ∀ x : M, TangentSpace surfaceModel x
  continuous_vec : ∀ a, Continuous fun x ↦
    (⟨x, vec a x⟩ : TangentBundle surfaceModel M)
  linearIndependent : ∀ x, LinearIndependent ℝ fun a ↦ vec a x

/-- A framing or an orientation of a surface, according to the kind.

-/
def SurfaceStructure [IsManifold surfaceModel ∞ M] : SurfaceStructureKind → Type _
  | .framed => SurfaceFraming M
  | .oriented => ManifoldOrientation surfaceModel M

variable {M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M] in
/-- Finitary surfaces are preserved by homeomorphisms. -/
theorem IsFinitarySurface.of_homeomorph {N : Type} [TopologicalSpace N] {P : Type}
    [TopologicalSpace P] (hN : IsFinitarySurface N) (e : N ≃ₜ P) : IsFinitarySurface P := by
  obtain ⟨hT, ι, _, U, hU, hgood⟩ := hN
  refine ⟨e.t2Space, ι, inferInstance,
    fun i ↦ ⟨e.symm ⁻¹' (U i : Set N), (U i).isOpen.preimage e.symm.continuous⟩, ?_,
    fun s hs hne ↦ ?_⟩
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : e.symm x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · have heq : ((s.inf fun i ↦ (⟨e.symm ⁻¹' (U i : Set N),
        (U i).isOpen.preimage e.symm.continuous⟩ : Opens P) : Opens P) : Set P) =
        e '' ((s.inf U : Opens N) : Set N) := by
      rw [e.image_eq_preimage_symm, Opens.coe_finset_inf, Opens.coe_finset_inf,
        Finset.inf_set_eq_iInter, Finset.inf_set_eq_iInter]
      ext x
      simp
    rw [heq] at hne ⊢
    obtain ⟨_, y, hy, -⟩ := hne
    rcases hgood s hs ⟨y, hy⟩ with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact .inl ⟨(e.image _).symm.trans g⟩
    · exact .inr ⟨(e.image _).symm.trans g⟩

omit [ChartedSpace (EuclideanQuadrant 2) M] in
/-- Every finite disjoint union of finitary open subsets is finitary. -/
theorem IsFinitarySurface.iSup_opens [T2Space M] {ι : Type} [Fintype ι] {V : ι → Opens M}
    (hV : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (h : ∀ i, IsFinitarySurface (V i : Set M)) :
    IsFinitarySurface ((⨆ i, V i : Opens M) : Set M) := by
  classical
  refine ⟨inferInstance, ?_⟩
  choose hT κ hκ U hU hgood using h
  let W : Opens M := ⨆ i, V i
  let inc : ∀ i, ↥(V i : Set M) → ↥(W : Set M) := fun i ↦ Set.inclusion (le_iSup V i)
  have hinc : ∀ i, Topology.IsOpenEmbedding (inc i) := fun i ↦
    .of_comp _ W.isOpen.isOpenEmbedding_subtypeVal (V i).isOpen.isOpenEmbedding_subtypeVal
  let U' : (Σ i, κ i) → Opens (W : Set M) := fun q ↦
    ⟨inc q.1 '' (U q.1 q.2 : Set _), (hinc q.1).isOpenMap _ (U q.1 q.2).isOpen⟩
  refine ⟨Σ i, κ i, inferInstance, U', ?_, fun s hs hne ↦ ?_⟩
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
    have : (⟨x.1, hi⟩ : (V i : Set M)) ∈ (⨆ a, U i a) := by rw [hU i]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 this
    exact Opens.mem_iSup.2 ⟨⟨i, a⟩, ⟨x.1, hi⟩, ha, rfl⟩
  · obtain ⟨q₀, hq₀⟩ := hs
    obtain ⟨x, hx⟩ := hne
    have hxq : ∀ q ∈ s, x ∈ U' q := fun q hq ↦ (Finset.inf_le hq : s.inf U' ≤ U' q) hx
    have hfst : ∀ q ∈ s, q.1 = q₀.1 := fun q hq ↦ by
      by_contra hne'
      obtain ⟨a, -, ha⟩ := hxq q hq
      obtain ⟨b, -, hb⟩ := hxq q₀ hq₀
      have hab : (a : M) = (b : M) := congrArg Subtype.val (ha.trans hb.symm)
      exact (Opens.coe_disjoint.2 (hV hne')).le_bot ⟨a.2, hab ▸ b.2⟩
    let t : Finset (κ q₀.1) := Finset.univ.filter fun a ↦ ⟨q₀.1, a⟩ ∈ s
    have hmem : ∀ y, y ∈ s.inf U' ↔ ∃ z, z ∈ t.inf (U q₀.1) ∧ inc q₀.1 z = y := fun y ↦ by
      rw [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
      constructor
      · intro hy
        obtain ⟨z, -, hzy⟩ := hy q₀ hq₀
        refine ⟨z, ?_, hzy⟩
        rw [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
        intro a ha
        obtain ⟨z', hz', hzy'⟩ := hy ⟨q₀.1, a⟩ (Finset.mem_filter.1 ha).2
        exact (hinc q₀.1).injective (hzy'.trans hzy.symm) ▸ hz'
      · rintro ⟨z, hz, rfl⟩ ⟨i, a⟩ hq
        obtain rfl : i = q₀.1 := hfst _ hq
        exact ⟨z, (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ a, hq⟩) :
          t.inf (U q₀.1) ≤ U q₀.1 a) hz, rfl⟩
    let e : ((s.inf U' : Opens _) : Set ↥(W : Set M)) ≃ₜ
        ((t.inf (U q₀.1) : Opens _) : Set ↥(V q₀.1 : Set M)) :=
      (Homeomorph.setCongr (Set.ext fun y ↦ hmem y :
        ((s.inf U' : Opens _) : Set ↥(W : Set M)) = inc q₀.1 '' ↑(t.inf (U q₀.1)))).trans
        ((hinc q₀.1).isEmbedding.homeomorphImage _).symm
    rcases hgood q₀.1 t ⟨q₀.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₀⟩⟩
        (let ⟨z, hz, _⟩ := (hmem x).1 hx; ⟨z, hz⟩) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact .inl ⟨e.trans f⟩
    · exact .inr ⟨e.trans f⟩

end Canon
