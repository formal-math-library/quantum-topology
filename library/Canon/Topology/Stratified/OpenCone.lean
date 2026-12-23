import Canon.Geometry.Manifold.GenericMap.Chambering
import Canon.AlgebraicTopology.IntersectionHomology.Basic
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Geometry.Manifold.Instances.OpenInterval

/-!
# The open cone of a stratified space

The open cone on an `n`-dimensional stratified space `S` is an `(n + 1)`-dimensional stratified
space.  Its vertex is the stratum of dimension `0`, and the stratum of dimension `k + 1` is the
product of the `k`-dimensional stratum of `S` with the open interval `(0, 1)`.

## Main definitions

* `PointedOpenCone.interiorPoint`: the open embedding of `X × (0, 1)` in the cone on `X`.
* `PointedOpenCone.stratumHomeomorph`: the strata of positive dimension as products.
* `StratifiedSpace.openCone`: the open cone with its filtration and its smooth strata.
* `StratifiedSpace.discrete`, `StratifiedSpace.line`: discrete spaces in dimension `0`, the line
  in dimension `1`.
* `StratifiedSpace.chamberingGraphModels`: the line and the cones on one and on three points.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PointedOpenCone

variable {X : Type u}

/-- The point of the cone over `x` at a height in `(0, 1)`. -/
def interiorPoint (p : X × Ioo (0 : ℝ) 1) : PointedOpenCone X :=
  Quotient.mk _ (Sum.inr (p.1, ⟨p.2, p.2.2.1.le, p.2.2.2⟩))

theorem interiorPoint_ne_apex (p : X × Ioo (0 : ℝ) 1) : interiorPoint p ≠ apex := fun h => by
  rcases Quotient.exact h with e | ⟨e, -⟩
  exacts [Sum.inr_ne_inl e, p.2.2.1.ne' e]

theorem interiorPoint_injective : Function.Injective (interiorPoint (X := X)) := fun p q h => by
  rcases Quotient.exact h with e | ⟨e, -⟩
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Subtype.ext (Subtype.mk.inj e.2 : (p.2 : ℝ) = q.2))
  · exact absurd e p.2.2.1.ne'

theorem eq_apex_or_interiorPoint (z : PointedOpenCone X) :
    z = apex ∨ ∃ p, z = interiorPoint p := by
  induction z using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨⟩ | ⟨x, t⟩
    · exact Or.inl rfl
    · rcases t.2.1.eq_or_lt with h | h
      · exact Or.inl (Quotient.sound (Or.inr ⟨h.symm, trivial⟩))
      · exact Or.inr ⟨(x, ⟨t, h, t.2.2⟩), rfl⟩

theorem apex_mem_skeleton (s : ℕ → Set X) (j : ℕ) : apex ∈ skeleton s j :=
  ⟨Sum.inl (), trivial, rfl⟩

theorem interiorPoint_mem_skeleton_iff (s : ℕ → Set X) (j : ℕ) (p : X × Ioo (0 : ℝ) 1) :
    interiorPoint p ∈ skeleton s j ↔ ∃ i, i + 1 = j ∧ p.1 ∈ s i := by
  constructor
  · rintro ⟨a, ha, he⟩
    rcases Quotient.exact he with e | ⟨-, e⟩
    · subst e
      exact ha.resolve_left p.2.2.1.ne'
    · exact absurd e p.2.2.1.ne'
  · exact fun hp => ⟨_, Or.inr hp, rfl⟩

theorem skeleton_zero (s : ℕ → Set X) : skeleton s 0 = {apex} := by
  ext z
  rcases eq_apex_or_interiorPoint z with rfl | ⟨p, rfl⟩
  · exact iff_of_true (apex_mem_skeleton s 0) rfl
  · simp [interiorPoint_mem_skeleton_iff, interiorPoint_ne_apex]

theorem interiorPoint_mem_stratum_iff (s : ℕ → Set X) (k : ℕ) (p : X × Ioo (0 : ℝ) 1) :
    interiorPoint p ∈ Set.filtrationStratum (skeleton s) (k + 1) ↔
      p.1 ∈ Set.filtrationStratum s k := by
  simp only [Set.filtrationStratum, mem_sdiff, interiorPoint_mem_skeleton_iff,
    Nat.add_right_cancel_iff, exists_eq_left]
  cases k with
  | zero => simp
  | succ k => simp

variable [TopologicalSpace X]

theorem isOpenEmbedding_interiorPoint : IsOpenEmbedding (interiorPoint (X := X)) := by
  refine .of_continuous_injective_isOpenMap ?_ interiorPoint_injective fun W hW => ?_
  · exact continuous_quotient_mk'.comp (continuous_inr.comp (continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)))
  · show IsOpen (Quotient.mk (PointedOpenCone.setoid X) ⁻¹' _)
    refine isOpen_sum_iff.2 ⟨isOpen_discrete _, ?_⟩
    convert (IsOpenMap.id.prodMap ((IsOpen.isOpenEmbedding_subtypeVal
      isOpen_Ioo).isOpenMap.codRestrict (s := Ico (0 : ℝ) 1) fun t : Ioo (0 : ℝ) 1 =>
        (⟨t.2.1.le, t.2.2⟩ : (t : ℝ) ∈ Ico (0 : ℝ) 1))) W hW using 1
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p, hp, he⟩
      rcases Quotient.exact he with e | ⟨e, -⟩
      · exact ⟨p, hp, Sum.inr_injective e⟩
      · exact absurd e p.2.2.1.ne'
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, congrArg (fun a => Quotient.mk _ (Sum.inr a)) he⟩

theorem isClosed_skeleton {s : ℕ → Set X} (hs : ∀ i, IsClosed (s i)) (j : ℕ) :
    IsClosed (skeleton s j) := by
  have h : (skeleton s j)ᶜ = interiorPoint '' ((⋃ (i) (_ : i + 1 = j), s i)ᶜ ×ˢ univ) := by
    ext z
    rcases eq_apex_or_interiorPoint z with rfl | ⟨p, rfl⟩
    · exact iff_of_false (fun h => h (apex_mem_skeleton s j))
        fun ⟨q, _, hq⟩ => interiorPoint_ne_apex q hq
    · simp [interiorPoint_injective.mem_set_image, interiorPoint_mem_skeleton_iff]
  refine isOpen_compl_iff.1 (h ▸ isOpenEmbedding_interiorPoint.isOpenMap _ ?_)
  refine (isOpen_compl_iff.2 ?_).prod isOpen_univ
  cases j with
  | zero => simp
  | succ j => simpa using hs j

/-- A point over the `k`-dimensional stratum as a point of the `(k + 1)`-dimensional stratum of
the cone. -/
def toStratum (s : ℕ → Set X) (k : ℕ) (p : Set.filtrationStratum s k × Ioo (0 : ℝ) 1) :
    Set.filtrationStratum (skeleton s) (k + 1) :=
  ⟨interiorPoint ((p.1 : X), p.2), (interiorPoint_mem_stratum_iff s k _).2 p.1.2⟩

/-- The `(k + 1)`-dimensional stratum of the cone is the product of the `k`-dimensional stratum of
the base with the open interval. -/
def stratumHomeomorph (s : ℕ → Set X) (k : ℕ) :
    Set.filtrationStratum (skeleton s) (k + 1) ≃ₜ Set.filtrationStratum s k × Ioo (0 : ℝ) 1 :=
  ((isOpenEmbedding_interiorPoint.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).codRestrict _ (fun p =>
        (interiorPoint_mem_stratum_iff s k _).2 p.1.2)).toHomeomorphOfSurjective
    (fun ⟨z, hz⟩ => by
      rcases eq_apex_or_interiorPoint z with rfl | ⟨p, rfl⟩
      · exact absurd (apex_mem_skeleton s k) hz.2
      · exact ⟨(⟨p.1, (interiorPoint_mem_stratum_iff s k p).1 hz⟩, p.2), rfl⟩) |>.symm

@[simp]
theorem stratumHomeomorph_symm_apply (s : ℕ → Set X) (k : ℕ)
    (p : Set.filtrationStratum s k × Ioo (0 : ℝ) 1) :
    (stratumHomeomorph s k).symm p = toStratum s k p :=
  rfl

end PointedOpenCone

namespace StratifiedSpace

open PointedOpenCone

/-- A height and the coordinates of a point of the base, as coordinates on the cone: the height
is coordinate `0`. -/
def coneCoord (k : ℕ) : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (LinearEquiv.ofBijective
    ({ toFun := fun p => WithLp.toLp 2 (Fin.cons p.2 p.1.ofLp)
       map_add' := fun p q => by
        ext i
        cases i using Fin.cases <;> simp
       map_smul' := fun c p => by
        ext i
        cases i using Fin.cases <;> simp } :
      EuclideanSpace ℝ (Fin k) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    ⟨fun p q h => by
      have h' := (WithLp.toLp_injective 2 h : (Fin.cons p.2 p.1.ofLp : Fin (k + 1) → ℝ) =
        Fin.cons q.2 q.1.ofLp)
      obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h'
      exact Prod.ext (WithLp.ofLp_injective 2 h2) h1,
    fun v => ⟨(WithLp.toLp 2 (Fin.tail v.ofLp), v 0), by
      ext i
      cases i using Fin.cases <;> simp⟩⟩).toContinuousLinearEquiv

theorem coneCoord_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    coneCoord k p = WithLp.toLp 2 (Fin.cons p.2 p.1.ofLp) :=
  rfl

/-- A space charted on `EuclideanSpace ℝ (Fin k) × ℝ`, charted on `EuclideanSpace ℝ (Fin (k + 1))`
by composing with `coneCoord`. -/
@[reducible] def coneCharted (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) :=
    (coneCoord k).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp _ (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) M

theorem isManifold_coneCharted (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) M]
    [IsManifold ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ M] :
    letI := coneCharted k M
    IsManifold (𝓡 (k + 1)) ∞ M := by
  let _ := coneCharted k M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
  obtain rfl := Set.mem_singleton_iff.1 hg
  obtain rfl := Set.mem_singleton_iff.1 hg'
  have hT : f.symm ≫ₕ f' ∈ contDiffGroupoid ∞ ((𝓡 k).prod 𝓘(ℝ, ℝ)) :=
    HasGroupoid.compatible hf hf'
  have hT' := (mem_groupoid_of_pregroupoid.1 hT).1
  simp only [contDiffPregroupoid] at hT'
  refine ((coneCoord k).contDiff.comp_contDiffOn
    (hT'.comp (coneCoord k).symm.contDiff.contDiffOn (mapsTo_preimage _ _))).mono ?_ |>.congr ?_
  · intro y hy
    simpa using hy
  · intro y hy
    simp

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The smooth strata of the cone: the vertex is a point, and the stratum of dimension `k + 1`
has the product of the charts of the base with the coordinate of the interval. -/
def coneStratumCharts (S : StratifiedSpace X n) : ∀ k,
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) k),
      (letI := c; IsManifold (𝓡 k) ∞
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) k))
  | 0 =>
    haveI : Subsingleton (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) 0) :=
      (Set.subsingleton_coe _).2 (by
        rw [show Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) 0 = {apex} from
          PointedOpenCone.skeleton_zero _]
        exact subsingleton_singleton)
    haveI : Unique (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) 0) :=
      uniqueOfSubsingleton ⟨apex, apex_mem_skeleton _ 0⟩
    ⟨(Homeomorph.homeomorphOfUnique _
        (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singletonChartedSpace,
      (Homeomorph.homeomorphOfUnique _
        (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.isManifold_singleton⟩
  | k + 1 =>
    letI := S.chartedSpace k
    haveI := S.isManifold k
    letI := coneCharted k (Set.filtrationStratum S.skeleton k × Ioo (0 : ℝ) 1)
    haveI := isManifold_coneCharted k (Set.filtrationStratum S.skeleton k × Ioo (0 : ℝ) 1)
    ⟨(stratumHomeomorph S.skeleton k).chartedSpacePullback,
      Homeomorph.isManifold_pullback (𝓡 (k + 1)) (stratumHomeomorph S.skeleton k) ∞⟩

/-- The open cone `CS` on a stratified space `S` of dimension `n`: the quotient of `X × [0, 1)`
that collapses `X × {0}` to the cone point, stratified in dimension `n + 1` by the cone point and
by the strata `(X_k ∖ X_{k-1}) × (0, 1)` in dimension `k + 1`, each with the product smooth
structure.

See more: schommer-pries-thesis-2d-extended-tqft p.95
See more: schommer-pries-thesis-2d-extended-tqft p.95
Convention: the cone on the empty space is one point, every member of whose filtration is the point; so it is a space of dimension `0`, and counts here in dimension `n + 1` too. -/
def openCone (S : StratifiedSpace X n) : StratifiedSpace (PointedOpenCone X) (n + 1) where
  skeleton := PointedOpenCone.skeleton S.skeleton
  isClosed_skeleton := PointedOpenCone.isClosed_skeleton S.isClosed_skeleton
  monotone_skeleton := fun i j hij z hz => by
    rcases eq_apex_or_interiorPoint z with rfl | ⟨p, rfl⟩
    · exact apex_mem_skeleton _ _
    · obtain ⟨i, rfl, hp⟩ := (interiorPoint_mem_skeleton_iff _ _ _).1 hz
      exact (interiorPoint_mem_skeleton_iff _ _ _).2
        ⟨j - 1, by omega, S.monotone_skeleton (by omega) hp⟩
  skeleton_dim := eq_univ_of_forall fun z => by
    rcases eq_apex_or_interiorPoint z with rfl | ⟨p, rfl⟩
    · exact apex_mem_skeleton _ _
    · exact (interiorPoint_mem_skeleton_iff _ _ _).2 ⟨n, rfl, S.skeleton_dim ▸ mem_univ _⟩
  chartedSpace k := (coneStratumCharts S k).1
  isManifold k := (coneStratumCharts S k).2

/-- The single stratum of a discrete space. -/
def discreteCharts (X : Type u) [TopologicalSpace X] [DiscreteTopology X] : ∀ k,
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
        (Set.filtrationStratum (fun _ => (univ : Set X)) k),
      (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum (fun _ => (univ : Set X)) k))
  | 0 =>
    let hemb : ∀ q : Set.filtrationStratum (fun _ => (univ : Set X)) 0,
        IsOpenEmbedding (fun _ : EuclideanSpace ℝ (Fin 0) => q) := fun q =>
      .of_continuous_injective_isOpenMap continuous_const
        (fun a b _ => Subsingleton.elim a b) fun s _ => isOpen_discrete _
    letI c : ChartedSpace (EuclideanSpace ℝ (Fin 0))
        (Set.filtrationStratum (fun _ => (univ : Set X)) 0) :=
      { atlas := range fun q => ((hemb q).toOpenPartialHomeomorph _).symm
        chartAt := fun q => ((hemb q).toOpenPartialHomeomorph _).symm
        mem_chart_source := fun q => by simp
        chart_mem_atlas := fun q => mem_range_self q }
    ⟨c, isManifold_of_contDiffOn _ ∞ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn⟩
  | k + 1 =>
    haveI : IsEmpty (Set.filtrationStratum (fun _ => (univ : Set X)) (k + 1)) :=
      isEmpty_coe_sort.2 Set.sdiff_self
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
      (Set.filtrationStratum (fun _ => (univ : Set X)) (k + 1)) := ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩

/-- A discrete space as a stratified space of dimension `0`. -/
def discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] : StratifiedSpace X 0 where
  skeleton _ := univ
  isClosed_skeleton _ := isClosed_univ
  monotone_skeleton := monotone_const
  skeleton_dim := rfl
  chartedSpace k := (discreteCharts X k).1
  isManifold k := (discreteCharts X k).2

/-- The filtration of the line: no vertex, and one stratum of dimension `1`. -/
def lineSkeleton (j : ℕ) : Set ℝ := if j = 0 then ∅ else univ

/-- The single stratum of the line. -/
def lineCharts : ∀ k, Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
      (Set.filtrationStratum lineSkeleton k),
    (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum lineSkeleton k))
  | 0 =>
    haveI : IsEmpty (Set.filtrationStratum lineSkeleton 0) :=
      isEmpty_coe_sort.2 (show lineSkeleton 0 = ∅ from if_pos rfl)
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Set.filtrationStratum lineSkeleton 0) :=
      ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩
  | 1 =>
    let e : Set.filtrationStratum lineSkeleton 1 ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      (Homeomorph.setCongr (show Set.filtrationStratum lineSkeleton 1 = univ by
        simp [Set.filtrationStratum, lineSkeleton])).trans ((Homeomorph.Set.univ ℝ).trans
          ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
            (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph))
    haveI : Nonempty (Set.filtrationStratum lineSkeleton 1) := ⟨e.symm 0⟩
    ⟨e.isOpenEmbedding.singletonChartedSpace, e.isOpenEmbedding.isManifold_singleton⟩
  | k + 2 =>
    haveI : IsEmpty (Set.filtrationStratum lineSkeleton (k + 2)) :=
      isEmpty_coe_sort.2 (by simp [Set.filtrationStratum, lineSkeleton])
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 2)))
      (Set.filtrationStratum lineSkeleton (k + 2)) := ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩

/-- The line as a stratified space of dimension `1` without vertices. -/
def line : StratifiedSpace ℝ 1 where
  skeleton := lineSkeleton
  isClosed_skeleton j := by unfold lineSkeleton; split_ifs <;> simp
  monotone_skeleton i j h := by unfold lineSkeleton; split_ifs <;> simp_all
  skeleton_dim := if_neg one_ne_zero
  chartedSpace k := (lineCharts k).1
  isManifold k := (lineCharts k).2

/-- The three local models of chambering graphs, as stratified spaces of dimension `1`: the line,
with no vertex; `C₁`, the open cone on one point, with a univalent vertex; and `C₃`, the open
cone on three points, with a trivalent vertex.  A chambering graph is near each of its points
isomorphic to one of them.

See more: schommer-pries-thesis-2d-extended-tqft p.95
See more: schommer-pries-thesis-2d-extended-tqft p.96
See more: schommer-pries-thesis-2d-extended-tqft p.95 -/
def chamberingGraphModels :
    Set (Σ' (X : Type) (_ : TopologicalSpace X), StratifiedSpace X 1) :=
  {⟨ℝ, inferInstance, line⟩,
    ⟨PointedOpenCone (Fin 1), inferInstance, openCone (discrete (Fin 1))⟩,
    ⟨PointedOpenCone (Fin 3), inferInstance, openCone (discrete (Fin 3))⟩}

end StratifiedSpace
