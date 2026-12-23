/-
Tests for regular paths of nearly symmetric almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple.Sanity
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Vertex
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.Links2.RegularPath.PlaneStructures
import Canon.Lemmas.Links2.SpikedBigon
import Canon.Published2.NearlySymmetricPaths.Sanity
import Canon.Published2.RegularDisk.Sanity
import Canon.Published2.RegularPath

/-!
# Tests for regular paths

* A path is regular if each of its structures is nearly symmetric and every holomorphic disk between
  common points of the tori is regular; the structures `J_s` with `0 ≤ s ≤ 1` are all that matters.
* For a Heegaard diagram a generic path is regular.  At a regular path every non-constant disk has
  positive index, and a class of index one that avoids the basepoints has finitely many disks up to
  translation.  The library's generic paths are the regular ones in a neighbourhood of the complex
  structure.
* A diagram of genus one of the three-sphere has a regular path with a disk of index one, and the
  complex structure is regular for the bigon between the real axis and the unit circle.
* A path with transversally cut out moduli spaces that is not nearly symmetric is not regular, and
  neither is a nearly symmetric one at which only the non-constant disks are regular.
-/

namespace Published2.RegularPath.Sanity

open scoped Manifold ContDiff ENNReal
open HeegaardFloer FloerAnalysis FurtherTheory Set

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A path is regular when it is a smooth path of almost complex structures, each of them is nearly
symmetric, and every holomorphic disk between two common points of the tori is regular. -/
theorem isRegular_iff : IsRegular a b B V g J ↔
    (IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsNearlySymmetric a b B V g (J s)) ∧
    ∀ x ∈ torus a ∩ torus b, ∀ y ∈ torus a ∩ torus b, ∀ φ : WhitneyClass (torus a) (torus b) x y,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ,
        RegularDisk.IsRegular (fun s _ => J s) (torus a) (torus b) x y u :=
  ⟨fun h => ⟨NearlySymmetricPathsSanity.mem_pathSpace_iff.1 h.1, fun x hx y hy φ u hu =>
      RegularDiskSanity.isTransverseStripFamily_iff.1 h.2 x hx y hy φ u
        ((ContinuationSanity.continuationModuli_const J φ).superset hu)⟩,
    fun h => ⟨NearlySymmetricPathsSanity.mem_pathSpace_iff.2 h.1,
      RegularDiskSanity.isTransverseStripFamily_iff.2 fun x hx y hy φ u hu =>
        h.2 x hx y hy φ u ((ContinuationSanity.continuationModuli_const J φ).subset hu)⟩⟩

/-- Only the structures `J_s` with `0 ≤ s ≤ 1` matter. -/
theorem isRegular_congr (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s) (h : IsRegular a b B V g J) :
    IsRegular a b B V g J' where
  mem_pathSpace := ⟨GenericPathSanity.isNearlySymmetricPathFor_congr hJ h.1.1, fun s hs =>
    hJ s hs ▸ h.1.2 s hs⟩
  isTransverse := GenericPaths.isTransverseStripFamily_const_iff.2
    ((GenericPaths.isTransverseStripFamily_const_iff.1 h.2).congr_path hJ)

/-- The complex structure is nearly symmetric for all data, so it is regular when its moduli spaces
are smoothly cut out. -/
theorem isRegular_complexStructurePath_iff (h : ∃ J, IsNearlySymmetric a b B V g J) :
    IsRegular a b B V g (complexStructurePath (SymmetricProductSpace S d)) ↔
      IsTransverseStripFamily (d := d)
        (fun s _ => complexStructurePath (SymmetricProductSpace S d) s) (torus a) (torus b) :=
  ⟨fun h => h.2, fun ht =>
    have hJ := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath h
    ⟨⟨hJ, fun _ _ => ⟨h.choose_spec.1, hJ⟩⟩, ht⟩⟩

end General

section Diagram

variable {D : PointedDiagram} {A : AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

private instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

private theorem two_lt : (2 : ℝ≥0∞) < 3 := by norm_num

/-- **Genericity.**  For the analytic data of a Heegaard diagram a generic path of nearly symmetric
structures is regular. -/
theorem holdsForGenericPath_isRegular : A.HoldsForGenericPath
    (IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric) :=
  FloerCount.holdsForGenericPath_regularDiscs A two_lt ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth two_lt ENNReal.ofNat_ne_top (FloerCount.hasSmoothDiscs A))
    fun J hJ => ⟨⟨J.2, ((GenericPathSanity.isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
      A.exists_isNearlySymmetric).1 J.2).2⟩, GenericPaths.isTransverseStripFamily_const_iff.2
        (FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (FloerCount.hasSmoothDiscs A) two_lt
          ENNReal.ofNat_ne_top J hJ)⟩

/-- At a regular path the linearised equation of every disk is onto between Sobolev spaces. -/
private theorem isRegularDisc
    (h : IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric J)
    (x y : D.Generator) (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hu : TR.IsDisc A ⟨J, h.1.1⟩ x y u) :
    TR.IsRegularDisc 3 J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hsm, hends⟩ := FloerCount.hasSmoothDiscs A x y _ u hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := FloerCount.hasDiscCharts A 3 _ x y u hu
  obtain ⟨r, hr, hrm, hl, hs⟩ := GenericPaths.isTransverseStripFamily_const_iff.1 h.2 x y _ u
    ⟨h.1.1.1, hu.1, rfl, hu.2⟩
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn two_lt ENNReal.ofNat_ne_top h.1.1.1 hu.1 hu.2
    hsm hends hc (TR.isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) ⟨J, h.1.1⟩) hξ
    (TR.hasDiscIndex_of_smooth two_lt ENNReal.ofNat_ne_top (FloerCount.hasSmoothDiscs A) _ x y u hu
      Φ Ψ V W ρ R hc ξ hξ).1 hr hrm hl hs

/-- **Index.**  At a regular path every non-constant disk has positive Maslov index. -/
theorem pos_of_isRegular
    (h : IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric J)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) (hne : ∃ z z', u z ≠ u z') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : 0 < μ := by
  by_contra hle
  exact notMem_empty u (((TR.regular_moduli (J := ⟨J, h.1.1⟩) two_lt ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth two_lt ENNReal.ofNat_ne_top (FloerCount.hasSmoothDiscs A))
    (FloerCount.hasSmoothDiscs A x y) (fun v hv => isRegularDisc h x y v
      (TR.mem_moduliSpace_iff_isDisc.1 hv.1).1) hμ).1 (not_lt.1 hle)).subset ⟨hu, hne⟩)

/-- **Finiteness.**  At a regular path a class of Maslov index one that avoids the basepoints has
finitely many disks up to translation. -/
theorem finite_of_isRegular
    (h : IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric J)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ).Finite := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := FloerCount.exists_dirichletIntegral_le A h.1.1 T.contMDiff x y φ
  exact finite_unparametrizedModuli_of_hasChainSubseq A h.1.1 (fun x y φ _ =>
    TR.moduli_of_regular (J := ⟨J, h.1.1⟩) two_lt ENNReal.ofNat_ne_top
      (TR.hasDiscIndex_of_smooth two_lt ENNReal.ofNat_ne_top (FloerCount.hasSmoothDiscs A))
      (FloerCount.hasSmoothDiscs A) (fun x y v hv _ => isRegularDisc h x y v hv) x y φ) hφ hμ
    T.isClosedEmbedding.isEmbedding fun u hu =>
      FloerCount.hasChainSubseq A h.1.1 T (fun _ => hφ) hu fun n => hC _ (hu n)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The library's generic paths of a diagram are the regular paths in a neighbourhood of the complex
structure in which no sphere can bubble off. -/
theorem mem_genericPaths_iff {D : AnalyticDiagram o} {J : D.StructurePath} : J ∈ GenericPaths D ↔
    IsRegular (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric J ∧
      ∃ U, GenericPaths.IsNeighbourhoodFor D U ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U :=
  ⟨fun h => ⟨⟨⟨h.1, ((GenericPathSanity.isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
      D.exists_isNearlySymmetric).1 h.1).2⟩,
        GenericPaths.isTransverseStripFamily_const_iff.2 h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1.1, h.2, GenericPaths.isTransverseStripFamily_const_iff.1 h.1.2⟩⟩

open FloerTheory.GenusOneExample TrefoilDiagram in
/-- **A Heegaard diagram.**  On a diagram of genus one of the three-sphere with three crossings
there is a regular path that has a disk of Maslov index one. -/
theorem exists_isRegular : ∃ J : analyticDiagram.StructurePath,
    IsRegular (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper)
        analyticDiagram.marked analyticDiagram.nearDiagonal analyticDiagram.metric J ∧
      ∃ (x y : analyticDiagram.Generator) (φ : WhitneyClass (torus (range ∘ analyticDiagram.lower))
          (torus (range ∘ analyticDiagram.upper)) x.1 y.1),
        IsMaslovIndex (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper) φ 1 ∧
          (moduliSpace 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ) J
            (torus (range ∘ analyticDiagram.lower)) (torus (range ∘ analyticDiagram.upper)) x.1 y.1
            φ).Nonempty := by
  obtain ⟨J, hJ, hodd⟩ := exists_genericPath
  obtain ⟨_, u, hu, -⟩ := nonempty_of_ncard_ne_zero hodd.pos.ne'
  exact ⟨J, (mem_genericPaths_iff.1 hJ).1, gen 1, gen 2, _, (isMaslovIndex_iff _ 1).2 rfl, u, hu⟩

end Diagram

section Plane

open FloerTheory.StripExamples NearlySymmetricPaths NearlySymmetricPlane

/-- **One bigon.**  The complex structure is regular for the real axis and the unit circle. -/
theorem isRegular_bigon :
    IsRegular axis arc ∅ ∅ planeMetric (complexStructurePath (SymmetricProductSpace ℂ 1)) :=
  ⟨complexStructurePath_mem_pathSpace axis arc, isTransverseStripFamily_symBigon⟩

/-- **Nearly symmetric.**  For the circle and the real axis the moduli spaces of the opposite of the
complex structure are smoothly cut out, but it is not regular, as it is not nearly symmetric. -/
theorem not_isRegular_oppositePath :
    IsTransverseStripFamily (d := 1) (fun s _ => oppositePath s) (torus arc) (torus axis) ∧
      ¬ IsRegular arc axis ∅ ∅ planeMetric oppositePath :=
  ⟨isTransverseStripFamily_oppositePath, fun h =>
    NearlySymmetricTripleSanity.not_isNearlySymmetric_neg_smul_I (d := 1)
      ((ne_univ_iff_exists_notMem _).2 ⟨SymmetricProductSpace.mk fun _ => 0, notMem_empty _⟩)
      (h.1.2 0 ⟨le_rfl, zero_le_one⟩)⟩

/-- **Constant disks.**  For the real axis met by itself the complex structure is nearly symmetric and
all its holomorphic disks are constant, but it is not regular, as these disks are not. -/
theorem not_isRegular_axis :
    complexStructurePath (SymmetricProductSpace ℂ 1) ∈ pathSpace axis axis ∅ ∅ planeMetric ∧
      ¬ IsRegular axis axis ∅ ∅ planeMetric (complexStructurePath (SymmetricProductSpace ℂ 1)) :=
  ⟨complexStructurePath_mem_pathSpace axis axis,
    fun h => SpikedBigon.not_isTransverseStripFamily_axis h.2⟩

end Plane

end Published2.RegularPath.Sanity
