/-
Diagrams of the holed shell with two circles of each kind.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Sutured.Diagram
import Canon.Sutured.Models.HoledShell.Planar
import Canon.Sutured.Models.HoledShell.Reflect
import Canon.Sutured.Models.HoledShell.Surface
import Canon.Sutured.Models.ShellDiagram

/-!
# Diagrams of the holed shell

In the holed plane the diagram `Sutured.HoledShell.diagram b` has as lower circles the round
circle `|w| = exp b` and the circle of radius `1/4` about the hole, and as upper circles the graph
circle `u = -2 x` and a small deformation of the circle about the hole.  Each lower circle crosses
the upper one next to it twice.

## Main definitions and results

* `Sutured.HoledShell.diagram`: the diagram.
* `Sutured.HoledShell.isAdmissible_diagram`: it is admissible.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (equatorPoint graphCircle)

attribute [local instance] finrank_real_complex_fact'

/-- The twist of the lower circles. -/
def lowerTwist (b : ℝ) : Twist := ⟨0, b, 0⟩

/-- The twist, seen in the reflection, of the upper circles. -/
def upperTwist : Twist := ⟨-2, 0, -3 / 10⟩

/-- The twists of the fields of the diagrams. -/
def twists (b : ℝ) : Twists := ⟨lowerTwist b, upperTwist.reverse⟩

theorem twists_reverse (b : ℝ) : (twists b).upper.reverse = upperTwist := by
  simp [twists, Twist.reverse]

/-! ### Circles in the holed plane -/

/-- The circles are affine images of graph circles. -/
theorem exists_affine (T : Twist) (i : Fin 2) : ∃ c d : ℂ, ∃ a e : ℝ, d ≠ 0 ∧
    circleMap T i = fun u => c + d * graphCircle a e u := by
  fin_cases i
  · exact ⟨0, 1, T.slope, T.const, one_ne_zero, by simp [circleMap]⟩
  · exact ⟨1, (1 / 4 : ℝ), T.small, 0, by norm_num, by simp [circleMap, Complex.real_smul]⟩

theorem contMDiff_circleMap (T : Twist) (i : Fin 2) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circleMap T i) := by
  obtain ⟨c, d, a, e, -, h⟩ := exists_affine T i
  rw [h]
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
    (Shell.contMDiff_graphCircle a e)

theorem injective_circleMap (T : Twist) (i : Fin 2) : Function.Injective (circleMap T i) := by
  obtain ⟨c, d, a, e, hd, h⟩ := exists_affine T i
  rw [h]
  exact fun s t hst => Shell.injective_graphCircle a e (mul_left_cancel₀ hd (add_left_cancel hst))

theorem injective_mfderiv_circleMap (T : Twist) (i : Fin 2) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (circleMap T i) z) := by
  obtain ⟨c, d, a, e, hd, h⟩ := exists_affine T i
  rw [h]
  have hl : HasFDerivAt (fun w : ℂ => c + d * w) (d • ContinuousLinearMap.id ℝ ℂ)
      (graphCircle a e z) :=
    ((hasFDerivAt_id _).const_mul d).const_add c
  rw [show (fun u => c + d * graphCircle a e u) = (fun w : ℂ => c + d * w) ∘ graphCircle a e from
      rfl, mfderiv_comp z hl.differentiableAt.mdifferentiableAt
        ((Shell.contMDiff_graphCircle a e).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hl.fderiv]
  have hinj : Function.Injective (d • ContinuousLinearMap.id ℝ ℂ) := fun v w hvw =>
    mul_left_cancel₀ hd hvw
  exact hinj.comp (Shell.injective_mfderiv_graphCircle a e z)

variable {T : Twist}

/-- A circle of a twist, in the holed plane. -/
def planeCircle (h : ∀ i u, circleMap T i u ∈ holedPlane) (i : Fin 2) (u : Circle) : Plane :=
  ⟨circleMap T i u, h i u⟩

theorem isSmoothEmbedding_planeCircle (h : ∀ i u, circleMap T i u ∈ holedPlane) (i : Fin 2) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (planeCircle h i) := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (planeCircle h i) :=
    (ContMDiff.subtypeVal_comp_iff planeOpens (planeCircle h i)).1 (contMDiff_circleMap T i)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hs
    (fun _ _ e => injective_circleMap T i (congrArg Subtype.val e)) fun z => ?_
  have h' := injective_mfderiv_circleMap T i z
  rw [show circleMap T i = (Subtype.val : Plane → ℂ) ∘ planeCircle h i from rfl,
    mfderiv_comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt (by simp))] at h'
  exact Function.Injective.of_comp h'

theorem velocity_planeCircle (h : ∀ i u, circleMap T i u ∈ holedPlane) (i : Fin 2) (z : Circle) :
    HeegaardFloer.velocity (planeCircle h i) z =
      deriv (fun θ : ℝ => circleMap T i (z * Circle.exp θ)) 0 := by
  simp [HeegaardFloer.velocity, TopologicalSpace.Opens.chartAt_eq]
  rfl

theorem image_circleSet (h : ∀ i u, circleMap T i u ∈ holedPlane) :
    (Subtype.val : Plane → ℂ) '' Manifold3.circleSet (planeCircle h) =
      Manifold3.circleSet (circleMap T) :=
  (Manifold3.circleSet_comp _ _).symm

theorem image_compl (S : Set Plane) :
    (Subtype.val : Plane → ℂ) '' Sᶜ = holedPlane \ (Subtype.val '' S) := by
  rw [compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ, Subtype.range_coe_subtype]
  rfl

/-- The complement of the circles contains the end zones, and every component of it meets one,
so it reaches the boundary. -/
theorem reaches_planeCircle (h : ∀ i u, circleMap T i u ∈ holedPlane \ endZone)
    (hq : ∀ p ∈ holedPlane \ Manifold3.circleSet (circleMap T),
      ∃ q ∈ connectedComponentIn (holedPlane \ Manifold3.circleSet (circleMap T)) p, q ∈ endZone)
    {p : Plane} (hp : p ∉ Manifold3.circleSet (planeCircle fun i u => (h i u).1)) :
    (closure (inclusion '' connectedComponentIn
      (Manifold3.circleSet (planeCircle fun i u => (h i u).1))ᶜ p) ∩
        (𝓡∂ 3).boundary HoledShell).Nonempty := by
  set A := Manifold3.circleSet (planeCircle fun i u => (h i u).1)
  have hA : (Subtype.val : Plane → ℂ) '' Aᶜ = holedPlane \ Manifold3.circleSet (circleMap T) := by
    rw [image_compl, image_circleSet]
  obtain ⟨q, hq, he⟩ := hq p (hA ▸ mem_image_of_mem _ hp)
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding Topology.IsEmbedding.subtypeVal hA] at hq
  obtain ⟨q, hq', rfl⟩ := hq
  refine closure_meets_boundary hq' he fun w hw hwA => ?_
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hwA
  exact (h i u).2 hw

/-! ### The discs of the zeros -/

/-- The image in the manifold of a circle consists of the points of the surface over it. -/
theorem image_range_planeCircle (h : ∀ i u, circleMap T i u ∈ holedPlane) (i : Fin 2)
    {S : HoledShell → Prop}
    (hS : ∀ w : Plane, S (inclusion w) ↔
      ∃ u, (inclusion w).val = equatorPoint (circleMap T i u)) :
    inclusion '' range (planeCircle h i) = {q | q ∈ range inclusion ∧ S q} := by
  ext q
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨mem_range_self _, (hS _).2 ⟨u, rfl⟩⟩
  · rintro ⟨⟨w, rfl⟩, hq⟩
    obtain ⟨u, hu⟩ := (hS w).1 hq
    exact ⟨planeCircle h i u, mem_range_self u, ext hu.symm⟩

variable {b : ℝ}

/-- The lower circles. -/
def lowerCircle (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) : Fin 2 → Circle → Plane :=
  planeCircle (T := lowerTwist b) fun i u => (circleMap_mem_holedPlane (isModest_round hb) i u).1

/-- The upper circles. -/
def upperCircle (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) : Fin 2 → Circle → Plane :=
  planeCircle (T := upperTwist) fun i u => (circleMap_mem_holedPlane isModest_crossing i u).1

/-- The diagram of the holed shell with the round circle `|w| = exp b`. -/
def diagram (b : ℝ) (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) : BalancedDiagram sutures where
  size := 2
  Surface := Plane
  inclusion := inclusion
  lower := lowerCircle hb
  upper := upperCircle hb
  field := field (twists b)
  height := height
  lowerZero := lowerPole
  upperZero := upperPole
  tori_eq_empty := rfl
  isGradientLike := isGradientLike_field _
  isEmbedding := isEmbedding_inclusion
  contMDiff := contMDiff_inclusion
  injective_mfderiv := injective_mfderiv_inclusion
  range_inclusion := range_inclusion
  positive := positive_inclusion _
  lower_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle _ _
  upper_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle _ _
  range_lower i := image_range_planeCircle _ i fun w =>
    exists_tendsto_lowerPole_iff (twists b) (isAdapted_planar hb).1 i _ (axial_inclusion w)
  range_upper i := image_range_planeCircle _ i fun w => by
    have h := exists_tendsto_upperPole_iff (twists b)
      ((twists_reverse b).symm ▸ (isAdapted_planar hb).2) i _ (axial_inclusion w)
    rwa [twists_reverse] at h
  transverse i j s t h := by
    refine (congrArg₂ (fun v w : ℂ => ((starRingEnd ℂ) v * w).im)
      (velocity_planeCircle _ i s) (velocity_planeCircle _ j t)).trans_ne ?_
    exact transverse_planar hb i j s t (congrArg Subtype.val h)
  lower_reaches _ := reaches_planeCircle (fun i u => (circleMap_mem_holedPlane (isModest_round hb) i u))
    fun _ => exists_endZone_of_isModest (isModest_round hb)
  upper_reaches _ := reaches_planeCircle (fun i u => (circleMap_mem_holedPlane isModest_crossing i u))
    fun _ => exists_endZone_of_isModest isModest_crossing

/-- The diagram is admissible. -/
theorem isAdmissible_diagram (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) :
    (diagram b hb).IsAdmissible := by
  show Manifold3.IsAdmissibleDiagram (univ : Set Plane) (lowerCircle hb) (upperCircle hb)
    (diagram b hb).outerRegions
  refine (Manifold3.isAdmissibleDiagram_image_iff Topology.IsEmbedding.subtypeVal).1 ?_
  rw [image_univ, Subtype.range_coe_subtype]
  refine fun φ hφ => isAdmissibleDiagram_planar hb φ (hφ.mono ?_)
  rintro w ⟨hw, he⟩
  have hA : ∀ v : Plane, (v : ℂ) ∈ endZone →
      v ∈ (Manifold3.circleSet (lowerCircle hb) ∪ Manifold3.circleSet (upperCircle hb))ᶜ := by
    rintro v hv (hm | hm) <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hm
    exacts [(circleMap_mem_holedPlane (isModest_round hb) i u).2 hv, (circleMap_mem_holedPlane isModest_crossing i u).2 hv]
  refine ⟨⟨w, hw⟩, ⟨hA ⟨w, hw⟩ he, ?_⟩, rfl⟩
  exact closure_meets_boundary (mem_connectedComponentIn (hA ⟨w, hw⟩ he)) he hA

end Sutured.HoledShell
