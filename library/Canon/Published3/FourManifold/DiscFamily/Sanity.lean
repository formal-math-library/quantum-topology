/-
Tests for families of thickened discs in general position.
-/
import Canon.Lemmas.Links3.FourManifold.DiscCrossing
import Canon.Lemmas.Links3.FourManifold.DisjointSurfaces
import Canon.Lemmas.Links3.FourManifold.GraphTube
import Canon.Lemmas.Links3.FourManifold.NodalDisc
import Canon.Published3.FourManifold.DiscFamily
import Canon.Published3.FourManifold.DiscFamily.Witnesses.MoebiusDisc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tests for families of thickened discs in general position

* For finitely many graphs of entire functions in `ℂ × ℂ` general position means that no three of
  them meet, that they meet off the unit circle, and that their slopes differ where they meet.  So
  two lines through the origin are in general position, and their only double point is the origin.
* General position is a property of the discs, whatever their thickenings are.  Two lines are in
  general position also when their thickenings induce opposite orientations.
* A disc may cross itself.  The nodal cubic is in general position, and so is a disc in a
  non-orientable 4-manifold that crosses itself along a loop which reverses the orientation.
* Three lines through the origin, a line and a parabola tangent to it, and two lines meeting over
  the unit circle are not in general position.
* Parallel discs are in general position when they are different and do not accumulate.
* A disc that is not smooth, one that is not immersed, and domains that are not open or do not
  contain the disc are excluded.
* The thickened discs lie in the interior of the manifold, and the map of the disjoint union of the
  discs has only transverse double points.  Finitely many discs in general position have finitely
  many double points.
-/

namespace Published3.FourManifold
namespace Sanity

open Function Metric Set
open scoped ContDiff Manifold

variable {ι : Type*} {φ : ι → ℂ → ℂ}

/-- The double points of the graphs of functions are the common values. -/
theorem mem_discDoublePoints_graphTube {z : (ι × ℂ) × ι × ℂ} :
    z ∈ discDoublePoints (fun i x => graphTube φ i (x, 0)) ↔
      z.1.1 ≠ z.2.1 ∧ z.1.2 = z.2.2 ∧ ‖z.1.2‖ ≤ 1 ∧ φ z.1.1 z.1.2 = φ z.2.1 z.1.2 := by
  obtain ⟨⟨i, x⟩, j, y⟩ := z
  simp only [discDoublePoints, mem_ofPred_eq, graphTube_zero_eq_iff, mem_closedBall_zero_iff, ne_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h, hx, -, rfl, hφ⟩
    exact ⟨fun hij => h ⟨hij, rfl⟩, rfl, hx, hφ⟩
  · rintro ⟨h, rfl, hx, hφ⟩
    exact ⟨fun hij => h hij.1, hx, hx, rfl, hφ⟩

/-- **Graphs of entire functions.**  Finitely many graphs are in general position when no three of
them meet over a point of the disc, and where two of them meet the slopes differ and the point is
not on the circle. -/
theorem isGenericDiscFamily_graphTube_iff [Finite ι] (hφ : ∀ i, Differentiable ℂ (φ i)) :
    IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube φ) univ ↔
      (∀ x : ℂ, ‖x‖ ≤ 1 → ∀ y, {i | φ i x = y}.encard ≤ 2) ∧
      ∀ i j, i ≠ j → ∀ x : ℂ, ‖x‖ ≤ 1 → φ i x = φ j x →
        ‖x‖ < 1 ∧ deriv (φ i) x ≠ deriv (φ j) x := by
  have hset : ∀ x y : ℂ, ‖x‖ ≤ 1 →
      {p : ι × ℂ | p.2 ∈ closedBall 0 1 ∧ graphTube φ p.1 (p.2, 0) = (x, y)} =
        (fun i => (i, x)) '' {i | φ i x = y} := by
    intro x y hx
    ext ⟨i, x'⟩
    simp only [graphTube, mem_closedBall_zero_iff, mem_ofPred_eq, zero_add, Prod.mk.injEq,
      mem_image]
    constructor
    · rintro ⟨-, rfl, h⟩
      exact ⟨i, h, rfl, rfl⟩
    · rintro ⟨i, h, rfl, rfl⟩
      exact ⟨hx, rfl, h⟩
  have hinj : ∀ x : ℂ, Injective fun i : ι => (i, x) := fun x i j h => congrArg Prod.fst h
  constructor
  · intro h
    refine ⟨fun x hx y => ?_, fun i j hij x hx he => ?_⟩
    · rw [← (hinj x).encard_image, ← hset x y hx]
      exact h.encard_le_two _
    · have hz : ((i, x), j, x) ∈ discDoublePoints fun i x => graphTube φ i (x, 0) :=
        mem_discDoublePoints_graphTube.2 ⟨hij, rfl, hx, he⟩
      refine ⟨mem_ball_zero_iff.1 (h.mem_ball _ hz), fun hd => ?_⟩
      obtain ⟨u, v, huv⟩ := h.transverse _ hz (0, 1)
      have h1 : ((u, 0 + deriv (φ i) x * u) : ℂ × ℂ) + (v, 0 + deriv (φ j) x * v) = (0, 1) :=
        (congrArg₂ (fun a b : ℂ × ℂ => a + b) (mfderiv_graphTube (hφ i) (x, 0) (u, 0)).symm
          (mfderiv_graphTube (hφ j) (x, 0) (v, 0)).symm).trans huv
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      rw [← hd] at h3
      refine zero_ne_one (α := ℂ) ?_
      linear_combination h3 - deriv (φ i) x * h2
  · rintro ⟨h1, h2⟩
    refine ⟨isOpen_univ, subset_univ _, fun i => (contMDiff_graphTube (hφ i)).contMDiffOn,
      fun i p _ => bijective_mfderiv_graphTube (hφ i) p, locallyFinite_of_finite _, fun y => ?_,
      fun z hz => ?_, fun z hz w => ?_⟩
    · by_cases hy : ‖y.1‖ ≤ 1
      · rw [show y = (y.1, y.2) from rfl, hset _ _ hy, (hinj _).encard_image]
        exact h1 _ hy _
      · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => hy ?_)).le.trans zero_le
        rw [← congrArg Prod.fst hp.2]
        exact mem_closedBall_zero_iff.1 hp.1
    · obtain ⟨hne, -, hle, he⟩ := mem_discDoublePoints_graphTube.1 hz
      exact mem_ball_zero_iff.2 (h2 _ _ hne _ hle he).1
    · obtain ⟨hne, hxy, hle, he⟩ := mem_discDoublePoints_graphTube.1 hz
      refine exists_mfderiv_graphTube_add (hφ _) (hφ _) ?_ w
      rw [← hxy]
      exact (h2 _ _ hne _ hle he).2

/-- Two lines through the origin are in general position. -/
theorem isGenericDiscFamily_lines :
    IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (b : Bool) x => if b then x else 0) univ := by
  refine (isGenericDiscFamily_graphTube_iff fun b => by cases b <;> simp).2 ⟨fun x _ y => ?_, ?_⟩
  · refine (encard_le_encard (subset_univ _)).trans ?_
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    rfl
  · rintro (_ | _) (_ | _) hij x - he <;> simp_all [eq_comm]

/-- The only double point of the two lines is the origin, in both orders. -/
theorem discDoublePoints_lines :
    discDoublePoints (fun b x => graphTube (fun (b : Bool) x => if b then x else 0) b (x, 0)) =
      {((false, 0), true, 0), ((true, 0), false, 0)} := by
  ext ⟨⟨i, x⟩, j, y⟩
  rw [mem_discDoublePoints_graphTube]
  cases i <;> cases j <;> simp <;> grind [norm_zero]

/-- Three lines through the origin have a triple point. -/
theorem not_isGenericDiscFamily_three_lines :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (k : Fin 3) x => (k : ℂ) * x) univ := by
  intro h
  have h1 := ((isGenericDiscFamily_graphTube_iff fun k => by fun_prop).1 h).1 0 (by simp) 0
  norm_num [encard_univ] at h1

/-- A line and a parabola tangent to it are not transverse. -/
theorem not_isGenericDiscFamily_tangent :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (b : Bool) x => if b then x ^ 2 else 0)
      univ := by
  intro h
  have h1 := ((isGenericDiscFamily_graphTube_iff fun b => by cases b <;> simp).1 h).2 true false
    (by simp) 0 (by simp) (by simp)
  simp at h1

/-- Two lines that meet over the unit circle are not in general position. -/
theorem not_isGenericDiscFamily_circle :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (b : Bool) x => if b then x - 1 else 0)
      univ := by
  intro h
  have h1 := ((isGenericDiscFamily_graphTube_iff fun b => by cases b <;> simp).1 h).2 true false
    (by simp) 1 (by simp) (by simp)
  simp at h1

/-- **Parallel discs** are in general position when they are different and do not accumulate. -/
theorem isGenericDiscFamily_parallel_iff {c : ι → ℂ} :
    IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun i _ => c i) univ ↔
      Injective c ∧ LocallyFinite fun i => ({c i} : Set ℂ) := by
  have hφ : ∀ i, Differentiable ℂ fun _ : ℂ => c i := fun i => differentiable_const _
  constructor
  · refine fun h => ⟨fun i j hij => ?_, fun y => ?_⟩
    · by_contra hne
      have h1 := h.mem_ball ((i, 1), j, 1)
        (mem_discDoublePoints_graphTube.2 ⟨hne, rfl, by simp, hij⟩)
      simp at h1
    · obtain ⟨t, ht, hfin⟩ := h.locallyFinite (0, y)
      refine ⟨_, (Continuous.prodMk_right (0 : ℂ)).continuousAt.preimage_mem_nhds ht,
        hfin.subset ?_⟩
      rintro i ⟨_, rfl : _ = c i, hi⟩
      exact ⟨(0, c i), ⟨0, by simp, by simp [graphTube]⟩, hi⟩
  · rintro ⟨hc, hfin⟩
    have hz : ∀ z, z ∉ discDoublePoints fun i x => graphTube (fun i _ => c i) i (x, 0) := by
      intro z hz
      have h1 := mem_discDoublePoints_graphTube.1 hz
      exact h1.1 (hc h1.2.2.2)
    refine ⟨isOpen_univ, subset_univ _, fun i => (contMDiff_graphTube (hφ i)).contMDiffOn,
      fun i p _ => bijective_mfderiv_graphTube (hφ i) p, ?_, fun y => ?_,
      fun z h => absurd h (hz z), fun z h => absurd h (hz z)⟩
    · refine (hfin.preimage_continuous (continuous_snd (X := ℂ))).subset fun i => ?_
      rintro _ ⟨x, -, rfl⟩
      simp [graphTube]
    · refine (encard_le_one_iff.2 fun p q hp hq => by_contra fun hne => ?_).trans one_le_two
      exact hz (p, q) ⟨hne, hp.1, hq.1, hp.2.trans hq.2.symm⟩

/-- Parallel discs that accumulate are excluded. -/
theorem not_isGenericDiscFamily_accumulating :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (n : ℕ) _ => 1 / ((n : ℂ) + 1)) univ := by
  intro h
  obtain ⟨t, ht, hfin⟩ := (isGenericDiscFamily_parallel_iff.1 h).2 0
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).eventually ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  exact (Ici_infinite N) (hfin.subset fun n hn => ⟨_, rfl, hN n hn⟩)

section Thickenings

variable {E EM HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup EM]
  [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
  [ChartedSpace HM M] {F F' : ι → E × E → M} {U U' : Set (E × E)}

/-- The differential of a thickened disc is along the disc that of the disc. -/
theorem mfderiv_disc (hU : IsOpen U) (hD : closedBall 0 1 ×ˢ {0} ⊆ U)
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, E × E) IM ∞ (F i) U) (i : ι) {x : E} (hx : x ∈ closedBall 0 1)
    (u : E) : mfderiv 𝓘(ℝ, E) IM (fun x => F i (x, 0)) x u =
      mfderiv 𝓘(ℝ, E × E) IM (F i) (x, 0) (u, 0) := by
  have h1 := ((hs i).contMDiffAt (hU.mem_nhds (hD (mk_mem_prod hx rfl)))).mdifferentiableAt
    (by simp)
  have h2 := h1.hasMFDerivAt.comp x (ContinuousLinearMap.inl ℝ E E).hasFDerivAt.hasMFDerivAt
  exact congrArg (fun L => L u) h2.mfderiv

/-- **Thickenings.**  General position is a property of the discs: if a family is in general
position, then so is every other thickening of its discs. -/
theorem isGenericDiscFamily_of_eq (h : IsGenericDiscFamily IM F U) (hU : IsOpen U')
    (hD : closedBall 0 1 ×ˢ {0} ⊆ U') (hs : ∀ i, ContMDiffOn 𝓘(ℝ, E × E) IM ∞ (F' i) U')
    (hb : ∀ i, ∀ p ∈ U', Bijective (mfderiv 𝓘(ℝ, E × E) IM (F' i) p))
    (he : ∀ i, ∀ x ∈ closedBall 0 1, F' i (x, 0) = F i (x, 0)) : IsGenericDiscFamily IM F' U' := by
  have hz : ∀ z ∈ discDoublePoints fun i x => F' i (x, 0),
      z ∈ discDoublePoints fun i x => F i (x, 0) := fun z hz =>
    ⟨hz.1, hz.2.1, hz.2.2.1, (he _ _ hz.2.1).symm.trans (hz.2.2.2.trans (he _ _ hz.2.2.1))⟩
  have hd : ∀ i, ∀ x ∈ ball 0 1, ∀ u : E,
      (show EM from mfderiv 𝓘(ℝ, E × E) IM (F' i) (x, 0) (u, 0)) =
        (show EM from mfderiv 𝓘(ℝ, E × E) IM (F i) (x, 0) (u, 0)) := fun i x hx u => by
    have h1 : (fun x => F' i (x, 0)) =ᶠ[nhds x] fun x => F i (x, 0) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy =>
        he i y (ball_subset_closedBall hy)
    refine (mfderiv_disc hU hD hs i (ball_subset_closedBall hx) u).symm.trans (Eq.trans ?_
      (mfderiv_disc h.isOpen h.disc_subset h.contMDiffOn i (ball_subset_closedBall hx) u))
    exact congrArg (fun L : E →L[ℝ] EM => L u) h1.mfderiv_eq
  refine ⟨hU, hD, hs, hb, h.locallyFinite.subset fun i => ?_, fun y => ?_,
    fun z h1 => h.mem_ball z (hz z h1), fun z h1 w => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (he i x hx).symm⟩
  · refine (encard_le_encard fun p hp => ?_).trans (h.encard_le_two y)
    exact ⟨hp.1, (he _ _ hp.1).symm.trans hp.2⟩
  · have h2 := hz z h1
    obtain ⟨u, v, huv⟩ := h.transverse z h2 w
    exact ⟨u, v, (congrArg₂ (fun a b : EM => a + b) (hd _ _ (h.mem_ball z h2) u)
      (hd _ _ (h.mem_ball z.swap ⟨h2.1.symm, h2.2.2.1, h2.2.1, h2.2.2.2.symm⟩) v)).trans huv⟩

/-- The thickened discs lie in the interior of the manifold. -/
theorem isInteriorPoint_of_isGenericDiscFamily (h : IsGenericDiscFamily IM F U) (i : ι) {p : E × E}
    (hp : p ∈ U) : IM.IsInteriorPoint (F i p) :=
  (((h.contMDiffOn i).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv (h.bijective_mfderiv i p hp).2
      BoundarylessManifold.isInteriorPoint

omit [NormedSpace ℝ E] [TopologicalSpace M] in
/-- The double points are symmetric in their two preimages. -/
theorem swap_mem_discDoublePoints {f : ι → E → M} {z : (ι × E) × ι × E}
    (hz : z ∈ discDoublePoints f) : z.swap ∈ discDoublePoints f :=
  ⟨hz.1.symm, hz.2.2.1, hz.2.1, hz.2.2.2.symm⟩

/-- **Finitely many double points.**  Finitely many discs in general position in a 4-manifold have
only finitely many double points. -/
theorem finite_discDoublePoints [Finite ι] [T2Space M] [IsManifold IM ∞ M] {F : ι → ℂ × ℂ → M}
    {U : Set (ℂ × ℂ)} (h : IsGenericDiscFamily IM F U) :
    (discDoublePoints fun i x => F i (x, 0)).Finite :=
  finite_setOf_crossing h.isOpen h.disc_subset h.contMDiffOn h.bijective_mfderiv (fun _ => Iff.rfl)
    h.transverse

end Thickenings

attribute [local instance] FieldTheoryResults.RTDefect.sigmaChartedSpace in
/-- **Surfaces.**  In a 4-manifold with boundary thickened discs are in general position exactly
when the discs are locally finite, the map of their disjoint union has only transverse double
points, and they do not meet on their boundary circles. -/
theorem isGenericDiscFamily_iff_hasTransverseDoublePointsOn {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    {F : ι → E × E → M} {U : Set (E × E)} (hU : IsOpen U) (hD : closedBall 0 1 ×ˢ {0} ⊆ U)
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, E × E) (𝓡∂ 4) ∞ (F i) U)
    (hb : ∀ i, ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, E × E) (𝓡∂ 4) (F i) p)) :
    IsGenericDiscFamily (𝓡∂ 4) F U ↔
      (LocallyFinite fun i => (fun x => F i (x, 0)) '' closedBall 0 1) ∧
      Manifold.HasTransverseDoublePointsOn 𝓘(ℝ, E) (fun x : Σ _ : ι, E => F x.1 (x.2, 0))
        {x | x.2 ∈ closedBall 0 1} ∧
      ∀ i j, ∀ x ∈ sphere 0 1, ∀ y ∈ closedBall 0 1, F i (x, 0) = F j (y, 0) → i = j ∧ x = y := by
  have hcard : ∀ y, {x : Σ _ : ι, E | x.2 ∈ closedBall 0 1 ∧ F x.1 (x.2, 0) = y}.encard =
      {p : ι × E | p.2 ∈ closedBall 0 1 ∧ F p.1 (p.2, 0) = y}.encard := fun y => by
    rw [← (Equiv.sigmaEquivProd ι E).injective.encard_image]
    congr 1
    ext ⟨i, x⟩
    simp
  have htr : ∀ (i j : ι), ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      Surjective (Manifold.sumDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝓡∂ 4) (fun x => F i (x, 0))
        (fun x => F j (x, 0)) x y) ↔ ∀ w : EuclideanSpace ℝ (Fin 4), ∃ u v : E,
          (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, E × E) (𝓡∂ 4) (F i) (x, 0) (u, 0)) +
          (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, E × E) (𝓡∂ 4) (F j) (y, 0) (v, 0)) =
            w := fun i j x hx y hy => by
    have h1 : ∀ u v : E, Manifold.sumDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (𝓡∂ 4) (fun x => F i (x, 0))
        (fun x => F j (x, 0)) x y (u, v) =
        (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, E × E) (𝓡∂ 4) (F i) (x, 0) (u, 0)) +
        (show EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ, E × E) (𝓡∂ 4) (F j) (y, 0) (v, 0)) :=
      fun u v => congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b)
        (mfderiv_disc hU hD hs i hx u) (mfderiv_disc hU hD hs j hy v)
    exact ⟨fun h w => (h w).elim fun p hp => ⟨p.1, p.2, (h1 p.1 p.2).symm.trans hp⟩,
      fun h w => (h w).elim fun u hu => hu.elim fun v huv => ⟨(u, v), (h1 u v).trans huv⟩⟩
  rw [Links.FourManifold.hasTransverseDoublePointsOn_sigma_iff (f := fun i (x : E) => F i (x, 0))]
  constructor
  · refine fun h => ⟨h.locallyFinite, ⟨fun y => (hcard y).trans_le (h.encard_le_two y),
      fun x hx y hy hne he => (htr _ _ _ hx _ hy).2 (h.transverse ((x.1, x.2), y.1, y.2)
        ⟨fun h' => hne ((Equiv.sigmaEquivProd ι E).injective h'), hx, hy, he⟩)⟩,
      fun i j x hx y hy he => by_contra fun hne => ?_⟩
    have h1 := h.mem_ball ((i, x), j, y)
      ⟨fun h' => hne (Prod.mk.inj h'), sphere_subset_closedBall hx, hy, he⟩
    rw [mem_ball_zero_iff] at h1
    exact h1.ne (mem_sphere_zero_iff_norm.1 hx)
  · rintro ⟨hfin, h, hbd⟩
    refine ⟨hU, hD, hs, hb, hfin, fun y => (hcard y).symm.trans_le (h.1 y),
      fun z hz => ?_, fun z hz => (htr _ _ _ hz.2.1 _ hz.2.2.1).1 (h.2 ⟨z.1.1, z.1.2⟩
        hz.2.1 ⟨z.2.1, z.2.2⟩ hz.2.2.1 (fun h' => hz.1 (congrArg (Equiv.sigmaEquivProd ι E) h'))
        hz.2.2.2)⟩
    by_contra hlt
    have h1 : z.1.2 ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.1 hz.2.1) (not_lt.1 fun h' =>
        hlt (mem_ball_zero_iff.2 h'))
    obtain ⟨h2, h3⟩ := hbd _ _ _ h1 _ hz.2.2.1 hz.2.2.2
    exact hz.1 (Prod.ext h2 h3)

/-- Two lines are in general position also when their thickenings induce opposite orientations. -/
theorem isGenericDiscFamily_reversedLines :
    IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (fun b => reversedLines b) univ :=
  isGenericDiscFamily_of_eq isGenericDiscFamily_lines isOpen_univ (subset_univ _)
    (fun b => (reversedLines b).contDiff.contMDiff.contMDiffOn)
    (fun b p _ => by
      rw [mfderiv_reversedLines]
      exact (reversedLines b).bijective)
    fun b x _ => reversedLines_zero b x

/-- A disc that takes no value but at a point and perhaps at its negative has no triple points. -/
theorem encard_le_two_of_eq_or_eq_neg {X : Type*} {f : ℂ → X}
    (h : ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, f x = f y → y = x ∨ y = -x) (w : X) :
    {p : Unit × ℂ | p.2 ∈ closedBall 0 1 ∧ f p.2 = w}.encard ≤ 2 := by
  rcases eq_empty_or_nonempty {p : Unit × ℂ | p.2 ∈ closedBall 0 1 ∧ f p.2 = w} with h0 | ⟨p, hp⟩
  · rw [h0]
    simp
  · refine (encard_le_encard (t := {p, ((), -p.2)}) fun q hq => ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
    exact (h _ hp.1 _ hq.1 (hp.2.trans hq.2.symm)).imp (Prod.ext rfl) (Prod.ext rfl)

/-- The double points of the nodal cubic: it crosses itself once, at `1 / 2` and `-1 / 2`. -/
theorem discDoublePoints_nodalTube : discDoublePoints (fun (_ : Unit) x => nodalTube (x, 0)) =
    {(((), 1 / 2), (), -1 / 2), (((), -1 / 2), (), 1 / 2)} := by
  ext ⟨⟨i, x⟩, j, y⟩
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, true_and]
  constructor
  · exact fun hz => (nodalTube_eq_iff fun h => hz.1 (Prod.ext rfl h)).1 hz.2.2.2
  · intro h
    have hne : x ≠ y := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    refine ⟨fun h' => hne (congrArg Prod.snd h'), ?_, ?_, (nodalTube_eq_iff hne).2 h⟩ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- A disc that crosses itself once, the nodal cubic, is in general position. -/
theorem isGenericDiscFamily_nodalTube :
    IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (fun _ : Unit => nodalTube) (univ ×ˢ ball 0 (1 / 24)) := by
  have hz : ∀ z ∈ discDoublePoints fun (_ : Unit) x => nodalTube (x, 0),
      z.1.2 = 1 / 2 ∧ z.2.2 = -1 / 2 ∨ z.1.2 = -1 / 2 ∧ z.2.2 = 1 / 2 := fun z hz =>
    (nodalTube_eq_iff fun h => hz.1 (Prod.ext rfl h)).1 hz.2.2.2
  refine ⟨isOpen_univ.prod isOpen_ball, ?_, fun _ => contDiff_nodalTube.contMDiff.contMDiffOn,
    fun _ p hp => bijective_mfderiv_nodalTube hp.2, locallyFinite_of_finite _,
    encard_le_two_of_eq_or_eq_neg (f := fun x => nodalTube (x, 0)) fun x _ y _ he => ?_,
    fun z h => ?_, fun z h => exists_mfderiv_nodalTube_add (hz z h)⟩
  · rintro ⟨x, v⟩ ⟨-, rfl : v = 0⟩
    exact ⟨trivial, mem_ball_self (by norm_num)⟩
  · by_cases hne : x = y
    · exact Or.inl hne.symm
    · right
      rcases (nodalTube_eq_iff hne).1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases hz z h with h1 | h1 <;> rw [h1.1] <;> norm_num

/-- In the product of the Möbius band and the plane, which is not orientable, a disc that crosses
itself once along a loop around the band is in general position. -/
theorem isGenericDiscFamily_moebiusTube :
    IsGenericDiscFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (fun _ : Unit => moebiusTube) univ := by
  have hz : ∀ z ∈ discDoublePoints fun (_ : Unit) x => moebiusTube (x, 0),
      z.1.2 = (2 / 3 : ℝ) ∧ z.2.2 = (-2 / 3 : ℝ) ∨ z.1.2 = (-2 / 3 : ℝ) ∧ z.2.2 = (2 / 3 : ℝ) :=
    fun z hz => (moebiusTube_eq_iff (mem_closedBall_zero_iff.1 hz.2.1)
      fun h => hz.1 (Prod.ext rfl h)).1 hz.2.2.2
  refine ⟨isOpen_univ, subset_univ _, fun _ => contMDiff_moebiusTube.contMDiffOn,
    fun _ p _ => bijective_mfderiv_moebiusTube p, locallyFinite_of_finite _,
    encard_le_two_of_eq_or_eq_neg (f := fun x => moebiusTube (x, 0)) fun x hx y _ he => ?_,
    fun z h => ?_, fun z h => exists_moebiusTube_add (hz z h)⟩
  · by_cases hne : x = y
    · exact Or.inl hne.symm
    · right
      rcases (moebiusTube_eq_iff (mem_closedBall_zero_iff.1 hx) hne).1 he with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases hz z h with h1 | h1 <;> rw [h1.1, mem_ball_zero_iff, Complex.norm_real] <;> norm_num

/-- At the double point of this disc the thickenings of the two sheets induce opposite
orientations. -/
theorem exists_discDoublePoints_moebiusTube_det_neg :
    ∃ z ∈ discDoublePoints fun (_ : Unit) x => moebiusTube (x, 0), ∀ L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ,
      (∀ v, (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
          moebiusTube (z.2.2, 0) v) =
        (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
          moebiusTube (z.1.2, 0) (L v))) → LinearMap.det L < 0 := by
  have h1 : ∀ r : ℝ, |r| ≤ 1 → (r : ℂ) ∈ closedBall (0 : ℂ) 1 := fun r hr => by
    rwa [mem_closedBall_zero_iff, Complex.norm_real]
  have hx := h1 (2 / 3) (by norm_num [abs_le])
  have hne : ((2 / 3 : ℝ) : ℂ) ≠ ((-2 / 3 : ℝ) : ℂ) := by
    rw [ne_eq, Complex.ofReal_inj]
    norm_num
  exact ⟨(((), (2 / 3 : ℝ)), (), (-2 / 3 : ℝ)), ⟨fun h => hne (congrArg Prod.snd h), hx,
    h1 _ (by norm_num [abs_le]), (moebiusTube_eq_iff (mem_closedBall_zero_iff.1 hx) hne).2
      (Or.inl ⟨rfl, rfl⟩)⟩, fun L hL => det_neg_of_moebiusTube hL⟩

/-- A disc that is differentiable, but not smooth, is excluded. -/
theorem not_isGenericDiscFamily_kink :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (fun _ : Unit => kinkTube) univ := by
  intro h
  refine not_contDiff_abs_mul_self ?_
  have h2 := (contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (h.contMDiffOn ()))).comp
    (Complex.ofRealCLM.contDiff.prodMk (contDiff_const (c := (0 : ℂ))))
  have h3 := (Complex.reCLM.contDiff.comp (contDiff_snd.comp h2)).of_le
    (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
  simpa [Function.comp_def, kinkTube] using h3

/-- A disc that is not immersed is excluded. -/
theorem not_isGenericDiscFamily_flat :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (fun (_ : Unit) p => ((p.1, 0) : ℂ × ℂ)) univ := by
  intro h
  have h1 := (h.bijective_mfderiv () 0 trivial).1
  have h2 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun p : ℂ × ℂ => ((p.1, 0) : ℂ × ℂ)) 0 =
      (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (0 : ℂ × ℂ →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).fderiv
  have h3 := @h1 ((0, 1) : ℂ × ℂ) ((0, 0) : ℂ × ℂ) (by rw [h2]; rfl)
  exact one_ne_zero (congrArg Prod.snd h3)

/-- The domain has to be open. -/
theorem not_isGenericDiscFamily_disc :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (_ : Unit) _ => 0)
      (closedBall 0 1 ×ˢ {0}) := by
  intro h
  have h1 : IsOpen ((fun y : ℂ => ((0, y) : ℂ × ℂ)) ⁻¹' (closedBall 0 1 ×ˢ {0})) :=
    h.isOpen.preimage (by fun_prop)
  rw [show (fun y : ℂ => ((0, y) : ℂ × ℂ)) ⁻¹' (closedBall 0 1 ×ˢ {0}) = {0} by ext; simp] at h1
  exact not_isOpen_singleton _ h1

/-- The domain has to contain the disc. -/
theorem not_isGenericDiscFamily_empty :
    ¬ IsGenericDiscFamily 𝓘(ℝ, ℂ × ℂ) (graphTube fun (_ : Unit) _ => 0) ∅ :=
  fun h => h.disc_subset (mk_mem_prod (mem_closedBall_self zero_le_one) rfl)

end Sanity
end Published3.FourManifold
