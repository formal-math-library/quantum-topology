/-
Tests for normal curves on a triangulated surface.
-/
import Canon.Published2.EmbeddedCurve
import Canon.Published2.NormalCurve.Basic
import Canon.Lemmas.Links2.NormalCurve.LevelSystem
import Canon.QuantumTrace.SLn.Monodromy
import Canon.Surface.SmoothMulticurve
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for normal curves

* Systems of curves: finitely many subsets of a surface are the curves of a system exactly when they
  are disjoint smooth simple closed curves, and the smooth multicurves of the library are the unions
  of the systems in which no curve bounds a disc.  A curve does not occur twice, nor is it run
  through twice in one period.  In a vector space the systems are the finite systems of embedded
  curves without lines.
* The once-punctured torus, cut into two triangles by the meridian, the longitude and a diagonal:
  curves parallel to the meridian form a normal system.  A small circle about a point of the
  longitude is transverse and meets an edge, but has a turn-back; a small circle inside a face has
  no turn-back and is transverse, but meets no edge; a closed curve tangent to the longitude is not
  transverse.
* The tight loops of the library, which have an itinerary of left and right turns, have no
  turn-back.
-/

namespace Published2.NormalCurve.BasicSanity

open scoped Manifold ContDiff Topology
open Set Real

section CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ι : Type*}

/-- The curves of a system are smooth simple closed curves, as subsets. -/
theorem isSmoothSimpleClosedCurve_range [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {γ : ι → ℝ → S}
    (h : IsCurveSystem (𝓡∂ 2) γ) (i : ι) : Surface.IsSmoothSimpleClosedCurve (range (γ i)) := by
  refine ⟨γ i, h.contMDiff i, h.periodic i, fun t => ?_,
    fun t t' ht => (h.eq_of_apply_eq i i t t' ht).2, h.isInteriorPoint i, rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun (a : ℝ) ha => ?_
  by_contra h0
  refine h.velocity_ne_zero i t ?_
  have e : a⁻¹ • a = (1 : ℝ) := inv_mul_cancel₀ h0
  have h1 := (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t).map_smul a⁻¹ a
  rw [ha, smul_zero] at h1
  exact (congrArg (fun v : ℝ => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t v) e).symm.trans h1

/-- **Which subsets are the curves of a system**: finitely many subsets of the surface are the
images of the curves of a system exactly when they are disjoint smooth simple closed curves. -/
theorem exists_isCurveSystem_iff [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [Finite ι] (c : ι → Set S) :
    (∃ γ : ι → ℝ → S, IsCurveSystem (𝓡∂ 2) γ ∧ ∀ i, range (γ i) = c i) ↔
      (∀ i, Surface.IsSmoothSimpleClosedCurve (c i)) ∧ Pairwise (Function.onFun Disjoint c) := by
  constructor
  · rintro ⟨γ, h, hc⟩
    refine ⟨fun i => hc i ▸ isSmoothSimpleClosedCurve_range h i, fun i j hij => ?_⟩
    rw [Function.onFun, ← hc i, ← hc j, disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (h.eq_of_apply_eq i j s t ht.symm).1
  · rintro ⟨h, hd⟩
    choose γ hγ using h
    refine ⟨γ, ⟨‹_›, fun i => (hγ i).1, fun i => (hγ i).2.1, fun i t h0 => ?_,
      fun i => (hγ i).2.2.2.2.1, fun i j s t hst => ?_⟩, fun i => (hγ i).2.2.2.2.2⟩
    · exact one_ne_zero (α := ℝ) ((hγ i).2.2.1 t (h0.trans (map_zero _).symm))
    · obtain rfl : i = j := by
        by_contra hij
        have hi : γ i s ∈ c i := (hγ i).2.2.2.2.2 ▸ mem_range_self s
        have hj : γ i s ∈ c j := hst ▸ (hγ j).2.2.2.2.2 ▸ mem_range_self t
        exact disjoint_left.1 (hd hij) hi hj
      exact ⟨rfl, (hγ i).2.2.2.1 s t hst⟩

/-- **Curves in a vector space**: a system of closed curves is the same as a finite system of
embedded curves which all have the period one, so that none of them is a line. -/
theorem isCurveSystem_iff_embeddedCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ι → ℝ → V) : IsCurveSystem 𝓘(ℝ, V) γ ↔
      Finite ι ∧ EmbeddedCurve.IsCurveSystem (fun _ => 1) γ := by
  have hd (i : ι) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (γ i) t (1 : ℝ) = deriv (γ i) t :=
    congrArg (fun L : ℝ →L[ℝ] V => L 1) mfderiv_eq_fderiv
  constructor
  · intro h
    have := h.finite
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have (i : ι) : CompactSpace (AddCircle ((fun _ : ι => (1 : ℝ)) i)) :=
      inferInstanceAs (CompactSpace (AddCircle (1 : ℝ)))
    refine ⟨h.finite, fun i => (h.contMDiff i).contDiff, fun i t => hd i t ▸ h.velocity_ne_zero i t,
      h.periodic, Continuous.isClosedEmbedding ?_ ?_⟩
    · exact continuous_sigma fun i => (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
        (h.contMDiff i).continuous
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      induction x using QuotientAddGroup.induction_on with | H s
      induction y using QuotientAddGroup.induction_on with | H t
      obtain ⟨rfl, k, rfl⟩ := h.eq_of_apply_eq i j s t hxy
      refine congrArg (Sigma.mk i) (sub_eq_zero.1 ?_).symm
      rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun i => (h.contDiff i).contMDiff, h.periodic,
      fun i t => hd i t ▸ h.deriv_ne_zero i t, fun i t => BoundarylessManifold.isInteriorPoint,
      fun i j s t hst => ?_⟩
    have h1 := h.isClosedEmbedding.injective (a₁ := ⟨i, (s : AddCircle (1 : ℝ))⟩)
      (a₂ := ⟨j, (t : AddCircle (1 : ℝ))⟩) hst
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((AddCircle.coe_sub _ _ _).trans (sub_eq_zero.2 (eq_of_heq h2).symm))
    exact ⟨k, by rw [zsmul_one] at hk; rw [hk]; ring⟩

/-- **Smooth multicurves** are the unions of the systems in which no curve bounds a smooth disc. -/
theorem isSmoothMulticurve_iff [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] (C : Set S) :
    Surface.IsSmoothMulticurve C ↔ ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem (𝓡∂ 2) γ ∧
      (∀ i, ¬Surface.BoundsSmoothDisk (range (γ i))) ∧ C = ⋃ i, range (γ i) := by
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    obtain ⟨γ, hγ, hr⟩ := (exists_isCurveSystem_iff c).2 ⟨fun i => (hc i).1, hd⟩
    exact ⟨n, γ, hγ, fun i => hr i ▸ (hc i).2, iUnion_congr fun i => (hr i).symm⟩
  · rintro ⟨n, γ, hγ, hb, rfl⟩
    obtain ⟨h, hd⟩ := (exists_isCurveSystem_iff fun i => range (γ i)).1 ⟨γ, hγ, fun _ => rfl⟩
    exact ⟨n, _, fun i => ⟨h i, hb i⟩, hd, rfl⟩

end CurveSystem

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι : Type*}

/-- The empty system. -/
theorem isCurveSystem_of_isEmpty [IsEmpty ι] (γ : ι → ℝ → S) : IsCurveSystem I γ :=
  ⟨inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- The same curve does not occur twice in a system. -/
theorem not_isCurveSystem_of_eq {γ : ι → ℝ → S} {i j : ι} (hij : i ≠ j) (h : γ i = γ j) :
    ¬IsCurveSystem I γ := fun hγ => hij (hγ.eq_of_apply_eq i j 0 0 (congrFun h 0)).1

/-- A closed curve run through twice in one period is not simple. -/
theorem not_isCurveSystem_double {γ : ι → ℝ → S} (hγ : IsCurveSystem I γ) (i : ι) :
    ¬IsCurveSystem I fun (_ : Unit) t => γ i (2 * t) := by
  intro h
  obtain ⟨-, k, hk⟩ := h.eq_of_apply_eq () () 0 (1 / 2) (by
    simpa using (hγ.periodic i 0).symm)
  have h2 : (1 : ℝ) = (2 * k : ℤ) := by
    push_cast
    linarith
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

end General

section Return

open Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- Between two members of a finite sequence there is a step which contains a given number. -/
theorem exists_step {t : ℕ → ℝ} {m : ℝ} (h0 : t 0 ≤ m) : ∀ N, m < t N →
    ∃ i < N, t i ≤ m ∧ m < t (i + 1)
  | 0, h => absurd h (not_lt.2 h0)
  | N + 1, h => by
    by_cases hN : m < t N
    · obtain ⟨i, hi, h1⟩ := exists_step h0 N hN
      exact ⟨i, hi.trans N.lt_succ_self, h1⟩
    · exact ⟨N, N.lt_succ_self, not_lt.1 hN, h⟩

/-- **Tight loops** have no turn-backs: a closed curve with an itinerary of left and right turns
never leaves a face through the side by which it has entered. -/
theorem hasNoReturn_of_isTightLoop {α : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)}
    (h : T.IsTightLoop α l) : HasNoReturn T fun t => α (t : AddCircle (1 : ℝ)) := by
  obtain ⟨-, t, ζ, hL, hp⟩ := h
  rintro f k a b η ⟨hab, hη, hf, hpos, hka, hkb⟩
  set m := (a + b) / 2 with hm
  have hma : a < m := by linarith
  have hmb : m < b := by linarith
  obtain ⟨n, ⟨hn0, hn1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (one_pos (α := ℝ)) m (t 0)
  rw [← hL] at hn1
  obtain ⟨i, hi, h1, h2⟩ := exists_step hn0 _ hn1
  obtain ⟨-, hζ, -, hin, hen, hex, hfa, -, -⟩ := hp i hi
  have hper : ∀ s : ℝ, α ((s + n • (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = α (s : AddCircle (1 : ℝ)) :=
    fun s => by
      congr 1
      simp
  set c : ℝ := n • (1 : ℝ) with hc
  have hti : t i < t (i + 1) := h1.trans_lt h2
  -- a time of a cut is not inside the passage, and an end of the passage is not inside the piece
  have hcut : ∀ s ∈ Ioo a b, ∀ r ∈ Icc (t i) (t (i + 1)), s + c = r → r ∈ Ioo (t i) (t (i + 1)) ∧
      f = l[i].1 ∧ η s = ζ i r := by
    rintro s hs r hr rfl
    have h3 := T.eq_of_faceMap_eq_of_pos (hpos s hs)
      (((hf s (Ioo_subset_Icc_self hs)).trans (hper s).symm).trans (hfa _ hr).symm)
    refine ⟨⟨lt_of_le_of_ne hr.1 fun h4 => ?_, lt_of_le_of_ne hr.2 fun h4 => ?_⟩, h3⟩
    · have h5 := hpos s hs (l[i].2.1 + 2)
      rw [h3.2, ← h4, hen] at h5
      exact lt_irrefl _ h5
    · have h5 := hpos s hs (exitSide l[i].2.1 l[i].2.2 + 2)
      rw [h3.2, h4, hex] at h5
      exact lt_irrefl _ h5
  have hend : ∀ s ∈ Icc a b, (η s : Fin 3 → ℝ) (k + 2) = 0 → s + c ∉ Ioo (t i) (t (i + 1)) :=
    fun s hs h0 hr => by
      have h3 := T.eq_of_faceMap_eq_of_pos (hin _ hr)
        ((hfa _ (Ioo_subset_Icc_self hr)).trans ((hper s).trans (hf s hs).symm))
      have h4 := hin _ hr (k + 2)
      rw [h3.2, h0] at h4
      exact lt_irrefl _ h4
  have hm' := (hcut m ⟨hma, hmb⟩ (m + c) ⟨h1, h2.le⟩ rfl).1
  have ha : a + c = t i := by
    refine le_antisymm (not_lt.1 fun h3 => hend a (left_mem_Icc.2 hab.le) hka
      ⟨h3, by linarith⟩) (not_lt.1 fun h3 => ?_)
    exact lt_irrefl _ (hcut (t i - c) ⟨by linarith, by linarith [hm'.1]⟩ (t i) ⟨le_rfl, hti.le⟩
      (by ring)).1.1
  have hb : b + c = t (i + 1) := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) (not_lt.1 fun h3 => hend b (right_mem_Icc.2 hab.le)
      hkb ⟨by linarith, h3⟩)
    exact lt_irrefl _ (hcut (t (i + 1) - c) ⟨by linarith [hm'.2], by linarith⟩ (t (i + 1))
      ⟨hti.le, le_rfl⟩ (by ring)).1.2
  have heq : EqOn η (fun s => ζ i (s + c)) (Icc a b) := by
    rw [← closure_Ioo hab.ne]
    have hmaps : MapsTo (fun s => s + c) (Icc a b) (Icc (t i) (t (i + 1))) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine EqOn.of_subset_closure (s := Ioo a b) (t := closure (Ioo a b)) (fun s hs => ?_) ?_ ?_
      subset_closure subset_rfl
    · exact (hcut s hs (s + c) (hmaps (Ioo_subset_Icc_self hs)) rfl).2.2
    · rwa [closure_Ioo hab.ne]
    · rw [closure_Ioo hab.ne]
      exact hζ.comp (by fun_prop) hmaps
  have hA : η a = ζ i (t i) := (heq (left_mem_Icc.2 hab.le)).trans (by simp only [ha])
  have hB : η b = ζ i (t (i + 1)) := (heq (right_mem_Icc.2 hab.le)).trans (by simp only [hb])
  rw [hA] at hka
  rw [hB] at hkb
  have h3 := side_unique (ζ i (t i)).2 hka hen
  have h4 := side_unique (ζ i (t (i + 1))).2 hkb hex
  exact (by decide : ∀ (c : Fin 3) (left : Bool), c ≠ exitSide c left) l[i].2.1 l[i].2.2
    (h3.symm.trans h4)

end Return

section Torus

open Surface

attribute [local instance] finrank_real_complex_fact'

/-- Transverse curves on the punctured torus: a curve which never meets the meridian is transverse
to the triangulation if it is not tangent to the longitude and the diagonal. -/
theorem isTransverse_angleCurve {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t, Circle.exp (2 * π * v t) ≠ 1)
    (h1 : ∀ t, Circle.exp (2 * π * u t) = 1 → deriv u t ≠ 0)
    (h2 : ∀ t, Circle.exp (2 * π * u t) = Circle.exp (2 * π * v t) → deriv u t ≠ deriv v t) :
    IsTransverse ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus (angleCurve u v h) :=
  isTransverseAtB_angleCurve hu hv h h1 h2

/-- A curve parallel to the meridian has no turn-back: it passes through each of the two faces
from one side to another. -/
theorem hasNoReturn_level (c : Ioo (0 : ℝ) 1) :
    HasNoReturn IdealTriangulation.puncturedTorus (level c) :=
  NormalCurve.hasNoReturn_level c

/-- **A normal system**: finitely many curves parallel to the meridian at different heights, on
the once-punctured torus with its triangulation by the meridian, the longitude and the diagonal. -/
theorem isNormalSystem_level {ι : Type*} [Finite ι] {c : ι → Ioo (0 : ℝ) 1}
    (hc : Function.Injective c) :
    IsNormalSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus fun i => level (c i) :=
  NormalCurve.isNormalSystem_level hc

/-- **Infinitely many curves**: all the curves parallel to the meridian are simple and disjoint, but
they are no system. -/
theorem not_isCurveSystem_level : ¬IsCurveSystem ((𝓡 1).prod (𝓡 1)) level := fun h =>
  (Ioo_infinite (zero_lt_one (α := ℝ))) h.finite

/-- **A closed curve with a kink**: a simple closed curve on the cylinder which is differentiable
with a nonzero velocity, but is not smooth, is no system. -/
theorem not_isCurveSystem_kink :
    ¬IsCurveSystem ((𝓡 1).prod 𝓘(ℝ, ℝ)) fun _ : Unit => kink := fun h =>
  not_contMDiff_kink (h.contMDiff ())

/-- The small circles are simple closed curves. -/
theorem isCurveSystem_smallCircle (p : ℝ) (q : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsCurveSystem ((𝓡 1).prod (𝓡 1)) fun _ : Unit => smallCircle p q :=
  ⟨inferInstance, fun _ => contMDiff_smallCircle p q, fun _ => periodic_smallCircle p q,
    fun _ => velocity_smallCircle_ne_zero p q, fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun _ _ _ _ h => ⟨rfl, exists_int_of_smallCircle_eq p q h⟩⟩

/-- **A curve with turn-backs**: a small circle about a point of the longitude is a simple closed
curve which meets the longitude and is transverse to the triangulation, but it has turn-backs. -/
theorem smallCircle_return :
    IsTransverse ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
        (smallCircle 0 ⟨1 / 2, by norm_num⟩) ∧
      (∃ t e, smallCircle 0 ⟨1 / 2, by norm_num⟩ t ∈ IdealTriangulation.puncturedTorus.edgeSet e) ∧
      ¬HasNoReturn IdealTriangulation.puncturedTorus (smallCircle 0 ⟨1 / 2, by norm_num⟩) := by
  have hc := fun t => neg_one_le_cos (2 * π * t)
  have hc' := fun t => cos_le_one (2 * π * t)
  have hs := fun t => neg_one_le_sin (2 * π * t)
  have hs' := fun t => sin_le_one (2 * π * t)
  refine ⟨isTransverse_angleCurve (by fun_prop) (by fun_prop) _ (fun t h => ?_) fun t h => ?_,
    ⟨1 / 4, 1, ?_⟩, fun h => ?_⟩
  · rw [(hasDerivAt_smallCircle 0 (1 / 2) t).1.deriv]
    have h1 : (0 : ℝ) + cos (2 * π * t) / 8 = 0 :=
      eq_of_abs_sub_lt_one (by rw [h, mul_zero, Circle.exp_zero]) (by
        rw [abs_lt]
        constructor <;> linarith [hc t, hc' t])
    have h2 : sin (2 * π * t) ≠ 0 := fun h2 => by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h2, show cos (2 * π * t) = 0 by linarith] at this
      norm_num at this
    have := neg_ne_zero.2 h2
    positivity
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : 2 * π * (0 + cos (2 * π * t) / 8 - (1 / 2 + sin (2 * π * t) / 8) - m) = 0 := by
      linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have h3 : (-1 : ℝ) < m := by linarith [hc t, hs' t]
    have h4 : (m : ℝ) < 0 := by linarith [hc' t, hs t]
    have h5 : -1 < m := by exact_mod_cast h3
    have h6 : m < 0 := by exact_mod_cast h4
    omega
  · rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    change Circle.exp (2 * π * (0 + cos (2 * π * (1 / 4)) / 8)) = 1
    rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
    simp
  · have hm : ∀ t, ![1 - (1 / 2 + sin (2 * π * t) / 8), |cos (2 * π * t)| / 8,
        1 / 2 + sin (2 * π * t) / 8 - |cos (2 * π * t)| / 8] ∈ idealTriangle := fun t => by
      have h1 : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
      have h2 := abs_nonneg (cos (2 * π * t))
      refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩, fun i => ne_of_lt ?_⟩ <;>
        fin_cases i <;> simp <;> linarith [hs t, hs' t]
    refine h 1 2 (-1 / 4) (1 / 4) (fun t => ⟨_, hm t⟩) ⟨by norm_num, ?_, fun t ht => ?_,
      fun t ht i => ?_, ?_, ?_⟩
    · refine (Continuous.subtype_mk ?_ _).continuousOn
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    · have h1 : 0 ≤ cos (2 * π * t) := cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [ht.1, pi_pos]) (by nlinarith [ht.2, pi_pos])
      refine Subtype.ext ?_
      rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_one]
      refine Prod.ext ?_ ?_
      · change Circle.exp (2 * π * (|cos (2 * π * t)| / 8)) =
          Circle.exp (2 * π * (0 + cos (2 * π * t) / 8))
        rw [abs_of_nonneg h1, zero_add]
      · change Circle.exp (2 * π * (|cos (2 * π * t)| / 8 + (1 / 2 + sin (2 * π * t) / 8 -
          |cos (2 * π * t)| / 8))) = Circle.exp (2 * π * (1 / 2 + sin (2 * π * t) / 8))
        congr 1
        ring
    · have h1 : 0 < cos (2 * π * t) := cos_pos_of_mem_Ioo
        ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
      have h2 : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
      have h3 : 0 < |cos (2 * π * t)| := abs_pos.2 h1.ne'
      fin_cases i <;> simp <;> linarith [hs t, hs' t]
    · change |cos (2 * π * (-1 / 4))| / 8 = 0
      rw [show 2 * π * (-1 / 4) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
      simp
    · change |cos (2 * π * (1 / 4))| / 8 = 0
      rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
      simp

/-- **A curve inside a face**: it is transverse and has no turn-back, as it meets no edge. -/
theorem smallCircle_inside :
    IsTransverse ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
        (smallCircle (3 / 4) ⟨1 / 4, by norm_num⟩) ∧
      HasNoReturn IdealTriangulation.puncturedTorus (smallCircle (3 / 4) ⟨1 / 4, by norm_num⟩) :=
  ⟨fun e t h => absurd h (smallCircle_notMem t e), fun f k a _ η ⟨hab, _, hf, _, h, _⟩ =>
    smallCircle_notMem a _ ⟨f, k, η a, rfl, h, hf a (left_mem_Icc.2 hab.le)⟩⟩

/-- A curve inside a face is not normal. -/
theorem not_isNormalSystem_smallCircle :
    ¬IsNormalSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
      fun _ : Unit => smallCircle (3 / 4) ⟨1 / 4, by norm_num⟩ := fun h => by
  obtain ⟨t, e, ht⟩ := h.exists_mem_edgeSet ()
  exact smallCircle_notMem t e ht

/-- **A tangent curve**: the closed curve which touches the longitude at the time `0`, with the
velocity along the longitude, is not transverse to the triangulation. -/
theorem not_isTransverse_tangent (h : ∀ t, Circle.exp (2 * π * (1 / 2 + sin (2 * π * t) / 4)) ≠ 1) :
    ¬IsTransverse ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
      (angleCurve (fun t => 1 - cos (2 * π * t)) (fun t => 1 / 2 + sin (2 * π * t) / 4) h) := by
  intro hT
  let B : ℝ × ℝ → puncturedTorus := fun x =>
    ⟨(Circle.exp (2 * π * x.1), Circle.exp (2 * π * (1 / 2 + sin (2 * π * x.2) / 4))),
      fun e => h x.2 (congrArg Prod.snd e)⟩
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ B := by
    rw [Manifold.contMDiff_opens_iff]
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun x : ℝ × ℝ => Circle.exp (2 * π * x.1) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun x : ℝ × ℝ =>
        Circle.exp (2 * π * (1 / 2 + sin (2 * π * x.2) / 4)) :=
      contMDiff_circleExp.comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        2 * π * (1 / 2 + sin (2 * π * x.2) / 4)).contMDiff
    exact h1.prodMk h2
  have hmem : ∀ y, B (0, y) ∈ IdealTriangulation.puncturedTorus.edgeSet 1 := fun y => by
    rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    change Circle.exp (2 * π * 0) = 1
    rw [mul_zero, Circle.exp_zero]
  have h0 : angleCurve (fun t => 1 - cos (2 * π * t)) (fun t => 1 / 2 + sin (2 * π * t) / 4) h 0 =
      B (0, 0) := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change Circle.exp (2 * π * (1 - cos (2 * π * 0))) = Circle.exp (2 * π * 0)
    simp
  obtain ⟨U, hU, φ, hφ, hz, d, hd, hφd⟩ := hT 1 0 (h0 ▸ hmem 0)
  rw [h0] at hU
  have hG : DifferentiableAt ℝ (φ ∘ B) (0, 0) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact ((hφ.contMDiffAt hU).mdifferentiableAt (by simp)).comp (0, 0)
      (hB.mdifferentiable (by simp) (0, 0))
  have hv : HasDerivAt (fun y : ℝ => (φ ∘ B) (0, y)) (fderiv ℝ (φ ∘ B) (0, 0) (0, 1)) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_id (0 : ℝ)))
  have hv0 : HasDerivAt (fun y : ℝ => (φ ∘ B) (0, y)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have : ∀ᶠ y : ℝ in 𝓝 0, B (0, y) ∈ U :=
      (hB.continuous.comp (Continuous.prodMk_right 0)).continuousAt hU
    filter_upwards [this] with y hy
    exact (hz.le ⟨hmem y, hy⟩).2
  have hc : HasDerivAt (fun t : ℝ => (1 - cos (2 * π * t), t)) ((0 : ℝ), (1 : ℝ)) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id 0)
    have := ((HasDerivAt.cos ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)))).const_sub 1
    simpa using this
  have hγ : HasDerivAt ((φ ∘ B) ∘ fun t : ℝ => (1 - cos (2 * π * t), t))
      (fderiv ℝ (φ ∘ B) (0, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hG.hasFDerivAt) hc
  exact hd (hφd.unique hγ |>.trans (hv.unique hv0))

end Torus

end Published2.NormalCurve.BasicSanity
