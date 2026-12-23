/-
Tests for tangles transverse to an ideal triangulation.
-/
import Canon.Lemmas.Links2.NormalCurve.LevelSystem
import Canon.Lemmas.Links2.NormalCurve.VerticalLift
import Canon.Lemmas.Links2.TransverseTangle.Core
import Canon.Lemmas.Links2.TransverseTangle.FlatBands
import Canon.Lemmas.Links2.TransverseTangle.TangentArc
import Canon.Lemmas.Links2.TransverseTangle.TangentCurve
import Canon.Lemmas.Links2.TransverseTangle.TurningCurve
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Published2.TransverseTangle

/-!
# Tests for `Published2.TransverseTangle.IsTransverseTo` and `IsTransverse`

* Vertical transversality, which also asks for a vertical framing and distinct heights at the
  crossings, implies transversality.
* Every stated tangle of a smoothly triangulated surface is isotopic to one that is transverse to
  the triangulation.
* The end points of a tangle are not crossings: every tangle is transverse to the boundary.
* A tangle with vertical framing over a multicurve is transverse exactly when the multicurve is.
* No line along a band turns back: if a closed curve on a band lies over a member of the family, or
  a curve that enters and leaves the band by the same edge, the tangle is not transverse.  So a flat
  band that runs along a curve is not transverse to it.
* In the half-plane an arc that passes through a line twice is transverse to it, and an arc that
  touches the line is not.
* On the once-punctured torus the parallels of the meridian are transverse to the triangulation, and
  a circle that touches the longitude is not, with vertical and with flat framing. -/

namespace Published2.TransverseTangle.Sanity

open scoped Manifold ContDiff Topology
open Set Skein Surface NormalCurve

universe u v t

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : Set S} {L ι : Type*}

/-- **Vertically transverse tangles are transverse.** A tangle that is vertically transverse to all
the subsets `c k` at once is transverse to them. -/
theorem isTransverseTo_of_isJointlyVerticallyTransverse {c : ι → Set S}
    {K : StatedSurfaceTangle I S} (h : K.IsJointlyVerticallyTransverse c) : IsTransverseTo c K := by
  obtain ⟨n, m, b, a, σ, hp, hK, hc⟩ := h
  exact ⟨n, m, b, a, hp, congrArg Prod.fst hK, fun k =>
    ⟨fun i p hs hk => ((hc k).1 i p hs hk.1).2.2, fun j p hs hk => ((hc k).2.1 j p hs hk.1).2.2⟩⟩

/-- A tangle that is vertically transverse to one subset `c` is transverse to it. -/
theorem isTransverseTo_of_isVerticallyTransverse {c : Set S} {K : StatedSurfaceTangle I S}
    (h : K.IsVerticallyTransverse c) : IsTransverseTo (fun _ : Unit => c) K := by
  obtain ⟨n, m, b, a, σ, hp, hK, h1, h2, h3⟩ := h
  exact isTransverseTo_of_isJointlyVerticallyTransverse
    ⟨n, m, b, a, σ, hp, hK, fun _ => ⟨h1, h2, h3⟩⟩

omit [IsManifold I ∞ S] in
/-- **End points are not crossings.** Every tangle is transverse to the boundary of the surface. -/
theorem isTransverseTo_boundary (K : StatedTangle I X L) :
    IsTransverseTo (fun _ : Unit => I.boundary S) K := by
  obtain ⟨n, m, b, a, -, hp, hK, -⟩ := K.2
  exact ⟨n, m, b, a, hp, hK, fun _ =>
    ⟨fun _ _ _ h => absurd h.1 h.2, fun _ _ _ h => absurd h.1 h.2⟩⟩

/-- **Vertical framing over a multicurve.** A tangle with vertical framing over a multicurve `γ` is
transverse to the subsets `c k` exactly when each curve of `γ` is. -/
theorem isTransverseTo_iff_of_vertical [T2Space S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem I γ) {K : StatedTangle I X L}
    (hK : K.1.1 = bandSet fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1) (c : ι → Set S) :
    IsTransverseTo c K ↔ ∀ k i t, γ i t ∈ c k → IsTransverseAtB I (c k) (γ i) t := by
  have hb := hγ.isBandFamily_verticalBand
  constructor
  · rintro ⟨n', m, b, a, hp, hK', h⟩ k i t hk
    obtain ⟨j, s, -, τ, -, hτ⟩ := exists_core_eq hb hp.1 (hK.symm.trans hK') i t
    have hs' : (b j (s, 0)).1 = γ i t := congrArg Prod.fst hτ
    have hi : γ i t ∉ I.boundary S := by
      rw [← I.compl_interior]
      exact fun h => h (hγ.isInteriorPoint i t)
    have hcore : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => (b j (s, 0)).1 :=
      contMDiff_fst.comp ((hp.1.1.1 j).comp
        (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x, (0 : ℝ))).contMDiff)
    refine isTransverseAtB_of_mem_range (hγ.contMDiff i) (hγ.periodic i) (hγ.velocity_ne_zero i t)
      (fun x y h => (hγ.eq_of_apply_eq i i x y h).2) (hcore.mdifferentiable (by simp) s) ?_ hs'
      ((h k).1 j (s, 0) (by norm_num) (hs' ▸ ⟨hk, hi⟩))
    -- the other curves are closed sets which do not contain the point
    have hcl : IsClosed (⋃ l : {l : Fin n // l ≠ i}, range (γ l)) :=
      isClosed_iUnion_of_finite fun l =>
        ((hγ.periodic l).compact_of_continuous one_ne_zero (hγ.contMDiff l).continuous).isClosed
    have hn : (b j (s, 0)).1 ∉ ⋃ l : {l : Fin n // l ≠ i}, range (γ l) := by
      rw [hs', mem_iUnion]
      rintro ⟨l, x, hx⟩
      exact l.2 (hγ.eq_of_apply_eq l i x t hx).1
    filter_upwards [hcore.continuous.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hn)]
      with x hx
    obtain ⟨l, y, z, -, hl⟩ :
        b j (x, 0) ∈ bandSet fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1 := by
      rw [← hK, hK']
      exact Or.inl ⟨j, x, 0, by norm_num, rfl⟩
    have hl' : γ l y = (b j (x, 0)).1 := congrArg Prod.fst hl
    by_cases hli : l = i
    · exact hli ▸ ⟨y, hl'⟩
    · exact (hx (mem_iUnion.2 ⟨⟨l, hli⟩, y, hl'⟩)).elim
  · intro h
    refine ⟨n, 0, _, fun j => j.elim0, isTangleParam_of_isBandFamily hb X _, ?_, ?_⟩
    · rw [hK]
      exact (union_eq_left.2 (iUnion_subset fun j => j.elim0)).symm
    · exact fun k => ⟨fun i p _ hk => h k i p.1 hk.1, fun j => j.elim0⟩

/-- Such a tangle is transverse to the edges of an ideal triangulation exactly when each curve of
`γ` is a curve transverse to the triangulation. -/
theorem isTransverseTo_edgeSet_iff_of_vertical [T2Space S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem I γ) {K : StatedTangle I X L}
    (hK : K.1.1 = bandSet fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1) {F E : Type*}
    (T : IdealTriangulation S F E) :
    IsTransverseTo T.edgeSet K ↔ ∀ i, NormalCurve.IsTransverse I T (γ i) :=
  (isTransverseTo_iff_of_vertical hγ hK _).trans forall_comm

omit [IsManifold I ∞ S] in
/-- **A member of the family.** A tangle that is transverse to an ideal triangulation is transverse
to each of its interior edges. -/
theorem isTransverseTo_edgeSet {F E : Type*} {T : IdealTriangulation S F E} {K : StatedTangle I X L}
    (h : IsTransverse T K) {e : E} (he : T.IsInteriorEdge e) :
    IsTransverseTo (fun _ : Unit => T.edgeSet e) K := by
  obtain ⟨n, m, b, a, hp, hK, hc⟩ := h
  exact ⟨n, m, b, a, hp, hK, fun _ => hc ⟨e, he⟩⟩

/-- **No line turns back.** Let a curve on a closed band of the tangle lie over a member of the
family. If it is closed, or enters and leaves the band by the same edge, then the tangle is not
transverse to the family. -/
theorem not_isTransverseTo_of_curve [T2Space S] {n : ℕ} {b : Fin n → ℝ × ℝ → S × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {K : StatedTangle I X L} (hK : K.1.1 = bandSet b)
    {c : ι → Set S} {k : ι} {i : Fin n} {ζ : ℝ → ℝ × ℝ} {α β : ℝ} (hαβ : α < β)
    (hζ : ContinuousOn ζ (Icc α β)) (hd : ∀ u ∈ Ioo α β, ∃ v ≠ 0, HasDerivAt ζ v u)
    (hs : ∀ u ∈ Icc α β, |(ζ u).2| ≤ 1) (hc : ∀ u ∈ Ioo α β, (b i (ζ u)).1 ∈ c k)
    (hend : b i (ζ α) = b i (ζ β) ∨ (ζ α).2 = (ζ β).2 ∧ |(ζ α).2| = 1) :
    ¬ IsTransverseTo c K := by
  rintro ⟨n', m, b', a', hp, hK', h⟩
  obtain ⟨e, he⟩ := exists_equiv_band hb hp.1 (hK.symm.trans hK')
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_not_isTransverseAtB hb hp.1.1 (he i) hαβ hζ hd hs hc <| by
    rcases hend with hend | ⟨h1, h2⟩
    · rw [hend]
    · have h3 : ζ β = ((ζ β).1, (ζ α).2) := Prod.ext rfl h1.symm
      have h4 : ζ α = ((ζ α).1, (ζ α).2) := rfl
      rw [h3, h4]
      rcases (abs_eq zero_le_one).1 h2 with h2 | h2 <;> rw [h2] <;>
        rcases hb.bandHeight_edges hp.1.1 (he i) with h5 | h5 <;> simp [h5]
  refine hp3 ((h k).1 (e i) p (abs_le.1 hp1) ⟨hp2, ?_⟩)
  have h2 : b' (e i) p ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := hp.1.1.2.2.2.2 (e i) p.1 p.2 hp1
  rw [ModelWithCorners.interior_prod] at h2
  rw [← I.compl_interior]
  exact not_not_intro h2.1

/-- **A band that runs along a curve.** If the middle line of a closed band of the tangle lies over
a member of the family, then the tangle is not transverse to the family. -/
theorem not_isTransverseTo_of_core_mem [T2Space S] {n : ℕ} {b : Fin n → ℝ × ℝ → S × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {K : StatedTangle I X L} (hK : K.1.1 = bandSet b)
    {c : ι → Set S} {k : ι} {i : Fin n} (hc : ∀ t, (b i (t, 0)).1 ∈ c k) : ¬ IsTransverseTo c K :=
  not_isTransverseTo_of_curve hb hK (ζ := fun t => (t, 0)) zero_lt_one (by fun_prop)
    (fun u _ => ⟨(1, 0), by simp, (hasDerivAt_id u).prodMk (hasDerivAt_const u 0)⟩) (by simp)
    (fun u _ => hc u) (Or.inl (by simpa using (hb.2.1 i 0 0).symm))

end General

section Smooth

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}

/-- **Tangles can be made transverse.** Every stated tangle of a smoothly triangulated surface is
isotopic to a tangle that is transverse to the triangulation. -/
theorem exists_isotopicB_isTransverse {T : IdealTriangulation S F E} (h : T.IsSmooth (𝓡∂ 2) o)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧ IsTransverse T K' := by
  obtain ⟨K', h1, h2⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
  exact ⟨K', h1, isTransverseTo_of_isJointlyVerticallyTransverse h2⟩

/-- Example. The arc which runs from one face of a triangulated surface through an inner edge into
another face is transverse to this edge. -/
theorem isTransverseTo_arcTangle_crossCurve [Finite F] {side : F → Fin 3 → E} {f g : F}
    {k l : Fin 3} [hs : Fact (SideLeTwo side)] (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (h : IdealRealization.IsCrossing side f k g l) {h₀ h₁ r : ℝ} (hr : 0 < r)
    (hh : 2 * r < |h₀ - h₁|) (ε₁ ε₂ : ℤˣ) :
    IsTransverseTo
      (fun _ : Unit => (IdealTriangulation.ofSide side hsurj hs.out).edgeSet (side f k))
      (arcTangle (h.isTangleParam hr hh) ε₁ ε₂) :=
  isTransverseTo_of_isVerticallyTransverse
    (isVerticallyTransverse_arcTangle_crossCurve hsurj h hr hh ε₁ ε₂)

end Smooth

section HalfPlane

open Skein.HalfPlaneArc Skein.HalfPlaneBand

/-- Example. The arc of the half-plane that passes through the line `a = 1` at two points is
transverse to this line. -/
theorem isTransverseTo_line_big (ε₀ ε₁ : ℤˣ) :
    IsTransverseTo (fun _ : Unit => line) (big ε₀ ε₁) := by
  refine ⟨0, 1, fun i => i.elim0, fun _ => verticalBand (curve bigX 0 1) (fun u => u) (1 / 10),
    isTangleParam_arc _ contDiff_bigX bigX_nonneg bigX_eq_zero_iff one_ne_zero contDiff_id
      (by norm_num) (by norm_num),
    (bandSystemSet_eq_arcSet _ bigX 0 1 (fun u => u) (by norm_num)).symm, fun _ =>
    ⟨fun i => i.elim0, fun _ p hp hk => (verticalCrossing_bigX (p := p) _ (by norm_num) hk.1).2.2⟩⟩

/-- **Non-example.** The arc of the half-plane that touches the line `a = 1` at one point is not
transverse to this line. -/
theorem not_isTransverseTo_line_tangent (ε₀ ε₁ : ℤˣ) :
    ¬ IsTransverseTo (fun _ : Unit => line) (tangent ε₀ ε₁) := by
  rintro ⟨n, m, b, a, hp, hK, h⟩
  obtain ⟨j, t, ht, hl, hn⟩ := exists_core_not_isTransverseAtB hp hK.symm
  have hb : (a j (t, 0)).1 ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    have h1 : (a j (t, 0)).1.val 0 = 1 := hl
    rw [mem_boundary_iff, h1]
    norm_num
  exact hn ((h ()).2 j (t, 0) ⟨Ioo_subset_Icc_self ht, by norm_num⟩ ⟨hl, hb⟩)

end HalfPlane

section Torus

attribute [local instance] finrank_real_complex_fact'

/-- Example. On the once-punctured torus the framed link with vertical framing over finitely many
parallels of the meridian is transverse to the triangulation. -/
theorem exists_isTransverse_level {n : ℕ} {c : Fin n → Ioo (0 : ℝ) 1} (hc : Function.Injective c) :
    ∃ K : StatedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set puncturedTorus) Unit,
      K.1.1 = (bandSet fun i => verticalBand (level (c i)) (fun _ => (0 : ℝ)) 1) ∧
      IsTransverse IdealTriangulation.puncturedTorus K := by
  have h := isNormalSystem_level hc
  obtain ⟨K, hK⟩ := exists_statedTangle_of_isBandFamily h.toIsCurveSystem.isBandFamily_verticalBand
  exact ⟨K, hK, (isTransverseTo_iff_of_vertical h.toIsCurveSystem hK _).2 fun e i t =>
    h.isTransverse i e t⟩

/-- **Non-example.** On the once-punctured torus the framed link with vertical framing over a circle
that touches the longitude is not transverse to the triangulation. -/
theorem exists_not_isTransverse_smallCircle :
    ∃ K : StatedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set puncturedTorus) Unit,
      K.1.1 = (bandSet fun _ : Fin 1 =>
        verticalBand (smallCircle (1 / 8) ⟨1 / 2, by norm_num⟩) (fun _ => (0 : ℝ)) 1) ∧
      ¬ IsTransverse IdealTriangulation.puncturedTorus K := by
  have hγ := isCurveSystem_smallCircle (1 / 8) ⟨1 / 2, by norm_num⟩
  obtain ⟨K, hK⟩ := exists_statedTangle_of_isBandFamily hγ.isBandFamily_verticalBand
  have he : IdealTriangulation.puncturedTorus.IsInteriorEdge 1 := fun ⟨_, _, h⟩ =>
    absurd ((h (0, 1) rfl).trans (h (1, 2) rfl).symm) (by decide)
  exact ⟨K, hK, fun h => not_isTransverseAtB_smallCircle.2
    ((isTransverseTo_iff_of_vertical hγ hK _).1 h ⟨1, he⟩ 0 _ not_isTransverseAtB_smallCircle.1)⟩

/-- Example. On the once-punctured torus the framed link with flat framing around a parallel of the
meridian is transverse to the triangulation. -/
theorem exists_isTransverse_flatLevel :
    ∃ K : StatedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set puncturedTorus) Unit,
      K.1.1 = (bandSet fun _ : Fin 1 => flatLevel) ∧
      IsTransverse IdealTriangulation.puncturedTorus K := by
  obtain ⟨K, hK⟩ := exists_statedTangle_of_isBandFamily isBandFamily_flatLevel
  refine ⟨K, hK, 1, 0, fun _ => flatLevel, fun j => j.elim0,
    isTangleParam_of_isBandFamily isBandFamily_flatLevel _ _, ?_, fun e =>
    ⟨fun _ p _ hp => ?_, fun j => j.elim0⟩⟩
  · rw [hK]
    exact (union_eq_left.2 (iUnion_subset fun j => j.elim0)).symm
  · have h := isNormalSystem_level (c := fun _ : Fin 1 => flatHeight p.2)
      (Function.injective_of_subsingleton _)
    exact h.isTransverse 0 e p.1 hp.1

/-- **Non-example.** On the once-punctured torus the framed link with flat framing around a circle
that touches the longitude is not transverse to the triangulation. -/
theorem exists_not_isTransverse_flatCircle :
    ∃ K : StatedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set puncturedTorus) Unit,
      K.1.1 = (bandSet fun _ : Fin 1 => flatCircle) ∧
      ¬ IsTransverse IdealTriangulation.puncturedTorus K := by
  obtain ⟨K, hK⟩ := exists_statedTangle_of_isBandFamily isBandFamily_flatCircle
  have he : IdealTriangulation.puncturedTorus.IsInteriorEdge 1 := fun ⟨_, _, h⟩ =>
    absurd ((h (0, 1) rfl).trans (h (1, 2) rfl).symm) (by decide)
  -- the piece of the longitude on the band, seen from the centre of the circle
  have hcos : ∀ u ∈ Icc (-Real.arccos (2 / 3)) (Real.arccos (2 / 3)), 2 / 3 ≤ Real.cos u :=
    fun u hu => by
      rw [← Real.cos_abs u]
      refine le_trans (Real.cos_arccos (by norm_num) (by norm_num)).ge ?_
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (Real.arccos_le_pi _) (abs_le.2 hu)
  have hζ : ∀ u, Real.cos u ≠ 0 → HasDerivAt
      (fun u => (1 / 2 + u / (2 * Real.pi), 2 * ((Real.cos u)⁻¹ - 1)))
      (1 / (2 * Real.pi), 2 * (-(-Real.sin u) / Real.cos u ^ 2)) u := fun u hu =>
    (((hasDerivAt_id u).div_const _).const_add _).prodMk
      ((((Real.hasDerivAt_cos u).inv hu).sub_const 1).const_mul 2)
  have hne : ∀ u ∈ Icc (-Real.arccos (2 / 3)) (Real.arccos (2 / 3)), Real.cos u ≠ 0 :=
    fun u hu => by linarith [hcos u hu]
  have hpos : 0 < Real.arccos (2 / 3) := Real.arccos_pos.2 (by norm_num)
  refine ⟨K, hK, not_isTransverseTo_of_curve isBandFamily_flatCircle hK (k := ⟨1, he⟩) (i := 0)
    (neg_lt_self hpos) (fun u hu => (hζ u (hne u hu)).continuousAt.continuousWithinAt)
    (fun u hu => ⟨_, fun h => ?_, hζ u (hne u (Ioo_subset_Icc_self hu))⟩) (fun u hu => ?_)
    (fun u hu => ?_) (Or.inr ⟨?_, ?_⟩)⟩
  · have h1 : 1 / (2 * Real.pi) = 0 := congrArg Prod.fst h
    have := Real.pi_pos
    exact absurd h1 (by positivity)
  · have h1 := hcos u hu
    have h2 : (Real.cos u)⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h3 : 1 ≤ (Real.cos u)⁻¹ := (one_le_inv₀ (by linarith)).2 (Real.cos_le_one u)
    rw [abs_le]
    constructor <;> simp only <;> linarith
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 1
    rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    change Circle.exp (2 * Real.pi * ((1 + (1 + 2 * ((Real.cos u)⁻¹ - 1) / 2) *
      Real.cos (2 * Real.pi * (1 / 2 + u / (2 * Real.pi)))) / 8)) = 1
    have h1 : 2 * Real.pi * (1 / 2 + u / (2 * Real.pi)) = u + Real.pi := by
      have := Real.pi_ne_zero
      field_simp
      ring
    have h2 := mul_inv_cancel₀ (hne u (Ioo_subset_Icc_self hu))
    rw [h1, Real.cos_add_pi, show 2 * Real.pi * ((1 + (1 + 2 * ((Real.cos u)⁻¹ - 1) / 2) *
      -Real.cos u) / 8) = 0 by linear_combination -(2 * Real.pi / 8) * h2, Circle.exp_zero]
  · simp only [Real.cos_neg]
  · simp only [Real.cos_neg, Real.cos_arccos (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num)]
    norm_num

end Torus

end Published2.TransverseTangle.Sanity
