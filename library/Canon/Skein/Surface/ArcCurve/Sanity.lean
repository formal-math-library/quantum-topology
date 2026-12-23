import Canon.Skein.Surface.ArcCurve
import Mathlib.Analysis.Complex.Convex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.Lemmas.ComplementaryLemmas.FractionalTwist
import Canon.Lemmas.Topology.ImageComponent

noncomputable section

open Set unitInterval Topology CombinatorialTriangulation Real Filter

namespace ArcCurveSanity

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- The parameter `1/2`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The vertex `vᵢ` of `Δ²`. -/
def vertex (i : Fin 3) : stdSimplex ℝ (Fin 3) := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

theorem triangleEdge_apply_add_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [triangleEdge]

theorem triangleEdge_half_ne_one (i : Fin 3) : ∀ k, (triangleEdge i half).1 k ≠ 1 := by
  intro k
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp (config := { decide := true }) [triangleEdge, half]

/-- The midpoint of side `i` of the ideal triangle. -/
def mid (i : Fin 3) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨triangleEdge i half, triangleEdge_half_ne_one i⟩

theorem symm_half : σ half = half := Subtype.ext (by rw [coe_symm_eq]; norm_num [half])

theorem toFun_mid_eq {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) {f : Δ.Face} {i j : Fin 3} (hij : i ≠ j)
    (h : Δ.side f i = Δ.side f j) : T.toFun ⟨f, mid i⟩ = T.toFun ⟨f, mid j⟩ :=
  (T.apply_eq_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨f, f, i, j, half,
    fun e => hij (congrArg Prod.snd e), h, rfl, rfl, rfl, by rw [symm_half]; rfl⟩)

/-- The point `x ∈ [-1, 1] ⊆ D²` of the polygon model `F̄_g`. -/
def pt (g : ℕ) (x : ℝ) (hx : |x| ≤ 1) : ClosedSurface g :=
  Quotient.mk _ ⟨(x : ℂ), by simpa using hx⟩

theorem eq_of_mk_eq {g : ℕ} {z w : Metric.closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ < 1)
    (h : (Quotient.mk _ z : ClosedSurface g) = Quotient.mk _ w) : z = w := by
  have h' := Setoid.ker_def.1 (Quotient.exact h)
  unfold Canon.Skein.polygonCode at h'
  by_cases hz : ‖(z : ℂ)‖ < 1
  · rw [if_pos hz, if_pos hw] at h'
    exact Subtype.ext (Sum.inl_injective h')
  · rw [if_neg hz, if_pos hw] at h'
    cases h'

/-- A constant path is not an ideal path: its interior would sit at a puncture.
Catalogue: qt-def-ideal-arc-2. -/
theorem const_notMem_idealPaths {g : ℕ} (V : Finset (ClosedSurface g)) (v : ClosedSurface g) :
    ContinuousMap.const I v ∉ FiniteTypeSurface.idealPaths V := by
  intro h
  have h0 : v ∈ V := (h 0).2 (Or.inl rfl)
  rcases (h half).1 h0 with h1 | h1 <;> norm_num [half, Subtype.ext_iff] at h1

/-- Ideal arcs are unoriented: an ideal path and its reverse define the same ideal arc.
Catalogue: qt-def-ideal-arc-2. -/
theorem idealArc_reverse {g : ℕ} (V : Finset (ClosedSurface g))
    (γ : FiniteTypeSurface.idealPaths V) :
    (Quot.mk _ γ : FiniteTypeSurface.IdealArc V) = Quot.mk _ ⟨γ.1.comp ⟨σ, continuous_symm⟩,
      fun t => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [γ.2 (σ t), symm_eq_zero, symm_eq_one, or_comm]⟩ := by
  refine Quot.sound ⟨⟨fun p => γ.1 p.2, by fun_prop⟩, fun t => rfl, Or.inr fun t => ?_,
    fun s => ⟨rfl, rfl, γ.2⟩⟩
  simp [symm_symm]

/-- The unordered pair of endpoints (punctures) is an invariant of the ideal arc.
Catalogue: qt-def-ideal-arc-2. -/
theorem endpoints_eq_of_idealArc_eq {g : ℕ} {V : Finset (ClosedSurface g)}
    (γ δ : FiniteTypeSurface.idealPaths V)
    (h : (Quot.mk _ γ : FiniteTypeSurface.IdealArc V) = Quot.mk _ δ) :
    ({γ.1 0, γ.1 1} : Set (ClosedSurface g)) = {δ.1 0, δ.1 1} := by
  refine congrArg (Quot.lift (fun γ : FiniteTypeSurface.idealPaths V =>
    ({γ.1 0, γ.1 1} : Set (ClosedSurface g))) ?_) h
  rintro a b ⟨H, -, h1 | h1, hs⟩
  · show ({a.1 0, a.1 1} : Set _) = {b.1 0, b.1 1}
    rw [← h1 0, ← h1 1, (hs 1).1, (hs 1).2.1]
  · show ({a.1 0, a.1 1} : Set _) = {b.1 0, b.1 1}
    have e0 : b.1 0 = a.1 1 := by rw [← (hs 1).2.1, h1, symm_one]
    have e1 : b.1 1 = a.1 0 := by rw [← (hs 1).1, h1, symm_zero]
    rw [e0, e1, Set.pair_comm]

/-- The unit circle is a simple closed curve of `ℂ`.
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem sphere_mem_simpleClosedCurves : Metric.sphere (0 : ℂ) 1 ∈ simpleClosedCurves ℂ := by
  refine ⟨(↑), IsEmbedding.subtypeVal, ?_⟩
  ext z
  refine ⟨?_, fun hz => ⟨(⟨z, hz⟩ : Submonoid.unitSphere ℂ), rfl⟩⟩
  rintro ⟨w, rfl⟩
  exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)

/-- A point is not a simple closed curve: the circle does not embed in a point.
Catalogue: qt-def-s-the-set-of-simple-closed-unoriented-curves-in-s. -/
theorem singleton_notMem_simpleClosedCurves (x : ℂ) : ({x} : Set ℂ) ∉ simpleClosedCurves ℂ := by
  rintro ⟨γ, hγ, hr⟩
  have h1 : γ 1 = x := by rw [← mem_singleton_iff, ← hr]; exact mem_range_self 1
  have h2 : γ (Circle.exp π) = x := by rw [← mem_singleton_iff, ← hr]; exact mem_range_self _
  exact Circle.exp_pi_ne_one (hγ.injective (h2.trans h1.symm))

section Triangulation

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
  (T : Δ.IdealRealization X)

/-- The empty set is not `λ`-simple: it meets every edge at most once, but it is no simple closed
curve (`α ∈ Σ(S)` is asked).
Catalogue: qt-def-simple-curve. -/
theorem not_isSimpleCurve_empty : ¬ T.IsSimpleCurve ∅ := by
  rintro ⟨⟨γ, -, hr⟩, -⟩
  exact (hr ▸ mem_range_self 1 : γ 1 ∈ (∅ : Set X))

/-- A curve meeting one edge in two distinct points is not `λ`-simple.
Catalogue: qt-def-simple-curve. -/
theorem not_isSimpleCurve_of_two {α : Set X} {e : Δ.Edge} {x y : X} (hxy : x ≠ y)
    (hx : x ∈ T.edge e ∩ α) (hy : y ∈ T.edge e ∩ α) : ¬ T.IsSimpleCurve α :=
  fun h => hxy (h.2 e hx hy)

/-- The three sides of an ideal triangle are pairwise disjoint, on every face (folded or not): a
point on two sides would have two vanishing coordinates, so a third equal to `1`, a vertex.
Catalogue: qt-def-sides-of-an-ideal-triangle. -/
theorem triangleSide_disjoint (f : Δ.Face) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (IdealRealization.triangleSide f i) (IdealRealization.triangleSide f j) := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  obtain ⟨-, -, hi⟩ := hp
  obtain ⟨-, -, hj⟩ := hq
  have hne := p.2.2
  have hs := p.2.1.2.2
  rw [Fin.sum_univ_three] at hs
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp (config := { decide := true }) at hi hj hij <;>
    first
    | exact hne 0 (by linarith)
    | exact hne 1 (by linarith)
    | exact hne 2 (by linarith)

/-- `T` maps the side `i` of the face `f` onto the line `sideImage T f i`.
Catalogue: qt-def-sides-of-an-ideal-triangle. -/
theorem image_triangleSide (f : Δ.Face) (i : Fin 3) :
    T.toFun '' IdealRealization.triangleSide f i = T.sideImage f i := by
  ext x
  constructor
  · rintro ⟨⟨g, p⟩, ⟨rfl, hp⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨f, p⟩, ⟨rfl, hp⟩, rfl⟩

/-- The line of the side `i` of the face `f` lies on the edge `Δ.side f i` it carries.
Catalogue: qt-def-sides-of-an-ideal-triangle. -/
theorem triangleSide_subset_edge (f : Δ.Face) (i : Fin 3) :
    T.sideImage f i ⊆ T.edge (Δ.side f i) := by
  rintro _ ⟨p, ⟨-, hi⟩, rfl⟩
  have hs := p.1.2.2
  have h0 := p.1.2.1
  have hle : p.1.1 (i + 1) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => p.1.1 j) (fun j _ => h0 j) (Finset.mem_univ _)).trans_eq hs
  rw [Fin.sum_univ_three] at hs
  refine ⟨⟨f, p⟩, rfl, i, ⟨p.1.1 (i + 1), h0 _, hle⟩, rfl, ?_⟩
  · apply Subtype.ext; funext k
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
      simp (config := { decide := true }) [triangleEdge] at hi ⊢ <;> linarith

/-- The lines of the two sides of a folded face carrying one edge meet (both go to that line).
Catalogue: qt-def-sides-of-an-ideal-triangle. -/
theorem triangleSide_inter_nonempty {f : Δ.Face} {i j : Fin 3} (hij : i ≠ j)
    (h : Δ.side f i = Δ.side f j) : (T.sideImage f i ∩ T.sideImage f j).Nonempty :=
  ⟨T.toFun ⟨f, mid i⟩,
    ⟨mid i, ⟨triangleEdge_half_ne_one i, triangleEdge_apply_add_two i half⟩, rfl⟩,
    by rw [toFun_mid_eq T hij h]
       exact ⟨mid j, ⟨triangleEdge_half_ne_one j, triangleEdge_apply_add_two j half⟩, rfl⟩⟩

end Triangulation

section Punctured

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (Sp : PuncturedSurface 𝓜 F) (α : simpleClosedCurves Sp.carrier) (τ : Sp.IdealTriangulation)

/-- A triangulation whose edges all miss `α` is `α`-simple.
Catalogue: qt-def-simple-triangulation. -/
theorem isSimpleTriangulation_of_disjoint (h : ∀ e, Disjoint (τ.2.edge e) α.1) :
    Sp.IsSimpleTriangulation α τ :=
  ⟨α.2, fun e => by rw [(h e).inter_eq]; exact subsingleton_empty⟩

/-- A triangulation with an edge meeting `α` twice is not `α`-simple.
Catalogue: qt-def-simple-triangulation. -/
theorem not_isSimpleTriangulation_of_two {e : τ.1.Edge} {x y : Sp.carrier} (hxy : x ≠ y)
    (hx : x ∈ τ.2.edge e ∩ α.1) (hy : y ∈ τ.2.edge e ∩ α.1) : ¬ Sp.IsSimpleTriangulation α τ :=
  fun h => hxy (h.2 e hx hy)

end Punctured

/-- The centre of the hole is removed.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem center_notMem_torusWithWideHole (p : ℕ) [NeZero p] :
    pt 1 0 (by norm_num) ∉ torusWithWideHole p := by
  intro h; refine h ⟨_, ?_, rfl⟩; norm_num

/-- The puncture `1/2` on the rim of the hole is removed.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem puncture_notMem_torusWithWideHole (p : ℕ) [NeZero p] :
    pt 1 (1 / 2) (by rw [abs_le]; constructor <;> norm_num) ∉ torusWithWideHole p := by
  intro h; refine h ⟨_, ?_, rfl⟩; norm_num

/-- The hole has radius `1/2`: the point `2/5`, off the centre and inside the rim, is removed.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem inner_notMem_torusWithWideHole (p : ℕ) [NeZero p] :
    pt 1 (2 / 5) (by rw [abs_le]; constructor <;> norm_num) ∉ torusWithWideHole p := by
  intro h; refine h ⟨_, Or.inl ?_, rfl⟩; rw [Complex.norm_real]; norm_num

/-- The hole is wide: the rim point `-1/2`, not a puncture for `p = 1`, is kept.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem rim_mem_torusWithWideHole :
    pt 1 (-1 / 2) (by rw [abs_le]; constructor <;> norm_num) ∈ torusWithWideHole 1 := by
  rintro ⟨z, hz, hzx⟩
  obtain rfl := eq_of_mk_eq (by rw [Complex.norm_real]; norm_num) hzx
  norm_num [Complex.norm_real, Complex.norm_ofNat] at hz

/-- A point of the open unit disc is glued to no other point, so there the torus with a wide hole is
read off in the disc: the class of `z` is kept exactly when `1/2 ≤ ‖z‖` and `2z` is not a `p`-th
root of unity. The hole is the open disc of radius `1/2`, and the punctures are the `p` points
`ζ/2`, `ζ^p = 1`, on its rim.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem mk_mem_torusWithWideHole_iff (p : ℕ) [NeZero p] (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < 1) :
    (Quotient.mk _ z : ClosedSurface 1) ∈ torusWithWideHole p ↔
      1 / 2 ≤ ‖(z : ℂ)‖ ∧ (2 * (z : ℂ)) ^ p ≠ 1 := by
  constructor
  · intro h
    by_contra hc
    refine h ⟨z, ?_, rfl⟩
    by_cases h1 : ‖(z : ℂ)‖ < 1 / 2
    · exact Or.inl h1
    · exact Or.inr (by_contra fun h2 => hc ⟨not_lt.1 h1, h2⟩)
  · rintro ⟨h1, h2⟩ ⟨w, hw, hwz⟩
    obtain rfl := eq_of_mk_eq hz hwz
    rcases hw with hw | hw
    · exact absurd h1 (not_le.2 hw)
    · exact h2 hw

/-- There are exactly `p` complex `p`-th roots of unity. -/
theorem ncard_rootsOfUnity (p : ℕ) [NeZero p] : {w : ℂ | w ^ p = 1}.ncard = p := by
  have h : {w : ℂ | w ^ p = 1} = ↑(Polynomial.nthRootsFinset p (1 : ℂ)) := by
    ext w
    simp [Polynomial.mem_nthRootsFinset (NeZero.pos p)]
  rw [h, Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).card_nthRootsFinset

/-- The number of punctures: exactly `p` points of the rim `‖z‖ = 1/2` of the hole are removed.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem ncard_puncture_torusWithWideHole (p : ℕ) [NeZero p] :
    {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 / 2 ∧
      (Quotient.mk _ z : ClosedSurface 1) ∉ torusWithWideHole p}.ncard = p := by
  have hset : {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 / 2 ∧
      (Quotient.mk _ z : ClosedSurface 1) ∉ torusWithWideHole p} =
      (fun z : Metric.closedBall (0 : ℂ) 1 => 2 * (z : ℂ)) ⁻¹' {w | w ^ p = 1} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖(z : ℂ)‖ < 1 := by rw [h1]; norm_num
      rw [mk_mem_torusWithWideHole_iff p z hz] at h2
      by_contra h3
      exact h2 ⟨h1.ge, h3⟩
    · intro h
      have h' : (2 * (z : ℂ)) ^ p = 1 := h
      have hn : ‖2 * (z : ℂ)‖ = 1 := by
        have := congrArg norm h'
        rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne p)).1 this
      have h1 : ‖(z : ℂ)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_ofNat] at hn
        linarith
      have hz : ‖(z : ℂ)‖ < 1 := by rw [h1]; norm_num
      refine ⟨h1, ?_⟩
      rw [mk_mem_torusWithWideHole_iff p z hz]
      exact fun h2 => h2.2 h'
  rw [hset, Set.ncard_preimage_of_injective_subset_range, ncard_rootsOfUnity]
  · intro z w h
    exact Subtype.ext (mul_left_cancel₀ two_ne_zero h)
  · intro w hw
    have hw' : w ^ p = 1 := hw
    have hn : ‖w‖ = 1 := by
      have := congrArg norm hw'
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne p)).1 this
    refine ⟨⟨w / 2, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, hn, Complex.norm_ofNat]; norm_num
    · show 2 * (w / 2) = w
      ring

/-- The open hole of radius `1/2`, seen in the plane, is the open disc of radius `1/2`. -/
theorem image_val_hole : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
    {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2} = Metric.ball 0 (1 / 2) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 hz
  · intro hw
    have hw' := mem_ball_zero_iff.1 hw
    exact ⟨⟨w, mem_closedBall_zero_iff.2 (by linarith)⟩, hw', rfl⟩

/-- A point `z` with `(2z)^p = 1` has norm `1/2`. -/
theorem norm_eq_half_of_pow {p : ℕ} [NeZero p] {z : ℂ} (hz : (2 * z) ^ p = 1) : ‖z‖ = 1 / 2 := by
  have hn : ‖2 * z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne p)).1 this
  rw [norm_mul, Complex.norm_ofNat] at hn
  linarith

/-- **One hole, with the punctures on its rim.** The part removed from the closed torus, the
open hole together with the `p` punctures, is connected: every puncture is a limit of points of
the hole, so that it lies on the boundary circle of the compact surface and not in its interior.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem isConnected_compl_torusWithWideHole (p : ℕ) [NeZero p] :
    IsConnected (torusWithWideHole p)ᶜ := by
  rw [torusWithWideHole, compl_compl]
  refine IsConnected.image ?_ _ continuous_quotient_mk'.continuousOn
  have hB : IsConnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2} := by
    refine ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_val_hole]
    exact (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
  refine hB.subset_closure (fun z hz => Or.inl hz) ?_
  rintro z (hz | hz)
  · exact subset_closure hz
  · rw [closure_subtype, image_val_hole, closure_ball _ (by norm_num)]
    exact mem_closedBall_zero_iff.2 (norm_eq_half_of_pow hz).le

/-- **The compact surface with one boundary circle.** Putting the `p` punctures back gives a
closed, hence compact, subset of the closed torus: the complement of the open hole, a compact
surface whose boundary is the rim of the hole; the punctures are the `p` points removed from
this rim.
Catalogue: qt-def-torus-with-a-wide-hole-and-p-1-punctures. -/
theorem isCompact_torusWithWideHole_union_punctures (p : ℕ) [NeZero p] :
    IsCompact (torusWithWideHole p ∪ (Quotient.mk _ ''
      {z : Metric.closedBall (0 : ℂ) 1 | (2 * (z : ℂ)) ^ p = 1} : Set (ClosedSurface 1))) := by
  have hset : torusWithWideHole p ∪ (Quotient.mk _ ''
      {z : Metric.closedBall (0 : ℂ) 1 | (2 * (z : ℂ)) ^ p = 1} : Set (ClosedSurface 1)) =
      (Quotient.mk _ '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2})ᶜ := by
    ext x
    constructor
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact fun ⟨w, hw, hwx⟩ => hx ⟨w, Or.inl hw, hwx⟩
      · rintro ⟨w, hw, hwz⟩
        have hw' : ‖(w : ℂ)‖ < 1 / 2 := hw
        obtain rfl := eq_of_mk_eq (by rw [norm_eq_half_of_pow hz]; norm_num) hwz
        rw [norm_eq_half_of_pow hz] at hw'
        exact lt_irrefl _ hw'
    · intro hx
      by_cases hP : x ∈ (Quotient.mk _ ''
          {z : Metric.closedBall (0 : ℂ) 1 | (2 * (z : ℂ)) ^ p = 1} : Set (ClosedSurface 1))
      · exact Or.inr hP
      · refine Or.inl ?_
        rintro ⟨w, hw | hw, hwx⟩
        · exact hx ⟨w, hw, hwx⟩
        · exact hP ⟨w, hw, hwx⟩
  rw [hset]
  refine IsClosed.isCompact (isOpen_compl_iff.1 ?_)
  rw [compl_compl]
  refine isOpen_coinduced.2 ?_
  have hpre : (Quotient.mk _ : Metric.closedBall (0 : ℂ) 1 → ClosedSurface 1) ⁻¹'
      (Quotient.mk _ '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2}) =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2} := by
    ext w
    constructor
    · rintro ⟨z, hz, hzw⟩
      have hz' : ‖(z : ℂ)‖ < 1 / 2 := hz
      obtain rfl := eq_of_mk_eq (by linarith) hzw.symm
      exact hz
    · exact fun hw => ⟨w, hw, rfl⟩
  have hopen : IsOpen {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  rw [← hpre] at hopen
  exact hopen

/-- Figure 21 (`k = 0`, `p = 4`): the puncture `c₀ = -3/4` is removed.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem puncture_notMem_sphereWithFourHoles_zero :
    pt 0 (-3 / 4) (by rw [abs_le]; constructor <;> norm_num) ∉ sphereWithFourHoles 0 := by
  intro h; refine h ⟨_, ⟨0, ?_⟩, rfl⟩; norm_num

/-- Figure 21: the second puncture `c₁ = -1/4` is removed; the punctures are `1/2` apart.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem puncture_one_notMem_sphereWithFourHoles_zero :
    pt 0 (-1 / 4) (by rw [abs_le]; constructor <;> norm_num) ∉ sphereWithFourHoles 0 := by
  intro h; refine h ⟨_, ⟨1, ?_⟩, rfl⟩; norm_num

/-- Figure 21: the last puncture `c₃ = 3/4` is removed.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem puncture_three_notMem_sphereWithFourHoles_zero :
    pt 0 (3 / 4) (by rw [abs_le]; constructor <;> norm_num) ∉ sphereWithFourHoles 0 := by
  intro h; refine h ⟨_, ⟨3, ?_⟩, rfl⟩; norm_num

/-- Figure 21: a point `1/16` from the puncture `c₀` is kept (no disc is removed).
Catalogue: qt-def-sphere-with-four-holes. -/
theorem near_mem_sphereWithFourHoles_zero :
    pt 0 (-11 / 16) (by rw [abs_le]; constructor <;> norm_num) ∈ sphereWithFourHoles 0 := by
  rintro ⟨z, ⟨j, hj⟩, hzx⟩
  obtain rfl := eq_of_mk_eq (by rw [Complex.norm_real]; norm_num) hzx
  fin_cases j <;> norm_num at hj

/-- Figure 22 (`k = 4`, `p = 0`): the open disc about `c₀` is removed.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem near_notMem_sphereWithFourHoles_one :
    pt 0 (-11 / 16) (by rw [abs_le]; constructor <;> norm_num) ∉ sphereWithFourHoles 1 := by
  intro h; refine h ⟨_, ⟨0, ?_⟩, rfl⟩; norm_num [Complex.norm_real, Complex.norm_ofNat]

/-- Figure 22: the rim point `c₀ + 1/8` (the puncture of the boundary circle) is removed.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem rimPuncture_notMem_sphereWithFourHoles_one :
    pt 0 (-5 / 8) (by rw [abs_le]; constructor <;> norm_num) ∉ sphereWithFourHoles 1 := by
  intro h; refine h ⟨_, ⟨0, ?_⟩, rfl⟩; norm_num [Complex.norm_real, Complex.norm_ofNat]

/-- Figure 22: the rest of the rim, e.g. `c₀ - 1/8`, is kept (the boundary circle is not removed).
Catalogue: qt-def-sphere-with-four-holes. -/
theorem rim_mem_sphereWithFourHoles_one :
    pt 0 (-7 / 8) (by rw [abs_le]; constructor <;> norm_num) ∈ sphereWithFourHoles 1 := by
  rintro ⟨z, ⟨j, hj⟩, hzx⟩
  obtain rfl := eq_of_mk_eq (by rw [Complex.norm_real]; norm_num) hzx
  fin_cases j <;> norm_num [Complex.norm_real, Complex.norm_ofNat] at hj

/-- Figure 21 (`k = 0`, `p = 4`): each of the four punctures `c_j = j/2 - 3/4` is removed, and in
the open disc nothing else is: the class of `z` is kept exactly when `z` is none of the `c_j`.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem mk_mem_sphereWithFourHoles_zero_iff (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < 1) :
    (Quotient.mk _ z : ClosedSurface 0) ∈ sphereWithFourHoles 0 ↔
      ∀ j : Fin 4, (z : ℂ) ≠ (j : ℕ) / 2 - 3 / 4 := by
  constructor
  · intro h j hj
    exact h ⟨z, ⟨j, by simpa using hj⟩, rfl⟩
  · rintro h ⟨w, ⟨j, hj⟩, hwz⟩
    obtain rfl := eq_of_mk_eq hz hwz
    exact h j (by simpa using hj)

/-- Figure 22 (`k = 4`, one puncture on each boundary circle): in the open disc, the class of `z` is
kept exactly when, for each `j`, `z` lies outside the open disc of radius `1/8` about `c_j` and is
not the rim point `c_j + 1/8`.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem mk_mem_sphereWithFourHoles_one_iff (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < 1) :
    (Quotient.mk _ z : ClosedSurface 0) ∈ sphereWithFourHoles 1 ↔
      ∀ j : Fin 4, 1 / 8 ≤ ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ ∧
        (z : ℂ) ≠ (j : ℕ) / 2 - 3 / 4 + 1 / 8 := by
  constructor
  · intro h j
    refine ⟨not_lt.1 fun hj => h ⟨z, ⟨j, ?_⟩, rfl⟩, fun hj => h ⟨z, ⟨j, ?_⟩, rfl⟩⟩
    · simpa using Or.inl hj
    · refine (if_neg (by simp)).mpr (Or.inr ?_)
      rw [hj]
      simp only [Pi.one_apply, pow_one]
      ring
  · rintro h ⟨w, ⟨j, hj⟩, hwz⟩
    obtain rfl := eq_of_mk_eq hz hwz
    have hj' := (if_neg (by simp)).mp hj
    rcases hj' with hj' | hj'
    · exact absurd (h j).1 (not_le.2 hj')
    · refine (h j).2 ?_
      simp only [Pi.one_apply, pow_one] at hj'
      linear_combination hj' / 8

/-- For arbitrary boundary data `n`, in the open disc: the class of `z` is kept exactly when, for
each `j`, either `n j = 0` and `z` is not the puncture `c_j = j/2 - 3/4`, or `n j ≠ 0` and `z` lies
outside the open disc of radius `1/8` about `c_j` and is none of the `n j` rim points
`c_j + ζ/8`, `ζ ^ (n j) = 1`.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem mk_mem_sphereWithFourHoles_iff (n : Fin 4 → ℕ) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < 1) :
    (Quotient.mk _ z : ClosedSurface 0) ∈ sphereWithFourHoles n ↔
      ∀ j : Fin 4, if n j = 0 then (z : ℂ) ≠ (j : ℕ) / 2 - 3 / 4 else
        1 / 8 ≤ ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ ∧
          (8 * ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4))) ^ n j ≠ 1 := by
  constructor
  · intro h j
    by_cases hj : n j = 0
    · rw [if_pos hj]
      exact fun hzj => h ⟨z, ⟨j, by rw [if_pos hj]; exact hzj⟩, rfl⟩
    · rw [if_neg hj]
      exact ⟨not_lt.1 fun h1 => h ⟨z, ⟨j, by rw [if_neg hj]; exact Or.inl h1⟩, rfl⟩,
        fun h1 => h ⟨z, ⟨j, by rw [if_neg hj]; exact Or.inr h1⟩, rfl⟩⟩
  · rintro h ⟨w, ⟨j, hj⟩, hwz⟩
    obtain rfl := eq_of_mk_eq hz hwz
    have hj2 := h j
    by_cases hnj : n j = 0
    · rw [if_pos hnj] at hj hj2
      exact hj2 hj
    · rw [if_neg hnj] at hj hj2
      rcases hj with hj | hj
      · exact absurd hj2.1 (not_le.2 hj)
      · exact hj2.2 hj

/-- The centres `c_j = j/2 - 3/4` are real, at most `3/4` from the origin, and two
different ones are at least `1/2` apart. -/
theorem center_facts (j : Fin 4) :
    ‖((j : ℕ) : ℂ) / 2 - 3 / 4‖ ≤ 3 / 4 ∧
      ∀ j' : Fin 4, j' ≠ j →
        1 / 2 ≤ ‖(((j : ℕ) : ℂ) / 2 - 3 / 4) - (((j' : ℕ) : ℂ) / 2 - 3 / 4)‖ := by
  have key : ∀ i : Fin 4, ((i : ℕ) : ℂ) / 2 - 3 / 4 = (((i : ℕ) / 2 - 3 / 4 : ℝ) : ℂ) := by
    intro i; push_cast; ring
  refine ⟨?_, fun j' hj' => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    fin_cases j <;> norm_num
  · rw [key, key, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj' | norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The number of punctures on the `j`-th boundary circle: when `n j ≠ 0`, exactly `n j` points of
the rim `‖z - c_j‖ = 1/8` of the `j`-th hole are removed, whatever the other values of `n` are.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem ncard_puncture_sphereWithFourHoles (n : Fin 4 → ℕ) (j : Fin 4) (hj : n j ≠ 0) :
    {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ = 1 / 8 ∧
      (Quotient.mk _ z : ClosedSurface 0) ∉ sphereWithFourHoles n}.ncard = n j := by
  have : NeZero (n j) := ⟨hj⟩
  obtain ⟨hc, hfar⟩ := center_facts j
  have hnorm : ∀ z : ℂ, ‖z - ((j : ℕ) / 2 - 3 / 4)‖ = 1 / 8 → ‖z‖ < 1 := by
    intro z h1
    have h2 : ‖z‖ ≤ ‖z - ((j : ℕ) / 2 - 3 / 4)‖ + ‖((j : ℕ) : ℂ) / 2 - 3 / 4‖ := by
      simpa using norm_add_le (z - ((j : ℕ) / 2 - 3 / 4)) (((j : ℕ) : ℂ) / 2 - 3 / 4)
    linarith
  have hroot : ∀ w : ℂ, w ^ n j = 1 → ‖w‖ = 1 := by
    intro w hw
    have := congrArg norm hw
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hj).1 this
  have hrim : ∀ z : ℂ, (8 * (z - ((j : ℕ) / 2 - 3 / 4))) ^ n j = 1 →
      ‖z - ((j : ℕ) / 2 - 3 / 4)‖ = 1 / 8 := by
    intro z h
    have hn := hroot _ h
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  have hset : {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ = 1 / 8 ∧
      (Quotient.mk _ z : ClosedSurface 0) ∉ sphereWithFourHoles n} =
      (fun z : Metric.closedBall (0 : ℂ) 1 => 8 * ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4))) ⁻¹'
        {w | w ^ n j = 1} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [mk_mem_sphereWithFourHoles_iff n z (hnorm _ h1)] at h2
      by_contra h3
      refine h2 fun j' => ?_
      by_cases hjj : j' = j
      · subst hjj
        rw [if_neg hj]
        exact ⟨h1.ge, h3⟩
      · have h4 : 3 / 8 ≤ ‖(z : ℂ) - ((j' : ℕ) / 2 - 3 / 4)‖ := by
          have h5 := norm_sub_le_norm_sub_add_norm_sub (((j : ℕ) : ℂ) / 2 - 3 / 4) (z : ℂ)
            (((j' : ℕ) : ℂ) / 2 - 3 / 4)
          have h6 := hfar j' hjj
          rw [norm_sub_rev (((j : ℕ) : ℂ) / 2 - 3 / 4) (z : ℂ)] at h5
          linarith
        by_cases hn : n j' = 0
        · rw [if_pos hn]
          intro heq
          rw [heq, sub_self, norm_zero] at h4
          norm_num at h4
        · rw [if_neg hn]
          refine ⟨by linarith, fun h7 => ?_⟩
          have h8 := congrArg norm h7
          rw [norm_pow, norm_one] at h8
          have h9 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h8
          rw [norm_mul, Complex.norm_ofNat] at h9
          linarith
    · intro h
      have h' : (8 * ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4))) ^ n j = 1 := h
      have h1 := hrim _ h'
      refine ⟨h1, ?_⟩
      rw [mk_mem_sphereWithFourHoles_iff n z (hnorm _ h1)]
      intro h2
      have h3 := h2 j
      rw [if_neg hj] at h3
      exact h3.2 h'
  rw [hset, Set.ncard_preimage_of_injective_subset_range, ncard_rootsOfUnity]
  · intro z w h
    have h1 : (z : ℂ) - ((j : ℕ) / 2 - 3 / 4) = (w : ℂ) - ((j : ℕ) / 2 - 3 / 4) :=
      mul_left_cancel₀ (by norm_num) h
    exact Subtype.ext (sub_left_injective h1)
  · intro w hw
    have hn := hroot w hw
    refine ⟨⟨((j : ℕ) / 2 - 3 / 4) + w / 8, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have h1 := norm_add_le (((j : ℕ) : ℂ) / 2 - 3 / 4) (w / 8)
      rw [norm_div, hn, Complex.norm_ofNat] at h1
      linarith
    · show 8 * (((j : ℕ) / 2 - 3 / 4 + w / 8 : ℂ) - ((j : ℕ) / 2 - 3 / 4)) = w
      ring

/-- Mixed boundary data: for `n = (0, 2, 0, 1)` the second hole is a disc with two punctures on
its rim, at `c₁ ± 1/8`, so the rim point `c₁ - 1/8 = -3/8` is removed; for `n = (0, 1, 0, 1)`,
with the single rim puncture `c₁ + 1/8`, it is kept.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem rim_sphereWithFourHoles_mixed :
    pt 0 (-3 / 8) (by rw [abs_le]; constructor <;> norm_num) ∉
        sphereWithFourHoles ![0, 2, 0, 1] ∧
      pt 0 (-3 / 8) (by rw [abs_le]; constructor <;> norm_num) ∈
        sphereWithFourHoles ![0, 1, 0, 1] := by
  constructor
  · intro h
    refine h ⟨_, ⟨1, ?_⟩, rfl⟩
    norm_num [Complex.norm_real, Complex.norm_ofNat]
  · rintro ⟨z, ⟨j, hj⟩, hzx⟩
    obtain rfl := eq_of_mk_eq (by rw [Complex.norm_real]; norm_num) hzx
    fin_cases j <;> norm_num [Complex.norm_real, Complex.norm_ofNat] at hj

/-- The function `z ↦ Re z · min 1 (8 (1 - ‖z‖))` on the polygon model `F̄_g`, equal to `Re z`
where `‖z‖ ≤ 7/8`: it is well defined, as it vanishes on the glued boundary circle. -/
def clippedRe (g : ℕ) : C(ClosedSurface g, ℝ) where
  toFun := Quotient.lift
    (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re * min 1 (8 * (1 - ‖(z : ℂ)‖)))
    fun a b h => by
      have h' := Setoid.ker_def.1 h
      unfold Canon.Skein.polygonCode at h'
      have ha := mem_closedBall_zero_iff.1 a.2
      have hb := mem_closedBall_zero_iff.1 b.2
      by_cases hza : ‖(a : ℂ)‖ < 1 <;> by_cases hzb : ‖(b : ℂ)‖ < 1
      · rw [if_pos hza, if_pos hzb] at h'; rw [Sum.inl_injective h']
      · rw [if_pos hza, if_neg hzb] at h'; cases h'
      · rw [if_neg hza, if_pos hzb] at h'; cases h'
      · rw [le_antisymm ha (not_lt.1 hza), le_antisymm hb (not_lt.1 hzb)]; simp
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _

theorem clippedRe_mk {g : ℕ} (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ ≤ 7 / 8) :
    clippedRe g (Quotient.mk _ z) = (z : ℂ).re := by
  show (z : ℂ).re * min 1 (8 * (1 - ‖(z : ℂ)‖)) = (z : ℂ).re
  rw [min_eq_left (by linarith), mul_one]

/-- The `j`-th removed piece of the sphere with four holes, in the disc: the puncture `c_j`, or
the open disc of radius `1/8` about `c_j` with the `n j` punctures on its rim. -/
def holePiece (n : Fin 4 → ℕ) (j : Fin 4) : Set (Metric.closedBall (0 : ℂ) 1) :=
  {z | if n j = 0 then (z : ℂ) = (j : ℕ) / 2 - 3 / 4 else
    ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ < 1 / 8 ∨ (8 * ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4))) ^ n j = 1}

theorem mem_compl_sphereWithFourHoles_iff (n : Fin 4 → ℕ) (x : ClosedSurface 0) :
    x ∈ (sphereWithFourHoles n)ᶜ ↔ ∃ z, (∃ j, z ∈ holePiece n j) ∧ Quotient.mk _ z = x := by
  rw [sphereWithFourHoles, compl_compl]
  rfl

/-- The centre `c_j` as a point of the disc. -/
def centre (j : Fin 4) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(j : ℕ) / 2 - 3 / 4, mem_closedBall_zero_iff.2 ((center_facts j).1.trans (by norm_num))⟩

theorem centre_mem_holePiece (n : Fin 4 → ℕ) (j : Fin 4) : centre j ∈ holePiece n j := by
  by_cases hj : n j = 0
  · exact (if_pos hj).mpr rfl
  · refine (if_neg hj).mpr (Or.inl ?_)
    show ‖(((j : ℕ) : ℂ) / 2 - 3 / 4) - ((j : ℕ) / 2 - 3 / 4)‖ < 1 / 8
    rw [sub_self, norm_zero]
    norm_num

theorem dist_le_of_mem_holePiece {n : Fin 4 → ℕ} {j : Fin 4}
    {z : Metric.closedBall (0 : ℂ) 1} (hz : z ∈ holePiece n j) :
    ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ ≤ 1 / 8 := by
  by_cases hj : n j = 0
  · rw [(if_pos hj).mp hz, sub_self, norm_zero]
    norm_num
  · rcases (if_neg hj).mp hz with h | h
    · exact h.le
    · have h1 := congrArg norm h
      rw [norm_pow, norm_one] at h1
      have h2 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hj).1 h1
      rw [norm_mul, Complex.norm_ofNat] at h2
      linarith

theorem isPreconnected_holePiece (n : Fin 4 → ℕ) (j : Fin 4) :
    IsPreconnected (holePiece n j) := by
  by_cases hj : n j = 0
  · have : holePiece n j = {centre j} := by
      ext z
      exact ⟨fun hz => Subtype.ext ((if_pos hj).mp hz), fun hz => hz ▸ centre_mem_holePiece n j⟩
    rw [this]
    exact isPreconnected_singleton
  · refine (Metric.isConnected_of_ball_subset_of_subset_closedBall (c := ((j : ℕ) : ℂ) / 2 - 3 / 4)
      (r := 1 / 8) (by norm_num) ?_ (fun z hz => (if_neg hj).mpr (Or.inl ?_))
      fun z hz => ?_).isPreconnected
    · intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 : ‖w‖ ≤ ‖w - ((j : ℕ) / 2 - 3 / 4)‖ + ‖((j : ℕ) : ℂ) / 2 - 3 / 4‖ := by
        simpa using norm_add_le (w - ((j : ℕ) / 2 - 3 / 4)) (((j : ℕ) : ℂ) / 2 - 3 / 4)
      have h2 := (center_facts j).1
      exact mem_closedBall_zero_iff.2 (by linarith)
    · rwa [dist_eq_norm] at hz
    · rw [dist_eq_norm]
      exact dist_le_of_mem_holePiece hz

theorem clippedRe_mk_of_mem_holePiece {n : Fin 4 → ℕ} {i : Fin 4}
    {z : Metric.closedBall (0 : ℂ) 1} (hz : z ∈ holePiece n i) :
    |clippedRe 0 (Quotient.mk _ z) - ((i : ℕ) / 2 - 3 / 4)| ≤ 1 / 8 := by
  have h1 := dist_le_of_mem_holePiece hz
  have h2 : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - ((i : ℕ) / 2 - 3 / 4)‖ + ‖((i : ℕ) : ℂ) / 2 - 3 / 4‖ := by
    simpa using norm_add_le ((z : ℂ) - ((i : ℕ) / 2 - 3 / 4)) (((i : ℕ) : ℂ) / 2 - 3 / 4)
  have h3 := (center_facts i).1
  rw [clippedRe_mk z (by linarith)]
  have h4 := Complex.abs_re_le_norm ((z : ℂ) - ((i : ℕ) / 2 - 3 / 4))
  have h5 : ((z : ℂ) - ((i : ℕ) / 2 - 3 / 4)).re = (z : ℂ).re - ((i : ℕ) / 2 - 3 / 4) := by
    simp
  rw [h5] at h4
  exact h4.trans h1

/-- **Four holes.** Whatever the numbers `n j` of punctures on the boundary circles, the part
removed from the sphere has exactly four connected components: for each `j` a point, or an
open disc together with the punctures on its rim.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem card_connectedComponents_compl_sphereWithFourHoles (n : Fin 4 → ℕ) :
    Nat.card (ConnectedComponents ↥(sphereWithFourHoles n)ᶜ) = 4 := by
  have hmaps : ∀ j, MapsTo (Quotient.mk _ : Metric.closedBall (0 : ℂ) 1 → ClosedSurface 0)
      (holePiece n j) (sphereWithFourHoles n)ᶜ := fun j z hz =>
    (mem_compl_sphereWithFourHoles_iff n _).2 ⟨z, ⟨j, hz⟩, rfl⟩
  let x : Fin 4 → ↥(sphereWithFourHoles n)ᶜ := fun j =>
    ⟨Quotient.mk _ (centre j), hmaps j (centre_mem_holePiece n j)⟩
  have hf : Continuous fun y : ↥(sphereWithFourHoles n)ᶜ => clippedRe 0 y.1 :=
    (clippedRe 0).continuous.comp continuous_subtype_val
  have hval : ∀ j, clippedRe 0 (x j).1 = (j : ℕ) / 2 - 3 / 4 := by
    intro j
    have h : clippedRe 0 (x j).1 = (((j : ℕ) : ℂ) / 2 - 3 / 4).re :=
      clippedRe_mk (centre j) ((center_facts j).1.trans (by norm_num))
    rw [h]
    simp
  have hlt : ∀ j j' : Fin 4, j < j' →
      (ConnectedComponents.mk (x j) : ConnectedComponents ↥(sphereWithFourHoles n)ᶜ) ≠
        ConnectedComponents.mk (x j') := by
    intro j j' hjj h
    have hC := (isPreconnected_connectedComponent (x := x j')).image _ hf.continuousOn
    have hjj' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hjj
    obtain ⟨y, -, hy⟩ := hC.Icc_subset ⟨x j, ConnectedComponents.coe_eq_coe'.1 h, hval j⟩
      ⟨x j', mem_connectedComponent, hval j'⟩
      (show ((j : ℕ) : ℝ) / 2 - 1 / 2 ∈ Icc (((j : ℕ) : ℝ) / 2 - 3 / 4) ((j' : ℕ) / 2 - 3 / 4) by
        constructor <;> linarith)
    obtain ⟨z, ⟨i, hi⟩, hzy⟩ := (mem_compl_sphereWithFourHoles_iff n _).1 y.2
    have h1 := clippedRe_mk_of_mem_holePiece hi
    rw [hzy] at h1
    have hy' : clippedRe 0 y.1 = ((j : ℕ) : ℝ) / 2 - 1 / 2 := hy
    rw [hy', abs_le] at h1
    rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hij
    · have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hij
      linarith
  have hbij : Function.Bijective fun j =>
      (ConnectedComponents.mk (x j) : ConnectedComponents ↥(sphereWithFourHoles n)ᶜ) := by
    constructor
    · intro j j' h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hlt'
      · exact hlt j j' hlt' h
      · exact hlt j' j hlt' h.symm
    · intro c
      obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨z, ⟨j, hj⟩, rfl⟩ := (mem_compl_sphereWithFourHoles_iff n _).1 hy
      exact ⟨j, (isPreconnected_holePiece n j).connectedComponents_mk_eq_of_mapsTo
        continuous_quotient_mk' (hmaps j) (centre_mem_holePiece n j) hj⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- The point at infinity: the class of the rim of the unit disc, the one point of the sphere
that is not an interior point of the disc, is kept for all boundary data `n`. The surface is a
sphere with four holes, and not the plane with four holes, which has a fifth puncture at infinity.
Catalogue: qt-def-sphere-with-four-holes. -/
theorem infinity_mem_sphereWithFourHoles (n : Fin 4 → ℕ) :
    pt 0 1 (by simp) ∈ sphereWithFourHoles n := by
  rintro ⟨z, ⟨j, hj⟩, hzx⟩
  obtain ⟨hc, -⟩ := center_facts j
  have htri : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ + ‖((j : ℕ) : ℂ) / 2 - 3 / 4‖ := by
    simpa using norm_add_le ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4)) (((j : ℕ) : ℂ) / 2 - 3 / 4)
  have hz : ‖(z : ℂ)‖ < 1 := by
    by_cases hnj : n j = 0
    · rw [if_pos hnj] at hj
      rw [hj]
      linarith
    · rw [if_neg hnj] at hj
      have h8 : ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ ≤ 1 / 8 := by
        rcases hj with hj | hj
        · exact hj.le
        · have hn := congrArg norm hj
          rw [norm_pow, norm_one] at hn
          have h1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hnj).1 hn
          rw [norm_mul, Complex.norm_ofNat] at h1
          linarith
      linarith
  have h1 : ((1 : ℝ) : ℂ) = (z : ℂ) := congrArg Subtype.val (eq_of_mk_eq hz hzx.symm)
  rw [← h1] at hz
  simp at hz

section Polygons

variable {Y : Type*} [TopologicalSpace Y]

/-- The corners of a bigon lie on both curves: disjoint curves bound no bigon.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem not_isBigonBetween_of_disjoint {α β D : Set Y} (h : Disjoint α β) :
    ¬ IsBigonBetween α β D := by
  rintro ⟨e, -, -, a, b, -, -, ha, hb, h0, -⟩
  exact h.ne_of_mem (ha (mem_range_self 0)) (hb (mem_range_self 0)) h0

/-- A bigon is a closed disc, hence compact.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem isCompact_of_isBigonBetween {α β D : Set Y} (h : IsBigonBetween α β D) : IsCompact D := by
  obtain ⟨e, he, rfl, -⟩ := h
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact isCompact_range he.continuous

/-- With no lines there is no bigon: a side must go onto a component of `C`.
Catalogue: qt-def-bigon. -/
theorem not_isComplementaryBigon_empty (U : Set Y) : ¬ IsComplementaryBigon (∅ : Set Y) U := by
  rintro ⟨-, φ, -, -, -, -, hs⟩
  have hI : Complex.I ∈ Metric.sphere (0 : ℂ) 1 \ {z | z ^ 2 = 1} :=
    ⟨by simp, by norm_num [Complex.ext_iff]⟩
  have := mem_image_of_mem φ (mem_connectedComponentIn hI)
  rw [(hs _ hI).2, connectedComponentIn_eq_empty (notMem_empty _)] at this
  exact this

/-- A bigon is a component of the complement: it misses `C`.
Catalogue: qt-def-bigon. -/
theorem subset_compl_of_isComplementaryBigon {C U : Set Y} (h : IsComplementaryBigon C U) :
    U ⊆ Cᶜ := by
  obtain ⟨⟨x, -, rfl⟩, -⟩ := h
  exact connectedComponentIn_subset _ _

/-- With no lines there is no monogon.
Catalogue: qt-def-monogon. -/
theorem not_isComplementaryMonogon_empty (U : Set Y) : ¬ IsComplementaryMonogon (∅ : Set Y) U := by
  rintro ⟨-, φ, -, -, -, -, hs⟩
  have hI : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1} := ⟨by simp, by norm_num⟩
  have := mem_image_of_mem φ (mem_connectedComponentIn hI)
  rw [(hs _ hI).2, connectedComponentIn_eq_empty (notMem_empty _)] at this
  exact this

/-- A monogon is a component of the complement: it misses `C`.
Catalogue: qt-def-monogon. -/
theorem subset_compl_of_isComplementaryMonogon {C U : Set Y} (h : IsComplementaryMonogon C U) :
    U ⊆ Cᶜ := by
  obtain ⟨⟨x, -, rfl⟩, -⟩ := h
  exact connectedComponentIn_subset _ _

end Polygons

/-- The Möbius map `z ↦ (1 + z)/(1 - z)`: the open disc onto the right half-plane. -/
def mob (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- Its inverse `w ↦ (w - 1)/(w + 1)`. -/
def mobInv (w : ℂ) : ℂ := (w - 1) / (w + 1)

theorem normSq_one_sub_pos {z : ℂ} (hz : z ≠ 1) : 0 < Complex.normSq (1 - z) :=
  Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hz))

theorem normSq_add_one_pos {w : ℂ} (hw : w ≠ -1) : 0 < Complex.normSq (w + 1) :=
  Complex.normSq_pos.2 fun h => hw (eq_neg_of_add_eq_zero_left h)

theorem mob_re_mul (z : ℂ) (hz : z ≠ 1) :
    (mob z).re * Complex.normSq (1 - z) = 1 - Complex.normSq z := by
  have h := (normSq_one_sub_pos hz).ne'
  rw [mob, Complex.div_re]; field_simp; simp [Complex.normSq_apply]; ring

theorem mob_im_mul (z : ℂ) (hz : z ≠ 1) :
    (mob z).im * Complex.normSq (1 - z) = 2 * z.im := by
  have h := (normSq_one_sub_pos hz).ne'
  rw [mob, Complex.div_im]; field_simp; simp; ring

theorem mobInv_normSq_mul (w : ℂ) (hw : w ≠ -1) :
    Complex.normSq (mobInv w) * Complex.normSq (w + 1) = Complex.normSq (w + 1) - 4 * w.re := by
  have h := (normSq_add_one_pos hw).ne'
  rw [mobInv, Complex.normSq_div]; field_simp; simp [Complex.normSq_apply]; ring

theorem mobInv_im_mul (w : ℂ) (hw : w ≠ -1) :
    (mobInv w).im * Complex.normSq (w + 1) = 2 * w.im := by
  have h := (normSq_add_one_pos hw).ne'
  rw [mobInv, Complex.div_im]; field_simp; simp; ring

theorem mob_mobInv {w : ℂ} (hw : w ≠ -1) : mob (mobInv w) = w := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mob, mobInv]; field_simp; ring

theorem mobInv_mob {z : ℂ} (hz : z ≠ 1) : mobInv (mob z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [mob, mobInv]; field_simp; ring

theorem mobInv_ne_one {w : ℂ} (hw : w ≠ -1) : mobInv w ≠ 1 := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mobInv, Ne, div_eq_one_iff_eq h]; intro h'
  have : (-2 : ℂ) = 0 := by linear_combination h'
  norm_num at this

theorem mob_ne_zero {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) : mob z ≠ 0 :=
  div_ne_zero (fun h => h₂ (eq_neg_of_add_eq_zero_right h)) (sub_ne_zero.2 (Ne.symm h₁))

theorem ne_neg_one_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w ≠ -1 := by
  rintro rfl; norm_num at hw

theorem normSq_lt_one_iff {z : ℂ} : Complex.normSq z < 1 ↔ ‖z‖ < 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)]

theorem normSq_eq_one_iff {z : ℂ} : Complex.normSq z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

theorem ne_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := by rintro rfl; simp at hz

theorem re_mob_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (mob z).re := by
  have h := mob_re_mul z (ne_one_of_norm_lt hz)
  have hN := normSq_one_sub_pos (ne_one_of_norm_lt hz)
  have h1 := normSq_lt_one_iff.2 hz
  nlinarith

theorem re_mob_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : (mob z).re = 0 := by
  have h := mob_re_mul z h1
  rw [normSq_eq_one_iff.2 hz, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (normSq_one_sub_pos h1).ne'

theorem norm_mobInv_lt {w : ℂ} (hw : 0 < w.re) : ‖mobInv w‖ < 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.le)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.le)
  rw [← normSq_lt_one_iff]; nlinarith

theorem norm_mobInv_eq {w : ℂ} (hw : w.re = 0) : ‖mobInv w‖ = 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.ge)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.ge)
  rw [← normSq_eq_one_iff]
  rw [hw, mul_zero, sub_zero] at h
  exact (mul_eq_right₀ hN.ne').1 h

/-- `φ` restricted to `s` is an embedding if it has a left inverse continuous on `φ '' s`. -/
theorem isEmbedding_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) : IsEmbedding (s.domRestrict φ) := by
  let e : s → φ '' s := fun z => ⟨φ z, mem_image_of_mem _ z.2⟩
  have he : Continuous e := hφ.domRestrict.subtype_mk _
  have hg : Continuous fun w : φ '' s => ψ w := hψ.domRestrict
  have hc : (fun w : φ '' s => ψ w) ∘ e = Subtype.val := funext fun z => h z z.2
  have hi : IsInducing e := IsInducing.of_comp he hg (hc ▸ IsInducing.subtypeVal)
  refine ⟨IsInducing.subtypeVal.comp hi, fun a b hab => ?_⟩
  have := congrArg ψ hab
  simp only [domRestrict_apply] at this
  exact Subtype.ext (by rw [← h a a.2, ← h b b.2]; exact this)

/-- The component of `x` in `s` is `A` if `A ⊆ s` is preconnected and an open `u ∋ x` cuts
`s ∩ u = A` off from the rest of `s`, covered by an open `v` disjoint from `u`. -/
theorem connectedComponentIn_eq_of {Y : Type*} [TopologicalSpace Y] {s A u v : Set Y} {x : Y}
    (hA : IsPreconnected A) (hx : x ∈ A) (hAs : A ⊆ s) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hs : s ⊆ u ∪ v) (hsu : s ∩ u ⊆ A) (hxu : x ∈ u) :
    connectedComponentIn s x = A := by
  refine Subset.antisymm (fun y hy => hsu ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
    (hA.subset_connectedComponentIn hx hAs)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
    ((connectedComponentIn_subset _ _).trans hs) ⟨x, mem_connectedComponentIn (hAs hx), hxu⟩ hy

theorem continuousOn_mob : ContinuousOn mob {z | z ≠ 1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz => sub_ne_zero.2 (Ne.symm hz)

theorem continuousOn_mobInv : ContinuousOn mobInv {w | w ≠ -1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw h => hw (eq_neg_of_add_eq_zero_left h)

theorem isPreconnected_of_leftInvOn {A : Set ℂ} {φ ψ : ℂ → ℂ} (hL : IsPreconnected (φ '' A))
    (hψ : ContinuousOn ψ (φ '' A)) (h : ∀ z ∈ A, ψ (φ z) = z) : IsPreconnected A := by
  have e : ψ '' (φ '' A) = A := by rw [image_image]; exact (image_congr h).trans (image_id' _)
  rw [← e]; exact hL.image _ hψ

theorem isPreconnected_re_eq_zero : IsPreconnected {w : ℂ | w.re = 0} := by
  have e : {w : ℂ | w.re = 0} = {w | w.re ≤ 0} ∩ {w | 0 ≤ w.re} := by
    ext; simp [le_antisymm_iff]
  rw [e]; exact ((convex_halfSpace_re_le 0).inter (convex_halfSpace_re_ge 0)).isPreconnected

theorem isPreconnected_im_eq (r : ℝ) : IsPreconnected {w : ℂ | w.im = r} := by
  have e : {w : ℂ | w.im = r} = {w | w.im ≤ r} ∩ {w | r ≤ w.im} := by
    ext; simp [le_antisymm_iff]
  rw [e]; exact ((convex_halfSpace_im_le r).inter (convex_halfSpace_im_ge r)).isPreconnected

/-- `φ` restricted to `s` is a proper map if it has a left inverse continuous on `φ '' s` and
`φ '' s` is closed: it is then a closed embedding. -/
theorem isProperMap_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) (hc : IsClosed (φ '' s)) :
    IsProperMap (s.domRestrict φ) :=
  (IsClosedEmbedding.mk (isEmbedding_domRestrict hφ hψ h)
    (by rw [range_domRestrict]; exact hc)).isProperMap

theorem re_mob_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : 0 ≤ (mob z).re := by
  have h := mob_re_mul z h1
  have hN := normSq_one_sub_pos h1
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  nlinarith

theorem image_mob_closedBall :
    mob '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 1 = 1}) = {w | 0 ≤ w.re} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
    exact re_mob_nonneg (mem_closedBall_zero_iff.1 hz) (by simpa using h1)
  · intro (hw : 0 ≤ w.re)
    refine ⟨mobInv w, ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, mob_mobInv (ne_neg_one_of_re_nonneg hw)⟩
    · rcases hw.lt_or_eq with h | h
      · exact (norm_mobInv_lt h).le
      · exact (norm_mobInv_eq h.symm).le
    · simpa using mobInv_ne_one (ne_neg_one_of_re_nonneg hw)

theorem sphere_diff_one_eq :
    Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1} = mobInv '' {w | w.re = 0} := by
  ext z
  simp only [Set.mem_sdiff, mem_sphere_zero_iff_norm, mem_ofPred_eq, pow_one, mem_image]
  constructor
  · rintro ⟨hz, h1⟩; exact ⟨mob z, re_mob_eq_zero hz h1, mobInv_mob h1⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨norm_mobInv_eq hw, mobInv_ne_one (ne_neg_one_of_re_nonneg hw.ge)⟩

/-- The right half-plane is a monogon of the imaginary axis: `z ↦ (1 + z)/(1 - z)` takes the
open disc onto it and the circle minus `1` onto the axis.
Catalogue: qt-def-monogon. -/
theorem isComplementaryMonogon_halfPlane :
    IsComplementaryMonogon {w : ℂ | w.re = 0} {w | 0 < w.re} := by
  have hs := sphere_diff_one_eq
  have hsc : IsPreconnected (Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1}) := by
    rw [hs]
    exact isPreconnected_re_eq_zero.image _
      (continuousOn_mobInv.mono fun w hw => ne_neg_one_of_re_nonneg (le_of_eq (Eq.symm hw)))
  refine ⟨⟨1, by simp, ?_⟩, mob, continuousOn_mob.mono fun z hz => by simpa using hz.2, ?_, ?_,
    ?_, fun z hz => ?_⟩
  · refine (connectedComponentIn_eq_of (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (fun w hw => hw.ne') (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt Complex.continuous_re continuous_const)
      (disjoint_left.2 fun w (h₁ : 0 < w.re) (h₂ : w.re < 0) => lt_asymm h₁ h₂)
      (fun w (hw : w.re ≠ 0) => show 0 < w.re ∨ w.re < 0 from (lt_or_gt_of_ne hw).symm)
      (fun w hw => hw.2) (by simp)).symm
  · refine isProperMap_domRestrict (continuousOn_mob.mono fun z hz => by simpa using hz.2)
      (continuousOn_mobInv.mono fun w hw => ?_) (fun z hz => mobInv_mob (by simpa using hz.2)) ?_
    · rw [image_mob_closedBall] at hw
      exact ne_neg_one_of_re_nonneg hw
    · rw [image_mob_closedBall]
      exact isClosed_le continuous_const Complex.continuous_re
  · refine isEmbedding_domRestrict
      (continuousOn_mob.mono fun z hz => ne_one_of_norm_lt (mem_ball_zero_iff.1 hz))
      (continuousOn_mobInv.mono ?_)
      fun z hz => mobInv_mob (ne_one_of_norm_lt (mem_ball_zero_iff.1 hz))
    rintro _ ⟨z, hz, rfl⟩
    exact ne_neg_one_of_re_nonneg (re_mob_pos (mem_ball_zero_iff.1 hz)).le
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact re_mob_pos (mem_ball_zero_iff.1 hz)
    · intro hw
      exact ⟨mobInv w, mem_ball_zero_iff.2 (norm_mobInv_lt hw),
        mob_mobInv (ne_neg_one_of_re_nonneg (le_of_lt hw))⟩
  · have hz1 : z ≠ 1 := by simpa using hz.2
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    rw [hsc.connectedComponentIn hz]
    refine ⟨isEmbedding_domRestrict (continuousOn_mob.mono fun z hz => by simpa using hz.2)
      (continuousOn_mobInv.mono ?_) fun z hz => mobInv_mob (by simpa using hz.2), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ne_neg_one_of_re_nonneg
        (re_mob_eq_zero (mem_sphere_zero_iff_norm.1 hz.1) (by simpa using hz.2)).ge
    · rw [isPreconnected_re_eq_zero.connectedComponentIn (re_mob_eq_zero hzn hz1), hs,
        image_image]
      exact (image_congr fun w hw => mob_mobInv (ne_neg_one_of_re_nonneg (le_of_eq
        (Eq.symm hw)))).trans (image_id' _)

theorem sq_eq_one_iff' {z : ℂ} : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  rw [sq, mul_self_eq_one_iff]

theorem mob_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    mob z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases (re_mob_nonneg hz h1).lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun him => mob_ne_zero h1 h2 (Complex.ext ?_ ?_) <;> simp [← h, him]

theorem im_ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    z.im ≠ 0 := by
  intro h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hz
  rcases (abs_eq zero_le_one).1 hz with h' | h'
  · exact h1 (by rw [e, h']; simp)
  · exact h2 (by rw [e, h']; simp)

/-- `ψ = mobInv ∘ exp`, the left inverse of `log ∘ mob`. -/
theorem continuousOn_psi :
    ContinuousOn (fun w => mobInv (Complex.exp w)) {w | 0 ≤ (Complex.exp w).re} :=
  continuousOn_mobInv.comp Complex.continuous_exp.continuousOn fun _ hw =>
    ne_neg_one_of_re_nonneg hw

theorem psi_phi {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    mobInv (Complex.exp (Complex.log (mob z))) = z := by
  rw [Complex.exp_log (mob_ne_zero h1 h2), mobInv_mob h1]

theorem re_exp_phi_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    0 ≤ (Complex.exp (Complex.log (mob z))).re := by
  rw [Complex.exp_log (mob_ne_zero h1 h2)]; exact re_mob_nonneg hz h1

theorem ne_one_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ 1 := by rintro rfl; simp at h
theorem ne_neg_one_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ -1 := by rintro rfl; simp at h

theorem image_arc_upper :
    (fun z => Complex.log (mob z)) '' {z : ℂ | ‖z‖ = 1 ∧ 0 < z.im} = {w | w.im = π / 2} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, him⟩, rfl⟩
    have h1 := ne_one_of_im_ne him.ne'
    have h := mob_im_mul z h1
    have hN := normSq_one_sub_pos h1
    show (Complex.log (mob z)).im = π / 2
    rw [Complex.log_im, Complex.arg_eq_pi_div_two_iff]
    exact ⟨re_mob_eq_zero hz h1, by nlinarith⟩
  · intro (hw : w.im = π / 2)
    have hre : (Complex.exp w).re = 0 := by simp [Complex.exp_re, hw]
    have him : 0 < (Complex.exp w).im := by simp [Complex.exp_im, hw, Real.exp_pos]
    have hne := ne_neg_one_of_re_nonneg hre.ge
    have h := mobInv_im_mul _ hne
    have hN := normSq_add_one_pos hne
    refine ⟨mobInv (Complex.exp w), ⟨norm_mobInv_eq hre, by nlinarith⟩, ?_⟩
    show Complex.log (mob (mobInv (Complex.exp w))) = w
    rw [mob_mobInv hne, Complex.log_exp (by linarith [pi_pos]) (by linarith [pi_pos])]

theorem image_arc_lower :
    (fun z => Complex.log (mob z)) '' {z : ℂ | ‖z‖ = 1 ∧ z.im < 0} = {w | w.im = -(π / 2)} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, him⟩, rfl⟩
    have h1 := ne_one_of_im_ne him.ne
    have h := mob_im_mul z h1
    have hN := normSq_one_sub_pos h1
    show (Complex.log (mob z)).im = -(π / 2)
    rw [Complex.log_im, Complex.arg_eq_neg_pi_div_two_iff]
    exact ⟨re_mob_eq_zero hz h1, by nlinarith⟩
  · intro (hw : w.im = -(π / 2))
    have hre : (Complex.exp w).re = 0 := by simp [Complex.exp_re, hw]
    have him : (Complex.exp w).im < 0 := by simp [Complex.exp_im, hw, Real.exp_pos]
    have hne := ne_neg_one_of_re_nonneg hre.ge
    have h := mobInv_im_mul _ hne
    have hN := normSq_add_one_pos hne
    refine ⟨mobInv (Complex.exp w), ⟨norm_mobInv_eq hre, by nlinarith⟩, ?_⟩
    show Complex.log (mob (mobInv (Complex.exp w))) = w
    rw [mob_mobInv hne, Complex.log_exp (by linarith [pi_pos]) (by linarith [pi_pos])]

/-- One side of the strip bigon: the arc `A ∋ z` of the circle is the component of `z`, and
`log ∘ mob` embeds it onto the line `L`, the component of `C` it meets. -/
theorem bigon_side {A L u v : Set ℂ} {z : ℂ} (hz : z ∈ A)
    (hA : A ⊆ Metric.sphere 0 1 \ {z | z ^ 2 = 1}) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hs : Metric.sphere 0 1 \ {z | z ^ 2 = 1} ⊆ u ∪ v)
    (hsu : (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) ∩ u ⊆ A) (hzu : z ∈ u)
    (himg : (fun z => Complex.log (mob z)) '' A = L)
    (hL : IsPreconnected L) (hLC : connectedComponentIn {w : ℂ | w.im = π / 2 ∨ w.im = -(π / 2)}
      (Complex.log (mob z)) = L) :
    IsEmbedding ((connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z).domRestrict
        fun z => Complex.log (mob z)) ∧
      (fun z => Complex.log (mob z)) ''
        connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z =
        connectedComponentIn {w : ℂ | w.im = π / 2 ∨ w.im = -(π / 2)} (Complex.log (mob z)) := by
  have hA' : ∀ z ∈ A, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 := fun z hz => by
    obtain ⟨h₁, h₂⟩ := hA hz
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
    exact ⟨(mem_sphere_zero_iff_norm.1 h₁).le, h₂⟩
  have hφ : ContinuousOn (fun z => Complex.log (mob z)) A :=
    (continuousOn_mob.mono fun z hz => (hA' z hz).2.1).clog fun z hz =>
      mob_mem_slitPlane (hA' z hz).1 (hA' z hz).2.1 (hA' z hz).2.2
  have hψ : ContinuousOn (fun w => mobInv (Complex.exp w)) ((fun z => Complex.log (mob z)) '' A) :=
    continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hA' z hz).1 (hA' z hz).2.1
      (hA' z hz).2.2
  have hinv : ∀ z ∈ A, mobInv (Complex.exp (Complex.log (mob z))) = z := fun z hz =>
    psi_phi (hA' z hz).2.1 (hA' z hz).2.2
  have hcomp : connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z = A :=
    connectedComponentIn_eq_of (isPreconnected_of_leftInvOn (himg ▸ hL) hψ hinv) hz hA hu hv
      huv hs hsu hzu
  rw [hcomp, hLC, himg]
  exact ⟨isEmbedding_domRestrict hφ hψ hinv, rfl⟩

theorem image_logMob_closedBall :
    (fun z => Complex.log (mob z)) '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 2 = 1}) =
      {w | -(π / 2) ≤ w.im ∧ w.im ≤ π / 2} := by
  have hpi := pi_pos
  ext w
  constructor
  · rintro ⟨z, ⟨hz, h2⟩, rfl⟩
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h2
    have h := Complex.abs_arg_le_pi_div_two_iff.2
      (re_mob_nonneg (mem_closedBall_zero_iff.1 hz) h2.1)
    show -(π / 2) ≤ (Complex.log (mob z)).im ∧ (Complex.log (mob z)).im ≤ π / 2
    rw [Complex.log_im]; exact abs_le.1 h
  · rintro ⟨h₁, h₂⟩
    have hre : 0 ≤ (Complex.exp w).re := by
      rw [Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le (cos_nonneg_of_mem_Icc ⟨h₁, h₂⟩)
    have hne := ne_neg_one_of_re_nonneg hre
    refine ⟨mobInv (Complex.exp w), ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, ?_⟩
    · rcases hre.lt_or_eq with h | h
      · exact (norm_mobInv_lt h).le
      · exact (norm_mobInv_eq h.symm).le
    · rw [mem_ofPred_eq, sq_eq_one_iff', not_or]
      refine ⟨mobInv_ne_one hne, fun h => Complex.exp_ne_zero w ?_⟩
      have h' : Complex.exp w + 1 ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      rw [mobInv, div_eq_iff h'] at h
      linear_combination h / 2
    · show Complex.log (mob (mobInv (Complex.exp w))) = w
      rw [mob_mobInv hne, Complex.log_exp (by linarith) (by linarith)]

/-- The strip `|Im w| < π/2` is a bigon of its two edge lines: `log((1 + z)/(1 - z))` takes the
open disc onto it and the two arcs of the circle minus `±1` onto the two lines, and is a proper
map of the closed disc minus `±1` onto the closed strip.
Catalogue: qt-def-bigon. -/
theorem isComplementaryBigon_strip :
    IsComplementaryBigon {w : ℂ | w.im = π / 2 ∨ w.im = -(π / 2)}
      {w | -(π / 2) < w.im ∧ w.im < π / 2} := by
  have hpi := pi_pos
  have hstrip : IsPreconnected {w : ℂ | -(π / 2) < w.im ∧ w.im < π / 2} :=
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hD : ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 2 = 1}, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 :=
    fun z hz => by
      obtain ⟨h₁, h₂⟩ := hz
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
      exact ⟨mem_closedBall_zero_iff.1 h₁, h₂⟩
  refine ⟨⟨0, by
    simp only [mem_compl_iff, mem_ofPred_eq, Complex.zero_im]; rintro (h | h) <;> linarith, ?_⟩,
    fun z => Complex.log (mob z), ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · refine (connectedComponentIn_eq_of (u := {w : ℂ | -(π / 2) < w.im ∧ w.im < π / 2})
      (v := {w : ℂ | π / 2 < w.im} ∪ {w | w.im < -(π / 2)}) hstrip (by simp; linarith) ?_
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((isOpen_lt continuous_const Complex.continuous_im).union
        (isOpen_lt Complex.continuous_im continuous_const))
      ?_ ?_ (fun w hw => hw.2) (by simp; linarith)).symm
    · rintro w ⟨h₁, h₂⟩ (h | h) <;> linarith
    · refine disjoint_left.2 fun w ⟨h₁, h₂⟩ h => ?_
      rcases h with (h : π / 2 < w.im) | (h : w.im < -(π / 2)) <;> linarith
    · intro w (hw : ¬ (w.im = π / 2 ∨ w.im = -(π / 2)))
      simp only [not_or] at hw
      rcases lt_or_gt_of_ne hw.1 with h | h
      · rcases lt_or_gt_of_ne hw.2 with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inl ⟨h', h⟩
      · exact Or.inr (Or.inl h)
  · exact (continuousOn_mob.mono fun z hz => (hD z hz).2.1).clog fun z hz =>
      mob_mem_slitPlane (hD z hz).1 (hD z hz).2.1 (hD z hz).2.2
  · refine isProperMap_domRestrict ((continuousOn_mob.mono fun z hz => (hD z hz).2.1).clog
      fun z hz => mob_mem_slitPlane (hD z hz).1 (hD z hz).2.1 (hD z hz).2.2)
      (continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hD z hz).1 (hD z hz).2.1
        (hD z hz).2.2) (fun z hz => psi_phi (hD z hz).2.1 (hD z hz).2.2) ?_
    rw [image_logMob_closedBall]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  · have hB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 := fun z hz => by
      have h := mem_ball_zero_iff.1 hz
      refine ⟨h.le, ne_one_of_norm_lt h, ?_⟩
      rintro rfl; simp at h
    refine isEmbedding_domRestrict ((continuousOn_mob.mono fun z hz => (hB z hz).2.1).clog
      fun z hz => mob_mem_slitPlane (hB z hz).1 (hB z hz).2.1 (hB z hz).2.2)
      (continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hB z hz).1 (hB z hz).2.1
        (hB z hz).2.2) fun z hz => psi_phi (hB z hz).2.1 (hB z hz).2.2
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
        (Or.inl (re_mob_pos (mem_ball_zero_iff.1 hz))))
      show -(π / 2) < (Complex.log (mob z)).im ∧ (Complex.log (mob z)).im < π / 2
      rw [Complex.log_im]; exact h
    · rintro ⟨h₁, h₂⟩
      have hre : 0 < (Complex.exp w).re := by
        rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (cos_pos_of_mem_Ioo ⟨h₁, h₂⟩)
      refine ⟨mobInv (Complex.exp w), mem_ball_zero_iff.2 (norm_mobInv_lt hre), ?_⟩
      show Complex.log (mob (mobInv (Complex.exp w))) = w
      rw [mob_mobInv (ne_neg_one_of_re_nonneg hre.le),
        Complex.log_exp (by linarith) (by linarith)]
  · have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    have h₂ := hz.2
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
    have him := im_ne_zero_of_norm_eq_one hzn h₂.1 h₂.2
    have hsub : ∀ y : ℂ, ‖y‖ = 1 → y.im ≠ 0 → y ∈ Metric.sphere 0 1 \ {z | z ^ 2 = 1} := by
      intro y hy hpy
      refine ⟨mem_sphere_zero_iff_norm.2 hy, ?_⟩
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or]
      exact ⟨ne_one_of_im_ne hpy, ne_neg_one_of_im_ne hpy⟩
    have hcover : Metric.sphere (0 : ℂ) 1 \ {z | z ^ 2 = 1} ⊆
        {z | 0 < z.im} ∪ {z | z.im < 0} := fun y ⟨hy, hy₂⟩ => by
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at hy₂
      exact (lt_or_gt_of_ne (im_ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hy)
        hy₂.1 hy₂.2)).symm
    have huo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hlo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hdisj : Disjoint {z : ℂ | 0 < z.im} {z | z.im < 0} :=
      disjoint_left.2 fun y (h₁ : 0 < y.im) (h₂ : y.im < 0) => lt_asymm h₁ h₂
    have hCcover : {w : ℂ | w.im = π / 2 ∨ w.im = -(π / 2)} ⊆
        {z | 0 < z.im} ∪ {z | z.im < 0} := by
      rintro w (h | h)
      · exact Or.inl (show 0 < w.im by linarith)
      · exact Or.inr (show w.im < 0 by linarith)
    rcases lt_or_gt_of_ne him with h | h
    · have hzA : z ∈ {z : ℂ | ‖z‖ = 1 ∧ z.im < 0} := ⟨hzn, h⟩
      have hφz : Complex.log (mob z) ∈ {w : ℂ | w.im = -(π / 2)} :=
        image_arc_lower ▸ mem_image_of_mem _ hzA
      refine bigon_side hzA (fun y hy => hsub y hy.1 hy.2.ne) hlo huo hdisj.symm
        (hcover.trans (union_comm _ _).le)
        (fun y ⟨hy, hy'⟩ => ⟨mem_sphere_zero_iff_norm.1 hy.1, hy'⟩)
        h image_arc_lower (isPreconnected_im_eq _) ?_
      refine connectedComponentIn_eq_of (isPreconnected_im_eq _) hφz (fun w hw => Or.inr hw) hlo
        huo hdisj.symm (hCcover.trans (union_comm _ _).le) ?_ (show _ < (0 : ℝ) from ?_)
      · rintro w ⟨h₁ | h₁, (h₂ : w.im < 0)⟩
        · linarith
        · exact h₁
      · rw [show (Complex.log (mob z)).im = -(π / 2) from hφz]; linarith
    · have hzA : z ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 < z.im} := ⟨hzn, h⟩
      have hφz : Complex.log (mob z) ∈ {w : ℂ | w.im = π / 2} :=
        image_arc_upper ▸ mem_image_of_mem _ hzA
      refine bigon_side hzA (fun y hy => hsub y hy.1 hy.2.ne') huo hlo hdisj hcover
        (fun y ⟨hy, hy'⟩ => ⟨mem_sphere_zero_iff_norm.1 hy.1, hy'⟩) h image_arc_upper
        (isPreconnected_im_eq _) ?_
      refine connectedComponentIn_eq_of (isPreconnected_im_eq _) hφz (fun w hw => Or.inl hw) huo
        hlo hdisj hCcover ?_ (show (0 : ℝ) < _ from ?_)
      · rintro w ⟨h₁ | h₁, (h₂ : 0 < w.im)⟩
        · exact h₁
        · linarith
      · rw [show (Complex.log (mob z)).im = π / 2 from hφz]; linarith

/-- The strip `0 < Re w < 1` is no monogon of its two edge lines (it completes to a disc minus two
boundary points): a proper `φ` on the disc minus `1` has a closed image, which holds the closure of
the strip, so both lines meet the image of the circle minus `1`; that image is connected and lies
in the two lines, so it lies in one.
Catalogue: qt-def-monogon. -/
theorem not_isComplementaryMonogon_strip :
    ¬ IsComplementaryMonogon {w : ℂ | w.re = 0 ∨ w.re = 1} {w | 0 < w.re ∧ w.re < 1} := by
  rintro ⟨-, φ, hc, hp, -, hU, hs⟩
  have hR : IsClosed (φ '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 1 = 1})) := by
    rw [← range_domRestrict]; exact hp.isClosedMap.isClosed_range
  have hAC : φ '' (Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1}) ⊆
      {w : ℂ | w.re = 0 ∨ w.re = 1} := by
    rintro _ ⟨z, hz, rfl⟩
    have := mem_image_of_mem φ (mem_connectedComponentIn hz)
    rw [(hs z hz).2] at this
    exact connectedComponentIn_subset _ _ this
  have hAp : IsPreconnected (φ '' (Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1})) := by
    refine IsPreconnected.image ?_ _
      (hc.mono (sdiff_subset_sdiff_left Metric.sphere_subset_closedBall))
    rw [sphere_diff_one_eq]
    exact isPreconnected_re_eq_zero.image _
      (continuousOn_mobInv.mono fun w hw => ne_neg_one_of_re_nonneg (le_of_eq (Eq.symm hw)))
  have hUsub : {w : ℂ | 0 < w.re ∧ w.re < 1} ⊆
      φ '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 1 = 1}) := by
    rw [← hU]
    refine image_mono fun z hz => ⟨Metric.ball_subset_closedBall hz, ?_⟩
    simpa using ne_one_of_norm_lt (mem_ball_zero_iff.1 hz)
  have hcl : ∀ r : ℝ, (r = 0 ∨ r = 1) →
      (r : ℂ) ∈ φ '' (Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1}) := by
    intro r hr
    have hclU : (r : ℂ) ∈ closure {w : ℂ | 0 < w.re ∧ w.re < 1} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ', hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < ε :=
        ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
          (min_le_left _ _).trans_lt (by linarith)⟩
      rcases hr with rfl | rfl
      · refine ⟨(δ : ℂ), ?_, ?_⟩
        · show 0 < (δ : ℂ).re ∧ (δ : ℂ).re < 1
          rw [Complex.ofReal_re]; constructor <;> linarith
        · rw [Complex.dist_of_im_eq (by simp)]; simp only [Complex.ofReal_re]
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · refine ⟨((1 - δ : ℝ) : ℂ), ?_, ?_⟩
        · show 0 < ((1 - δ : ℝ) : ℂ).re ∧ ((1 - δ : ℝ) : ℂ).re < 1
          rw [Complex.ofReal_re]; constructor <;> linarith
        · rw [Complex.dist_of_im_eq (by simp)]; simp only [Complex.ofReal_re]
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨z, ⟨hz, hz1⟩, hzr⟩ := hR.closure_subset_iff.2 hUsub hclU
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · have hzU : φ z ∈ {w : ℂ | 0 < w.re ∧ w.re < 1} := by
        rw [← hU]; exact mem_image_of_mem φ (mem_ball_zero_iff.2 h)
      rw [hzr] at hzU
      rcases hr with rfl | rfl <;> simp at hzU
    · exact ⟨z, ⟨mem_sphere_zero_iff_norm.2 h, hz1⟩, hzr⟩
  have hre := (hAp.image _ Complex.continuous_re.continuousOn).Icc_subset
    (mem_image_of_mem _ (hcl 0 (Or.inl rfl))) (mem_image_of_mem _ (hcl 1 (Or.inr rfl)))
  obtain ⟨w, hw, hw2⟩ := hre (show (1 / 2 : ℝ) ∈ Icc ((0 : ℝ) : ℂ).re ((1 : ℝ) : ℂ).re from
    ⟨by rw [Complex.ofReal_re]; norm_num, by rw [Complex.ofReal_re]; norm_num⟩)
  rcases hAC hw with h | h <;> rw [hw2] at h <;> norm_num at h

/-- An outermost triangle has a side in an arc of `A₁`: with `A₁ = ∅` there is none.
Catalogue: qt-def-outermost-triangle. -/
theorem not_isOutermostTriangle_empty (A₂ : Set (Set ℂ)) (P Δ : Set ℂ) :
    ¬ IsOutermostTriangle ∅ A₂ P Δ := by
  rintro ⟨e, -, -, -, -, -, ⟨a, ha, -⟩, -⟩
  exact ha

/-- An outermost triangle misses the marked points: none if every point of `D²` is marked.
Catalogue: qt-def-outermost-triangle. -/
theorem not_isOutermostTriangle_disc (A₁ A₂ : Set (Set ℂ)) (Δ : Set ℂ) :
    ¬ IsOutermostTriangle A₁ A₂ (Metric.closedBall 0 1) Δ := by
  rintro ⟨e, -, rfl, hsub, hdisj, -⟩
  exact hdisj.ne_of_mem (mem_range_self (vertex 0)) (hsub (mem_range_self (vertex 0))) rfl

/-- An outermost triangle has a side on `∂D²`.
Catalogue: qt-def-outermost-triangle. -/
theorem exists_norm_eq_one_of_isOutermostTriangle {A₁ A₂ : Set (Set ℂ)} {P Δ : Set ℂ}
    (h : IsOutermostTriangle A₁ A₂ P Δ) : ∃ z ∈ Δ, ‖z‖ = 1 := by
  obtain ⟨e, -, rfl, -, -, hb, -⟩ := h
  exact ⟨e (vertex 0), mem_range_self _, hb _ (by simp [vertex])⟩

namespace Twist

variable {g : ℕ} {V : Finset (ClosedSurface g)} {k : ℕ} (c : TransverseCut.{0} V k)

/-- `ℓ = 0`: each interval `[0,1]_m` is collapsed onto the point `p_m = h₀(j₁ m)`.
Catalogue: qt-def-fractional-dehn-twist. -/
theorem twistMap_zero_inr (m : Fin k) (t : I) :
    c.twistMap 0 (Quot.mk (c.TwistRel 0) (.inr (m, t))) = c.map (c.j₁ m) := by
  change c.curve (Circle.exp (2 * π * ((0 : ℤ) : ℝ) * (t : ℝ) / k) *
    Circle.exp (2 * π * (m : ℕ) / k)) = _
  simp [c.map_j₁]

/-- A full twist (`ℓ = k = 2`): the midpoint of `[0,1]_m` goes halfway round `C`, to `-p_m`.
Catalogue: qt-def-fractional-dehn-twist. -/
theorem twistMap_two_half (c : TransverseCut.{0} V 2) (m : Fin 2) :
    c.twistMap 2 (Quot.mk (c.TwistRel 2) (.inr (m, half))) =
      c.curve (Circle.exp π * Circle.exp (2 * π * (m : ℕ) / (2 : ℕ))) := by
  change c.curve (Circle.exp (2 * π * ((2 : ℤ) : ℝ) * (half : ℝ) / ((2 : ℕ) : ℝ)) *
    Circle.exp (2 * π * (m : ℕ) / ((2 : ℕ) : ℝ))) = _
  congr 3
  norm_num [half]; ring

/-- The end `1_m` of the interval `m` is glued to `j₂(p_{m+ℓ})`.
Catalogue: qt-def-fractional-dehn-twist. -/
theorem mk_inr_one_eq (ℓ : ℤ) (m n : Fin k) (h : (k : ℤ) ∣ ((m : ℕ) : ℤ) + ℓ - (n : ℕ)) :
    (Quot.mk (c.TwistRel ℓ) (.inr (m, 1)) : c.TwistDomain ℓ) = Quot.mk _ (.inl (c.j₂ n)) :=
  Quot.sound ⟨m, Or.inr ⟨n, h, rfl, rfl⟩⟩

/-- `Γ₀` is cut: the two boundary points `j₁`, `j₂` over the cut points are distinct.
Catalogue: qt-def-fractional-dehn-twist. -/
theorem j₁_ne_j₂ (m m' : Fin k) : c.j₁ m ≠ c.j₂ m' := fun h =>
  Sum.inl_ne_inr (c.injective_j (show Sum.elim c.j₁ c.j₂ (.inl m) = Sum.elim c.j₁ c.j₂ (.inr m')
    from h))

/-- The only points of `Γ₀` over `C` are the boundary points `j₁`, `j₂`.
Catalogue: qt-def-fractional-dehn-twist. -/
theorem mem_range_j_of_map_mem (x : c.Cut) (hx : c.map x ∈ range c.curve) :
    x ∈ range c.j₁ ∪ range c.j₂ := by
  rw [← c.preimage_curve]; exact hx

/-- A point of the open 2-cell as a point of the sphere `F_{0,0} = F̄₀ ∖ ∅`. -/
def cellPt : C(Metric.ball (0 : ℂ) 1, FiniteTypeSurface 0 ∅) where
  toFun z := ⟨Quotient.mk _ ⟨z, Metric.ball_subset_closedBall z.2⟩, Finset.notMem_empty _⟩
  continuous_toFun := (continuous_quotient_mk'.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem cellPt_injective : Function.Injective cellPt := fun z w h => by
  have := eq_of_mk_eq (g := 0) (mem_ball_zero_iff.1 w.2) (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.mk.inj this)

/-- `z ↦ z(1 - ‖z‖)` on `F̄_g`: well defined as the boundary goes to `0`. -/
def squash (g : ℕ) : C(ClosedSurface g, ℂ) where
  toFun := Quotient.lift (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ) * (1 - ‖(z : ℂ)‖ : ℝ))
    fun a b h => by
      have h' := Setoid.ker_def.1 h
      unfold Canon.Skein.polygonCode at h'
      have ha := mem_closedBall_zero_iff.1 a.2
      have hb := mem_closedBall_zero_iff.1 b.2
      by_cases hza : ‖(a : ℂ)‖ < 1 <;> by_cases hzb : ‖(b : ℂ)‖ < 1
      · rw [if_pos hza, if_pos hzb] at h'; rw [Sum.inl_injective h']
      · rw [if_pos hza, if_neg hzb] at h'; cases h'
      · rw [if_neg hza, if_pos hzb] at h'; cases h'
      · rw [le_antisymm ha (not_lt.1 hza), le_antisymm hb (not_lt.1 hzb)]; simp
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _

/-- The circle `‖z‖ = 1/2` of the sphere, counterclockwise. -/
def halfCircle : C(Circle, FiniteTypeSurface 0 ∅) :=
  cellPt.comp ⟨fun z => ⟨(z : ℂ) / 2, by
    rw [mem_ball_zero_iff, norm_div, Circle.norm_coe]; norm_num⟩, by fun_prop⟩

theorem halfCircle_apply (z : Circle) :
    (halfCircle z).1 = Quotient.mk _ ⟨(z : ℂ) / 2, by
      rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]; norm_num⟩ := rfl

theorem isEmbedding_halfCircle : IsEmbedding halfCircle := by
  refine IsEmbedding.of_comp halfCircle.continuous ((squash 0).continuous.comp
    continuous_subtype_val) ?_
  have : ((squash 0) ∘ Subtype.val) ∘ halfCircle = (fun w => (1 / 4 : ℂ) * w) ∘ Subtype.val := by
    funext z
    change (z : ℂ) / 2 * ((1 - ‖(z : ℂ) / 2‖ : ℝ) : ℂ) = 1 / 4 * z
    rw [norm_div, Circle.norm_coe]; push_cast; norm_num; ring
  rw [this]
  exact (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).isEmbedding.comp IsEmbedding.subtypeVal

theorem exp_half_hasDerivAt :
    HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) / 2) (Complex.I / 2) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).div_const 2
  have e : (fun u : ℝ => (Circle.exp u : ℂ) / 2) =
      fun x => Complex.exp (((id x : ℝ) : ℂ) * Complex.I) / 2 := by
    funext u; simp [Circle.coe_exp]
  rw [e]; exact this.congr_deriv (by simp)

/-- The circle has velocity `i/2` at `1`. -/
theorem hasCellVelocity_halfCircle :
    FiniteTypeSurface.HasCellVelocity halfCircle 1 (Complex.I / 2) :=
  ⟨fun u => ⟨(Circle.exp u : ℂ) / 2, by
    rw [mem_ball_zero_iff, norm_div, Circle.norm_coe]; norm_num⟩, exp_half_hasDerivAt,
    Eventually.of_forall fun u => by rw [one_mul]; rfl⟩

theorem hasCellVelocity_halfCircle_unique {w : ℂ}
    (h : FiniteTypeSurface.HasCellVelocity halfCircle 1 w) : w = Complex.I / 2 := by
  obtain ⟨a, ha, hev⟩ := h
  refine ha.unique (exp_half_hasDerivAt.congr_of_eventuallyEq (hev.mono fun u hu => ?_))
  rw [one_mul, halfCircle_apply] at hu
  exact (congrArg Subtype.val (eq_of_mk_eq (mem_ball_zero_iff.1 (a u).2) hu)).symm

theorem cellPt_mem_range_halfCircle (b : Metric.ball (0 : ℂ) 1) :
    cellPt b ∈ range halfCircle ↔ ‖(b : ℂ)‖ = 1 / 2 := by
  constructor
  · rintro ⟨z, hz⟩
    have h := congrArg Subtype.val (cellPt_injective hz)
    change (z : ℂ) / 2 = b at h
    rw [← h, norm_div, Circle.norm_coe]; norm_num
  · intro h
    refine ⟨(⟨2 * (b : ℂ), ?_⟩ : Submonoid.unitSphere ℂ), congrArg cellPt (Subtype.ext ?_)⟩
    · change 2 * (b : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, h]; norm_num
    · change 2 * (b : ℂ) / 2 = b; ring

end Twist

/-- The point `(1/3, 1/3, 1/3)` of the open triangle. -/
def baryThird : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩, fun j => by fin_cases j <;> norm_num⟩

/-- The point `(1/2, 1/4, 1/4)` of the open triangle. -/
def baryHalf : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 2, 1 / 4, 1 / 4], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩, fun j => by fin_cases j <;> norm_num⟩

theorem baryThird_apply (j : Fin 3) : (baryThird.1 : Fin 3 → ℝ) j = 1 / 3 := by
  rcases fin3_cases j with rfl | rfl | rfl <;> rfl

/-- One face whose three sides are three boundary edges. -/
abbrev triangleTriangulation : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    show Nat.card {p : Unit × Fin 3 // p.2 = e} ∈ [1, 2]
    have h : Nat.card {p : Unit × Fin 3 // p.2 = e} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
        (x.2.trans y.2.symm))⟩, ⟨⟨((), e), rfl⟩⟩⟩
    rw [h]
    simp

/-- Agreement with the source on its test cases: the ideal triangle, a disc with three boundary
punctures and so none of the excluded monogon, bigon, once- or twice-punctured sphere, is
triangulable (one face, three boundary edges); a point is not (two interior points of a face would
be glued), so the notion is not vacuous.
Catalogue: qt-def-triangulable-surface. -/
theorem isIdealTriangulable_agreement :
    IsIdealTriangulable CombinatorialTriangulation.idealTriangle ∧ ¬IsIdealTriangulable Unit := by
  constructor
  · let e : (Σ _ : triangleTriangulation.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) ≃ₜ
        CombinatorialTriangulation.idealTriangle :=
      { toFun := fun p => ⟨p.2.1, p.2.2⟩
        invFun := fun y => ⟨(), ⟨y.1, y.2⟩⟩
        left_inv := fun ⟨(), _⟩ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_sigma fun _ => by fun_prop
        continuous_invFun := continuous_sigmaMk.comp (by fun_prop) }
    refine ⟨triangleTriangulation, ⟨⟨⟨e, e.continuous⟩, e.isQuotientMap, fun x y => ?_⟩⟩⟩
    constructor
    · intro h
      have : x = y := e.injective h
      subst this
      exact Relation.EqvGen.refl _
    · intro h
      induction h with
      | rel x y r =>
        obtain ⟨f, g, i, j, t, hne, hs, -⟩ := r
        exact absurd (Prod.ext (Subsingleton.elim f g) hs) hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨Δ, ⟨T⟩⟩
    obtain ⟨⟨f, -⟩, -⟩ := T.isQuotientMap.surjective ()
    let P : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := ⟨f, baryThird⟩
    let Q : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := ⟨f, baryHalf⟩
    have h := (T.apply_eq_iff P Q).1 (Subsingleton.elim _ _)
    have nP : ∀ (c : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) k s,
        c.2.1 = triangleEdge k s → c ≠ P := by
      rintro c k s hc rfl
      have := congrArg (fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) (k + 2)) hc
      simp only [P, baryThird_apply] at this
      have h0 : (1 / 3 : ℝ) = 0 := this.trans (triangleEdge_apply_add_two k s)
      norm_num at h0
    have hS : Equivalence (fun a b : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
        (a = P ↔ b = P)) := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    have key := hS.eqvGen_iff.1 (Relation.EqvGen.mono (by
      intro a b hab
      obtain ⟨-, -, i, j, t, -, -, -, ha, -, hb⟩ := hab
      exact ⟨fun h => absurd h (nP _ _ _ ha), fun h => absurd h (nP _ _ _ hb)⟩) P Q h)
    have hQP := congrArg (fun c : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
      (c.2.1 : Fin 3 → ℝ) 0) (key.1 rfl)
    change (1 / 2 : ℝ) = 1 / 3 at hQP
    norm_num at hQP

end ArcCurveSanity

namespace ComplementaryLemmas.FractionalTwist

open ArcCurveSanity ArcCurveSanity.Twist

/-- The closed curve `θ ↦ (1/2 + sin θ / 4) exp (i θ)` of the open cell. -/
def oval (θ : ℝ) : Metric.ball (0 : ℂ) 1 :=
  ⟨((1 / 2 + Real.sin θ / 4 : ℝ) : ℂ) * Circle.exp θ, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ]⟩

/-- The points of the oval in the plane. -/
theorem oval_coe (θ : ℝ) :
    (oval θ : ℂ) = ((1 / 2 + Real.sin θ / 4 : ℝ) : ℂ) * Circle.exp θ := rfl

/-- The distance of the points of the oval from `0`. -/
theorem norm_oval (θ : ℝ) : ‖(oval θ : ℂ)‖ = 1 / 2 + Real.sin θ / 4 := by
  rw [oval_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [Real.neg_one_le_sin θ])]

/-- The oval is continuous. -/
theorem continuous_oval : Continuous oval :=
  Continuous.subtype_mk (by fun_prop) _

/-- The curve `oval`, cut at its two points on the circle of radius `1/2`: the half outside the
circle, and the half inside. -/
def ovalHalves : C(I ⊕ I, Metric.ball (0 : ℂ) 1) where
  toFun := Sum.elim (fun t => oval (π * t)) fun t => oval (π + π * t)
  continuous_toFun := by
    refine Continuous.sumElim ?_ ?_ <;> exact continuous_oval.comp (by fun_prop)

/-- The half outside the circle. -/
theorem ovalHalves_inl (t : I) : ovalHalves (.inl t) = oval (π * t) := rfl

/-- The half inside the circle. -/
theorem ovalHalves_inr (t : I) : ovalHalves (.inr t) = oval (π + π * t) := rfl

/-- The velocity of the oval. -/
theorem hasDerivAt_oval (θ : ℝ) : HasDerivAt (fun u => (oval u : ℂ))
    (((Real.cos θ / 4 : ℝ) : ℂ) * Circle.exp θ +
      ((1 / 2 + Real.sin θ / 4 : ℝ) : ℂ) * (Circle.exp θ * Complex.I)) θ := by
  have h1 := (((Real.hasDerivAt_sin θ).div_const 4).const_add (1 / 2)).ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ)) (Circle.exp θ * Complex.I) θ := by
    have h := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
    simpa [Circle.coe_exp] using h
  exact h1.mul h2

/-- Two intervals form a 1-manifold. -/
theorem isTopologicalManifold_sum_unitInterval :
    TopManifold.IsTopologicalManifold 1 (I ⊕ I) := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart ?_
  rintro (x | x)
  · exact TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart_apply .inl x
  · exact TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart_apply .inr x

/-- The boundary of two intervals consists of their four ends. -/
theorem boundary_sum_unitInterval : TopManifold.boundary 1 (I ⊕ I) =
    range ![(.inr 1 : I ⊕ I), .inr 0] ∪ range ![(.inl 0 : I ⊕ I), .inl 1] := by
  ext (x | x)
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding .inl, TopManifold.boundary_unitInterval]
    simp [or_comm]
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding .inr, TopManifold.boundary_unitInterval]
    simp [eq_comm]

/-- On `[0, π]` the sine vanishes at the ends only. -/
theorem sin_pi_mul_eq_zero_iff (t : I) : Real.sin (π * t) = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra! h'
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => h'.1 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h'.2 (Subtype.ext e)
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne' h
  · rintro (rfl | rfl) <;> simp

/-- The oval meets the circle of radius `1/2` at the ends of its two halves only. -/
theorem oval_preimage :
    (cellPt.comp ovalHalves) ⁻¹' range halfCircle =
      range ![(.inr 1 : I ⊕ I), .inr 0] ∪ range ![(.inl 0 : I ⊕ I), .inl 1] := by
  ext (t | t) <;> rw [mem_preimage, ContinuousMap.comp_apply, cellPt_mem_range_halfCircle]
  · change ‖(oval (π * t) : ℂ)‖ = 1 / 2 ↔ _
    rw [norm_oval, add_eq_left, div_eq_zero_iff, or_iff_left (by norm_num),
      sin_pi_mul_eq_zero_iff]
    simp [or_comm]
  · change ‖(oval (π + π * t) : ℂ)‖ = 1 / 2 ↔ _
    rw [norm_oval, add_eq_left, div_eq_zero_iff, or_iff_left (by norm_num), add_comm,
      Real.sin_add_pi, neg_eq_zero, sin_pi_mul_eq_zero_iff]
    simp [eq_comm]

/-- The circle has velocity `-i/2` at `-1`. -/
theorem hasCellVelocity_halfCircle_neg_one :
    FiniteTypeSurface.HasCellVelocity halfCircle (Circle.exp π) (-(Complex.I / 2)) := by
  refine ⟨fun u => ⟨-((Circle.exp u : ℂ) / 2), by
    rw [mem_ball_zero_iff, norm_neg, norm_div, Circle.norm_coe]; norm_num⟩,
    exp_half_hasDerivAt.neg, Eventually.of_forall fun u => ?_⟩
  rw [halfCircle_apply]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  simp [Circle.coe_exp]
  ring

/-- At `1/2` the oval leaves the disc of radius `1/2`. -/
theorem isDirectCrossing_oval_one :
    FiniteTypeSurface.IsDirectCrossing (cellPt.comp ovalHalves) halfCircle (.inr 1) (.inl 0) 1 := by
  have c₁ : Continuous fun u : ℝ => (.inr (projIcc 0 1 zero_le_one (1 + u / π)) : I ⊕ I) :=
    continuous_inr.comp (continuous_projIcc.comp (by fun_prop))
  have c₂ : Continuous fun u : ℝ => (.inl (projIcc 0 1 zero_le_one (u / π)) : I ⊕ I) :=
    continuous_inl.comp (continuous_projIcc.comp (by fun_prop))
  refine ⟨_, _, oval, _, Complex.I / 2, (c₁.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
    (c₂.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds, ?_, ?_, hasDerivAt_oval 0,
    hasCellVelocity_halfCircle, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with u hu
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change (oval (π + π * (projIcc (0 : ℝ) 1 _ (1 + u / π) : ℝ)) : ℂ) = oval u
    have h1 : -1 ≤ u / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [hu.1]
    have h2 : u / π ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2.le Real.pi_pos.le
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    rw [show π + π * (1 + u / π) = u + 2 * π by field_simp; ring, oval_coe, oval_coe,
      Real.sin_add_two_pi, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change (oval (π * (projIcc (0 : ℝ) 1 _ (u / π) : ℝ)) : ℂ) = oval u
    rw [projIcc_of_mem _ ⟨(div_pos hu.1 Real.pi_pos).le, (div_le_one Real.pi_pos).2 hu.2.le⟩,
      mul_div_cancel₀ _ Real.pi_pos.ne']
  · simp [FiniteTypeSurface.crossingSign]

/-- At `-1/2` the oval, read backwards, leaves the disc of radius `1/2`. -/
theorem isDirectCrossing_oval_neg_one :
    FiniteTypeSurface.IsDirectCrossing (cellPt.comp ovalHalves) halfCircle (.inr 0) (.inl 1)
      (Circle.exp π) := by
  have c₁ : Continuous fun u : ℝ => (.inr (projIcc 0 1 zero_le_one (-u / π)) : I ⊕ I) :=
    continuous_inr.comp (continuous_projIcc.comp (by fun_prop))
  have c₂ : Continuous fun u : ℝ => (.inl (projIcc 0 1 zero_le_one (1 - u / π)) : I ⊕ I) :=
    continuous_inl.comp (continuous_projIcc.comp (by fun_prop))
  have hd : HasDerivAt (fun u : ℝ => (oval (π - u) : ℂ)) (-1 / 4 + Complex.I / 2) 0 := by
    have h := (hasDerivAt_oval (π - 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub π)
    refine h.congr_deriv ?_
    simp [Circle.coe_exp]
    ring
  refine ⟨_, _, fun u => oval (π - u), _, -(Complex.I / 2),
    (c₁.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
    (c₂.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds, ?_, ?_, hd,
    hasCellVelocity_halfCircle_neg_one, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with u hu
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change (oval (π + π * (projIcc (0 : ℝ) 1 _ (-u / π) : ℝ)) : ℂ) = oval (π - u)
    rw [projIcc_of_mem _ ⟨div_nonneg (by linarith [hu.2]) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (by linarith [hu.1])⟩]
    rw [mul_div_cancel₀ _ Real.pi_pos.ne', sub_eq_add_neg]
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change (oval (π * (projIcc (0 : ℝ) 1 _ (1 - u / π) : ℝ)) : ℂ) = oval (π - u)
    have h1 : u / π ≤ 1 := (div_le_one Real.pi_pos).2 hu.2.le
    have h2 : 0 ≤ u / π := (div_pos hu.1 Real.pi_pos).le
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, mul_sub, mul_one,
      mul_div_cancel₀ _ Real.pi_pos.ne']
  · have h : SignType.sign (1 / 8 : ℝ) = 1 := sign_pos (by norm_num)
    simp only [FiniteTypeSurface.crossingSign]
    norm_num [h]

/-- The closed curve `θ ↦ (1/2 + sin θ / 4) exp (i θ)` of the sphere, which crosses the circle
`C : ‖z‖ = 1/2` in the two points `1/2` and `-1/2`, cut there into the half outside `C` and the
half inside.  Each crossing goes from the end `j₁` of the half inside to the end `j₂` of the half
outside. -/
def ovalCut : TransverseCut.{0} (∅ : Finset (ClosedSurface 0)) 2 where
  Cut := I ⊕ I
  isTopologicalManifold := isTopologicalManifold_sum_unitInterval
  map := cellPt.comp ovalHalves
  curve := halfCircle
  isEmbedding_curve := isEmbedding_halfCircle
  j₁ := ![.inr 1, .inr 0]
  j₂ := ![.inl 0, .inl 1]
  injective_j := by
    rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;> simp_all
  boundary_eq := boundary_sum_unitInterval
  map_j₁ m := by
    refine congrArg cellPt (Subtype.ext ?_)
    fin_cases m
    · simp [ovalHalves_inr, oval_coe, ← two_mul]
    · simp [ovalHalves_inr, oval_coe, Circle.coe_exp]
      ring
  map_j₂ m := by
    refine congrArg cellPt (Subtype.ext ?_)
    fin_cases m
    · simp [ovalHalves_inl, oval_coe]
    · simp [ovalHalves_inl, oval_coe, Circle.coe_exp]
      ring
  preimage_curve := oval_preimage
  isDirectCrossing m := by
    fin_cases m
    · simpa using isDirectCrossing_oval_one
    · simpa using isDirectCrossing_oval_neg_one

/-- Read from the half outside to the half inside, the crossing of the oval at `1/2` is not direct. -/
theorem not_isDirectCrossing_oval_swap :
    ¬ FiniteTypeSurface.IsDirectCrossing (cellPt.comp ovalHalves) halfCircle (.inl 0) (.inr 1)
      1 := by
  rintro ⟨b₁, b₂, a, v, w, hb₁, hb₂, ha₁, ha₂, hv, hw, hs⟩
  obtain rfl := hasCellVelocity_halfCircle_unique hw
  have hcoe : ∀ {x : I ⊕ I} {u : ℝ}, (cellPt (ovalHalves x)).1 =
      Quotient.mk _ ⟨a u, Metric.ball_subset_closedBall (a u).2⟩ → (ovalHalves x : ℂ) = a u :=
    fun {x u} h => congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ))
      (eq_of_mk_eq (mem_ball_zero_iff.1 (a u).2) h)
  have ha0 : (a 0 : ℂ) = 1 / 2 := by
    have h1 : Tendsto (fun u => (ovalHalves (b₁ u) : ℂ)) (𝓝[<] 0) (𝓝 (ovalHalves (.inl 0) : ℂ)) :=
      ((continuous_subtype_val.comp ovalHalves.continuous).tendsto _).comp hb₁
    have h2 := (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (ha₁.mono fun u hu => (hcoe hu).symm)
    rw [tendsto_nhds_unique h2 h1, ovalHalves_inl, oval_coe]
    simp
  have hr : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖(a u : ℂ)‖ ^ 2 ≤ ‖(a 0 : ℂ)‖ ^ 2 := by
    filter_upwards [hb₂ (isOpen_range_inr.mem_nhds ⟨1, rfl⟩), ha₂] with u ⟨t, ht⟩ hu
    have h1 : 0 ≤ Real.sin (π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    have h2 := Real.sin_le_one (π * t)
    rw [← hcoe hu, ← ht, ovalHalves_inr, norm_oval, ha0, add_comm π, Real.sin_add_pi]
    norm_num
    nlinarith
  -- the curve goes into the disc of radius `1/2`, so the squared distance does not increase
  have hn := hv.norm_sq
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    hn.hasDerivWithinAt
  have hv0 : 2 * inner ℝ (a 0 : ℂ) v ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [hr, self_mem_nhdsWithin] with u hu hu0
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by simp only [sub_zero]; exact le_of_lt hu0)
  rw [ha0] at hv0
  simp [FiniteTypeSurface.crossingSign, Complex.inner] at hs hv0
  rcases (show v.re * 2⁻¹ ≤ 0 by linarith).lt_or_eq with h | h
  · rw [sign_neg h] at hs; simp at hs
  · rw [h] at hs; simp at hs

/-- The §4.2 convention bites: in `ovalCut` the crossing at `1/2` from `j₁` to `j₂`, followed by
`C`, is direct, while with the two ends exchanged it is not. So the direction of the twist is
fixed. -/
theorem isDirectCrossing_ovalCut_and_not_swap :
    FiniteTypeSurface.IsDirectCrossing ovalCut.map ovalCut.curve (ovalCut.j₁ 0) (ovalCut.j₂ 0) 1 ∧
      ¬ FiniteTypeSurface.IsDirectCrossing ovalCut.map ovalCut.curve (ovalCut.j₂ 0) (ovalCut.j₁ 0)
        1 :=
  ⟨isDirectCrossing_oval_one, not_isDirectCrossing_oval_swap⟩

/-- The curves are cut at the crossing points: neither of the two ends there has a neighbourhood
that is an open arc. -/
theorem not_exists_chart {g : ℕ} {V : Finset (ClosedSurface g)} {k : ℕ}
    (c : TransverseCut.{0} V k) (m : Fin k) :
    ¬ ∃ Φ : OpenPartialHomeomorph c.Cut (EuclideanSpace ℝ (Fin 1)),
      c.j₁ m ∈ Φ.source ∨ c.j₂ m ∈ Φ.source := by
  rintro ⟨Φ, h | h⟩
  · exact TopManifold.notMem_boundary_of_mem_source Φ h (c.boundary_eq ▸ Or.inl ⟨m, rfl⟩)
  · exact TopManifold.notMem_boundary_of_mem_source Φ h (c.boundary_eq ▸ Or.inr ⟨m, rfl⟩)

/-- The fractional twist joins the ends up again: whatever the order `ℓ / k`, the twisted curves
are closed curves, since their domain is a compact 1-manifold without boundary. -/
theorem isClosedManifold_domain {g : ℕ} {V : Finset (ClosedSurface g)} {k : ℕ}
    (c : TransverseCut.{0} V k) (ℓ : ℤ) : TopManifold.IsClosedManifold 1 (c.TwistDomain ℓ) :=
  isClosedManifold_twistDomain c ℓ

end ComplementaryLemmas.FractionalTwist
