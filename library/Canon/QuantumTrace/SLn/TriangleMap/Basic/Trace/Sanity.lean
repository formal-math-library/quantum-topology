import Canon.QuantumTrace.SLn.TriangleMap.Basic.Trace
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Sanity
import Canon.QuantumTrace.SLn.TriangleMap
import Canon.Lemmas.FurtherTheory.TriangleFrame.ModelArcs
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.BalancedExponents
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerArc

/-!
# Tests of the quantum trace of the triangle

The arcs at the corners, the reduced stated skein algebra, the matrix `K` and the quantum torus
frame are computed and characterised.  On the model triangle there is exactly one triangle map.  The
file computes it for `n = 2`, gives the exponents on the sides, and shows what is no triangle map.
-/

noncomputable section

namespace Skein.TriangleTraceSanity

open scoped Manifold ContDiff
open Set Surface IsSLnTriangleMap TriangleMapSanity FurtherNotions.TriangleTrace
open FurtherTheorems.SLnQuantumTrace hiding exists_isSimpleArc

/-! ### The matrix `K` -/

/-- **The matrix `K` of p.55**: if `v = ijk` and `b = i'j'k'` satisfy `i' ≤ i` and `j' ≥ j` for the
coordinates at the corners `m`, `m + 2`, `m + 1`, then `K(v, b) = jk' + ki' + i'j`. -/
theorem matrixK_apply {n : ℕ} (v b : SmallVertex n) (m : Fin 3) (h : b.1 m ≤ v.1 m)
    (h' : v.1 (m + 2) ≤ b.1 (m + 2)) : matrixK (fun i => v.1 i) b =
      v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2) :=
  matrixK_eq (a := 0) (by have := FurtherTheory.TriangleFrame.coord_sum 0 v; omega) b m h h'

/-- The matrix `K` is invariant under the rotation of the triangle. -/
theorem matrixK_rotate {n : ℕ} (v b b' : SmallVertex n) (h : ∀ i, b'.1 i = b.1 (i + 1)) :
    matrixK (fun i => v.1 (i + 1)) b' = matrixK (fun i => v.1 i) b := by
  obtain ⟨m, h1, h2⟩ := FurtherTheory.TriangleFrame.exists_rotation v b
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (sub_add_cancel m 1).symm⟩
  have hk : ∀ c : Fin 3, k + 1 + c = k + c + 1 := fun c => add_right_comm k 1 c
  rw [hk] at h2
  rw [matrixK_apply v b (k + 1) h1 (by rwa [hk]), hk, hk, matrixK_eq (a := 0) _ b' k]
  · simp only [h]
  · rw [h]
    exact h1
  · rw [h]
    exact h2
  · have := FurtherTheory.TriangleFrame.coord_sum 0 v
    simp at this ⊢
    omega

/-- **The special case of p.55**: on a side the entries of `K` are `n` times the pairings of the
fundamental weights, `n min(i, i') - i i'`. -/
theorem matrixK_side {n : ℕ} (v b : SmallVertex n) (a : Fin 3) (hb : (b.1 (a + 1) : ℕ) = 0) :
    matrixK (fun i => v.1 i) b = n * min (v.1 a : ℤ) (b.1 a) - v.1 a * b.1 a :=
  row_side (matrixK_apply v) a b hb

/-- The matrix `K` for `n = 2`: the row of the midpoint of the side opposite to the corner `m` is
the coordinate at the corner `m + 1`. -/
theorem matrixK_two (v b : SmallVertex 2) (m : Fin 3) (h : (v.1 m : ℕ) = 0) :
    matrixK (fun i => v.1 i) b = (b.1 (m + 1) : ℕ) := by
  revert v b m
  decide

/-- The row of the centre of the triangle for `n = 3`: the entry is `3` at the centre, and `2` and
`1` alternate around the boundary. -/
theorem matrixK_three (b : SmallVertex 3) : matrixK ![1, 1, 1] b =
    if ∃ m, b.1 m = 0 ∧ b.1 (m + 2) = 2 then 1 else if ∃ m, b.1 m = 0 then 2 else 3 := by
  revert b
  decide

/-! ### The arcs and the reduced stated skein algebra -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {F E' : Type*} {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E'} {o : Manifold.Orientation I D} {n : ℕ} (hτ : τ.IsSmooth I o)
  (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (q : Rˣ)

/-- **The arc at a corner** does not depend on a choice: its class is the one element that is the
class of every simple arc from the side `a` to the side `a + 2` with these states. -/
theorem eq_forwardArc_iff (a : Fin 3) (s t : Fin n) (x : StatedSLnSkein n o R q) :
    x = forwardArc hτ hinj f q a s t ↔ ∀ W : FramedWeb I D n,
      W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
        StatedSLnSkein.mk o R q W = x := by
  obtain ⟨W, hW⟩ := FurtherTheory.TriangleFrame.exists_arc hτ hinj f
    ((by decide : ∀ a : Fin 3, a ≠ a + 2) a) s t
  exact ⟨fun h W hW => (mk_eq_forwardArc hτ hinj hW).trans h.symm,
    fun h => (h W hW).symm.trans (mk_eq_forwardArc hτ hinj hW)⟩

/-- **The reverse arc at a corner** does not depend on a choice either. -/
theorem eq_reverseArc_iff (a : Fin 3) (s t : Fin n) (x : StatedSLnSkein n o R q) :
    x = reverseArc hτ hinj f q a s t ↔ ∀ W : FramedWeb I D n,
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
        StatedSLnSkein.mk o R q W = x := by
  obtain ⟨W, hW⟩ := FurtherTheory.TriangleFrame.exists_arc hτ hinj f
    ((by decide : ∀ a : Fin 3, a + 2 ≠ a) a) t s
  exact ⟨fun h W hW => (mk_eq_reverseArc hτ hinj hW).trans h.symm,
    fun h => (h W hW).symm.trans (mk_eq_reverseArc hτ hinj hW)⟩

/-- **The reduced stated skein algebra** is the universal quotient without bad arcs: a homomorphism
factors through it if and only if it vanishes on the arcs, in either direction, whose state on the
side `a` is less than that on the side `a + 2`. -/
theorem exists_comp_mk_iff {A : Type*} [Ring A] [Algebra R A] (χ : StatedSLnSkein n o R q →ₐ[R] A) :
    (∃ ψ : ReducedSkein (R := R) hτ hinj f n q →ₐ[R] A, χ = ψ.comp (RingCon.mkₐ R _)) ↔
      ∀ (a : Fin 3) (s t : Fin n), s < t →
        χ (forwardArc hτ hinj f q a s t) = 0 ∧ χ (reverseArc hτ hinj f q a s t) = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ a s t h
    exact ⟨(congrArg ψ (Quotient.sound (TwoSidedIdeal.subset_span
        ⟨a, s, t, h, Or.inl rfl⟩))).trans (map_zero ψ),
      (congrArg ψ (Quotient.sound (TwoSidedIdeal.subset_span
        ⟨a, s, t, h, Or.inr rfl⟩))).trans (map_zero ψ)⟩
  · intro h
    have hbad := TwoSidedIdeal.span_le.2 (show {x : StatedSLnSkein n o R q | ∃ (a : Fin 3)
        (s t : Fin n), s < t ∧ (x = forwardArc hτ hinj f q a s t ∨
          x = reverseArc hτ hinj f q a s t)} ⊆ TwoSidedIdeal.ker χ by
      rintro _ ⟨a, s, t, hst, rfl | rfl⟩
      exacts [(TwoSidedIdeal.mem_ker χ).2 (h a s t hst).1,
        (TwoSidedIdeal.mem_ker χ).2 (h a s t hst).2])
    exact ⟨RingCon.liftₐ _ χ fun x y hxy => sub_eq_zero.1 ((map_sub χ x y).symm.trans
      ((TwoSidedIdeal.mem_ker χ).1 (hbad ((TwoSidedIdeal.rel_iff _ x y).1 hxy)))), rfl⟩

end

/-- **The reduced `SLₙ` skein algebra.**  On the model triangle the bad arcs of the face are those
of the surface, the corner arcs at its boundary punctures. -/
theorem exists_algEquiv_reducedSLnSkein {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ) :
    ∃ Φ : ReducedSkein ModelTriangle.isSmooth_triangulation.{0} (fun _ _ h => Prod.ext rfl h) ()
        n q ≃ₐ[R] ReducedSLnSkein n ModelTriangle.orientation.{0} R q,
      ∀ x, Φ (RingCon.mkₐ R _ x) = ReducedSLnSkein.ofStated n _ R q x := by
  have key : ∀ S T : Set (StatedSLnSkein n ModelTriangle.orientation.{0} R q), S = T →
      ∃ Φ : (TwoSidedIdeal.span S).ringCon.Quotient ≃ₐ[R] (TwoSidedIdeal.span T).ringCon.Quotient,
        ∀ x, Φ (RingCon.mkₐ R _ x) = RingCon.mkₐ R _ x := by
    rintro S _ rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  refine key _ _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨a, s, t, hst, h⟩
    obtain ⟨ψ, hψ, h0, h1⟩ := exists_isOrientedCorner.{0} a
    obtain ⟨W, W', hW, hs, hW', hs'⟩ :=
      FurtherTheorems.SLnQuantumTrace.exists_isSimpleArc hψ s t one_ne_zero
    rw [← singleton_subset_iff] at h0 h1
    obtain rfl | rfl := h
    · refine ⟨W, ⟨s, t, hst, ψ, hψ, hW, .inl ?_⟩, mk_eq_forwardArc _ _ (isSimpleArc_mono h0 h1 hs)⟩
      simpa only [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton]
    · refine ⟨W', ⟨s, t, hst, ψ, hψ, hW', .inr ?_⟩,
        mk_eq_reverseArc _ _ (isSimpleArc_mono h1 h0 hs')⟩
      simpa only [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton]
  · rintro ⟨W, ⟨s, t, hst, ψ, hψ, -, h⟩, rfl⟩
    simp only [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton] at h
    obtain ⟨a, h⟩ := exists_isSimpleArc_edgeSet hψ h
    exact ⟨a, s, t, hst, h.imp (mk_eq_forwardArc _ _) (mk_eq_reverseArc _ _)⟩

/-! ### The quantum torus frame -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {F E' : Type*} {R : Type*} [CommRing R] {w : Rˣ}
  {τ : IdealTriangulation D F E'} {f : F} {o : Manifold.Orientation I D} {n : ℕ}

/-- **The quantum torus frame for `n = 2`**: the midpoint of a side gives an arc whose states are
`2`, and at another corner the normalised product of two arcs. -/
theorem frame_two (hτ : τ.IsSmooth I o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (a : Fin 3) :
    FurtherNotions.TriangleTrace.frame (n := 2) hτ hinj f w a 1 1 0 rfl =
        RingCon.mkₐ R _ (forwardArc hτ hinj f (w ^ 2) (a + 2) 1 1) ∧
      FurtherNotions.TriangleTrace.frame (n := 2) hτ hinj f w a 1 0 1 rfl =
        RingCon.mkₐ R _ (reverseArc hτ hinj f (w ^ 2) a 1 1) ∧
      FurtherNotions.TriangleTrace.frame (n := 2) hτ hinj f w a 0 1 1 rfl =
        RingCon.mkₐ R _ ((w ^ 2)⁻¹ •
          (forwardArc hτ hinj f (w ^ 2) (a + 2) 1 1 * reverseArc hτ hinj f (w ^ 2) a 1 0)) := by
  simp only [FurtherNotions.TriangleTrace.frame, FurtherTheory.TriangleFrame.qdet_fin_one,
    FurtherTheory.TriangleFrame.qdet_fin_zero]
  refine ⟨?_, ?_, ?_⟩ <;> simp

variable [Fintype F] {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- **The theorem of p.61 and its converse**: a triangle map is a map of a smooth triangle that
sends the arcs at the corners to the sums over the compatible paths. -/
theorem isSLnTriangleMap_iff_arcs :
    IsSLnTriangleMap w τ f φ ↔ τ.IsSmooth I o ∧ HasArcValues w τ f φ :=
  FurtherNotions.SLnTriangleMap.iff_hasArcValues

/-- **The source's small vertices suffice**: for `n ≥ 2` the triangle maps are the maps on the
reduced stated skein algebra of a smooth triangle that send the elements of the quantum torus frame
to the monomials of the rows of `K` for the vertices other than those of the triangle. -/
theorem isSLnTriangleMap_iff_frame (hn : 2 ≤ n) : IsSLnTriangleMap w τ f φ ↔
    ∃ (hτ : τ.IsSmooth I o) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
      (ψ : ReducedSkein hτ hinj f n (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n),
      φ = ψ.comp (RingCon.mkₐ R _) ∧ ∀ (a : Fin 3) (v : SmallVertex n)
        (h : (v.1 a : ℕ) + v.1 (a + 2) + v.1 (a + 1) = n),
        ψ (FurtherNotions.TriangleTrace.frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) h) =
          QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK fun i => v.1 i)) := by
  constructor
  · rintro ⟨hτ, hinj, ψ, hφ, hψ⟩
    exact ⟨hτ.1, hinj, ψ, hφ, fun a v h => hψ a (fun i => v.1 i) h⟩
  · rintro ⟨hτ, hinj, ψ, hφ, hψ⟩
    exact ⟨⟨hτ, hτ.1⟩, hinj, isReducedTrace_of_apply_arcs (apply_arcs_of_frame hn hφ
      fun a v hv hlt => hψ a ⟨fun i => ⟨v i, hlt i⟩, by fin_cases a <;> simp at hv ⊢ <;> omega⟩ hv)⟩

/-- A triangle map lives on a surface: the triangulation is smooth, so the dimension is `2`. -/
theorem finrank_of_isSLnTriangleMap (hφ : IsSLnTriangleMap w τ f φ) : Module.finrank ℝ E = 2 :=
  hφ.1.1.1

/-- **The face of a triangle map is one standard ideal triangle, a component of the surface**:
the characteristic map of `f` is a homeomorphism of the ideal triangle onto an open and closed
part of `D`, which is all of `D` when `f` is the only face.  So with one face the notion is that
of the source, a map on the skein algebra of the triangle. -/
theorem isClopen_face_of_isSLnTriangleMap (hφ : IsSLnTriangleMap w τ f φ) :
    Topology.IsEmbedding (τ.faceMap f) ∧ IsClopen (range (τ.faceMap f)) ∧
      ((∀ g, g = f) → range (τ.faceMap f) = univ) := by
  have hrel : ∀ p q, ¬ SideGlued τ.side p q := fun p q ⟨k, l, hne, he, _⟩ => hne (hφ.2.1 he)
  let e : ((_ : F) × idealTriangle) ≃ₜ IdealRealization τ.side :=
    { toFun := fun p => IdealRealization.mk τ.side p.1 p.2
      invFun := Quot.lift id fun p q h => (hrel p q h).elim
      left_inv := fun _ => rfl
      right_inv := fun x => by
        obtain ⟨p, rfl⟩ := Quot.exists_rep x
        rfl
      continuous_toFun := continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_id }
  have hm : τ.faceMap f = (e.trans τ.toHomeomorph) ∘ Sigma.mk f := rfl
  rw [hm, range_comp]
  refine ⟨(e.trans τ.toHomeomorph).isEmbedding.comp Topology.IsEmbedding.sigmaMk,
    ⟨(e.trans τ.toHomeomorph).isClosed_image.2 isClosed_range_sigmaMk,
      (e.trans τ.toHomeomorph).isOpen_image.2 isOpen_range_sigmaMk⟩, fun h => ?_⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨g, y⟩, rfl⟩ := (e.trans τ.toHomeomorph).surjective x
  obtain rfl := h g
  exact mem_image_of_mem _ (mem_range_self y)

/-- Gluing two sides of triangles leaves no triangle map. -/
theorem not_isSLnTriangleMap_glued {g g' : F} {k l : Fin 3} (hne : (g, k) ≠ (g', l))
    (he : τ.side g k = τ.side g' l) : ¬ IsSLnTriangleMap w τ f φ :=
  fun hφ => hne (hφ.2.1 he)

end

/-! ### Existence and uniqueness -/

/-- **The corner arcs determine the quantum trace.**  On a surface that is cut into ideal triangles
none of whose sides are glued, exactly one algebra map is a triangle map at every face. -/
theorem existsUnique_forall_isSLnTriangleMap {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ)
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F]
    {τ : IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    ∃! φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n,
      ∀ f, IsSLnTriangleMap w τ f φ := by
  obtain ⟨φ, hφ⟩ := SLnTriangle.exists_forall_isSLnTriangleMap hn w D o F E τ hτ
  exact ⟨φ, hφ hinj, fun ψ hψ =>
    FurtherTheory.CornerGeneration.eq_of_isSLnTriangleMap hn hτ hinj hψ (hφ hinj)⟩

/-- **The quantum trace of the ideal triangle**: for every `n ≥ 2`, ring and parameter exactly one
algebra map is a triangle map of the model triangle. -/
theorem existsUnique_isSLnTriangleMap {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃! φ, IsSLnTriangleMap (n := n) (o := ModelTriangle.orientation) w
      ModelTriangle.triangulation () φ := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_forall_isSLnTriangleMap (R := R) hn w
    ModelTriangle.isSmooth_triangulation fun p q h => Prod.ext rfl h
  exact ⟨φ, hφ (), fun ψ hψ => huniq ψ fun _ => hψ⟩

/-- **The theorem of p.57**: exactly one algebra map from the reduced stated skein algebra of the
model triangle to the Fock–Goncharov torus sends the elements of the quantum torus frame, one for
each small vertex, to the monomials of the rows of `K`. -/
theorem existsUnique_reduced {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃! ψ : ReducedSkein ModelTriangle.isSmooth_triangulation.{0} (fun _ _ h => Prod.ext rfl h) () n
        (w ^ n) →ₐ[R] FockGoncharovTorus R w ModelTriangle.triangulation.{0} n,
      ∀ (a : Fin 3) (v : SmallVertex n) (h : (v.1 a : ℕ) + v.1 (a + 2) + v.1 (a + 1) = n),
        ψ (FurtherNotions.TriangleTrace.frame _ _ _ w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) h) =
          QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm n)
            (triangleExponent ModelTriangle.triangulation.{0} () (matrixK fun i => v.1 i)) := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_isSLnTriangleMap.{_, 0} (R := R) hn w
  obtain ⟨hτ, hinj, ψ, rfl, hψ⟩ := (isSLnTriangleMap_iff_frame hn).1 hφ
  exact ⟨ψ, hψ, fun ψ' h => RingCon.Quotient.hom_extₐ
    (huniq _ ((isSLnTriangleMap_iff_frame hn).2 ⟨hτ, hinj, ψ', rfl, h⟩))⟩

/-- **The case `n = 2`.**  The ideal triangle has exactly one triangle map.  It sends a simple arc
around the corner `a`, in either direction, with the state `s` on the side `a` and the state `t` on
the side `a + 2`, to `0` if `s < t`, and otherwise to one monomial: for the states `1, 1` that of
minus the coordinate at `a`, for `2, 2` that of the coordinate at `a`, and for `2, 1` that with the
exponents `1` and `-1` on the sides `a` and `a + 2`. -/
theorem exists_isSLnTriangleMap_two (w : ℚˣ) :
    ∃ φ, IsSLnTriangleMap (n := 2) (o := ModelTriangle.orientation.{0}) w
        ModelTriangle.triangulation.{0} () φ ∧
      (∀ ψ, IsSLnTriangleMap w ModelTriangle.triangulation.{0} () ψ → ψ = φ) ∧
      ∀ (a : Fin 3) (s t : Fin 2) (W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} 2),
        W.IsSimpleArc
            (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a))
            (ModelTriangle.triangulation.{0}.edgeSet
              (ModelTriangle.triangulation.{0}.side () (a + 2))) s t ∨
          W.IsSimpleArc
            (ModelTriangle.triangulation.{0}.edgeSet
              (ModelTriangle.triangulation.{0}.side () (a + 2)))
            (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a))
            t s →
        φ (StatedSLnSkein.mk _ ℚ (w ^ 2) W) =
          if s < t then 0 else QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 2)
            (triangleExponent ModelTriangle.triangulation.{0} () fun b =>
              if t < s then (b.1 (a + 1) : ℤ) - b.1 (a + 2)
              else if s = 0 then -b.1 a else b.1 a) := by
  obtain ⟨φ, hφ, h⟩ := existsUnique_isSLnTriangleMap (R := ℚ) le_rfl w
  refine ⟨φ, hφ, h, fun a s t W hW => ?_⟩
  obtain ⟨h1, h2, h3⟩ := slnCornerValue_two w ModelTriangle.triangulation.{0} () a
  obtain ⟨h1', h2', h3'⟩ := slnReverseCornerValue_two w ModelTriangle.triangulation.{0} () a
  have hv : φ (StatedSLnSkein.mk _ ℚ (w ^ 2) W) = slnCornerValue w _ () a s t ∨
      φ (StatedSLnSkein.mk _ ℚ (w ^ 2) W) = slnReverseCornerValue w _ () a s t :=
    hW.imp (hφ.2.2 a s t W).1 (hφ.2.2 a s t W).2
  have hb := (by decide : ∀ (a : Fin 3) (b : SmallVertex 2), (if (b.1 a : ℕ) = 0 then 0 else
    if (b.1 (a + 2) : ℕ) = 0 then 1 else -1 : ℤ) = (b.1 (a + 1) : ℤ) - b.1 (a + 2)) a
  obtain h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ s t : Fin 2,
    s < t ∨ s = 0 ∧ t = 0 ∨ s = 1 ∧ t = 1 ∨ s = 1 ∧ t = 0) s t
  · rw [(slnCornerValue_bad w _ () a h0).1, (slnCornerValue_bad w _ () a h0).2, or_self] at hv
    rw [hv, if_pos h0]
  · rw [h1, h1', or_self] at hv
    rw [hv, if_neg (lt_irrefl _)]
    simp
  · rw [h2, h2', or_self] at hv
    rw [hv, if_neg (lt_irrefl _)]
    simp
  · rw [h3, h3', or_self] at hv
    simp only [hb] at hv
    rw [hv, if_neg (by decide)]
    simp

/-! ### Properties -/

open Classical in
/-- **The boundary exponents of p.59.**  A triangle map of the model triangle sends every web to a
combination of monomials which have the same exponent at the vertex `b` of the side `k`, the pairing
`n ⟨d, ϖᵢ⟩` with `i = b (k + 1)`.  Here `d` is the degree of the web on this side: an end where the
web leaves the triangle adds to `d` the weight of its conjugate state, and one where it enters
subtracts the weight of its state. -/
theorem apply_mem_span_ends {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ)
    {φ : StatedSLnSkein n ModelTriangle.orientation R (w ^ n) →ₐ[R]
      FockGoncharovTorus R w ModelTriangle.triangulation n}
    (hφ : IsSLnTriangleMap w ModelTriangle.triangulation () φ)
    (W : FramedWeb (𝓡∂ 2) ModelTriangle n) {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ModelTriangle × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ModelTriangle × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s) :
    φ (StatedSLnSkein.mk _ R (w ^ n) W) ∈ Submodule.span R
      (QuantumTorus.e w (ModelTriangle.triangulation.nForm n) ''
        {K | ∀ (k : Fin 3) (b : SmallVertex n), (b.1 (k + 2) : ℕ) = 0 →
          K (ModelTriangle.triangulation.smallVertex () b) =
            ∑ x : Fin nE × Bool with (endFrame e x).proj.1 ∈
                ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () k),
              bif x.2 then (if n ≤ (s x.1 x.2 : ℕ) + b.1 (k + 1) then (n : ℤ) else 0) - b.1 (k + 1)
              else b.1 (k + 1) - if (s x.1 x.2 : ℕ) < b.1 (k + 1) then (n : ℤ) else 0}) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨ψ, hψ, hhom⟩ := SLnTriangle.exists_homogeneous_triangleMap hn w hε
    fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj
  rw [(existsUnique_isSLnTriangleMap hn w).unique hφ hψ]
  refine Submodule.span_mono (image_mono fun K hK k b hb => ?_) (hhom W nC nE c e s hp hf hv hs)
  rw [hK k b hb, SLnTriangle.endSum]
  have hsum := FurtherTheory.TriangleFrame.coord_sum k b
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x.2 <;> simp only [SLnTriangle.sideExponent, cond_true, cond_false] <;> split_ifs <;> omega

/-- **The image is balanced**: a triangle map of the model triangle takes its values in the balanced
Fock–Goncharov algebra. -/
theorem apply_mem_balanced {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ)
    {φ : StatedSLnSkein n ModelTriangle.orientation R (w ^ n) →ₐ[R]
      FockGoncharovTorus R w ModelTriangle.triangulation n}
    (hφ : IsSLnTriangleMap w ModelTriangle.triangulation () φ)
    (x : StatedSLnSkein n ModelTriangle.orientation R (w ^ n)) :
    φ x ∈ balanced w ModelTriangle.triangulation n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, -⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨ι, hι, φ₀, hband, hmk, hφ₀⟩ := SLnTriangle.exists_isSLnTriangleMap hn w hε
  rw [(existsUnique_isSLnTriangleMap hn w).unique hφ hφ₀, balanced,
    balancedExponents_eq_balancedLattice]
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    ((StatedSLnSkein.span_range_mk (w ^ n)).ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨W, rfl⟩
    rw [hmk]
    exact SLnTriangle.triangleImage_mem_balanced w (fun _ _ h => h) hι hε W
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx r

/-- **The source's notion.**  On the model triangle the triangle maps are given by the algebra maps
from the reduced `SLₙ` skein algebra to the balanced Fock–Goncharov algebra that send the element of
the quantum torus frame to the monomial `x^K(v, ·)`, for every small vertex `v`. -/
theorem exists_isSLnTriangleMap_iff {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃ Φ : ReducedSkein ModelTriangle.isSmooth_triangulation.{0} (fun _ _ h => Prod.ext rfl h) ()
        n (w ^ n) ≃ₐ[R] ReducedSLnSkein n ModelTriangle.orientation.{0} R (w ^ n),
      (∀ x, Φ (RingCon.mkₐ R _ x) = ReducedSLnSkein.ofStated n _ R _ x) ∧
      ∀ φ, IsSLnTriangleMap w ModelTriangle.triangulation.{0} () φ ↔
        ∃ ψ : ReducedSLnSkein n ModelTriangle.orientation.{0} R (w ^ n) →ₐ[R]
            balanced w ModelTriangle.triangulation.{0} n,
          (∀ x, φ x = ψ (ReducedSLnSkein.ofStated n _ R _ x)) ∧
          ∀ (a : Fin 3) (v : SmallVertex n) (h : (v.1 a : ℕ) + v.1 (a + 2) + v.1 (a + 1) = n),
            (ψ (Φ (FurtherNotions.TriangleTrace.frame _ _ _ w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1))
                h))).1 =
              QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm n)
                (triangleExponent ModelTriangle.triangulation.{0} () (matrixK fun i => v.1 i)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_reducedSLnSkein (R := R) n (w ^ n)
  refine ⟨Φ, hΦ, fun φ => ⟨fun hφ => ?_, fun ⟨ψ, hφ, hψ⟩ => ?_⟩⟩
  · obtain ⟨hτ, hinj, ψ, rfl, hψ⟩ := (isSLnTriangleMap_iff_frame hn).1 hφ
    refine ⟨(ψ.comp Φ.symm.toAlgHom).codRestrict _ fun y => ?_, fun x => ?_, fun a v h => ?_⟩
    · obtain ⟨x, hx⟩ := RingCon.mkₐ_surjective (α := R) _ (Φ.symm y)
      change ψ (Φ.symm y) ∈ _
      exact hx ▸ apply_mem_balanced hn w hφ x
    · exact congrArg ψ ((Φ.symm_apply_eq.2 (hΦ x).symm).symm)
    · exact (congrArg ψ (Φ.symm_apply_apply _)).trans (hψ a v h)
  · refine (isSLnTriangleMap_iff_frame hn).2 ⟨ModelTriangle.isSmooth_triangulation,
      fun _ _ h => Prod.ext rfl h, (balanced w _ n).val.comp (ψ.comp Φ.toAlgHom),
      AlgHom.ext fun x => ?_, hψ⟩
    exact (hφ x).trans (congrArg (fun y => (ψ y).1) (hΦ x).symm)

/-- **Chekhov and Shapiro's theorem**: the values `M a` of a triangle map of the model triangle on
the arcs around the corner `a` form a quantum matrix of determinant `1`, and so do the values `M' a`
on the reverse arcs.  Those at neighbouring corners satisfy the braided relations, and `M' a` is
given by the turns around the two other corners. -/
theorem isQMatrix_apply_arcs {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (w : Rˣ)
    {φ : StatedSLnSkein n ModelTriangle.orientation R (w ^ n) →ₐ[R]
      FockGoncharovTorus R w ModelTriangle.triangulation n}
    (hφ : IsSLnTriangleMap w ModelTriangle.triangulation () φ)
    (C C' : Fin 3 → Fin n → Fin n → FramedWeb (𝓡∂ 2) ModelTriangle n)
    (hC : ∀ a s t, (C a s t).IsSimpleArc
      (ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () a))
      (ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () (a + 2))) s t)
    (hC' : ∀ a s t, (C' a s t).IsSimpleArc
      (ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () (a + 2)))
      (ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () a)) t s) :
    let M := fun a s t => φ (StatedSLnSkein.mk _ R (w ^ n) (C a s t))
    let M' := fun a s t => φ (StatedSLnSkein.mk _ R (w ^ n) (C' a s t))
    (∀ a, QuantumGroup.IsQMatrix (w ^ (2 * n ^ 2))⁻¹ (M a) ∧
      QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (M a) = 1 ∧
      QuantumGroup.IsQMatrix (w ^ (2 * n ^ 2))⁻¹ fun t s => M' a s t) ∧
    (∀ a i j k l, M a i j * M' (a + 2) l k = ((w ^ (2 * n))⁻¹ : Rˣ) •
      ((if j = l then w ^ (2 * n ^ 2) else 1 : Rˣ) • (M' (a + 2) l k * M a i j) +
        if j < l then ((w ^ (2 * n ^ 2) : Rˣ) - ((w ^ (2 * n ^ 2))⁻¹ : Rˣ) : R) •
          (M' (a + 2) j k * M a i l) else 0)) ∧
    ∀ a s t, M' a s t = ∑ i : Fin n, (SLnSkein.wallConst (w ^ n) i : R) •
      (M (a + 2) t i.rev * M (a + 1) i s) := by
  intro M M'
  have hM : M = fun a s t => slnCornerValue w _ () a s t :=
    funext₃ fun a s t => (hφ.2.2 a s t _).1 (hC a s t)
  have hM' : M' = fun a s t => slnReverseCornerValue w _ () a s t :=
    funext₃ fun a s t => (hφ.2.2 a s t _).2 (hC' a s t)
  have hf : ∀ g : Unit, g = () := fun _ => rfl
  have hside : Function.Injective (ModelTriangle.triangulation.side ()) := fun _ _ h => h
  rw [hM, hM']
  exact ⟨isQMatrix_slnCornerValue w _ () hf hside hn,
    slnCornerValue_mul_slnReverseCornerValue w _ () hf hside,
    slnReverseCornerValue_eq_sum w _ () hf hside⟩

/-! ### Other maps and `n = 1` -/

/-- A triangle map of the model triangle followed by a character is no triangle map: the values on
the arcs are determined. -/
theorem not_isSLnTriangleMap_scale {o : Manifold.Orientation (𝓡∂ 2) ModelTriangle.{0}}
    (φ : StatedSLnSkein 2 o ℚ ((1 : ℚˣ) ^ 2) →ₐ[ℚ]
      FockGoncharovTorus ℚ 1 ModelTriangle.triangulation.{0} 2)
    (hφ : IsSLnTriangleMap 1 ModelTriangle.triangulation.{0} () φ) :
    ¬ IsSLnTriangleMap 1 ModelTriangle.triangulation.{0} ()
      ((scale (1 : ℚˣ) ModelTriangle.triangulation.{0} (Units.mk0 2 two_ne_zero)).comp φ) := by
  intro hψ
  obtain ⟨W, -, hW, -⟩ := exists_isSimpleArc 2 0 0 0
  have h1 := (hφ.2.2 0 0 0 W).1 hW
  have h2 := (hψ.2.2 0 0 0 W).1 hW
  rw [AlgHom.comp_apply, h1, (slnCornerValue_two _ _ _ 0).1, scale, QuantumTorus.lift_e] at h2
  have h3 := congrArg (QuantumTorus.basis (1 : ℚˣ)
    (ModelTriangle.triangulation.{0}.nForm 2)).repr h2
  simp only [map_smul, QuantumTorus.repr_e, Finsupp.smul_single, smul_eq_mul, mul_one] at h3
  have h4 := Finsupp.single_injective _ h3
  have hsum : ∑ v, triangleExponent ModelTriangle.triangulation.{0} ()
      (fun b : SmallVertex 2 => -(b.1 0 : ℤ)) v = -2 := by
    simp only [triangleExponent]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    decide
  rw [hsum] at h4
  norm_num [Units.val_zpow_eq_zpow_val] at h4

/-- The sides must follow each other counterclockwise: with the reversed orientation the model
triangle has no triangle map. -/
theorem not_isSLnTriangleMap_neg
    (φ : StatedSLnSkein 1 (-ModelTriangle.orientation.{0}) ℚ ((1 : ℚˣ) ^ 1) →ₐ[ℚ]
      FockGoncharovTorus ℚ 1 ModelTriangle.triangulation.{0} 1) :
    ¬ IsSLnTriangleMap 1 ModelTriangle.triangulation.{0} () φ := by
  intro h
  obtain ⟨⟨_, hs⟩, ⟨_, ht⟩⟩ := And.intro h.1.1 ModelTriangle.isSmooth_triangulation.{0}
  obtain ⟨g, hg, -, hgb⟩ := hs ()
  obtain ⟨g', hg', -, hgb'⟩ := ht ()
  set K := planeToTriangle ⁻¹' idealTriangle with hK
  obtain ⟨p, hp⟩ : K.Nonempty := by
    refine ⟨!₂[1 / 3, 1 / 3], ?_⟩
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases k <;> norm_num [planeToTriangle]
    · norm_num [planeToTriangle, Fin.sum_univ_three, Matrix.cons_val_two]
    · fin_cases k <;> norm_num [planeToTriangle]
  have he : ∀ q ∈ K, g q = g' q := fun q hq => (hg q hq).trans (hg' q hq).symm
  obtain ⟨b, hb, hbo⟩ := hgb p hp
  obtain ⟨b', hb', hbo'⟩ := hgb' p hp
  have hpp := he p hp
  have hd : ∀ i, (b i : EuclideanSpace ℝ (Fin 2)) = b' i := fun i => by
    rw [hb i, hb' i, mfderivWithin_congr he hpp]
    rfl
  have hbb : b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) =
      b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [Module.Basis.reindex_apply]
      exact (hd _).trans (Module.Basis.reindex_apply b' _ _).symm
  rw [hpp] at hbo
  exact Module.Ray.ne_neg_self _ ((hbo'.symm.trans (congrArg _ hbb.symm)).trans hbo)

/-- A triangle map for `n = 1`: every web goes to `1`. -/
theorem exists_isSLnTriangleMap_one (w : ℚˣ) :
    ∃ φ, IsSLnTriangleMap (n := 1) (o := ModelTriangle.orientation.{0}) w
      ModelTriangle.triangulation.{0} () φ := by
  obtain ⟨ε, hε⟩ := StatedSLnSkein.exists_algHom_mk_eq_one ModelTriangle.orientation.{0} (w ^ 1)
  refine ⟨(Algebra.ofId ℚ _).comp ε, isSLnTriangleMap_iff_arcs.2
    ⟨ModelTriangle.isSmooth_triangulation, fun p q h => Prod.ext rfl h, fun a s t W => ?_⟩⟩
  simp only [AlgHom.comp_apply, hε, map_one, slnCornerValue_of_one, slnReverseCornerValue_of_one,
    implies_true, and_self]

end Skein.TriangleTraceSanity

end
