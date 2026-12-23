import Canon.QuantumTrace.SLn.Trace.Triangle
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Trace.Sanity
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.TriangleTurn

/-!
# Tests of the quantum trace of ideal triangles

The quantum trace of ideal triangles is the one map that sends the quantum torus frame to the
monomials of the matrix `K`.  It sends the arcs around the corners to the sums over the compatible
paths; these values are computed for `n = 2`.  On the ideal triangle itself it commutes with the
rotations, the exponents on the sides are given by the states, and the values on the arcs are
quantum matrices.
-/

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace.TriangleSanity

open scoped Manifold ContDiff
open Set Surface Skein
open FurtherNotions.TriangleTrace (matrixK forwardArc reverseArc mk_eq_forwardArc mk_eq_reverseArc)

variable {D : Type*} [TopologicalSpace D] {n : ℕ} {F E : Type*} {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E}

/-- **The source's triangle.**  If there is only one face, and its sides are not glued, then `D` is
the ideal triangle: the characteristic map of the face is a homeomorphism. -/
theorem isHomeomorph_faceMap (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (f : F) (hf : ∀ g, g = f) : IsHomeomorph (τ.faceMap f) :=
  let e : idealTriangle ≃ₜ IdealRealization τ.side :=
    { toFun := IdealRealization.mk τ.side f
      invFun := Quot.lift Sigma.snd fun _ _ ⟨_, _, hne, he, _⟩ => (hne (hinj he)).elim
      left_inv := fun _ => rfl
      right_inv := fun x => by
        obtain ⟨⟨g, y⟩, rfl⟩ := Quot.exists_rep x
        obtain rfl := hf g
        rfl
      continuous_toFun := continuous_quot_mk.comp continuous_sigmaMk
      continuous_invFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_id) }
  (e.trans τ.toHomeomorph).isHomeomorph

/-! ### Values -/

section

variable [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} (hn : 2 ≤ n) (w : Rˣ)
  (hτ : τ.IsSmooth (𝓡∂ 2) o) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)

/-- **The quantum torus frame for `n = 2`**: the midpoint of a side gives an arc whose states are
`2`, and at another corner the normalised product of two arcs. -/
theorem frame_two (f : F) (a : Fin 3) :
    frame (n := 2) hτ hinj f w a 1 1 0 rfl =
        .ofStated 2 o R _ (forwardArc hτ hinj f (w ^ 2) (a + 2) 1 1) ∧
      frame (n := 2) hτ hinj f w a 1 0 1 rfl =
        .ofStated 2 o R _ (reverseArc hτ hinj f (w ^ 2) a 1 1) ∧
      frame (n := 2) hτ hinj f w a 0 1 1 rfl = .ofStated 2 o R _ ((w ^ 2)⁻¹ •
        (forwardArc hτ hinj f (w ^ 2) (a + 2) 1 1 * reverseArc hτ hinj f (w ^ 2) a 1 0)) := by
  simp only [frame, FurtherTheory.TriangleFrame.qdet_fin_one,
    FurtherTheory.TriangleFrame.qdet_fin_zero]
  refine ⟨?_, ?_, ?_⟩ <;> simp

variable [Fintype F]

/-- **The theorem of p.57**: the element `γ_v` of the frame goes to the monomial `x^K(v, ·)`. -/
theorem apply_frame (f : F) (a : Fin 3) (v : SmallVertex n) :
    (triangleTrace hn w hτ hinj
        (frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) (sum_coordinates a v)) :
      FockGoncharovTorus R w τ n) =
        QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK fun m => v.1 m)) :=
  (existsUnique_triangleTrace hn w hτ hinj).choose_spec.1 f a v

/-- No other homomorphism does this. -/
theorem eq_triangleTrace {ψ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w τ n}
    (h : ∀ (f : F) (a : Fin 3) (v : SmallVertex n),
      (ψ (frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) (sum_coordinates a v)) :
        FockGoncharovTorus R w τ n) =
          QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK fun m => v.1 m))) :
    ψ = triangleTrace hn w hτ hinj :=
  (existsUnique_triangleTrace hn w hτ hinj).choose_spec.2 ψ h

/-- **The theorem of p.61**: a simple stated arc at the corner `a`, in either direction, goes to the
sum of the monomials of the compatible paths. -/
theorem apply_arc (f : F) (a : Fin 3) (s t : Fin n) (W : FramedWeb (𝓡∂ 2) D n) :
    (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
      (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) = slnCornerValue w τ f a s t) ∧
    (W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
      (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) = slnReverseCornerValue w τ f a s t) :=
  (hasArcValues_of_frame hn hτ hinj (existsUnique_triangleTrace hn w hτ hinj).choose_spec.1 f).2
    a s t W

/-- There are such arcs at every corner, for all states. -/
theorem exists_arc (f : F) (a : Fin 3) (s t : Fin n) : ∃ W : FramedWeb (𝓡∂ 2) D n,
    W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∧
      (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) = slnCornerValue w τ f a s t :=
  (FurtherTheory.TriangleFrame.exists_arc hτ hinj f ((by decide : ∀ a : Fin 3, a ≠ a + 2) a)
    s t).imp fun W hW => ⟨hW, (apply_arc hn w hτ hinj f a s t W).1 hW⟩

/-- The quantum trace on the skein algebra, without reduction, satisfies the auxiliary predicate
`Skein.IsSLnTriangleMap` at every face. -/
theorem isSLnTriangleMap (f : F) : IsSLnTriangleMap w τ f ((balanced w τ n).val.comp
    ((triangleTrace hn w hτ hinj).comp (ReducedSLnSkein.ofStated n o R (w ^ n)))) :=
  FurtherNotions.SLnTriangleMap.iff_hasArcValues.2 ⟨hτ, hasArcValues_of_frame hn hτ hinj
    (existsUnique_triangleTrace hn w hτ hinj).choose_spec.1 f⟩

/-- This predicate at all faces characterises it. -/
theorem forall_isSLnTriangleMap_iff
    (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) :
    (∀ f, IsSLnTriangleMap w τ f φ) ↔
      ∀ x, φ x = triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) x) := by
  refine ⟨fun hφ => DFunLike.congr_fun (FurtherTheory.CornerGeneration.eq_of_isSLnTriangleMap hn hτ
    hinj hφ (isSLnTriangleMap hn w hτ hinj)), fun hφ f => ?_⟩
  convert isSLnTriangleMap hn w hτ hinj f
  exact AlgHom.ext hφ

/-- **The case `n = 2`.**  A simple arc around the corner `a`, in either direction, with the state
`s` on the side `a` and the state `t` on the side `a + 2`, goes to `0` if `s < t`, and otherwise to
one monomial: for the states `1, 1` that of minus the coordinate at `a`, for `2, 2` that of the
coordinate at `a`, and for `2, 1` that with the exponents `1` and `-1` on the sides `a` and
`a + 2`. -/
theorem apply_arc_two {w : Rˣ} (f : F) (a : Fin 3) (s t : Fin 2) (W : FramedWeb (𝓡∂ 2) D 2)
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∨
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s) :
    (triangleTrace le_rfl w hτ hinj (.ofStated 2 o R (w ^ 2) (StatedSLnSkein.mk o R (w ^ 2) W)) :
      FockGoncharovTorus R w τ 2) =
        if s < t then 0 else QuantumTorus.e w (τ.nForm 2) (triangleExponent τ f fun b =>
          if t < s then (b.1 (a + 1) : ℤ) - b.1 (a + 2) else if s = 0 then -b.1 a else b.1 a) := by
  obtain ⟨h1, h2, h3⟩ := TriangleMapSanity.slnCornerValue_two w τ f a
  obtain ⟨h1', h2', h3'⟩ := TriangleMapSanity.slnReverseCornerValue_two w τ f a
  obtain ⟨h, h'⟩ := apply_arc le_rfl w hτ hinj f a s t W
  have hv := hW.imp h h'
  have hb := (by decide : ∀ (a : Fin 3) (b : SmallVertex 2), (if (b.1 a : ℕ) = 0 then 0 else
    if (b.1 (a + 2) : ℕ) = 0 then 1 else -1 : ℤ) = (b.1 (a + 1) : ℤ) - b.1 (a + 2)) a
  obtain h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ s t : Fin 2,
    s < t ∨ s = 0 ∧ t = 0 ∨ s = 1 ∧ t = 1 ∨ s = 1 ∧ t = 0) s t
  · rw [(TriangleMapSanity.slnCornerValue_bad w _ f a h0).1,
      (TriangleMapSanity.slnCornerValue_bad w _ f a h0).2, or_self] at hv
    rw [hv, if_pos h0]
  · rw [h1, h1', or_self] at hv
    rw [hv, if_neg (lt_irrefl _)]
    simp [TriangleMapSanity.faceMonomial]
  · rw [h2, h2', or_self] at hv
    rw [hv, if_neg (lt_irrefl _)]
    simp [TriangleMapSanity.faceMonomial]
  · rw [h3, h3', or_self] at hv
    simp only [hb] at hv
    rw [hv, if_neg (by decide)]
    simp [TriangleMapSanity.faceMonomial]

end

/-! ### The ideal triangle -/

/-- The case `n = 2` on the ideal triangle itself. -/
theorem apply_modelArc_two (w : ℚˣ) (a : Fin 3) (s t : Fin 2)
    (W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} 2)
    (hW : W.IsSimpleArc (ModelTriangle.triangulation.edgeSet a)
        (ModelTriangle.triangulation.edgeSet (a + 2)) s t ∨
      W.IsSimpleArc (ModelTriangle.triangulation.edgeSet (a + 2))
        (ModelTriangle.triangulation.edgeSet a) t s) :
    (triangleTrace le_rfl w ModelTriangle.isSmooth_triangulation.{0} (fun _ _ h => Prod.ext rfl h)
        (.ofStated 2 _ ℚ (w ^ 2) (StatedSLnSkein.mk _ ℚ (w ^ 2) W)) :
      FockGoncharovTorus ℚ w ModelTriangle.triangulation.{0} 2) =
        if s < t then 0 else QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 2)
          (triangleExponent ModelTriangle.triangulation.{0} () fun b =>
            if t < s then (b.1 (a + 1) : ℤ) - b.1 (a + 2) else if s = 0 then -b.1 a else b.1 a) :=
  apply_arc_two _ _ () a s t W hW

/-- **The quantum trace is `ℤ/3`-equivariant.**  Let `ρ` be an orientation preserving diffeomorphism
of the ideal triangle that carries each side `k` to the side `k + r`.  Then the quantum trace sends
a web to the value at its preimage under `ρ`, turned by `r`. -/
theorem apply_eq_turnTorus [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)} (hn : 2 ≤ n)
    (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : Unit × Fin 3 => τ.side p.1 p.2) {ρ ρ' : D → D}
    (h : IsSummand o o ρ ρ') (hρ : Function.Surjective ρ) (r : Fin 3)
    (hside : ∀ k, ρ '' τ.edgeSet (τ.side () k) = τ.edgeSet (τ.side () (k + r)))
    (W : FramedWeb (𝓡∂ 2) D n) :
    (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) =
      turnTorus hinj w r (triangleTrace hn w hτ hinj
        (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) (h.webPart W)))) := by
  have key : (SLnTriangle.ofTriangle (R := R) (n := n) τ () (fun _ => rfl) w ()).comp
      (turnTorus hinj w r) = (SLnNaturality.relabel w (Equiv.refl Unit) fun _ => r).comp
        (SLnTriangle.ofTriangle τ () (fun _ => rfl) w ()) := by
    refine QuantumTorus.algHom_ext fun k => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, turnTorus_e, SLnTriangle.ofTriangle_e,
      SLnTriangle.ofTriangle_e, SLnNaturality.relabel_e]
    refine congrArg _ (funext fun ⟨_, b⟩ => ?_)
    rw [SLnTriangle.singleFace_self, turnExponent_apply hinj]
    exact (SLnTriangle.singleFace_self () (fun b => k (τ.smallVertex () b))
      (SLnNaturality.turn r b)).symm
  refine QuantumTorus.map_injective _ _ (fun a b hab => funext fun v => ?_)
    ((SLnNaturality.ofTriangle_triangleMap hn (isSLnTriangleMap hn w hτ hinj ())
      (Equiv.refl Unit) (fun _ => r) () h hρ hside W).trans (AlgHom.congr_fun key _).symm)
  obtain ⟨⟨⟨⟩, b⟩, rfl⟩ := SLnTriangle.smallVertex_surjective τ v
  simpa [SLnTriangle.singleFace_self] using congrFun hab ((), b)

open Classical in
/-- **The boundary exponents of p.59.**  The quantum trace sends every web in the ideal triangle to
a combination of monomials which have the same exponent at the vertex `b` of the side `k`, the
pairing `n ⟨d, ϖᵢ⟩` with `i = b (k + 1)`.  Here `d` is the degree of the web on this side: an end
where the web leaves the triangle adds to `d` the weight of its conjugate state, and one where it
enters subtracts the weight of its state. -/
theorem apply_mem_span_ends (hn : 2 ≤ n) (w : Rˣ) (W : FramedWeb (𝓡∂ 2) ModelTriangle n) {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ModelTriangle × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ModelTriangle × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s) :
    (triangleTrace hn w ModelTriangle.isSmooth_triangulation (fun _ _ h => Prod.ext rfl h)
        (.ofStated n _ R (w ^ n) (StatedSLnSkein.mk _ R (w ^ n) W)) :
      FockGoncharovTorus R w ModelTriangle.triangulation n) ∈ Submodule.span R
      (QuantumTorus.e w (ModelTriangle.triangulation.nForm n) ''
        {K | ∀ (k : Fin 3) (b : SmallVertex n), (b.1 (k + 2) : ℕ) = 0 →
          K (ModelTriangle.triangulation.smallVertex () b) =
            ∑ x : Fin nE × Bool with (endFrame e x).proj.1 ∈
                ModelTriangle.triangulation.edgeSet (ModelTriangle.triangulation.side () k),
              bif x.2 then (if n ≤ (s x.1 x.2 : ℕ) + b.1 (k + 1) then (n : ℤ) else 0) - b.1 (k + 1)
              else b.1 (k + 1) - if (s x.1 x.2 : ℕ) < b.1 (k + 1) then (n : ℤ) else 0}) :=
  TriangleTraceSanity.apply_mem_span_ends.{_, _, 0} hn w
    (isSLnTriangleMap hn w ModelTriangle.isSmooth_triangulation (fun _ _ h => Prod.ext rfl h) ())
    W hp hf hv hs

/-- **Chekhov and Shapiro's theorem**: the values of the quantum trace on the arcs around a corner
of the ideal triangle form a quantum matrix of determinant `1`. -/
theorem isQMatrix_apply_arcs (hn : 2 ≤ n) (w : Rˣ) (a : Fin 3)
    (C : Fin n → Fin n → FramedWeb (𝓡∂ 2) ModelTriangle n)
    (hC : ∀ s t, (C s t).IsSimpleArc (ModelTriangle.triangulation.edgeSet a)
      (ModelTriangle.triangulation.edgeSet (a + 2)) s t) :
    let M : Fin n → Fin n → FockGoncharovTorus R w ModelTriangle.triangulation n := fun s t =>
      triangleTrace hn w ModelTriangle.isSmooth_triangulation (fun _ _ h => Prod.ext rfl h)
        (.ofStated n _ R (w ^ n) (StatedSLnSkein.mk _ R (w ^ n) (C s t)))
    QuantumGroup.IsQMatrix (w ^ (2 * n ^ 2))⁻¹ M ∧
      QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ M = 1 := by
  intro M
  have hM : M = fun s t => slnCornerValue w _ () a s t :=
    funext₂ fun s t => (apply_arc hn w _ _ () a s t _).1 (hC s t)
  obtain ⟨h, h', -⟩ := TriangleMapSanity.isQMatrix_slnCornerValue (R := R) w
    ModelTriangle.triangulation () (fun _ => rfl) (fun _ _ h => h) (by omega : 0 < n) a
  exact ⟨hM ▸ h, hM ▸ h'⟩

end FurtherTheorems.SLnQuantumTrace.TriangleSanity

end
