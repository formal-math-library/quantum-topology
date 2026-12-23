import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# A component over a loop of the plane

A component of a framed link that lies, in coordinates of space, vertically framed over a loop of
the plane, with no other component over that loop and the others below a bound, may be lifted
above them and shrunk to a round circle, as every loop is isotopic to the round one. So the class
of the link is `-(A² + A⁻²)` times that of the link without the component.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The point of space over a point of the plane at a height. -/
def planePointAt (z : ℂ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, h]

/-- The coordinates of a point over the plane. -/
lemma planePointAt_apply (z : ℂ) (h : ℝ) :
    planePointAt z h 0 = z.re ∧ planePointAt z h 1 = z.im ∧ planePointAt z h 2 = h :=
  ⟨rfl, rfl, rfl⟩

/-- The point of the plane below a point over it. -/
lemma mk_planePointAt (z : ℂ) (h : ℝ) :
    (⟨planePointAt z h 0, planePointAt z h 1⟩ : ℂ) = z :=
  rfl

/-- Points over the plane move with the velocities of the point and of the height. -/
lemma hasDerivAt_planePointAt {z : ℝ → ℂ} {f : ℝ → ℝ} {z' : ℂ} {f' t : ℝ}
    (hz : HasDerivAt z z' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => planePointAt (z u) (f u)) (planePointAt z' f') t := by
  let T : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun p => planePointAt p.1 p.2
      map_add' := fun p q => by ext i; fin_cases i <;> simp [planePointAt]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [planePointAt] }
  refine (T.hasFDerivAt.comp_hasDerivAt t
    (hz.hasFDerivAt.prodMk hf.hasFDerivAt).hasDerivAt).congr_deriv ?_
  simp [T]

/-- Points over the plane depend smoothly on the point and the height. -/
lemma contDiff_planePointAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : V → ℂ}
    {h : V → ℝ} (hz : ContDiff ℝ ∞ z) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => planePointAt (z x) (h x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [Complex.reCLM.contDiff.comp hz, Complex.imCLM.contDiff.comp hz, hh]

/-- Framed points in coordinates of space depend smoothly on the point and the vector. -/
lemma contMDiff_chartPoint (hφ : IsPositiveEmbedding o φ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P U : V → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    (hU : ContDiff ℝ ∞ U) :
    ContMDiff 𝓘(ℝ, V) I.tangent ∞ fun x => framed I φ (P x, U x) :=
  (LineKink.contMDiff_framed hφ.2.1).comp (contMDiff_iff_contDiff.2 (hP.prodMk hU) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
      fun x => (P x, U x))

/-- A curve that is transverse to its vector in coordinates of space is so in the manifold. -/
lemma linearIndependent_chartPoint (hφ : IsPositiveEmbedding o φ)
    {P U : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hP : DifferentiableAt ℝ P t)
    (h : LinearIndependent ℝ ![deriv P t, U t]) :
    LinearIndependent ℝ ![curveVelocity I (fun u => (framed I φ (P u, U u)).proj) t,
      (framed I φ (P t, U t)).2] :=
  LineKink.linearIndependent_framed hφ.2.1 (fun p => (hφ.bijective_mfderiv p).1)
    hP.hasDerivAt h

/-- One component may be moved in coordinates of space by a family of embedded transversely
framed closed curves that meet no other component. -/
theorem exists_isIsotopic_update (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M)
    (i₀ : Fin L.numComponents) {P U : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    (hU : ContDiff ℝ ∞ U) (hPper : ∀ s t, P (s, t + 1) = P (s, t))
    (hUper : ∀ s t, U (s, t + 1) = U (s, t))
    (hinj : ∀ s a b, P (s, a) = P (s, b) → ∃ k : ℤ, b = a + k)
    (hind : ∀ s t, LinearIndependent ℝ ![deriv (fun u => P (s, u)) t, U (s, t)])
    (havoid : ∀ j ≠ i₀, ∀ s a b, φ (P (s, a)) ≠ L.curve j b)
    (h0 : ∀ t, L.band i₀ t = framed I φ (P (0, t), U (0, t))) :
    ∃ h : IsFramedLinkBand (update L.band i₀
        fun t => framed I φ (P (1, t), U (1, t))),
      L.IsIsotopic ⟨_, _, h⟩ := by
  let g : ℝ → ℝ → TangentBundle I M := fun s t => framed I φ (P (s, t), U (s, t))
  have hline : ∀ s : ℝ, ContDiff ℝ ∞ fun t : ℝ => (s, t) := fun s =>
    contDiff_const.prodMk contDiff_id
  have hb : ∀ s, IsFramedLinkBand (update L.band i₀ (g s)) := by
    intro s
    have hL := L.isFramedLinkBand
    refine ⟨fun i => ?_, fun i => ?_, fun i j a b hab => ?_, fun i t => ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [update_self]
        exact contMDiff_chartPoint hφ (hP.comp (hline s)) (hU.comp (hline s))
      · rw [update_of_ne hi]
        exact hL.smooth i
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [update_self]
        intro t
        simp only [g, hPper, hUper]
      · rw [update_of_ne hi]
        exact hL.periodic i
    · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi hj
        simp only [update_self] at hab
        exact ⟨rfl, hinj s a b (hφ.1.injective hab)⟩
      · subst hi
        simp only [update_self, update_of_ne hj] at hab
        exact absurd hab (havoid j hj s a b)
      · subst hj
        simp only [update_self, update_of_ne hi] at hab
        exact absurd hab.symm (havoid i hi s b a)
      · simp only [update_of_ne hi, update_of_ne hj] at hab
        exact hL.injective i j a b hab
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [update_self]
        exact linearIndependent_chartPoint hφ (U := fun u => U (s, u))
          (((hP.comp (hline s)).differentiable (by simp)) t) (hind s t)
      · rw [update_of_ne hi]
        exact hL.independent i t
  refine ⟨hb 1, .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun i p => update L.band i₀ (g p.1) i p.2, fun i => ?_, hb, fun i t => ?_, fun i t => rfl⟩⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      exact contMDiff_chartPoint hφ (P := P) (U := U) hP hU
    · simp only [update_of_ne hi]
      exact (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      exact (h0 t).symm
    · simp only [update_of_ne hi]

omit [FiniteDimensional ℝ E] in
/-- A component of a link may be left out. -/
theorem exists_erase (L : FramedLink I M) (i₀ : Fin L.numComponents) :
    ∃ (L₀ : FramedLink I M) (g : Fin L₀.numComponents → Fin L.numComponents),
      Injective g ∧ (∀ k, g k ≠ i₀) ∧ (∀ j ≠ i₀, ∃ k, g k = j) ∧
      (∀ k, L₀.band k = L.band (g k)) ∧ L₀.numComponents + 1 = L.numComponents := by
  classical
  let e : Fin (Fintype.card {j // j ≠ i₀}) ≃ {j // j ≠ i₀} := (Fintype.equivFin _).symm
  have hL := L.isFramedLinkBand
  refine ⟨⟨_, fun k => L.band (e k).1, fun k => hL.smooth _, fun k => hL.periodic _,
    fun k l a b h => ⟨e.injective (Subtype.ext (hL.injective _ _ a b h).1),
      (hL.injective _ _ a b h).2⟩, fun k t => hL.independent _ t⟩, fun k => (e k).1,
    fun k l h => e.injective (Subtype.ext h), fun k => (e k).2,
    fun j hj => ⟨e.symm ⟨j, hj⟩, by simp⟩, fun k => rfl, ?_⟩
  show Fintype.card {j // j ≠ i₀} + 1 = L.numComponents
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  exact Nat.sub_add_cancel (Fin.pos i₀)

omit [FiniteDimensional ℝ E] in
/-- The framed points of a link with one component left out. -/
lemma support_erase {L L₀ : FramedLink I M} {i₀ : Fin L.numComponents}
    {g : Fin L₀.numComponents → Fin L.numComponents} (hg : ∀ k, g k ≠ i₀)
    (hg' : ∀ j ≠ i₀, ∃ k, g k = j) (hband : ∀ k, L₀.band k = L.band (g k)) :
    L.support = L₀.support ∪ range (L.band i₀) := by
  refine subset_antisymm (iUnion_subset fun j => ?_) (union_subset (iUnion_subset fun k => ?_) ?_)
  · rcases eq_or_ne j i₀ with rfl | hj
    · exact subset_union_right
    · obtain ⟨k, rfl⟩ := hg' j hj
      rw [← hband]
      exact subset_union_of_subset_left (subset_iUnion (fun k => range (L₀.band k)) k) _
  · rw [hband]
    exact subset_iUnion (fun j => range (L.band j)) (g k)
  · exact subset_iUnion (fun j => range (L.band j)) i₀

/-- A positive embedding after a smooth injective map of space with positive determinant is a
positive embedding. -/
lemma IsPositiveEmbedding.comp_of_det_pos (hφ : IsPositiveEmbedding o φ)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g)
    (hinj : Injective g)
    (hdet : ∀ q, 0 < Matrix.det (Matrix.of fun i j => fderiv ℝ g q (EuclideanSpace.single j 1) i)) :
    IsPositiveEmbedding o (φ ∘ g) := by
  refine (isPositiveEmbedding_of_isOrientationPreserving (o := standardOrientation 3) hg.contMDiff
    hinj fun q => ?_).comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  rw [Closure.differential_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  refine lt_of_lt_of_eq (hdet q) (congrArg Matrix.det ?_)
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- Coordinates doubled horizontally and centred at a height. -/
def raisedWindow (C : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q 0, 2 * q 1, q 2 + C]

/-- The raised window is smooth with derivative doubling the horizontal coordinates. -/
lemma hasFDerivAt_raisedWindow (C : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (raisedWindow C) D q ∧ ∀ v, D v = !₂[2 * v 0, 2 * v 1, v 2] := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[2 * v 0, 2 * v 1, v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] },
    hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_),
    fun v => rfl⟩
  have hp : ∀ j, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · refine ((hp 0).const_mul 2).congr_fderiv ?_
    ext v; simp
  · refine ((hp 1).const_mul 2).congr_fderiv ?_
    ext v; simp
  · refine ((hp 2).add_const C).congr_fderiv ?_
    ext v; simp

/-- A positive embedding stays one in raised window coordinates. -/
lemma isPositiveEmbedding_comp_raisedWindow (hφ : IsPositiveEmbedding o φ) (C : ℝ) :
    IsPositiveEmbedding o (φ ∘ raisedWindow C) := by
  refine hφ.comp_of_det_pos ?_ ?_ ?_
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [raisedWindow] <;> fun_prop
  · intro p q h
    ext i
    have := congrArg (· i) h
    fin_cases i <;> simpa [raisedWindow] using this
  · intro q
    obtain ⟨D, hD, hv⟩ := hasFDerivAt_raisedWindow C q
    simp [hD.fderiv, hv, Matrix.det_fin_three]

/-- A vertically framed round circle at a height is the trivial circle of a raised window. -/
lemma range_circle_eq_localPiece (hφ : IsPositiveEmbedding o φ) (C : ℝ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    range (fun t =>
      framed I φ (planePointAt (circleMap 0 1 (ε * (2 * Real.pi * t))) C, vertical)) =
      localPiece (φ ∘ raisedWindow C) unknotModel := by
  have hT : ∀ q, tangentMap (𝓡 3) I (φ ∘ raisedWindow C) ⟨q, vertical⟩ =
      framed I φ (raisedWindow C q, vertical) := fun q => by
    obtain ⟨D, hD, hv⟩ := hasFDerivAt_raisedWindow C q
    rw [tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
      hD.differentiableAt.mdifferentiableAt]
    congr 1
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (raisedWindow C) q vertical = vertical
    rw [mfderiv_eq_fderiv, hD.fderiv]
    refine (hv vertical).trans ?_
    ext i; fin_cases i <;> simp [vertical]
  ext z
  simp only [localPiece, mem_range, Set.mem_image, hT]
  constructor
  · rintro ⟨t, rfl⟩
    set w := circleMap 0 1 (ε * (2 * Real.pi * t)) with hw
    have hn : w.re * w.re + w.im * w.im = 1 := by
      have := norm_circleMap_zero 1 (ε * (2 * Real.pi * t))
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, this]
      simp
    refine ⟨!₂[w.re / 2, w.im / 2, 0], ⟨⟨by simp; nlinarith, by simp⟩, fun i => ?_⟩, ?_⟩
    · have h0 : |w.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      have h1 : |w.im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      fin_cases i <;> simp [abs_div] <;> linarith
    · congr 2
      ext i
      fin_cases i <;> simp [raisedWindow, planePointAt]
      · ring
      · ring
  · rintro ⟨q, ⟨⟨h01, h2⟩, -⟩, rfl⟩
    have hw : ‖(⟨2 * q 0, 2 * q 1⟩ : ℂ)‖ = |(1 : ℝ)| := by
      rw [abs_one, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    obtain ⟨θ, hθ⟩ : (⟨2 * q 0, 2 * q 1⟩ : ℂ) ∈ range (circleMap 0 1) := by
      rw [range_circleMap]; simpa using hw
    refine ⟨θ / (ε * (2 * Real.pi)), ?_⟩
    have he : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    rw [show ε * (2 * Real.pi * (θ / (ε * (2 * Real.pi)))) = θ by field_simp, hθ]
    congr 2
    ext i
    fin_cases i <;> simp [raisedWindow, planePointAt, h2]

/-- A component lying vertically framed over a loop of the plane, over which no other component
runs, the others staying below some height, is a trivial circle. -/
theorem mk_eq_smul_of_planar_component (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M)
    {i₀ : Fin L.numComponents} {γ : ℝ → ℂ} (hγ : PlaneCurves.IsLoop γ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hper : Periodic h 1) {b : ℝ}
    (hband : ∀ t, L.band i₀ t = framed I φ (planePointAt (γ t) (h t), vertical))
    (hout : ∀ j ≠ i₀, ∀ t q, φ q = L.curve j t →
      q 2 < b ∧ (⟨q 0, q 1⟩ : ℂ) ∉ range γ)
    {L₀ : FramedLink I M} {g : Fin L₀.numComponents → Fin L.numComponents}
    (hg : ∀ k, g k ≠ i₀) (hg' : ∀ j ≠ i₀, ∃ k, g k = j)
    (hL₀ : ∀ k, L₀.band k = L.band (g k)) :
    SkeinModule.mk o R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  obtain ⟨C, hC⟩ : ∃ C, b + 1 ≤ C := ⟨_, le_rfl⟩
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hvert : ∀ {z : ℝ → ℂ} {f : ℝ → ℝ} {t : ℝ}, DifferentiableAt ℝ z t →
      DifferentiableAt ℝ f t → deriv z t ≠ 0 →
      LinearIndependent ℝ ![deriv (fun u => planePointAt (z u) (f u)) t, vertical] := by
    intro z f t hz hf hne
    have hd : deriv (fun u => planePointAt (z u) (f u)) t =
        planePointAt (deriv z t) (deriv f t) :=
      (hasDerivAt_planePointAt hz.hasDerivAt hf.hasDerivAt).deriv
    rw [hd, LinearIndependent.pair_iff]
    intro a c hac
    have e0 := congrArg (· 0) hac
    have e1 := congrArg (· 1) hac
    have e2 := congrArg (· 2) hac
    simp [planePointAt, vertical] at e0 e1 e2
    have ha : a = 0 := by
      by_contra ha
      exact hne (Complex.ext (e0.resolve_left ha) (e1.resolve_left ha))
    exact ⟨ha, by simpa [ha] using e2⟩
  -- lift the component
  obtain ⟨hb₁, hiso₁⟩ := exists_isIsotopic_update hφ L i₀
    (P := fun p => planePointAt (γ p.2) ((1 - σ p.1) * h p.2 + σ p.1 * C))
    (U := fun _ => vertical)
    (contDiff_planePointAt (hγ.contDiff.comp contDiff_snd)
      (((contDiff_const.sub hσ).mul (hh.comp contDiff_snd)).add (hσ.mul contDiff_const)))
    contDiff_const (fun s t => by simp only [hγ.periodic t, hper t]) (fun _ _ => rfl)
    (fun s a c e => hγ.inj a c <| by
      rw [← mk_planePointAt (γ a) ((1 - σ s) * h a + σ s * C), e, mk_planePointAt])
    (fun s t => hvert (f := fun u => (1 - σ s) * h u + σ s * C)
      (hγ.contDiff.differentiable (by simp) t)
      (((hh.differentiable (by simp) t).const_mul _).add_const _) (hγ.deriv_ne t))
    (fun j hj s a c e => (hout j hj c _ e).2 ⟨a, (mk_planePointAt _ _).symm⟩)
    (fun t => by simp [hband t, σ, Real.smoothTransition.zero])
  set L₁ : FramedLink I M := ⟨_, _, hb₁⟩
  have hL₁ne : ∀ j, (j : Fin L.numComponents) ≠ i₀ → L₁.band j = L.band j := fun j hj =>
    update_of_ne hj _ _
  have hL₁self : ∀ t, L₁.band i₀ t = framed I φ (planePointAt (γ t) C, vertical) :=
    fun t => by simp [L₁, σ, Real.smoothTransition.one]
  -- shrink it to a round circle
  obtain ⟨ε, hε, Φ, hΦ, hΦl, hΦ0, hΦ1⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      PlaneCurves.LoopIsotopic γ fun t => circleMap 0 1 (ε * (2 * Real.pi * t)) := by
    rcases hγ.exists_isotopic_circle with h | h
    · exact ⟨1, .inl rfl, by simpa using h.symm⟩
    · exact ⟨-1, .inr rfl, by simpa using h.symm⟩
  obtain ⟨hb₂, hiso₂⟩ := exists_isIsotopic_update hφ L₁ i₀
    (P := fun p => planePointAt (Φ p.1 p.2) C) (U := fun _ => vertical)
    (contDiff_planePointAt hΦ contDiff_const) contDiff_const
    (fun s t => by simp only [(hΦl s).periodic t]) (fun _ _ => rfl)
    (fun s a c e => (hΦl s).inj a c <| by
      rw [← mk_planePointAt (Φ s a) C, e, mk_planePointAt])
    (fun s t => hvert ((hΦl s).contDiff.differentiable (by simp) t)
      (differentiableAt_const C) ((hΦl s).deriv_ne t))
    (fun j hj s a c e => by
      have he : φ (planePointAt (Φ s a) C) = L.curve j c := by
        rw [e, FramedLink.curve, hL₁ne j hj]; rfl
      have := (hout j hj c _ he).1
      rw [(planePointAt_apply _ _).2.2] at this
      linarith)
    (fun t => by simp [hL₁self t, hΦ0])
  set L₂ : FramedLink I M := ⟨_, _, hb₂⟩
  -- remove the circle
  have hψ : IsPositiveEmbedding o (φ ∘ raisedWindow C) := isPositiveEmbedding_comp_raisedWindow hφ C
  have hdisj : Disjoint L₀.image ((φ ∘ raisedWindow C) '' modelBox) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, hz, rfl⟩ ⟨q, hq, hqe⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hz
    have he : φ (raisedWindow C q) = L.curve (g k) t := by rw [FramedLink.curve, ← hL₀]; exact hqe
    have := (hout _ (hg k) t _ he).1
    simp [raisedWindow] at this
    have := (abs_lt.1 (hq 2)).1
    linarith
  have hsupp : L₂.support = L₀.support ∪ localPiece (φ ∘ raisedWindow C) unknotModel := by
    have h2 : ∀ j ≠ i₀, L₂.band j = L.band j := fun j hj =>
      (update_of_ne hj _ _).trans (hL₁ne j hj)
    rw [support_erase (L := L₂) (L₀ := L₀) (g := g) hg hg' fun k => (hL₀ k).trans
      (h2 _ (hg k)).symm]
    congr 1
    rw [show L₂.band i₀ = fun t =>
      framed I φ (planePointAt (circleMap 0 1 (ε * (2 * Real.pi * t))) C, vertical) by
        funext t; simp [L₂, hΦ1]]
    exact range_circle_eq_localPiece hφ C hε
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (o := o) (R := R) (A := A) (.trans _ _ _ hiso₁ hiso₂)]
  exact SkeinModule.mk_trivialCircleExtension ⟨φ ∘ raisedWindow C, hψ, hdisj, hsupp⟩

end Canon.Skein
