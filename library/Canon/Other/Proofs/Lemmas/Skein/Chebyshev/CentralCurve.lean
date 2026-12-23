import Canon.Other.Proofs.Lemmas.Skein.Homotopy.UnionInvariance
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.Transverse

/-!
# Commuting with threaded simple curves

A polynomial threaded along a simple curve of a surface commutes with the skein algebra as soon as
a link may pass through the threaded curve in a box without changing the skein: the link is then
moved from below the curve to above it by a family that meets the curve only regularly. If passing
through costs a factor `c` with `c * c = 1`, a simple curve transverse to the threaded one commutes
with it up to `c` to the number of their common points, where the vertical motion meets it.
-/

noncomputable section

open Set Function Polynomial Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {R : Type*} [CommRing R] {A : Rˣ}

namespace SkeinModule

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {T : Polynomial R}

/-- A link may pass in a box through a knot along which `T` is threaded, at the cost of the factor
`c`, by default one. -/
def CanPassThrough (o : ManifoldOrientation I M) (A : Rˣ) (T : Polynomial R) (c : R := 1) : Prop :=
  ∀ {φ : EuclideanSpace ℝ (Fin 3) → M} {C : Set (TangentBundle I M)} {L L' K : FramedLink I M}
    (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image), K.numComponents = 1 →
    IsPositiveEmbedding o φ → AgreesWith φ C crossingModel (L.union K hd) →
    AgreesWith φ C loweredModel (L'.union K hd') → φ (bend 0 • vertical) ∈ L.image →
    φ 0 ∈ K.image → φ (-bend 0 • vertical) ∈ L'.image →
    threadBeside o A T L K hd = c • threadBeside o A T L' K hd'

/-- If a link may pass through a threaded knot in a box, its skein beside the threaded knot only
depends on its isotopy class. -/
theorem CanPassThrough.threadBeside_eq_of_isIsotopic (h : CanPassThrough o A T)
    (hE : finrank ℝ E = 3) {L L' : FramedLink I M} (hi : L.IsIsotopic L') (K : FramedLink I M)
    (hK : K.numComponents = 1) (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image) :
    threadBeside o A T L K hd = threadBeside o A T L' K hd' := by
  have hf : IsPairInvariant o fun (L K : FramedLink I M) hd =>
      if K.numComponents = 1 then threadBeside o A T L K hd else 0 := {
    involutive := fun _ => rfl
    family := fun n m Γ Δ hΓ hΔ hd _ => by
      show (if m = 1 then _ else _) = if m = 1 then _ else _
      rw [threadBeside_eq_of_family T hΓ hΔ hd 0 1]
    support := fun hd hd' e => by
      show (if _ then _ else _) = if _ then _ else _
      rw [threadBeside_eq_of_support_eq T hd hd' e]
    crossing := fun {φ C L L' K} hd hd' hφ h₁ h₂ a b c => by
      show (if _ then _ else _) = if _ then _ else _
      split_ifs with hK'
      · exact (h hd hd' hK' hφ h₁ h₂ a b c).trans (one_smul _ _)
      · rfl }
  simpa [hK] using hf.eq_of_isIsotopic hE hi K hd hd'

end SkeinModule

namespace SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {T : Polynomial R}

/-- The link `L` pushed into the heights of `J`. -/
private abbrev pushed (J : Subinterval) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  L.map (Subinterval.contMDiff_vmap I J) J.vmap_injective (Subinterval.injective_mfderiv_vmap I J)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space F] in
/-- Links pushed into intervals one below the other are disjoint. -/
private lemma disjoint_pushed {J P : Subinterval} (h : J.hi ≤ P.lo ∨ P.hi ≤ J.lo)
    (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    Disjoint (pushed J L).image (pushed P K).image := by
  simp only [pushed, FramedLink.image_map]
  refine Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) ?_
  rcases h with h | h
  exacts [Subinterval.disjoint_range _ _ h, (Subinterval.disjoint_range _ _ h).symm]

/-- Sliding a link and a threaded one through ordered heights keeps the skein. -/
private lemma threadBeside_slide {J J' P P' : Subinterval}
    (h : (J.hi ≤ P.lo ∧ J'.hi ≤ P'.lo) ∨ (P.hi ≤ J.lo ∧ P'.hi ≤ J'.lo))
    (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (hd) (hd') :
    SkeinModule.threadBeside (thickeningOrientation o) A T (pushed J L) (pushed P K) hd =
      SkeinModule.threadBeside (thickeningOrientation o) A T (pushed J' L) (pushed P' K) hd' := by
  have hs : ∀ s, Disjoint ((FramedLink.isSmoothFamily_slide J J' L).member s).image
      ((FramedLink.isSmoothFamily_slide P P' K).member s).image := fun s => by
    refine Disjoint.mono (FramedLink.image_slide_subset J J' L s)
      (FramedLink.image_slide_subset P P' K s) ?_
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [Subinterval.disjoint_range _ _ (Subinterval.lerp_mono h h' _ _),
      (Subinterval.disjoint_range _ _ (Subinterval.lerp_mono h h' _ _)).symm]
  have e : ∀ (J J' : Subinterval) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)),
      (FramedLink.isSmoothFamily_slide J J' L).member 0 = pushed J L ∧
        (FramedLink.isSmoothFamily_slide J J' L).member 1 = pushed J' L := fun J J' L => by
    constructor <;>
      simp [FramedLink.IsSmoothFamily.member, pushed, FramedLink.map, Subinterval.slide_of_nonpos,
        Subinterval.slide_of_one_le]
  exact (pair_congr _ (e J J' L).1.symm (e P P' K).1.symm _ (hs 0)).trans
    ((SkeinModule.threadBeside_eq_of_family T _ _ hs 0 1).trans
      (pair_congr _ (e J J' L).2 (e P P' K).2 _ _))

/-- The product of a link and a threaded curve is the link above the threaded curve. -/
private lemma mk_mul_aeval [Nontrivial R] {J P : Subinterval} (h : P.hi ≤ J.lo)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (γ : SimpleClosedCurve I F) :
    mk o R A L * aeval (mk o R A γ.flatLift) T =
      SkeinModule.threadBeside (thickeningOrientation o) A T (pushed J L) (pushed P γ.flatLift)
        (disjoint_pushed (.inr h) L γ.flatLift) := by
  have raised : L.map contMDiff_raise raise_injective injective_mfderiv_raise =
      pushed upperHalf L := by simp [pushed, FramedLink.map, raise_eq_vmap]
  have lowered : γ.flatLift.map contMDiff_lower lower_injective injective_mfderiv_lower =
      pushed lowerHalf γ.flatLift := by simp [pushed, FramedLink.map, lower_eq_vmap]
  have hT : (aeval (mk o R A γ.flatLift) T : SkeinAlgebra o R A) =
      SkeinModule.threadEach (thickeningOrientation o) A γ.flatLift fun _ => T :=
    SkeinModule.isThreading_iff_eq_threadEach.1 (isThreading_flatLift γ)
  have hL : mk o R A L =
      SkeinModule.threadEach (thickeningOrientation o) A L fun _ => (X : Polynomial R) :=
    (SkeinModule.threadEach_X L).symm
  rw [hT, hL]
  exact (SkeinModule.threadEach_union_map L γ.flatLift (fun _ => X) (fun _ => T) contMDiff_raise
    raise_injective (isOrientationPreserving_raise o) contMDiff_lower lower_injective
    (isOrientationPreserving_lower o) disjoint_range_raise_lower
    (L.disjoint_image_map _ _ _ (disjoint_range_raise_lower.symm.mono_left (by
      rw [FramedLink.image_map]; exact image_subset_range _ _)))).symm.trans
    ((pair_congr (fun L K hd => SkeinModule.threadBeside (thickeningOrientation o) A T L K hd)
      raised lowered _ (disjoint_pushed (.inr le_rfl) L γ.flatLift)).trans
      (threadBeside_slide (.inr ⟨le_rfl, h⟩) L γ.flatLift _ _))

/-- The product of a threaded curve and a link is the link below the threaded curve. -/
private lemma aeval_mul_mk [Nontrivial R] {J P : Subinterval} (h : J.hi ≤ P.lo)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (γ : SimpleClosedCurve I F) :
    aeval (mk o R A γ.flatLift) T * mk o R A L =
      SkeinModule.threadBeside (thickeningOrientation o) A T (pushed J L) (pushed P γ.flatLift)
        (disjoint_pushed (.inl h) L γ.flatLift) := by
  have lowered : L.map contMDiff_lower lower_injective injective_mfderiv_lower =
      pushed lowerHalf L := by simp [pushed, FramedLink.map, lower_eq_vmap]
  have raised : γ.flatLift.map contMDiff_raise raise_injective injective_mfderiv_raise =
      pushed upperHalf γ.flatLift := by simp [pushed, FramedLink.map, raise_eq_vmap]
  have hT : (aeval (mk o R A γ.flatLift) T : SkeinAlgebra o R A) =
      SkeinModule.threadEach (thickeningOrientation o) A γ.flatLift fun _ => T :=
    SkeinModule.isThreading_iff_eq_threadEach.1 (isThreading_flatLift γ)
  have hL : mk o R A L =
      SkeinModule.threadEach (thickeningOrientation o) A L fun _ => (X : Polynomial R) :=
    (SkeinModule.threadEach_X L).symm
  rw [hT, hL]
  exact (SkeinModule.threadEach_union_map γ.flatLift L (fun _ => T) (fun _ => X) contMDiff_raise
    raise_injective (isOrientationPreserving_raise o) contMDiff_lower lower_injective
    (isOrientationPreserving_lower o) disjoint_range_raise_lower
    (γ.flatLift.disjoint_image_map _ _ _ (disjoint_range_raise_lower.symm.mono_left (by
      rw [FramedLink.image_map]; exact image_subset_range _ _)))).symm.trans
    ((SkeinModule.threadBeside_comm T _ _ _).trans
      ((pair_congr (fun L K hd => SkeinModule.threadBeside (thickeningOrientation o) A T L K hd)
        lowered raised _ (disjoint_pushed (.inl le_rfl) L γ.flatLift)).trans
        (threadBeside_slide (.inl ⟨le_rfl, h⟩) L γ.flatLift _ _)))

/-- If links may pass through knots along which `T` is threaded, `T` of a simple curve is
central. -/
theorem aeval_flatLift_mem_center [Nontrivial R] (hE : finrank ℝ E = 2)
    (h : SkeinModule.CanPassThrough (thickeningOrientation o) A T) (γ : SimpleClosedCurve I F) :
    aeval (mk o R A γ.flatLift) T ∈ Subalgebra.center R (SkeinAlgebra o R A) := by
  let low : Subinterval := ⟨0, 1 / 3, le_rfl, by norm_num, by norm_num⟩
  let mid : Subinterval := ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num⟩
  let high : Subinterval := ⟨2 / 3, 1, by norm_num, by norm_num, le_rfl⟩
  refine Subalgebra.mem_center_iff.2 fun x => ?_
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]
  | hmk r L =>
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [mk_mul_aeval (J := high) (P := mid) le_rfl, aeval_mul_mk (J := low) (P := mid) le_rfl]
  exact h.threadBeside_eq_of_isIsotopic (by simp [hE])
    ((FramedLink.isIsotopic_map_vmap high L).trans _ _ _
      (.symm _ _ (FramedLink.isIsotopic_map_vmap low L))) _ rfl _ _

/-- The interval of width `1 / 4` that oscillates between the bottom and the top. -/
private def rising (s : ℝ) : Subinterval :=
  ⟨3 / 8 + Real.sin ((s - 1 / 2) * Real.pi) / 4, 5 / 8 + Real.sin ((s - 1 / 2) * Real.pi) / 4,
    by linarith [Real.neg_one_le_sin ((s - 1 / 2) * Real.pi)], by linarith,
    by linarith [Real.sin_le_one ((s - 1 / 2) * Real.pi)]⟩

/-- If passing through a knot along which `T` is threaded costs `c` with `c * c = 1`, a simple curve
transverse to `γ` commutes with `T` of `γ` up to `c` to the number of their common points. -/
theorem skein_mul_aeval_flatLift [Nontrivial R] (hE : finrank ℝ E = 2) {c : R} (hc : c * c = 1)
    (h : SkeinModule.CanPassThrough (thickeningOrientation o) A T c) {γ β : SimpleClosedCurve I F}
    (ht : γ.IsTransverse β) :
    mk o R A β.flatLift * aeval (mk o R A γ.flatLift) T =
      c ^ (γ.range ∩ β.range).ncard •
        (aeval (mk o R A γ.flatLift) T * mk o R A β.flatLift) := by
  let mid : Subinterval := ⟨3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num⟩
  set M := F × openUnitInterval
  set τ : SkeinModule (thickeningOrientation o) R A → SkeinModule (thickeningOrientation o) R A :=
    fun x => c • x
  have hf : IsPairInvariant (thickeningOrientation o) (fun (L K : FramedLink (I.prod 𝓘(ℝ)) M) hd =>
      if K.numComponents = 1 then SkeinModule.threadBeside (thickeningOrientation o) A T L K hd
      else 0) τ := {
    involutive := fun x => by simp [τ, smul_smul, hc]
    family := fun n m Γ Δ hΓ hΔ hd _ => by
      show (if m = 1 then _ else _) = if m = 1 then _ else _
      rw [SkeinModule.threadBeside_eq_of_family T hΓ hΔ hd 0 1]
    support := fun hd hd' e => by
      show (if _ then _ else _) = if _ then _ else _
      rw [SkeinModule.threadBeside_eq_of_support_eq T hd hd' e]
    crossing := fun {φ C L L' K} hd hd' hφ h₁ h₂ a b d => by
      show (if _ then _ else _) = c • (if _ then _ else _)
      split_ifs with hK'
      · exact h hd hd' hK' hφ h₁ h₂ a b d
      · rw [smul_zero] }
  have hΦ : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((rising p.1).vmap F) (β.flatLift.band i p.2) :=
    FramedLink.isSmoothFamily_map β.flatLift (g := fun s => (rising s).vmap F)
      (contMDiff_vertical I (a := fun _ => 1 / 4)
        (b := fun s => 3 / 8 + Real.sin ((s - 1 / 2) * Real.pi) / 4) contDiff_const (by fun_prop)
        (fun s => (rising s).toFun) fun s t => by simp only [Subinterval.toFun, rising]; ring)
      (fun _ => Subinterval.vmap_injective _) fun _ => Subinterval.injective_mfderiv_vmap I _
  set K := pushed mid γ.flatLift
  -- the moving point and the fixed one
  have hmove : ∀ (i : Fin 1) (s t : ℝ), (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((rising s).vmap F) (β.flatLift.band i t)).proj =
        (β t, (rising s).toFun middleHeight) := fun _ _ _ => rfl
  have hfix : ∀ (j : Fin 1) (u : ℝ), K.curve j u = (γ u, mid.toFun middleHeight) := fun _ _ => rfl
  have hheight : ∀ s, ((rising s).toFun middleHeight : ℝ) =
      1 / 2 + Real.sin ((s - 1 / 2) * Real.pi) / 4 := fun s => by
    simp only [Subinterval.toFun, rising, middleHeight]
    ring
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1,
      (rising s).toFun middleHeight = mid.toFun middleHeight → s = 1 / 2 := fun s hs e => by
    have e' := congrArg Subtype.val e
    rw [hheight] at e'
    simp only [Subinterval.toFun, mid, middleHeight] at e'
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])).1 (by linarith : Real.sin ((s - 1 / 2) * Real.pi) = 0)
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 Real.pi_ne_zero
  have hreg : IsRegularOn (fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((rising p.1).vmap F) (β.flatLift.band i p.2)) K.curve (Icc 0 1) := by
    rintro i j ⟨s, t, u⟩ hs - - e
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
    replace e : (β t, (rising s).toFun middleHeight) = (γ u, mid.toFun middleHeight) := e
    obtain rfl := hzero s hs (congrArg Prod.snd e)
    show LinearIndependent ℝ (M := E × ℝ)
      ![curveVelocity (I.prod 𝓘(ℝ)) (fun r => (β t, (rising r).toFun middleHeight)) (1 / 2),
        curveVelocity (I.prod 𝓘(ℝ)) (fun r => (β r, (rising (1 / 2)).toFun middleHeight)) t,
        curveVelocity (I.prod 𝓘(ℝ)) (fun r => (γ r, mid.toFun middleHeight)) u]
    have hd : HasDerivAt (fun r => ((rising r).toFun middleHeight : ℝ)) (Real.pi / 4) (1 / 2) := by
      simp only [hheight]
      have := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).mul_const Real.pi).sin.div_const
        4).const_add (1 / 2)
      simpa using this
    have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun r => (rising r).toFun middleHeight :=
      contMDiff_iff_val.2 (by simp only [hheight]; exact ContDiff.contMDiff (by fun_prop))
    set v : ℝ := curveVelocity 𝓘(ℝ) (fun r => (rising r).toFun middleHeight) (1 / 2)
    have hv : v ≠ 0 := fun h0 => by
      have := mfderiv_comp_apply (I' := 𝓘(ℝ)) (g := (Subtype.val : openUnitInterval → ℝ))
        (f := fun r => (rising r).toFun middleHeight) (1 / 2 : ℝ)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hs (1 / 2)).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r => (rising r).toFun middleHeight) (1 / 2 : ℝ) (1 : ℝ) =
        v from rfl, h0] at this
      erw [map_zero, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply] at this
      replace this : Real.pi / 4 = (0 : ℝ) := (one_smul ℝ (Real.pi / 4)).symm.trans this
      linarith [Real.pi_pos]
    have hli : LinearIndependent ℝ ![γ.velocity u, β.velocity t] :=
      (SimpleClosedCurve.isTransverse_iff_linearIndependent hE).1 ht u t
        (congrArg Prod.fst e).symm
    have hγ : ∀ (δ : SimpleClosedCurve I F) (z : openUnitInterval) (r : ℝ),
        curveVelocity (I.prod 𝓘(ℝ)) (fun q => (δ q, z)) r = ((δ.velocity r, (0 : ℝ)) : E × ℝ) :=
      fun δ z r => by
        show mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun q => (δ q, z)) r (1 : ℝ) = _
        rw [mfderiv_prodMk (δ.contMDiff_toFun.mdifferentiableAt (by simp)) mdifferentiableAt_const,
          mfderiv_const]
        rfl
    have hh : curveVelocity (I.prod 𝓘(ℝ)) (fun r => (β t, (rising r).toFun middleHeight)) (1 / 2) =
        (((0 : E), v) : E × ℝ) := by
      show mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun r => (β t, (rising r).toFun middleHeight)) (1 / 2 : ℝ)
        (1 : ℝ) = _
      rw [mfderiv_prodMk mdifferentiableAt_const ((hs _).mdifferentiableAt (by simp)),
        mfderiv_const]
      rfl
    rw [hh, hγ β, hγ γ, Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero, smul_eq_mul, mul_zero,
      Prod.mk_eq_zero] at hg
    have h0 : g 0 = 0 := (mul_eq_zero.1 hg.2).resolve_right hv
    obtain ⟨h2, h1⟩ := LinearIndependent.pair_iff.1 hli (g 2) (g 1)
      ((add_comm _ _).trans hg.1)
    intro i; fin_cases i
    exacts [h0, h1, h2]
  have hfract : ∀ (δ : SimpleClosedCurve I F) (r : ℝ), δ (Int.fract r) = δ r := fun δ r => by
    simpa only [mul_one, Int.fract] using δ.periodic.sub_int_mul_eq ⌊r⌋
  -- the hits are the common points
  have hcard : (hits (fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      ((rising p.1).vmap F) (β.flatLift.band i p.2)) K.curve (Icc 0 1)).ncard =
        (γ.range ∩ β.range).ncard := by
    refine (InjOn.ncard_image (f := fun x => β x.2.2.2.1) ?_).symm.trans (congrArg ncard ?_)
    · rintro ⟨i, j, s, t, u⟩ ⟨hs, ht', hu, e⟩ ⟨i', j', s', t', u'⟩ ⟨hs', ht'', hu', e'⟩ he
      replace e : (β t, (rising s).toFun middleHeight) = (γ u, mid.toFun middleHeight) := e
      replace e' : (β t', (rising s').toFun middleHeight) = (γ u', mid.toFun middleHeight) := e'
      obtain ⟨m, hm⟩ := β.injective_mod t t' he
      obtain ⟨k, hk⟩ := γ.injective_mod u u'
        ((congrArg Prod.fst e).symm.trans (he.trans (congrArg Prod.fst e')))
      obtain rfl := eq_of_mem_Ico_of_sub_eq_int ht' ht'' hm
      obtain rfl := eq_of_mem_Ico_of_sub_eq_int hu hu' hk
      obtain rfl := hzero s hs (congrArg Prod.snd e)
      obtain rfl := hzero s' hs' (congrArg Prod.snd e')
      obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
      rfl
    · ext x
      constructor
      · rintro ⟨⟨i, j, s, t, u⟩, ⟨-, -, -, e⟩, rfl⟩
        exact ⟨⟨u, (congrArg Prod.fst e).symm⟩, t, rfl⟩
      · rintro ⟨⟨u, hu⟩, t, rfl⟩
        refine ⟨⟨(0 : Fin 1), (0 : Fin 1), 1 / 2, Int.fract t, Int.fract u⟩, ⟨by norm_num,
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          ?_⟩, ?_⟩
        · show (β (Int.fract t), (rising (1 / 2)).toFun middleHeight) =
            (γ (Int.fract u), mid.toFun middleHeight)
          rw [hfract β, hfract γ, hu]
          refine Prod.ext rfl (Subtype.ext ?_)
          rw [hheight]
          simp only [Subinterval.toFun, mid, middleHeight, sub_self, zero_mul, Real.sin_zero]
          norm_num
        · exact hfract β t
  have h0 : (rising 0).hi ≤ mid.lo := by
    simp only [rising, mid, zero_sub, neg_mul, Real.sin_neg, one_div_mul_eq_div,
        Real.sin_pi_div_two]
    norm_num
  have h1 : mid.hi ≤ (rising 1).lo := by
    simp only [rising, mid]
    rw [show ((1 : ℝ) - 1 / 2) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have key := hf.eq_iterate_of_regular (by simp [hE]) K hΦ zero_le_one hreg
    (disjoint_pushed (.inl h0) β.flatLift γ.flatLift)
    (disjoint_pushed (.inr h1) β.flatLift γ.flatLift)
  rw [hcard, smul_iterate] at key
  replace key : aeval (mk o R A γ.flatLift) T * mk o R A β.flatLift =
      c ^ (γ.range ∩ β.range).ncard •
        (mk o R A β.flatLift * aeval (mk o R A γ.flatLift) T) := by
    rw [aeval_mul_mk h0, mk_mul_aeval h1]
    exact key
  rw [key, smul_smul, ← mul_pow, hc, one_pow, one_smul]

end SkeinAlgebra

end Canon

end
