import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Stacking of stated tangles

Two stated tangles are multiplied by putting the first above the second.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The effect on a framed point of the change of height `z ↦ a * z + b`. -/
def heightMap (a b : ℝ) (p : FramedPoint F) : FramedPoint F :=
  ⟨(p.proj.1, a * p.proj.2 + b), (p.vector.1, a * p.vector.2)⟩

lemma framedPoint_ext {p q : FramedPoint F} (h₁ : p.proj = q.proj) (h₂ : p.vector = q.vector) :
    p = q := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, w⟩ := q
  cases h₁
  cases h₂
  rfl

lemma heightMap_one_zero (p : FramedPoint F) : heightMap 1 0 p = p :=
  framedPoint_ext (Prod.ext rfl (show 1 * p.proj.2 + 0 = p.proj.2 by ring))
    (Prod.ext rfl (one_mul _))

lemma heightMap_heightMap (a b c d : ℝ) (p : FramedPoint F) :
    heightMap a b (heightMap c d p) = heightMap (a * c) (a * d + b) p :=
  framedPoint_ext
    (Prod.ext rfl (show a * (c * p.proj.2 + d) + b = a * c * p.proj.2 + (a * d + b) by ring))
    (Prod.ext rfl (show a * (c * p.vector.2) = a * c * p.vector.2 by ring))

lemma hasMFDerivAt_heightChange (a b : ℝ) (x : F × ℝ) :
    HasMFDerivAt thickeningModel thickeningModel (fun y : F × ℝ => (y.1, a * y.2 + b)) x
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (a • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
  have h : HasFDerivAt (fun z : ℝ => a * z + b) (a • ContinuousLinearMap.id ℝ ℝ) x.2 :=
    ((hasFDerivAt_id x.2).const_mul a).add_const b
  exact (hasMFDerivAt_fst x).prodMk
    (HasMFDerivAt.comp x h.hasMFDerivAt (hasMFDerivAt_snd x))

lemma contMDiff_heightChange (a b : ℝ) :
    ContMDiff thickeningModel thickeningModel ∞ (fun y : F × ℝ => (y.1, a * y.2 + b)) :=
  contMDiff_fst.prodMk (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp
    contMDiff_snd)

lemma tangentMap_heightChange (a b : ℝ) (p : FramedPoint F) :
    tangentMap thickeningModel thickeningModel (fun y : F × ℝ => (y.1, a * y.2 + b)) p =
      heightMap a b p := by
  simp only [tangentMap, (hasMFDerivAt_heightChange a b p.proj).mfderiv]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ F]

lemma contMDiffOn_heightMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {Φ : P → FramedPoint F} {s : Set P} {a b : P → ℝ}
    (hΦ : ContMDiffOn J thickeningModel.tangent ∞ Φ s) (ha : ContMDiffOn J 𝓘(ℝ) ∞ a s)
    (hb : ContMDiffOn J 𝓘(ℝ) ∞ b s) :
    ContMDiffOn J thickeningModel.tangent ∞ (fun x => heightMap (a x) (b x) (Φ x)) s := by
  have h := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓡∂ 2) (M := F) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).comp_contMDiffOn hΦ
  have h₁ := contMDiff_fst.comp_contMDiffOn h
  have h₂ := contMDiff_snd.comp_contMDiffOn h
  have hp := (Bundle.contMDiff_proj (IB := 𝓘(ℝ, ℝ))
    (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp_contMDiffOn h₂
  have hv := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn h₂
  have hz : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x => a x * (Φ x).proj.2 + b x) s := (ha.smul hp).add hb
  have hw : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x => a x * (Φ x).vector.2) s := ha.smul hv
  have hk : ContMDiffOn J 𝓘(ℝ, ℝ).tangent ∞ (fun x =>
      (⟨a x * (Φ x).proj.2 + b x, a x * (Φ x).vector.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s :=
    fun x hx => Bundle.contMDiffWithinAt_totalSpace.2
      ⟨hz x hx, by simpa [TangentBundle.trivializationAt_apply] using! hw x hx⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).comp_contMDiffOn (h₁.prodMk hk)

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma arcVelocity_heightChange {γ : ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) (a b : ℝ) :
    arcVelocity (fun u => ((γ u).1, a * (γ u).2 + b)) t =
      ((arcVelocity γ t).1, a * (arcVelocity γ t).2) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h := ((hasMFDerivAt_heightChange a b (γ t)).comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt).mfderivWithin hu
  simp only [arcVelocity]
  rw [show (fun u => ((γ u).1, a * (γ u).2 + b)) =
    (fun y : F × ℝ => (y.1, a * y.2 + b)) ∘ γ from rfl, h]
  rfl

lemma IsTangleBand.heightMap {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    IsTangleBand (fun i t => Skein.heightMap a b (loop i t))
      (fun i t => Skein.heightMap a b (arc i t)) := by
  have inj : Function.Injective (fun y : F × ℝ => (y.1, a * y.2 + b)) := by
    intro x y hxy
    simp only [Prod.mk.injEq, add_left_inj, mul_eq_mul_left_iff, ha.ne', or_false] at hxy
    exact Prod.ext hxy.1 hxy.2
  have imm : ∀ x, Function.Injective
      (mfderiv thickeningModel thickeningModel (fun y : F × ℝ => (y.1, a * y.2 + b)) x) := by
    intro x v w hvw
    rw [(hasMFDerivAt_heightChange a b x).mfderiv] at hvw
    have h' : ((fun u : EuclideanSpace ℝ (Fin 2) × ℝ => (u.1, a * u.2)) v) =
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ => (u.1, a * u.2)) w := hvw
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, ha.ne', or_false] at h'
    exact Prod.ext h'.1 h'.2
  have mem : ∀ z ∈ Ioo (0 : ℝ) 1, a * z + b ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨by nlinarith [mul_pos ha hz.1], by nlinarith [mul_pos ha (sub_pos.2 hz.2)]⟩
  have vel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (Skein.heightMap a b (arc i u)).proj) t =
        ((arcVelocity (fun u => (arc i u).proj) t).1,
          a * (arcVelocity (fun u => (arc i u).proj) t).2) := fun i t ht =>
    arcVelocity_heightChange ht (((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (h.smooth i) t
        ht).mdifferentiableWithinAt (by simp)) a b
  have tmem : ∀ b' : Bool, endTime b' ∈ Icc (0 : ℝ) 1 := by
    intro b'
    cases b' <;> simp [endTime]
  refine ⟨?_, fun i => contMDiffOn_heightMap (h.smooth i) contMDiffOn_const contMDiffOn_const,
    fun i j s hs t ht e => h.injective i j s hs t ht (inj e),
    fun i j s t ht e => h.disjoint i j s t ht (inj e),
    fun i t => mem _ (h.loop_height i t), fun i t ht => mem _ (h.arc_height i t ht),
    h.loop_interior, h.arc_interior, h.end_boundary, fun i b' => ?_, fun i t ht => ?_,
    fun i b' => ?_, fun p q hpq he e => h.heights_ne p q hpq he ?_⟩
  · simpa only [tangentMap_heightChange] using h.loops.map (contMDiff_heightChange a b) inj imm
  · rw [vel i _ (tmem b')]
    exact h.transverse i b'
  · let L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (a • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).toLinearMap
    have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.2 fun v w hvw => by
      have h' : (v.1, a * v.2) = (w.1, a * w.2) := hvw
      simp only [Prod.mk.injEq, mul_eq_mul_left_iff, ha.ne', or_false] at h'
      exact Prod.ext h'.1 h'.2
    have hli := (h.independent i t ht).map' L hL
    rw [vel i t ht]
    have e : ![((arcVelocity (fun u => (arc i u).proj) t).1,
        a * (arcVelocity (fun u => (arc i u).proj) t).2),
        (Skein.heightMap a b (arc i t)).vector] =
        ⇑L ∘ ![arcVelocity (fun u => (arc i u).proj) t, (arc i t).vector] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact hli
  · obtain ⟨c, hc, e⟩ := h.vertical i b'
    refine ⟨a * c, mul_pos ha hc, ?_⟩
    show ((arc i (endTime b')).vector.1, a * (arc i (endTime b')).vector.2) = _
    rw [e]
  · exact mul_left_cancel₀ ha.ne' (add_right_cancel (e : a * _ + b = a * _ + b))

lemma IsTangleBand.append {n m n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {loop' : Fin n' → ℝ → FramedPoint F}
    {arc' : Fin m' → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (h' : IsTangleBand loop' arc') (c : ℝ) (hl : ∀ i t, c < (loop i t).height)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c < (arc i t).height)
    (hl' : ∀ i t, (loop' i t).height < c)
    (ha' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).height < c) :
    IsTangleBand (Fin.append loop loop') (Fin.append arc arc') := by
  have ne : ∀ {x y : FramedPoint F}, c < x.height → y.height < c → x.height ≠ y.height :=
    fun hx hy => ne_of_gt (hy.trans hx)
  have tmem : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp [endTime]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((⟨n, loop, h.loops⟩ : FramedLink thickeningModel (F × ℝ)).union ⟨n', loop', h'.loops⟩
      (Set.disjoint_left.2 fun x hx hx' => ?_)).isFramedLinkBand
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, e⟩ := FramedLink.mem_image.1 hx'
    exact ne (hl i t) (hl' j u) (congrArg Prod.snd e).symm
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.smooth i, h'.smooth i]
  · intro i j s hs t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, rfl⟩ := h.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
    · exact absurd (congrArg Prod.snd e) (ne (ha _ s hs) (ha' _ t ht))
    · exact absurd (congrArg Prod.snd e).symm (ne (ha _ t ht) (ha' _ s hs))
    · obtain ⟨rfl, rfl⟩ := h'.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
  · intro i j s t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · exact h.disjoint _ _ s t ht e
    · exact ne (hl _ s) (ha' _ t ht) (congrArg Prod.snd e)
    · exact ne (ha _ t ht) (hl' _ s) (congrArg Prod.snd e).symm
    · exact h'.disjoint _ _ s t ht e
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.loop_height i, h'.loop_height i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.arc_height i, h'.arc_height i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.loop_interior i, h'.loop_interior i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.arc_interior i, h'.arc_interior i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.end_boundary i, h'.end_boundary i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.transverse i, h'.transverse i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.independent i, h'.independent i]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.vertical i, h'.vertical i]
  · rintro ⟨i, b⟩ ⟨j, b'⟩ hpq he
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at he ⊢
    · exact h.heights_ne (_, b) (_, b') (fun e => hpq (by cases e; rfl)) he
    · exact ne (ha _ _ (tmem b)) (ha' _ _ (tmem b'))
    · exact (ne (ha _ _ (tmem b')) (ha' _ _ (tmem b))).symm
    · exact h'.heights_ne (_, b) (_, b') (fun e => hpq (by cases e; rfl)) he

namespace StatedTangle

/-- The product of stated tangles: the first is squeezed into the heights above `1/2` and the
second into those below, and then their union is taken.

-/
@[reducible] def stack (α β : StatedTangle F) : StatedTangle F where
  numLoops := α.numLoops + β.numLoops
  numArcs := α.numArcs + β.numArcs
  loop := Fin.append (fun i t => heightMap (1/2) (1/2) (α.loop i t))
    (fun i t => heightMap (1/2) 0 (β.loop i t))
  arc := Fin.append (fun i t => heightMap (1/2) (1/2) (α.arc i t))
    (fun i t => heightMap (1/2) 0 (β.arc i t))
  isTangleBand := by
    refine IsTangleBand.append (α.isTangleBand.heightMap one_half_pos (by norm_num) (by norm_num))
      (β.isTangleBand.heightMap one_half_pos le_rfl (by norm_num)) (1/2)
      (fun i t => ?_) (fun i t ht => ?_) (fun i t => ?_) (fun i t ht => ?_) <;>
      simp only [FramedPoint.height, heightMap]
    · have : 0 < (α.loop i t).proj.2 := (α.isTangleBand.loop_height i t).1
      linarith
    · have : 0 < (α.arc i t).proj.2 := (α.isTangleBand.arc_height i t ht).1
      linarith
    · have : (β.loop i t).proj.2 < 1 := (β.isTangleBand.loop_height i t).2
      linarith
    · have : (β.arc i t).proj.2 < 1 := (β.isTangleBand.arc_height i t ht).2
      linarith
  state p := Fin.append (fun i b => α.state (i, b)) (fun i b => β.state (i, b)) p.1 p.2

end StatedTangle

end Canon.Skein
