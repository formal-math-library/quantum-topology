import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.OrientedBoundary
import Canon.Published2.LevelSurface.Outward
import Canon.Published3.Manifold.OrientedLevelSet

/-!
# Tests for oriented level sets

* A manifold embedded onto a regular level set has exactly one orientation with which it is the
  oriented level set.
* When `f ≤ c` on a manifold `W` with boundary `f⁻¹(c)`, the oriented level set is the oriented
  boundary of `W`, outward normal first.  A level set in the interior has the orientation of the
  boundary of the part of the manifold where `f ≤ c`.
* At each of its points it is oriented by the outward normal (`Published2.LevelSurface.IsOutward`).
* With `-f` and `-c` in place of `f` and `c` the level set has the opposite orientation.
* The unit sphere with its standard orientation is the oriented level set of `‖x‖²` at `1`; with the
  reversed orientation it is not.
* Not level sets are: the origin for `‖x‖²`, whose value `0` is critical; one of the two points of
  the line with `‖x‖² = 1`; two points mapped to the same point.
-/

namespace Published3

open scoped Manifold ContDiff
open Module Function Set

section Linear

/-- A basis of a hyperplane, mapped by `ι` to the kernel of `φ`, after a vector `ν` that `φ` does
not kill. -/
private theorem exists_basis_cons {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {ι : V →ₗ[ℝ] V'} (hι : Injective ι) {φ : V' →ₗ[ℝ] ℝ}
    (hφ : ∀ v, φ (ι v) = 0) {ν : V'} (hν : φ ν ≠ 0) (h : finrank ℝ V + 1 = finrank ℝ V')
    (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    ∃ c : Basis (Fin (finrank ℝ V')) ℝ V', c (Fin.cast h 0) = ν ∧
      ∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = ι (b i) := by
  let v : Fin (finrank ℝ V + 1) → V' := Fin.cons ν fun i => ι (b i)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hι),
      fun hmem => hν ?_⟩
    have hle : Submodule.span ℝ (range fun i => ι (b i)) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hφ (b i)
    exact hle hmem
  have : Nonempty (Fin (finrank ℝ V')) := ⟨Fin.cast h 0⟩
  let c : Basis (Fin (finrank ℝ V')) ℝ V' := basisOfLinearIndependentOfCardEqFinrank
    (hli.comp (Fin.cast h.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
  have hc : ∀ k, c k = v (Fin.cast h.symm k) := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  exact ⟨c, by rw [hc]; rfl, fun i => by rw [hc]; rfl⟩

/-- The usual orientation of the line. -/
private noncomputable def line : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

/-- A vector last and the same vector first give orientations that differ by a sign, which depends
on the dimension alone. -/
private theorem exists_sign {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (h : finrank ℝ V + 1 = finrank ℝ V') :
    ∃ p : Prop, ∀ (R : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
      (o : _root_.Orientation ℝ V' (Fin (finrank ℝ V'))) (ι : V →L[ℝ] V')
      (b : Basis (Fin (finrank ℝ V)) ℝ V) (c : Basis (Fin (finrank ℝ V')) ℝ V'),
      (∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = ι (b i)) →
        Manifold.CarriesOrientation (E := V × ℝ) (_root_.Orientation.prod R line.orientation) o
          (Manifold.normalExtension ι (c (Fin.cast h 0))) →
        (b.orientation = R ↔ (p ↔ c.orientation = o)) := by
  let P : Equiv.Perm (Fin (finrank ℝ V')) :=
    (finCongr h).symm.trans ((finRotate (finrank ℝ V + 1)).trans (finCongr h))
  refine ⟨Equiv.Perm.sign P = 1, fun R o ι b c hc hL => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hL
  let B : Basis (Fin (finrank ℝ (V × ℝ))) ℝ (V × ℝ) :=
    (b.prod line).reindex (_root_.Orientation.finSumFinrankEquiv ℝ V ℝ)
  let B' : Basis (Fin (finrank ℝ V')) ℝ V' := (B.map A).reindex (finCongr A.finrank_eq)
  have hB' : (B' : Fin (finrank ℝ V') → V') = c ∘ P := by
    funext k
    obtain ⟨s, rfl⟩ := ((_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans
      (finCongr A.finrank_eq)).surjective k
    rw [comp_apply, Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, hA]
    rcases s with i | i
    · have hP : P (((_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans (finCongr A.finrank_eq))
          (Sum.inl i)) = Fin.cast h i.succ := by
        have hi : (finCongr h).symm (((_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans
            (finCongr A.finrank_eq)) (Sum.inl i)) = i.castSucc := Fin.ext (by
          simp [_root_.Orientation.finSumFinrankEquiv])
        simp only [P, Equiv.trans_apply] at hi ⊢
        rw [hi, finRotate_apply, Fin.coeSucc_eq_succ]
        rfl
      rw [hP, hc]
      simp
    · have hi0 : i = Fin.cast (finrank_self ℝ).symm 0 := Fin.ext (by
        have := i.isLt.trans_eq (finrank_self ℝ)
        simp only [Fin.val_cast, Fin.val_zero]
        omega)
      have hP : P (((_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans (finCongr A.finrank_eq))
          (Sum.inr i)) = Fin.cast h 0 := by
        have hi : (finCongr h).symm (((_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans
            (finCongr A.finrank_eq)) (Sum.inr i)) = Fin.last _ := Fin.ext (by
          simp [_root_.Orientation.finSumFinrankEquiv, hi0])
        simp only [P, Equiv.trans_apply] at hi ⊢
        rw [hi, finRotate_last]
        rfl
      rw [hP]
      simp [line]
  have hB : B'.orientation = _root_.Orientation.congr A
      (_root_.Orientation.prod b.orientation line.orientation) := by
    rw [_root_.Orientation.prod_basis_orientation, _root_.Orientation.congr_basis_orientation]
  have hdet : c.orientation = B'.orientation ↔ Equiv.Perm.sign P = 1 := by
    rw [Basis.orientation_eq_iff_det_pos, hB', AlternatingMap.map_perm, Basis.det_self]
    rcases Int.units_eq_one_or (Equiv.Perm.sign P) with hs | hs <;> simp [hs]
  have ho : o = _root_.Orientation.congr A (_root_.Orientation.prod R line.orientation) :=
    hAo.symm
  by_cases hR : b.orientation = R
  · rw [← hR, ← hB] at ho
    exact iff_of_true hR (by rw [ho, hdet])
  · have hR' : R = -b.orientation := (b.orientation_ne_iff_eq_neg R).1 (Ne.symm hR)
    rw [hR', _root_.Orientation.prod_neg_left, _root_.Orientation.congr_neg, ← hB] at ho
    refine iff_of_false hR fun hp => ?_
    rw [ho, ← hdet] at hp
    rcases B'.orientation_eq_or_eq_neg c.orientation with h1 | h1
    · exact Module.Ray.ne_neg_self _ (h1.symm.trans (hp.1 h1))
    · exact Module.Ray.ne_neg_self _ ((hp.2 h1).symm.trans h1)

end Linear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  {j : N → W} {f : W → ℝ} {c : ℝ}

/-- At a point of a regular level some vector increases the function. -/
private theorem exists_mvfderiv_pos (hc : Manifold.IsRegularValueOn J 𝓘(ℝ, ℝ) f c univ) {p : W}
    (hp : f p = c) : ∃ ν : TangentSpace J p, 0 < mvfderiv J f p ν := by
  obtain ⟨-, hs⟩ := hc p trivial hp
  obtain ⟨ν, hν⟩ := hs ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)).symm 1)
  refine ⟨ν, ?_⟩
  rw [mvfderiv, ContinuousLinearMap.comp_apply, hν]
  simp

variable [IsManifold I ∞ N] [IsManifold J ∞ W] {oN oN' : Manifold.Orientation I N}
  {oW : Manifold.Orientation J W}

/-- Property. The function is stationary along the tangent vectors of its level set. -/
theorem IsOrientedLevelSet.mvfderiv_mfderiv_eq_zero (h : IsOrientedLevelSet oN j oW f c) (x : N)
    (v : TangentSpace I x) : mvfderiv J f (j x) (mfderiv I J j x v) = 0 := by
  have hc : f ∘ j = fun _ => c := funext fun x => by
    have hx : j x ∈ f ⁻¹' {c} := h.range_eq ▸ mem_range_self x
    exact hx
  have h := mvfderiv_comp x ((h.contMDiff_fun (j x)).mdifferentiableAt (by simp))
    ((h.contMDiff x).mdifferentiableAt (by simp))
  rw [hc, mvfderiv_const] at h
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) h).symm

/-- Property. At each of its points an oriented level set is oriented by the outward normal. -/
theorem IsOrientedLevelSet.isOutward (h : IsOrientedLevelSet oN j oW f c) (x : N) :
    Published2.LevelSurface.IsOutward oN oW j f x := by
  refine ⟨h.injective_mfderiv x, fun h0 => ?_, h.finrank_eq, h.orientation_iff x⟩
  obtain ⟨ν, hν⟩ := exists_mvfderiv_pos h.isRegularValueOn
    (h.range_eq ▸ mem_range_self x : j x ∈ f ⁻¹' {c})
  rw [h0] at hν
  exact lt_irrefl _ hν

/-- Property. The level sets `f = c` and `-f = -c` are the same with opposite orientations. -/
theorem IsOrientedLevelSet.neg (h : IsOrientedLevelSet oN j oW f c) :
    IsOrientedLevelSet (-oN) j oW (-f) (-c) := by
  refine ⟨h.contMDiff_fun.neg, fun x _ hx => ⟨(h.contMDiff_fun.neg x).mdifferentiableAt (by simp),
    fun r => ?_⟩, h.contMDiff, h.isEmbedding, h.injective_mfderiv, h.range_eq.trans ?_,
    h.finrank_eq, fun y b a ha hb => ?_⟩
  · obtain ⟨v, hv⟩ := (h.isRegularValueOn x trivial (neg_injective hx)).2 (-r)
    refine ⟨v, ?_⟩
    rw [mfderiv_neg]
    exact (congrArg Neg.neg hv).trans (neg_neg _)
  · ext x
    simp
  · rw [mvfderiv_neg] at ha
    have hd := h.finrank_eq
    have h0 : ∀ i : Fin (finrank ℝ E), Fin.cast hd i.succ ≠ Fin.cast hd 0 := fun i h0 =>
      Fin.succ_ne_zero i (Fin.cast_injective hd h0)
    have h1 := h.orientation_iff y b (a.unitsSMul (update 1 (Fin.cast hd 0) (-1))) (by
      rw [Basis.unitsSMul_apply, update_self, Units.smul_def, map_smul]
      simpa using ha) fun i => by
        rw [Basis.unitsSMul_apply, update_of_ne (h0 i), Pi.one_apply, one_smul, hb]
    rw [Basis.orientation_neg_single] at h1
    change b.orientation = -oN.toFun y ↔ _
    rcases b.orientation_eq_or_eq_neg (oN.toFun y) with h2 | h2 <;>
      rcases a.orientation_eq_or_eq_neg (oW.toFun (j y)) with h3 | h3 <;>
        rw [h2, h3] at h1 ⊢ <;>
          simp_all [Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self _).symm,
            _root_.Orientation.neg_neg_eq]

/-- At every point the basis in the definition exists. -/
theorem IsOrientedLevelSet.exists_basis [FiniteDimensional ℝ E]
    (h : IsOrientedLevelSet oN j oW f c) (x : N) :
    ∃ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (b' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
      0 < mvfderiv J f (j x) (b' (Fin.cast h.finrank_eq 0)) ∧
        ∀ i : Fin (finrank ℝ E), b' (Fin.cast h.finrank_eq i.succ) = mfderiv I J j x (b i) := by
  have hx : j x ∈ f ⁻¹' {c} := h.range_eq ▸ mem_range_self x
  obtain ⟨ν, hν⟩ := exists_mvfderiv_pos h.isRegularValueOn hx
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  obtain ⟨b', h0, hi⟩ := exists_basis_cons (V := TangentSpace I x) (V' := TangentSpace J (j x))
    (ι := (mfderiv I J j x).toLinearMap) (h.injective_mfderiv x)
    (φ := (mvfderiv J f (j x)).toLinearMap)
    (h.mvfderiv_mfderiv_eq_zero x) (ne_of_gt hν) h.finrank_eq b
  exact ⟨b, b', lt_of_lt_of_eq hν (congrArg (mvfderiv J f (j x)) h0).symm, hi⟩

/-- Two orientations are equal when at each point they agree on one basis. -/
private theorem orientation_ext
    (h : ∀ x, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.orientation = oN.toFun x ↔ b.orientation = oN'.toFun x) : oN = oN' := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨b, hb⟩ := h x
  by_cases hb' : b.orientation = oN.toFun x
  · exact hb'.symm.trans (hb.1 hb')
  · exact ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb')).trans
      ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm fun h' => hb' (hb.2 h'))).symm

/-- Property. The orientation of an oriented level set is determined. -/
theorem IsOrientedLevelSet.unique [FiniteDimensional ℝ E] (h : IsOrientedLevelSet oN j oW f c)
    (h' : IsOrientedLevelSet oN' j oW f c) : oN = oN' := by
  refine orientation_ext fun x => ?_
  obtain ⟨b, b', h0, hi⟩ := h.exists_basis x
  exact ⟨b, (h.orientation_iff x b b' h0 hi).trans (h'.orientation_iff x b b' h0 hi).symm⟩

/-- Property. A manifold embedded with image a regular level set has exactly one orientation with
which it is the oriented level set. -/
theorem existsUnique_isOrientedLevelSet [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (oW : Manifold.Orientation J W) (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hc : Manifold.IsRegularValueOn J 𝓘(ℝ, ℝ) f c univ) (hj : ContMDiff I J ∞ j)
    (hemb : Topology.IsEmbedding j) (hinj : ∀ x, Injective (mfderiv I J j x))
    (hr : range j = f ⁻¹' {c}) (hdim : finrank ℝ E + 1 = finrank ℝ E') :
    ∃! oN : Manifold.Orientation I N, IsOrientedLevelSet oN j oW f c := by
  have hr' : ∀ x, f (j x) = c := fun x => by
    have hx : j x ∈ f ⁻¹' {c} := hr ▸ mem_range_self x
    exact hx
  have hd : ∀ p, mvfderiv J (fun p => f p - c) p = mvfderiv J f p := fun p => by
    rw [mvfderiv_fun_sub ((hf p).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  obtain ⟨R, hR⟩ := oW.exists_coorientation (ι := j) (F := fun p => f p - c) line.orientation
    (hj.of_le (by simp)) ((hf.sub contMDiff_const).of_le (by simp)) (fun x => by simp [hr']) hinj
    (fun x => by
      obtain ⟨ν, hν⟩ := exists_mvfderiv_pos hc (hr' x)
      rw [hd]
      exact fun h0 => hν.ne' (by rw [h0]; rfl)) hdim
  obtain ⟨p, hp⟩ := exists_sign (V := E) (V' := E') hdim
  have key : ∀ (x : N) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (b' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
      0 < mvfderiv J f (j x) (b' (Fin.cast hdim 0)) →
        (∀ i : Fin (finrank ℝ E), b' (Fin.cast hdim i.succ) = mfderiv I J j x (b i)) →
          (b.orientation = R.toFun x ↔ (p ↔ b'.orientation = oW.toFun (j x))) :=
    fun x b b' h0 hi => hp (R.toFun x) (oW.toFun (j x)) (mfderiv I J j x) b b' hi
      (hR x _ (by rw [hd]; exact h0))
  suffices ∃ oN : Manifold.Orientation I N, IsOrientedLevelSet oN j oW f c from
    this.elim fun oN h => ⟨oN, h, fun oN' h' => h'.unique h⟩
  by_cases hp' : p
  · exact ⟨R, hf, hc, hj, hemb, hinj, hr, hdim, fun x b b' h0 hi =>
      (key x b b' h0 hi).trans (by simp [hp'])⟩
  · refine ⟨-R, hf, hc, hj, hemb, hinj, hr, hdim, fun x b b' h0 hi => ?_⟩
    have h1 := key x b b' h0 hi
    have h2 : b.orientation = (-R).toFun x ↔ ¬ b.orientation = R.toFun x := by
      rw [Manifold.Orientation.neg_toFun]
      exact ⟨fun h h' => Module.Ray.ne_neg_self _ (h'.symm.trans h), fun h => by
        rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm h)]
        exact (neg_neg b.orientation).symm⟩
    rw [h2, h1]
    simp [hp']

/-- Property. When `f ≤ c` on a manifold `W` with boundary `f⁻¹(c)`, the oriented level set is the
oriented boundary of `W`, outward normal first. -/
theorem IsOrientedLevelSet.isBoundary (h : IsOrientedLevelSet oN j oW f c) (hle : ∀ w, f w ≤ c)
    (hb : J.boundary W = f ⁻¹' {c}) : oN.IsBoundary j oW := by
  refine ⟨h.contMDiff.of_le (by simp), h.isEmbedding, h.range_eq.trans hb.symm, h.injective_mfderiv,
    h.finrank_eq, fun x b b' hout hi => h.orientation_iff x b b' ?_ hi⟩
  have hx : f (j x) = c := by
    have hx : j x ∈ f ⁻¹' {c} := h.range_eq ▸ mem_range_self x
    exact hx
  set v : E' := b' (Fin.cast h.finrank_eq 0) with hv
  let L : E' →L[ℝ] ℝ := mvfderiv J f (j x)
  obtain ⟨-, ε, hε, hin⟩ := hout
  have hmax : IsLocalMaxOn (f ∘ (extChartAt J (j x)).symm) (range J) (extChartAt J (j x) (j x)) :=
    Filter.Eventually.of_forall fun y => by simp [hx, hle]
  have hd : HasFDerivWithinAt (f ∘ (extChartAt J (j x)).symm) L (range J)
      (extChartAt J (j x) (j x)) :=
    ((h.contMDiff_fun (j x)).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hcone : -((ε / 2) • v) ∈ posTangentConeAt (range J) (extChartAt J (j x) (j x)) := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rintro y ⟨a, b, ha, hb', hab, rfl⟩
    have hy : a • extChartAt J (j x) (j x) + b • (extChartAt J (j x) (j x) + -((ε / 2) • v)) =
        extChartAt J (j x) (j x) - (b * (ε / 2)) • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_neg, smul_smul, sub_eq_add_neg]
    rw [hy]
    rcases hb'.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_smul, sub_zero]
      exact extChartAt_target_subset_range _ (mem_extChartAt_target _)
    · exact interior_subset (hin _ (by positivity) (by nlinarith))
  have h1 : 0 ≤ L v := by
    have h2 := hmax.hasFDerivWithinAt_nonpos hd hcone
    rw [map_neg, map_smul, smul_eq_mul] at h2
    nlinarith
  refine lt_of_le_of_ne h1 fun h0 => ?_
  obtain ⟨ν, hν⟩ := exists_mvfderiv_pos h.isRegularValueOn hx
  have hk : ∀ k, mvfderiv J f (j x) (b' k) = 0 := fun k => by
    obtain ⟨k, rfl⟩ := (finCongr h.finrank_eq).surjective k
    refine Fin.cases h0.symm (fun i => ?_) k
    exact (congrArg (mvfderiv J f (j x)) (hi i)).trans
      (h.mvfderiv_mfderiv_eq_zero x (b i))
  have hL : (mvfderiv J f (j x)).toLinearMap = 0 := b'.ext hk
  exact hν.ne' (DFunLike.congr_fun hL ν)

/-- Property. Every point of the level set is the image of exactly one point. -/
theorem IsOrientedLevelSet.existsUnique_eq
    (h : IsOrientedLevelSet oN j oW f c) {w : W} (hw : f w = c) : ∃! x, j x = w := by
  obtain ⟨x, hx⟩ : w ∈ range j := h.range_eq ▸ hw
  exact ⟨x, hx, fun y hy => h.isEmbedding.injective (hy.trans hx.symm)⟩

end General

section Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X : Type*} [TopologicalSpace X] [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X]
  {oY oY' : Manifold.Orientation 𝓘(ℝ, E) Y} {oX : Manifold.Orientation 𝓘(ℝ, E') X}
  {f : X → ℝ} {c : ℝ}

/-- A function with its largest value at a boundary point does not decrease in an outward
direction. -/
private theorem mvfderiv_nonneg_of_isOutwardPointing {m : ℕ} [NeZero m] {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W] {g : W → ℝ} {p : W}
    (hg : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, ℝ) g p) (hle : ∀ w, g w ≤ g p)
    {ν : EuclideanSpace ℝ (Fin m)} (hν : Manifold.IsOutwardPointing (𝓡∂ m) p ν) :
    0 ≤ mvfderiv (𝓡∂ m) g p ν := by
  obtain ⟨hp, hν0⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg p ν).1 hν
  have h1 := ((mdifferentiableAt_iff _ _).1 hg).2.hasFDerivWithinAt
  have h2 : IsLocalMaxOn (writtenInExtChartAt (𝓡∂ m) 𝓘(ℝ, ℝ) p g) (Set.range (𝓡∂ m))
      (extChartAt (𝓡∂ m) p p) := Filter.Eventually.of_forall fun z => by
    change g ((extChartAt (𝓡∂ m) p).symm z) ≤
      g ((extChartAt (𝓡∂ m) p).symm (extChartAt (𝓡∂ m) p p))
    rw [extChartAt_to_inv]
    exact hle _
  have h3 : -ν ∈ posTangentConeAt (Set.range (𝓡∂ m)) (extChartAt (𝓡∂ m) p p) := by
    have hx : 0 ≤ extChartAt (𝓡∂ m) p p 0 := by
      have h : extChartAt (𝓡∂ m) p p ∈ Set.range (𝓡∂ m) := Set.mem_range_self _
      rwa [range_modelWithCornersEuclideanHalfSpace] at h
    refine mem_posTangentConeAt_of_segment_subset ((𝓡∂ m).convex_range.segment_subset
      (Set.mem_range_self _) ?_)
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ extChartAt (𝓡∂ m) p p 0 + -ν 0
    exact add_nonneg hx (neg_nonneg.2 hν0.le)
  have h4 := h2.hasFDerivWithinAt_nonpos h1 h3
  rw [map_neg, neg_nonpos] at h4
  refine h4.trans_eq ?_
  change _ = (mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) g p) ν
  rw [hg.mfderiv]
  rfl

/-- Property. The level set `f = c` has the orientation of the boundary of the part of the manifold
where `f ≤ c`. -/
theorem IsOrientedLevelSet.eq_of_isBoundary [FiniteDimensional ℝ E] {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]
    {oW : Manifold.Orientation (𝓡∂ m) W} {i : Y → W} {k : W → X}
    (h : IsOrientedLevelSet oY (k ∘ i) oX f c) (hi : oY'.IsBoundary i oW)
    (hk : ContMDiff (𝓡∂ m) 𝓘(ℝ, E') 1 k) (hk' : oW.Preserves oX k) (hle : ∀ w, f (k w) ≤ c) :
    oY = oY' := by
  have hker := h.mvfderiv_mfderiv_eq_zero
  obtain ⟨hf, hreg, -, -, -, hr, hd, hor⟩ := h
  obtain ⟨hi1, -, hirange, hinj, hdi, hori⟩ := hi
  refine orientation_ext fun y => ⟨Module.finBasis ℝ E, ?_⟩
  have hbd : (𝓡∂ m).IsBoundaryPoint (i y) := by
    have hy : i y ∈ (𝓡∂ m).boundary W := hirange ▸ Set.mem_range_self y
    exact hy
  have hfc : f (k (i y)) = c := (hr ▸ Set.mem_range_self y : (k ∘ i) y ∈ f ⁻¹' {c})
  obtain ⟨a', ha0, ha⟩ := Manifold.exists_basis_isOutwardPointing
    ((hi1 y).mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hbd (hinj y) hdi
    (Module.finBasis ℝ E)
  obtain ⟨A, hA, hA'⟩ := hk' (i y)
  have hk1 : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, E') k (i y) := (hk _).mdifferentiableAt one_ne_zero
  have hf1 : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ) f (k (i y)) := (hf _).mdifferentiableAt (by simp)
  have hcomp : ∀ v, mvfderiv 𝓘(ℝ, E') f (k (i y)) (A v) = mvfderiv (𝓡∂ m) (f ∘ k) (i y) v :=
    fun v => by
      rw [hA]
      exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) _)
        (DFunLike.congr_fun (mfderiv_comp (i y) hf1 hk1) v)).symm
  have hsucc : ∀ l : Fin (finrank ℝ E), A (a' (Fin.cast hdi l.succ)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (k ∘ i) y (Module.finBasis ℝ E l) := fun l => by
    rw [ha, hA]
    exact (DFunLike.congr_fun (mfderiv_comp y hk1 ((hi1 y).mdifferentiableAt one_ne_zero)) _).symm
  have hpos : 0 < mvfderiv 𝓘(ℝ, E') f (k (i y)) (A (a' (Fin.cast hdi 0))) := by
    refine lt_of_le_of_ne' ?_ fun h0 => ?_
    · rw [hcomp]
      exact mvfderiv_nonneg_of_isOutwardPointing (hf1.comp (i y) hk1)
        (fun w => (hle w).trans_eq hfc.symm) ha0
    · have hL : (mvfderiv 𝓘(ℝ, E') f (k (i y))).toLinearMap ∘ₗ A.toLinearMap = 0 := by
        refine a'.ext fun l => ?_
        rcases eq_or_ne (Fin.cast hdi.symm l) 0 with hl | hl
        · obtain rfl : l = Fin.cast hdi 0 := by simpa using congrArg (Fin.cast hdi) hl
          exact h0
        · obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 hl
          obtain rfl : l = Fin.cast hdi l'.succ := by simpa using congrArg (Fin.cast hdi) hl'.symm
          exact (congrArg _ (hsucc l')).trans (hker y _)
      obtain ⟨v, hv⟩ := (hreg _ trivial hfc).2 ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (f (k (i y))))
      refine one_ne_zero (α := ℝ) (hv.symm.trans ?_)
      exact (congrArg _ (A.apply_symm_apply v).symm).trans (DFunLike.congr_fun hL (A.symm v))
  let a : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace 𝓘(ℝ, E') (k (i y))) :=
    (a'.map A).reindex (finCongr A.finrank_eq)
  have hae : a.orientation = oX.toFun (k (i y)) ↔ a'.orientation = oW.toFun (i y) := by
    rw [← hA', Basis.orientation_reindex, Basis.orientation_map]
    exact (Orientation.reindex ℝ _ _).injective.eq_iff.trans
      (Orientation.map _ A).injective.eq_iff
  have haA : ∀ l, a (Fin.cast hd l) = A (a' (Fin.cast hdi l)) := fun l =>
    (Basis.reindex_apply _ _ _).trans ((Basis.map_apply _ _ _).trans (congrArg A (congrArg a' rfl)))
  exact ((hor y (Module.finBasis ℝ E) a (by rw [haA]; exact hpos) fun l =>
    (haA l.succ).trans (hsucc l)).trans hae).trans (hori y (Module.finBasis ℝ E) a' ha0 ha).symm

end Part

section Sphere

/-- Euclidean space. -/
private abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The differential of `‖x‖²` at `x` is `2⟪x, ·⟫`. -/
private theorem mvfderiv_norm_sq {n : ℕ} (x v : Euc n) :
    (mvfderiv (𝓡 n) (fun x : Euc n => ‖x‖ ^ 2) x : Euc n →L[ℝ] ℝ) v = 2 * inner ℝ x v := by
  let L : Euc n →L[ℝ] ℝ := 2 • innerSL ℝ x
  have h : mvfderiv (𝓡 n) (fun x : Euc n => ‖x‖ ^ 2) x = L :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasMFDerivAt.mfderiv
  refine (congrArg (fun L : Euc n →L[ℝ] ℝ => L v) h).trans ?_
  simp [L]

/-- A basis of Euclidean space is positive when the determinant of its vectors is. -/
private theorem orientation_eq_euclidean_iff {n : ℕ}
    (b : Basis (Fin (finrank ℝ (Euc n))) ℝ (Euc n)) (x : Euc n) :
    b.orientation = (Manifold.Orientation.euclidean n).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        fun k => b (finCongr finrank_euclideanSpace_fin.symm k) := by
  have he : (Manifold.Orientation.euclidean n).toFun x =
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    rw [Basis.orientation_reindex]
    rfl
  rw [he, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  rfl

/-- The determinant of `ν, w₁, …, wₙ` is that of `x, w₁, …, wₙ` times `⟪x, ν⟫`, when `x` is a unit
vector and every vector orthogonal to it is a combination of the `wᵢ`. -/
private theorem det_cons_eq {n : ℕ} {x : Euc (n + 1)} (hx : ‖x‖ = 1) {w : Fin n → Euc (n + 1)}
    (hw : ∀ u, inner ℝ x u = 0 → u ∈ Submodule.span ℝ (range w)) (ν : Euc (n + 1)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons ν w) =
      inner ℝ x ν * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons x w) := by
  have h1 : inner ℝ x (ν - inner ℝ x ν • x) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have h2 : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (ν - inner ℝ x ν • x) w) = 0 :=
    AlternatingMap.map_linearDependent _ _ fun h => (linearIndependent_finCons.1 h).2 (hw _ h1)
  have h3 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det.toMultilinearMap.cons_add w
    (ν - inner ℝ x ν • x) (inner ℝ x ν • x)
  rw [sub_add_cancel] at h3
  refine h3.trans ?_
  rw [MultilinearMap.cons_smul]
  exact (congrArg (· + _) h2).trans (zero_add _)

/-- Example. The unit sphere with its standard orientation is the oriented level set of `‖x‖²` at
`1`. -/
theorem isOrientedLevelSet_sphere (n : ℕ) :
    IsOrientedLevelSet (J := 𝓡 (n + 1)) (Manifold.sphereOrientation n) Subtype.val
      (Manifold.Orientation.euclidean (n + 1)) (fun x => ‖x‖ ^ 2) 1 := by
  have : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨(contDiff_norm_sq ℝ).contMDiff, fun x _ hx => ⟨((contDiff_norm_sq ℝ (n := 1)).contMDiff
    x).mdifferentiableAt one_ne_zero, fun a => ?_⟩, contMDiff_coe_sphere,
    Topology.IsEmbedding.subtypeVal, injective_mvfderiv_subtypeVal_sphere, ?_, by simp,
    fun x b b' h0 hi => ?_⟩
  · let t : ℝ := a
    refine ⟨(t / 2) • x, (mvfderiv_norm_sq x _).trans ?_⟩
    have hx' : ‖x‖ ^ 2 = 1 := hx
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hx', mul_one]
    exact mul_div_cancel₀ t two_ne_zero
  · ext x
    simp only [Subtype.range_coe_subtype, mem_sphere_iff_norm, sub_zero, mem_ofPred_eq,
      mem_preimage, mem_singleton_iff]
    exact ⟨fun h => by rw [h, one_pow], fun h => by nlinarith [norm_nonneg x]⟩
  · have hx : ‖(x : Euc (n + 1))‖ = 1 := by simp
    let w : Fin n → Euc (n + 1) := fun k =>
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : Euc (n + 1)) 1 → Euc (n + 1)) x
        (b (finCongr finrank_euclideanSpace_fin.symm k))
    have hw : ∀ u, inner ℝ (x : Euc (n + 1)) u = 0 → u ∈ Submodule.span ℝ (range w) := by
      intro u hu
      have hu' : u ∈ (ℝ ∙ (x : Euc (n + 1)))ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
      rw [← range_mvfderiv_subtypeVal (n := n)] at hu'
      obtain ⟨t, rfl⟩ := hu'
      rw [← b.sum_repr t, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨(finCongr finrank_euclideanSpace_fin.symm).symm i, by simp [w]⟩)
    have hd : finrank ℝ (Euc n) + 1 = finrank ℝ (Euc (n + 1)) := by simp
    let ν : Euc (n + 1) := b' (Fin.cast hd 0)
    have hν : 0 < inner ℝ (x : Euc (n + 1)) ν := by
      have h1 : 0 < 2 * inner ℝ (x : Euc (n + 1)) ν :=
        lt_of_lt_of_eq h0 (mvfderiv_norm_sq (x : Euc (n + 1)) ν)
      linarith
    have hcons : (fun k => b' (finCongr finrank_euclideanSpace_fin.symm k)) =
        (Fin.cons ν w : Fin (n + 1) → Euc (n + 1)) := funext fun k => by
      refine Fin.cases rfl (fun i => ?_) k
      exact hi (finCongr finrank_euclideanSpace_fin.symm i)
    have hdet : b'.orientation = (Manifold.Orientation.euclidean (n + 1)).toFun x.1 ↔
        0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons ν w) :=
      (orientation_eq_euclidean_iff b' x).trans (by rw [← hcons]; rfl)
    rw [Manifold.basis_orientation_eq_sphereOrientation_iff, hdet, det_cons_eq hx hw ν,
      mul_pos_iff_of_pos_left hν]

/-- Non-example. With the reversed orientation the unit sphere is not the oriented level set. -/
theorem not_isOrientedLevelSet_neg_sphere (n : ℕ) :
    ¬ IsOrientedLevelSet (J := 𝓡 (n + 1)) (-Manifold.sphereOrientation n) Subtype.val
      (Manifold.Orientation.euclidean (n + 1)) (fun x => ‖x‖ ^ 2) 1 := fun h =>
  Manifold.sphereOrientation_ne_neg n ((isOrientedLevelSet_sphere n).unique h)

/-- Non-example. The level of `‖x‖²` at its critical value `0` is not an oriented level set. -/
theorem not_isOrientedLevelSet_zero {n m : ℕ}
    (o : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)))
    (j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (o' : Manifold.Orientation (𝓡 m) (EuclideanSpace ℝ (Fin m))) :
    ¬ IsOrientedLevelSet o j o' (fun x => ‖x‖ ^ 2) 0 := fun h => by
  obtain ⟨ν, hν⟩ := exists_mvfderiv_pos h.isRegularValueOn (p := (0 : Euc m)) (by simp)
  have h0 : ∀ v : Euc m, 2 * inner ℝ 0 v = 0 := by simp
  exact hν.ne' ((mvfderiv_norm_sq 0 ν).trans (h0 ν))

/-- Non-example. One of the two points of the line with `‖x‖² = 1` is not the level set. -/
theorem not_isOrientedLevelSet_point (o : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)))
    (o' : Manifold.Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))) :
    ¬ IsOrientedLevelSet o (fun _ => EuclideanSpace.single 0 1) o' (fun x => ‖x‖ ^ 2) 1 :=
  fun h => by
    obtain ⟨x, hx, -⟩ := h.existsUnique_eq (w := -EuclideanSpace.single 0 1) (by simp)
    have h1 := congrArg (fun v : Euc 1 => v 0) hx
    norm_num at h1

/-- Non-example. Two points, both mapped to the origin of the line, are not the level set of the
coordinate at `0`. -/
theorem not_isOrientedLevelSet_two_points
    (o : Manifold.Orientation (𝓡 0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (o' : Manifold.Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))) :
    ¬ IsOrientedLevelSet o (fun _ => 0) o' (fun x => x 0) 0 := fun h => by
  obtain ⟨x, -, hx⟩ := h.existsUnique_eq (w := (0 : Euc 1)) (by simp)
  exact ne_neg_of_mem_unit_sphere ℝ x (hx (-x) rfl).symm

end Sphere

end Published3
