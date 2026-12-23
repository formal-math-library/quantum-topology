/-
Tests for the left twist along a boundary circle.
-/
import Canon.StableMappingClass.BoundaryTwist
import Canon.Surface.PositiveDehnTwist
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Existence
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Unique
import Canon.Lemmas.StableMappingClass.Capping.Existence
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusShear
import Canon.Lemmas.Surface.TorusTwistClass
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Tests for `StableMappingClass.IsLeftBoundaryTwist`

* A left boundary twist of the annulus carries some arc from one boundary circle to the other
  round to the left: the angle falls as the height rises (`exists_arc_turned_left`).  So the
  inverse of the right-handed twist is one and the right-handed twist itself is none.
* The inverse of a left boundary twist is represented by the right-handed twist of a collar.
* A left boundary twist is a positive Dehn twist about the core of its collar, and its conjugates
  are left boundary twists; on the annulus it is not trivial.
* Every compact oriented surface with connected boundary has one.
* On the fundamental group at a point of the boundary it conjugates by the loop of that circle,
  and on a connected boundary any two act alike, whatever their collars; indeed there is then
  exactly one, and it is central.
* A surface without boundary has none; with one boundary circle and genus at least one the inverse
  of one is none, whatever the collars, and each has infinite order.
* In every genus some surface with one boundary circle has a central one, which generates the
  kernel of capping.
-/

namespace StableMappingClass.BoundaryTwistSanity

open scoped Manifold ContDiff Topology
open Set Function Filter Module Surface Manifold Surface.AnnulusTwist

noncomputable section

/-- The orientation of the line that the covering of the circle preserves. -/
private abbrev lineOrientation : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  (fun (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ)
    (_ : o.Preserves circleOrientation Circle.exp) => o) _ preserves_circleExp

/-- The strip `ℝ × [0, 1]` over the plane. -/
def strip : ℝ × ℝ → ℝ × Icc (0 : ℝ) 1 := Prod.map id (projIcc 0 1 zero_le_one)

/-- The strip in the plane. -/
def stripVal : ℝ × Icc (0 : ℝ) 1 → ℝ × ℝ := Prod.map id Subtype.val

/-- The covering of the annulus by the strip. -/
def stripCover : ℝ × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map Circle.exp id

/-- The composite of an orientation-preserving map between strips with their inclusions in the
plane has, within the strip, a derivative of positive determinant. -/
theorem det_pos_of_strip {Φ : ℝ × Icc (0 : ℝ) 1 → ℝ × Icc (0 : ℝ) 1} {x : ℝ}
    (hΦ : (lineOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (lineOrientation.prod (Manifold.Orientation.icc 0 1)) Φ (x, ⊥))
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) Φ (x, ⊥)) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivWithinAt (stripVal ∘ Φ ∘ strip) D (univ ×ˢ Icc (0 : ℝ) 1) (x, 0) ∧
        0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 := by
  have hval : (lineOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (lineOrientation.prod lineOrientation) stripVal :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
      Surface.TorusShear.preserves_subtypeVal_icc mdifferentiable_id
      (contMDiff_subtypeVal_Icc (n := 1).mdifferentiable one_ne_zero)
  have hvd : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) stripVal :=
    (contMDiff_id.prodMap (contMDiff_subtypeVal_Icc (n := 1))).mdifferentiable one_ne_zero
  obtain ⟨A₁, hA₁, hA₁o⟩ := hval (x, ⊥)
  obtain ⟨A₂, hA₂, hA₂o⟩ := (hval (Φ (x, ⊥))).comp hΦ (hvd _) hd
  set s : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  have hs : UniqueMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) s (x, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
      _ ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩).uniqueMDiffWithinAt
  have h0 : strip (x, 0) = (x, ⊥) := Prod.ext rfl (by simp [strip, projIcc_left]; rfl)
  have hπ : MDifferentiableWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) strip s (x, 0) :=
    ((contMDiff_id (n := 1)).contMDiffOn.prodMap contMDiffOn_projIcc).mdifferentiableOn one_ne_zero
      _ ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
  have hid : EqOn (stripVal ∘ strip) id s := fun q hq =>
    Prod.ext rfl (by simp [stripVal, strip, projIcc_of_mem _ hq.2])
  have h1 : ∀ v, A₁ (show TangentSpace (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (x, ⊥) from
      mfderivWithin (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) strip s (x, 0) v) = v := by
    intro v
    have hc := mfderiv_comp_mfderivWithin (x, 0) (g := stripVal) (hvd _) hπ hs
    rw [mfderivWithin_congr (f₁ := stripVal ∘ strip) hid
      (hid ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩), mfderivWithin_id hs] at hc
    rw [hA₁, ← h0]
    exact (DFunLike.congr_fun hc v).symm
  let B : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := A₁.symm.trans A₂
  have hB : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) B
      ((lineOrientation.prod lineOrientation).toFun (x, 0)) =
        (lineOrientation.prod lineOrientation).toFun (x, 0) := by
    have h := Manifold.Orientation.PreservesAt.reindex_map_trans A₁ (A₁.symm.trans A₂)
      A₁.finrank_eq (A₁.symm.trans A₂).finrank_eq A₂.finrank_eq
      ((lineOrientation.prod (Manifold.Orientation.icc 0 1)).toFun (x, ⊥))
    have hAC : A₁.trans (A₁.symm.trans A₂) = A₂ := by
      ext v; simp
    rw [hAC] at h
    have h' := (hA₂o.symm.trans h).trans (congrArg (fun t => _root_.Orientation.reindex ℝ _
      (finCongr _) (_root_.Orientation.map _ (A₁.symm.trans A₂) t)) hA₁o)
    have h'' : _root_.Orientation.reindex ℝ (ℝ × ℝ) (finCongr rfl)
        (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) B
          ((lineOrientation.prod lineOrientation).toFun (x, 0))) =
        (lineOrientation.prod lineOrientation).toFun (x, 0) := h'.symm
    rwa [finCongr_refl, _root_.Orientation.reindex_refl] at h''
  have hdet : 0 < LinearMap.det (B : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    (_root_.Orientation.map_eq_iff_det_pos _ B (by simp)).1 hB
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap (B : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  refine ⟨D, ?_, ?_⟩
  · have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (stripVal ∘ Φ) (strip (x, 0)) := by
      rw [h0]
      exact (hvd _).comp _ hd
    have hm := (hg.comp_mdifferentiableWithinAt (x, 0) hπ).hasMFDerivWithinAt
    have he : mfderivWithin (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        ((stripVal ∘ Φ) ∘ strip) s (x, 0) = D := by
      rw [mfderiv_comp_mfderivWithin _ hg hπ hs]
      refine ContinuousLinearMap.ext fun v => ?_
      change mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (stripVal ∘ Φ) (strip (x, 0))
          (mfderivWithin (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
            strip s (x, 0) v) =
        A₂ (A₁.symm v)
      rw [hA₂, h0]
      congr 1
      exact (LinearEquiv.eq_symm_apply A₁).2 (h1 v)
    rw [he, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm.hasFDerivWithinAt
  · have h := det_plane_linear (D (1, 0)).1 (D (0, 1)).1 (D (1, 0)).2 (D (0, 1)).2
    rw [← plane_linear_eq] at h
    rw [← h]
    exact hdet

/-- Lifts of circle-valued functions of a connected space with equal exponentials differ by a
constant. -/
theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, Circle.exp (u x) = Circle.exp (v x))
    (x y : X) : u x - u y = v x - v y := by
  have h1 := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hu
    (hv.add (continuous_const (y := u y - v y))) (funext fun z => ?_) y (by simp)) x
  · simp only [Pi.add_apply] at h1
    linarith
  · simp [Circle.exp_add, Circle.exp_sub, h]

/-- **The winding along an arc is an isotopy invariant.**  For a family of self-maps of the
annulus fixing the boundary and an arc between boundary points, the angle that the quotient of
the first coordinates of image and arc sweeps does not depend on the member. -/
theorem winding_eq {F : ℝ → Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1}
    (hc : Continuous fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => F p.1 p.2)
    (hfix : ∀ r, ∀ p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1), F r p = p)
    {γ : ℝ → Circle × Icc (0 : ℝ) 1} (hγ : Continuous γ) {t₀ t₁ : ℝ}
    (h₀ : γ t₀ ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1))
    (h₁ : γ t₁ ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ t, Circle.exp (u t) = (F 0 (γ t)).1 / (γ t).1)
    (hv' : ∀ t, Circle.exp (v t) = (F 1 (γ t)).1 / (γ t).1) :
    u t₁ - u t₀ = v t₁ - v t₀ := by
  let H : C(ℝ × ℝ, Circle) := ⟨fun q => (F q.1 (γ q.2)).1 / (γ q.2).1,
    (continuous_fst.comp (hc.comp (continuous_fst.prodMk (hγ.comp continuous_snd)))).div'
      (continuous_fst.comp (hγ.comp continuous_snd))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hend : ∀ t, γ t ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) →
      L (0, t) = L (1, t) := by
    intro t ht
    have h : (fun r : ℝ => L (r, t)) = fun _ : ℝ => L (0, t) :=
      Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const
        (funext fun r => by simp [hL', H, hfix _ _ ht]) 0 rfl
    exact (congrFun h 1).symm
  rw [← sub_eq_sub_of_exp_eq (u := fun t => L (0, t)) (v := u) (by fun_prop) hu
      (fun t => by simp [hL', H, hu']) t₁ t₀,
    ← sub_eq_sub_of_exp_eq (u := fun t => L (1, t)) (v := v) (by fun_prop) hv
      (fun t => by simp [hL', H, hv']) t₁ t₀, hend _ h₀, hend _ h₁]

/-- The bottom circle of an orientation-preserving collar runs forwards along the bottom circle
of the annulus and backwards along the top one, and the collar leaves its boundary circle. -/
theorem collar_sign {a : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1}
    (ha : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ a)
    (hor : Manifold.Orientation.Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)) a)
    {h₀ : Icc (0 : ℝ) 1} (hh : h₀ = ⊥ ∨ h₀ = ⊤) (hbot : ∀ z, (a (z, ⊥)).2 = h₀)
    {L : ℝ × ℝ → ℝ} (hL : Continuous L)
    (hLa : ∀ q, Circle.exp (L q) = (a (stripCover (strip q))).1) :
    0 < (1 - 2 * (h₀ : ℝ)) * (L (2 * Real.pi, 0) - L (0, 0)) ∧
      ∃ s : Icc (0 : ℝ) 1, (a (1, s)).2 ≠ h₀ := by
  set σ : ℝ := 1 - 2 * (h₀ : ℝ)
  have hσ : σ = 1 ∧ (h₀ : ℝ) = 0 ∨ σ = -1 ∧ (h₀ : ℝ) = 1 := by
    rcases hh with rfl | rfl <;> (simp [σ]; try norm_num)
  have key : ∀ x : ℝ, ∃ ψ' r : ℝ, HasDerivAt (fun y => L (y, 0)) ψ' x ∧
      HasDerivWithinAt (fun s => ((a (stripCover (strip (x, s)))).2 : ℝ)) r (Icc 0 1) 0 ∧
        0 < ψ' * r := by
    intro x
    have hj := isLocalDiffeomorph_circleExp (n := 1) (L (x, 0))
    have h0 : strip (x, 0) = (x, ⊥) := Prod.ext rfl (by simp [strip, projIcc_left]; rfl)
    let Φ : ℝ × Icc (0 : ℝ) 1 → ℝ × Icc (0 : ℝ) 1 :=
      fun q => (hj.localInverse (a (stripCover q)).1, (a (stripCover q)).2)
    have hcd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) 1 stripCover :=
        contMDiff_circleExp.prodMap contMDiff_id
    have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) 1 (a ∘ stripCover) (x, ⊥) :=
      ((ha.of_le (by simp)).comp hcd).contMDiffAt
    have hp : Circle.exp (L (x, 0)) = (a (stripCover (x, ⊥))).1 := by rw [hLa, h0]
    have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) Φ (x, ⊥) := by
      refine ((ContMDiffAt.comp (f := fun q => (a (stripCover q)).1) _ ?_
        (contMDiffAt_fst.comp _ hc)).prodMk (contMDiffAt_snd.comp _ hc)).mdifferentiableAt
          one_ne_zero
      rw [← hp]
      exact hj.localInverse_contMDiffAt
    have hev : (stripCover ∘ Φ) =ᶠ[𝓝 (x, ⊥)] a ∘ stripCover := by
      have h1 : ∀ᶠ q in 𝓝 (x, (⊥ : Icc (0 : ℝ) 1)),
          (a (stripCover q)).1 ∈ hj.localInverse.source :=
        (continuousAt_fst.comp hc.continuousAt).preimage_mem_nhds
          (hj.localInverse.open_source.mem_nhds (by
            change (a (stripCover (x, ⊥))).1 ∈ _
            rw [← hp]
            exact hj.localInverse_mem_source))
      filter_upwards [h1] with q hq
      exact Prod.ext (hj.localInverse_right_inv hq) rfl
    have hcov : (lineOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)) stripCover :=
      Manifold.Orientation.Preserves.prodMap preserves_circleExp
        (Manifold.Orientation.Preserves.id _) (contMDiff_circleExp (m := 1).mdifferentiable
          one_ne_zero) mdifferentiable_id
    have hΦp : (lineOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
        (lineOrientation.prod (Manifold.Orientation.icc 0 1)) Φ (x, ⊥) :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := stripCover) (hcov _)
        ((((hor _).comp (hcov _) (ha.mdifferentiableAt (by simp))
          (hcd.mdifferentiableAt one_ne_zero))).congr_of_eventuallyEq hev.symm)
        (hcd.mdifferentiableAt one_ne_zero) hΦd
    obtain ⟨D, hD, hdet⟩ := det_pos_of_strip hΦp hΦd
    -- the derivatives along the bottom line and across it
    have h1 : HasDerivAt (fun y : ℝ => stripVal (Φ (strip (y, 0)))) (D (1, 0)) x := by
      have hκ : HasDerivAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
      have h := hD.comp_hasDerivWithinAt x (s := univ) (f := fun y : ℝ => ((y, 0) : ℝ × ℝ))
        hκ.hasDerivWithinAt
        (fun y _ => ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩)
      exact hasDerivWithinAt_univ.1 h
    have hκ' : HasDerivAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
    have h2 : HasDerivWithinAt (fun s : ℝ => stripVal (Φ (strip (x, s)))) (D (0, 1)) (Icc 0 1) 0 :=
      hD.comp_hasDerivWithinAt (0 : ℝ) (f := fun s : ℝ => ((x, s) : ℝ × ℝ))
        hκ'.hasDerivWithinAt (fun s hs => ⟨mem_univ _, hs⟩)
    have hconst : (D (1, 0)).2 = 0 := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h1
      have hk : (fun y : ℝ => (stripVal (Φ (strip (y, 0)))).2) = fun _ => (h₀ : ℝ) := by
        funext y
        change (((a (stripCover (strip (y, 0)))).2 : Icc (0 : ℝ) 1) : ℝ) = _
        have hy : strip (y, 0) = (y, ⊥) := Prod.ext rfl (by simp [strip, projIcc_left]; rfl)
        rw [hy]
        exact congrArg Subtype.val (hbot _)
      have h' : HasDerivAt (fun _ : ℝ => (h₀ : ℝ)) (D (1, 0)).2 x := by rw [← hk]; exact h
      exact h'.unique (hasDerivAt_const x _)
    have hLe : (fun y : ℝ => L (y, 0)) =ᶠ[𝓝 x] fun y => (stripVal (Φ (strip (y, 0)))).1 := by
      have ht : ∀ᶠ y in 𝓝 x, L (y, 0) ∈ hj.localInverse.target :=
        (hL.comp (continuous_id.prodMk continuous_const)).continuousAt
          (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)
      filter_upwards [ht] with y hy
      change L (y, 0) = hj.localInverse (a (stripCover (strip (y, 0)))).1
      rw [← hLa, hj.localInverse_left_inv hy]
    refine ⟨(D (1, 0)).1, (D (0, 1)).2,
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h1).congr_of_eventuallyEq hLe,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h2, ?_⟩
    rw [hconst, mul_zero, sub_zero] at hdet
    exact hdet
  have hpos : ∀ x, ∃ d, HasDerivAt (fun y => σ * L (y, 0)) d x ∧ 0 < d := by
    intro x
    obtain ⟨p, r, hp, hr, hpr⟩ := key x
    refine ⟨σ * p, hp.const_mul σ, ?_⟩
    have hmin : IsLocalMinOn
        (fun s => σ * ((a (stripCover (strip (x, s)))).2 : ℝ)) (Icc (0 : ℝ) 1) 0 := by
      refine Eventually.of_forall fun s => ?_
      have h0 : strip (x, 0) = (x, ⊥) := Prod.ext rfl (by simp [strip, projIcc_left]; rfl)
      have hb : ((a (stripCover (strip (x, 0)))).2 : ℝ) = h₀ := by
        rw [h0]; exact congrArg Subtype.val (hbot _)
      show σ * _ ≤ σ * _
      rw [hb]
      rcases hσ with ⟨hs, hh0⟩ | ⟨hs, hh0⟩ <;> rw [hs, hh0] <;>
        nlinarith [((a (stripCover (strip (x, s)))).2).2.1, ((a (stripCover (strip (x, s)))).2).2.2]
    have hge : 0 ≤ σ * r := by
      have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
        simpa using sub_mem_posTangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1)
          (segment_eq_Icc zero_le_one).subset
      have h := hmin.hasFDerivWithinAt_nonneg (hr.const_mul σ).hasFDerivWithinAt hy
      simpa using h
    have hsq : σ * σ = 1 := by rcases hσ with ⟨hs, -⟩ | ⟨hs, -⟩ <;> simp [hs]
    have : 0 < (σ * p) * (σ * r) := by
      rw [show σ * p * (σ * r) = σ * σ * (p * r) by ring, hsq, one_mul]; exact hpr
    exact pos_of_mul_pos_left this hge
  refine ⟨?_, ?_⟩
  · have hmono : StrictMono fun y => σ * L (y, 0) := strictMono_of_deriv_pos fun x => by
      obtain ⟨d, hd, hd0⟩ := hpos x
      rwa [hd.deriv]
    have h := hmono (show (0 : ℝ) < 2 * Real.pi by positivity)
    simp only at h
    linarith
  · by_contra hne
    push Not at hne
    obtain ⟨p, r, -, hr, hpr⟩ := key 0
    have hk : (fun s => ((a (stripCover (strip (0, s)))).2 : ℝ)) = fun _ => (h₀ : ℝ) := by
      funext s
      change ((a (Circle.exp 0, projIcc 0 1 zero_le_one s)).2 : ℝ) = _
      rw [Circle.exp_zero, hne]
    rw [hk] at hr
    rw [(uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _ hr
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) _), mul_zero] at hpr
    exact lt_irrefl _ hpr

/-- The inverse of the right-handed twist of the annulus is a left boundary twist. -/
theorem isLeftBoundaryTwist_annulus :
    IsLeftBoundaryTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup
          (circleOrientation.prod (Manifold.Orientation.icc 0 1))⟩ :
        Surface.Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
          (∅ : Set (Circle × Icc (0 : ℝ) 1)))⁻¹ := by
  refine isLeftBoundaryTwist_iff_right.2 ⟨id, ⟨twist 1, twist_one_mem_diffeoGroup _⟩, .id,
    contMDiff_id,
    fun x => Manifold.Orientation.preservesAt_id _ x, ?_, fun _ => rfl,
    fun x hx => (hx ⟨x, rfl⟩).elim, (inv_inv _).symm⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [boundary_product]
  exact ⟨mem_univ _, Or.inl (Subtype.ext hp)⟩

/-- **Handedness.**  A diffeomorphism of the annulus whose class is a left boundary twist turns
some arc from one boundary circle to the other to the left: along the arc the angle between image
and arc falls if the height rises, and rises if it falls. -/
theorem exists_arc_turned_left
    {g : Surface.diffeoGroup (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (∅ : Set (Circle × Icc (0 : ℝ) 1))}
    (hg : IsLeftBoundaryTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (QuotientGroup.mk g : Surface.Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
        (∅ : Set (Circle × Icc (0 : ℝ) 1)))) :
    ∃ (γ : ℝ → Circle × Icc (0 : ℝ) 1) (v : ℝ → ℝ), Continuous γ ∧ Continuous v ∧
      γ 0 ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) ∧
      γ 2 ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) ∧
      (∀ s, Circle.exp (v s) =
        ((g : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) (γ s)).1 / (γ s).1) ∧
      (v 2 - v 0) * (((γ 2).2 : ℝ) - (γ 0).2) < 0 := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩ := isLeftBoundaryTwist_iff_right.1 hg
  -- the boundary circle of the collar
  have hbd' : ∀ z, (a (z, ⊥)).2 = ⊥ ∨ (a (z, ⊥)).2 = ⊤ := fun z => by
    have h := hbd ⟨(z, ⊥), Set.Icc.coe_bot (0 : ℝ) 1, rfl⟩
    rw [boundary_product] at h
    exact h.2
  set h₀ : Icc (0 : ℝ) 1 := (a (1, ⊥)).2
  have hbot : ∀ z, (a (z, ⊥)).2 = h₀ := by
    have hc : Continuous fun z => (a (z, ⊥)).2 :=
      continuous_snd.comp (has.continuous.comp (continuous_id.prodMk continuous_const))
    exact fun z => ((Set.toFinite {(⊥ : Icc (0 : ℝ) 1), ⊤}).subset
      (by rintro _ ⟨w, rfl⟩; simpa using hbd' w) |>.countable.isTotallyDisconnected
        _ subset_rfl (isPreconnected_range hc)) ⟨z, rfl⟩ ⟨1, rfl⟩
  have hh : h₀ = ⊥ ∨ h₀ = ⊤ := hbd' 1
  -- a lift of the first coordinate
  let H : C(ℝ × ℝ, Circle) := ⟨fun q => (a (stripCover (strip q))).1, by
    have : Continuous strip := continuous_id.prodMap continuous_projIcc
    exact continuous_fst.comp (has.continuous.comp
      ((Circle.exp.continuous.prodMap continuous_id).comp this))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨Lc, ⟨-, hLc⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL : ∀ q, Circle.exp (Lc q) = (a (stripCover (strip q))).1 := fun q => congrFun hLc q
  obtain ⟨hsgn, s₀, hs₀⟩ := collar_sign has hor hh hbot Lc.continuous hL
  set σ : ℝ := 1 - 2 * (h₀ : ℝ)
  have hσ : ∀ p : Icc (0 : ℝ) 1, |(p : ℝ) - h₀| = σ * ((p : ℝ) - h₀) := by
    intro p
    rcases hh with h | h <;> (simp [σ, h, abs_of_nonneg p.2.1, abs_of_nonpos, p.2.2]; try linarith)
  -- a thin collar stays below `a (1, s₀)`
  set d : ℝ := |((a (1, s₀)).2 : ℝ) - h₀|
  have hd : 0 < d := abs_pos.2 (sub_ne_zero.2 fun h => hs₀ (Subtype.ext h))
  have hnear : ∀ᶠ s in 𝓝 (⊥ : Icc (0 : ℝ) 1), ∀ z : Circle, |((a (z, s)).2 : ℝ) - h₀| < d := by
    have hopen : IsOpen {p : Icc (0 : ℝ) 1 × Circle | |((a (p.2, p.1)).2 : ℝ) - h₀| < d} :=
      isOpen_lt (by have := has.continuous; fun_prop) continuous_const
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hopen (by
        rintro ⟨p, z⟩ ⟨hp, -⟩
        obtain rfl : p = ⊥ := hp
        simpa [hbot] using hd)
    filter_upwards [hu.mem_nhds (hu0 rfl)] with s hs z
    exact huv (show (s, z) ∈ u ×ˢ v from ⟨hs, hv (mem_univ z)⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnear
  have hs₀pos : 0 < (s₀ : ℝ) := lt_of_le_of_ne s₀.2.1 fun h => hs₀ (by
    rw [show s₀ = ⊥ from Subtype.ext (h.symm.trans (Set.Icc.coe_bot (0 : ℝ) 1).symm)])
  set ε : ℝ := min (δ / 2) (s₀ : ℝ)
  have hε : 0 < ε := lt_min (half_pos hδ) hs₀pos
  have hε1 : (0 : ℝ) + ε ≤ 1 := by linarith [min_le_right (δ / 2) (s₀ : ℝ), s₀.2.2]
  obtain ⟨f', hf'a, hf'o, hf'mk⟩ := AnnulusExtension.exists_twist_rescale
    (circleOrientation.prod (Manifold.Orientation.icc 0 1))
    ha.injective has
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) (disjoint_empty _) hfa hfo le_rfl hε hε1
  -- an isotopy from it to the inverse of `g`
  have hmk' : (QuotientGroup.mk f' :
      Surface.Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (∅ : Set (Circle × Icc (0 : ℝ) 1))) = QuotientGroup.mk g⁻¹ := by
    rw [hf'mk, hmk, QuotientGroup.mk_inv]
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 hmk'
  -- the arc: along the collar, then on to the other boundary circle
  set w : Circle := (a (1, s₀)).1
  set p₀ : ℝ := ((a (1, s₀)).2 : ℝ)
  set k₁ : ℝ := 1 - (h₀ : ℝ)
  let γ : ℝ → Circle × Icc (0 : ℝ) 1 := fun t => if t ≤ 1
    then a (1, projIcc 0 1 zero_le_one ((s₀ : ℝ) * projIcc 0 1 zero_le_one t))
    else (w, projIcc 0 1 zero_le_one (p₀ + (t - 1) * (k₁ - p₀)))
  have hγc : Continuous γ := by
    have := has.continuous
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    subst ht
    simp [w, p₀, projIcc_right, projIcc_val]
  have hγ0 : γ 0 = a (1, ⊥) := by simp [γ, projIcc_left]; rfl
  have hγ2 : γ 2 = (w, projIcc 0 1 zero_le_one k₁) := by
    have h : p₀ + ((2 : ℝ) - 1) * (k₁ - p₀) = k₁ := by ring
    simp [γ, h]
  have hk₁ : k₁ = 0 ∨ k₁ = 1 := by rcases hh with h | h <;> simp [k₁, h]
  -- the lift of the winding of the thin twist along the arc
  let S : ℝ → ℝ := fun t => (s₀ : ℝ) * projIcc 0 1 zero_le_one t
  let u : ℝ → ℝ := fun t => Lc (2 * Real.pi * profile (S t / ε), S t) - Lc (0, S t)
  have hper : ∀ s, Lc (2 * Real.pi, s) - Lc (0, s) = Lc (2 * Real.pi, 0) - Lc (0, 0) := by
    intro s
    have h := sub_eq_sub_of_exp_eq (u := fun s => Lc (2 * Real.pi, s)) (v := fun s => Lc (0, s))
      (by fun_prop) (by fun_prop) (fun r => by simp [hL, stripCover, strip]) s 0
    linarith
  have hu : ∀ t, Circle.exp (u t) = (F 0 (γ t)).1 / (γ t).1 := by
    intro t
    rw [hF0, Circle.exp_sub, hL, hL]
    change (a (Circle.exp (2 * Real.pi * profile (S t / ε)),
      projIcc 0 1 zero_le_one (S t))).1 / (a (Circle.exp 0, projIcc 0 1 zero_le_one (S t))).1 = _
    rw [Circle.exp_zero]
    by_cases ht : t ≤ 1
    · simp only [γ, if_pos ht]
      have hS : S t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg s₀.2.1 (projIcc _ _ _ t).2.1,
        mul_le_one₀ s₀.2.2 (projIcc _ _ _ t).2.1 (projIcc _ _ _ t).2.2⟩
      rw [projIcc_of_mem _ hS]
      by_cases hsε : S t ≤ ε
      · have hmem : S t / ε ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hS.1 hε.le, (div_le_one hε).2 hsε⟩
        have hr : ∀ z, AnnulusExtension.rescale 0 ε (z, ⟨_, hmem⟩) = (z, ⟨S t, hS⟩) := fun z =>
          Prod.ext rfl (Subtype.ext (by
            rw [AnnulusExtension.coe_rescale_snd le_rfl hε.le hε1]
            simp [mul_div_cancel₀ _ hε.ne']))
        rw [← hr 1, hf'a, twist_apply]
        simp only [one_mul, mul_one, hr]
      · have hb : 1 ≤ S t / ε := (one_le_div hε).2 (not_le.1 hsε).le
        rw [profile_of_ge (by linarith), mul_one, Circle.exp_two_pi]
        rw [hf'o]
        rintro ⟨q, hq⟩
        have hq' := congrArg (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (ha.injective hq)
        simp only [AnnulusExtension.coe_rescale_snd le_rfl hε.le hε1] at hq'
        nlinarith [q.2.2.2, not_le.1 hsε]
    · have hS : S t = s₀ := by simp [S, projIcc_of_right_le _ (not_le.1 ht).le]
      simp only [γ, if_neg ht, hS]
      have hb : 1 ≤ (s₀ : ℝ) / ε := (one_le_div hε).2 (min_le_right _ _)
      rw [profile_of_ge (by linarith), mul_one, Circle.exp_two_pi, div_self', hf'o, div_self']
      rintro ⟨q, hq⟩
      have hq2 : |((a (AnnulusExtension.rescale 0 ε q)).2 : ℝ) - h₀| < d := by
        refine hball (show (AnnulusExtension.rescale 0 ε q).2 ∈ Metric.ball
            (⊥ : Icc (0 : ℝ) 1) δ from ?_) _
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
          AnnulusExtension.coe_rescale_snd le_rfl hε.le hε1, Set.Icc.coe_bot, zero_add, sub_zero,
          abs_of_nonneg (mul_nonneg hε.le q.2.2.1)]
        calc ε * (q.2 : ℝ) ≤ ε * 1 := mul_le_mul_of_nonneg_left q.2.2.2 hε.le
          _ < δ := by linarith [min_le_left (δ / 2) (s₀ : ℝ)]
      rw [show a (AnnulusExtension.rescale 0 ε q) = _ from hq] at hq2
      have hk1I : k₁ ∈ Icc (0 : ℝ) 1 := by rcases hk₁ with h | h <;> simp [h]
      have hbeyond : d ≤ |((projIcc (0 : ℝ) 1 zero_le_one
          (p₀ + (t - 1) * (k₁ - p₀)) : Icc (0 : ℝ) 1) : ℝ) - h₀| := by
        rw [coe_projIcc]
        have ht' := not_le.1 ht
        have hp := ((a (1, s₀)).2).2
        rcases hh with h | h
        · simp only [d, p₀, k₁, h, Set.Icc.coe_bot, sub_zero]
          have hge : p₀ ≤ max 0 (min 1 (p₀ + (t - 1) * (1 - p₀))) :=
            le_max_of_le_right (le_min hp.2 (by nlinarith [hp.2]))
          rw [abs_of_nonneg hp.1, abs_of_nonneg (le_max_left _ _)]
          exact hge
        · simp only [d, p₀, k₁, h, Set.Icc.coe_top, sub_self]
          have hle : max 0 (min 1 (p₀ + (t - 1) * (0 - p₀))) ≤ p₀ :=
            max_le hp.1 (min_le_of_right_le (by nlinarith [hp.1]))
          rw [abs_of_nonpos (by linarith [hp.2] : p₀ - 1 ≤ 0), abs_of_nonpos (by linarith [hp.2])]
          linarith
      exact absurd hq2 (not_lt.2 hbeyond)
  have hu0 : u 0 = 0 := by simp [u, S, projIcc_left, profile_of_le]
  have hu2 : u 2 = Lc (2 * Real.pi, 0) - Lc (0, 0) := by
    have hS : S 2 = s₀ := by simp [S, projIcc_of_right_le _ (show (1 : ℝ) ≤ 2 by norm_num)]
    have hb : 1 ≤ (s₀ : ℝ) / ε := (one_le_div hε).2 (min_le_right _ _)
    simp only [u, hS]
    rw [profile_of_ge (by linarith), mul_one, hper]
  -- the winding of `g` after the thin twist, lifted from the line
  let K : C(ℝ, Circle) := ⟨fun t =>
      ((g : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) (F 0 (γ t))).1 / (γ t).1,
    (continuous_fst.comp ((Homeomorph.continuous _).comp
      ((Homeomorph.continuous _).comp hγc))).div' (continuous_fst.comp hγc)⟩
  obtain ⟨k₀, hk₀⟩ := Circle.exp_surjective (K 0)
  obtain ⟨L', ⟨-, hL'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    K (0 : ℝ) k₀ hk₀
  have hK : ∀ t, Circle.exp (L' t) = K t := fun t => congrFun hL' t
  have hγb0 : γ 0 ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
    rw [hγ0]
    exact hbd ⟨(1, ⊥), Set.Icc.coe_bot (0 : ℝ) 1, rfl⟩
  have hγb2 : γ 2 ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
    rw [hγ2, boundary_product]
    refine ⟨mem_univ _, ?_⟩
    rcases hk₁ with h | h <;> simp [h, projIcc_left, projIcc_right] <;> [left; right] <;> rfl
  have key := winding_eq
    (F := fun r => (g : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1) * F r)
    ((Homeomorph.continuous _).comp hFs.continuous)
    (fun r p hp => by rw [Homeomorph.mul_apply, (hF r).1.2 p hp]; exact g.2.1.2 p hp)
    hγc (t₀ := 0) (t₁ := 2) hγb0 hγb2 (u := L') (v := fun _ => 0) L'.continuous continuous_const
    (fun t => hK t) (fun t => by rw [hF1]; simp)
  have hfix : ∀ {p}, p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) → F 0 p = p :=
    fun {p} hp => (hF 0).1.2 p hp
  refine ⟨fun t => F 0 (γ t), fun t => L' t - u t, (Homeomorph.continuous _).comp hγc, ?_,
    by show F 0 (γ 0) ∈ _; rw [hfix hγb0]; exact hγb0,
    by show F 0 (γ 2) ∈ _; rw [hfix hγb2]; exact hγb2,
    fun t => by rw [Circle.exp_sub, hK, hu]; exact div_div_div_cancel_right _ _ _, ?_⟩
  · have := contDiff_profile.continuous
    fun_prop
  · have hk1I : k₁ ∈ Icc (0 : ℝ) 1 := by rcases hk₁ with h | h <;> simp [h]
    have hh2 : ((F 0 (γ 2)).2 : ℝ) - (F 0 (γ 0)).2 = σ := by
      rw [hfix hγb2, hfix hγb0, hγ2, hγ0, hbot, projIcc_of_mem _ hk1I]
      show (1 - (h₀ : ℝ)) - h₀ = 1 - 2 * (h₀ : ℝ)
      ring
    show (L' 2 - u 2 - (L' 0 - u 0)) * (((F 0 (γ 2)).2 : ℝ) - (F 0 (γ 0)).2) < 0
    rw [hh2, hu0, hu2, show L' 2 - (Lc (2 * Real.pi, 0) - Lc (0, 0)) - (L' 0 - 0) =
      -(Lc (2 * Real.pi, 0) - Lc (0, 0)) by linarith]
    linarith

/-- **The right-handed twist of the annulus is no left boundary twist.**  It turns every arc from
one boundary circle to the other to the right. -/
theorem not_isLeftBoundaryTwist_annulus :
    ¬ IsLeftBoundaryTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup
          (circleOrientation.prod (Manifold.Orientation.icc 0 1))⟩ :
        Surface.Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
          (∅ : Set (Circle × Icc (0 : ℝ) 1))) := by
  intro h
  obtain ⟨γ, v, hγ, hv, h0, h2, hvγ, hlt⟩ := exists_arc_turned_left h
  have e := sub_eq_sub_of_exp_eq (u := v) (v := fun s => 2 * Real.pi * profile ((γ s).2 : ℝ)) hv
    (by have := contDiff_profile.continuous; fun_prop) (fun s => by
      rw [hvγ]
      show (twist 1 (γ s)).1 / (γ s).1 = _
      rw [twist_apply, mul_one]
      exact mul_div_cancel_left _ _) 2 0
  have key : ∀ {p}, p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) →
      profile (p.2 : ℝ) = p.2 := by
    intro p hp
    rw [boundary_product] at hp
    obtain ⟨-, h | h⟩ := hp
    · rw [show p.2 = ⊥ from h, Set.Icc.coe_bot]
      exact profile_of_le (by norm_num)
    · rw [show p.2 = ⊤ from h, Set.Icc.coe_top]
      exact profile_of_ge (by norm_num)
  rw [e, key h0, key h2] at hlt
  nlinarith [mul_nonneg Real.two_pi_pos.le (mul_self_nonneg (((γ 2).2 : ℝ) - (γ 0).2))]

/-- The left boundary twist of the annulus is not trivial. -/
theorem twist_annulus_ne_one :
    (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup
        (circleOrientation.prod (Manifold.Orientation.icc 0 1))⟩ :
      Surface.Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
        (∅ : Set (Circle × Icc (0 : ℝ) 1)))⁻¹ ≠ 1 := by
  intro h
  refine not_isLeftBoundaryTwist_annulus ?_
  have h' := isLeftBoundaryTwist_annulus
  rw [h] at h'
  rw [inv_eq_one.1 h]
  exact h'

/-- The closed torus has no left boundary twist, though it has twists along annuli. -/
theorem not_isLeftBoundaryTwist_torus :
    ∀ t : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)),
      ¬ IsLeftBoundaryTwist Surface.torusOrientation t := by
  rintro t ⟨a, f, -, -, -, hbd, -⟩
  have h := hbd ⟨((1 : Circle), (⊥ : Icc (0 : ℝ) 1)), Set.Icc.coe_bot (0 : ℝ) 1, rfl⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A left boundary twist is the positive Dehn twist about a curve parallel to a boundary circle:
the middle of a collar whose bottom is in the boundary. -/
theorem exists_isPositiveDehnTwist {t : Surface.Mod o (∅ : Set S)} (h : IsLeftBoundaryTwist o t) :
    ∃ a : Circle × Icc (0 : ℝ) 1 → S, Topology.IsEmbedding a ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ a ∧ a '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary S ∧
      Surface.IsPositiveDehnTwist o ∅ (a '' {p | (p.2 : ℝ) = 1 / 2}) t := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩ := isLeftBoundaryTwist_iff_right.1 h
  exact ⟨a, ha, has, hbd, a, f, ha, has, hor, disjoint_empty _, rfl, hfa, hfo, hmk⟩

omit [T2Space S] in
/-- The inverse of a left boundary twist is the right-handed twist of a collar of a boundary circle:
the notion read through the right-handed twist. -/
theorem isLeftBoundaryTwist_iff_rightTwist {t : Surface.Mod o (∅ : Set S)} :
    IsLeftBoundaryTwist o t⁻¹ ↔
      ∃ (a : Circle × Icc (0 : ℝ) 1 → S) (f : Surface.diffeoGroup o (∅ : Set S)),
        Topology.IsEmbedding a ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ a ∧
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a ∧
        a '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary S ∧
        (∀ p, (f : S ≃ₜ S) (a p) = a (twist 1 p)) ∧
        (∀ x, x ∉ range a → (f : S ≃ₜ S) x = x) ∧ QuotientGroup.mk f = t := by
  rw [isLeftBoundaryTwist_iff_right, inv_inv]

omit [T2Space S] in
/-- The conjugates of a left boundary twist are left boundary twists. -/
theorem isLeftBoundaryTwist_conj {t : Surface.Mod o (∅ : Set S)} (h : IsLeftBoundaryTwist o t)
    (φ : Surface.Mod o (∅ : Set S)) : IsLeftBoundaryTwist o (φ * t * φ⁻¹) := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩ := h
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective φ
  have h1 : ContMDiff I I ∞ (h : S ≃ₜ S) := h.2.1.1.1
  have h2 : o.Preserves o (h : S ≃ₜ S) := h.2.1.1.2.2
  refine ⟨(h : S ≃ₜ S) ∘ a, h * f * h⁻¹, (h : S ≃ₜ S).isEmbedding.comp ha, h1.comp has,
    fun p => (h2 _).comp (hor p) (h1.mdifferentiableAt (by simp))
      (has.mdifferentiableAt (by simp)), ?_,
    fun p => ?_, fun x hx => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hb := hbd ⟨p, hp, rfl⟩
    show (h : S ≃ₜ S) (a p) ∈ I.boundary S
    rw [h.2.1.2 _ hb]
    exact hb
  · show (h : S ≃ₜ S) ((f : S ≃ₜ S) ((h : S ≃ₜ S).symm ((h : S ≃ₜ S) (a p)))) = _
    rw [Homeomorph.symm_apply_apply, hfa]
    rfl
  · show (h : S ≃ₜ S) ((f : S ≃ₜ S) ((h : S ≃ₜ S).symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, Homeomorph.apply_symm_apply]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk]

omit [T2Space S] in
/-- A manifold without boundary has no boundary twist. -/
theorem not_isLeftBoundaryTwist_of_boundaryless [BoundarylessManifold I S]
    (t : Surface.Mod o (∅ : Set S)) : ¬ IsLeftBoundaryTwist o t := by
  rintro ⟨a, f, -, -, -, hbd, -⟩
  have h := hbd ⟨((1 : Circle), (⊥ : Icc (0 : ℝ) 1)), Set.Icc.coe_bot (0 : ℝ) 1, rfl⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

end General

section Action

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- At a point of a connected boundary the twist is conjugation by a loop once round the
boundary in the direction of an orientation-preserving collar. -/
theorem exists_action (hc : IsPreconnected ((𝓡∂ 2).boundary S)) {t : Surface.Mod o (∅ : Set S)}
    (ht : IsLeftBoundaryTwist o t) {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b) (hbx : b (1, ⊥) = x),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      boundaryAction hx t = MulAut.conj (bottomClass hb.continuous hbx) :=
  exists_boundaryAction_eq_conj hc ht hx

/-- Every compact oriented surface with connected boundary has a left boundary twist. -/
theorem exists_twist [CompactSpace S] (hc : IsConnected ((𝓡∂ 2).boundary S)) :
    ∃ t : Surface.Mod o (∅ : Set S), IsLeftBoundaryTwist o t :=
  exists_isLeftBoundaryTwist o hc

/-- On a connected boundary the action does not depend on the collar. -/
theorem action_unique (hc : IsPreconnected ((𝓡∂ 2).boundary S)) {t t' : Surface.Mod o (∅ : Set S)}
    (ht : IsLeftBoundaryTwist o t) (ht' : IsLeftBoundaryTwist o t') {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) : boundaryAction hx t = boundaryAction hx t' :=
  boundaryAction_leftTwist_eq hc ht ht' hx

end Action

section ConnectedBoundary

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A compact surface with connected boundary has exactly one left boundary twist. -/
theorem existsUnique_twist [CompactSpace S] (hc : IsConnected ((𝓡∂ 2).boundary S)) :
    ∃! t : Surface.Mod o (∅ : Set S), IsLeftBoundaryTwist o t :=
  (exists_twist hc).elim fun t ht =>
    ⟨t, ht, fun _ h => h.eq_of_isPreconnected hc.isPreconnected ht⟩

/-- The left boundary twist of a connected boundary is central. -/
theorem twist_mem_center (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) :
    ∀ φ : Surface.Mod o (∅ : Set S), φ * t = t * φ :=
  Subgroup.mem_center_iff.1 (ht.mem_center hc)

end ConnectedBoundary

section OneCircle

open FundamentalGroup in
/-- **One direction.**  On a surface with one boundary circle and genus at least one the inverse of
a left boundary twist is no left boundary twist, whatever the collars. -/
theorem not_isLeftBoundaryTwist_inv {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : IsOfType S g 1 0) (hg : 1 ≤ g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) :
    ¬ IsLeftBoundaryTwist o t⁻¹ := by
  intro ht'
  have := hS.t2Space
  have hb : (𝓡∂ 2).boundary S = {y : S | ¬ IsPlanarAt y} :=
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin
  have hpc : IsPathConnected ((𝓡∂ 2).boundary S) := by
    have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt, ← hb] at h
  have hc : IsPreconnected ((𝓡∂ 2).boundary S) := hpc.isConnected.isPreconnected
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨b, hbe, hbx, -, -, hr, hact⟩ := exists_boundaryAction_eq_conj hc ht hx
  have heq := boundaryAction_leftTwist_eq hc ht ht' hx
  rw [map_inv, hact, ← mul_eq_one_iff_eq_inv] at heq
  subst hbx
  obtain ⟨μ', hμ'⟩ := hS.exists_mulEquiv_circleClass (bottomCircle hbe.continuous)
    (fun z w h => (Prod.ext_iff.1 (hbe.injective h)).1) fun z => by
      have hz : bottomCircle hbe.continuous z ∈ (𝓡∂ 2).boundary S := hr ▸ mem_range_self z
      rwa [hb] at hz
  set B := bottomClass hbe.continuous (rfl : b (1, ⊥) = b (1, ⊥))
  let μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g) := μ'
  have hμB : μ B = surfaceRelator g := hμ'
  have hcen : surfaceRelator g * surfaceRelator g ∈
      Subgroup.center (FreeGroup (Fin g ⊕ Fin g)) := by
    rw [Subgroup.mem_center_iff]
    intro v
    have heq' : MulAut.conj (B * B) = 1 := (map_mul MulAut.conj B B).trans heq
    have h : μ (B * B * μ.symm v * (B * B)⁻¹) = μ (μ.symm v) :=
      congrArg μ (DFunLike.congr_fun heq' (μ.symm v))
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hμB] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have : Nontrivial (Fin g ⊕ Fin g) := ⟨⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, by simp⟩⟩
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hcen
  have h1 : surfaceRelator g ^ 2 = 1 := by rw [pow_two]; exact hcen
  exact surfaceRelator_ne_one (by omega)
    ((pow_eq_one_iff_left two_ne_zero).1 h1)

open FundamentalGroup in
/-- **Infinite order.**  On a surface with one boundary circle and genus at least one no power of a
left boundary twist but the zeroth is trivial. -/
theorem not_isOfFinOrder_of_isLeftBoundaryTwist {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : IsOfType S g 1 0) (hg : 1 ≤ g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) : ¬ IsOfFinOrder t := by
  have := hS.t2Space
  have hb : (𝓡∂ 2).boundary S = {y : S | ¬ IsPlanarAt y} :=
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin
  have hpc : IsPathConnected ((𝓡∂ 2).boundary S) := by
    have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt, ← hb] at h
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨b, hbe, hbx, -, -, hr, hact⟩ :=
    exists_boundaryAction_eq_conj hpc.isConnected.isPreconnected ht hx
  subst hbx
  obtain ⟨μ', hμ'⟩ := hS.exists_mulEquiv_circleClass (bottomCircle hbe.continuous)
    (fun z w h => (Prod.ext_iff.1 (hbe.injective h)).1) fun z => by
      have hz : bottomCircle hbe.continuous z ∈ (𝓡∂ 2).boundary S := hr ▸ mem_range_self z
      rwa [hb] at hz
  set B := bottomClass hbe.continuous (rfl : b (1, ⊥) = b (1, ⊥))
  let μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g) := μ'
  have hμB : μ B = surfaceRelator g := hμ'
  intro hfin
  obtain ⟨n, hn, htn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have heq := congrArg (boundaryAction hx) htn
  rw [map_pow, map_one, hact, ← map_pow] at heq
  have hcen : surfaceRelator g ^ n ∈ Subgroup.center (FreeGroup (Fin g ⊕ Fin g)) := by
    rw [Subgroup.mem_center_iff]
    intro v
    have h : μ (B ^ n * μ.symm v * (B ^ n)⁻¹) = μ (μ.symm v) :=
      congrArg μ (DFunLike.congr_fun heq (μ.symm v))
    simp only [map_mul, map_inv, map_pow, MulEquiv.apply_symm_apply, hμB] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have : Nontrivial (Fin g ⊕ Fin g) := ⟨⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, by simp⟩⟩
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hcen
  exact surfaceRelator_ne_one (by omega) ((pow_eq_one_iff_left hn.ne').1 hcen)

end OneCircle

/-- In every genus some surface with one boundary circle has a central left boundary twist that
generates the kernel of capping. -/
theorem exists_central_twist (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (o' : Manifold.Orientation (𝓡 2) (Surface.standard g)) (x : Surface.standard g)
      (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set (Surface.standard g)))
      (t : Surface.Mod o (∅ : Set S)),
      Surface.IsOfType S g 1 0 ∧ Function.Surjective cap ∧ IsLeftBoundaryTwist o t ∧
        t ∈ Subgroup.center _ ∧ cap.ker = Subgroup.zpowers t := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, -, -, -, hs, ht, hc, hk⟩ := exists_capping_exact g
  exact ⟨S, _, _, _, o, Sg.orientation, x, cap, t, hS, hs, ht, hc, hk⟩

end

end StableMappingClass.BoundaryTwistSanity
