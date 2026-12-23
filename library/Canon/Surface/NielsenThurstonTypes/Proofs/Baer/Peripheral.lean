/-
A homeomorphism fixing a point that acts as an inner automorphism off the point.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.FixedPoint
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Inner
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree

/-!
# Inner actions off a fixed point

Let a homeomorphism `f` of a surface fix the centre `p` of an embedded plane with local degree
one, and act as an inner automorphism on the free fundamental group off `p`, in which small
circles about `p` are not trivial.  It carries a small circle to itself, so the conjugating
element commutes with the class of the circle, so lies in a cyclic group with it and dies when `p`
is filled in, the group of the filled surface being torsion-free.  So `f` is the identity on the
fundamental group at `p`.

## Main results

* `Surface.mulEquivOfPath_map_eq_self_of_induces_one`
-/

open Set Filter Topology Metric Function
open scoped unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)

noncomputable section

namespace FundamentalGroup

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Equal maps give equal classes, carried back along one path. -/
theorem mulEquivOfPath_map_congr {g g' : C(A, B)} (h : g = g') {a : A} {z : B}
    (r : Path (g' a) z) (ha : g a = g' a) (u : FundamentalGroup A a) :
    fundamentalGroupMulEquivOfPath (r.cast ha rfl) (map g a u) =
      fundamentalGroupMulEquivOfPath r (map g' a u) := by
  subst h
  rfl

end FundamentalGroup

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The circle of radius `r` of an embedded plane, off its centre. -/
def circleAround {e : EuclideanSpace ℝ (Fin 2) → X} (he : IsOpenEmbedding e) {r : ℝ} (hr : 0 < r) :
    C(Circle, ↥({e 0}ᶜ : Set X)) :=
  ⟨fun z => ⟨e (r • circlePlane z), fun h =>
    smul_ne_zero hr.ne' (fun h0 => one_ne_zero ((norm_circlePlane z).symm.trans (by simp [h0])))
      (he.injective h)⟩, by
    have : Continuous circlePlane := continuous_circlePlane
    exact (he.continuous.comp (this.const_smul r)).subtype_mk _⟩

/-- A homeomorphism fixing a point with local degree one which acts as an inner automorphism off
the point is the identity on the fundamental group at the point. -/
theorem mulEquivOfPath_map_eq_self_of_induces_one {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : IsOpenEmbedding e) {f : X ≃ₜ X} (hp : f (e 0) = e 0)
    (hor : Canon.IsOrientationPreservingAt
      (fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) 0)
    {f' : ↥({e 0}ᶜ : Set X) ≃ₜ ↥({e 0}ᶜ : Set X)} (hf' : ∀ z, (f' z : X) = f z)
    (hinner : ∀ x, f'.Induces (MonoidHom.id (FundamentalGroup ↥({e 0}ᶜ : Set X) x)) 1)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup ↥({e 0}ᶜ : Set X) x))
    (htf : ∀ x, IsMulTorsionFree (FundamentalGroup X x))
    (hsurj : ∀ x, Surjective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({e 0}ᶜ : Set X), X)) x))
    (hne : ∀ r, ∀ hr : 0 < r,
      map (circleAround he hr) 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) ≠ 1)
    (a : FundamentalGroup X (e 0)) :
    fundamentalGroupMulEquivOfPath ((Path.refl (e 0)).cast hp rfl)
      (map (f : C(X, X)) (e 0) a) = a := by
  set E := he.toOpenPartialHomeomorph e
  obtain ⟨ρ, hρ, hρE⟩ := Metric.mem_nhds_iff.1 (((f.continuous.comp he.continuous).continuousAt
    (x := 0)).preimage_mem_nhds (he.isOpen_range.mem_nhds ⟨0, show e 0 = f (e 0) from hp.symm⟩))
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrρ⟩ := (hor.and (Ioo_mem_nhdsGT hρ)).exists
  have hE0 : E.symm (f (e 0)) = 0 := by
    rw [hp]
    exact he.toOpenPartialHomeomorph_left_inv _
  have heE : ∀ v, ‖v‖ < ρ → e (E.symm (f (e v))) = f (e v) := fun v hv => by
    obtain ⟨w, hw⟩ := hρE (mem_ball_zero_iff.2 hv)
    rw [show f (e v) = e w from hw.symm]
    exact congrArg e (he.toOpenPartialHomeomorph_left_inv _)
  -- the circle, its image and the homotopy between them, all in the punctured plane
  let P := {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}
  let u : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z)⟩,
      continuous_circlePlane.subtype_mk _⟩
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, P) :=
    ⟨fun w => ⟨r • (w : EuclideanSpace ℝ (Fin 2)),
      smul_ne_zero hr.ne' (ne_of_mem_sphere w.2 one_ne_zero)⟩, by fun_prop⟩
  have hs : (Canon.sphereToPunctured 2).Homotopic s := by
    refine Canon.homotopic_of_family
      (fun t w => AffineMap.lineMap (1 : ℝ) r t • (w : EuclideanSpace ℝ (Fin 2))) (by fun_prop)
      (fun t w => smul_ne_zero ?_ (ne_of_mem_sphere w.2 one_ne_zero))
      (fun w => by simp [Canon.sphereToPunctured]) fun w => by simp [s]
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [t.2.1, t.2.2, hr, mul_nonneg t.2.1 hr.le]
  obtain ⟨H⟩ := (hFh.trans hs).comp (ContinuousMap.Homotopic.refl u)
  let j : C(P, ↥({e 0}ᶜ : Set X)) :=
    ⟨fun v => ⟨e v, fun h => v.2 (he.injective h)⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let c := j.comp (s.comp u)
  let ι : C(↥({e 0}ᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  set γ := map c 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1))
  have hγ : γ ≠ 1 := hne r hr
  have hru : ∀ z, ‖r • circlePlane z‖ < ρ := fun z => by
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg hr.le]
    exact hrρ
  have hFu : ∀ z, (F (u z) : EuclideanSpace ℝ (Fin 2)) = E.symm (f (e (r • circlePlane z))) :=
    fun z => by
      rw [hF]
      simp only [zero_add, u, ContinuousMap.coe_mk]
      rw [show E.symm (f (e 0)) = 0 from hE0, sub_zero]
  let fc : C(↥({e 0}ᶜ : Set X), ↥({e 0}ᶜ : Set X)) := f'
  have himage : fc.comp c = j.comp (F.comp u) :=
    ContinuousMap.ext fun z => Subtype.ext ((hf' _).trans (by
      show f (e (r • circlePlane z)) = e (F (u z))
      rw [hFu, heE _ (hru z)]))
  let k : Path (f' (c 1)) (c 1) :=
    ((H.evalAt 1).map j.continuous).cast (DFunLike.congr_fun himage 1) rfl
  have hk : fundamentalGroupMulEquivOfPath k (map fc (c 1) γ) = γ := by
    refine (congrArg (fundamentalGroupMulEquivOfPath k)
      (FundamentalGroup.map_comp_apply fc c 1 _).symm).trans ?_
    refine (FundamentalGroup.mulEquivOfPath_map_congr himage ((H.evalAt 1).map j.continuous)
      (DFunLike.congr_fun himage 1) _).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath _)
      (FundamentalGroup.map_comp_apply j (F.comp u) 1 _)).trans ?_
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath j (H.evalAt 1) _).symm.trans ?_
    rw [← FundamentalGroup.map_eq_mulEquivOfPath_evalAt H 1]
    exact (FundamentalGroup.map_comp_apply j (s.comp u) 1 _).symm
  obtain ⟨q, hq⟩ := hinner (c 1)
  replace hq : ∀ z, fundamentalGroupMulEquivOfPath q (map fc (c 1) z) = z :=
    fun z => (hq z).symm
  -- the conjugating element commutes with the circle, so dies on filling the point
  set d := fromPath (Path.Homotopic.Quotient.mk (k.symm.trans q))
  have hcomm : Commute d γ := by
    have h1 : MulAut.conj d γ = γ := by
      rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      conv_lhs => rw [← hk, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
      exact hq γ
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hιγ : map ι (c 1) γ = 1 := by
    let i : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun z => r • circlePlane z, continuous_circlePlane.const_smul r⟩
    refine (FundamentalGroup.map_comp_apply ι c 1 _).symm.trans ?_
    refine (FundamentalGroup.map_comp_apply (⟨e, he.continuous⟩ : C(_, X)) i 1 _).trans ?_
    exact (congrArg (map _ _) (Subsingleton.elim _ 1)).trans (map_one _)
  have hιd : map ι (c 1) d = 1 := by
    have := hfree (c 1)
    have := htf (ι (c 1))
    obtain ⟨d₀, ⟨m, hm⟩, ⟨n, hn⟩⟩ := Canon.inCyclic_of_commute_of_isFreeGroup hcomm
    simp only at hm hn
    have hn0 : n ≠ 0 := fun h => hγ (by rw [← hn, h, zpow_zero])
    have h0 : map ι (c 1) d₀ = 1 := by
      refine (IsMulTorsionFree.zpow_eq_one_iff_left hn0).1 ?_
      rw [← map_zpow, hn, hιγ]
    rw [← hm, map_zpow, h0, one_zpow]
  have hfι : (f : C(X, X)).comp ι = ι.comp fc :=
    ContinuousMap.ext fun z => (hf' z).symm
  have hX : ∀ b, fundamentalGroupMulEquivOfPath ((k.map ι.continuous).cast (hf' (c 1)).symm rfl)
      (map (f : C(X, X)) (c 1) b) = b := fun b => by
    obtain ⟨b, rfl⟩ := hsurj (c 1) b
    refine (congrArg (fundamentalGroupMulEquivOfPath _)
      (FundamentalGroup.map_comp_apply (f : C(X, X)) ι (c 1) b).symm).trans ?_
    refine (FundamentalGroup.mulEquivOfPath_map_congr (z := ι (c 1)) hfι
      (k.map ι.continuous) _ b).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath _)
      (FundamentalGroup.map_comp_apply ι fc (c 1) b)).trans ?_
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι k _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (map ι (c 1)) (hq b))
    conv_rhs => rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply k
      (map fc (c 1) b), ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul,
      map_inv, hιd, one_mul, inv_one, mul_one]
  -- move the base point to the centre along a radius
  let w : Path (r • circlePlane 1) (0 : EuclideanSpace ℝ (Fin 2)) := Path.segment _ _
  have hwρ : ∀ t, ‖w t‖ < ρ := fun t => mem_ball_zero_iff.1 <| (convex_ball 0 ρ).segment_subset
    (mem_ball_zero_iff.2 (hru 1)) (mem_ball_self hρ)
    (Path.range_segment _ (0 : EuclideanSpace ℝ (Fin 2)) ▸ mem_range_self t)
  have hwc : Continuous fun t => E.symm (f (e (w t))) :=
    E.continuousOn_symm.comp_continuous (f.continuous.comp (he.continuous.comp w.continuous))
      fun t => by
        obtain ⟨v, hv⟩ := hρE (mem_ball_zero_iff.2 (hwρ t))
        rw [show f (e (w t)) = e v from hv.symm]
        exact E.map_source (mem_univ v)
  let w' : Path (E.symm (f (e (r • circlePlane 1)))) 0 :=
    { toFun := fun t => E.symm (f (e (w t)))
      continuous_toFun := hwc
      source' := by rw [w.source]
      target' := by rw [w.target, hE0] }
  let R : Path (ι (c 1)) (e 0) := w.map he.continuous
  obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath R).surjective a
  refine Eq.trans ?_ (congrArg (fundamentalGroupMulEquivOfPath R) (hX b))
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  refine DFunLike.congr_fun (FundamentalGroup.fundamentalGroupMulEquivOfPath_congr ?_) _
  let k₀ : Path (E.symm (f (e (r • circlePlane 1)))) (r • circlePlane 1) :=
    ((H.evalAt 1).map continuous_subtype_val).cast (hFu 1).symm rfl
  have hplane : ((w'.trans (Path.refl 0)).map he.continuous).Homotopic
      ((k₀.trans w).map he.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map ⟨e, he.continuous⟩
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) hplane
  · simp only [Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs
    · exact (heE _ (hwρ _)).symm
    · rfl
  · simp only [Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs <;> rfl

end Surface
