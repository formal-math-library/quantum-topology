import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeLoopDegree
import Canon.Other.Proofs.Lemmas.Topology.SphereLoopClasses

/-!
# The degree of a loop of a sphere in homology

Modulo the chains missing the centre, a cycle of the sphere with collapsed cube is a multiple of
the chain of the identity loop, and the chain of a loop is the multiple by the exponent of its
class as a power of the identity. So loops are homotopic exactly when their chains differ by a
null chain, and the classes of the loops are all the classes of the cycles: the Hurewicz map of
the sphere is bijective.

## Main statements

* `Canon.CubeLoop.exists_degree`: exponent and multiplier agree.
* `Canon.CubeLoop.homotopic_iff_isNullAway_sub`: injectivity of the Hurewicz map.
* `Canon.CubeLoop.existsUnique_isNullAway_sub_zsmul`: the local homology at the centre is `ℤ`.
* `Canon.CubeLoop.exists_loop_of_isCycleAway`: surjectivity of the Hurewicz map.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy Module

namespace Canon

namespace CubeLoop

open LinkHomology

variable {M : ℕ}

/-- Modulo the chains missing the centre of the cube, the cycles are the multiples of its chain. -/
theorem exists_isNullAway_sub_zsmul_cubeChain {z : singularChains (Fin (M + 1) → ℝ) (M + 1)}
    (hz : IsCycleAway {cubeCenter (M + 1)} z) :
    ∃ m : ℤ, IsNullAway {cubeCenter (M + 1)} (z - m • cubeChain (M + 1)) := by
  let e : EuclideanSpace ℝ (Fin (M + 1)) ≃ₜ (Fin (M + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (M + 1)) ℝ).toHomeomorph
  let f : C(EuclideanSpace ℝ (Fin (M + 1)), Fin (M + 1) → ℝ) := ⟨e, e.continuous⟩
  let b : C(Fin (M + 1) → ℝ, EuclideanSpace ℝ (Fin (M + 1))) := ⟨e.symm, e.symm.continuous⟩
  have hfb : f.comp b = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
  let x := b (cubeCenter (M + 1))
  have hf : MapsTo f ({x}ᶜ) ({cubeCenter (M + 1)}ᶜ) := fun y hy h =>
    hy ((e.symm_apply_apply y).symm.trans (congrArg e.symm h))
  have hb : MapsTo b ({cubeCenter (M + 1)}ᶜ) ({x}ᶜ) := fun y hy h => hy (e.symm.injective h)
  obtain ⟨g, hg, hgen⟩ :=
    exists_forall_isNullAway_zsmul_sub (m := M) finrank_euclideanSpace_fin x
  have key : ∀ w, IsCycleAway {cubeCenter (M + 1)} w → ∃ k : ℤ,
      IsNullAway {cubeCenter (M + 1)} (w - k • pushChain f (M + 1) g) := fun w hw => by
    obtain ⟨k, hk⟩ := hgen _ (hw.pushChain b hb)
    refine ⟨k, ?_⟩
    have h := hk.pushChain f hf
    rwa [map_sub, map_zsmul, ← pushChain_comp, hfb, pushChain_id] at h
  obtain ⟨u, hu⟩ := key _ (isCycleAway_cubeChain_center _)
  have hu' : u ∣ 1 := dvd_of_isNullAway_cubeChain_sub (M + 1) 1 u _ (hg.pushChain f hf)
    (by rwa [one_zsmul])
  have huu : u * u = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hu') with rfl | rfl <;> norm_num
  obtain ⟨k, hk⟩ := key z hz
  refine ⟨k * u, ?_⟩
  have h := hk.sub (hu.zsmul (k * u))
  rw [zsmul_sub, ← mul_zsmul, mul_assoc, huu, mul_one, show ∀ a b c : singularChains
    (Fin (M + 1) → ℝ) (M + 1), a - b - (c - b) = a - c from fun a b c => by abel] at h
  exact h

/-- Modulo the chains missing the centre of the sphere with collapsed cube, the cycles are the
multiples of the chain of the identity loop, each of one multiplier. -/
theorem existsUnique_isNullAway_sub_zsmul {z : singularChains (SphereWedge (M + 1) Unit) (M + 1)}
    (hz : IsCycleAway {centre (M + 1)} z) :
    ∃! m : ℤ, IsNullAway {centre (M + 1)} (z - m • loopChain (identityLoop (M + 1))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      IsNullAway {centre (M + 1)} (z - m • loopChain (identityLoop (M + 1))) := by
    let N := M + 1
    have := (sphereWedgeHomeomorphSphere N).symm.t2Space
    let U : Set (SphereWedge N Unit) := {SphereWedge.base}ᶜ
    have hcU : ({centre N} : Set (SphereWedge N Unit)) ⊆ interior U := by
      rw [isOpen_compl_singleton.interior_eq, singleton_subset_iff]
      exact (base_ne_centre N).symm
    obtain ⟨w, hw, hww⟩ := exists_pushChain_isNullAway_sub isClosed_singleton hcU hz
    have hne : ∀ x : U, sphereWedgeHomeomorphOnePoint N x.1 ∈
        range ((↑) : (Fin N → ℝ) → OnePoint _) := fun x =>
      OnePoint.ne_infty_iff_exists.1 fun he =>
        x.2 ((sphereWedgeHomeomorphOnePoint N).injective he)
    let c := (OnePoint.isOpenEmbedding_coe (X := Fin N → ℝ)).isEmbedding.toHomeomorph
    let back : C(U, Fin N → ℝ) :=
      ⟨fun x i => (toCube (c.symm ⟨_, hne x⟩) i : ℝ), continuous_pi fun i =>
        continuous_subtype_val.comp ((continuous_apply i).comp (continuous_toCube.comp
          (c.symm.continuous.comp (((sphereWedgeHomeomorphOnePoint N).continuous.comp
            continuous_subtype_val).subtype_mk hne))))⟩
    have hback : (extend (identityLoop N)).comp back = subtypeInclusion U :=
      ContinuousMap.ext fun x => by
      show SphereWedge.mk () (toUnitCube N (back x)) = x.1
      rw [show toUnitCube N (back x) = (toCube (c.symm ⟨_, hne x⟩) : Fin N → I) from
        funext fun i => projIcc_val zero_le_one _]
      refine (sphereWedgeHomeomorphOnePoint N).injective ?_
      show cubeToOnePoint (toCube (c.symm ⟨_, hne x⟩)) = _
      rw [cubeToOnePoint, dif_pos (toCube_mem (c.symm ⟨_, hne x⟩)), ofCube_toCube]
      exact congrArg Subtype.val (c.apply_symm_apply ⟨_, hne x⟩)
    have hout : MapsTo (extend (identityLoop N)) ({cubeCenter N}ᶜ) ({centre N}ᶜ) :=
      fun y hy he => by
      refine hy (funext fun i => ?_)
      have hm := mem_interior_of_extend_eq_centre (show extend _ y = centre N from he)
      rw [← coe_toUnitCube ⟨fun j => (hm j).1.le, fun j => (hm j).2.le⟩ i,
        congrFun (mk_eq_centre_iff.1 he) i]
      rfl
    have hbm : MapsTo back (((↑) : U → SphereWedge N Unit) ⁻¹' {centre N})ᶜ ({cubeCenter N}ᶜ) :=
      fun x hx he => hx <| by
        show x.1 = centre N
        rw [show x.1 = extend (identityLoop N) (back x) from (DFunLike.congr_fun hback x).symm,
          show back x = cubeCenter N from he]
        exact congrArg (SphereWedge.mk ()) (funext fun i =>
          Subtype.ext (coe_toUnitCube ⟨fun j => by norm_num [cubeCenter],
            fun j => by norm_num [cubeCenter]⟩ i))
    obtain ⟨m, hm⟩ := exists_isNullAway_sub_zsmul_cubeChain (hw.pushChain back hbm)
    refine ⟨m, ?_⟩
    have h := hm.pushChain (extend (identityLoop N)) hout
    rw [map_sub, map_zsmul, ← pushChain_comp, hback] at h
    have h' := hww.add h
    rwa [sub_add_sub_cancel] at h'
  refine ⟨m, hm, fun m' hm' => sub_eq_zero.1 (eq_zero_of_isNullAway (N := M + 1) ?_)⟩
  have := hm.sub hm'
  rw [show ∀ a b c : singularChains (SphereWedge (M + 1) Unit) (M + 1), a - b - (a - c) = c - b
    from fun a b c => by abel, sub_eq_add_neg, ← sub_zsmul] at this
  exact this

/-- The chain of a loop in the class of a power of the identity is that multiple of the chain of
the identity up to a null chain. -/
theorem isNullAway_sub_zsmul_of_loopClass_eq
    {f : Ω^ (Fin (M + 1)) (SphereWedge (M + 1) Unit) SphereWedge.base} {m : ℤ}
    (hm : loopClass f = loopClass (identityLoop (M + 1)) ^ m) :
    IsNullAway {centre (M + 1)} (loopChain f - m • loopChain (identityLoop (M + 1))) := by
  let H : AddSubgroup (singularChains (SphereWedge (M + 1) Unit) (M + 1)) :=
    { carrier := {z | IsNullAway {centre (M + 1)} z}
      zero_mem' := isNullAway_of_mem (zero_mem _)
      add_mem' := IsNullAway.add
      neg_mem' := IsNullAway.neg }
  let cls := QuotientAddGroup.mk' H
  let ψ : HomotopyGroup.Pi (M + 1) (SphereWedge (M + 1) Unit) SphereWedge.base →*
      Multiplicative (singularChains (SphereWedge (M + 1) Unit) (M + 1) ⧸ H) :=
    MonoidHom.mk' (Quotient.lift (fun g => Multiplicative.ofAdd (cls (loopChain g))) fun a b h =>
      congrArg Multiplicative.ofAdd
        ((QuotientAddGroup.eq_iff_sub_mem.2 (isNullAway_loopChain_sub h)).symm)) fun a b => by
      induction a using Quotient.inductionOn with
      | _ p =>
        induction b using Quotient.inductionOn with
        | _ q =>
          refine (congrArg _ (HomotopyGroup.mul_spec (i := (0 : Fin (M + 1))) (p := p)
            (q := q))).trans ?_
          show Multiplicative.ofAdd (cls (loopChain _)) =
            Multiplicative.ofAdd (cls (loopChain p) + cls (loopChain q))
          exact congrArg Multiplicative.ofAdd
            ((QuotientAddGroup.eq_iff_sub_mem.2 (isNullAway_loopChain_transAt 0 q p)).trans
              ((map_add cls _ _).trans (add_comm _ _)))
  have h := congrArg Multiplicative.toAdd ((congrArg ψ hm).trans (map_zpow ψ _ m))
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (h.trans (map_zsmul cls m (loopChain (identityLoop (M + 1)))).symm)

/-- The class of a loop is the power of the identity whose exponent is the multiplier of its
chain. -/
theorem exists_degree (f : Ω^ (Fin (M + 1)) (SphereWedge (M + 1) Unit) SphereWedge.base) :
    ∃ m : ℤ, loopClass f = loopClass (identityLoop (M + 1)) ^ m ∧
      IsNullAway {centre (M + 1)} (loopChain f - m • loopChain (identityLoop (M + 1))) := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (mem_identityPowers f)
  exact ⟨m, hm.symm, isNullAway_sub_zsmul_of_loopClass_eq hm.symm⟩

/-- Loops are homotopic exactly when their chains differ by a null chain. -/
theorem homotopic_iff_isNullAway_sub
    {f g : Ω^ (Fin (M + 1)) (SphereWedge (M + 1) Unit) SphereWedge.base} :
    GenLoop.Homotopic f g ↔ IsNullAway {centre (M + 1)} (loopChain g - loopChain f) := by
  refine ⟨isNullAway_loopChain_sub, fun h => ?_⟩
  obtain ⟨a, ha, hfa⟩ := exists_degree f
  obtain ⟨b, hb, hgb⟩ := exists_degree g
  have := (hfa.sub hgb).add h
  rw [show ∀ p q r s : singularChains (SphereWedge (M + 1) Unit) (M + 1),
    p - q - (r - s) + (r - p) = s - q from fun p q r s => by abel, sub_eq_add_neg, ← sub_zsmul]
      at this
  rw [← sub_eq_zero.1 (eq_zero_of_isNullAway this)] at ha
  exact Quotient.exact (ha.trans hb.symm)

/-- Every cycle is the chain of a loop up to a null chain. -/
theorem exists_loop_of_isCycleAway {z : singularChains (SphereWedge (M + 1) Unit) (M + 1)}
    (hz : IsCycleAway {centre (M + 1)} z) :
    ∃ f : Ω^ (Fin (M + 1)) (SphereWedge (M + 1) Unit) SphereWedge.base,
      IsNullAway {centre (M + 1)} (z - loopChain f) := by
  obtain ⟨m, hm, -⟩ := existsUnique_isNullAway_sub_zsmul hz
  obtain ⟨f, hf⟩ := Quotient.exists_rep (loopClass (identityLoop (M + 1)) ^ m)
  refine ⟨f, ?_⟩
  have := hm.sub (isNullAway_sub_zsmul_of_loopClass_eq hf)
  rwa [show ∀ p q r : singularChains (SphereWedge (M + 1) Unit) (M + 1),
    p - q - (r - q) = p - r from fun p q r => by abel] at this

end CubeLoop

end Canon

end
