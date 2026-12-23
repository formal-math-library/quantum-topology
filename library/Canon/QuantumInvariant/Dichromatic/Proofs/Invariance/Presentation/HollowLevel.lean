/-
The level of a node cut inside a hollow ball as surgery on round circles.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HoleSolid
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.RoundCircles

/-!
# The level inside a hollow ball

Let the cut of a node read as `HollowCut.cutFun` in orientation preserving coordinates.  Then its
level is surgery with framings zero on the circles `{w = c i / ρ}`, in any rotated position with
the pole off their tubes.  Outside the holes the surgery map is the coordinate map at the scale
`ρ`.

## Main results

* `HandleCalculus.isCircleSystem_of_isCutData`
* `HandleCalculus.exists_isSurgeryGluing_holeMap`
* `HandleCalculus.exists_isSurgeryGluing_of_cutFun`
-/

noncomputable section

open Set Function Filter Module Metric
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree toSphereThree unitPoint IsPositiveFrame)
open Kirby Kirby.Straightening
open HandleCalculus.Cerf (squash)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The bump is a profile of a hole. -/
theorem isHoleProfile_bump {μ ν : ℝ} (hμ : 0 < μ) (h : μ < ν) :
    IsHoleProfile (bump μ ν) ν μ where
  contDiff := HollowCut.contDiff_bump
  pos := hμ
  lt := h
  eq_zero _ hx := HollowCut.bump_eq_zero hx
  eq_one := HollowCut.bump_self h
  one_lt _ _ hx := HollowCut.one_lt_bump h hx
  lt_one x hx := by
    rcases lt_or_ge x ν with hν | hν
    · rw [HollowCut.bump_eq_exp h hν, Real.exp_lt_one_iff, sub_neg]
      exact inv_strictAnti₀ (sub_pos.2 hν) (by linarith)
    · rw [HollowCut.bump_eq_zero hν]; exact one_pos
  deriv_neg := by
    rw [HollowCut.hasDerivAt_bump.deriv, HollowCut.bump_self h, mul_one, neg_lt_zero]
    exact pow_pos (inv_pos.2 (sub_pos.2 h)) 2

variable {n : ℕ} {c : Fin n → ℂ} {ε μ ν ρ : ℝ}

/-- The radii of a cut give a system of holes. -/
theorem isHoleSystem_of_isCutData (h : IsCutData c ε μ ν ρ) : IsHoleSystem c ν ρ :=
  ⟨h.nu_pos, h.norm_add_lt, h.separated⟩

/-- The scaled centres with the pole off the holes give a system of circles. -/
theorem isCircleSystem_of_isCutData (h : IsCutData c ε μ ν ρ) {A : E4 ≃ₗᵢ[ℝ] E4}
    (hp : ∀ i, ν ≤ ‖ρ • poleCoord A - c i‖ ^ 2) :
    IsCircleSystem A (fun i => ρ⁻¹ • c i) (√ν / ρ) where
  pos := div_pos (Real.sqrt_pos.2 h.nu_pos) h.pos
  norm_add_lt i := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_eq_div, ← add_div,
      div_lt_one h.pos]
    exact h.norm_add_lt i
  sep i j hij := by
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_eq_div,
      mul_div_assoc', div_lt_div_iff_of_pos_right h.pos]
    exact h.separated i j hij
  le_pole i := by
    have e : poleCoord A - ρ⁻¹ • c i = ρ⁻¹ • (ρ • poleCoord A - c i) := by
      rw [smul_sub, inv_smul_smul₀ h.pos.ne']
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_eq_div,
      div_le_div_iff_of_pos_right h.pos]
    exact (Real.sqrt_le_left (norm_nonneg _)).2 (hp i)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

section Lift

variable {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M} (h : IsLevelCopy N o Y j) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H P]

include h

/-- A point of the level is reached by the inverse of a copy. -/
theorem IsLevelCopy.apply_invFun [Nonempty Y.carrier] {x : M} (hx : x ∈ N.level) :
    j (invFun j x) = x :=
  invFun_eq (h.2.2.1.symm ▸ hx : x ∈ range j)

/-- A map that is smooth on a set and sends it into the level is smooth there in every copy. -/
theorem IsLevelCopy.contMDiffOn_invFun [Nonempty Y.carrier] (hN : N.IsRegular) {f : P → M}
    {s : Set P} (hf : ContMDiffOn J (𝓡 4) ∞ f s) (hmem : MapsTo f s N.level) :
    ContMDiffOn J (𝓡 3) ∞ (invFun j ∘ f) s := by
  have hr := isRegularZeroSet_cut hN
  let _ := hr.chartedSpace
  have := hr.isManifold
  obtain ⟨G, hG⟩ := h.exists_diffeomorph_zeroSet hN
  have h₀ : ContMDiffOn J (𝓡 3) ∞ (fun p => G (invFun j (f p))) s :=
    hr.contMDiffOn_of_comp_val (hf.congr fun p hp => by
      show (G (invFun j (f p)) : M) = f p
      rw [hG, h.apply_invFun (hmem hp)])
  refine (G.symm.contMDiff.comp_contMDiffOn h₀).congr fun p _ => ?_
  exact (G.symm_apply_apply _).symm

end Lift

variable {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M}

/-- A frame of the level that, after an upward vector, is positive in the coordinates `g` is
positive in the copy. -/
theorem IsLevelCopy.isPositiveFrame (hj : IsLevelCopy N o Y j) {g : E4 → M} {p : E4}
    {y : Y.carrier} (hy : j y = g p) (hgo : (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (v : Fin 4 → E4) (hv : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v)
    (hup : (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (g p) (mfderiv (𝓡 4) (𝓡 4) g p (v 0)))
    (b : Fin (finrank ℝ E3) → TangentSpace (𝓡 3) y)
    (hb : ∀ i, mfderiv (𝓡 3) (𝓡 4) j y (b i) =
      mfderiv (𝓡 4) (𝓡 4) g p (v (Fin.cast finrank_euclideanSpace_fin i).succ)) :
    IsPositiveFrame (Y.orientation.orient y) b := by
  obtain ⟨hrk, hor⟩ := hj.2.2.2.2
  obtain ⟨T, hT, hTo⟩ := hgo
  let T' : E4 ≃ₗ[ℝ] E4 := T
  let e4 : finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  let std : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr e4.symm)
  have hdet : 0 < std.det (fun k => v (Fin.cast e4 k)) := by
    rw [Basis.det_reindex]
    convert hv using 3
    funext k
    simp
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det std).2 hdet.ne'.isUnit
  let w : Basis (Fin (finrank ℝ E4)) ℝ E4 := Basis.mk hli hsp.ge
  have hw : std.orientation = w.orientation := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact hdet
  let c' : Basis (Fin (finrank ℝ E4)) ℝ E4 := (w.map T').reindex (finCongr T'.finrank_eq)
  have hT' : ∀ u : E4, T' u = mfderiv (𝓡 4) (𝓡 4) g p u := hT
  have hc : ∀ k, c' k = mfderiv (𝓡 4) (𝓡 4) g p (v (Fin.cast e4 k)) := fun k => by
    refine Eq.trans ?_ (hT' _)
    simp [c', w, finCongr]
  have hco : c'.orientation = o.toFun (g p) := by
    rw [← hTo, Basis.orientation_reindex, Basis.orientation_map, ← hw]
    have hstd : std.orientation = (Manifold.Orientation.euclidean 4).toFun p :=
      Basis.orientation_reindex _ _
    rw [hstd]
    rfl
  let b' : Fin (finrank ℝ E3) → E3 := b
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  have hcs : ∀ i : Fin (finrank ℝ E3), Dj (b' i) = c' (Fin.cast hrk i.succ) := fun i => by
    refine (hb i).trans (Eq.trans ?_ (hc _).symm)
    congr 2
  have hbli : LinearIndependent ℝ b' := by
    refine LinearIndependent.of_comp Dj.toLinearMap ?_
    have hli' : LinearIndependent ℝ fun i : Fin (finrank ℝ E3) =>
        c' (Fin.cast hrk i.succ) :=
      c'.linearIndependent.comp _ fun i i' e => Fin.succ_injective _ (Fin.cast_injective _ e)
    rwa [show Dj.toLinearMap ∘ b' = fun i => c' (Fin.cast hrk i.succ) from funext hcs]
  let B : Basis (Fin (finrank ℝ E3)) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank' b' hbli (by simp)
  have hB : ∀ i, B i = b' i := fun i => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hup' : (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y) (c' (Fin.cast hrk 0)) := by
    rw [hy]
    refine lt_of_lt_of_eq hup (congrArg _ (Eq.trans ?_ (hc _).symm))
    congr 2
  have key := hor y B c' hup' fun i => (hcs i).symm.trans (congrArg Dj (hB i).symm)
  have hco' : c'.orientation = o.toFun (j y) := by
    rw [hco, hy]
  have := key.2 hco'
  have hpos := (Canon.isPositiveFrame_basis_iff (E := E3) (Y.orientation.orient y) B).2 this.symm
  rw [show (B : Fin (finrank ℝ E3) → E3) = b' from funext hB] at hpos
  exact hpos

variable {g : E4 → M} {A : E4 ≃ₗᵢ[ℝ] E4}

/-- The level of a node whose cut reads as the cut inside a hollow ball is surgery with framings
zero on the rotated circles over the scaled centres; off the circles the surgery map is the map
onto the cut at the scale `ρ` of any given change of the radii. -/
theorem exists_isSurgeryGluing_holeMap (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    (h : IsCutData c ε μ ν ρ) (hinj : InjOn g {p | cutFun c μ ν ρ p = 0})
    (hg : ∀ p, cutFun c μ ν ρ p = 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g p)
    (hgo : ∀ p, cutFun c μ ν ρ p = 0 → (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (hlevel : N.level = g '' {p | cutFun c μ ν ρ p = 0})
    (hcut : ∀ p, cutFun c μ ν ρ p = 0 → N.cut ∘ g =ᶠ[𝓝 p] cutFun c μ ν ρ)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (hp : ∀ i, ν ≤ ‖ρ • poleCoord A - c i‖ ^ 2) {α β m : ℝ → ℝ}
    (hα : IsRadialChange (bump μ ν) ν μ α β m) :
    ∃ (ψ : SphereThree → Y.carrier) (σ : Fin n → ℝ × ℂ → Y.carrier),
      (roundFramedLink (isCircleSystem_of_isCutData h hp)).toLink.IsSurgeryGluing Y.orientation
        (roundTube A (fun i => ρ⁻¹ • c i) (√ν / ρ)) ψ σ ∧
      ∀ q ∉ (roundFramedLink (isCircleSystem_of_isCutData h hp)).toLink.sphereImage,
        j (ψ q) = g (holeMap (bump μ ν) α c ν ρ (ρ • A.symm q.1)) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set hC := isCircleSystem_of_isCutData h hp
  have hc := isHoleSystem_of_isCutData h
  have hb := isHoleProfile_bump ((sq_nonneg ε).trans_lt h.sq_lt) h.lt
  set φ := holeMap (bump μ ν) α c ν ρ
  set S : SphereThree → E4 := fun q => ρ • A.symm q.1 with hS
  set L := (roundFramedLink hC).toLink
  have hsec : ∀ x : E4, secondCoord (ρ • x) = ρ • secondCoord x := fun x => by
    apply Complex.ext <;> simp [secondCoord]
  have hSn : ∀ q, ‖S q‖ = ρ := fun q => by
    simp [hS, norm_smul, abs_of_pos h.pos]
  have hSU : ∀ q, q ∈ L.sphereImageᶜ ↔ S q ∈ offDiscs c := fun q => by
    rw [mem_compl_iff, mem_sphereImage_roundFramedLink_iff]
    simp only [offDiscs, mem_ofPred_eq, hS, hsec, not_exists, sq_pos_iff, ne_eq, norm_eq_zero,
      sub_eq_zero, eq_inv_smul_iff₀ h.pos.ne']
  have hzero : ∀ q ∈ L.sphereImageᶜ, cutFun c μ ν ρ (φ (S q)) = 0 := fun q hq => by
    rw [cutFun_holeMap hc hb hα ((hSU q).1 hq), hSn, sub_self, mul_zero]
  have hpoleU : Canon.SphereThree.northPole ∈ L.sphereImageᶜ := by
    refine (hSU _).2 fun i => ?_
    rw [hS, hsec]
    exact h.nu_pos.trans_le (hp i)
  have hne : Nonempty Y.carrier := by
    obtain ⟨y, -⟩ : g (φ (S Canon.SphereThree.northPole)) ∈ range j :=
      hj.2.2.1.symm ▸ hlevel.symm ▸ mem_image_of_mem g (hzero _ hpoleU)
    exact ⟨y⟩
  have hopen : IsOpen L.sphereImageᶜ := L.isClosed_sphereImage.isOpen_compl
  -- the exterior map
  set Φ : SphereThree → M := g ∘ φ ∘ S with hΦ
  set ψ : SphereThree → Y.carrier := invFun j ∘ Φ
  have hΦmem : MapsTo Φ L.sphereImageᶜ N.level := fun q hq =>
    hlevel.symm ▸ mem_image_of_mem g (hzero q hq)
  have hjψ : ∀ q ∈ L.sphereImageᶜ, j (ψ q) = Φ q := fun q hq => hj.apply_invFun (hΦmem hq)
  let Sl : E4 →L[ℝ] E4 := ρ • (A.symm.toContinuousLinearEquiv : E4 →L[ℝ] E4)
  have hSs : ContMDiff (𝓡 3) (𝓡 4) ∞ S :=
    Sl.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hφ : ∀ q ∈ L.sphereImageᶜ, ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ (S q) := fun q hq =>
    (contDiffAt_holeMap hc hb hα ((hSU q).1 hq)).contMDiffAt
  have hΦs : ContMDiffOn (𝓡 3) (𝓡 4) ∞ Φ L.sphereImageᶜ := fun q hq =>
    (((hg _ (hzero q hq)).contMDiffAt.comp q
      ((hφ q hq).comp q (hSs q)))).contMDiffWithinAt
  have hψs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ L.sphereImageᶜ :=
    hj.contMDiffOn_invFun hN hΦs hΦmem
  have hψd : ∀ q ∈ L.sphereImageᶜ, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ q) := fun q hq => by
    refine hj.bijective_mfderiv finrank_euclideanSpace_fin
      (((hψs.contMDiffAt (hopen.mem_nhds hq))).mdifferentiableAt (by simp))
      (eventually_of_mem (hopen.mem_nhds hq) hjψ) ?_
    rw [hΦ, mfderiv_comp q ((hg _ (hzero q hq)).mdifferentiableAt (by simp))
      (((hφ q hq).comp q (hSs q)).mdifferentiableAt (by simp)),
      mfderiv_comp q ((hφ q hq).mdifferentiableAt (by simp)) ((hSs q).mdifferentiableAt (by simp))]
    refine ((hg _ (hzero q hq)).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
    rw [mfderiv_eq_fderiv]
    refine (fderiv_holeMap_injective hc hb hα ((hSU q).1 hq)).comp ?_
    have hcomp := mfderiv_comp q (Sl.differentiableAt.mdifferentiableAt)
      ((contMDiff_coe_sphere (m := ∞) (E := E4) (n := 3)).mdifferentiableAt (by simp) (x := q))
    rw [mfderiv_eq_fderiv, Sl.fderiv] at hcomp
    rw [show S = Sl ∘ (Subtype.val : SphereThree → E4) from rfl, hcomp]
    exact ((smul_right_injective E4 h.pos.ne').comp A.symm.injective).comp
      (injective_mvfderiv_subtypeVal_sphere q)
  -- the solid tori
  set solid : Fin n → ℝ × ℂ → M := fun i => g ∘ holeSolid α m c ν ρ i
  set σ : Fin n → ℝ × ℂ → Y.carrier := fun i => invFun j ∘ solid i
  have hsz : ∀ i p, cutFun c μ ν ρ (holeSolid α m c ν ρ i p) = 0 := cutFun_holeSolid hc hb hα
  have hsmem : ∀ i p, solid i p ∈ N.level := fun i p =>
    hlevel.symm ▸ mem_image_of_mem g (hsz i p)
  have hjσ : ∀ i p, j (σ i p) = solid i p := fun i p => hj.apply_invFun (hsmem i p)
  have hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (holeSolid α m c ν ρ i) := fun i =>
    (contDiff_holeSolid hc hb hα i).contMDiff
  have hσs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) := fun i =>
    contMDiffOn_univ.1 (hj.contMDiffOn_invFun hN (fun p _ =>
      ((hg _ (hsz i p)).contMDiffAt.comp p (hhs i p)).contMDiffWithinAt) fun p _ => hsmem i p)
  refine ⟨ψ, σ,
    { tubes := (hasTubeFramings_roundTube hC).1
      exterior_localDiffeomorph := ?_
      exterior_injective := ?_
      exterior_oriented := ?_
      solid_localDiffeomorph := ?_
      solid_periodic := ?_
      gluing := ?_
      core_eq_imp := ?_
      core_notMem := ?_
      cover := ?_ }, fun q hq => ?_⟩
  · exact fun q hq => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hopen.mem_nhds hq) fun z hz =>
        hψs.contMDiffAt (hopen.mem_nhds hz)) (hψd q hq)
  · intro q hq q' hq' e
    have e1 := congrArg j e
    rw [hjψ q hq, hjψ q' hq'] at e1
    have e2 := holeMap_injOn hc hb hα ((hSU q).1 hq) ((hSU q').1 hq')
      (hinj (hzero q hq) (hzero q' hq') e1)
    exact Subtype.ext (A.symm.injective (smul_right_injective E4 h.pos.ne' e2))
  · intro x hx
    set q := toSphereThree x
    have hq : q ∈ L.sphereImageᶜ := fun ⟨x', hx', e⟩ => hx (Canon.toSphereThree_injective e ▸ hx')
    set s := S q
    let T : E4 →L[ℝ] E4 := (fderiv ℝ φ s).comp Sl
    let e : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
    let D : E3 →L[ℝ] E4 := fderiv ℝ (fun y => (toSphereThree y : E4)) x
    let v : Fin 4 → E4 := T ∘ Fin.cons q.1 fun l => D (e l)
    have hψx : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) x :=
      ((hψs.contMDiffAt (hopen.mem_nhds hq)).comp x (Canon.contMDiff_toSphereThree x))
        |>.mdifferentiableAt (by simp)
    refine hj.isPositiveFrame (hjψ q hq) (hgo _ (hzero q hq)) v ?_ ?_ _ fun i => ?_
    · have hv : v = T.toLinearMap ∘ Fin.cons q.1 fun l => D (e l) := rfl
      rw [hv, Basis.det_comp]
      refine mul_pos ?_ ?_
      · have hA' : 0 < LinearMap.det (A.symm.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
          have := LinearEquiv.det_mul_det_symm (M := E4) A.toLinearEquiv
          exact pos_of_mul_pos_right (this ▸ one_pos) hA.le
        show 0 < LinearMap.det ((fderiv ℝ φ s).toLinearMap ∘ₗ
          (ρ • (A.symm.toLinearEquiv : E4 →ₗ[ℝ] E4)))
        rw [LinearMap.det_comp, LinearMap.det_smul]
        exact mul_pos (det_fderiv_holeMap_pos hc hb hα ((hSU q).1 hq))
          (mul_pos (pow_pos h.pos _) hA')
      · have hd := (Manifold.preservesAt_euclidean_sphereOrientation_iff 3
          (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))).1 (Knot.preserves_stereoInv x)
        rwa [← Knot.toSphereThree_eq_stereoInv] at hd
    · have hcomp : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (g (φ s))
          (mfderiv (𝓡 4) (𝓡 4) g (φ s) (v 0)) = fderiv ℝ (cutFun c μ ν ρ) (φ s) (v 0) := by
        have h1 := mfderiv_comp (φ s) (hN.contMDiff_cut.mdifferentiableAt (by simp))
          ((hg _ (hzero q hq)).mdifferentiableAt (by simp))
        rw [(hcut _ (hzero q hq)).mfderiv_eq, mfderiv_eq_fderiv] at h1
        exact (congrArg (fun D : E4 →L[ℝ] ℝ => D (v 0)) h1).symm
      refine lt_of_lt_of_eq ?_ hcomp.symm
      have h2 := fderiv_cutFun_holeMap_self_pos hc hb hα ((hSU q).1 hq) (hSn q) h.pos
      change 0 < fderiv ℝ (cutFun c μ ν ρ ∘ φ) s s at h2
      rw [fderiv_comp s (HollowCut.contDiff_cutFun.differentiable (by simp) _)
        ((contDiffAt_holeMap hc hb hα ((hSU q).1 hq)).differentiableAt (by simp))] at h2
      exact h2
    · set k := Fin.cast finrank_euclideanSpace_fin i
      set F : E3 → E4 := φ ∘ Sl ∘ fun y => (toSphereThree y).1 with hF
      have hFd : fderiv ℝ F x (e k) = T (D (e k)) := by
        have hS2 : DifferentiableAt ℝ (fun y => (toSphereThree y).1) x :=
          (contDiff_toSphereThree.differentiable (by simp)) x
        have hS3 : DifferentiableAt ℝ φ (Sl (toSphereThree x).1) :=
          (contDiffAt_holeMap hc hb hα ((hSU q).1 hq)).differentiableAt (by simp)
        rw [hF, fderiv_comp x hS3 (Sl.differentiableAt.comp x hS2),
          fderiv_comp x Sl.differentiableAt hS2, Sl.fderiv]
        rfl
      have hFm : MDifferentiableAt (𝓡 3) (𝓡 4) F x :=
        ((contDiffAt_holeMap hc hb hα ((hSU q).1 hq)).comp x
          ((Sl.contDiff.comp contDiff_toSphereThree).contDiffAt)).differentiableAt
            (by simp) |>.mdifferentiableAt
      have hev : j ∘ (ψ ∘ toSphereThree) =ᶠ[𝓝 x] g ∘ F :=
        eventually_of_mem ((hopen.preimage Canon.continuous_toSphereThree).mem_nhds hq)
          fun y hy => hjψ _ hy
      have h1 := mfderiv_comp (I := 𝓡 3) x (hj.1.mdifferentiableAt (by simp)) hψx
      rw [hev.mfderiv_eq,
        mfderiv_comp x ((hg _ (hzero q hq)).mdifferentiableAt (by simp)) hFm] at h1
      refine (congrArg (fun D : E3 →L[ℝ] E4 => D (e k)) h1).symm.trans ?_
      show mfderiv (𝓡 4) (𝓡 4) g (F x) (mfderiv (𝓡 3) (𝓡 4) F x (e k)) = _
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun u : E4 => mfderiv (𝓡 4) (𝓡 4) g (F x) u) hFd
  · intro i p
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun z => hσs i z) ?_
    refine hj.bijective_mfderiv (by simp [Module.finrank_prod, Complex.finrank_real_complex])
      ((hσs i).mdifferentiableAt (by simp)) (.of_forall (hjσ i)) ?_
    rw [mfderiv_comp p ((hg _ (hsz i p)).mdifferentiableAt (by simp))
      ((hhs i).mdifferentiableAt (by simp))]
    refine ((hg _ (hsz i p)).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
    rw [mfderiv_eq_fderiv]
    exact fderiv_holeSolid_injective hc hb hα i p
  · exact fun i t z => congrArg (invFun j ∘ g) (holeSolid_add_one i t z)
  · intro (i : Fin n) t u r hr
    have hw : ρ • (ρ⁻¹ • c i + (√ν / ρ) • squash (r * unitPoint t)) =
        c i + √ν • squash (r * unitPoint t) := by
      rw [smul_add, smul_inv_smul₀ h.pos.ne', smul_smul, mul_div_cancel₀ _ h.pos.ne']
    have hpt : S (toSphereThree (roundTube A (fun i => ρ⁻¹ • c i) (√ν / ρ) i
        (u, r * unitPoint t))) =
        join (√(ρ ^ 2 - ‖c i + √ν • squash (r * unitPoint t)‖ ^ 2) • unitPoint u)
          (c i + √ν • squash (r * unitPoint t)) := by
      simp only [hS, hC.toSphereThree_roundTube, A.symm_apply_apply]
      refine ext_coords ?_ ?_
      · have hf : ∀ x : E4, firstCoord (ρ • x) = ρ • firstCoord x := fun x => by
          apply Complex.ext <;> simp [firstCoord]
        rw [hf, firstCoord_overDisc, firstCoord_join, ← hw, norm_smul,
          Real.norm_of_nonneg h.pos.le, mul_pow, ← mul_one_sub, Real.sqrt_mul (sq_nonneg ρ),
          Real.sqrt_sq h.pos.le, mul_smul, ← Complex.real_smul]
      · rw [hsec, secondCoord_overDisc, secondCoord_join, hw]
    show invFun j (g (holeSolid α m c ν ρ i (t, r * unitPoint u))) =
      invFun j (g (φ (S (toSphereThree _))))
    refine congrArg (fun z => invFun j (g z)) ?_
    exact (holeMap_eq_holeSolid hc hb hα i t u hr).symm.trans (congrArg φ hpt.symm)
  · intro (i : Fin n) (i' : Fin n) s t e
    have e1 := congrArg j e
    rw [hjσ, hjσ] at e1
    exact holeSolid_core_eq_imp hc hb hα (hinj (hsz _ _) (hsz _ _) e1)
  · intro (i : Fin n) t
    rintro ⟨q, hq, e⟩
    have e1 := congrArg j e
    rw [hjψ q hq, hjσ] at e1
    have e2 := hinj (hzero q hq) (hsz _ _) e1
    have h1 := lt_norm_sq_holeMap hc hb hα ((hSU q).1 hq) i
    rw [show holeMap (bump μ ν) α c ν ρ (S q) = _ from e2] at h1
    exact h1.ne' (norm_sq_sub_holeSolid_core hc hb hα i t)
  · intro y
    obtain ⟨p, hp0, hpy⟩ : j y ∈ g '' {p | cutFun c μ ν ρ p = 0} :=
      hlevel ▸ hj.2.2.1 ▸ mem_range_self y
    by_cases hall : ∀ i, μ < ‖secondCoord p - c i‖ ^ 2
    · obtain ⟨p', hp', hpp⟩ := exists_holeMap_eq hc hb hα hall
      have hn : ‖p'‖ = ρ := by
        have h0 : cutFun c μ ν ρ p = 0 := hp0
        rw [← hpp, cutFun_holeMap hc hb hα hp'] at h0
        have h1 := (mul_eq_zero.1 h0).resolve_left (holeFactor_pos hc hb hα hp').ne'
        exact (pow_left_inj₀ (norm_nonneg _) h.pos.le two_ne_zero).1 (sub_eq_zero.1 h1)
      let q : SphereThree := ⟨A (ρ⁻¹ • p'), mem_sphere_zero_iff_norm.2 (by
        rw [A.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, hn,
          inv_mul_cancel₀ h.pos.ne'])⟩
      have hSq : S q = p' := by simp [hS, q, smul_inv_smul₀ h.pos.ne']
      have hq : q ∈ L.sphereImageᶜ := (hSU q).2 (hSq ▸ hp')
      exact .inl ⟨q, hq, hj.2.1.injective ((hjψ q hq).trans (by
        show g (φ (S q)) = j y
        rw [hSq, ← hpy, ← hpp]))⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨t, ht⟩ := exists_holeSolid_eq hc hb hα hp0 hi
      exact .inr ⟨i, t, hj.2.1.injective ((hjσ i _).trans (by
        show g (holeSolid α m c ν ρ i (t, 0)) = j y
        rw [ht, hpy]))⟩
  · exact hjψ q hq

/-- The level of a node whose cut reads as the cut inside a hollow ball is surgery with framings
zero on the rotated circles over the scaled centres; outside the holes the surgery map is the
coordinate map at the scale `ρ`. -/
theorem exists_isSurgeryGluing_of_cutFun (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    (h : IsCutData c ε μ ν ρ) (hinj : InjOn g {p | cutFun c μ ν ρ p = 0})
    (hg : ∀ p, cutFun c μ ν ρ p = 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g p)
    (hgo : ∀ p, cutFun c μ ν ρ p = 0 → (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (hlevel : N.level = g '' {p | cutFun c μ ν ρ p = 0})
    (hcut : ∀ p, cutFun c μ ν ρ p = 0 → N.cut ∘ g =ᶠ[𝓝 p] cutFun c μ ν ρ)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (hp : ∀ i, ν ≤ ‖ρ • poleCoord A - c i‖ ^ 2) :
    ∃ (ψ : SphereThree → Y.carrier) (σ : Fin n → ℝ × ℂ → Y.carrier),
      (roundFramedLink (isCircleSystem_of_isCutData h hp)).toLink.IsSurgeryGluing Y.orientation
        (roundTube A (fun i => ρ⁻¹ • c i) (√ν / ρ)) ψ σ ∧
      ∀ q : SphereThree, (∀ i, ν ≤ ‖ρ • secondCoord (A.symm q.1) - c i‖ ^ 2) →
        j (ψ q) = g (ρ • A.symm q.1) := by
  obtain ⟨α, β, m, hα⟩ :=
    (isHoleProfile_bump ((sq_nonneg ε).trans_lt h.sq_lt) h.lt).exists_isRadialChange
  obtain ⟨ψ, σ, hg', happ⟩ :=
    exists_isSurgeryGluing_holeMap hN hj h hinj hg hgo hlevel hcut hA hp hα
  refine ⟨ψ, σ, hg', fun q hq => ?_⟩
  have hsec : secondCoord (ρ • A.symm q.1) = ρ • secondCoord (A.symm q.1) := by
    apply Complex.ext <;> simp [secondCoord]
  have hq' : q ∉ (roundFramedLink (isCircleSystem_of_isCutData h hp)).toLink.sphereImage := by
    rw [mem_sphereImage_roundFramedLink_iff]
    rintro ⟨i, hi⟩
    have := h.nu_pos.trans_le (hq i)
    rw [hi, smul_inv_smul₀ h.pos.ne', sub_self, norm_zero] at this
    simp at this
  rw [happ q hq', holeMap_eq_self (isHoleSystem_of_isCutData h) hα fun i => by
    rw [hsec]
    exact hq i]

end HandleCalculus

end
