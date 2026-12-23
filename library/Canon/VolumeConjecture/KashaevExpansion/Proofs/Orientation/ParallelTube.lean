/-
A smooth tube about a knot in general position, framed by the vertical.
-/
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# The smooth tube framed by the vertical

A knot in general position with a diagram has a tube which is the image of a smooth map of
`ℝ × ℂ` with positive Jacobian, whose meridian is the generator of an arc and whose parallel is
the product, along the diagram, of the generators of the upper arcs at the lower visits with the
signs of the crossings.  Unlike `Canon.LinkDiagram.Visits.exists_seifertTube` it is not turned to
the null-homologous parallel, and it comes with the smooth map.

## Main results

* `VolumeConjecture.Expansion.Orientation.exists_parallelEmbedding`: the tube, as an embedding of
  the product of the circle and the plane.
* `VolumeConjecture.Expansion.Orientation.exists_parallelTube`: its part over the closed disc.
-/

noncomputable section

open Set Filter Topology Real Matrix
open scoped ContDiff

namespace VolumeConjecture.Expansion.Orientation

open Canon

/-- The Jacobian of a map of `ℝ × ℂ` to space, in the coordinates `(s, x + iy)`. -/
def tubeJacobian (G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (a : ℝ × ℂ) : ℝ :=
  (Matrix.of fun i j : Fin 3 =>
    fderiv ℝ G a (![(1, 0), (0, 1), (0, Complex.I)] j) i).det

/-- The value of `univBall 0 δ` on the unit circle. -/
theorem univBall_circle {δ : ℝ} (hδ : 0 < δ) (z : Circle) :
    OpenPartialHomeomorph.univBall (0 : ℂ) δ z = ((δ * (√2)⁻¹ : ℝ) : ℂ) * z := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖(z : ℂ)‖ ^ 2))⁻¹ • (z : ℂ)) +ᵥ (0 : ℂ) = _
  rw [vadd_eq_add, add_zero, smul_smul, Complex.real_smul, Circle.norm_coe, one_pow,
    one_add_one_eq_two]

/-- A smooth map of `ℝ × ℂ` with bijective differential has a Jacobian of constant sign. -/
theorem tubeJacobian_pos {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    (hbij : ∀ a, Function.Bijective (fderiv ℝ G a)) {a₀ : ℝ × ℂ} (h₀ : 0 < tubeJacobian G a₀)
    (a : ℝ × ℂ) : 0 < tubeJacobian G a := by
  have hc : Continuous (tubeJacobian G) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (EuclideanSpace.proj i).continuous.comp
      ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hne : ∀ b, tubeJacobian G b ≠ 0 := fun b h => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hc0 ?_
    have hz : fderiv ℝ G b (∑ j, c j • ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] j) = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using congrFun hc i
    have := (hbij b).1 (hz.trans (map_zero _).symm)
    simp [Fin.sum_univ_three, Prod.ext_iff, Complex.ext_iff] at this
    funext j
    fin_cases j <;> simp [this]
  by_contra hle
  obtain ⟨b, -, hb⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ a) (mem_univ a₀)
    hc.continuousOn continuousOn_const (not_lt.1 hle) h₀.le
  exact hne b hb

/-- **The vertical tube of a diagram, with its smooth parametrisation**, as an embedding of the
product of the circle and the plane: the core runs along the knot, and the group of the complement
is the Wirtinger group of the diagram. -/
theorem exists_parallelEmbedding {D : LinkDiagram} {L : Link} (V : D.Visits L) (hL : L.IsKnot)
    (v₀ : Fin D.numCrossings × Bool) :
    ∃ (G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (Φ : Circle × ℂ → SphereThree) (t₀ : ℝ)
      (hτ : IsTube fun p : SolidTorus => Φ (p.1, p.2)),
      IsOpenEmbedding Φ ∧ ContDiff ℝ ∞ G ∧ (∀ a, Function.Bijective (fderiv ℝ G a)) ∧
      (∀ a, 0 < tubeJacobian G a) ∧
      (∀ (s : ℝ) (w : ℂ), Φ (Circle.exp (2 * π * s), w) = toSphereThree (G (s, w))) ∧
      (∀ s, G (s, 0) = L.curve (V.comp v₀) (t₀ + s)) ∧
      tubeCore (fun p : SolidTorus => Φ (p.1, p.2)) = L.sphereImage ∧
      ∃ e : FundamentalGroup ↥(tubeCore fun p : SolidTorus => Φ (p.1, p.2))ᶜ
          (hτ.torusToCompl (1, 1)) ≃* D.WirtingerGroup,
        e hτ.meridianClass = D.arcGen (v₀.1, D.outSlot v₀.1 v₀.2) ∧
        e hτ.longitudeClass =
          D.upperProduct D.arcGen v₀ (Function.minimalPeriod D.nextVisit v₀) := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  set i := V.comp v₀
  obtain ⟨η, hη, hη0⟩ : ∃ η, (∀ x, η < V.edgeLength x) ∧ (0 : ℝ) < η :=
    ((eventually_all.2 fun x => nhdsWithin_le_nhds
      (eventually_lt_nhds (V.edgeLength_spec x).1)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set t₀ := V.time v₀ + η with ht₀
  have hsimple : ¬ L.IsDoublePoint (i, t₀) :=
    V.not_isDoublePoint_edge v₀ (k := 0)
      ⟨by push_cast; linarith, by push_cast; linarith [hη v₀]⟩
  obtain ⟨ε₁, hε₁, hgap⟩ := V.exists_shift_pos
  obtain ⟨ε₂, hε₂, hcircle⟩ := Link.spanClass_circle_eq_meridian V.generic hsimple
  set up : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have himm : ∀ j t, ((deriv (L.curve j) t 0, deriv (L.curve j) t 1) : ℝ × ℝ) ≠ 0 :=
    fun j t => L.deriv_shadow j t ▸ V.generic.immersed j t
  have hup : ∀ j, ∀ t c : ℝ, up ≠ c • deriv (L.curve j) t := fun j t c e => by
    have h := himm j t
    have hc : c ≠ 0 := by
      rintro rfl
      simpa [up] using congrArg (· 2) e
    refine h (Prod.ext ?_ ?_)
    · simpa [up, hc] using (congrArg (· 0) e).symm
    · simpa [up, hc] using (congrArg (· 1) e).symm
  obtain ⟨δ, f, hδ, hδε, hf, hfv, hfc, hfg⟩ := L.exists_tubeMaps_along (v := fun _ _ => up)
    (fun _ => contDiff_const) (fun _ _ => rfl) hup (lt_min hε₁ hε₂)
  obtain ⟨g, hgd, hgf, hgbij⟩ := hfg i
  set ρ := δ * (√2)⁻¹
  have hρ : 0 < ρ := by positivity
  have hρle : ρ ≤ min ε₁ ε₂ :=
    (mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))).trans hδε
  set c₀ : Circle := Circle.exp (2 * π * t₀)
  have hfi : IsOpenEmbedding (f i) :=
    hf.comp (f := fun p => (i, p)) (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (by fun_prop) (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => by
        convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod hs using 1
        ext ⟨j, z, w⟩
        simp [eq_comm, and_comm])
  let Φ : Circle × ℂ → SphereThree := fun p => toSphereThree (f i (c₀ * p.1, p.2))
  have hΦ : IsOpenEmbedding Φ := isOpenEmbedding_toSphereThree.comp (hfi.comp
    ((Homeomorph.mulLeft c₀).prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding)
  let G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun a => g (a + (t₀, 0))
  have hGΦ : ∀ (s : ℝ) (w : ℂ), Φ (Circle.exp (2 * π * s), w) = toSphereThree (G (s, w)) := by
    intro s w
    simp only [Φ, G, c₀, ← Circle.exp_add, ← mul_add]
    rw [show ((s, w) : ℝ × ℂ) + (t₀, 0) = (t₀ + s, w) by simp [add_comm], ← hgf (t₀ + s, w)]
  have hGd : ∀ a, fderiv ℝ G a = fderiv ℝ g (a + (t₀, 0)) := fun a => fderiv_comp_add_right _
  -- the sign of the Jacobian is read at a point of the core
  have hJ : 0 < tubeJacobian G 0 := by
    set T := deriv (L.curve i) t₀
    have hb : HasFDerivAt (OpenPartialHomeomorph.univBall (0 : ℂ) δ)
        (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
      have hd : DifferentiableAt ℝ (fun w : ℂ => δ * (√(1 + ‖w‖ ^ 2))⁻¹) 0 :=
        ((((differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)).sqrt (by simp)).inv
          (by simp)).const_mul δ
      rw [show ⇑(OpenPartialHomeomorph.univBall (0 : ℂ) δ) =
          fun w => (δ * (√(1 + ‖w‖ ^ 2))⁻¹) • w from funext fun w => by
        rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
        show δ • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) +ᵥ (0 : ℂ) = _
        rw [vadd_eq_add, add_zero, smul_smul]]
      exact (hd.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).congr_fderiv (by simp)
    have hd : HasFDerivAt g
        ((((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight T +
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight up) +
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (normalVector T up)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (δ • ContinuousLinearMap.id ℝ ℂ)))
        (t₀, (0 : ℂ)) := by
      rw [show g = fun a : ℝ × ℂ => tubeCoordinates (L.curve i) (fun _ => up)
          (a.1, OpenPartialHomeomorph.univBall (0 : ℂ) δ a.2) from
        funext fun a => (hgf a).symm.trans (hfv i a)]
      refine HasFDerivAt.comp (g := tubeCoordinates (L.curve i) fun _ => up) (t₀, (0 : ℂ)) ?_
        ((hasFDerivAt_id t₀).prodMap (t₀, (0 : ℂ)) hb)
      simpa [OpenPartialHomeomorph.univBall_apply_zero] using
        (hasStrictFDerivAt_tubeCoordinates (L.smooth i) (contDiff_const (c := up)) t₀).hasFDerivAt
    have hT : 0 < T 0 ^ 2 + T 1 ^ 2 := by
      by_contra hn
      have h0 := (add_eq_zero_iff_of_nonneg (sq_nonneg (T 0)) (sq_nonneg (T 1))).1
        (le_antisymm (not_lt.1 hn) (by positivity))
      exact himm i t₀ (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h0.1)
        (pow_eq_zero_iff two_ne_zero |>.1 h0.2))
    have hval : tubeJacobian G 0 = δ * δ * (T 0 ^ 2 + T 1 ^ 2) := by
      rw [tubeJacobian, hGd, zero_add, hd.fderiv, Matrix.det_fin_three]
      simp [T, up, normalVector, cross_apply]
      ring
    rw [hval]
    positivity
  have hτ : IsTube fun p : SolidTorus => Φ (p.1, p.2) := ⟨Φ, hΦ, fun _ => rfl⟩
  have hcore : tubeCore (fun p : SolidTorus => Φ (p.1, p.2)) = L.sphereImage := by
    rw [tubeCore, Link.sphereImage, show L.image = range (fun z => f i (z, 0)) from ?_]
    · rw [← range_comp, ← (mul_left_surjective c₀).range_comp
        (toSphereThree ∘ fun z => f i (z, 0))]
      rfl
    · rw [hfc i, Link.image]
      exact (iUnion_subset fun j => (Subsingleton.elim j i) ▸ subset_rfl).antisymm
        (subset_iUnion (fun j => range (L.curve j)) i)
  refine ⟨G, Φ, t₀, hτ, hΦ, hgd.comp (contDiff_id.add contDiff_const),
    fun a => by rw [hGd]; exact hgbij _, tubeJacobian_pos
      (hgd.comp (contDiff_id.add contDiff_const)) (fun a => by rw [hGd]; exact hgbij _) hJ,
    hGΦ, fun s => ?_, hcore, ?_⟩
  · show g ((s, 0) + (t₀, 0)) = L.curve i (t₀ + s)
    rw [← hgf, hfv]
    simp [tubeCoordinates, OpenPartialHomeomorph.univBall_apply_zero, add_comm]
  -- the two curves of the boundary torus, in space
  have hρgap : ∀ c, ρ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2 := fun c =>
    lt_of_le_of_lt (hρle.trans (min_le_left _ _)) (hgap c)
  have hmem : ∀ p : Torus, f i (c₀ * p.1, (p.2 : ℂ)) ∈ L.complement := fun p h =>
    hτ.boundaryMap_notMem_tubeCore p (hcore.symm ▸ mem_image_of_mem toSphereThree h)
  let F : C(Torus, ↥L.complement) := ⟨fun p => ⟨f i (c₀ * p.1, (p.2 : ℂ)), hmem p⟩,
    (hfi.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hval : ∀ (s : ℝ) (z : Circle), (F (Circle.exp (2 * π * s), z)).1 =
      tubeCoordinates (L.curve i) (fun _ => up) (t₀ + s, (ρ : ℂ) * z) := fun s z => by
    show f i (c₀ * _, _) = _
    rw [← Circle.exp_add, ← mul_add, hfv i (t₀ + s, (z : ℂ)), univBall_circle hδ]
  let γl : C(Circle, ↥L.complement) := F.comp ⟨fun z => (z, 1), by fun_prop⟩
  let γm : C(Circle, ↥L.complement) := F.comp ⟨fun z => (1, z), by fun_prop⟩
  let g₁ : C(ℝ, ↥L.complement) :=
    ⟨fun t => ⟨L.curve i t + ρ • up, V.shift_mem_complement hρ hρgap i t⟩,
      ((L.smooth i).continuous.add continuous_const).subtype_mk _⟩
  have hg₁ : ∀ t, (g₁ t).1 = L.curve i t + ρ • !₂[0, 0, 1] := fun _ => rfl
  have hg₁F : ∀ s, g₁ (t₀ + s) = γl (Circle.exp (2 * π * s)) := fun s => Subtype.ext <| by
    refine Eq.trans ?_ (hval s 1).symm
    simp [g₁, tubeCoordinates]
  have hregion : g₁ t₀ ∈ L.upperRegion :=
    V.shift_mem_upperRegion hρ hg₁ fun h => hsimple h.isDoublePoint
  have hx₀ : F 1 ∈ L.upperRegion := by
    have h := hg₁F 0
    rw [add_zero, mul_zero, Circle.exp_zero] at h
    exact (show g₁ t₀ = F 1 from h) ▸ hregion
  obtain ⟨e₀, gμ, -, hgμ, he₀, -⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  have hmer : e₀ (curveClass γm) = D.arcGen (v₀.1, D.outSlot v₀.1 v₀.2) := by
    rw [← he₀, ← V.meridian_after_visit hx₀ hgμ v₀ (hη _) hη0]
    refine congrArg e₀ ?_
    let g₂ : C(ℝ, ↥L.complement) := γm.comp ⟨fun u => Circle.exp (2 * π * u), by fun_prop⟩
    have h0 : g₂ 0 = F 1 := congrArg F (by simp)
    have h1 : g₂ 1 = F 1 := congrArg F (by simp)
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γm (g := g₂) (zero_add 1).symm
      (fun s => by rw [zero_add]; rfl) hx₀ (h0 ▸ hx₀) (h1 ▸ hx₀)]
    refine hcircle ρ hρ (hρle.trans (min_le_right _ _)) g₂ (fun u => ?_) _ hx₀ _ _
    refine (Eq.trans ?_ (hval 0 (Circle.exp (2 * π * u)))).trans ?_
    · simp [g₂, γm]
    · have he : ((Circle.exp (2 * π * u) : Circle) : ℂ) =
          ⟨Real.cos (2 * π * u), Real.sin (2 * π * u)⟩ := Complex.ext
        ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
        ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))
      rw [he]
      simp [tubeCoordinates, Link.normalCircle, up, normalVector, cross_apply]
  have hlon : e₀ (curveClass γl) =
      D.upperProduct D.arcGen v₀ (Function.minimalPeriod D.nextVisit v₀) := by
    have hb : g₁ (t₀ + 1) ∈ L.upperRegion := by
      rwa [show g₁ (t₀ + 1) = g₁ t₀ from Subtype.ext (by simp [g₁, L.periodic i t₀])]
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γl rfl hg₁F hx₀ hregion hb,
      V.spanClass_shift_eq_upperProduct hx₀ hgμ v₀ hη hη0 hρ hρgap hg₁ hregion hb]
    exact (LinkDiagram.map_upperProduct D e₀.toMonoidHom gμ v₀ _).trans
      (congrArg (fun g => D.upperProduct g v₀ _) (funext he₀))
  obtain ⟨h, hh, hbij⟩ := Link.exists_complementMap_eq hcore
  have hy : h (F 1) = hτ.torusToCompl (1, 1) := Subtype.ext (hh _)
  have hF : hτ.torusToCompl = h.comp F := ContinuousMap.ext fun p => Subtype.ext ((hh (F p)).symm)
  let Ψ := MulEquiv.ofBijective _ (bijective_mapOfEq h hy (hbij (F 1)))
  have key : ∀ a b : ℤ,
      (Ψ.symm.trans e₀) (FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass a b)) =
        e₀ (FundamentalGroup.mapOfEq F rfl (torusBaseClass a b)) := by
    intro a b
    refine congrArg e₀ ((MulEquiv.symm_apply_eq _).2 ?_)
    rw [show Ψ (FundamentalGroup.mapOfEq F rfl (torusBaseClass a b)) =
      FundamentalGroup.mapOfEq h hy (FundamentalGroup.mapOfEq F rfl (torusBaseClass a b)) from rfl,
      mapOfEq_comp h F rfl hy hy]
    congr 1
    simp only [hF]
  refine ⟨Ψ.symm.trans e₀, ?_, ?_⟩
  · rw [← hmer, show hτ.meridianClass = FundamentalGroup.mapOfEq hτ.torusToCompl rfl
        (torusBaseClass 1 0) from (mapOfEq_torusBaseClass _ hτ.meridianLoop 1 0
          (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl).symm,
      ← mapOfEq_torusBaseClass F γm 1 0 (fun z => by simp [γm, torusCurve]) rfl]
    exact key 1 0
  · rw [← hlon, show hτ.longitudeClass = FundamentalGroup.mapOfEq hτ.torusToCompl rfl
        (torusBaseClass 0 1) from (mapOfEq_torusBaseClass _ hτ.longitudeLoop 0 1
          (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl).symm,
      ← mapOfEq_torusBaseClass F γl 0 1 (fun z => by simp [γl, torusCurve]) rfl]
    exact key 0 1

/-- **The vertical tube of a diagram, with its smooth parametrisation.** -/
theorem exists_parallelTube {D : LinkDiagram} {L : Link} (V : D.Visits L) (hL : L.IsKnot)
    (v₀ : Fin D.numCrossings × Bool) :
    ∃ (G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (τ : SolidTorus → SphereThree) (hτ : IsTube τ),
      ContDiff ℝ ∞ G ∧ (∀ a, 0 < tubeJacobian G a) ∧
      (∀ (s : ℝ) (w : ClosedDisc), τ (Circle.exp (2 * π * s), w) = toSphereThree (G (s, w))) ∧
      tubeCore τ = L.sphereImage ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* D.WirtingerGroup,
        e hτ.meridianClass = D.arcGen (v₀.1, D.outSlot v₀.1 v₀.2) ∧
        e hτ.longitudeClass =
          D.upperProduct D.arcGen v₀ (Function.minimalPeriod D.nextVisit v₀) := by
  obtain ⟨G, Φ, t₀, hτ, -, hG, -, hJ, hΦ, -, hcore, he⟩ := exists_parallelEmbedding V hL v₀
  exact ⟨G, _, hτ, hG, hJ, fun s w => hΦ s w, hcore, he⟩

end VolumeConjecture.Expansion.Orientation

end
