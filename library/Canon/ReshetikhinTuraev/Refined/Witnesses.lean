/-
Spin structures of a lens space told apart on the meridian of a surgery.
-/
import Canon.Kirby.SurgeryMeridian.Sanity
import Canon.Kirby.SurgeryMeridian.Witnesses
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Lemmas.Manifold3.SphereQuotientSpin
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Two spin structures of a lens space

A spin structure has a value on every meridian of a surgery: on a connected open set of the
exterior around the meridian it differs from the structure of the sphere by a class of that set.
Surgery on the great circle with framing `-4` gives the lens space `L(4, 1)`, where some class
with values `1`, `-1` is `-1` on the meridian, as `-4` is even.  So two spin structures of the lens
space have the values `1` and `-1` on the meridian.

## Main results

* `Kirby.RefinedWitness.exists_isMeridianValue`: values of spin structures exist.
* `Kirby.RefinedWitness.isSurgeryExterior_of_isSurgeryMap`: a surgery map is an exterior.
* `Kirby.RefinedWitness.exists_two_spinStructures_lens`: the two structures.
-/

noncomputable section

namespace Kirby.RefinedWitness

open scoped Manifold ContDiff
open Metric Manifold FundamentalGroup

attribute [local instance] Manifold.connectedSpace_sphere

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

-- the frame bundles of the open set make the unification of the pullbacks slow
set_option maxHeartbeats 400000 in
/-- Every spin structure has a value on every meridian, if the map of the exterior is smooth and
preserves orientation. -/
theorem exists_isMeridianValue {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [ConnectedSpace N]
    {o : Orientation (𝓡 3) N} {p₀ : OrientedFrameBundle o}
    (σ : GeneralisedSpinStructure o p₀ (-1 : ℤˣ))
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N} (T : Knot.Tube L)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) 1 g T.closedTubeᶜ)
    (hpres : ∀ x, x ∉ T.closedTube → (sphereOrientation 3).PreservesAt o g x) (i : Fin n) :
    ∃ a : ℤˣ, σ.IsMeridianValue g T i a := by
  let f : ℝ × (Set.Ioi (1 : ℝ)) × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T i (p.1, ((p.2.1 : ℝ) : ℂ) * (p.2.2 : ℂ))
  have hf : Continuous f := (T.contMDiff i).continuous.comp (by fun_prop)
  have hnorm : ∀ p : ℝ × (Set.Ioi (1 : ℝ)) × Circle, 1 < ‖((p.2.1 : ℝ) : ℂ) * (p.2.2 : ℂ)‖ :=
    fun p => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans p.2.1.2)]
      exact p.2.1.2
  have hrange : Set.range f = T i '' {p | 1 < ‖p.2‖} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, hnorm p, rfl⟩
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      refine ⟨(t, ⟨‖w‖, hw⟩, Circle.exp w.arg), ?_⟩
      show T i (t, (‖w‖ : ℂ) * (Circle.exp w.arg : ℂ)) = T i (t, w)
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  let U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Set.range f, hrange ▸ T.isOpenMap i _
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))⟩
  have : ConnectedSpace (Set.Ioi (1 : ℝ)) := Subtype.connectedSpace isConnected_Ioi
  have : ConnectedSpace U := Subtype.connectedSpace (isConnected_range hf)
  have hU : ∀ x ∈ U, x ∉ T.closedTube := by
    rintro x ⟨p, rfl⟩ hm
    obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, he⟩ := Set.mem_iUnion.1 hm
    rw [mem_closedBall_zero_iff, (T.injective he).2.1] at hv
    exact absurd hv (not_le.2 (hnorm p))
  have hm : ∀ z, T.positiveMeridian i z ∈ U := by
    intro z
    show T.positiveMeridian i z ∈ Set.range f
    simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk]
    split_ifs
    · exact ⟨(0, ⟨2, Set.mem_Ioi.2 one_lt_two⟩, z), by simp [f]⟩
    · exact ⟨(0, ⟨2, Set.mem_Ioi.2 one_lt_two⟩, z⁻¹), by simp [f, ← Circle.coe_inv_eq_conj]⟩
  have hop : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  have hd : ∀ x ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) g x := fun x hx =>
    ((hg x (hU x hx)).contMDiffAt (hop.mem_nhds (hU x hx))).mdifferentiableAt one_ne_zero
  have hgU : ContMDiff (𝓡 3) (𝓡 3) 1 (g ∘ (Subtype.val : U → _)) :=
    hg.comp_contMDiff contMDiff_subtype_val fun x => hU _ x.2
  have hoU : ((sphereOrientation 3).restrictOpens U).Preserves o
      (g ∘ (Subtype.val : U → _)) := fun x =>
    (hpres _ (hU _ x.2)).comp ((sphereOrientation 3).restrictOpens_preserves U x) (hd _ x.2)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  -- a loop of frames over the meridian and its lift to `U`
  obtain ⟨p₁, -, -, -⟩ :=
    Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
  obtain ⟨e, he⟩ := Kirby.SurgeryMeridianSanity.exists_frameLoop p₁ (T.positiveMeridian i)
  obtain ⟨d, hd1, hd2⟩ := Kirby.SurgeryMeridianWitness.exists_lift U e fun z => (he z).symm ▸ hm z
  obtain ⟨σU, hσU⟩ :=
    Manifold.GeneralisedSpinStructure.exists_isPullback (p₀ := d 1) hgU hoU σ
  obtain ⟨τ⟩ := (Nat.card_eq_one_iff_unique.1 (Manifold.GeneralisedSpinStructure.natCard_sphere_three
    (c := (-1 : ℤˣ)) (by decide) (e 1))).2
  obtain ⟨τU, hτU⟩ := Manifold.GeneralisedSpinStructure.exists_isPullback (p₀ := d 1)
    contMDiff_subtype_val ((sphereOrientation 3).restrictOpens_preserves U) τ
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq τU σU
  have : PathConnectedSpace (OrientedFrameBundle ((sphereOrientation 3).restrictOpens U)) :=
    ⟨⟨d 1⟩, OrientedFrameBundle.joined⟩
  have : PathConnectedSpace (OrientedFrameBundle (sphereOrientation 3)) :=
    ⟨⟨e 1⟩, OrientedFrameBundle.joined⟩
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨a₀, ha₀⟩ := exists_representsLoop (d 1) d
  let a : ℤˣ := α (FundamentalGroup.map OrientedFrameBundle.proj (d 1) a₀)
  refine ⟨a, ?_, ?_⟩
  · obtain ⟨e', he'⟩ := OrientedFrameBundle.exists_imageFamily hop hg hpres e
      fun z => (he z).symm ▸ hU _ (hm z)
    exact ⟨e 1, τ.1, τ.2, e, e', he, he', exists_representsLoop _ e, exists_representsLoop _ e'⟩
  intro q σ₀ hσ₀ γ γ' hγ hi u u' hu hu'
  obtain ⟨δ, hδ1, hδ2⟩ := Kirby.SurgeryMeridianWitness.exists_lift U γ fun z => (hγ z).symm ▸ hm z
  obtain ⟨v, hv⟩ := exists_representsLoop (d 1) δ
  have hi' := Kirby.SurgeryMeridianWitness.isImageLoop_restrict hd hδ2 hi
  obtain ⟨γ₁, h1, hv1⟩ := hσU δ
  obtain rfl := hi'.eq h1
  obtain ⟨γ₂, h2, hv2⟩ := hτU δ
  obtain rfl := hδ2.eq h2
  obtain ⟨w, hw⟩ := exists_representsLoop (e 1) γ
  have hproj : OrientedFrameBundle.proj.comp δ = OrientedFrameBundle.proj.comp d :=
    ContinuousMap.ext fun z => Subtype.ext ((hδ1 z).trans ((hγ z).trans
      ((hd1 z).trans (he z)).symm))
  have hr := hv.map OrientedFrameBundle.proj
  rw [hproj] at hr
  rw [← hv1 v u' hv hu', ← hα]
  change τU.1 v * α (FundamentalGroup.map OrientedFrameBundle.proj (d 1) v) = a * σ₀ u
  rw [hr.map_eq α (ha₀.map OrientedFrameBundle.proj), hv2 v w hv hw,
    Kirby.SurgeryMeridianSanity.apply_eq_of_sphere (by decide) τ hσ₀ hw hu, mul_comm]

/-- A surgery map for the coefficient `0` on every component is the exterior of the surgery on
the link framed by the parallels of the tube. -/
theorem isSurgeryExterior_of_isSurgeryMap {T : Knot.Tube L} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (sphereOrientation 3) T (fun _ => 0) (fun _ => 1) o φ)
    (f : Fin n → ℤ) (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i) :
    IsSurgeryExterior ⟨L, f⟩ T M o φ := by
  obtain ⟨hM, -, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, -⟩ := hφ
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨E, hE⟩ := Trace.exists_homeomorph_boundary_tube T
    (Manifold3.SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hhs hbh hcov hdet hglue)
  have hc : ∀ x, x ∉ T.closedTube → x ∈ L.complement := fun x hx =>
    Manifold3.SurgeryData.exterior_subset_complement T fun h' =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  exact ⟨hf, ⟨E, fun x hx => hE ⟨x, hx⟩⟩,
    fun x hx => (Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl)
      ⟨x, hc x hx⟩).contMDiffWithinAt,
    fun x hx => Orientation.preservesAt_of_eq_on_opens hoU hoe (hes.of_le (by simp))
      (fun _ => rfl) ⟨x, hc x hx⟩⟩

/-- Surgery on the great circle with framing `-4` gives the lens space, with a class of values
`1`, `-1` that is `-1` on the meridian. -/
theorem exists_exterior_class_lens :
    ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Manifold3.SphereQuotient Quaternion.quarterSubgroup),
      IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
        (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) g ∧
      ∀ x₀, ∃ h : FundamentalGroup (Manifold3.SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ,
        IsMeridianClassValue h g T 0 (-1) := by
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1
    Manifold3.LensSurgery.isOrientedDehnSurgery_lens
  have hlk : ∀ i : Fin 1,
      ((Knot.SphereTube.tube (-4)).corePair i).sphereLinkingNumber 0 1 = -4 := fun i => by
    rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  refine ⟨_, φ, isSurgeryExterior_of_isSurgeryMap hφ _ hlk, fun x₀ => ?_⟩
  obtain ⟨c, hc⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero
    (fun _ : Fin 1 => Additive.ofMul (-1 : ℤˣ)) fun j => by
      rw [Fintype.sum_unique, show Knot.SphereTube.greatCircle.linkingMatrix
        (fun i => ((Knot.SphereTube.tube (-4)).corePair i).sphereLinkingNumber 0 1) j default =
          -4 from (if_pos (Subsingleton.elim _ _)).trans (hlk _)]
      decide
  let ev := AlgebraicTopology.singularCohomologyOneEquivHom ℤ
    (Manifold3.SphereQuotient Quaternion.quarterSubgroup) (Additive ℤˣ) x₀ c
  let h : FundamentalGroup (Manifold3.SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ :=
    { toFun := fun u => (ev (Additive.ofMul u)).toMul
      map_one' := by rw [ofMul_one, map_zero]; rfl
      map_mul' := fun u v => by rw [ofMul_mul, map_add]; rfl }
  let T := Knot.SphereTube.tube (-4)
  have hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (sphereOrientation 3) (T 0) := Knot.SphereTube.preserves_sphereOrientation (-4) 0
  have hcomp : ∀ r : ℝ, 1 ≤ r → ∀ z : Circle, T 0 (0, (r : ℂ) * (z : ℂ)) ∈
      Knot.SphereTube.greatCircle.complement := fun r hr z =>
    T.mem_complement 0 0 (mul_ne_zero (by exact_mod_cast (zero_lt_one.trans_le hr).ne')
      z.coe_ne_zero)
  have hF : ∀ p : unitInterval × Circle, T 0 (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) ∈
      Knot.SphereTube.greatCircle.complement := fun p => hcomp _ (by linarith [p.1.2.1]) _
  let F : C(unitInterval × Circle, Manifold3.SphereQuotient Quaternion.quarterSubgroup) :=
    ⟨fun p => φ (T 0 (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))),
      hφ.continuousOn.comp_continuous ((T.contMDiff 0).continuous.comp (by fun_prop)) hF⟩
  have : PathConnectedSpace (Manifold3.SphereQuotient Quaternion.quarterSubgroup) := inferInstance
  obtain ⟨u, hu⟩ := exists_representsLoop x₀ (F.curry 1)
  refine ⟨h, F.curry 1, u, fun z => ?_, hu, ?_⟩
  · show φ (T 0 (0, ((1 + ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ))) = φ _
    rw [show T.positiveMeridian 0 z = T 0 (0, 2 * (z : ℂ)) by
      simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk, if_pos hT]]
    norm_num
  · have hu0 : RepresentsLoop u (F.curry 0) :=
      hu.of_homotopic (ContinuousMap.Homotopic.symm ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩)
    have h0 := hc 0 (F.curry 0) fun z => by
      show φ (T 0 (0, ((1 + ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (z : ℂ))) = φ (T 0 (0, (z : ℂ)))
      simp
    rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop c hu0] at h0
    show (ev (Additive.ofMul u)).toMul = -1
    rw [h0]
    rfl

/-- The lens space `L(4, 1)`, as the surgery on the great circle with framing `-4`, has two spin
structures, with the values `1` and `-1` on the meridian. -/
theorem exists_two_spinStructures_lens
    [ConnectedSpace (Manifold3.SphereQuotient Quaternion.quarterSubgroup)] :
    ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Manifold3.SphereQuotient Quaternion.quarterSubgroup)
      (p₀ : OrientedFrameBundle (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup))
      (σ σ' : GeneralisedSpinStructure
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) p₀ (-1 : ℤˣ)),
      IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
        (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) g ∧
      σ.IsMeridianValue g T 0 1 ∧ σ'.IsMeridianValue g T 0 (-1) := by
  obtain ⟨T, g, hT, hclass⟩ := exists_exterior_class_lens
  obtain ⟨q, -, -, -⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
  obtain ⟨e, he⟩ := Kirby.SurgeryMeridianSanity.exists_frameLoop q (T.positiveMeridian 0)
  obtain ⟨e', -⟩ := OrientedFrameBundle.exists_imageFamily
    T.isCompact_closedTube.isClosed.isOpen_compl (hT.2.2.1.of_le (by simp)) hT.2.2.2 e
    fun z => (he z).symm ▸ Kirby.SurgeryMeridianSanity.positiveMeridian_notMem_closedTube T 0 z
  obtain ⟨σ⟩ := Manifold3.SphereQuotient.nonempty_spinStructureB (e' 1)
  obtain ⟨a, ha⟩ := exists_isMeridianValue σ T (hT.2.2.1.of_le (by simp)) hT.2.2.2 0
  obtain ⟨h, hh⟩ := hclass (OrientedFrameBundle.proj (e' 1))
  have hb := Kirby.SurgeryMeridianSanity.isMeridianValue_twist σ h g T 0 ha hh
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact ⟨T, g, _, σ, _, hT, ha, by simpa using hb⟩
  · exact ⟨T, g, _, _, σ, hT, by simpa using hb, ha⟩

end Kirby.RefinedWitness
