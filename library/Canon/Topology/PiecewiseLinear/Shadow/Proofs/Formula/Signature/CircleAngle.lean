/-
An angle round a triangle of a flat polyhedron.
-/
import Canon.Lemmas.HandleCalculus.LineField.ConvexTurning
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.FullHulls
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.OffLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChainCarriers

/-!
# An angle round a face with a circle round it

The points with largest face beyond a face `σ` project onto the centres beyond `σ`.  When these
form a circle the projection gives a function without zeros there, and its turning along the
simplices of the circle is closed and not exact.

## Main definitions and results

* `ShadowSignature.beyondSet`: the points with largest face beyond a face.
* `ShadowSignature.exists_angle`: the function.
* `ShadowSignature.segTurn_upFace`: its turning between the centres of largest faces.
* `ShadowSignature.exists_sub_mul_angle`: it generates the classes round a triangle.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet mem_chainSet_iff chainSet_subset_space exists_chain_openFace)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {σ : Finset E}

/-- The points whose largest face is beyond `σ`. -/
def beyondSet (K : SimplicialComplex ℝ E) (c : Finset E → E) (σ : Finset E) : Set E :=
  K.space \ chainSet K c {r | ¬σ ⊂ r}

variable (hc : IsCentreMap K c)
include hc

/-- A point is beyond a face when its largest face is. -/
theorem mem_beyondSet_iff {x : E} :
    x ∈ beyondSet K c σ ↔ x ∈ K.space ∧ σ ⊂ upFace K c x := by
  refine and_congr_right fun hx => ?_
  obtain ⟨hC, hne, hxC⟩ := chainAt_spec hc hx
  rw [mem_chainSet_iff hc hC hne hxC]
  refine ⟨fun h => by_contra fun hσ => h fun r hr hσr =>
    hσ (hσr.trans_subset ((upFace_mem hc hx).2 r hr)), fun h hsub => hsub (upFace_mem hc hx).1 h⟩

/-- A simplex meets it in a convex set. -/
theorem convex_inter_beyondSet {d : Finset E} (hd : d ∈ (derived K c hc).faces) :
    Convex ℝ (convexHull ℝ (d : Set E) ∩ beyondSet K c σ) := by
  rw [beyondSet, ← inter_sdiff_assoc, inter_eq_left.2 ((isSubdivision_derived hc).space_eq ▸
    (derived K c hc).convexHull_subset_space hd)]
  exact (isFullIn_chainSet hc _).convex_sdiff hd

/-- Simplices on centres beyond the face lie in it. -/
theorem convexHull_subset_beyondSet {s : Finset E} (hs : s ∈ (derived K c hc).faces)
    (hsV : ↑s ⊆ centresBeyond K c σ) : convexHull ℝ (s : Set E) ⊆ beyondSet K c σ := by
  obtain ⟨C, hC, -, hCS, rfl⟩ := exists_chain_of_subset hc (S := {t | t ∈ K.faces ∧ σ ⊂ t})
    (fun _ h => h.1) hs hsV
  intro x hx
  have hxK : x ∈ K.space :=
    (isSubdivision_derived hc).space_eq ▸ (derived K c hc).convexHull_subset_space hs hx
  exact (mem_beyondSet_iff hc).2
    ⟨hxK, (hCS (Finset.mem_coe.2 (chainAt_subset hc hxK hC hx (upFace_mem hc hxK).1))).2⟩

/-- **An angle round a face.**  If the centres beyond `σ` form a circle, some function on the
points beyond it has no zero and turns along the circle not exactly. -/
theorem exists_angle [FiniteDimensional ℝ E] (hK : K.faces.Finite) {q : E → Fin 2 → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc σ).space (Metric.sphere 0 1)) :
    ∃ Φ : E → ℂ, ContinuousOn Φ (beyondSet K c σ) ∧ (∀ x ∈ beyondSet K c σ, Φ x ≠ 0) ∧
      ¬IsExactOn (derived K c hc) (centresBeyond K c σ) (Complex.segTurn Φ) := by
  classical
  have hKd : (derived K c hc).faces.Finite := finite_derived (hc := hc) hK
  set L := upperLink K c hc σ with hLdef
  -- the weights of the centres beyond the face
  let one : E → ℝ := (centresBeyond K c σ).indicator fun _ => 1
  let pos : E → E := (centresBeyond K c σ).indicator id
  let D : E → ℝ := vertexMap (derived K c hc) one
  let N : E → E := vertexMap (derived K c hc) pos
  have hproj : ∀ x ∈ beyondSet K c σ, 0 < D x ∧ (D x)⁻¹ • N x ∈ L.space := by
    intro x hx
    obtain ⟨hxK, hup⟩ := (mem_beyondSet_iff hc).1 hx
    obtain ⟨hC, hne, hxC⟩ := chainAt_spec hc hxK
    set F := (chainAt K c x).image c with hFdef
    have hF : F ∈ (derived K c hc).faces := mem_derived.2 ⟨_, hC, hne, rfl⟩
    have hxF := openFace_subset_convexHull _ hxC
    set G := F.filter (· ∈ centresBeyond K c σ) with hGdef
    have hD : D x = ∑ v ∈ G, bary (derived K c hc) v x := by
      simp [D, one, vertexMap_eq_sum hF hxF, G, Finset.sum_filter, Set.indicator_apply]
    have hN : N x = ∑ v ∈ G, bary (derived K c hc) v x • v := by
      simp [N, pos, vertexMap_eq_sum hF hxF, G, Finset.sum_filter, Set.indicator_apply]
    have hpos : ∀ v ∈ G, 0 < bary (derived K c hc) v x := fun v hv =>
      (bary_pos_iff hF hxC v).2 (Finset.mem_filter.1 hv).1
    have hGne : G.Nonempty := ⟨c (upFace K c x), Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem c (upFace_mem hc hxK).1,
        upFace K c x, ⟨hC.1 _ (upFace_mem hc hxK).1, hup⟩, rfl⟩⟩
    have hDpos : 0 < D x := hD ▸ Finset.sum_pos hpos hGne
    refine ⟨hDpos, L.convexHull_subset_space ((mem_upperLink_iff hc).2
      ⟨(derived K c hc).down_closed hF (Finset.filter_subset _ _) hGne,
        fun v hv => (Finset.mem_filter.1 hv).2⟩) ?_⟩
    rw [hD, hN]
    exact G.centerMass_mem_convexHull (fun v hv => (hpos v hv).le) (hD ▸ hDpos) fun v hv => hv
  have hfix : ∀ x ∈ L.space, (D x)⁻¹ • N x = x := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨hs', hsV⟩ := (mem_upperLink_iff hc).1 hs
    have h1 := (bary_spec hs' hxs).2.2
    have hD : D x = 1 := by
      simp only [D, vertexMap_eq_sum hs' hxs]
      rw [← h1.1]
      exact Finset.sum_congr rfl fun v hv => by simp [one, hsV (Finset.mem_coe.2 hv)]
    have hN : N x = x := by
      simp only [N, vertexMap_eq_sum hs' hxs]
      conv_rhs => rw [← h1.2]
      exact Finset.sum_congr rfl fun v hv => by simp [pos, hsV (Finset.mem_coe.2 hv)]
    rw [hD, hN, inv_one, one_smul]
  have hsub : beyondSet K c σ ⊆ (derived K c hc).space := fun x hx =>
    (isSubdivision_derived hc).space_eq.symm ▸ hx.1
  let toC : (Fin 2 → ℝ) → ℂ := fun v => Complex.equivRealProdCLM.symm (v 0, v 1)
  have htoC : Continuous toC := by fun_prop
  have hre : ∀ v, (toC v).re = v 0 ∧ (toC v).im = v 1 := fun v => by simp [toC]
  let Φ : E → ℂ := fun x => toC (q ((D x)⁻¹ • N x))
  have hΦc : ContinuousOn Φ (beyondSet K c σ) := by
    refine htoC.comp_continuousOn (hq.isPiecewiseAffineOn.1.comp ?_ fun x hx => (hproj x hx).2)
    exact ((((isPiecewiseAffineOn_vertexMap hKd one).1).mono hsub).inv₀
      fun x hx => (hproj x hx).1.ne').smul ((isPiecewiseAffineOn_vertexMap hKd pos).1.mono hsub)
  have hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0 := fun x hx h => by
    have hn : ‖q ((D x)⁻¹ • N x)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (hq.bijOn.mapsTo (hproj x hx).2)
    have h0 : q ((D x)⁻¹ • N x) = 0 := funext fun i => by
      fin_cases i
      · simpa [Φ] using ((hre _).1.symm.trans (congrArg Complex.re h))
      · simpa [Φ] using ((hre _).2.symm.trans (congrArg Complex.im h))
    simp [h0] at hn
  refine ⟨Φ, hΦc, hΦ0, fun ⟨P, hP⟩ => ?_⟩
  -- a continuous argument on the circle
  have hLfin : L.faces.Finite := finite_upperLink hK
  have hLsub : ∀ s ∈ L.faces, convexHull ℝ (s : Set E) ⊆ beyondSet K c σ := fun s hs =>
    convexHull_subset_beyondSet hc ((mem_upperLink_iff hc).1 hs).1 ((mem_upperLink_iff hc).1 hs).2
  have hlog := fun s (hs : s ∈ L.faces) => Complex.exists_log_segTurn
    (convex_convexHull ℝ (s : Set E)) (hΦc.mono (hLsub s hs)) fun x hx => hΦ0 x (hLsub s hs hx)
  choose! l hlc hle hlt using hlog
  choose! s₀ hs₀ hxs₀ using fun x (hx : x ∈ L.space) => mem_space_iff.1 hx
  choose! v₀ hv₀ using fun s (hs : s ∈ L.faces) => L.nonempty_of_mem_faces hs
  let A : E → ℝ := fun x => P (v₀ (s₀ x)) + Complex.segTurn Φ (v₀ (s₀ x)) x
  have hA : ∀ s ∈ L.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ v ∈ s,
      A x = P v + ((l s x).im - (l s v).im) := by
    intro s hs x hx v hv
    have hxL := L.convexHull_subset_space hs hx
    have hx' := hxs₀ x hxL
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ s, w ∈ s₀ x := by
      have := L.inter_subset_convexHull hs (hs₀ x hxL) ⟨hx, hx'⟩
      rw [← Finset.coe_inter] at this
      obtain ⟨w, hw⟩ := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, this⟩)
      exact ⟨w, Finset.mem_inter.1 hw⟩
    have hm : ∀ t, ∀ u ∈ t, u ∈ convexHull ℝ ((t : Finset E) : Set E) := fun t u hu =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 hu)
    have hPs : ∀ t ∈ L.faces, ∀ a ∈ t, ∀ b ∈ t, P b - P a = (l t b).im - (l t a).im :=
      fun t ht a ha b hb => by
        obtain ⟨ht', htV⟩ := (mem_upperLink_iff hc).1 ht
        rw [← hP t ht' htV a ha b hb, hlt t ht a (hm t a ha) b (hm t b hb)]
    have h₁ := hlt s hs w (hm s w hw) x hx
    have h₂ := hlt _ (hs₀ x hxL) w (hm _ w hw') x hx'
    have h₃ := hlt _ (hs₀ x hxL) _ (hm _ _ (hv₀ _ (hs₀ x hxL))) x hx'
    have h₄ := hPs s hs v hv w hw
    have h₅ := hPs _ (hs₀ x hxL) _ (hv₀ _ (hs₀ x hxL)) w hw'
    simp only [A]
    linarith
  have hAc : ContinuousOn A L.space := by
    have := hLfin.to_subtype
    refine ((locallyFinite_of_finite fun s : L.faces => convexHull ℝ ((s : Finset E) : Set E)
      ).continuousOn_iUnion (fun s => s.1.finite_toSet.isClosed_convexHull ℝ) fun s => ?_).mono
      fun x hx => ?_
    · exact (continuousOn_const.add ((Complex.continuous_im.comp_continuousOn (hlc _ s.2)).sub
        continuousOn_const)).congr fun x hx => hA _ s.2 x hx _ (hv₀ _ s.2)
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  -- it differs from an argument by a constant
  let g : E → ℂ := fun x => Φ x * Complex.exp (-(A x * Complex.I)) / (‖Φ x‖ : ℂ)
  have hsp : L.space ⊆ beyondSet K c σ := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact hLsub s hs hxs
  have hgc : ContinuousOn g L.space :=
    ((hΦc.mono hsp).mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hAc).mul continuousOn_const).neg)).div
      (Complex.continuous_ofReal.comp_continuousOn (hΦc.mono hsp).norm)
      fun x hx => by simp [hΦ0 x (hsp hx)]
  have hgfin : (g '' L.space).Finite := by
    refine (hLfin.image fun s => Complex.exp (((l s (v₀ s)).im - P (v₀ s) : ℝ) * Complex.I)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine ⟨s, hs, ?_⟩
    simp only [g]
    rw [← hle s hs x hxs, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_sub, hA s hs x hxs _ (hv₀ s hs)]
    congr 1
    apply Complex.ext <;> simp
    ring
  obtain ⟨qi, hqi, hinv⟩ := exists_symm_space hLfin hq
  have hpre : IsPreconnected L.space := by
    rw [← hqi.bijOn.image_eq]
    refine (isPreconnected_sphere ?_ 0 1).image qi hqi.isPiecewiseAffineOn.1
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  have hconst : ∀ x ∈ L.space, ∀ y ∈ L.space, g x = g y := fun x hx y hy => by
    have := hgfin.to_subtype
    have : PreconnectedSpace (g '' L.space) :=
      isPreconnected_iff_preconnectedSpace.1 (hpre.image g hgc)
    exact Subtype.ext_iff.1 (PreconnectedSpace.constant (f := @id (g '' L.space)) inferInstance
      continuous_id (x := ⟨g x, x, hx, rfl⟩) (y := ⟨g y, y, hy, rfl⟩))
  -- a loop round the circle
  let e : unitInterval → Fin 2 → ℝ := fun t =>
    ![(Complex.exp (2 * Real.pi * Complex.I * t)).re, (Complex.exp (2 * Real.pi * Complex.I * t)).im]
  have hec : Continuous e := continuous_pi fun i => by fin_cases i <;> simp [e] <;> fun_prop
  have htoCe : ∀ t, toC (e t) = Complex.exp (2 * Real.pi * Complex.I * t) := fun t =>
    Complex.ext (by simp [(hre _).1, e]) (by simp [(hre _).2, e])
  have hne : ∀ t, 0 < ‖e t‖ := fun t => norm_pos_iff.2 fun h => Complex.exp_ne_zero _
    ((htoCe t).symm.trans (by simp [h, toC]))
  let u : unitInterval → Fin 2 → ℝ := fun t => ‖e t‖⁻¹ • e t
  have hu : ∀ t, u t ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := fun t => by
    simp [u, norm_smul, (hne t).ne']
  let γ : unitInterval → E := fun t => qi (u t)
  have hγ : ∀ t, γ t ∈ L.space := fun t => hqi.bijOn.mapsTo (hu t)
  have hγc : Continuous γ := hqi.isPiecewiseAffineOn.1.comp_continuous
    ((hec.norm.inv₀ fun t => (hne t).ne').smul hec) hu
  have hΦγ : ∀ t, Φ (γ t) = (‖e t‖⁻¹ : ℝ) * Complex.exp (2 * Real.pi * Complex.I * t) := fun t => by
    simp only [Φ, hfix _ (hγ t)]
    rw [show q (γ t) = u t from hinv.2 (hu t), ← htoCe]
    apply Complex.ext <;> simp [u, (hre _).1, (hre _).2]
  have hγ01 : γ 0 = γ 1 := by simp [γ, u, e, Complex.exp_two_pi_mul_I]
  have hturn₁ := Complex.logChange_eq (γ := fun t => Φ (γ t))
    (ℓ := fun t : unitInterval => 2 * Real.pi * Complex.I * t - (Real.log ‖e t‖ : ℂ))
    ((continuous_const.mul (by fun_prop)).sub (Complex.continuous_ofReal.comp
      (hec.norm.log fun t => (hne t).ne'))) fun t => by
    rw [hΦγ, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (hne t), Complex.ofReal_inv,
      div_eq_inv_mul]
  have hg0 : g (γ 0) ≠ 0 := by
    simp [g, hΦ0 _ (hsp (hγ 0))]
  have hturn₂ := Complex.logChange_eq (γ := fun t => Φ (γ t))
    (ℓ := fun t : unitInterval => (Real.log ‖Φ (γ t)‖ : ℂ) + (A (γ t) : ℂ) * Complex.I +
      Complex.log (g (γ 0)))
    (((Complex.continuous_ofReal.comp (((hΦc.mono hsp).comp_continuous hγc hγ).norm.log
      fun t => norm_ne_zero_iff.2 (hΦ0 _ (hsp (hγ t))))).add
      ((Complex.continuous_ofReal.comp (hAc.comp_continuous hγc hγ)).mul continuous_const)).add
        continuous_const) fun t => by
    have hn : ‖Φ (γ t)‖ ≠ 0 := norm_ne_zero_iff.2 (hΦ0 _ (hsp (hγ t)))
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (hΦ0 _ (hsp (hγ t)))), Complex.exp_log hg0,
      hconst _ (hγ 0) _ (hγ t)]
    simp only [g, Complex.exp_neg]
    have := Complex.exp_ne_zero (A (γ t) * Complex.I)
    have : (‖Φ (γ t)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
    field_simp
  have h01 : e 0 = e 1 := by simp [e, Complex.exp_two_pi_mul_I]
  have := hturn₁.symm.trans hturn₂
  simp [hγ01, h01] at this

/-- The centres of the largest faces of points beyond `σ` in one simplex make a face beyond it. -/
theorem image_upFace_mem {d S : Finset E} (hd : d ∈ (derived K c hc).faces) (hS : S.Nonempty)
    (hSd : ∀ z ∈ S, z ∈ convexHull ℝ (d : Set E) ∩ beyondSet K c σ) :
    S.image (fun z => c (upFace K c z)) ∈ (derived K c hc).faces ∧
      ↑(S.image fun z => c (upFace K c z)) ⊆ centresBeyond K c σ ∧
      S.image (fun z => c (upFace K c z)) ⊆ d := by
  have hsub : ∀ z ∈ S, c (upFace K c z) ∈ d ∧ c (upFace K c z) ∈ centresBeyond K c σ :=
    fun z hz => by
    obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hd
    obtain ⟨hzd, hzb⟩ := hSd z hz
    obtain ⟨hzK, hσz⟩ := (mem_beyondSet_iff hc).1 hzb
    exact ⟨Finset.mem_image_of_mem c (chainAt_subset hc hzK hC hzd (upFace_mem hc hzK).1),
      upFace K c z, ⟨(chainAt_spec hc hzK).1.1 _ (upFace_mem hc hzK).1, hσz⟩, rfl⟩
  refine ⟨(derived K c hc).down_closed hd (Finset.image_subset_iff.2 fun z hz => (hsub z hz).1)
    (hS.image _), ?_, Finset.image_subset_iff.2 fun z hz => (hsub z hz).1⟩
  rw [Finset.coe_image]
  rintro _ ⟨z, hz, rfl⟩
  exact (hsub z hz).2

/-- Between the centres of the largest faces a function turns as between the points, up to
differences. -/
theorem segTurn_upFace {Φ : E → ℂ} (hΦc : ContinuousOn Φ (beyondSet K c σ))
    (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0) {d : Finset E} (hd : d ∈ (derived K c hc).faces)
    {z w : E} (hz : z ∈ convexHull ℝ (d : Set E) ∩ beyondSet K c σ)
    (hw : w ∈ convexHull ℝ (d : Set E) ∩ beyondSet K c σ) :
    Complex.segTurn Φ (c (upFace K c z)) (c (upFace K c w)) = Complex.segTurn Φ z w +
      (Complex.segTurn Φ w (c (upFace K c w)) - Complex.segTurn Φ z (c (upFace K c z))) := by
  obtain ⟨hS, hSV, hSd⟩ := image_upFace_mem hc hd (σ := σ) (S := {z, w}) (by simp)
    (by simp; exact ⟨hz, hw⟩)
  have hπ : ∀ y ∈ ({z, w} : Finset E),
      c (upFace K c y) ∈ convexHull ℝ (d : Set E) ∩ beyondSet K c σ := fun y hy =>
    ⟨subset_convexHull ℝ _ (hSd (Finset.mem_image_of_mem _ hy)),
      convexHull_subset_beyondSet hc hS hSV (subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))⟩
  obtain ⟨l, -, -, hlt⟩ := Complex.exists_log_segTurn (convex_inter_beyondSet hc hd)
    (hΦc.mono inter_subset_right) fun y hy => hΦ0 y hy.2
  rw [hlt z hz w hw, hlt z hz _ (hπ z (by simp)), hlt w hw _ (hπ w (by simp)),
    hlt _ (hπ z (by simp)) _ (hπ w (by simp))]
  ring

/-- The turnings of an angle add up round a face. -/
theorem isClosedOn_segTurn {Φ : E → ℂ} (hΦc : ContinuousOn Φ (beyondSet K c σ))
    (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0) :
    IsClosedOn (derived K c hc) (centresBeyond K c σ) (Complex.segTurn Φ) :=
  fun _ hs hsV _ hx _ hy _ hz => Complex.segTurn_add (convex_convexHull ℝ _)
    (hΦc.mono (convexHull_subset_beyondSet hc hs hsV))
    (fun w hw => hΦ0 w (convexHull_subset_beyondSet hc hs hsV hw)) (subset_convexHull ℝ _ hx)
    (subset_convexHull ℝ _ hy) (subset_convexHull ℝ _ hz)

/-- **The angle generates.**  Round a triangle each closed function is a multiple of the turning of
an angle, up to differences. -/
theorem exists_sub_mul_angle [FiniteDimensional ℝ E] {X : Set E} (hK : K.faces.Finite)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : Canon.GluingSpines.fullSet K X = X)
    (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (hσ3 : σ.card = 3) {Φ : E → ℂ}
    (hΦc : ContinuousOn Φ (beyondSet K c σ)) (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0)
    (hΦex : ¬IsExactOn (derived K c hc) (centresBeyond K c σ) (Complex.segTurn Φ))
    {u : E → E → ℝ} (hu : IsClosedOn (derived K c hc) (centresBeyond K c σ) u) :
    ∃ k : ℝ, IsExactOn (derived K c hc) (centresBeyond K c σ)
      fun x y => u x y - k * Complex.segTurn Φ x y := by
  have hΔ := isClosedOn_segTurn hc hΦc hΦ0
  obtain ⟨u₀, -, hgen⟩ := exists_generator_triangle hc hK hX hfull hσ hσX hσ3
  obtain ⟨m, P, hP⟩ := hgen u hu
  obtain ⟨m₀, P₀, hP₀⟩ := hgen _ hΔ
  have hm₀ : m₀ ≠ 0 := fun h => hΦex ⟨P₀, fun s hs hsV x hx y hy => by
    simpa [h] using hP₀ s hs hsV x hx y hy⟩
  refine ⟨m / m₀, fun x => P x - m / m₀ * P₀ x, fun s hs hsV x hx y hy => ?_⟩
  have h₁ := hP s hs hsV x hx y hy
  have h₂ := hP₀ s hs hsV x hx y hy
  field_simp
  linear_combination m₀ * h₁ - m * h₂

end ShadowSignature
