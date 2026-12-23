/-
Tests for the half twists of a surface that turn a piece of it.
-/
import Canon.Published2.SurfaceHalfTwist
import Canon.Lemmas.Links2.SurfaceHalfTwist.Plane
import Canon.Lemmas.Manifold.MobiusBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for half twists of a surface

* The boundary circles of the piece are turned by half a turn, so a half twist is no power of a Dehn
  twist along one of its bands.
* The square of a half twist is the Dehn twist along its band, or the product of the Dehn twists
  along its bands.
* A half twist maps the piece to itself and is determined by what it does there.
* The piece with its bands is a neighbourhood of the piece, and no component of the surface lies in
  the piece.
* The half turn of a disc in the plane, continued by a twist of the annulus around it, is a half
  twist.  It is a diffeomorphism that exchanges two marked points of the disc.
* On the torus half a turn of a handle is a half twist along two bands.
-/

namespace Published2.SurfaceHalfTwist.Sanity

open scoped Manifold ContDiff
open Set Topology Published2.DehnTwist

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {n : ℕ} {b : Fin (n + 1) → AnnularBand I S} {f : Profile} {X : Set S} {F G : S ≃ₜ S}

/-- Property. The boundary circles of the piece are turned by half a turn. -/
theorem apply_boundary (h : IsHalfTwist b f X F) (i : Fin (n + 1)) (z : Circle) :
    F (b i (z, 1)) = b i (-z, 1) := by
  obtain ⟨c, hc, hfc⟩ := f.eq_one
  rw [h.apply_band, Icc.coe_one, hfc 1 hc.le, mul_one]
  refine congrArg (b i) (Prod.ext (Subtype.ext ?_) rfl)
  simp

/-- Property. The lower boundary circles of the bands are fixed. -/
theorem apply_lower (h : IsHalfTwist b f X F) (i : Fin (n + 1)) (z : Circle) :
    F (b i (z, 0)) = b i (z, 0) := by
  obtain ⟨c, hc, hfc⟩ := f.eq_zero
  rw [h.apply_band, Icc.coe_zero, hfc 0 hc.le, mul_zero, Circle.exp_zero, mul_one]

/-- Non-example. A half twist is no power of a Dehn twist along one of its bands; in particular it
is not the identity. -/
theorem ne_twist (h : IsHalfTwist b f X F) (i : Fin (n + 1)) (k : ℤ) : F ≠ (b i).twist f k := by
  rintro rfl
  have h1 := apply_boundary h i 1
  obtain ⟨c, hc, hfc⟩ := f.eq_one
  rw [AnnularBand.twist_apply] at h1
  have h2 : (1 : Circle) * f.turn 1 ^ k = -1 :=
    congrArg Prod.fst ((b i).isEmbedding.injective h1)
  rw [Profile.turn, hfc 1 hc.le, mul_one, Circle.exp_two_pi, one_zpow, one_mul] at h2
  have h3 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h2
  norm_num at h3

/-- Applied twice, a half twist is the Dehn twist by one turn on each of the bands. -/
theorem apply_apply_band (h : IsHalfTwist b f X F) (i : Fin (n + 1)) (p : Circle × Icc (0 : ℝ) 1) :
    F (F (b i p)) = (b i).twist f 1 (b i p) := by
  rw [AnnularBand.twist_apply, h.apply_band, h.apply_band]
  refine congrArg (b i) (Prod.ext ?_ rfl)
  change p.1 * _ * _ = p.1 * f.turn p.2 ^ (1 : ℤ)
  rw [mul_assoc, ← Circle.exp_add, zpow_one, Profile.turn]
  ring_nf

/-- Applied twice, a half twist fixes the points off the bands. -/
theorem apply_apply_of_notMem (h : IsHalfTwist b f X F) {x : S} (hx : ∀ i, x ∉ range (b i)) :
    F (F x) = x := by
  by_cases hX : x ∈ X
  · exact h.apply_apply x hX
  · rw [h.apply_eq_self x hX hx, h.apply_eq_self x hX hx]

/-- Property. The square of the half twist along a single band is the Dehn twist along the band. -/
theorem mul_self_eq_twist {b : AnnularBand I S} (h : IsHalfTwist (fun _ : Fin 1 => b) f X F) :
    F * F = b.twist f 1 := by
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => apply_apply_of_notMem h fun _ => hx
  rw [← AnnularBand.twist_apply]
  exact apply_apply_band h 0 p

/-- Property. The square of the half twist along two bands is the product of the Dehn twists along
them. -/
theorem mul_self_eq_twist_mul_twist {b : Fin 2 → AnnularBand I S} (h : IsHalfTwist b f X F) :
    F * F = (b 0).twist f 1 * (b 1).twist f 1 := by
  have hd (i j : Fin 2) (hij : i ≠ j) (p : Circle × Icc (0 : ℝ) 1) : b i p ∉ range (b j) :=
    disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩
  refine Homeomorph.ext fun x => ?_
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply]
  by_cases h0 : x ∈ range (b 0)
  · obtain ⟨p, rfl⟩ := h0
    rw [apply_apply_band h, (b 1).twist_apply_of_notMem f 1 (hd 0 1 (by decide) p)]
  by_cases h1 : x ∈ range (b 1)
  · obtain ⟨p, rfl⟩ := h1
    rw [apply_apply_band h, AnnularBand.twist_apply,
      (b 0).twist_apply_of_notMem f 1 (hd 1 0 (by decide) _)]
  · rw [(b 1).twist_apply_of_notMem f 1 h1, (b 0).twist_apply_of_notMem f 1 h0]
    exact apply_apply_of_notMem h (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- Property. A half twist maps the piece to itself. -/
theorem apply_mem (h : IsHalfTwist b f X F) {x : S} (hx : x ∈ X) : F x ∈ X := by
  by_contra hF
  have hFF := h.apply_apply x hx
  by_cases hb : ∃ i, F x ∈ range (b i)
  · obtain ⟨i, ⟨z, t⟩, hp⟩ := hb
    rw [← hp, h.apply_band] at hFF
    rw [← hFF, h.mem_iff] at hx
    rw [← hp, h.mem_iff] at hF
    exact hF hx
  · rw [h.apply_eq_self _ hF (not_exists.1 hb)] at hFF
    exact hF (by rwa [hFF])

/-- Property. A half twist is determined by its bands, its angle function and what it does on the
piece. -/
theorem eq_of_eqOn (hF : IsHalfTwist b f X F) (hG : IsHalfTwist b f X G) (h : EqOn F G X) :
    F = G := by
  refine Homeomorph.ext fun x => ?_
  by_cases hX : x ∈ X
  · exact h hX
  by_cases hb : ∃ i, x ∈ range (b i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hb
    rw [hF.apply_band, hG.apply_band]
  · rw [hF.apply_eq_self x hX (not_exists.1 hb), hG.apply_eq_self x hX (not_exists.1 hb)]

/-- Property. The piece is closed. -/
theorem isClosed_piece (h : IsHalfTwist b f X F) : IsClosed X := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hX
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (h.frontier_subset ⟨hx, fun h => hX (interior_subset h)⟩)
  exact hX ((h.mem_iff i z 1).2 rfl)

/-- Property. The piece and the bands together are a neighbourhood of the piece. -/
theorem union_mem_nhds (h : IsHalfTwist b f X F) {x : S} (hx : x ∈ X) :
    X ∪ ⋃ i, range (b i) ∈ 𝓝 x := by
  by_cases hxi : x ∈ interior X
  · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hxi) subset_union_left
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (h.frontier_subset ⟨subset_closure hx, hxi⟩)
  have hF : F (b i (z, 1)) ≠ b i (z, 1) := by
    rw [apply_boundary h]
    intro h1
    have h2 : -z = z := congrArg Prod.fst ((b i).isEmbedding.injective h1)
    have h3 : -(z : ℂ) = z := congrArg ((↑) : Circle → ℂ) h2
    exact Circle.coe_ne_zero z (self_eq_neg.1 h3.symm)
  filter_upwards [(isOpen_ne_fun F.continuous continuous_id).mem_nhds hF] with y hy
  by_contra hy'
  rw [mem_union, mem_iUnion, not_or, not_exists] at hy'
  exact hy (h.apply_eq_self y hy'.1 hy'.2)

/-- Property. No component of the surface lies in the piece. -/
theorem eq_empty_of_isClopen (h : IsHalfTwist b f X F) {C : Set S} (hC : IsClopen C) (hX : C ⊆ X) :
    C = ∅ := by
  have := h.connected
  refine (isClopen_iff.1 hC).resolve_right fun hu => ?_
  have h1 : b 0 (1, 0) ∈ X := hX (hu ▸ mem_univ _)
  exact zero_ne_one ((h.mem_iff 0 1 0).1 h1)

end General

/-! ### The half turn of a disc -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The twist of the plane about `0` that turns the unit disc by half a turn and fixes the points of
norm at least `2`. -/
noncomputable def planeTurn (f : Profile) : ℂ ≃ₜ ℂ :=
  PlaneTwist.twist Complex.orientation 0
    ⟨fun r => Real.pi * f (2 - r), by have := f.contDiff.continuous; fun_prop⟩

/-- The formula for the twist. -/
private theorem planeTurn_apply (f : Profile) (x : ℂ) :
    planeTurn f x = Circle.exp (Real.pi * f (2 - ‖x‖)) * x :=
  planeTwist_apply _ x

/-- The twist is a half turn of the unit disc. -/
theorem planeTurn_of_norm_le_one (f : Profile) {x : ℂ} (hx : ‖x‖ ≤ 1) : planeTurn f x = -x := by
  obtain ⟨c, hc, hfc⟩ := f.eq_one
  rw [planeTurn_apply, hfc _ (by linarith), mul_one, Circle.coe_exp, Complex.exp_pi_mul_I,
    neg_one_mul]

/-- For each orientation of the plane, the twist is an orientation-preserving diffeomorphism of the
plane with the marked points `1/2` and `-1/2`. -/
theorem planeTurn_mem_diffeoGroup (f : Profile) (o) :
    planeTurn f ∈ Surface.diffeoGroup (I := 𝓘(ℝ, ℂ)) o ({1 / 2, -(1 / 2)} : Set ℂ) := by
  obtain ⟨c, hc, hfc⟩ := f.eq_one
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  have hg : ContDiff ℝ ∞ fun x : ℂ => f (2 - ‖x‖) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      rw [hx, mem_ball_zero_iff] at hy
      exact hfc _ (by linarith)
    · exact f.contDiff.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_norm ℝ hx))
  let Φ (τ : ℝ) : ℂ ≃ₜ ℂ := PlaneTwist.twist Complex.orientation 0
    ⟨fun r => τ * (Real.pi * f (2 - r)), by have := f.contDiff.continuous; fun_prop⟩
  have hΦ (τ : ℝ) (x : ℂ) :
      Φ τ x = Complex.exp ((τ * (Real.pi * f (2 - ‖x‖)) : ℝ) * Complex.I) * x := by
    change 0 + Complex.orientation.rotation (τ * (_ * f (2 - ‖x - 0‖)) : ℝ) (x - 0) = _
    rw [Complex.rotation, Real.Angle.toCircle_coe, zero_add, sub_zero, Circle.coe_exp]
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ q.1 q.2 := by
    simp only [hΦ]
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => f (2 - ‖q.2‖) := hg.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 * (Real.pi * f (2 - ‖q.2‖)) :=
      contDiff_fst.mul (contDiff_const.mul h1)
    exact ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const).cexp.mul contDiff_snd
  have hinv (τ : ℝ) : (Φ τ).symm = Φ (-τ) := Homeomorph.ext fun x => by
    change 0 + Complex.orientation.rotation (-(τ * (_ * f (2 - ‖x - 0‖))) : ℝ) (x - 0) =
      0 + Complex.orientation.rotation (-τ * (_ * f (2 - ‖x - 0‖)) : ℝ) (x - 0)
    rw [neg_mul]
  have hs (τ : ℝ) : ContDiff ℝ ∞ (Φ τ) :=
    ContDiff.comp (g := fun q : ℝ × ℂ => Φ q.1 q.2) (f := fun x => (τ, x)) hsm
      (contDiff_prodMk_right τ)
  have hne : Metric.closedBall (0 : ℂ) 2 ≠ univ := fun h => by
    have h3 : (3 : ℂ) ∈ Metric.closedBall (0 : ℂ) 2 := h ▸ mem_univ _
    norm_num at h3
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × ℂ => Φ q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm.contMDiff
  have hsymm (τ : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ τ).symm := by
    rw [hinv]
    exact (hs _).contMDiff
  have hid (τ : ℝ) (x : ℂ) (hx : x ∉ Metric.closedBall (0 : ℂ) 2) : Φ τ x = x := by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hΦ, hfa _ (by linarith)]
    simp
  have hbij (p : ℂ) : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) p) := by
    rw [mfderiv_id]
    exact Function.bijective_id
  obtain ⟨F, hF, -, hFe, -⟩ := Surface.AnnulusExtension.exists_extend_family
    o (P := ∅) (e := id) Function.injective_id contMDiff_id
    (isCompact_closedBall (0 : ℂ) 2) hne (fun p _ => BoundarylessManifold.isInteriorPoint)
    (fun p _ => hbij p) (disjoint_empty _) hjoint hsymm hid
  have h1 : F 1 = planeTurn f := Homeomorph.ext fun x => by
    rw [planeTurn_apply, Circle.coe_exp]
    exact (hFe 1 x).trans ((hΦ 1 x).trans (by rw [one_mul]))
  refine ⟨h1 ▸ (hF 1).1, ?_⟩
  change planeTurn f '' {1 / 2, -(1 / 2)} = _
  rw [image_pair, planeTurn_of_norm_le_one f (by norm_num),
    planeTurn_of_norm_le_one f (by norm_num), neg_neg, pair_comm]

/-- Example. The half turn of the unit disc, continued by a twist of the annulus around it, is a
half twist.  It exchanges the points `1/2` and `-1/2`, and its square is the Dehn twist along the
annulus. -/
theorem isHalfTwist_planeTurn (f : Profile) :
    IsHalfTwist (fun _ : Fin 1 => planeBand) f (Metric.closedBall 0 1) (planeTurn f) ∧
      planeTurn f (1 / 2) = -(1 / 2) ∧ planeTurn f * planeTurn f = planeBand.twist f 1 := by
  have h : IsHalfTwist (fun _ : Fin 1 => planeBand) f (Metric.closedBall 0 1) (planeTurn f) := by
    refine ⟨inferInstance, fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim,
      fun _ => planeBand_mem_closedBall_iff,
      frontier_closedBall_subset, fun _ z t => ?_, fun x hx => ?_, fun x hx hb => ?_⟩
    · refine (planeTwist_planeBand _ z t).trans ?_
      change planeBand (z * Circle.exp (Real.pi * f (2 - (2 - t))), t) = _
      rw [sub_sub_cancel]
    · have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
      rw [planeTurn_of_norm_le_one f hx', planeTurn_of_norm_le_one f (by rwa [norm_neg]), neg_neg]
    · obtain ⟨c, hc, hfc⟩ := f.eq_zero
      rw [planeTurn_apply, hfc _ (by linarith [two_lt_norm hx (hb 0)]), mul_zero, Circle.exp_zero,
        Circle.coe_one, one_mul]
  exact ⟨h, planeTurn_of_norm_le_one f (by norm_num), mul_self_eq_twist h⟩

/-! ### Turning a handle -/

/-- The reflection `(z, t) ↦ (z, 1 - t)` of the annulus. -/
private noncomputable def flip : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
    (Circle × Icc (0 : ℝ) 1) (Circle × Icc (0 : ℝ) 1) ∞ where
  toFun p := (p.1, unitInterval.symm p.2)
  invFun p := (p.1, unitInterval.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd)

/-- The annulus of the torus over the arc of length `1` about the angle `θ`. -/
private noncomputable def arcBand (θ : ℝ) (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle :=
  (p.1, Circle.exp (θ + p.2 - 1 / 2))

/-- The annulus is smooth. -/
private theorem contMDiff_arcBand (θ : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ (arcBand θ) := by
  have h0 : ContDiff ℝ ∞ (fun s : ℝ => θ + s - 1 / 2) := by fun_prop
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => θ + s - 1 / 2) := h0.contMDiff
  have h2 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have h3 : ContMDiff (𝓡∂ 1) (𝓡 1) ∞
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (θ + t - 1 / 2)) :=
    contMDiff_circleExp.comp (h1.comp h2)
  exact contMDiff_fst.prodMk (h3.comp contMDiff_snd)

/-- The height in the annulus is a function on the torus that is differentiable at the points of the
annulus. -/
private theorem exists_comp_arcBand (θ : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    ∃ R : Circle × Circle → ℝ,
      MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) R (arcBand θ p) ∧
        R ∘ arcBand θ = Subtype.val ∘ Prod.snd := by
  have hsin (t : Icc (0 : ℝ) 1) :
      ((Circle.exp (θ + t - 1 / 2) : ℂ) * (Circle.exp (-θ) : ℂ)).im = Real.sin (t - 1 / 2) := by
    rw [← Circle.coe_mul, ← Circle.exp_add,
      show θ + (t : ℝ) - 1 / 2 + -θ = t - 1 / 2 by ring, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  have hr : DifferentiableAt ℝ
      (fun u : ℂ => Real.arcsin (u * (Circle.exp (-θ) : ℂ)).im + 1 / 2)
      (Circle.exp (θ + p.2 - 1 / 2) : ℂ) := by
    have hl : Differentiable ℝ fun u : ℂ => Complex.imCLM (u * (Circle.exp (-θ) : ℂ)) := by
      fun_prop
    have hcos : 0 < Real.cos (p.2 - 1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [p.2.2.1, Real.two_le_pi],
        by linarith [p.2.2.2, Real.two_le_pi]⟩
    have hsq := Real.sin_sq_add_cos_sq ((p.2 : ℝ) - 1 / 2)
    have ha : DifferentiableAt ℝ Real.arcsin (Real.sin (p.2 - 1 / 2)) := by
      refine Real.differentiableAt_arcsin.2 ⟨fun h => ?_, fun h => ?_⟩
      · rw [h] at hsq
        linarith [pow_pos hcos 2]
      · rw [h] at hsq
        linarith [pow_pos hcos 2]
    rw [← hsin p.2] at ha
    exact (DifferentiableAt.comp (g := Real.arcsin)
      (f := fun u : ℂ => Complex.imCLM (u * (Circle.exp (-θ) : ℂ)))
      (Circle.exp (θ + p.2 - 1 / 2) : ℂ) ha (hl _)).add_const (1 / 2)
  refine ⟨fun x => Real.arcsin ((x.2 : ℂ) * (Circle.exp (-θ) : ℂ)).im + 1 / 2, ?_, ?_⟩
  · have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := by
      haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      exact contMDiff_coe_sphere
    have hk : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun x : Circle × Circle => (x.2 : ℂ)) :=
      hc.comp contMDiff_snd
    have hk' : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
        (fun x : Circle × Circle => (x.2 : ℂ)) (arcBand θ p) := hk.mdifferentiableAt (by simp)
    exact MDifferentiableAt.comp (f := fun x : Circle × Circle => (x.2 : ℂ))
      (g := fun u : ℂ => Real.arcsin (u * (Circle.exp (-θ) : ℂ)).im + 1 / 2)
      (arcBand θ p) hr.mdifferentiableAt hk'
  · funext q
    have h : Real.arcsin (Real.sin (q.2 - 1 / 2)) = q.2 - 1 / 2 :=
      Real.arcsin_sin (by linarith [q.2.2.1, Real.two_le_pi])
        (by linarith [q.2.2.2, Real.two_le_pi])
    change Real.arcsin ((Circle.exp (θ + q.2 - 1 / 2) : ℂ) * (Circle.exp (-θ) : ℂ)).im + 1 / 2 =
      (q.2 : ℝ)
    rw [hsin, h, sub_add_cancel]

/-- The annulus is embedded. -/
private theorem isEmbedding_arcBand (θ : ℝ) : IsEmbedding (arcBand θ) := by
  refine ((contMDiff_arcBand θ).continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
  obtain ⟨R, -, hR⟩ := exists_comp_arcBand θ p
  have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
  have h2 : (p.2 : ℝ) = q.2 :=
    (congrFun hR p).symm.trans ((congrArg R h).trans (congrFun hR q))
  exact Prod.ext h1 (Subtype.ext h2)

/-- A nonzero linear form on a line is injective. -/
private theorem eq_zero_of_apply_eq_zero (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    {o u : EuclideanSpace ℝ (Fin 1)} (ho : B o = 1) (hu : B u = 0) : u = 0 := by
  have h : o 0 • u = u 0 • o := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [mul_comm]
  have h' : B (o 0 • u) = B (u 0 • o) := congrArg B h
  rw [map_smul, map_smul, hu, ho, smul_zero, smul_eq_mul, mul_one] at h'
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simpa using h'.symm

/-- The annulus is immersed. -/
private theorem bijective_mfderiv_arcBand (θ : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    Function.Bijective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) (arcBand θ) p) := by
  obtain ⟨R, hR, hRe⟩ := exists_comp_arcBand θ p
  have hs : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) (arcBand θ) p :=
    (contMDiff_arcBand θ).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.fst : Circle × Circle → Circle)
      (arcBand θ p) := mdifferentiableAt_fst
  have hsn : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p := mdifferentiableAt_snd
  have hvc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    hvc.mdifferentiableAt (by simp)
  have hinj : Function.Injective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) (arcBand θ) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (Prod.fst ∘ arcBand θ) p v = 0 := by
      rw [mfderiv_comp p hf hs]
      exact (congrArg (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1)
        (Prod.fst : Circle × Circle → Circle) (arcBand θ p)) hv).trans (map_zero _)
    have e1' : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1)
        (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) p v = 0 := e1
    rw [mfderiv_fst] at e1'
    have e2 : mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (R ∘ arcBand θ) p v = 0 := by
      rw [mfderiv_comp p hR hs]
      exact (congrArg (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) R (arcBand θ p)) hv).trans
        (map_zero _)
    rw [hRe, mfderiv_comp p hval hsn, mfderiv_snd] at e2
    exact Prod.ext e1' (eq_zero_of_apply_eq_zero
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2)
      (mfderiv_subtype_coe_Icc_one p.2) e2)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) (arcBand θ) p
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The annulus `S¹ × A` of the torus, where the arc `A` consists of the points whose angle is at
most `1/2` in absolute value, and the annulus over the opposite arc `-A`.  The heights in both
increase with the imaginary part of the second coordinate. -/
noncomputable def torusBand : Fin 2 → AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  ![{ toFun := arcBand 0
      isEmbedding := isEmbedding_arcBand 0
      contMDiff := contMDiff_arcBand 0
      bijective_mfderiv := bijective_mfderiv_arcBand 0 },
    { toFun := arcBand Real.pi ∘ flip
      isEmbedding := (isEmbedding_arcBand Real.pi).comp
        flip.toHomeomorph.isEmbedding
      contMDiff := (contMDiff_arcBand Real.pi).comp flip.contMDiff
      bijective_mfderiv := fun p => by
        rw [mfderiv_comp p
          ((contMDiff_arcBand Real.pi).mdifferentiableAt (by simp))
          (flip.contMDiff.mdifferentiableAt (by simp))]
        exact (bijective_mfderiv_arcBand Real.pi _).comp
            (flip.mfderivToContinuousLinearEquiv (by simp) p).bijective }]

/-- The angle between the point `w` of the circle and the real axis. -/
noncomputable def height (w : Circle) : ℝ := Real.arcsin (w : ℂ).im

/-- A point of the circle has the angle `height w` or `π - height w`. -/
private theorem eq_exp_height (w : Circle) :
    w = Circle.exp (height w) ∨ w = Circle.exp (Real.pi - height w) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  rw [height, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h : Real.sin (Real.arcsin (Real.sin θ)) = Real.sin θ :=
    Real.sin_arcsin (Real.neg_one_le_sin θ) (Real.sin_le_one θ)
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h
  · exact Or.inl (Circle.exp_eq_exp.2 ⟨k, by linear_combination hk⟩)
  · exact Or.inr (Circle.exp_eq_exp.2 ⟨k, by linear_combination hk⟩)

/-- The points of the bands at the height `t` have the angle `t - 1/2` to the real axis. -/
private theorem torusBand_apply (i : Fin 2) (z : Circle) (t : Icc (0 : ℝ) 1) :
    (torusBand i (z, t)).1 = z ∧ height (torusBand i (z, t)).2 = t - 1 / 2 := by
  have h : Real.arcsin (Real.sin (t - 1 / 2)) = t - 1 / 2 :=
    Real.arcsin_sin (by linarith [t.2.1, Real.two_le_pi]) (by linarith [t.2.2, Real.two_le_pi])
  fin_cases i
  · refine ⟨rfl, ?_⟩
    change Real.arcsin (Circle.exp (0 + t - 1 / 2) : ℂ).im = _
    rw [zero_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h]
  · refine ⟨rfl, ?_⟩
    change Real.arcsin (Circle.exp (Real.pi + (1 - t) - 1 / 2) : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show Real.pi + (1 - (t : ℝ)) - 1 / 2 = Real.pi - (t - 1 / 2) by ring, Real.sin_pi_sub, h]

/-- Every point with an angle of at most `1/2` to the real axis lies on one of the bands. -/
private theorem exists_torusBand_eq (x : Circle × Circle) (h1 : -(1 / 2) ≤ height x.2)
    (h2 : height x.2 ≤ 1 / 2) :
    ∃ (i : Fin 2) (t : Icc (0 : ℝ) 1), t = height x.2 + 1 / 2 ∧ torusBand i (x.1, t) = x := by
  have ht : height x.2 + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rcases eq_exp_height x.2 with h | h
  · refine ⟨0, ⟨_, ht⟩, rfl, Prod.ext rfl ?_⟩
    change Circle.exp (0 + (height x.2 + 1 / 2) - 1 / 2) = x.2
    rw [zero_add, add_sub_cancel_right]
    exact h.symm
  · refine ⟨1, ⟨_, ht⟩, rfl, Prod.ext rfl ?_⟩
    change Circle.exp (Real.pi + (1 - (height x.2 + 1 / 2)) - 1 / 2) = x.2
    rw [show Real.pi + (1 - (height x.2 + 1 / 2)) - 1 / 2 = Real.pi - height x.2 by ring]
    exact h.symm

/-- The homeomorphism of the torus that turns the circle `S¹ × {w}` by half a turn if the angle of
`w` to the real axis is at least `1/2` and fixes it if the angle is at most `-1/2`. -/
noncomputable def torusTurn (f : Profile) : Circle × Circle ≃ₜ Circle × Circle where
  toFun x := (x.1 * Circle.exp (Real.pi * f (height x.2 + 1 / 2)), x.2)
  invFun x := (x.1 * (Circle.exp (Real.pi * f (height x.2 + 1 / 2)))⁻¹, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    have := f.contDiff.continuous
    unfold height
    fun_prop
  continuous_invFun := by
    have := f.contDiff.continuous
    unfold height
    fun_prop

/-- Example. On the torus, half a turn of an annulus is continued by a half twist along the two
bands next to it.  Its square is the product of the Dehn twists along the two bands. -/
theorem isHalfTwist_torusTurn (f : Profile) :
    IsHalfTwist torusBand f {x | 1 / 2 ≤ height x.2} (torusTurn f) ∧
      torusTurn f * torusTurn f = (torusBand 0).twist f 1 * (torusBand 1).twist f 1 := by
  have hc : Continuous fun x : Circle × Circle => height x.2 := by
    unfold height
    fun_prop
  have h : IsHalfTwist torusBand f {x | 1 / 2 ≤ height x.2} (torusTurn f) := by
    refine ⟨inferInstance, ?_,
      fun i z t => ?_, fun x hx => ?_, fun i z t => ?_, fun x hx => ?_, fun x hx hb => ?_⟩
    · have hd (p q : Circle × Icc (0 : ℝ) 1) : torusBand 0 p ≠ torusBand 1 q := by
        intro h
        have h1 : Circle.exp (0 + p.2 - 1 / 2) = Circle.exp (Real.pi + (1 - q.2) - 1 / 2) :=
          congrArg Prod.snd h
        have h2 := congrArg (fun w : Circle => (w : ℂ).re) h1
        have hpos (t : Icc (0 : ℝ) 1) : 0 < Real.cos (t - 1 / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [t.2.1, Real.two_le_pi],
            by linarith [t.2.2, Real.two_le_pi]⟩
        simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h2
        rw [show Real.pi + (1 - (q.2 : ℝ)) - 1 / 2 = Real.pi - (q.2 - 1 / 2) by ring,
          Real.cos_pi_sub, zero_add] at h2
        linarith [hpos p.2, hpos q.2]
      intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      fin_cases i <;> fin_cases j
      exacts [hij rfl, hd p q hq.symm, hd q p hq, hij rfl]
    · rw [mem_ofPred_eq, (torusBand_apply i z t).2]
      constructor
      · intro h
        exact Subtype.ext (le_antisymm t.2.2 (by rw [Icc.coe_one]; linarith))
      · rintro rfl
        rw [Icc.coe_one]
        norm_num
    · have hx' : 1 / 2 = height x.2 := frontier_le_subset_eq continuous_const hc hx
      obtain ⟨i, t, ht, hi⟩ := exists_torusBand_eq x (by linarith) hx'.ge
      have ht1 : t = 1 := Subtype.ext (by rw [ht, ← hx', Icc.coe_one]; norm_num)
      exact mem_iUnion.2 ⟨i, x.1, ht1 ▸ hi⟩
    · have h2 : (torusBand i (z, t)).2 = (torusBand i (z * Circle.exp (Real.pi * f t), t)).2 := by
        fin_cases i <;> rfl
      refine Prod.ext ?_ h2
      change (torusBand i (z, t)).1 * Circle.exp (Real.pi * f (height (torusBand i (z, t)).2 + 1 / 2)) =
        _
      rw [(torusBand_apply i z t).1, (torusBand_apply i z t).2, (torusBand_apply i _ t).1,
        sub_add_cancel]
    · obtain ⟨c, hc, hfc⟩ := f.eq_one
      have hx' : 1 / 2 ≤ height x.2 := hx
      refine Prod.ext ?_ rfl
      change x.1 * Circle.exp (Real.pi * f (height x.2 + 1 / 2)) *
        Circle.exp (Real.pi * f (height x.2 + 1 / 2)) = x.1
      rw [hfc _ (by linarith), mul_one, mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi,
        mul_one]
    · obtain ⟨c, hc, hfc⟩ := f.eq_zero
      have hx' : height x.2 < 1 / 2 := not_le.1 hx
      have hx2 : height x.2 < -(1 / 2) := by
        by_contra h2
        obtain ⟨i, t, -, hi⟩ := exists_torusBand_eq x (not_lt.1 h2) hx'.le
        exact hb i ⟨_, hi⟩
      refine Prod.ext ?_ rfl
      change x.1 * Circle.exp (Real.pi * f (height x.2 + 1 / 2)) = x.1
      rw [hfc _ (by linarith), mul_zero, Circle.exp_zero, mul_one]
  exact ⟨h, mul_self_eq_twist_mul_twist h⟩

end Published2.SurfaceHalfTwist.Sanity
