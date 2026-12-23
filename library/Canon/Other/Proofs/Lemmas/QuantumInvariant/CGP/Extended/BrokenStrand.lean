import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxStrand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Placement
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# A rising strand broken by two coupons in space

A rising framed curve of space that is straight between the heights one and three is bent to the
left there and cut into the two coupons and their legs, without changes outside the box.

## Main definitions

* `Canon.ModifiedStrand.ribbonsOf`, `Canon.ModifiedStrand.curveRibbons`

## Main results

* `Canon.ModifiedStrand.legs_cases`, `Canon.ModifiedStrand.bentPoint_mem_legs`
* `Canon.ModifiedStrand.exists_brokenStrand`
-/

noncomputable section

open Set Filter Topology Canon.SlicedTangle Canon.Skein
open scoped Manifold ContDiff

namespace Canon.ModifiedStrand

open ColouredTriple (boxNear)

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### Points of ribbons in space -/

/-- The decorated points of ribbons whose colours, points and unit directions are those of `S`,
framed parallel to the plane. -/
def ribbonsOf (S : Set (κ × E3 × E3)) : Set (RibbonPoint κ (𝓡 3) E3) :=
  {d | ∃ q ∈ S, ∃ ρ : ℝ, 0 < ρ ∧
    d = (⟨q.2.1, planeFraming q.2.2⟩, ⟨q.2.1, ρ • q.2.2⟩, q.1)}

/-- The decorated points of a curve with a framing field on the parameters in `[a, b]`. -/
def curveRibbons (P : κ) (c w : ℝ → E3) (a b : ℝ) : Set (RibbonPoint κ (𝓡 3) E3) :=
  {d | ∃ t ∈ Icc a b, ∃ ρ : ℝ, 0 < ρ ∧ d = (⟨c t, w t⟩, ⟨c t, ρ • deriv c t⟩, P)}

/-! ### The bent strand -/

/-- The point of the bent strand at height `z`. -/
def bentPoint (z : ℝ) : E3 := !₂[1 - dent z, 0, z]

/-- The direction of the bent strand at height `z`. -/
def bentDirection (z : ℝ) : E3 := directionOf !₂[-deriv dent z, 0, 1]

lemma deriv_dent_eq_zero {z : ℝ} (h : z ∉ Ioo (1 : ℝ) 3) : deriv dent z = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
  rw [dent_of_notMem h]
  exact (dent_mem x).1

lemma bentPoint_bounds (z : ℝ) : bentPoint z 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ bentPoint z 1 = 0 ∧
    bentPoint z 2 = z := by
  have := dent_mem z
  exact ⟨⟨by simp [bentPoint]; linarith [this.2], by simp [bentPoint]; linarith [this.1]⟩,
    by simp [bentPoint], by simp [bentPoint]⟩

lemma contDiff_bentDirection : ContDiff ℝ ∞ bentDirection := by
  have hd : ContDiff ℝ ∞ fun z => (!₂[-deriv dent z, 0, 1] : E3) :=
    RibbonGraphExamples.contDiff_vec ((contDiff_infty_iff_deriv.1 contDiff_dent).2.neg)
      contDiff_const contDiff_const
  have hne : ∀ z, (!₂[-deriv dent z, 0, 1] : E3) ≠ 0 := fun z e => by
    simpa using congrArg (fun p : E3 => p 2) e
  exact ((hd.norm ℝ hne).inv fun z => (norm_pos_iff.2 (hne z)).ne').smul hd

/-- A leg whose shape is that of the bent strand is drawn as the bent strand. -/
private lemma leg_eq_bent {k p q : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, p + (q - p) * swell u = 1 - dent (k + u / 3)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    leg k p q u = bentPoint (k + u / 3) ∧
      directionOf (deriv (leg k p q) u) = bentDirection (k + u / 3) := by
  refine ⟨by simp [leg, bentPoint, h u hu], ?_⟩
  have hsw := (RibbonGraphExamples.contDiff_swell.differentiable (by simp) u).hasDerivAt
  have hlin : HasDerivAt (fun v : ℝ => k + v / 3) (1 / 3 : ℝ) u := by
    simpa using ((hasDerivAt_id' u).div_const 3).const_add k
  have hA : HasDerivAt (fun v => p + (q - p) * swell v) ((q - p) * deriv swell u) u :=
    (hsw.const_mul (q - p)).const_add p
  have hB : HasDerivAt (fun v => 1 - dent (k + v / 3)) (-(deriv dent (k + u / 3) * (1 / 3))) u :=
    (HasDerivAt.comp (h₂ := dent) (h := fun v => k + v / 3) u
      (contDiff_dent.differentiable (by simp) (k + u / 3)).hasDerivAt hlin).const_sub 1
  have hd : (q - p) * deriv swell u = -(deriv dent (k + u / 3) * (1 / 3)) :=
    (uniqueDiffOn_Icc one_pos u hu).eq_deriv _ hA.hasDerivWithinAt
      (hB.hasDerivWithinAt.congr h (h u hu))
  have hder : deriv (leg k p q) u =
      (1 / 3 : ℝ) • (!₂[-deriv dent (k + u / 3), 0, 1] : E3) := by
    refine (RibbonGraphExamples.deriv_vec hA (hasDerivAt_const u 0) hlin).trans ?_
    ext i; fin_cases i <;> simp [hd]; ring
  rw [hder, RibbonGraphExamples.directionOf_smul (by norm_num)]
  rfl

private lemma lower_shape {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + (1 / 2 - 1) * swell u = 1 - dent (1 + u / 3) := by
  rw [dent, show 3 * (1 + u / 3 - 1) = u by ring, swellStep_of_mem hu,
    swellStep_of_one_le (u := 3 * (3 - (1 + u / 3))) (by linarith [hu.2])]
  ring

private lemma upper_shape {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 + (1 - 1 / 2) * swell u = 1 - dent (1 + 5 / 3 + u / 3) := by
  rw [dent, show 3 * (3 - (1 + 5 / 3 + u / 3)) = 1 - u by ring, swellStep_one_sub,
    swellStep_of_mem hu, swellStep_of_one_le (u := 3 * (1 + 5 / 3 + u / 3 - 1))
      (by linarith [hu.1])]
  ring

/-- Below and above the coupons the bent strand runs through the legs. -/
lemma bentPoint_mem_legs (P V W : κ) {z : ℝ}
    (hz : z ∈ Icc (1 : ℝ) (4 / 3) ∪ Icc (8 / 3) 3) :
    (P, bentPoint z, bentDirection z) ∈ legs P V W 1 := by
  rcases hz with hz | hz
  · have hu : 3 * (z - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine .inl (.inl (.inl ⟨3 * (z - 1), hu, ?_⟩))
    obtain ⟨h1, h2⟩ := leg_eq_bent (k := 1) (fun u hu => lower_shape hu) hu
    rw [show 1 + 3 * (z - 1) / 3 = z by ring] at h1 h2
    exact Prod.ext rfl (Prod.ext h1 h2)
  · have hu : 3 * (z - 8 / 3) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine .inl (.inl (.inr ⟨3 * (z - 8 / 3), hu, ?_⟩))
    obtain ⟨h1, h2⟩ := leg_eq_bent (k := 1 + 5 / 3) (fun u hu => upper_shape hu) hu
    rw [show 1 + 5 / 3 + 3 * (z - 8 / 3) / 3 = z by ring] at h1 h2
    exact Prod.ext rfl (Prod.ext h1 h2)

/-- A point of the legs is one of the bent strand below or above the coupons, or lies between
them; all lie in the box, left of the strand on the right. -/
lemma legs_cases {P V W : κ} {q : κ × E3 × E3} (hq : q ∈ legs P V W 1) :
    ((∃ z ∈ Icc (1 : ℝ) (4 / 3) ∪ Icc (8 / 3) 3, q = (P, bentPoint z, bentDirection z)) ∨
      q.2.1 2 ∈ Icc (5 / 3 : ℝ) (7 / 3)) ∧
    q.2.1 ∈ boxNear 0 ∧ q.2.1 1 = 0 ∧ q.2.1 0 ≤ 1 + bulge (q.2.1 2 - 1) := by
  refine ⟨?_, ?_⟩
  · rcases hq with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)) |
      (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨h1, h2⟩ := leg_eq_bent (k := 1) (fun u hu => lower_shape hu) hu
      exact .inl ⟨1 + u / 3, .inl ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        Prod.ext rfl (Prod.ext h1 h2)⟩
    · obtain ⟨h1, h2⟩ := leg_eq_bent (k := 1 + 5 / 3) (fun u hu => upper_shape hu) hu
      exact .inl ⟨1 + 5 / 3 + u / 3, .inr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        Prod.ext rfl (Prod.ext h1 h2)⟩
    all_goals exact .inr (by simp [leg]; constructor <;> linarith [hu.1, hu.2])
  · rw [raise_legs] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨h0, h1, h2, h3⟩ := legs_zero_bounds hw
    simp only [raise, boxNear, neg_zero, add_zero, sub_zero]
    simp [h1]
    exact ⟨⟨h0, h2.1, by linarith [h2.2]⟩, h3⟩

variable {P V W : κ} (f : Coupon [(P, true)] [(V, true), (W, true)])
  (g : Coupon [(V, true), (W, true)] [(P, true)])

/-- The two coupons with unit framing vectors. -/
private abbrev unitGraph := graph f g ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- The picture of the broken circle consists of what the closed diagram draws. -/
lemma ribbons_unitGraph :
    (RibbonPicture.ofGraph (graph f g ⟨1, right_mem_Icc.2 zero_le_one⟩)).ribbons =
      ribbonsOf (closing P ∪ legs P V W 1) := by
  rw [← drawnStrands_closeUp_legs f g,
    ← drawnStrands_graph f g ⟨1, right_mem_Icc.2 zero_le_one⟩]
  have hb : ∀ e, ∀ t ∈ (unitGraph f g).domain e, (unitGraph f g).velocity e t ≠ 0 ∧
      (unitGraph f g).band e t = ⟨(unitGraph f g).curve e t,
        planeFraming (directionOf ((unitGraph f g).velocity e t))⟩ := by
    rintro (e | e) t ht
    · exact e.elim0
    · rw [velocity_graph f g _ e ht]
      refine ⟨(isPlaneCurve_arc e).deriv_ne_zero t, ?_⟩
      show planeBand 1 (arc e) t = _
      rw [planeBand, factor_one, directionOf, planeFraming_smul]
      rfl
  ext d
  constructor
  · rintro ⟨e, t, ht, ρ, hρ, rfl⟩
    obtain ⟨hv, hband⟩ := hb e t ht
    refine ⟨_, ⟨e, t, ht, rfl⟩, ρ * ‖(unitGraph f g).velocity e t‖,
      mul_pos hρ (norm_pos_iff.2 hv), ?_⟩
    simp only
    rw [hband, directionOf, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), mul_one]
  · rintro ⟨_, ⟨e, t, ht, rfl⟩, ρ, hρ, rfl⟩
    obtain ⟨hv, hband⟩ := hb e t ht
    refine ⟨e, t, ht, ρ * ‖(unitGraph f g).velocity e t‖⁻¹,
      mul_pos hρ (inv_pos.2 (norm_pos_iff.2 hv)), ?_⟩
    simp only
    rw [hband, ← smul_smul]
    rfl

/-- A rising framed curve, straight between the heights one and three, is broken by two coupons
inside the box and left alone outside. The new graph has the two squares as its coupons and no
free end near the box. -/
theorem exists_brokenStrand {c w : ℝ → E3} {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    (hsm : ∃ S : Set ℝ, IsOpen S ∧ Icc a b ⊆ S ∧ ContDiffOn ℝ ∞ c S ∧ ContDiffOn ℝ ∞ w S)
    (hrise : ∀ t ∈ Icc a b, 0 < deriv c t 2)
    (hnear : ∀ t ∈ Icc a b,
      c t 0 ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ c t 1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hbelow : c a 2 < 1 - η) (habove : 3 + η < c b 2)
    (hstraight : ∀ t ∈ Icc a b, c t 2 ∈ Icc (1 : ℝ) 3 →
      c t = !₂[1, 0, c t 2] ∧ w t = !₂[-1, 0, 0] ∧ deriv c t = !₂[0, 0, deriv c t 2])
    (hind : ∀ t ∈ Icc a b, LinearIndependent ℝ ![deriv c t, w t]) :
    ∃ T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3,
      (∀ d : RibbonPoint κ (𝓡 3) E3, d.framed.proj ∈ boxNear 0 →
        (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ ribbonsOf (legs P V W 1))) ∧
      (∀ d : RibbonPoint κ (𝓡 3) E3, d.framed.proj ∈ boxNear η → d.framed.proj ∉ boxNear 0 →
        (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ curveRibbons P c w a b)) ∧
      (RibbonPicture.ofGraph T).coupons = range (fun k : Fin 2 =>
        ((fun p : Icc (0 : ℝ × ℝ) 1 => box k p), labels f g k)) ∧
      ∀ i j k, T.endpoint (i, j) = Sum.inr k →
        (T.edge i ((j : ℕ) : ℝ)).proj ∉ boxNear η := by
  obtain ⟨S, hS, habS, hc, hw⟩ := hsm
  set p : ℝ → E3 := fun t => c t - dent (c t 2) • (!₂[1, 0, 0] : E3)
  set v : ℝ → E3 := fun t => w t + (planeFraming (bentDirection (c t 2)) - !₂[-1, 0, 0])
  have hc2 : ContDiffOn ℝ ∞ (fun t => c t 2) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hc
  have hp : ContDiffOn ℝ ∞ p S :=
    hc.sub ((contDiff_dent.comp_contDiffOn hc2).smul contDiffOn_const)
  have hpf : ContDiff ℝ ∞ planeFraming := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [planeFraming] <;> fun_prop
  have hv : ContDiffOn ℝ ∞ v S :=
    hw.add (((hpf.comp contDiff_bentDirection).comp_contDiffOn hc2).sub contDiffOn_const)
  have hcd : ∀ t ∈ Icc a b, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc.contDiffAt (hS.mem_nhds (habS ht))).differentiableAt (by simp)).hasDerivAt
  have hzd : ∀ t ∈ Icc a b, HasDerivAt (fun u => c u 2) (deriv c t 2) t := fun t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hcd t ht)
  have hmono : StrictMonoOn (fun t => c t 2) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => (hzd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hzd t (interior_subset ht)).deriv]
    exact hrise t (interior_subset ht)
  have hivt : ∀ z ∈ Icc (1 - η) (3 + η), ∃ t ∈ Icc a b, c t 2 = z := fun z hz => by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hab.le
      (fun t ht => (hzd t ht).continuousAt.continuousWithinAt)
      (show z ∈ Icc (c a 2) (c b 2) from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨t, ht, hte⟩
  have hp2 : ∀ t, p t 2 = c t 2 := fun t => by simp [p]
  have hin : ∀ t ∈ Icc a b, c t 2 ∈ Icc (1 : ℝ) 3 → p t = bentPoint (c t 2) ∧
      v t = planeFraming (bentDirection (c t 2)) ∧
      deriv p t = (deriv c t 2 * ‖(!₂[-deriv dent (c t 2), 0, 1] : E3)‖) •
        bentDirection (c t 2) := by
    intro t ht hz
    obtain ⟨hct, hwt, hdt⟩ := hstraight t ht hz
    refine ⟨?_, by simp [v, hwt], ?_⟩
    · simp only [p]
      conv_lhs => arg 1; rw [hct]
      ext i; fin_cases i <;> simp [bentPoint]
    · have hd : HasDerivAt p (deriv c t -
          (deriv dent (c t 2) * deriv c t 2) • (!₂[1, 0, 0] : E3)) t :=
        (hcd t ht).sub (((contDiff_dent.differentiable (by simp) _).hasDerivAt.comp t
          (hzd t ht)).smul_const _)
      rw [hd.deriv, bentDirection, directionOf, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 fun e => by
          simpa using congrArg (fun p : E3 => p 2) e), mul_one]
      conv_lhs => arg 1; rw [hdt]
      ext i; fin_cases i <;> simp
      ring
  have hout : ∀ t ∈ Icc a b, c t 2 ∉ Icc (1 : ℝ) 3 →
      p t = c t ∧ v t = w t ∧ deriv p t = deriv c t := by
    intro t ht hz
    have hnot : c t 2 ∉ Ioo (1 : ℝ) 3 := fun h => hz (Ioo_subset_Icc_self h)
    refine ⟨by simp [p, dent_of_notMem hnot], ?_, ?_⟩
    · have : planeFraming (bentDirection (c t 2)) = !₂[-1, 0, 0] := by
        rw [bentDirection, deriv_dent_eq_zero hnot]
        ext i
        fin_cases i <;> simp [planeFraming, directionOf, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [v, this]
    · refine ((hcd t ht).congr_of_eventuallyEq ?_).deriv
      filter_upwards [(hzd t ht).continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hz)] with u hu
      simp [p, dent_of_notMem fun h => hu (Ioo_subset_Icc_self h)]
  have hindp : ∀ t ∈ Icc a b, LinearIndependent ℝ ![deriv p t, v t] := by
    intro t ht
    by_cases hz : c t 2 ∈ Icc (1 : ℝ) 3
    · obtain ⟨-, hvt, hdt⟩ := hin t ht hz
      have hne : bentDirection (c t 2) ≠ 0 ∧ bentDirection (c t 2) 1 = 0 := by
        refine ⟨fun e => ?_, by simp [bentDirection, directionOf]⟩
        rw [bentDirection, directionOf, smul_eq_zero] at e
        rcases e with e | e
        · exact norm_ne_zero_iff.2 (fun e => by simpa using congrArg (fun p : E3 => p 2) e)
            (inv_eq_zero.1 e)
        · simpa using congrArg (fun p : E3 => p 2) e
      have h := LinearIndependent.pair_iff.1
        (RibbonGraphExamples.linearIndependent_planeFraming hne.2 hne.1)
      rw [hdt, hvt, LinearIndependent.pair_iff]
      intro x y e
      rw [smul_smul] at e
      obtain ⟨hx, hy⟩ := h _ _ e
      refine ⟨(mul_eq_zero.1 hx).resolve_right (mul_pos (hrise t ht) (norm_pos_iff.2 ?_)).ne', hy⟩
      exact fun e => by simpa using congrArg (fun p : E3 => p 2) e
    · obtain ⟨-, hvt, hdt⟩ := hout t ht hz
      rw [hdt, hvt]
      exact hind t ht
  -- the bent strand as a graph
  set θ : ℝ → ℝ := fun τ => a + (b - a) * τ
  have hθ : ∀ τ ∈ Icc (0 : ℝ) 1, θ τ ∈ Icc a b := fun τ hτ =>
    ⟨by simp only [θ]; nlinarith [hτ.1], by simp only [θ]; nlinarith [hτ.2]⟩
  set edge : ℝ → TangentBundle (𝓡 3) E3 := fun τ => ⟨p (θ τ), v (θ τ)⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ edge (Icc 0 1) := by
    have hθc : ContDiffOn ℝ ∞ θ (Icc 0 1) := (by fun_prop : ContDiff ℝ ∞ θ).contDiffOn
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E3))
      (n := ∞)).comp_contMDiffOn
      (((hp.comp hθc fun τ hτ => habS (hθ τ hτ)).prodMk
        (hv.comp hθc fun τ hτ => habS (hθ τ hτ))).contMDiffOn :
        ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E3 × E3) ∞ _ _)
  have hvel : ∀ τ ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (edge u).proj) (Icc 0 1) τ (1 : ℝ) : E3) =
        (b - a) • deriv p (θ τ) := by
    intro τ hτ
    have hd : HasDerivAt θ (b - a) τ := by
      simpa [θ] using ((hasDerivAt_id' τ).const_mul (b - a)).const_add a
    have hpd := ((hp.contDiffAt (hS.mem_nhds (habS (hθ τ hτ)))).differentiableAt
      (by simp)).hasDerivAt
    refine (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin (f := p ∘ θ) (s := Icc (0 : ℝ) 1)
      (x := τ)) (1 : ℝ)).trans ?_
    rw [(hpd.scomp τ hd).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc one_pos τ hτ)]
    exact one_smul ℝ ((b - a) • deriv p (θ τ))
  let Q : RibbonPieces κ Coupon (𝓡 3) E3 :=
    ⟨0, 1, 0, Fin.elim0, fun _ => edge, Fin.elim0, Fin.elim0, fun _ => P, Fin.elim0⟩
  have hpz : ∀ τ ∈ Icc (0 : ℝ) 1, (edge τ).proj 2 = c (θ τ) 2 := fun τ _ => hp2 _
  have hQ : Q.IsValid :=
    { isFramedLinkBand :=
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      smooth_edge := fun _ => hsmooth
      independent_edge := fun _ τ hτ => by
        show LinearIndependent ℝ (M := E3)
          ![mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (edge u).proj) (Icc 0 1) τ (1 : ℝ), v (θ τ)]
        rw [hvel τ hτ, LinearIndependent.pair_iff]
        intro x y e
        rw [smul_smul] at e
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (hindp _ (hθ τ hτ)) _ _ e
        exact ⟨(mul_eq_zero.1 hx).resolve_right (sub_pos.2 hab).ne', hy⟩
      smooth_coupon := fun k => k.elim0
      immersed_coupon := fun k => k.elim0
      injOn_edge := by
        rintro ⟨i, s⟩ hs ⟨j, t⟩ ht e
        refine Prod.ext (Subsingleton.elim (α := Fin 1) i j) ?_
        have h2 := congrArg (fun q : E3 => q 2) e
        simp only [Q] at h2
        rw [hpz s hs, hpz t ht] at h2
        have := hmono.injOn (hθ s hs) (hθ t ht) h2
        exact mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel this)
      injOn_coupon := fun x => x.1.elim0
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun _ _ _ k => k.elim0
      free_notMem := fun _ _ k => k.elim0
      port_used := fun x => x.1.elim0
      attached := fun _ _ k => k.elim0 }
  set T₀ := hQ.toGraph
  have hT₀ : (RibbonPicture.ofGraph T₀).ribbons = curveRibbons P p v a b := by
    ext d
    constructor
    · rintro ⟨e | e, τ, hτ, ρ, hρ, rfl⟩
      · exact Fin.elim0 e
      · refine ⟨θ τ, hθ τ hτ, ρ * (b - a), mul_pos hρ (sub_pos.2 hab), ?_⟩
        rw [← smul_smul, ← hvel τ hτ]
        rfl
    · rintro ⟨t, ht, ρ, hρ, rfl⟩
      have hτ : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])⟩
      have hθt : θ ((t - a) / (b - a)) = t := by
        simp only [θ]
        rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne']
        ring
      refine ⟨.inr (0 : Fin 1), _, hτ, ρ / (b - a), div_pos hρ (sub_pos.2 hab), ?_⟩
      show _ = (edge _, (⟨(edge _).proj, (ρ / (b - a)) •
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (edge u).proj) (Icc 0 1) ((t - a) / (b - a))
          (1 : ℝ) : E3)⟩ : TangentBundle (𝓡 3) E3), P)
      have he : (ρ / (b - a)) • ((b - a) • deriv p (θ ((t - a) / (b - a)))) = ρ • deriv p t := by
        rw [smul_smul, div_mul_cancel₀ _ (sub_pos.2 hab).ne', hθt]
      rw [hvel _ hτ]
      simp only [edge]
      generalize θ ((t - a) / (b - a)) = s at hθt he ⊢
      subst hθt
      exact congrArg (fun x : E3 => ((⟨p s, v s⟩ : TangentBundle (𝓡 3) E3),
        (⟨p s, x⟩ : TangentBundle (𝓡 3) E3), P)) he.symm
  -- the region of the coupons
  set U : Set E3 := {x | x 2 ∈ Ioo (7 / 6 : ℝ) (17 / 6) ∧ x 1 ∈ Ioo (-1 : ℝ) 1 ∧
    -1 < x 0 ∧ x 0 < 3 / 2 + bulge (x 2 - 1)}
  have hp' : ∀ i, Continuous fun x : E3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hbc : Continuous fun x : E3 => 3 / 2 + bulge (x 2 - 1) :=
    continuous_const.add (contDiff_bulge.continuous.comp ((hp' 2).sub continuous_const))
  have hU : IsOpen U := (isOpen_Ioo.preimage (hp' 2)).inter ((isOpen_Ioo.preimage (hp' 1)).inter
    ((isOpen_lt continuous_const (hp' 0)).inter (isOpen_lt (hp' 0) hbc)))
  have hclos : closure U ⊆ {x | x 2 ∈ Icc (7 / 6 : ℝ) (17 / 6) ∧
      x 0 ≤ 3 / 2 + bulge (x 2 - 1)} :=
    closure_minimal (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2.2.2.le⟩)
      ((isClosed_Icc.preimage (hp' 2)).inter (isClosed_le (hp' 0) hbc))
  set X : Finset E3 := {bentPoint (7 / 6), bentPoint (17 / 6)}
  have hbent : ∀ z ∈ Icc (7 / 6 : ℝ) (17 / 6), bentPoint z ∈ U ∪ X := fun z hz => by
    obtain ⟨hx, hy, hz'⟩ := bentPoint_bounds z
    rcases hz.1.eq_or_lt with rfl | h1
    · exact .inr (by simp [X])
    rcases hz.2.eq_or_lt with rfl | h2
    · exact .inr (by simp [X])
    exact .inl ⟨by rw [hz']; exact ⟨h1, h2⟩, by rw [hy]; norm_num, by linarith [hx.1],
      by linarith [hx.2, (bulge_mem (bentPoint z 2 - 1)).1]⟩
  have hlegU : ∀ q ∈ legs P V W 1, q.2.1 2 ∈ Icc (7 / 6 : ℝ) (17 / 6) → q.2.1 ∈ U ∪ X := by
    intro q hq hz
    obtain ⟨hcase, hbox, hy, hx⟩ := legs_cases hq
    rcases hcase with ⟨z, -, rfl⟩ | hm
    · rw [(bentPoint_bounds z).2.2] at hz
      exact hbent z hz
    · exact .inl ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, by rw [hy]; norm_num,
        by have := hbox.1.1; linarith, by linarith⟩
  have hclosing : ∀ q ∈ closing P, q.2.1 2 ∈ Ioo (1 : ℝ) 3 →
      ¬q.2.1 0 < 2 + bulge (q.2.1 2 - 1) := fun q hq hz hx => by
    obtain ⟨z, hz', rfl⟩ := closing_bounds hq (Ioo_subset_Icc_self hz) hx
    simp at hz
    rcases hz' with rfl | rfl <;> linarith [hz.1, hz.2]
  have hT₀U : ∀ t ∈ Icc a b, p t ∈ closure U → p t ∈ U ∪ X := fun t ht hcl => by
    have hz := (hclos hcl).1
    rw [hp2] at hz
    rw [(hin t ht ⟨by linarith [hz.1], by linarith [hz.2]⟩).1]
    exact hbent _ hz
  have hends : ∀ i j k, T₀.endpoint (i, j) = Sum.inr k →
      (T₀.edge i ((j : ℕ) : ℝ)).proj ∉ boxNear η := fun i j k _ hmem => by
    have h2 : p (θ ((j : ℕ) : ℝ)) 2 ∈ Icc (1 - η) (3 + η) := hmem.2.2
    rw [hp2] at h2
    fin_cases j <;> simp [θ] at h2 <;> linarith [h2.1, h2.2]
  have hXnear : (X : Set E3) ⊆ boxNear η := by
    intro x hx
    simp only [X, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Icc (7 / 6 : ℝ) (17 / 6), x = bentPoint z := by
      rcases hx with rfl | rfl
      exacts [⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩]
    obtain ⟨hx, hy, hz'⟩ := bentPoint_bounds z
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  obtain ⟨T, hT, hfree⟩ := RibbonPicture.exists_glue_graph T₀ (unitGraph f g) hU X
    (disjoint_left.2 fun x hx hxU => by
      have h := hxU.1
      simp only [X, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> rw [(bentPoint_bounds _).2.2] at h <;> simp at h)
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := hx.2
      rw [hT₀] at hd
      obtain ⟨t, ht, ρ, hρ, rfl⟩ := hd
      exact hT₀U t ht (closure_mono inter_subset_right hx.1))
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := hx.2
      rw [ribbons_unitGraph] at hd
      obtain ⟨q, hq, ρ, hρ, rfl⟩ := hd
      obtain ⟨hz, hx'⟩ := hclos (closure_mono inter_subset_right hx.1)
      rcases hq with hq | hq
      · exact absurd (by linarith [(hx' : q.2.1 0 ≤ _)] : q.2.1 0 < 2 + bulge (q.2.1 2 - 1))
          (hclosing q hq ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      · exact hlegU q hq hz)
    (fun k => Fin.elim0 k)
    (fun k => .inl fun q hq => by
      obtain ⟨hx, hz⟩ := box_mem (c := k) hq
      refine ⟨?_, ?_, ?_, ?_⟩
      · show box k q 2 ∈ Ioo _ _
        change Fin 2 at k
        fin_cases k <;> simp at hz ⊢ <;> constructor <;> linarith [hz.1, hz.2]
      · show box k q 1 ∈ Ioo _ _
        simp [box, couponBox]
      · show -1 < box k q 0
        linarith [hx.1]
      · show box k q 0 < 3 / 2 + bulge (box k q 2 - 1)
        linarith [hx.2, (bulge_mem (box k q 2 - 1)).1])
    (fun i j k hk hx => hends i j k hk (hXnear hx))
    (fun i j k _ => k.elim0)
    (fun x hx => by
      refine ⟨{y | y 2 ∈ Ioo (1 : ℝ) (4 / 3) ∪ Ioo (8 / 3) 3 ∧ y 0 < 3 / 2},
        ((isOpen_Ioo.union isOpen_Ioo).preimage (hp' 2)).inter
          (isOpen_lt (hp' 0) continuous_const), ?_, fun d hd => ?_⟩
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨.inl (by rw [(bentPoint_bounds _).2.2]; norm_num),
            by linarith [(bentPoint_bounds (7 / 6)).1.2]⟩
        · exact ⟨.inr (by rw [(bentPoint_bounds _).2.2]; norm_num),
            by linarith [(bentPoint_bounds (17 / 6)).1.2]⟩
      · rw [hT₀, ribbons_unitGraph]
        constructor
        · rintro ⟨t, ht, ρ, hρ, rfl⟩
          have hz : c t 2 ∈ Ioo (1 : ℝ) (4 / 3) ∪ Ioo (8 / 3) 3 := by rw [← hp2]; exact hd.1
          obtain ⟨e1, e2, e3⟩ := hin t ht (by
            rcases hz with h | h <;> constructor <;> linarith [h.1, h.2])
          refine ⟨_, .inr (bentPoint_mem_legs P V W (z := c t 2) ?_), ρ *
            (deriv c t 2 * ‖(!₂[-deriv dent (c t 2), 0, 1] : E3)‖), mul_pos hρ (mul_pos
              (hrise t ht) (norm_pos_iff.2 fun e => by
                simpa using congrArg (fun p : E3 => p 2) e)), ?_⟩
          · exact hz.imp (fun h => Ioo_subset_Icc_self h) fun h => Ioo_subset_Icc_self h
          · rw [← smul_smul, ← e3, e1, e2]
        · rintro ⟨q, hq, ρ, hρ, rfl⟩
          obtain ⟨hqz, hqx⟩ := hd
          change q.2.1 2 ∈ _ at hqz
          change q.2.1 0 < _ at hqx
          rcases hq with hq | hq
          · refine absurd ?_ (hclosing q hq ?_)
            · linarith [(bulge_mem (q.2.1 2 - 1)).1]
            · rcases hqz with h | h <;> constructor <;> linarith [h.1, h.2]
          obtain ⟨hcase, -⟩ := legs_cases hq
          rcases hcase with ⟨z, hz, rfl⟩ | hm
          · rw [(bentPoint_bounds z).2.2] at hqz
            obtain ⟨t, ht, hte⟩ := hivt z
              (by rcases hz with h | h <;> constructor <;> linarith [h.1, h.2])
            obtain ⟨e1, e2, e3⟩ := hin t ht (by
              rw [hte]; rcases hz with h | h <;> constructor <;> linarith [h.1, h.2])
            have hpos : 0 < deriv c t 2 * ‖(!₂[-deriv dent (c t 2), 0, 1] : E3)‖ :=
              mul_pos (hrise t ht) (norm_pos_iff.2 fun e => by
                simpa using congrArg (fun p : E3 => p 2) e)
            refine ⟨t, ht, _, div_pos hρ hpos, ?_⟩
            rw [e1, e2, e3, smul_smul, div_mul_cancel₀ _ hpos.ne', hte]
          · exfalso
            rcases hqz with h | h <;> linarith [h.1, h.2, hm.1, hm.2])
    (R := boxNear η) (fun i j k hk h => hends i j k hk h.1)
    (fun i j k _ => k.elim0)
  have hTr : ∀ d : RibbonPoint κ (𝓡 3) E3, d ∈ (RibbonPicture.ofGraph T).ribbons ↔
      (d ∈ curveRibbons P p v a b ∧ d.framed.proj ∉ U) ∨
        (d ∈ ribbonsOf (closing P ∪ legs P V W 1) ∧ d.framed.proj ∈ U) := fun d => by
    rw [hT, ← hT₀, ← ribbons_unitGraph f g]
    rfl
  have hlegsOnly : ∀ q ∈ closing P ∪ legs P V W 1, q.2.1 ∈ U → q ∈ legs P V W 1 :=
    fun q hq hqU => hq.resolve_left fun h => hclosing q h
      ⟨by linarith [hqU.1.1], by linarith [hqU.1.2]⟩ (by linarith [hqU.2.2.2])
  refine ⟨T, fun d hd => ?_, fun d hd hd0 => ?_, ?_, hfree⟩
  · rw [hTr]
    constructor
    · rintro (⟨⟨t, ht, ρ, hρ, rfl⟩, hnU⟩ | ⟨⟨q, hq, ρ, hρ, rfl⟩, hqU⟩)
      · have hz : c t 2 ∈ Icc (1 : ℝ) 3 := by
          have := hd.2.2
          simp only [hp2, sub_zero, add_zero] at this
          exact this
        obtain ⟨e1, e2, e3⟩ := hin t ht hz
        change p t ∉ U at hnU
        rw [e1] at hnU
        refine ⟨_, bentPoint_mem_legs P V W (z := c t 2) ?_, ρ *
          (deriv c t 2 * ‖(!₂[-deriv dent (c t 2), 0, 1] : E3)‖), mul_pos hρ (mul_pos
            (hrise t ht) (norm_pos_iff.2 fun e => by
              simpa using congrArg (fun p : E3 => p 2) e)), ?_⟩
        · rcases le_or_gt (c t 2) (7 / 6) with h | h
          · exact .inl ⟨hz.1, by linarith⟩
          rcases le_or_gt (17 / 6) (c t 2) with h' | h'
          · exact .inr ⟨by linarith, hz.2⟩
          refine absurd ?_ hnU
          obtain ⟨hx, hy, hz'⟩ := bentPoint_bounds (c t 2)
          exact ⟨by rw [hz']; exact ⟨h, h'⟩, by rw [hy]; norm_num, by linarith [hx.1],
            by linarith [hx.2, (bulge_mem (bentPoint (c t 2) 2 - 1)).1]⟩
        · rw [← smul_smul, ← e3, e1, e2]
      · exact ⟨q, hlegsOnly q hq hqU, ρ, hρ, rfl⟩
    · rintro ⟨q, hq, ρ, hρ, rfl⟩
      by_cases hqU : q.2.1 ∈ U
      · exact .inr ⟨⟨q, .inr hq, ρ, hρ, rfl⟩, hqU⟩
      left
      refine ⟨?_, hqU⟩
      obtain ⟨hcase, hbox, hy, hx⟩ := legs_cases hq
      rcases hcase with ⟨z, hz, rfl⟩ | hm
      · obtain ⟨t, ht, hte⟩ := hivt z
          (by rcases hz with h | h <;> constructor <;> linarith [h.1, h.2])
        obtain ⟨e1, e2, e3⟩ := hin t ht (by
          rw [hte]; rcases hz with h | h <;> constructor <;> linarith [h.1, h.2])
        have hpos : 0 < deriv c t 2 * ‖(!₂[-deriv dent (c t 2), 0, 1] : E3)‖ :=
          mul_pos (hrise t ht) (norm_pos_iff.2 fun e => by
            simpa using congrArg (fun p : E3 => p 2) e)
        refine ⟨t, ht, _, div_pos hρ hpos, ?_⟩
        rw [e1, e2, e3, smul_smul, div_mul_cancel₀ _ hpos.ne', hte]
      · exact absurd ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, by rw [hy]; norm_num,
          by have := hbox.1.1; linarith, by linarith⟩ hqU
  · rw [hTr]
    constructor
    · rintro (⟨⟨t, ht, ρ, hρ, rfl⟩, hnU⟩ | ⟨⟨q, hq, ρ, hρ, rfl⟩, hqU⟩)
      · have hz : c t 2 ∉ Icc (1 : ℝ) 3 := fun hz => hd0 (by
          show p t ∈ boxNear 0
          rw [(hin t ht hz).1]
          obtain ⟨hx, hy, hz'⟩ := bentPoint_bounds (c t 2)
          exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩,
            by rw [hz']; simpa using hz⟩)
        obtain ⟨e1, e2, e3⟩ := hout t ht hz
        exact ⟨t, ht, ρ, hρ, by rw [e1, e2, e3]⟩
      · exact absurd (legs_cases (hlegsOnly q hq hqU)).2.1 hd0
    · rintro ⟨t, ht, ρ, hρ, rfl⟩
      have hz : c t 2 ∉ Icc (1 : ℝ) 3 := fun hz => hd0 (by
        show c t ∈ boxNear 0
        obtain ⟨hx, hy⟩ := hnear t ht
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          by simpa using hz⟩)
      obtain ⟨e1, e2, e3⟩ := hout t ht hz
      refine .inl ⟨⟨t, ht, ρ, hρ, by rw [e1, e2, e3]⟩, fun h => hz ?_⟩
      exact ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  · rw [hT]
    ext q
    constructor
    · rintro (⟨⟨k, -⟩, -⟩ | ⟨hq, -⟩)
      · exact k.elim0
      · exact hq
    · rintro ⟨k, rfl⟩
      refine .inr ⟨⟨k, rfl⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
      have h := box_mem (c := k) (left_mem_Icc.2 (zero_le_one' (ℝ × ℝ)))
      refine ⟨?_, by simp [box, couponBox], by show -1 < box k 0 0; linarith [h.1.1], ?_⟩
      · show box k 0 2 ∈ _
        fin_cases k <;> simp at h ⊢ <;> constructor <;> linarith [h.2.1, h.2.2]
      · show box k 0 0 < 3 / 2 + bulge (box k 0 2 - 1)
        linarith [h.1.2, (bulge_mem (box k 0 2 - 1)).1]

end Canon.ModifiedStrand

end
