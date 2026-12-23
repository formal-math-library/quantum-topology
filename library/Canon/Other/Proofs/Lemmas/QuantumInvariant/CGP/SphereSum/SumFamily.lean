import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapColumn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CubeBelow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CubeReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumMoved
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue

/-!
# Sums varied in a column across the sphere

Triples that differ from a sum only in a thin column across the sphere of the sum have invariants
that are one linear function of the drawings shown there followed by a morphism out of the ends
that cross.

## Main results

* `Canon.ColouredTriple.IsSphereSum.sum_mul_eq_zero_of_showsInCube`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y₁ Y₂ : ColouredTriple r}

namespace ColouredTriple

/-- A class that agrees with that of the triple outside a set has its values on loops there. -/
lemma AgreesOutside.omega_loop_eq
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier}
    {w : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {B : Set X.manifold.carrier} (h : X.AgreesOutside T w B) (c : C(Circle, ↥X.graph.imageᶜ))
    (c' : C(Circle, ↥T.imageᶜ)) (hcc : ∀ u, (c u : X.manifold.carrier) = c' u)
    (hB : ∀ u, (c' u : X.manifold.carrier) ∉ B) :
    w (loopHomologyClass c') = X.omega (loopHomologyClass c) := by
  obtain ⟨j, j', hj, hj', hw⟩ := h
  set γ : C(Circle, ↥(X.graph.image ∪ B)ᶜ) :=
    ⟨fun u => ⟨c u, fun hm => hm.elim (c u).2 (hcc u ▸ hB u)⟩, by fun_prop⟩
  have e : j.comp γ = c := ContinuousMap.ext fun u => Subtype.ext (hj _)
  have e' : j'.comp γ = c' := ContinuousMap.ext fun u => Subtype.ext ((hj' _).trans (hcc u))
  rw [← e, ← e', ← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass]
  exact hw _

variable {φ₁ : E3 → Y₁.manifold.carrier} {φ₂ : E3 → Y₂.manifold.carrier}
  {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- **Sums varied in a column.** Triples that agree with a sum outside a thin column across its
sphere, below the middle, and show diagrams there, have invariants with every linear relation
that the diagrams have after each morphism out of the ends that cross. -/
theorem IsSphereSum.sum_mul_eq_zero_of_showsInCube (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hc₁ : ConnectedSpace Y₁.manifold.carrier) (hc₂ : ConnectedSpace Y₂.manifold.carrier)
    (hY₁ : Y₁.IsCompatible) (hY₂ : Y₂.IsCompatible)
    (hω₁ : ∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
      ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hω₂ : ∃ γ : C(Circle, ↥Y₂.graph.imageᶜ),
      ∀ m : ℤ, Y₂.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hP : ∃ e ∈ t, Projective e.1) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20))
    {x' : Fin t.length → ℝ} (hx : ∀ j, x j = c * x' j) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 10))
    {χ : E3 → X.manifold.carrier} (hχi : Injective χ)
    (hχ : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e₁ (φ₁ (capColumn c z)))
    {n : ℕ} (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
    (hG : ∀ i, (G i).numEnds = 0)
    (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t)
    (P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hshow : ∀ i, ShowsInCube χ (G i) (d i) δ x' x' (P i))
    (hsame : ∀ i, (RibbonPicture.ofGraph (G i)).restrict (χ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph X.graph).restrict (χ '' closedBox)ᶜ)
    (hclass : ∀ i, X.AgreesOutside (G i) (η i) (χ '' closedBox)) (a : Fin n → ℂ)
    (hsum : ∀ f : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      (∑ i, a i • (d i).eval id fun _ _ f => f) ≫ f = 0)
    (v : Fin n → ℂ) (hv : ∀ i, IsCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i)) :
    ∑ i, a i * v i = 0 := by
  classical
  have hread := fun (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier)
    (_ : X.IsCompatible) => X.exists_surgery_isReadBy hc
  obtain ⟨L₂, τ₂, ψ₂, σ₂, hτ₂, hg₂, hcore₂, hclass₂, hk₂, hd₂⟩ :=
    exists_turnRead hread Y₂ hc₂ hY₂ hω₂ h.chart₂
  obtain ⟨L₁, τ₁, ψ₁, σ₁, hτ₁, hg₁, hcore₁, hclass₁, hpole₁, hk₁, hd₁⟩ :=
    exists_chartRead hread Y₁ hc₁ hY₁ hω₁ h.chart₁
  obtain ⟨hap, ψ, σ, G₀, g₀, G₁, g₁, hτ, hg, hS, hpic, hcore, hpole, hψ⟩ :=
    h.exists_reading hg₁ hτ₁ hcore₁ hclass₁ hpole₁ hk₁ hd₁ hg₂ hτ₂ hcore₂ hclass₂ hk₂ hd₂
  obtain ⟨R, hR, hRe⟩ := hS.row
  have hcollar : collarShell ⊆ (closedBall (0 : E3) 1)ᶜ := fun z hz hm => by
    linarith [mem_closedBall_zero_iff.1 hm, hz.1]
  have hGc : (RibbonPicture.ofGraph G₀.1).restrict collarShell = R := by
    rw [← RibbonPicture.restrict_restrict _ hcollar, hS.outside,
      RibbonPicture.restrict_restrict _ hcollar, hRe]
  obtain ⟨B, hB⟩ := exists_motion_ballBox
  set f := B.symm.toFun 1 with hfdef
  have hbf : ∀ w, ballBox (f w) = w := fun w => hB ▸ B.right_inv 1 w
  have hfb : ∀ u, f (ballBox u) = u := fun u => hB ▸ B.left_inv 1 u
  have hfd : Differentiable ℝ f := (B.symm.smooth_at 1).differentiable (by simp)
  set A : E3 → E3 := axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0]
  have hcap : ∀ z, capColumn c z = ballBox (A z) := fun z => rfl
  -- the column seen by the reading
  set U := columnBox (-(1 + δ)) (1 + δ)
  set K := capColumn c '' closedBox
  set F := ψ ∘ toSphereThree
  have hnorm : ∀ z ∈ U, ‖capColumn c z‖ ∈ Ioo (2 : ℝ) 3 := fun z hz =>
    norm_capColumn_mem (Ioc_subset_Icc_self hc)
      (columnBox_subset (by linarith [hδ.2]) (by linarith [hδ.2]) hz)
  have hFχ : ∀ z ∈ U, F (capColumn c z) = χ z := fun z hz => by
    obtain ⟨h2, h3⟩ := hnorm z hz
    rw [hχ z hz, ← (hk₁ _ (mem_closedBall_zero_iff.2 (by linarith))).2]
    exact hψ _ fun hm => by
      linarith [mem_closedBall_zero_iff.1 (toSphereThree_injective.mem_set_image.1 hm)]
  have hbox : closedBox ⊆ U := closedBox_subset_columnBox hδ.1.le
  have hFK : F '' K = χ '' closedBox := by
    rw [image_image]
    exact image_congr fun z hz => hFχ z (hbox hz)
  have hcirc₁ : ∀ i s, L₁.curve i s ∉ closedBall (0 : E3) 4 := fun i s => by
    rw [← hg₁.tubes.core i s]; exact hd₁ i _
  have hcirc₂ : ∀ j s, L₂.curve j s ∈ ball (0 : E3) 1 := fun j s => by
    rw [← hg₂.tubes.core j s]; exact hd₂ j _
  have hoff : ∀ w : E3, 2 < ‖w‖ → ‖w‖ < 3 → w ∉ (L₁.join L₂ hap).toLink.image :=
    fun w h2 h3 hm => by
      rcases (SpatialFramedLink.image_join hap).le hm with hm | hm
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hm
        exact hcirc₁ i s (mem_closedBall_zero_iff.2 (by linarith))
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hm
        linarith [mem_ball_zero_iff.1 (hcirc₂ j s)]
  have hLK : Disjoint (L₁.join L₂ hap).toLink.image K := disjoint_right.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    exact hoff _ (hnorm z (hbox hz)).1 (hnorm z (hbox hz)).2
  -- the members read by the same link
  choose Gi gi hRi hPi hKi hsubi hdeg _ using fun i =>
    hS.read.exists_cubeReading hg hpic hcore hpole
      (Skein.RibbonTangle.isCompact_closedBox.image (contDiff_capColumn c).continuous) hLK (G i)
      (hG i) (η i) (hFK ▸ hsame i) (S := ∅) fun γ γ' hγ hγ' => (hclass i).omega_loop_eq γ γ' hγ
        fun u hu => hγ' u (.inl (hFK.symm ▸ hu))
  have hgi : ∀ i k, gi i k = g₀ k := fun i k =>
    hdeg i k univ isOpen_univ (subset_univ _) (disjoint_empty _)
  choose α hα using fun k => QuotientAddGroup.mk_surjective (g₀ k)
  set Ω : Fin (L₁.join L₂ hap).numComponents → UnrolledWeightModule r →₀ ℂ :=
    fun k => kirbyColour r (α k)
  have hΩ : ∀ i k, IsKirbyColour r (gi i k) (Ω k) := fun i k =>
    ⟨α k, fun m e => hS.nonintegral k m (by rw [← hα k, e]), (hα k).trans (hgi i k).symm, rfl⟩
  -- what a member shows in the column
  have hin : ∀ i, (RibbonPicture.ofGraph (Gi i).1).restrict K =
      ((P i).restrict closedBox).map (capColumn c) := fun i => by
    have hpts : ∀ z ∈ ((P i).restrict closedBox).points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 :=
      (hshow i).isDrawing.1
    have hU : ∀ z ∈ ((P i).restrict closedBox).points, z ∈ U := fun z hz =>
      hbox fun k => by
        fin_cases k
        exacts [(hpts z hz).1.le, (hpts z hz).2.1, (hpts z hz).2.2.le]
    have hdir : ∀ q ∈ ((P i).restrict closedBox).ribbons, q.direction.proj = q.framed.proj :=
      fun q hq => hχi (RibbonPicture.direction_proj (G i) _
        ((congrArg RibbonPicture.ribbons (hshow i).restrict_eq).symm.subset ⟨q, hq.1, rfl⟩).1)
    refine RibbonPicture.eq_of_map_eq hg.injOn_comp_toSphereThree
      (fun z hz => (bijective_differential (hg.isLocalDiffeomorphAt_comp_toSphereThree hz)
        (by simp)).injective)
      ((RibbonPicture.points_restrict_subset _ _).trans ((RibbonPicture.points_ofGraph _).le.trans
        fun z hz => disjoint_right.1 (hRi i).disjoint hz)) ?_
      (fun q hq => RibbonPicture.direction_proj (Gi i).1 q hq.1) ?_ ?_
    · rw [RibbonPicture.points_map]
      rintro _ ⟨z, hz, rfl⟩
      exact hoff _ (hnorm z (hU z hz)).1 (hnorm z (hU z hz)).2
    · rintro _ ⟨q, hq, rfl⟩
      exact congrArg (capColumn c) (hdir q hq)
    rw [RibbonPicture.map_map_of_eventuallyEq (g := capColumn c) (f := F) (k := χ) hdir
      (fun z hz => ?_)
      (fun z _ => ((contDiff_capColumn c).differentiable (by simp) z).mdifferentiableAt)
      (fun z hz => (hg.isLocalDiffeomorphAt_comp_toSphereThree
        (hoff _ (hnorm z (hU z hz)).1 (hnorm z (hU z hz)).2)).mdifferentiableAt (by simp))]
    · have e : ((P i).restrict closedBox).map χ =
          (RibbonPicture.ofGraph (G i)).restrict (χ '' closedBox) := by
        rw [← RibbonPicture.restrict_restrict (RibbonPicture.ofGraph (G i)) (image_mono hbox),
          (hshow i).restrict_eq, RibbonPicture.restrict_map, hχi.preimage_image]
      rw [e, ← hPi i, RibbonPicture.restrict_map, ← hFK]
      refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
      rw [RibbonPicture.points_ofGraph] at hz
      refine ⟨fun hm => mem_image_of_mem F hm, fun ⟨w, hw, e⟩ => ?_⟩
      rwa [← hg.injOn_comp_toSphereThree (disjoint_right.1 hLK hw)
        (disjoint_right.1 (hRi i).disjoint hz) e]
    · obtain ⟨h0, h1, h2⟩ := hpts z hz
      have hnhds : ∀ (k : Fin 3) (b : ℝ), |z k| < b → ∀ᶠ w : E3 in 𝓝 z, |w k| < b := fun k b hk =>
        (isOpen_lt (f := fun w : E3 => |w k|) (by fun_prop) continuous_const).mem_nhds hk
      filter_upwards [hnhds 0 1 h0, hnhds 1 (1 + δ) (by linarith [hδ.1]), hnhds 2 1 h2]
        with w w0 w1 w2
      exact hFχ w ⟨w0.le, w2.le, by linarith [(_root_.abs_lt.1 w1).1],
        by linarith [(_root_.abs_lt.1 w1).2]⟩
  have hstrand : ∀ i, (Gi i).HasProjectiveStrand := fun i => by
    obtain ⟨e, het, hproj⟩ := hP
    obtain ⟨j, rfl⟩ := List.get_of_mem het
    obtain ⟨q, hq, hqz⟩ := (hshow i).below.covered j (-1) ⟨by linarith [hδ.1], le_rfl⟩
    have hmem : q.framed.proj ∈ closedBox := by
      rw [show q.framed.proj = _ from hqz]
      intro k
      fin_cases k <;> simp [((hshow i).below.abs_lt j).le]
    obtain ⟨⟨e', u, -, b, -, hb⟩, -⟩ := (congrArg RibbonPicture.ribbons (hin i)).symm.subset
      (mem_image_of_mem _ (show q ∈ ((P i).restrict closedBox).ribbons from ⟨hq, hmem⟩))
    have hcol := ((hshow i).below.isEnd (y := -1) ⟨by linarith [hδ.1], le_rfl⟩ hq hqz).1
    refine ⟨e', ?_⟩
    have hc' : (Gi i).1.strandColour e' = (t.get j).1 :=
      (congrArg RibbonPoint.colour hb).symm.trans hcol
    rwa [hc']
  simp only [fun i => (hv i).eq_normalizedValue hτ hg (hRi i)
    (fun k m => (hgi i k).trans_ne (hS.nonintegral k m)) (hstrand i) (hΩ i)]
  -- everything moved into the box
  choose G' hG' _ hGv using fun i => (Gi i).exists_moved_valueWithLoops B.symm
  obtain ⟨G₀', hG₀', hG₀i, -⟩ := G₀.exists_moved_valueWithLoops B.symm
  have hpre : f ⁻¹' (A '' closedBox) = K := Set.ext fun w =>
    ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, by rw [hcap, e]; exact hbf w⟩, by
      rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hcap z ▸ hfb (A z)).symm⟩⟩
  have hrows := SpaceRibbonGraph.restrict_collar_of_moved hB hG₀' hGc
  have hLG : Disjoint (L₁.join L₂ hap).toLink.image G₀.1.image := hS.read.disjoint
  have key := SpaceRibbonGraph.sum_valueWithLoops_eq_zero_of_cube_below hP
    (hR.isCollared hrows) (by norm_num)
    (hR.isStraightRow (RibbonPicture.direction_proj G₀'.1) hrows (by norm_num))
    (hR.isStraightRow_top hrows Fin.elim0) (c := c) ⟨hc.1, by linarith [hc.2]⟩ hx G' d
    (fun i => (P i).restrict closedBox) (fun i => (hshow i).isDrawing)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) a hsum
    (L := ((L₁.join L₂ hap).stage B.symm 1).toFramedLink) (L₁ := (L₁.stage B.symm 1).toFramedLink)
    (L₂ := (L₂.stage B.symm 1).toFramedLink) finSumFinEquiv.symm
    (SpatialFramedLink.band_stage_join hap B.symm) ?_ ?_ ?_ ?_
    (fun k => Ω (Fin.castAdd _ k)) (fun k => Ω (Fin.natAdd _ k))
  · have hΩe : ∀ k, Sum.elim (fun k => Ω (Fin.castAdd _ k)) (fun k => Ω (Fin.natAdd _ k))
        (finSumFinEquiv.symm k) = Ω k := fun k => by
      induction k using Fin.addCases with
      | left k => rw [finSumFinEquiv_symm_apply_castAdd]; rfl
      | right k => rw [finSumFinEquiv_symm_apply_natAdd]; rfl
    have key' : ∑ i, a i * (Gi i).valueWithLoops (L₁.join L₂ hap).toFramedLink Ω = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_) key
      exact (hGv i _ Ω).symm.trans (congrArg _ (funext hΩe).symm)
    simp only [SpatialFramedLink.normalizedValue, mul_div_assoc']
    rw [← Finset.sum_div, key', zero_div]
  · have hle : ∀ y : ℝ, |y| = 1 → columnBox y y ⊆ closedBox := fun y hy z hz k => by
      fin_cases k
      exacts [hz.1, (abs_le.2 ⟨(abs_le.1 hy.le).1.trans hz.2.2.1,
        hz.2.2.2.trans (abs_le.1 hy.le).2⟩), hz.2.1]
    exact ⟨(hshow i).below.restrict (by linarith [hδ.1]) le_rfl (hle _ (by norm_num)),
      (hshow i).above.restrict le_rfl (by linarith [hδ.1]) (hle _ (by norm_num))⟩
  · rw [SpaceRibbonGraph.restrict_of_moved (hG' i), hpre, hin i,
      RibbonPicture.map_map_of_eventuallyEq (P := (P i).restrict closedBox) (g := capColumn c)
        (f := f) (k := A) (fun q hq => hχi (RibbonPicture.direction_proj (G i) _
          ((congrArg RibbonPicture.ribbons (hshow i).restrict_eq).symm.subset
            ⟨q, hq.1, rfl⟩).1))
        (fun z _ => Eventually.of_forall fun w => hfb (A w))
        (fun z _ => ((contDiff_capColumn c).differentiable (by simp) z).mdifferentiableAt)
        (fun z _ => (hfd _).mdifferentiableAt)]
  · rw [SpaceRibbonGraph.restrict_of_moved (hG' i), SpaceRibbonGraph.restrict_of_moved hG₀',
      preimage_compl, hpre, hKi i]
  · rw [SpatialFramedLink.image_stage_toFramedLink]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hm
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hw
    refine hcirc₁ k s (ball_subset_closedBall ?_)
    rw [← hbf (L₁.curve k s)]
    exact ballBox_mem_ball hm.1 ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩ hm.2.1
  · rw [SpatialFramedLink.image_stage_toFramedLink]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨u, hu, e⟩ := closedBall_one_subset_ballBox (ball_subset_closedBall (hcirc₂ k s))
    rw [← e]
    show f (ballBox u) ∈ _
    rw [hfb]
    exact hu
  · rw [SpatialFramedLink.image_stage_toFramedLink, hG₀i,
    disjoint_image_iff (B.symm.injective_at 1)]
    exact hLG.mono_left (subset_union_left.trans (SpatialFramedLink.image_join hap).ge)
  · rw [SpatialFramedLink.image_stage_toFramedLink, hG₀i,
    disjoint_image_iff (B.symm.injective_at 1)]
    exact hLG.mono_left (subset_union_right.trans (SpatialFramedLink.image_join hap).ge)

end ColouredTriple

end Canon

end
