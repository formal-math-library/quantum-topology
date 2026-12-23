import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Lifts
import Canon.Other.Proofs.Lemmas.Topology.SegmentValue

/-!
# The intervals of a modified diagram

Let two diagrams agree outside disjoint windows, in each of which both have a shape of two paths
between the ends of the axes. Each path of a shape lifts to a parameter interval of its diagram, a
passage, and outside the passages a curve of one diagram runs on a curve of the other. So a
transitive relation of parameters that holds for the free intervals and for the passages holds for
all intervals, and the value of an interval in the fundamental group of the free points is a
product of values of intervals of the other diagram and of passages, whose values depend only on
their ends.

## Main results

* `Canon.MarkedSurface.IsPlanarWindow.segmentValue_eq_segmentValue`;
* `Canon.MarkedSurface.CurveDiagram.exists_lift_Icc`,
  `Canon.MarkedSurface.CurveDiagram.exists_eq_lift`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A window as a map into the free points. -/
def IsPlanarWindow.toFreePoints {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) : C(EuclideanSpace ℝ (Fin 2), S.freePoints) :=
  ⟨fun z => ⟨φ z, hφ.mem_freePoints z⟩, hφ.1.continuous.subtype_mk _⟩

/-- The value of a segment in a window comes from a path in the plane. -/
lemma IsPlanarWindow.exists_plane_path {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) {x₀ : S.freePoints} {f : ℝ → S.carrier} {a b : ℝ}
    (hf : RunsIn x₀ f (uIcc a b)) (hfr : MapsTo f (uIcc a b) (range φ)) :
    ∃ (α : Path (Function.invFun φ (f b)) (Function.invFun φ (f a)))
      (hy : Joined x₀ (hφ.toFreePoints _)) (hz : Joined x₀ (hφ.toFreePoints _)),
      segmentValue x₀ f a b = throughLoop hy hz (α.map hφ.toFreePoints.continuous) := by
  let ψ := hφ.toFreePoints
  have hinv : ContinuousOn (Function.invFun φ) (range φ) := fun _ ⟨z, hz⟩ =>
    hz ▸ (hφ.contMDiffAt_invFun z).continuousAt.continuousWithinAt
  let k : C(ℝ, ℝ) := ⟨fun t => projIcc (min a b) (max a b) min_le_max t,
    continuous_subtype_val.comp continuous_projIcc⟩
  have hk : ∀ t, k t ∈ uIcc a b := fun t => (projIcc _ _ min_le_max t).2
  let G : C(ℝ, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun t => Function.invFun φ (f (k t)), hinv.comp_continuous
      (hf.1.comp_continuous k.continuous hk) fun t => hfr (hk t)⟩
  have hG : ∀ t, φ (G t) = f (k t) := fun t => Function.invFun_eq (hfr (hk t))
  have hj : ∀ t, Joined x₀ (ψ (G t)) := fun t => by
    obtain ⟨h1, h2⟩ := hf.2 _ (hk t)
    rwa [show ψ (G t) = ⟨f (k t), h1⟩ from Subtype.ext (hG t)]
  have hkt : ∀ t ∈ uIcc a b, k t = t := fun t ht => by
    show ((projIcc _ _ min_le_max t : Icc _ _) : ℝ) = t
    rw [projIcc_of_mem _ ht]
  have ea : Function.invFun φ (f a) = G a :=
    congrArg (fun t => Function.invFun φ (f t)) (hkt a left_mem_uIcc).symm
  have eb : Function.invFun φ (f b) = G b :=
    congrArg (fun t => Function.invFun φ (f t)) (hkt b right_mem_uIcc).symm
  refine ⟨((Path.segment b a).map G.continuous).cast eb ea, eb ▸ hj b, ea ▸ hj a, ?_⟩
  rw [segmentValue_eq hf (ψ.comp G) hj fun t ht => by
    show φ (G t) = f t
    rw [hG, hkt t ht]]
  exact throughLoop_congr fun _ => rfl

/-- Curves in one window with the same ends have one value. -/
theorem IsPlanarWindow.segmentValue_eq_segmentValue {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) {x₀ : S.freePoints} {f g : ℝ → S.carrier} {a b c d : ℝ}
    (hf : RunsIn x₀ f (uIcc a b)) (hg : RunsIn x₀ g (uIcc c d))
    (hfr : MapsTo f (uIcc a b) (range φ)) (hgr : MapsTo g (uIcc c d) (range φ))
    (ha : f a = g c) (hb : f b = g d) :
    segmentValue x₀ f a b = segmentValue x₀ g c d := by
  obtain ⟨α, hy, hz, hα⟩ := hφ.exists_plane_path hf hfr
  obtain ⟨β, hy', hz', hβ⟩ := hφ.exists_plane_path hg hgr
  have ea : Function.invFun φ (f a) = Function.invFun φ (g c) := by rw [ha]
  have eb : Function.invFun φ (f b) = Function.invFun φ (g d) := by rw [hb]
  rw [hα, hβ, throughLoop_congr (hy' := hy) (hz' := hz)
      (q := (β.cast eb ea).map hφ.toFreePoints.continuous)
    (p := β.map hφ.toFreePoints.continuous) fun _ => rfl]
  exact throughLoop_homotopic _ _
    ((SimplyConnectedSpace.paths_homotopic α (β.cast eb ea)).map hφ.toFreePoints)

namespace PairShape

variable (P : PairShape)

/-- A point of a shape beyond the core is on the end of an axis given by its parameter. -/
lemma exists_axisDirection {m : Fin 2} {σ : ℝ} {i : Fin 2} (h : 7 / 10 < |P.piece m σ i|) :
    ∃ e, P.piece m σ = |σ| • axisDirection e ∧ |P.piece m σ i| ≤ |σ| ∧ 1 / 2 < |σ| := by
  have hσ := P.outer m σ i h
  obtain ⟨e, he⟩ : ∃ e, P.piece m σ = |σ| • axisDirection e := by
    rcases lt_abs.1 hσ with h' | h'
    · exact ⟨P.stop m, by rw [abs_of_pos (by linarith)]; exact P.piece_stop m σ h'.le⟩
    · exact ⟨P.start m, by rw [abs_of_neg (by linarith)]; exact P.piece_start m σ (by linarith)⟩
  refine ⟨e, he, ?_, hσ⟩
  rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_axisDirection_apply_le e i)

/-- The interior of a path is in the small square. -/
lemma piece_pieceParam_small (m : Fin 2) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
    |P.piece m (pieceParam u) i| < 19 / 20 := by
  by_contra h
  obtain ⟨-, -, hle, -⟩ := P.exists_axisDirection (show 7 / 10 < |P.piece m (pieceParam u) i| by
    linarith [not_lt.1 h])
  have h' : |pieceParam u| < 19 / 20 := by
    rw [pieceParam, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  linarith [not_lt.1 h]

/-- The ends of a path are outside the small square. -/
lemma not_small_endParam (m : Fin 2) (b : Bool) :
    ¬∀ i, |P.piece m (pieceParam (endParam b)) i| < 19 / 20 := fun h => by
  obtain ⟨e, he⟩ : ∃ e, P.piece m (pieceParam (endParam b)) = (19 / 20 : ℝ) • axisDirection e := by
    cases b
    · exact ⟨P.start m, by rw [P.piece_start m] <;> norm_num [pieceParam, endParam]⟩
    · exact ⟨P.stop m, by rw [P.piece_stop m] <;> norm_num [pieceParam, endParam]⟩
  obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one e
  have := h i
  rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, hi] at this
  norm_num at this

/-- A point of a shape in the small square is on the interior of one of its paths. -/
lemma exists_piece_small {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ P.shape ∩ modelSquare)
    (hs : ∀ i, |z i| < 19 / 20) :
    ∃ m, ∃ u ∈ Ioo (0 : ℝ) 1, P.piece m (pieceParam u) = z := by
  obtain ⟨m, σ, hσ, rfl⟩ := P.exists_piece z hz
  have h : |σ| < 19 / 20 := by
    by_contra h
    rw [not_lt] at h
    obtain ⟨b, hb⟩ : ∃ b, 19 / 20 ≤ signOf b * σ := by
      rcases le_abs.1 h with h' | h'
      · exact ⟨true, by simpa [signOf] using h'⟩
      · exact ⟨false, by simpa [signOf] using h'⟩
    have := hs (axisIndex (P.endAxis (m, b)))
    rw [P.piece_eq_axisPoint (m, b) (by linarith), axisPoint_apply_self, abs_signOf_mul,
      abs_signOf_mul] at this
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨m, (20 / 19 * σ + 1) / 2, ⟨by linarith, by linarith⟩, by rw [pieceParam]; congr 1; ring⟩

end PairShape

variable {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {P Q : PairShape}

/-- The interior of a path of a shape runs in the small square of its window. -/
lemma piecePath_mem_smallWindow (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (P : PairShape)
    (m : Fin 2) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : piecePath φ P m u ∈ smallWindow φ :=
  ⟨_, fun i => P.piece_pieceParam_small m hu i, rfl⟩

namespace CurveDiagram

variable {D E : CurveDiagram S}

/-- A parameter interval of a curve of `E` among the points of `D` runs on a curve of `D` and has
its value. -/
theorem exists_lift_Icc {i : Fin E.numCurves} {a b : ℝ} (hab : a < b)
    (hin : Icc a b ⊆ innerDomain (E.isArc i)) (hmem : ∀ r ∈ Icc a b, E.curve i r ∈ D.image) :
    ∃ k, ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧
      (StrictMonoOn w (Icc a b) ∨ StrictAntiOn w (Icc a b)) ∧
      (∀ r ∈ Icc a b, w r ∈ innerDomain (D.isArc k) ∧ D.curve k (w r) = E.curve i r) ∧
      ∀ x₀ : S.freePoints, RunsIn x₀ (E.curve i) (Icc a b) → ∀ p ∈ Icc a b, ∀ q ∈ Icc a b,
        segmentValue x₀ (E.curve i) p q = segmentValue x₀ (D.curve k) (w p) (w q) := by
  have hsub : Icc a b ⊆ paramDomain (E.isArc i) := hin.trans (innerDomain_subset _)
  obtain ⟨hreg, -⟩ := E.isRegularPath_affine (i := i) hab hsub
  have hmaps : ∀ x ∈ Icc (0 : ℝ) 1, a + (b - a) * x ∈ Icc a b := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  obtain ⟨k, v, hv, hmono, hvl⟩ := exists_lift (D := D) hreg
    (fun x hx => hmem _ (hmaps x hx)) fun x hx => E.isTransverse.notMem_marked (hin (hmaps x hx))
  set g : ℝ → ℝ := fun r => (r - a) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hg : MapsTo g (Icc a b) (Icc 0 1) := fun r hr =>
    ⟨div_nonneg (by linarith [hr.1]) hba.le, by rw [div_le_one hba]; linarith [hr.2]⟩
  have hgm : StrictMonoOn g (Icc a b) := fun r _ s _ h => by
    simp only [g]; gcongr
  have hgi : ∀ r, a + (b - a) * g r = r := fun r => by simp only [g]; field_simp; ring
  have hgc : ContinuousOn g (Icc a b) := by fun_prop
  have hlift : ∀ r ∈ Icc a b,
      (v ∘ g) r ∈ innerDomain (D.isArc k) ∧ D.curve k ((v ∘ g) r) = E.curve i r := fun r hr => by
    have h := hvl _ (hg hr)
    rw [hgi r] at h
    exact h
  refine ⟨k, v ∘ g, hv.comp hgc hg, hmono.imp (fun h => h.comp hgm hg)
    (fun h => h.comp_strictMonoOn hgm hg), hlift, fun x₀ hrun p hp q hq => ?_⟩
  -- the curve of `D` over the values of the lift
  obtain ⟨l, u, hlu, himg⟩ : ∃ l u, l ≤ u ∧ (v ∘ g) '' Icc a b = Icc l u := by
    have h := (hv.comp hgc hg).image_Icc hab.le
    have hne := (nonempty_Icc.2 hab.le).image (v ∘ g)
    rw [h] at hne
    exact ⟨_, _, nonempty_Icc.1 hne, h⟩
  have hrunD : RunsIn x₀ (D.curve k) (Icc l u) := by
    rw [← himg]
    refine ⟨(D.isTransverse.continuousOn k).mono ?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩; exact innerDomain_subset _ (hlift r hr).1
    · rintro _ ⟨r, hr, rfl⟩; rw [(hlift r hr).2]; exact hrun.2 r hr
  have hpq : uIcc p q ⊆ Icc a b := uIcc_subset_Icc hp hq
  rw [← segmentValue_comp hlu hrunD ((hv.comp hgc hg).mono hpq)
    (fun r hr => himg ▸ mem_image_of_mem _ (hpq hr))]
  exact (segmentValue_congr (hrun.mono hpq) fun r hr => ((hlift r (hpq hr)).2).symm).symm

/-- Along a lift of an interval the velocities are parallel. -/
theorem exists_smul_velocity_lift {i : Fin E.numCurves} {k : Fin D.numCurves} {a b : ℝ}
    (hab : a < b) {w : ℝ → ℝ} (hin : Icc a b ⊆ innerDomain (E.isArc i))
    (hw : ContinuousOn w (Icc a b))
    (hl : ∀ r ∈ Icc a b, w r ∈ innerDomain (D.isArc k) ∧ D.curve k (w r) = E.curve i r) {r : ℝ}
    (hr : r ∈ Icc a b) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ curveVelocityWithin S (E.isArc i) (E.curve i) r =
      ρ • curveVelocityWithin S (D.isArc k) (D.curve k) (w r) := by
  obtain ⟨hreg, hvel⟩ :=
    E.isRegularPath_affine (i := i) hab (hin.trans (innerDomain_subset _))
  have hba : 0 < b - a := sub_pos.2 hab
  have hmaps : MapsTo (fun x => a + (b - a) * x) (Icc 0 1) (Icc a b) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  set u := (r - a) / (b - a) with hu
  have hu01 : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hr.1]) hba.le, by rw [hu, div_le_one hba]; linarith [hr.2]⟩
  have hru : a + (b - a) * u = r := by rw [hu]; field_simp; ring
  obtain ⟨σ, hσ, -, h⟩ := hasDerivWithinAt_lift (D := D) (i := k) hreg hu01
    (v := w ∘ fun x => a + (b - a) * x) (hw.comp (by fun_prop) hmaps u hu01)
    (hl _ (hmaps hu01)).1 (eventually_mem_nhdsWithin.mono fun x hx => (hl _ (hmaps hx)).2)
  rw [hvel u hu01] at h
  simp only [Function.comp_apply, hru] at h
  exact ⟨(b - a)⁻¹ * σ, mul_ne_zero (inv_ne_zero hba.ne') hσ,
    by rw [mul_smul, ← h, inv_smul_smul₀ hba.ne']⟩

/-- Each path of a shape in a window lifts to the diagram. -/
theorem exists_lift_piece (hφ : IsPlanarWindow S φ) (hE : HasShape φ P E) (m : Fin 2) :
    ∃ j, ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧
      (StrictMonoOn v (Icc 0 1) ∨ StrictAntiOn v (Icc 0 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, v u ∈ innerDomain (E.isArc j) ∧ E.curve j (v u) = piecePath φ P m u :=
  exists_lift (isRegularPath_piecePath hφ m) (fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 (pieceParam_mem hu)
    exact hE.mem_image (P.piece_mem m _ ⟨by linarith, by linarith⟩))
    fun _ _ => (hφ.2.2 _).2.1

/-- A parameter with point in the small square is a translate of a parameter of a passage. -/
theorem exists_eq_lift (hφ : IsPlanarWindow S φ) (hE : HasShape φ P E)
    {j : Fin 2 → Fin E.numCurves} {v : Fin 2 → ℝ → ℝ} (hv : ∀ m, ContinuousOn (v m) (Icc 0 1))
    (hvl : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1,
      v m u ∈ innerDomain (E.isArc (j m)) ∧ E.curve (j m) (v m u) = piecePath φ P m u)
    {i : Fin E.numCurves} {r : ℝ} (hr : r ∈ innerDomain (E.isArc i))
    (hs : E.curve i r ∈ smallWindow φ) :
    ∃ m, j m = i ∧ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ z : ℤ, (E.isArc i = true → z = 0) ∧ r = v m u + z := by
  obtain ⟨k, hk, hk', hek⟩ := exists_unit_translate i hr
  have hkz : E.isArc i = true → k = 0 := fun hA => by
    rw [hA] at hr hk'
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hr.1, hk'.2]
    have h2 : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [hr.2, hk'.1]
    rw [Int.cast_lt] at h1 h2
    omega
  rw [← hek] at hs
  obtain ⟨z₀, hz₀, hz₀'⟩ := hs
  have hcov : IsCoveredNear S (E.curve i) (piecePath φ P) (r + k) := by
    filter_upwards [(((E.isRegularPath i).continuousOn _ hk).mono sdiff_subset).eventually
        ((isOpen_smallWindow hφ).mem_nhds ⟨z₀, hz₀, hz₀'⟩),
      self_mem_nhdsWithin] with y hy hyI
    obtain ⟨z, hz, he⟩ := hy
    obtain ⟨w, hw, hwe⟩ := hE.le ⟨E.apply_mem_image i (E.Icc_subset_paramDomain i hyI.1),
      z, fun l => (hz l).trans (by norm_num), he⟩
    obtain rfl : w = z := hφ.2.1 (hwe.trans he.symm)
    obtain ⟨m, u, hu, hpu⟩ := P.exists_piece_small hw hz
    exact ⟨m, u, Ioo_subset_Icc_self hu, by rw [← he, ← hpu]; rfl⟩
  obtain ⟨m, u, hu, hx, ρ, hρ⟩ : ∃ m, ∃ u, u ∈ Icc (0 : ℝ) 1 ∧
      piecePath φ P m u = E.curve i (r + k) ∧ ∃ ρ : ℝ,
        curveVelocityWithin S true (E.curve i) (r + k) =
          ρ • curveVelocityWithin S true (piecePath φ P m) u := by
    rcases isForward_or_neg (ε := fun _ => true) (isRegularPath_piecePath hφ)
        (E.isRegularPath i) hk hcov with
      ⟨m, u, hu, ρ, hx, hv', -⟩ | ⟨m, u, hu, ρ, hx, hv', -⟩
    · exact ⟨m, u, hu, hx, ρ, hv'⟩
    · exact ⟨m, u, hu, hx, -ρ, by rw [neg_smul, ← hv', neg_neg]⟩
  obtain ⟨σ, -, -, hvel⟩ := hasDerivWithinAt_lift (isRegularPath_piecePath hφ m) hu
    (hv m u hu) (hvl m u hu).1 (eventually_mem_nhdsWithin.mono fun y hy => (hvl m y hy).2)
  rw [E.curveVelocityWithin_true i hk, hvel, smul_smul] at hρ
  obtain ⟨rfl, z, hz, hzr⟩ := E.samePlace_of_velocity hk' (hvl m u hu).1
    (hx.symm.trans (hvl m u hu).2.symm) hρ
  refine ⟨m, rfl, u, ?_, -z - k, fun hA => by simp [hz hA, hkz hA], by
    rw [hzr]; push_cast; ring⟩
  by_contra hu'
  obtain ⟨b, rfl⟩ : ∃ b, u = endParam b := by
    rcases hu.1.eq_or_lt with h | h
    · exact ⟨false, h.symm⟩
    · rcases hu.2.eq_or_lt with h' | h'
      · exact ⟨true, h'⟩
      · exact absurd ⟨h, h'⟩ hu'
  refine P.not_small_endParam m b fun l => ?_
  rw [show P.piece m (pieceParam (endParam b)) = z₀ from hφ.2.1 (hx.trans hz₀'.symm)]
  exact hz₀ l

variable {ι : Type*} {Φ : ι → EuclideanSpace ℝ (Fin 2) → S.carrier} {T T' : ι → PairShape}

/-- Outside the small squares the points of `E` are points of `D`. -/
theorem mem_image_of_notMem (hE : ∀ w, HasShape (Φ w) (T w) E) (hD : ∀ w, HasShape (Φ w) (T' w) D)
    (hdiff : E.image \ ⋃ w, Φ w '' modelSquare = D.image \ ⋃ w, Φ w '' modelSquare)
    {x : S.carrier} (hx : x ∈ E.image) (hns : ∀ w, x ∉ smallWindow (Φ w)) : x ∈ D.image := by
  by_cases hU : x ∈ ⋃ w, Φ w '' modelSquare
  · obtain ⟨w, z, hz, rfl⟩ := mem_iUnion.1 hU
    obtain ⟨y, hy, hyz⟩ := (hE w).le ⟨hx, z, hz, rfl⟩
    rw [← hyz] at hns ⊢
    obtain ⟨i, hi⟩ : ∃ i, 19 / 20 ≤ |y i| := by
      by_contra h
      push Not at h
      exact hns w ⟨y, h, rfl⟩
    obtain ⟨m, σ, hσ, rfl⟩ := (T w).exists_piece y hy
    -- beyond the small square every shape is on the axes
    obtain ⟨e, he, -, hσ'⟩ := (T w).exists_axisDirection (i := i) (m := m) (σ := σ) (by linarith)
    rw [he]
    exact (hD w).mem_image ((T' w).axis_mem e hσ'.le (abs_lt.2 hσ))
  · exact (hdiff.le ⟨hx, hU⟩).1

/-- An interval of length at most one holds at most one translate of a passage. -/
lemma eq_of_translate {p q s t : ℝ} (hpq : p ≠ q) (hlen : t ≤ s + 1) {z z' : ℤ}
    (h : uIcc (p + z) (q + z) ⊆ Icc s t) (h' : uIcc (p + z') (q + z') ⊆ Icc s t) : z = z' := by
  by_contra hz
  obtain ⟨a1, a2⟩ := h left_mem_uIcc
  obtain ⟨b1, b2⟩ := h right_mem_uIcc
  obtain ⟨c1, c2⟩ := h' left_mem_uIcc
  obtain ⟨d1, d2⟩ := h' right_mem_uIcc
  rcases lt_or_gt_of_ne hz with hlt | hlt
  all_goals
    have h1 := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_iff.2 hlt)
    push_cast at h1
    rcases lt_or_gt_of_ne hpq with h2 | h2 <;> linarith

end CurveDiagram

end Canon.MarkedSurface

end
