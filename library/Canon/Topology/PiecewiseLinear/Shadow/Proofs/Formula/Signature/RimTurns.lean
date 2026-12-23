/-
The turning of the potentials of a reflection along the rim of a triangle.
-/
import Canon.Lemmas.HandleCalculus.LineField.TurningPotential
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChartFlags
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectedPairing

/-!
# Potentials along the rim

Let `Φ` be an angle round a triangle that turns `d` times for each turn of the square around in a
product chart, and let a map keep the cells of the faces and turn the normal coordinate `n` times
for each turn along the rim.  Then the product of `Φ` with its composite by the map turns `d * n`
times the plane coordinate along the rim, and so the differences of its logarithms at the flags,
weighted by weights that cancel round edges and vertices, are `d * n` times the weighted turnings
of the rim.

## Main results

* `ShadowSignature.IsTriangleChart.exists_potential`: the turning along the rim.
* `ShadowSignature.IsTriangleChart.sum_flag_potentials`: the differences at the flags.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet isCompact_chainSet)
open Canon.MarkedSphere (toComplex)
open HandleCalculus HandleCalculus.LineField SimplicialCochain

namespace ShadowSignature

/-- The square without its middle is path connected. -/
theorem isPathConnected_puncturedSquare :
    IsPathConnected {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0} := by
  have hpath : IsPathConnected (plSphere 1) := by
    rw [plSphere_eq_sphere]
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  have key : {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0} =
      (fun p : ℝ × (Fin 2 → ℝ) => p.1 • toComplex p.2) '' (Ioc 0 1 ×ˢ plSphere 1) := by
    refine Set.Subset.antisymm (fun z ⟨hz, hz0⟩ => ?_) ?_
    · have hn : ‖toComplex.symm z‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
        hz0 (by simpa using congrArg toComplex h)
      refine ⟨(‖toComplex.symm z‖, ‖toComplex.symm z‖⁻¹ • toComplex.symm z),
        ⟨⟨(norm_nonneg _).lt_of_ne' hn, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hz i⟩,
          ?_⟩, ?_⟩
      · rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn]
      · simp [map_smul, hn]
    · rintro _ ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩
      refine ⟨symm_smul_mem_plBall (by simpa using hp.1) (Ioc_subset_Icc_self hs),
        smul_ne_zero hs.1.ne' fun h => ?_⟩
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hp
      simp [show p = 0 from (map_eq_zero_iff _ toComplex.injective).1 h] at hp
  rw [key]
  exact (((convex_Ioc 0 1).isPathConnected ⟨1, one_pos, le_rfl⟩).prod hpath).image
    (continuous_fst.smul (toComplex.continuous.comp continuous_snd))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {X : Set E} {σ : Finset E} {hc₁ : IsCentreMap (derived K c hc) c₁}
  {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E} {H : E → E} {Φ : E → ℂ} {d n : ℝ}

/-- The point of the chart over a point of the rim and a number. -/
def rimPoint (g : (Fin 4 → ℝ) → E) (α : (Fin 2 → ℝ) → E) (z : ℂ) (y : E) : E :=
  g (sheetCoord.symm (squareCoord α y, z))

namespace IsTriangleChart

variable (hg : IsTriangleChart hc₁ X σ g α β) (hσ : σ ∈ K.faces) (hfull : fullSet K X = X)
  (hσX : ↑σ ⊆ X)
  (hJ : ∀ τ ∈ K.faces, τ ⊂ σ → MapsTo H (dualCell (derived K c hc) c₁ {c τ, c σ} \ X)
    (dualCell (derived K c hc) c₁ {c τ, c σ} \ X))
  (hH : ContinuousOn H (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c τ, c σ}))
  (hΦc : ContinuousOn Φ (beyondSet K c σ)) (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0)
  (hd : ∀ w : unitInterval → ℂ, Continuous w → (∀ t, toComplex.symm (w t) ∈ plBall 2) →
    (∀ t, w t ≠ 0) → w 1 = w 0 →
      (Complex.logChange fun t => Φ (β (toComplex.symm (w t)))).im = d * (Complex.logChange w).im)
  (hn : HasBlockTurning g H n) {z : ℂ} (hz : toComplex.symm z ∈ plBall 2) (hz0 : z ≠ 0)
include hg hσ

omit [FiniteDimensional ℝ E] hσ in
/-- The coordinate inside is continuous on the rim and has no zero there. -/
theorem continuousOn_squareCoord_rim :
    ContinuousOn (squareCoord α) (α '' plSphere 1) ∧ ∀ y ∈ α '' plSphere 1, squareCoord α y ≠ 0 := by
  refine ⟨toComplex.continuous.comp_continuousOn ((Jordan.continuousOn_invFunOn
    (by rw [plBall_eq_closedBall]; exact isCompact_closedBall 0 1) hg.bijOn_low.isPiecewiseAffineOn.1
    hg.bijOn_low.bijOn.injOn).mono (image_mono fun _ h => h.1)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ h
  simp only [squareCoord, hg.bijOn_low.bijOn.injOn.leftInvOn_invFunOn hp.1] at h
  rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hp
  simp [(map_eq_zero_iff _ toComplex.injective).1 h] at hp

include hz in
/-- The points over the rim lie in the cells of the faces, off the polyhedron off the plane. -/
theorem rimPoint_mem {y : E} (hy : y ∈ α '' plSphere 1) :
    ∃ τ ∈ K.faces, τ ⊂ σ ∧ rimPoint g α z y ∈ dualCell (derived K c hc) c₁ {c τ, c σ} ∧
      (z ≠ 0 → rimPoint g α z y ∉ X) := by
  rw [hg.low_rim] at hy
  obtain ⟨τ, hτ, hτσ, hy'⟩ := exists_face_of_mem_lowRim hc₁ hσ hy
  exact ⟨τ, hτ, hτσ, hg.sheet_mem_junction hσ hτ hτσ hy' hz⟩

include hJ hH hz hz0 in
/-- Over the rim the points and their images are continuous and off the polyhedron in the
block. -/
theorem continuousOn_rimPoint :
    ContinuousOn (rimPoint g α z) (α '' plSphere 1) ∧
      ContinuousOn (fun y => H (rimPoint g α z y)) (α '' plSphere 1) ∧
      ∀ y ∈ α '' plSphere 1, rimPoint g α z y ∈ dualCell (derived K c hc) c₁ {c σ} \ X ∧
        H (rimPoint g α z y) ∈ dualCell (derived K c hc) c₁ {c σ} \ X := by
  have hP : ContinuousOn (rimPoint g α z) (α '' plSphere 1) :=
    hg.bijOn.isPiecewiseAffineOn.1.comp
      (sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
        ((hg.continuousOn_squareCoord_rim).1.prodMk continuousOn_const))
      fun y hy => sheetCoord_symm_mem (by
        obtain ⟨p, hp, rfl⟩ := hy
        simp only [squareCoord, hg.bijOn_low.bijOn.injOn.leftInvOn_invFunOn hp.1,
          ContinuousLinearEquiv.symm_apply_apply]
        exact hp.1) hz
  refine ⟨hP, hH.comp hP fun y hy => ?_, fun y hy => ?_⟩ <;>
    obtain ⟨τ, hτ, hτσ, hy', hyX⟩ := hg.rimPoint_mem hσ hz hy
  · exact mem_iUnion₂.2 ⟨τ, ⟨hτ, hτσ⟩, hy'⟩
  · exact ⟨⟨dualCell_anti (by simp) hy', hyX hz0⟩,
      dualCell_anti (by simp) (hJ τ hτ hτσ ⟨hy', hyX hz0⟩).1, (hJ τ hτ hτσ ⟨hy', hyX hz0⟩).2⟩

include hfull hσX hJ hH hΦc hΦ0 hd hn hz hz0

/-- **The turning along the rim.** -/
theorem exists_potential : ∃ f : E → ℝ, ∀ x y, segment ℝ x y ⊆ α '' plSphere 1 →
    Complex.segTurn (fun y => Φ (rimPoint g α z y) * Φ (H (rimPoint g α z y))) x y =
      d * n * Complex.segTurn (squareCoord α) x y + (f y - f x) := by
  obtain ⟨hP, hHP, hmem⟩ := hg.continuousOn_rimPoint hσ hJ hH hz hz0
  obtain ⟨hpl, hpl0⟩ := hg.continuousOn_squareCoord_rim
  set B := dualCell (derived K c hc) c₁ {c σ}
  have hB : ∀ {x}, x ∈ B \ X → x ∈ beyondSet K c σ := fun hx =>
    mem_beyondSet_of_block hc₁ hfull hσ hσX hx.1 hx.2
  have hA : ContinuousOn (fun y => Φ (rimPoint g α z y)) (α '' plSphere 1) :=
    hΦc.comp hP fun y hy => hB (hmem y hy).1
  have hA' : ContinuousOn (fun y => Φ (H (rimPoint g α z y))) (α '' plSphere 1) :=
    hΦc.comp hHP fun y hy => hB (hmem y hy).2
  have hconn : IsPathConnected (α '' plSphere 1) := by
    refine IsPathConnected.image' ?_
      (hg.bijOn_low.isPiecewiseAffineOn.1.mono fun _ h => h.1)
    rw [plSphere_eq_sphere]
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  refine Complex.exists_segTurn_potential hconn hpl hpl0 (hA.mul hA')
    (fun y hy => mul_ne_zero (hΦ0 _ (hB (hmem y hy).1)) (hΦ0 _ (hB (hmem y hy).2)))
    fun γ hγ hγm hγl => ?_
  -- read in the cube
  set F : (Fin 4 → ℝ) → ℂ := fun q => Φ (g q)
  have hoff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, normalCoord q ≠ 0 → g q ∈ B \ X := fun q hq hq0 =>
    ⟨hg.bijOn.bijOn.mapsTo hq, fun h => hq0 ((hg.mem_iff q hq).1 h)⟩
  have hF : ContinuousOn F (Icc (-1) 1 ∩ {q | normalCoord q ≠ 0}) :=
    hΦc.comp (hg.bijOn.isPiecewiseAffineOn.1.mono inter_subset_left)
      fun q hq => hB (hoff q hq.1 hq.2)
  have hF0 : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, F q = 0 → normalCoord q = 0 := fun q hq h =>
    by_contra fun h0 => hΦ0 _ (hB (hoff q hq h0)) h
  let u : unitInterval → ℂ := fun t => squareCoord α (γ t)
  have hu : Continuous u := hpl.comp_continuous hγ hγm
  have hus : ∀ t, toComplex.symm (u t) ∈ plSphere 1 := fun t => by
    obtain ⟨p, hp, he⟩ := hγm t
    simp only [u, ← he, squareCoord, hg.bijOn_low.bijOn.injOn.leftInvOn_invFunOn hp.1,
      ContinuousLinearEquiv.symm_apply_apply]
    exact hp
  have hAc : Continuous fun t => Φ (rimPoint g α z (γ t)) := hA.comp_continuous hγ hγm
  have hA'c : Continuous fun t => Φ (H (rimPoint g α z (γ t))) := hA'.comp_continuous hγ hγm
  simp only [Pi.mul_apply]
  rw [Complex.logChange_mul hAc (fun t => hΦ0 _ (hB (hmem _ (hγm t)).1)) hA'c
    (fun t => hΦ0 _ (hB (hmem _ (hγm t)).2)), Complex.add_im]
  have h1 : Complex.logChange (fun t => Φ (rimPoint g α z (γ t))) = 0 := by
    show Complex.logChange (fun t => F (sheetCoord.symm (u t, z))) = 0
    rw [logChange_sheet_eq hF hF0 hu continuous_const (fun t => (hus t).1) (fun _ => hz)
      (fun _ => hz0) (congrArg (squareCoord α) hγl) rfl ⟨one_pos, le_rfl⟩]
    refine Complex.logChange_const fun e => hz0 ?_
    have := hF0 _ (sheetCoord_symm_mem (by simp [plBall]) (by simpa using hz)) e
    simpa [normalCoord_sheetCoord_symm] using this
  rw [h1, Complex.zero_im, zero_add]
  -- the image in the cube
  let q : unitInterval → Fin 4 → ℝ := fun t =>
    Function.invFunOn g (Icc (-1) 1) (H (rimPoint g α z (γ t)))
  have hqI : ∀ t, q t ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g (q t) = H (rimPoint g α z (γ t)) := fun t => by
    have h : H (rimPoint g α z (γ t)) ∈ g '' Icc (-1) 1 :=
      hg.bijOn.bijOn.image_eq ▸ (hmem _ (hγm t)).2.1
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hqc : Continuous q := by
    refine (Jordan.continuousOn_invFunOn isCompact_Icc hg.bijOn.isPiecewiseAffineOn.1
      hg.bijOn.bijOn.injOn).comp_continuous (hHP.comp_continuous hγ hγm) fun t => ?_
    exact hg.bijOn.bijOn.image_eq ▸ (hmem _ (hγm t)).2.1
  let w : unitInterval → ℂ := fun t => normalCoord (q t)
  have hwc : Continuous w := continuous_normalCoord.comp hqc
  have hw0 : ∀ t, w t ≠ 0 := fun t h =>
    (hmem _ (hγm t)).2.2 ((hqI t).2 ▸ (hg.mem_iff _ (hqI t).1).2 h)
  have hwb : ∀ t, toComplex.symm (w t) ∈ plBall 2 := fun t i => by
    fin_cases i
    · simpa [w, toComplex, normalCoord] using abs_le.2 ⟨(hqI t).1.1 2, (hqI t).1.2 2⟩
    · simpa [w, toComplex, normalCoord] using abs_le.2 ⟨(hqI t).1.1 3, (hqI t).1.2 3⟩
  let v : unitInterval → ℂ := fun t => LineField.planeCoord (q t)
  have hvb : ∀ t, toComplex.symm (v t) ∈ plBall 2 := fun t i => by
    fin_cases i
    · simpa [v, toComplex, LineField.planeCoord] using abs_le.2 ⟨(hqI t).1.1 0, (hqI t).1.2 0⟩
    · simpa [v, toComplex, LineField.planeCoord] using abs_le.2 ⟨(hqI t).1.1 1, (hqI t).1.2 1⟩
  have hsheet : ∀ t, sheetCoord.symm (v t, w t) = q t := fun t => by
    rw [LinearEquiv.symm_apply_eq]; rfl
  have hql : q 1 = q 0 := by simp only [q, hγl]
  have hwn : Complex.logChange w = n * Complex.logChange u :=
    hn u hu hus (congrArg (squareCoord α) hγl) z hz hz0
  rw [show (fun t => Φ (H (rimPoint g α z (γ t)))) = fun t => F (sheetCoord.symm (v t, w t)) from
      funext fun t => by simp only [F, hsheet, (hqI t).2],
    logChange_sheet_eq (γ := v) hF hF0 (LineField.continuous_planeCoord.comp hqc) hwc hvb hwb hw0
      (congrArg LineField.planeCoord hql) (congrArg normalCoord hql) ⟨one_pos, le_rfl⟩,
    show (fun t => F (sheetCoord.symm (0, (1 : ℝ) • w t))) =
      fun t => Φ (β (toComplex.symm (w t))) from
      funext fun t => by simp only [F, one_smul, hg.sheet_zero hσ (hwb t)],
    hd w hwc hwb hw0 (congrArg normalCoord hql), hwn, Complex.im_ofReal_mul, mul_assoc]

/-- **The differences at the flags.**  Let the potential on the cell of each face be the imaginary
part of a logarithm of the product, up to a constant and a function of the point.  Weighted by
weights that cancel round edges and vertices, its differences at the flags are `d * n` times the
turnings of the rim. -/
theorem sum_flag_potentials (hσ3 : σ.card = 3) {S : Finset (Fin 3 → E)}
    (hS : ∀ t ∈ S, ∃ (v : E) (e : Finset E), {v} ∈ K.faces ∧ e ∈ K.faces ∧ {v} ⊂ e ∧ e ⊂ σ ∧
      t = ![c {v}, c e, c σ]) {w : (Fin 3 → E) → ℝ}
    (hw : ∀ j : Fin 3, j ≠ 2 → ∀ k, ∑ t ∈ S with t ∘ j.succAbove = k, w t = 0)
    {h : Finset E → E → ℝ} {L : Finset E → E → ℂ} {a : Finset E → ℝ} {B : E → ℝ}
    (hL : ∀ τ ∈ K.faces, τ ⊂ σ →
      ContinuousOn (L τ) (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) ∧
      ∀ x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X, Complex.exp (L τ x) = Φ x * Φ (H x))
    {p : (Fin 3 → E) → E} (hp : ∀ t ∈ S, p t ∈ dualCell (derived K c hc) c₁ {t 0, t 1, t 2} \ X)
    (hval : ∀ t ∈ S, ∀ i : Fin 2, h (faceAt K c (t i.castSucc)) (p t) =
      a (faceAt K c (t i.castSucc)) + (L (faceAt K c (t i.castSucc)) (p t)).im + B (p t)) :
    ∑ t ∈ S, w t * (h (faceAt K c (t 1)) (p t) - h (faceAt K c (t 0)) (p t)) =
      d * n * ∑ t ∈ S, w t *
        (Complex.segTurn (squareCoord α) (c₁ {t 2, t 1}) (c₁ {t 2, t 1, t 0}) +
          Complex.segTurn (squareCoord α) (c₁ {t 2, t 1, t 0}) (c₁ {t 2, t 0})) := by
  classical
  obtain ⟨f, hf⟩ := hg.exists_potential hσ hfull hσX hJ hH hΦc hΦ0 hd hn hz hz0
  obtain ⟨hP, -, -⟩ := hg.continuousOn_rimPoint hσ hJ hH hz hz0
  set P := rimPoint g α z
  set G : E → ℂ := fun y => Φ (P y) * Φ (H (P y))
  let e₀ : Finset E → ℝ := fun τ => a τ + (L τ (P (c₁ {c σ, c τ}))).im - f (c₁ {c σ, c τ})
  -- the sums of functions of pairs drop out
  have hsum : ∀ (j : Fin 3), j ≠ 2 → ∀ k : (Fin 2 → E) → ℝ,
      ∑ t ∈ S, w t * k (t ∘ j.succAbove) = 0 := fun j hj k =>
    sum_mul_comp_eq_zero (hw j hj) k
  have key : ∀ t ∈ S, w t * (h (faceAt K c (t 1)) (p t) - h (faceAt K c (t 0)) (p t)) =
      d * n * (w t * (Complex.segTurn (squareCoord α) (c₁ {t 2, t 1}) (c₁ {t 2, t 1, t 0}) +
        Complex.segTurn (squareCoord α) (c₁ {t 2, t 1, t 0}) (c₁ {t 2, t 0}))) +
      (w t * e₀ (faceAt K c (t 1)) - w t * e₀ (faceAt K c (t 0))) := by
    intro t ht
    have h0 := hval t ht 0
    have h1 := hval t ht 1
    obtain ⟨hpm, hpX⟩ := hp t ht
    obtain ⟨v, e, hv, he, hve, heσ, rfl⟩ := hS t ht
    simp only [Fin.castSucc_zero, Matrix.cons_val, faceAt_centre hc hv,
      faceAt_centre hc he, show (Fin.castSucc (1 : Fin 2)) = 1 from rfl] at h0 h1 hpm ⊢
    have hvσ : ({v} : Finset E) ⊂ σ := hve.trans heσ
    obtain ⟨z₁, hz₁, hz₁0, hpe⟩ :=
      hg.exists_sheet_of_flag hσ hv he hve heσ hσ3 hpm hpX
    set A := c₁ {c {v}, c e, c σ} with hAdef
    have hAe : ({c σ, c e, c {v}} : Finset E) = {c {v}, c e, c σ} := by
      ext; simp; tauto
    rw [hAe, ← hAdef]
    have sE := segment_subset_arc (hc := hc) (c₁ := c₁) hv he hσ hve heσ (.inr rfl)
    have sV := segment_subset_arc (hc := hc) (c₁ := c₁) hv he hσ hve heσ (.inl rfl)
    -- on the cell of the flag the two logarithms differ by a constant
    have hconst : (L e (p ![c {v}, c e, c σ])).im - (L {v} (p ![c {v}, c e, c σ])).im =
        (L e (P A)).im - (L {v} (P A)).im := by
      have : PreconnectedSpace {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0} :=
        isPreconnected_iff_preconnectedSpace.1
          isPathConnected_puncturedSquare.isConnected.isPreconnected
      let Q : {z : ℂ | toComplex.symm z ∈ plBall 2 ∧ z ≠ 0} → E := fun u =>
        g (sheetCoord.symm (squareCoord α A, u))
      have hQc : Continuous Q := hg.bijOn.isPiecewiseAffineOn.1.comp_continuous
        (sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (continuous_const.prodMk continuous_subtype_val))
        fun u => sheetCoord_symm_mem
          (hg.squareCoord_arc he hσ heσ (sE (right_mem_segment ℝ _ _))).1.1 u.2.1
      have hQe : ∀ u, Q u ∈ dualCell (derived K c hc) c₁ {c e, c σ} \ X := fun u =>
        ⟨(hg.sheet_mem_junction hσ he heσ (sE (right_mem_segment ℝ _ _)) u.2.1).1,
          (hg.sheet_mem_junction hσ he heσ (sE (right_mem_segment ℝ _ _)) u.2.1).2 u.2.2⟩
      have hQv : ∀ u, Q u ∈ dualCell (derived K c hc) c₁ {c {v}, c σ} \ X := fun u =>
        ⟨(hg.sheet_mem_junction hσ hv hvσ (sV (right_mem_segment ℝ _ _)) u.2.1).1,
          (hg.sheet_mem_junction hσ hv hvσ (sV (right_mem_segment ℝ _ _)) u.2.1).2 u.2.2⟩
      have := Complex.eq_of_continuous_of_forall_exists_int_mul
        (g := fun u => L e (Q u) - L {v} (Q u))
        (((hL e he heσ).1.comp_continuous hQc hQe).sub ((hL _ hv hvσ).1.comp_continuous hQc hQv))
        (fun u => by
          rw [← Complex.exp_eq_one_iff, Complex.exp_sub, (hL e he heσ).2 _ (hQe u),
            (hL _ hv hvσ).2 _ (hQv u), div_self]
          rw [← (hL e he heσ).2 _ (hQe u)]
          exact Complex.exp_ne_zero _) ⟨z₁, hz₁, hz₁0⟩ ⟨z, hz, hz0⟩
      have := congrArg Complex.im this
      simpa only [Complex.sub_im, Q, ← hpe, P, rimPoint] using this
    -- along the segments of the rim
    have hrim : ∀ τ, τ ∈ K.faces → τ ⊂ σ →
        chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} ⊆ α '' plSphere 1 :=
      fun τ hτ hτσ y hy => ⟨_, (hg.squareCoord_arc hτ hσ hτσ hy).1,
        (hg.squareCoord_arc hτ hσ hτσ hy).2⟩
    have hseg : ∀ τ, τ ∈ K.faces → τ ⊂ σ → ∀ {x y : E},
        segment ℝ x y ⊆ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} →
        (L τ (P y)).im - (L τ (P x)).im =
          d * n * Complex.segTurn (squareCoord α) x y + (f y - f x) := fun τ hτ hτσ x y hxy => by
      rw [← hf x y (hxy.trans (hrim τ hτ hτσ))]
      have hm : MapsTo P (segment ℝ x y) (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) :=
        fun u hu => ⟨(hg.sheet_mem_junction hσ hτ hτσ (hxy hu) hz).1,
          (hg.sheet_mem_junction hσ hτ hτσ (hxy hu) hz).2 hz0⟩
      rw [Complex.segTurn_eq (F := G) subset_rfl
        (l := fun u => L τ (P u)) ((hL τ hτ hτσ).1.comp (hP.mono (hxy.trans (hrim τ hτ hτσ))) hm)
        fun u hu => (hL τ hτ hτσ).2 _ (hm hu), Complex.sub_im]
    have hE := hseg e he heσ sE
    have hV := hseg {v} hv hvσ (by rw [segment_symm]; exact sV :
      segment ℝ A (c₁ {c σ, c {v}}) ⊆ _)
    simp only [e₀]
    linear_combination w ![c {v}, c e, c σ] *
      (h1 - h0 + hconst) + w ![c {v}, c e, c σ] * (hE + hV)
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h0 := hsum 0 (by decide) fun k => e₀ (faceAt K c (k 0))
  have h1 := hsum 1 (by decide) fun k => e₀ (faceAt K c (k 0))
  simp only [Function.comp_apply, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide] at h0 h1
  rw [h0, h1, sub_zero, add_zero]

end IsTriangleChart

end ShadowSignature
