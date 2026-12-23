import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Crossing

/-!
# The resolutions of the crossing diameters

The smoothing diagrams resolve the crossing of the diameters in the window at the centre and in
the turned window, so each order of the two diameters gives a Kauffman triple.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.discSurface

open SmoothDisc MarkedSurface

lemma mem_smoothingShape_iff_of_inner {η : ℝ} (hη : η = 1 ∨ η = -1)
    (x : SmoothDisc) (hx : ‖x.val‖ < 1) : x ∈ (smoothingDiagram η hη).image ↔
      expand x.val 0 * expand x.val 1 =
        -η * Skein.bend ((expand x.val 0 + η * expand x.val 1) ^ 2) := by
  have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  constructor
  · intro h
    obtain ⟨i, t, ht, he⟩ := (image_diagram _ x).1 h
    obtain ⟨ε, hε, hi⟩ : ∃ ε, (ε = (1 : ℝ) ∨ ε = -1) ∧
        (![smoothArc η 1, smoothArc η (-1)] : Fin 2 → _) i = smoothArc η ε := by
      fin_cases i
      exacts [⟨1, .inl rfl, rfl⟩, ⟨-1, .inr rfl, rfl⟩]
    rw [hi] at he
    rcases mem_innerDomain_or_eq_endParam (c := true) ht with ht' | ⟨-, b, rfl⟩
    · rw [← he, smoothArc_inner ht', expand_compress, modelArc_sum hη']
      exact modelArc_mul (by rcases hε with rfl | rfl <;> norm_num) _
    · exact absurd ((isPlaneArc_smoothArc hη hε).end_norm b) (by rw [he]; exact hx.ne)
  · intro h
    set v := expand x.val with hv
    set s := v 0 + η * v 1 with hs
    obtain ⟨u, hu, hus⟩ := exists_stretch_eq s
    have hd : (v 0 - η * v 1) ^ 2 = Skein.smoothingWidth s ^ 2 := by
      rw [Skein.sq_smoothingWidth]
      linear_combination (-4 * η) * h + (4 * Skein.bend (s ^ 2)) * hη'
    obtain ⟨ε, hε, hd'⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ v 0 - η * v 1 = ε * Skein.smoothingWidth s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with e | e
      exacts [⟨1, .inl rfl, by simpa using e⟩, ⟨-1, .inr rfl, by simpa using e⟩]
    have hm : modelArc η ε s = v := by
      refine plane_ext ?_ ?_ <;> simp only [modelArc, planePoint_zero, planePoint_one] <;>
        rw [← hd', hs]
      · ring
      · linear_combination v 1 * hη'
    have hu' : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by rwa [← sq_lt_one_iff_abs_lt_one])
    have hmem : (u + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hval : smoothArc η ε ((u + 1) / 2) = x.val := by
      rw [smoothArc_inner hmem, show 2 * ((u + 1) / 2) - 1 = u by ring, hus, hm, hv,
        compress_expand hx]
    refine (image_diagram _ x).2 ?_
    rcases hε with rfl | rfl
    exacts [⟨(0 : Fin 2), _, Ioo_subset_Icc_self hmem, hval⟩,
      ⟨(1 : Fin 2), _, Ioo_subset_Icc_self hmem, hval⟩]

lemma expand_mul_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    expand z 0 * expand z 1 = 0 ↔ z 1 = 0 ∨ z 0 = 0 := by
  have hd : 0 < 1 - z 0 ^ 2 - z 1 ^ 2 := by nlinarith [norm_sq_plane z, norm_nonneg z]
  simp [expand, (Real.sqrt_pos.2 hd).ne', or_comm]

/-- On the boundary circle the smoothings pass through the four marked points alone. -/
lemma mem_smoothing_boundary {η : ℝ} (hη : η = 1 ∨ η = -1) (x : SmoothDisc) (hx : ‖x.val‖ = 1) :
    x ∈ (smoothingDiagram η hη).image ↔ x.val 1 = 0 ∨ x.val 0 = 0 := by
  have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hsq := norm_sq_plane x.val
  rw [hx] at hsq
  constructor
  · intro h
    obtain ⟨i, t, ht, he⟩ := (image_diagram _ x).1 h
    obtain ⟨ε, hε, hi⟩ : ∃ ε, (ε = (1 : ℝ) ∨ ε = -1) ∧
        (![smoothArc η 1, smoothArc η (-1)] : Fin 2 → _) i = smoothArc η ε := by
      fin_cases i
      exacts [⟨1, .inl rfl, rfl⟩, ⟨-1, .inr rfl, rfl⟩]
    rw [hi] at he
    rcases mem_innerDomain_or_eq_endParam (c := true) ht with ht' | ⟨-, b, rfl⟩
    · exact absurd ((isPlaneArc_smoothArc hη hε).inner_norm t ht') (by rw [he, hx]; simp)
    · rw [← he, smoothArc_end hη']
      split_ifs <;> simp
  · intro h
    refine (image_diagram _ x).2 ?_
    rcases h with h | h
    · rw [h] at hsq
      rcases sq_eq_one_iff.1 (show x.val 0 ^ 2 = 1 by linarith) with e | e
      · refine ⟨(0 : Fin 2), endParam true, endParam_mem_paramDomain true, ?_⟩
        show smoothArc η 1 (endParam true) = x.val
        rw [smoothArc_end hη']; norm_num
        exact plane_ext (by simp [e]) (by simp [h])
      · refine ⟨(1 : Fin 2), endParam false, endParam_mem_paramDomain false, ?_⟩
        show smoothArc η (-1) (endParam false) = x.val
        rw [smoothArc_end hη']; norm_num
        exact plane_ext (by simp [e]) (by simp [h])
    · rw [h] at hsq
      have e1 : x.val 1 = η ∨ x.val 1 = -η :=
        sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hη']; linarith)
      rcases e1 with e | e
      · refine ⟨(1 : Fin 2), endParam true, endParam_mem_paramDomain true, ?_⟩
        show smoothArc η (-1) (endParam true) = x.val
        rw [smoothArc_end hη']; norm_num
        exact plane_ext (by simp [h]) (by simp [e])
      · refine ⟨(0 : Fin 2), endParam false, endParam_mem_paramDomain false, ?_⟩
        show smoothArc η 1 (endParam false) = x.val
        rw [smoothArc_end hη']; norm_num
        exact plane_ext (by simp [h]) (by simp [e])

/-- Away from the model square the smoothings are the axes. -/
lemma smoothingShape_iff_of_notMem {η : ℝ} (hη : η = 1 ∨ η = -1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∉ modelSquare) :
    v 0 * v 1 = -η * Skein.bend ((v 0 + η * v 1) ^ 2) ↔ v 0 * v 1 = 0 := by
  rcases le_or_gt (1 / 4) ((v 0 + η * v 1) ^ 2) with h | h
  · rw [Skein.bend_eq_zero h, mul_zero]
  have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  refine iff_of_false (fun e => hv ?_) (fun e => hv ?_)
  · have hb := Skein.bend_le ((v 0 + η * v 1) ^ 2)
    have hsum : v 0 ^ 2 + v 1 ^ 2 < 1 := by
      nlinarith [show η * (v 0 * v 1) = -Skein.bend ((v 0 + η * v 1) ^ 2) by
        linear_combination η * e - Skein.bend ((v 0 + η * v 1) ^ 2) * hη']
    intro i
    fin_cases i <;> rw [abs_lt] <;> constructor <;>
      simp <;> nlinarith
  · intro i
    rcases mul_eq_zero.1 e with h0 | h1
    · fin_cases i <;> simp [h0] at h ⊢
      nlinarith [mul_pow η (v 1) 2, sq_abs (v 1), abs_nonneg (v 1)]
    · fin_cases i <;> simp [h1] at h ⊢
      nlinarith [sq_abs (v 0), abs_nonneg (v 0)]

lemma image_cross_inter : crossDiagram.image ∩ centerWindow '' modelSquare =
    centerWindow '' (crossingShape ∩ modelSquare) := by
  ext (x : SmoothDisc)
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨hx, hs⟩ := (mem_image_centerWindow x _).1 hm
    exact (mem_image_centerWindow x _).2
      ⟨hx, (expand_mul_eq_zero_iff hx).2 ((mem_image_crossDiagram x).1 h), hs⟩
  · intro hm
    obtain ⟨hx, h, hs⟩ := (mem_image_centerWindow x _).1 hm
    exact ⟨(mem_image_crossDiagram x).2 ((expand_mul_eq_zero_iff hx).1 h),
      (mem_image_centerWindow x _).2 ⟨hx, hs⟩⟩

lemma image_smoothing_inter {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (smoothingDiagram η hη).image ∩ centerWindow '' modelSquare = centerWindow ''
      ({v | v 0 * v 1 = -η * Skein.bend ((v 0 + η * v 1) ^ 2)} ∩ modelSquare) := by
  ext (x : SmoothDisc)
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨hx, hs⟩ := (mem_image_centerWindow x _).1 hm
    exact (mem_image_centerWindow x _).2
      ⟨hx, (mem_smoothingShape_iff_of_inner hη x hx).1 h, hs⟩
  · intro hm
    obtain ⟨hx, h, hs⟩ := (mem_image_centerWindow x _).1 hm
    exact ⟨(mem_smoothingShape_iff_of_inner hη x hx).2 h,
      (mem_image_centerWindow x _).2 ⟨hx, hs⟩⟩

lemma image_smoothing_diff {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (smoothingDiagram η hη).image \ centerWindow '' modelSquare =
      crossDiagram.image \ centerWindow '' modelSquare := by
  ext (x : SmoothDisc)
  refine and_congr_left fun hn => ?_
  rcases lt_or_eq_of_le x.norm_val_le with hx | hx
  · have hv : expand x.val ∉ modelSquare := fun h => hn ((mem_image_centerWindow x _).2 ⟨hx, h⟩)
    exact (mem_smoothingShape_iff_of_inner hη x hx).trans
      ((smoothingShape_iff_of_notMem hη hv).trans ((expand_mul_eq_zero_iff hx).trans
        (mem_image_crossDiagram x).symm))
  · exact (mem_smoothing_boundary hη x hx).trans (mem_image_crossDiagram x).symm

lemma setOf_one : {v : EuclideanSpace ℝ (Fin 2) |
    v 0 * v 1 = -1 * Skein.bend ((v 0 + 1 * v 1) ^ 2)} = smoothingShapeA := by
  simp [smoothingShapeA]

lemma setOf_neg_one : {v : EuclideanSpace ℝ (Fin 2) |
    v 0 * v 1 = -(-1) * Skein.bend ((v 0 + (-1) * v 1) ^ 2)} = smoothingShapeB := by
  simp [smoothingShapeB, sub_eq_add_neg]

/-- The crossing diameters and their smoothings in the window at the centre. -/
lemma isResolution_centerWindow : CurveDiagram.IsResolution centerWindow crossDiagram
    (smoothingDiagram 1 (.inl rfl)) (smoothingDiagram (-1) (.inr rfl)) :=
  ⟨isPlanarWindow_centerWindow fun _ => norm_val_cardinal, image_cross_inter,
    (image_smoothing_inter _).trans (congrArg (fun A => centerWindow '' (A ∩ modelSquare))
      setOf_one),
    (image_smoothing_inter _).trans (congrArg (fun A => centerWindow '' (A ∩ modelSquare))
      setOf_neg_one),
    image_smoothing_diff _, image_smoothing_diff _⟩

lemma quarterTurn_mem_modelSquare {v : EuclideanSpace ℝ (Fin 2)} :
    quarterTurn v ∈ modelSquare ↔ v ∈ modelSquare := by
  simp [modelSquare, quarterTurn_apply, Fin.forall_fin_two, and_comm]

lemma quarterTurn_image {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ v, quarterTurn v ∈ B ↔ v ∈ A) : quarterTurn '' A = B := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (h v).2 hv
  · intro hw
    have e : quarterTurn (planePoint (w 1) (-w 0)) = w := by
      rw [quarterTurn_apply]; exact plane_ext (by simp) (by simp)
    exact ⟨_, (h _).1 (e.symm ▸ hw), e⟩

lemma turnedWindow_image {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ v, quarterTurn v ∈ B ↔ v ∈ A) : turnedWindow '' A = centerWindow '' B :=
  (image_image centerWindow quarterTurn A).symm.trans (congrArg _ (quarterTurn_image h))

/-- In the turned window the two smoothings change places. -/
lemma isResolution_turnedWindow : CurveDiagram.IsResolution turnedWindow crossDiagram
    (smoothingDiagram (-1) (.inr rfl)) (smoothingDiagram 1 (.inl rfl)) := by
  obtain ⟨-, h0, hA, hB, hA', hB'⟩ := isResolution_centerWindow
  have eS := turnedWindow_image fun _ => quarterTurn_mem_modelSquare
  have e0 := turnedWindow_image (A := crossingShape ∩ modelSquare)
    (B := crossingShape ∩ modelSquare) fun v => and_congr
      (by simp [crossingShape, quarterTurn_apply, or_comm]) quarterTurn_mem_modelSquare
  have eA := turnedWindow_image (A := smoothingShapeA ∩ modelSquare)
    (B := smoothingShapeB ∩ modelSquare) fun v => and_congr (by
      show quarterTurn v 0 * quarterTurn v 1 = _ ↔ v 0 * v 1 = _
      simp only [quarterTurn_apply, planePoint_zero, planePoint_one]
      rw [show (-v 1 - v 0) ^ 2 = (v 0 + v 1) ^ 2 by ring]
      constructor <;> intro e <;> linarith) quarterTurn_mem_modelSquare
  have eB := turnedWindow_image (A := smoothingShapeB ∩ modelSquare)
    (B := smoothingShapeA ∩ modelSquare) fun v => and_congr (by
      show quarterTurn v 0 * quarterTurn v 1 = _ ↔ v 0 * v 1 = _
      simp only [quarterTurn_apply, planePoint_zero, planePoint_one]
      rw [show (-v 1 + v 0) ^ 2 = (v 0 - v 1) ^ 2 by ring]
      constructor <;> intro e <;> linarith) quarterTurn_mem_modelSquare
  exact ⟨isPlanarWindow_turnedWindow fun _ => norm_val_cardinal,
    (congrArg _ eS).trans (h0.trans e0.symm), (congrArg _ eS).trans (hB.trans eA.symm),
    (congrArg _ eS).trans (hA.trans eB.symm),
    (congrArg _ eS).trans (hB'.trans (congrArg _ eS).symm),
    (congrArg _ eS).trans (hA'.trans (congrArg _ eS).symm)⟩

lemma centerWindow_zero : centerWindow 0 = clamp (hLine (1 / 2)) ∧
    centerWindow 0 = clamp (vLine (1 / 2)) := by
  constructor <;> exact congrArg clamp (plane_ext (by simp [compress, hLine, vLine])
    (by simp [compress, hLine, vLine]))

lemma crossLink_directions (a b : ℝ) (hab : a ≠ b) :
    (crossLink a b hab).IsStrandDirection (0 : Fin 2) (1 / 2)
      (chartJac (centerWindow 0) (planePoint 1 0)) ∧
    (crossLink a b hab).IsStrandDirection (1 : Fin 2) (1 / 2)
      (chartJac (centerWindow 0) (planePoint 0 1)) := by
  have h2 : (1 / 2 : ℝ) ∈ paramDomain true := ⟨by norm_num, by norm_num⟩
  constructor
  · refine ⟨1 / 2, by norm_num, fun _ => ⟨fun h => by norm_num at h, fun h => by norm_num at h⟩, ?_⟩
    show _ = (1 / 2 : ℝ) • curveVelocityWithin (discSurface cardinalPoints) true
      (clamp ∘ hLine) (1 / 2)
    erw [crossDiagram_isPlane.velocity (0 : Fin 2) h2]
    show _ = (1 / 2 : ℝ) • chartJac (clamp (hLine (1 / 2))) (deriv hLine (1 / 2))
    rw [deriv_hLine, ← centerWindow_zero.1, ← map_smul]
    exact congrArg _ (plane_ext (by simp) (by simp))
  · refine ⟨1 / 2, by norm_num, fun _ => ⟨fun h => by norm_num at h, fun h => by norm_num at h⟩, ?_⟩
    show _ = (1 / 2 : ℝ) • curveVelocityWithin (discSurface cardinalPoints) true
      (clamp ∘ vLine) (1 / 2)
    erw [crossDiagram_isPlane.velocity (1 : Fin 2) h2]
    show _ = (1 / 2 : ℝ) • chartJac (clamp (vLine (1 / 2))) (deriv vLine (1 / 2))
    rw [deriv_vLine, ← centerWindow_zero.2, ← map_smul]
    exact congrArg _ (plane_ext (by simp) (by simp))

/-- Away from the centre nothing crosses in the diameters. -/
lemma crossLink_not_isOver {a b : ℝ} (hab : a ≠ b) {x : SmoothDisc} (hx : x ≠ centerWindow 0)
    {u w : EuclideanSpace ℝ (Fin 2)} : ¬(crossLink a b hab).IsOver x u w := by
  rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, -, -⟩
  have hc : ∀ (k : Fin 2) (r : ℝ), r ∈ paramDomain true → clamp (![hLine, vLine] k r) = x →
      ![x.val 1, x.val 0] k = 0 := fun k r hr he => by
    subst he
    fin_cases k
    · exact (exists_hLine_eq _).1 ⟨r, hr, (val_clamp (crossDiagram_isPlane.norm_le (0 : Fin 2)
          hr)).symm⟩
    · exact (exists_vLine_eq _).1 ⟨r, hr, (val_clamp (crossDiagram_isPlane.norm_le (1 : Fin 2)
          hr)).symm⟩
  have hlt' : (![a, b] : Fin 2 → ℝ) j < (![a, b] : Fin 2 → ℝ) i := hlt
  have : x.val 1 = 0 ∧ x.val 0 = 0 := by
    have h1 := hc i s hs hi
    have h2 := hc j t ht hj
    revert hlt' h1 h2
    generalize (show Fin 2 from i) = i
    generalize (show Fin 2 from j) = j
    intro hlt' h1 h2
    fin_cases i <;> fin_cases j <;> simp_all
  exact hx (SmoothDisc.val_injective (by
    rw [val_centerWindow]
    exact plane_ext (by simp [compress, this.2]) (by simp [compress, this.1])))

lemma smoothingLink_not_isOver {η : ℝ} {hη : η = 1 ∨ η = -1} {x : SmoothDisc}
    {u w : EuclideanSpace ℝ (Fin 2)} : ¬(smoothingLink η hη).IsOver x u w :=
  Link.not_isOver_of_const (r := 0) fun _ _ => rfl

lemma centerWindow_zero_mem : centerWindow 0 ∈ centerWindow '' modelSquare :=
  mem_image_of_mem _ fun _ => by simp

/-- With the horizontal diameter over, the smoothing with arcs in the second and fourth quadrants
is the A-smoothing. -/
lemma isKauffmanTriple_hOver {a b : ℝ} (h : b < a) :
    (crossLink a b h.ne').IsKauffmanTriple (smoothingLink 1 (.inl rfl))
      (smoothingLink (-1) (.inr rfl)) := by
  refine ⟨centerWindow, isResolution_centerWindow, ?_, fun x hx => ?_⟩
  · erw [mfderiv_centerWindow, mfderiv_centerWindow, fderiv_compress, fderiv_compress]
    have hd := crossLink_directions a b h.ne'
    refine ⟨(0 : Fin 2), 1 / 2, ⟨by norm_num, by norm_num⟩, (1 : Fin 2), 1 / 2,
      ⟨by norm_num, by norm_num⟩, centerWindow_zero.1.symm, centerWindow_zero.2.symm, h, ?_, ?_⟩
    · convert hd.1 using 2
      exact plane_ext (by simp) (by simp)
    · convert hd.2 using 2
      exact plane_ext (by simp) (by simp)
  · have hx' : x ≠ centerWindow 0 := fun e => hx (e ▸ centerWindow_zero_mem)
    exact ⟨funext₂ fun u w => propext (iff_of_false smoothingLink_not_isOver
      (crossLink_not_isOver _ hx')), funext₂ fun u w => propext
      (iff_of_false smoothingLink_not_isOver (crossLink_not_isOver _ hx'))⟩

/-- With the vertical diameter over, the smoothing with arcs in the first and third quadrants is
the A-smoothing. -/
lemma isKauffmanTriple_vOver {a b : ℝ} (h : a < b) :
    (crossLink a b h.ne).IsKauffmanTriple (smoothingLink (-1) (.inr rfl))
      (smoothingLink 1 (.inl rfl)) := by
  refine ⟨turnedWindow, isResolution_turnedWindow, ?_, fun x hx => ?_⟩
  · erw [mfderiv_turnedWindow, mfderiv_turnedWindow, fderiv_compress, fderiv_compress]
    have h0 : turnedWindow 0 = centerWindow 0 := congrArg centerWindow (map_zero quarterTurn)
    have hd := crossLink_directions a b h.ne
    refine ⟨(1 : Fin 2), 1 / 2, ⟨by norm_num, by norm_num⟩, (0 : Fin 2), 1 / 2,
      ⟨by norm_num, by norm_num⟩, h0 ▸ centerWindow_zero.2.symm, h0 ▸ centerWindow_zero.1.symm,
      h, ?_, ?_⟩
    · convert hd.2 using 2
      · rw [h0]
      · exact plane_ext (by simp [quarterTurn_apply]) (by simp [quarterTurn_apply])
    · obtain ⟨r, hr, hr', he⟩ := hd.1
      refine ⟨-r, neg_ne_zero.2 hr, fun _ => ⟨fun e => by norm_num at e, fun e =>
          by norm_num at e⟩, ?_⟩
      rw [neg_smul, ← he, h0, ← map_neg]
      exact congrArg _ (plane_ext (by simp [quarterTurn_apply]) (by simp [quarterTurn_apply]))
  · have h0 : turnedWindow 0 = centerWindow 0 := congrArg centerWindow (map_zero quarterTurn)
    have hx' : x ≠ centerWindow 0 := fun e =>
      hx (e ▸ h0 ▸ mem_image_of_mem _ fun _ => by simp)
    exact ⟨funext₂ fun u w => propext (iff_of_false smoothingLink_not_isOver
      (crossLink_not_isOver _ hx')), funext₂ fun u w => propext
      (iff_of_false smoothingLink_not_isOver (crossLink_not_isOver _ hx'))⟩

end Canon.discSurface
