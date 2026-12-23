import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegularLevels
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Cut
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve

/-!
# Turned lines in the cube

Lines over the places of a row, turned about the height axis by an angle that is a whole number of
turns near both faces of the cube, are monotone strands. A closed graph that shows just these in
the closed cube has a boxed tangle with this picture cut out of it.

## Main definitions

* `Canon.Skein.Encircled.linesPicture`, `Canon.Skein.Encircled.turnAbout`

## Main results

* `Canon.Skein.Encircled.exists_isCutOut_of_turned`
-/

noncomputable section

open Set Real Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircled

open RibbonExamples
open RibbonTangle hiding Space

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The picture of the lines over the places of the row `s`, framed by unit vectors. -/
def linesPicture (s : List (TangleEnd κ)) : SpacePicture κ Coupon :=
  (⋃ j, RibbonPicture.strandRibbon (laneBand s (fun _ => 1) j) (Icc 0 1) (s.get j).1, ∅)

/-- The turn of space about the height axis by an angle depending on the height; a positive
angle is anticlockwise seen against the height. -/
def turnAbout (φ : ℝ → ℝ) (z : Space) : Space :=
  !₂[cos (φ (z 1)) * z 0 + sin (φ (z 1)) * z 2, z 1,
    -sin (φ (z 1)) * z 0 + cos (φ (z 1)) * z 2]

variable {φ : ℝ → ℝ}

@[simp] lemma turnAbout_apply_one (φ : ℝ → ℝ) (z : Space) : turnAbout φ z 1 = z 1 := by
  simp [turnAbout]

lemma contDiff_turnAbout (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (turnAbout φ) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h1 : ContDiff ℝ ∞ fun z : Space => φ (z 1) := hφ.comp (by fun_prop)
  fin_cases i <;> simp [turnAbout] <;>
    fun_prop

/-- The turn keeps the height of a vector. -/
lemma coord_one_tangentMap_turnAbout (hφ : ContDiff ℝ ∞ φ) (v : TangentBundle (𝓡 3) Space) :
    coord 1 (tangentMap (𝓡 3) (𝓡 3) (turnAbout φ) v) = coord 1 v := by
  obtain ⟨z, v⟩ := v
  show EuclideanSpace.proj 1 (mfderiv (𝓡 3) (𝓡 3) (turnAbout φ) z v) = _
  rw [mfderiv_eq_fderiv]
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp z
    ((contDiff_turnAbout hφ).differentiable (by simp) z).hasFDerivAt)
  have h' : HasFDerivAt (fun y : Space => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq
    (Eventually.of_forall fun y => turnAbout_apply_one φ y))) v

/-- The place of the line through a point of the turned lines. -/
def placeOf (φ : ℝ → ℝ) (z : Space) : ℝ := cos (φ (z 1)) * z 0 - sin (φ (z 1)) * z 2

lemma placeOf_turnAbout (φ : ℝ → ℝ) (x y : ℝ) : placeOf φ (turnAbout φ !₂[x, y, 0]) = x := by
  simp [placeOf, turnAbout]
  linear_combination x * cos_sq_add_sin_sq (φ y)

lemma turnAbout_mem (φ : ℝ → ℝ) {n : ℕ} (j : Fin n) (y : ℝ) :
    |turnAbout φ !₂[lane n j, y, 0] 0| < 1 ∧ |turnAbout φ !₂[lane n j, y, 0] 2| < 1 := by
  have h := abs_lane_lt j
  constructor <;> simp [turnAbout, abs_mul] <;>
    nlinarith [abs_cos_le_one (φ y), abs_sin_le_one (φ y), abs_nonneg (lane n j),
      abs_nonneg (cos (φ y)), abs_nonneg (sin (φ y))]

variable {s : List (TangleEnd κ)}

/-- A ribbon point of the turned lines over the place `j` at the height `y`. -/
def turnedRibbon (φ : ℝ → ℝ) (j : Fin s.length) (y r : ℝ) : RibbonPoint κ (𝓡 3) Space :=
  (tangentMap (𝓡 3) (𝓡 3) (turnAbout φ)
      (framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0]),
    tangentMap (𝓡 3) (𝓡 3) (turnAbout φ)
      ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩, (s.get j).1)

/-- The ribbon points of the turned lines. -/
lemma mem_map_linesPicture_iff {d : RibbonPoint κ (𝓡 3) Space} :
    d ∈ ((linesPicture s : SpacePicture κ Coupon).map (turnAbout φ) :
      SpacePicture κ Coupon).ribbons ↔
      ∃ (j : Fin s.length) (y r : ℝ), |y| ≤ 1 ∧ 0 < r ∧ d = turnedRibbon φ j y r := by
  have hv : ∀ (j : Fin s.length) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (laneBand s (fun _ => 1) j u).proj) (Icc 0 1) t (1 : ℝ)
        : Space) = (2 : ℝ) • !₂[0, side (s.get j).2, 0] := fun j t ht => by
    refine velocityWithin_eq _ ((hasDerivAt_coords (hasDerivAt_const _ _)
      ((((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).const_mul (side (s.get j).2))
      (hasDerivAt_const _ _)).congr_deriv ?_) ht
    ext i; fin_cases i <;> simp [mul_comm]
  have hs : ∀ j : Fin s.length, side (s.get j).2 = 1 ∨ side (s.get j).2 = -1 := fun j => by
    cases (s.get j).2 <;> simp [side]
  constructor
  · rintro ⟨_, hd, rfl⟩
    obtain ⟨j, t, ht, r, hr, rfl⟩ := mem_iUnion.1 hd
    refine ⟨j, side (s.get j).2 * (2 * t - 1), r * 2, ?_, by positivity, ?_⟩
    · rcases hs j with e | e <;> rw [e, abs_le] <;> constructor <;> linarith [ht.1, ht.2]
    · simp only [turnedRibbon, laneBand, mul_one, mul_smul]
      dsimp only [tangentMapWithin]
      erw [hv j t ht]
      rfl
  · rintro ⟨j, y, r, hy, hr, rfl⟩
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have ht : (side (s.get j).2 * y + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      rcases hs j with e | e <;> rw [e] <;> constructor <;> linarith
    have hyt : side (s.get j).2 * (2 * ((side (s.get j).2 * y + 1) / 2) - 1) = y := by
      linear_combination y * side_mul_self (s.get j).2
    refine ⟨_, mem_iUnion.2 ⟨j, _, ht, r / 2, by positivity, rfl⟩, ?_⟩
    have he : ((laneBand s (fun _ => 1) j ((side (s.get j).2 * y + 1) / 2),
        ⟨(laneBand s (fun _ => 1) j ((side (s.get j).2 * y + 1) / 2)).proj,
          (r / 2) • ((2 : ℝ) • (!₂[0, side (s.get j).2, 0] : Space))⟩, (s.get j).1) :
        RibbonPoint κ (𝓡 3) Space) = (framedPoint !₂[lane s.length j, y, 0]
          !₂[-side (s.get j).2, 0, 0],
        ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩, (s.get j).1) := by
      rw [smul_smul, div_mul_cancel₀ r two_ne_zero]
      have hb : laneBand s (fun _ => 1) j ((side (s.get j).2 * y + 1) / 2) =
          framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0] := by
        simp only [laneBand, hyt, mul_one]
      exact Prod.ext hb (Prod.ext (congrArg (fun q : TangentBundle (𝓡 3) Space =>
        (⟨q.proj, r • !₂[0, side (s.get j).2, 0]⟩ : TangentBundle (𝓡 3) Space)) hb) rfl)
    dsimp only [tangentMapWithin]
    erw [hv j _ ht, he]
    rfl

/-- Near the faces the turned lines are the lines. -/
lemma turnedRibbon_of_eq_id {j : Fin s.length} {y r : ℝ}
    (h : turnAbout φ =ᶠ[𝓝 !₂[lane s.length j, y, 0]] id) :
    turnedRibbon φ j y r =
      ((framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0],
        ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩,
        (s.get j).1) : RibbonPoint κ (𝓡 3) Space) := by
  have hm : ∀ v : Space, tangentMap (𝓡 3) (𝓡 3) (turnAbout φ)
      (⟨!₂[lane s.length j, y, 0], v⟩ : TangentBundle (𝓡 3) Space) =
        ⟨!₂[lane s.length j, y, 0], v⟩ := fun v =>
    Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (by
      show mfderiv (𝓡 3) (𝓡 3) (turnAbout φ) _ v = v
      rw [h.mfderiv_eq, mfderiv_id]
      rfl))
  exact Prod.ext (hm _) (Prod.ext (hm _) rfl)

/-- A closed graph that shows in the closed cube just the turned lines has a boxed tangle with
this picture cut out of it. -/
theorem exists_isCutOut_of_turned {S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (hφ : ContDiff ℝ ∞ φ) {η : ℝ} (hη : 0 < η)
    (hend : ∀ z : Space, 1 - η ≤ |z 1| → turnAbout φ =ᶠ[𝓝 z] id)
    (hS : (RibbonPicture.ofGraph S.1).restrict closedBox =
      (linesPicture s).map (turnAbout φ)) :
    ∃ (G : Tangle κ Coupon) (δ : ℝ), IsBoxed G δ ∧ IsCutOut id S G ∧
      RibbonPicture.ofGraph G = (linesPicture s).map (turnAbout φ) := by
  set p : Fin s.length → ℝ → Space := fun j y => turnAbout φ !₂[lane s.length j, y, 0] with hp
  set σ : Fin s.length → ℝ := fun j => side (s.get j).2 with hσ
  have hσ1 : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    simp only [hσ]; cases (s.get j).2 <;> simp [side]
  have hp1 : ∀ j y, p j y 1 = y := fun j y => by simp [p]
  have hinj : ∀ {i j y y'}, p i y = p j y' → i = j ∧ y = y' := fun {i j y y'} e => by
    have e' := congrArg (placeOf φ) e
    simp only [p, placeOf_turnAbout] at e'
    exact ⟨lane_injective _ e', by simpa [hp1] using congrArg (fun z : Space => z 1) e⟩
  -- what the graph shows at a point of the cube
  have hkey : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ closedBox → ∃ j y r, |y| ≤ 1 ∧ 0 < r ∧
      S.1.curve e t = p j y ∧
      ((S.1.band e t, ⟨S.1.curve e t, (1 : ℝ) • S.1.velocity e t⟩, S.1.strandColour e) :
        RibbonPoint κ (𝓡 3) Space) = turnedRibbon φ j y r := fun e t ht hm => by
    obtain ⟨j, y, r, hy, hr, he⟩ := mem_map_linesPicture_iff.1
      ((Set.ext_iff.1 (congrArg Prod.fst hS) _).1 ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hm⟩)
    exact ⟨j, y, r, hy, hr, congrArg (fun d => d.1.proj) he, he⟩
  have hbox : ∀ {j y}, |y| ≤ 1 → p j y ∈ closedBox := fun {j y} hy i => by
    obtain ⟨h0, h2⟩ := turnAbout_mem φ j y
    fin_cases i
    exacts [h0.le, by simpa [hp1] using hy, h2.le]
  have hpt : ∀ j y, |y| ≤ 1 → ∃ e, ∃ t ∈ S.1.domain e, S.1.curve e t = p j y := fun j y hy => by
    obtain ⟨⟨e, t, ht, r, hr, he⟩, -⟩ := (Set.ext_iff.1 (congrArg Prod.fst hS) _).2
      (mem_map_linesPicture_iff.2 ⟨j, y, 1, hy, one_pos, rfl⟩)
    exact ⟨e, t, ht, (congrArg (fun d => d.1.proj) he).symm⟩
  have hnc : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c q ∉ closedBox := fun c q hq hm => by
    have h : ((fun q : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c q), S.1.label c) ∈
        ((RibbonPicture.ofGraph S.1).restrict closedBox).coupons :=
      ⟨mem_range_self c, ⟨q, hq⟩, hm⟩
    rw [hS] at h
    simp [linesPicture, RibbonPicture.map, RibbonPicture.coupons] at h
  have hvel : ∀ e, ∀ t ∈ S.1.domain e, ∀ j y, S.1.curve e t = p j y → |y| ≤ 1 →
      0 < σ j * speed S.1 e t 1 := fun e t ht j y he hy => by
    obtain ⟨j', y', r, -, hr, he', hd⟩ := hkey e t ht (he ▸ hbox hy)
    obtain ⟨rfl, -⟩ := hinj (he.symm.trans he')
    have h2 := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => coord 1 d.2.1) hd
    simp only [turnedRibbon, coord_one_tangentMap_turnAbout hφ] at h2
    have h3 : speed S.1 e t 1 = r * σ j := by
      refine Eq.trans ?_ (h2.trans ?_)
      · show _ = EuclideanSpace.proj 1 ((1 : ℝ) • (S.1.velocity e t : Space))
        rw [one_smul]
        rfl
      · show EuclideanSpace.proj 1 (r • (!₂[0, side (s.get j).2, 0] : Space)) = _
        simp [σ]
    rw [h3]
    nlinarith [show σ j * σ j = 1 from side_mul_self (s.get j).2]
  -- the segments
  have hseg : ∀ j, ∃ e a b, a < b ∧ Icc a b ⊆ S.1.domain e ∧
      S.1.curve e a = p j (-σ j) ∧ S.1.curve e b = p j (σ j) ∧
      StrictMonoOn (fun t => σ j * S.1.curve e t 1) (Icc a b) ∧
      ∀ t ∈ Icc a b, ∃ y, |y| ≤ 1 ∧ S.1.curve e t = p j y := fun j => by
    obtain ⟨e, t₀, ht₀, he₀⟩ := hpt j 0 (by simp)
    have hend' : ∀ i, ∀ x, x = 0 ∨ x = 1 → S.1.curve (Sum.inr i) x ∉ closedBox :=
        fun i x hx hm => by
      obtain ⟨c, q, hq, e⟩ := S.1.exists_coupon_of_end S.2 i hx
      exact hnc c q hq (e ▸ hm)
    have hm0 : S.1.curve e t₀ ∈ id '' modelBox := by
      rw [image_id, he₀]
      intro i
      obtain ⟨h0, h2⟩ := turnAbout_mem φ j 0
      fin_cases i
      exacts [h0, by simp [hp1], h2]
    have hns : ¬IsStop id S e t₀ := by
      rintro (h | ⟨i, rfl, hx⟩)
      · exact h hm0
      · exact hend' i t₀ hx (modelBox_subset_closedBox (image_id modelBox ▸ hm0))
    have hloop : ∀ i, e = Sum.inl i → ∃ x, S.1.curve e x ∉ id '' modelBox := by
      rintro i rfl
      by_contra! h
      simp only [image_id] at h
      have hc : Continuous fun x => S.1.curve (Sum.inl i) x 1 :=
        continuousOn_univ.1 (continuousOn_coord S.1 (Sum.inl i) 1)
      obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        (hc.continuousOn (s := Icc (0 : ℝ) 1))
      have hmax : IsLocalMax (fun x => S.1.curve (Sum.inl i) x 1) x :=
          Eventually.of_forall fun y => by
        have := hx (show Int.fract y ∈ Icc (0 : ℝ) 1 from
          ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩)
        simp only [mem_ofPred_eq] at this
        rwa [← curve_add_int S.1 i (Int.fract y) ⌊y⌋, Int.fract_add_floor] at this
      obtain ⟨j', y, -, hy, -, he', -⟩ :=
        hkey (Sum.inl i) x (mem_univ x) (modelBox_subset_closedBox (h x))
      have h1 := hvel (Sum.inl i) x (mem_univ x) j' y he' hy
      have hd := (hasDerivWithinAt_coord S.1 (Sum.inl i) 1 (mem_univ x)).hasDerivAt univ_mem
      rw [hmax.hasDerivAt_eq_zero hd] at h1
      simp at h1
    obtain ⟨a, b, hs, ht⟩ :=
      IsCollared.exists_segment Closure.isPositiveEmbedding_identity ht₀ hns hloop
    have hcl : ∀ t ∈ Icc a b, S.1.curve e t ∈ closedBox := fun t ht => by
      simpa using hs.mem_closedBox continuous_id ht
    have hline : ∀ t ∈ Icc a b, ∃ y, |y| ≤ 1 ∧ S.1.curve e t = p j y := by
      intro t htI
      obtain ⟨j', y, -, hy, -, he', -⟩ := hkey e t (hs.subset htI) (hcl t htI)
      have hc : ContinuousOn (fun t => placeOf φ (S.1.curve e t)) (Icc a b) := by
        have h : Continuous (placeOf φ) := by
          have := hφ.continuous
          unfold placeOf
          fun_prop
        exact h.comp_continuousOn ((continuousOn_curve S.1 e).mono hs.subset)
      have hmaps : MapsTo (fun t => placeOf φ (S.1.curve e t)) (Icc a b)
          (range (lane s.length)) := fun x hx => by
        obtain ⟨k, y, -, -, -, hk, -⟩ := hkey e x (hs.subset hx) (hcl x hx)
        exact ⟨k, by simp [hk, p, placeOf_turnAbout]⟩
      have := isPreconnected_Icc.constant_of_mapsTo (finite_range _).isDiscrete hc hmaps htI
        (Ioo_subset_Icc_self ht)
      simp only [he', he₀, p, placeOf_turnAbout] at this
      exact ⟨y, hy, lane_injective _ this ▸ he'⟩
    have hmono : StrictMonoOn (fun t => σ j * S.1.curve e t 1) (Icc a b) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
        (f' := fun t => σ j * speed S.1 e t 1)
        (continuousOn_const.mul ((continuousOn_coord S.1 e 1).mono hs.subset))
        (fun x hx => ((hasDerivWithinAt_coord S.1 e 1
          (hs.subset (interior_subset hx))).mono
            (interior_subset.trans hs.subset)).const_mul _) fun x hx => ?_
      obtain ⟨y, hy, he⟩ := hline x (interior_subset hx)
      exact hvel e x (hs.subset (interior_subset hx)) j y he hy
    have hext : ∀ x ∈ Icc a b, IsStop id S e x → |S.1.curve e x 1| = 1 := fun x hx hstop => by
      obtain ⟨y, hy, he⟩ := hline x hx
      have hn : S.1.curve e x ∉ modelBox := by
        rcases hstop with h | ⟨i, rfl, hx'⟩
        · simpa using h
        · exact fun hm => hend' i x hx' (modelBox_subset_closedBox hm)
      refine le_antisymm (by simpa [he, hp1] using hy) (not_lt.1 fun hlt => hn fun i => ?_)
      obtain ⟨h0, h2⟩ := turnAbout_mem φ j y
      rw [he] at hlt ⊢
      fin_cases i
      exacts [h0, hlt, h2]
    have hab := hmono (left_mem_Icc.2 hs.lt.le) (right_mem_Icc.2 hs.lt.le) hs.lt
    have ha := hext a (left_mem_Icc.2 hs.lt.le) hs.stop_left
    have hb := hext b (right_mem_Icc.2 hs.lt.le) hs.stop_right
    simp only at hab
    have hab' : S.1.curve e a 1 = -σ j ∧ S.1.curve e b 1 = σ j := by
      rcases hσ1 j with hj | hj <;> rw [hj] at hab ⊢ <;>
        rcases (abs_eq zero_le_one).1 ha with h | h <;>
        rcases (abs_eq zero_le_one).1 hb with h' | h' <;>
        exact ⟨by linarith, by linarith⟩
    obtain ⟨ya, -, hea⟩ := hline a (left_mem_Icc.2 hs.lt.le)
    obtain ⟨yb, -, heb⟩ := hline b (right_mem_Icc.2 hs.lt.le)
    have hya : ya = -σ j := by simpa [hea, hp1] using hab'.1
    have hyb : yb = σ j := by simpa [heb, hp1] using hab'.2
    exact ⟨e, a, b, hs.lt, hs.subset, hya ▸ hea, hyb ▸ heb, hmono, hline⟩
  choose e a b hlt hsub hstart hfinish hmono hline using hseg
  -- the pieces
  have hpar : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, a j + (b j - a j) * u ∈ Icc (a j) (b j) := fun j u hu =>
    ⟨by nlinarith [hu.1, hlt j], by nlinarith [hu.2, hlt j]⟩
  let P : RibbonPieces κ Coupon (𝓡 3) Space :=
    ⟨0, s.length, 0, fun i => i.elim0, fun j u => S.1.band (e j) (a j + (b j - a j) * u),
      fun c => c.elim0, fun i => i.elim0, fun j => S.1.strandColour (e j), fun c => c.elim0⟩
  have hproj : ∀ j u, (P.edge j u).proj = S.1.curve (e j) (a j + (b j - a j) * u) := fun _ _ => rfl
  have haff : ∀ j u, HasDerivAt (fun u => a j + (b j - a j) * u) (b j - a j) u := fun j u =>
    (((hasDerivAt_id u).const_mul (b j - a j)).const_add (a j)).congr_deriv (mul_one _)
  have hspeed : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (P.edge j x).proj) (Icc 0 1) u (1 : ℝ) : Space) =
        (b j - a j) • speed S.1 (e j) (a j + (b j - a j) * u) := fun j u hu => by
    have h := (hasDerivWithinAt_curve S.1 (e j) (hsub j (hpar j u hu))).scomp u
      (haff j u).hasDerivWithinAt (s := Icc 0 1) fun x hx => hsub j (hpar j x hx)
    rw [mfderivWithin_eq_fderivWithin]
    exact (congrArg (fun L : ℝ →L[ℝ] Space => L 1)
      (h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu))).trans (one_smul ℝ _)
  have hd0 : ∀ j, 0 < b j - a j := fun j => sub_pos.2 (hlt j)
  have hV : P.IsValid :=
    { isFramedLinkBand := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      smooth_edge := fun j => (S.1.contMDiffOn_band (e j)).comp
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn)
        fun u hu => hsub j (hpar j u hu)
      independent_edge := fun j u hu => by
        rw [hspeed j u hu]
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1
          (S.1.linearIndependent_band (e j) (hsub j (hpar j u hu))) (x * (b j - a j)) y
          (by rw [← smul_smul]; exact hxy)
        exact ⟨(mul_eq_zero.1 hx).resolve_right (hd0 j).ne', hy⟩
      smooth_coupon := fun c => c.elim0
      immersed_coupon := fun c => c.elim0
      injOn_edge := by
        rintro ⟨i, u⟩ hu ⟨j, u'⟩ hu' heq
        obtain ⟨y, hy, he⟩ := hline i _ (hpar i u hu)
        obtain ⟨y', hy', he'⟩ := hline j _ (hpar j u' hu')
        obtain ⟨rfl, -⟩ := hinj (he.symm.trans ((hproj i u).symm.trans
          (heq.trans ((hproj j u').trans he'))))
        have := (hmono i).injOn (hpar i u hu) (hpar i u' hu') (by
          show σ i * S.1.curve (e i) _ 1 = σ i * S.1.curve (e i) _ 1
          rw [← hproj, ← hproj]
          exact congrArg (fun z : Space => σ i * z 1) heq)
        exact Prod.ext rfl (mul_left_cancel₀ (hd0 i).ne' (add_left_cancel this))
      injOn_coupon := fun x => x.1.elim0
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun _ _ _ c => c.elim0
      free_notMem := fun _ _ c => c.elim0
      port_used := fun x => x.1.elim0
      attached := fun _ _ c => c.elim0 }
  set G := hV.toGraph with hG
  have hfree : ∀ i c, IsFreeEnd G i c := fun i c => by
    rcases hx : G.endpoint (i, c) with x | k
    · exact x.1.elim0
    · exact ⟨k, hx⟩
  have hends : ∀ j (c : Fin 2), (P.edge j ((c : ℕ) : ℝ)).proj =
      p j (if c = 0 then -σ j else σ j) := fun j c => by
    fin_cases c <;> simp [hproj, hstart, hfinish]
  have hin : ∀ j, ∀ u ∈ Ioo (0 : ℝ) 1, (P.edge j u).proj ∈ modelBox := fun j u hu => by
    obtain ⟨y, hy, he⟩ := hline j _ (hpar j u (Ioo_subset_Icc_self hu))
    rw [hproj, he]
    intro i
    obtain ⟨h0, h2⟩ := turnAbout_mem φ j y
    fin_cases i
    · exact h0
    · have h1 := hmono j (left_mem_Icc.2 (hlt j).le) (hpar j u (Ioo_subset_Icc_self hu))
        (by nlinarith [hu.1, hd0 j] : a j < a j + (b j - a j) * u)
      have h1' := hmono j (hpar j u (Ioo_subset_Icc_self hu)) (right_mem_Icc.2 (hlt j).le)
        (by nlinarith [hu.2, hd0 j] : a j + (b j - a j) * u < b j)
      simp only [hstart, hfinish, he, hp1] at h1 h1'
      show |p j y 1| < 1
      rw [hp1, abs_lt]
      rcases hσ1 j with hj | hj <;> rw [hj] at h1 h1' <;> constructor <;> linarith
    · exact h2
  have hpicG : RibbonPicture.ofGraph G = (linesPicture s).map (turnAbout φ) := by
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
    · rintro ⟨σ', u, hu, r, hr, rfl⟩
      rcases σ' with i | j
      · exact (show Fin 0 from i).elim0
      · change Fin s.length at j
        have hu' : u ∈ Icc (0 : ℝ) 1 := hu
        rw [← hS]
        refine ⟨⟨e j, _, hsub j (hpar j u hu'), r * (b j - a j), mul_pos hr (hd0 j), ?_⟩, ?_⟩
        · refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
          exact (congrArg (fun v : Space => r • v) (hspeed j u hu')).trans (smul_smul _ _ _)
        · obtain ⟨y, hy, he⟩ := hline j _ (hpar j u hu')
          exact (hproj j u).trans he ▸ hbox hy
    · intro hd
      obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_map_linesPicture_iff.1 hd
      have hy' : σ j * y ∈ Icc (σ j * S.1.curve (e j) (a j) 1) (σ j * S.1.curve (e j) (b j) 1) := by
        rw [hstart, hfinish, hp1, hp1]
        rcases hσ1 j with e | e <;> rw [e] <;> constructor <;>
          linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (hlt j).le
        (continuousOn_const.mul ((continuousOn_coord S.1 (e j) 1).mono (hsub j))) hy'
      obtain ⟨y', hy'', he⟩ := hline j t ht
      obtain rfl : y' = y := by
        have h : σ j * S.1.curve (e j) t 1 = σ j * y := hty
        rw [he, hp1] at h
        exact mul_left_cancel₀ (by rcases hσ1 j with e | e <;> rw [e] <;> norm_num) h
      obtain ⟨j', y₂, r', -, hr', he', hd'⟩ := hkey (e j) t (hsub j ht) (he ▸ hbox hy'')
      obtain ⟨rfl, rfl⟩ := hinj (he.symm.trans he')
      set u := (t - a j) / (b j - a j)
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) (hd0 j).le,
        (div_le_one (hd0 j)).2 (by linarith [ht.2])⟩
      have hut : a j + (b j - a j) * u = t := by
        simp only [u]
        rw [mul_div_cancel₀ _ (hd0 j).ne', add_sub_cancel]
      refine ⟨Sum.inr j, u, hu, r / r' / (b j - a j),
        div_pos (div_pos hr hr') (hd0 j), ?_⟩
      have hb1 := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => d.1) hd'
      have hb2 := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => (d.2.1.2 : Space)) hd'
      have hb3 := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => d.2.2) hd'
      refine Prod.ext ?_ (Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)) ?_)
      · show (turnedRibbon φ j y' r).1 = S.1.band (e j) _
        rw [hut]
        exact hb1.symm
      · show p j y' = S.1.curve (e j) _
        rw [hut, he]
      · let L : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) (turnAbout φ) !₂[lane s.length j, y', 0]
        set w : Space := !₂[0, side (s.get j).2, 0]
        set v : Space := speed S.1 (e j) t
        have hv' : (1 : ℝ) • v = L (r' • w) := hb2
        rw [one_smul, map_smul] at hv'
        have hm : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun x => (P.edge j x).proj) (Icc 0 1) u (1 : ℝ) :
            Space) = (b j - a j) • v := (hspeed j u hu).trans (by rw [hut])
        refine Eq.trans ?_ (congrArg (fun x : Space => (r / r' / (b j - a j)) • x) hm).symm
        show L (r • w) = _
        rw [map_smul, hv', smul_smul, smul_smul, div_mul_cancel₀ _ (hd0 j).ne',
          div_mul_cancel₀ _ hr'.ne']
      · exact hb3.symm
    · have : IsEmpty (Fin G.numCoupons) := Fin.isEmpty
      show range _ = _
      rw [range_eq_empty]
      simp [linesPicture, RibbonPicture.map, RibbonPicture.coupons]
  refine ⟨G, η, ⟨hη, fun i => (show Fin 0 from i).elim0, fun c => (show Fin 0 from c).elim0,
    fun j u hu => hin j u hu, fun j c _ => ?_, fun j u hu hle => ?_⟩, ?_, hpicG⟩
  · change Fin s.length at j
    show |(P.edge j _).proj 0| < 1 ∧ |(P.edge j _).proj 1| = 1 ∧ (P.edge j _).proj 2 = 0
    have hc : |(if c = 0 then -σ j else σ j)| = 1 := by
      rcases hσ1 j with e | e <;> split_ifs <;> rw [e] <;> norm_num
    rw [hends j c]
    refine ⟨(turnAbout_mem φ j _).1, by rw [hp1, hc], ?_⟩
    show turnAbout φ _ 2 = 0
    rw [(hend _ (by simp [hc]; linarith)).self_of_nhds]
    simp
  · change Fin s.length at j
    have hd : ribbonPointAt G (Sum.inr j) u ∈ (RibbonPicture.ofGraph G).ribbons := by
      refine ⟨Sum.inr j, u, hu, 1, one_pos, ?_⟩
      simp [ribbonPointAt]
    rw [hpicG] at hd
    obtain ⟨k, y, r, hy, hr, he⟩ := mem_map_linesPicture_iff.1 hd
    have hyG : (G.edge j u).proj = p k y := congrArg (fun d => d.1.proj) he
    have h1 : 1 - η ≤ |(!₂[lane s.length k, y, 0] : Space) 1| := by
      rw [hyG, hp1] at hle
      simpa using hle
    rw [turnedRibbon_of_eq_id (hend _ h1)] at he
    have hv := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => (d.2.1.2 : Space)) he
    have hf := congrArg (fun d : RibbonPoint κ (𝓡 3) Space => d.1) he
    have hs2 := side_mul_self (s.get k).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hyG]
      show turnAbout φ _ 2 = 0
      rw [(hend _ h1).self_of_nhds]
      simp
    · show (G.velocity (Sum.inr j) u : Space) 1 ≠ 0
      have h2 : (G.velocity (Sum.inr j) u : Space) 1 = r * side (s.get k).2 := by
        refine (congrArg (fun x : Space => x 1) hv).trans ?_
        simp
      rw [h2]
      exact mul_ne_zero hr.ne' fun h => by rw [h] at hs2; norm_num at hs2
    · show coord 2 (ribbonPointAt G (Sum.inr j) u).1 = 0
      rw [hf]
      simp
    · show 0 < coord 0 (ribbonPointAt G (Sum.inr j) u).2.1 * coord 1 (ribbonPointAt G _ u).1 -
        coord 1 (ribbonPointAt G (Sum.inr j) u).2.1 * coord 0 (ribbonPointAt G (Sum.inr j) u).1
      rw [hf, congrArg (fun d : RibbonPoint κ (𝓡 3) Space => d.2.1) he]
      rcases hσ1 k with h | h <;> simp only [σ] at h <;> rw [h] <;>
        simp [coord, framedPoint, hr]
  · have hfree_iff : ∀ j u, IsFreeParam G (Sum.inr j) u ↔ u = 0 ∨ u = 1 := fun j u => by
      constructor
      · rintro ⟨i, c, -, rfl, -⟩
        fin_cases c <;> simp
      · rintro (rfl | rfl)
        exacts [⟨j, 0, rfl, by simp, hfree j 0⟩, ⟨j, 1, rfl, by simp, hfree j 1⟩]
    refine ⟨contMDiff_id, Function.injective_id, fun x => by rw [mfderiv_id]; exact fun _ _ h => h,
      fun σ' u hu => ?_, ?_, fun c => (show Fin 0 from c).elim0, fun σ' => ?_,
      fun c => (show Fin 0 from c).elim0, fun e' t ht hm => ?_, fun c q hq hm => ?_⟩
    · rcases σ' with i | j
      · exact (show Fin 0 from i).elim0
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show u ∈ Icc (0 : ℝ) 1 from hu) with h | h | h
        exacts [.inr ((hfree_iff j u).2 (.inl h)), .inr ((hfree_iff j u).2 (.inr h)),
          .inl (hin j u h)]
    · rintro (i | j) u h hm
      · exact (show Fin 0 from i).elim0
      · obtain ⟨c, rfl⟩ : ∃ c : Fin 2, u = ((c : ℕ) : ℝ) := by
          rcases (hfree_iff j u).1 h with rfl | rfl
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
        have h1 := hm 1
        change |(P.edge j _).proj 1| < 1 at h1
        rw [hends j c] at h1
        erw [hp1] at h1
        rcases hσ1 j with e | e <;> split_ifs at h1 <;> rw [e] at h1 <;> norm_num at h1
    · rcases σ' with i | j
      · exact (show Fin 0 from i).elim0
      · refine ⟨e j, fun u => a j + (b j - a j) * u,
          contDiff_const.add (contDiff_const.mul contDiff_id), fun x => ?_, rfl,
          fun u hu => ⟨hsub j (hpar j u hu), ?_⟩⟩
        · rw [(haff j x).deriv]
          exact hd0 j
        · rw [tangentMap_id]
          rfl
    · rw [image_id] at hm
      obtain ⟨j, y, r, hy, hr, he, hd⟩ := hkey e' t ht (modelBox_subset_closedBox hm)
      have hmem : turnedRibbon φ j y r ∈ (RibbonPicture.ofGraph G).ribbons :=
        hpicG ▸ mem_map_linesPicture_iff.2 ⟨j, y, r, hy, hr, rfl⟩
      obtain ⟨σ', u, hu, r', -, he'⟩ := hmem
      exact ⟨σ', u, hu, (congrArg (fun d => d.1.proj) he').symm.trans he.symm⟩
    · rw [image_id] at hm
      exact absurd (modelBox_subset_closedBox hm) (hnc c q hq)

end Canon.Skein.Encircled

end
