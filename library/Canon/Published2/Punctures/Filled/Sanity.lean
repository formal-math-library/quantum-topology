import Canon.Lemmas.Links2.Punctures.Filled
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.TypeCompact
import Canon.Published2.Punctures.Filled
import Canon.Published2.RiemannSphere.Atlas
import Canon.Surface.Punctured

/-!
# Tests for filling in punctures

* The plane with its puncture at infinity: filling it in gives the Riemann sphere.
* The punctured surfaces of the library: a closed surface without finitely many points has
  punctures at these points, and filling them in gives the closed surface back.
* The topology: the neighbourhoods of an added point contain the points with small coordinates;
  the space is open and Hausdorff, and the added points are all that is new.
* What fails: a point of the plane is no puncture of the plane, and two punctures have different
  coordinates.
-/

namespace Published2.Punctures.FilledSanity

open TopologicalSpace Topology Set

variable {E X ι : Type*} [NormedAddCommGroup E] [TopologicalSpace X] (P : Punctures E X ι)

/-! ### The topology -/

/-- The centre of the disc glued onto the end at a puncture is the added point, and the other
points of the disc are those with the same coordinate. -/
theorem disc_zero_and_disc_coe (i : ι) :
    P.disc i ⟨0, Metric.mem_ball_self one_pos⟩ = P.point i ∧
      ∀ v : puncturedBall E, P.disc i ⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ =
        P.inclusion (P.chart i v) :=
  ⟨P.disc_zero i rfl, P.disc_coe i⟩

/-- A subset of the filled space is open exactly when the points of `X` in it form an open subset
of `X` and, if it contains the point added at a puncture, it contains all points of `X` whose
coordinate at this puncture is small. -/
theorem isOpen_iff_exists_norm_lt {s : Set P.Filled} :
    IsOpen s ↔ IsOpen (P.inclusion ⁻¹' s) ∧ ∀ i, P.point i ∈ s →
      ∃ r > 0, ∀ v : puncturedBall E, ‖v.1‖ < r → P.inclusion (P.chart i v) ∈ s := by
  refine isOpen_iff.trans (and_congr_right fun hs => forall_congr' fun i => ?_)
  have h₀ : (0 : E) ∈ Metric.ball (0 : E) 1 := Metric.mem_ball_self one_pos
  constructor
  · intro h hi
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 h ⟨0, h₀⟩ (by rwa [mem_preimage, P.disc_zero i rfl])
    refine ⟨r, hr, fun v hv => ?_⟩
    rw [← P.disc_coe]
    exact hrs (by rwa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right])
  · intro h
    refine Metric.isOpen_iff.2 fun w hw => ?_
    by_cases hw₀ : w.1 = 0
    · rw [mem_preimage, P.disc_zero i hw₀] at hw
      obtain ⟨r, hr, hrs⟩ := h hw
      refine ⟨r, hr, fun v hv => ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, hw₀, dist_zero_right] at hv
      by_cases hv₀ : v.1 = 0
      · rwa [mem_preimage, P.disc_zero i hv₀]
      · rw [mem_preimage, P.disc_of_ne_zero i hv₀]
        exact hrs _ hv
    · have hc : IsOpen (P.disc i '' {v | v.1 ≠ 0} ∩ s) := by
        have : P.disc i '' {v | v.1 ≠ 0} ∩ s =
            P.inclusion '' (range (P.chart i) ∩ P.inclusion ⁻¹' s) := by
          ext y
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hy⟩
            rw [P.disc_of_ne_zero i hv] at hy ⊢
            exact ⟨_, ⟨mem_range_self _, hy⟩, rfl⟩
          · rintro ⟨_, ⟨⟨v, rfl⟩, hy⟩, rfl⟩
            exact ⟨⟨_, v.2.1, P.disc_coe i v⟩, hy⟩
        rw [this]
        exact P.isOpenEmbedding_inclusion.isOpenMap _
          ((P.isOpenEmbedding_chart i).isOpen_range.inter hs)
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (hc.preimage (P.continuous_disc i)) w
        ⟨⟨w, hw₀, rfl⟩, hw⟩
      exact ⟨r, hr, fun v hv => (hrs hv).2⟩

/-- The space is an open subset of the filled space, and the points added at the punctures, one
for each, are the remaining points. -/
theorem isOpenEmbedding_inclusion_and_compl_range :
    IsOpenEmbedding P.inclusion ∧ Function.Injective P.point ∧
      (range P.inclusion)ᶜ = range P.point := by
  refine ⟨P.isOpenEmbedding_inclusion, P.point_injective, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := P.exists_inclusion_or_point y
  · simpa using fun i h => P.inclusion_ne_point x i h.symm
  · simpa using fun x h => P.inclusion_ne_point x i h

/-- The disc glued onto the end at a puncture is an open subset of the filled space. -/
theorem isOpenEmbedding_disc (i : ι) : IsOpenEmbedding (P.disc i) :=
  P.isOpenEmbedding_disc i

/-- The filled space of a Hausdorff space is Hausdorff. -/
theorem t2Space_filled [T2Space X] : T2Space P.Filled :=
  P.t2Space

/-! ### The plane and the Riemann sphere -/

theorem isOpenMap_inv_puncturedBall : IsOpenMap fun v : puncturedBall ℂ => v.1⁻¹ := fun s hs => by
  have h := (continuousOn_inv₀ (G₀ := ℂ)).isOpen_inter_preimage isOpen_ne
    ((puncturedBall ℂ).isOpen.isOpenEmbedding_subtypeVal.isOpenMap s hs)
  convert h using 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨inv_ne_zero v.2.1, v, hv, (inv_inv v.1).symm⟩
  · rintro ⟨-, v, hv, hvw⟩
    exact ⟨v, hv, inv_eq_iff_eq_inv.2 hvw⟩

/-- The puncture at infinity of the plane, with the coordinate `1 / z`. -/
noncomputable def planeAtInfinity : Punctures ℂ ℂ Unit where
  chart _ v := v.1⁻¹
  isOpenEmbedding_chart _ := .of_continuous_injective_isOpenMap
    (continuous_subtype_val.inv₀ fun v => v.2.1)
    (fun _ _ h => Subtype.ext (inv_injective h)) isOpenMap_inv_puncturedBall
  disjoint_range_chart i j h := absurd (Subsingleton.elim i j) h
  isClosed_image_chart _ r hr := by
    have : (fun v : puncturedBall ℂ => v.1⁻¹) '' {v | ‖v.1‖ ≤ r} = {w : ℂ | 1 ≤ r * ‖w‖} := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        have h := norm_pos_iff.2 v.2.1
        rw [mem_ofPred_eq, norm_inv, ← div_eq_mul_inv, one_le_div h]
        exact hv
      · intro hw
        have hw₀ : w ≠ 0 := fun h => by simp [h] at hw; linarith
        have h := norm_pos_iff.2 hw₀
        have h' : ‖w⁻¹‖ ≤ r := by
          rw [norm_inv, inv_le_iff_one_le_mul₀ h]
          exact hw
        exact ⟨⟨w⁻¹, inv_ne_zero hw₀, h'.trans_lt hr⟩, h', inv_inv w⟩
    rw [this]
    exact isClosed_le continuous_const (by fun_prop)

/-- The plane has a puncture at infinity, with the coordinate `1 / z`.  Filling it in gives the
Riemann sphere, the added point being its point at infinity. -/
theorem exists_punctures_plane : ∃ P : Punctures ℂ ℂ Unit, (∀ v, P.chart () v = v.1⁻¹) ∧
    ∃ h : P.Filled ≃ₜ OnePoint ℂ, (∀ z : ℂ, h (P.inclusion z) = z) ∧
      h (P.point ()) = OnePoint.infty := by
  have ho : IsOpenEmbedding RiemannSphere.coordinateAtInfinity.symm :=
    RiemannSphere.coordinateAtInfinity.symm.isOpenEmbedding rfl
  obtain ⟨h, h₁, h₂⟩ := planeAtInfinity.exists_homeomorph (j := fun z : ℂ => (z : OnePoint ℂ))
    (d := fun _ v => RiemannSphere.coordinateAtInfinity.symm v.1) OnePoint.isOpenEmbedding_coe
    (fun _ => ho.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
    (fun _ v => by
      change (if v.1 = 0 then OnePoint.infty else ((1 / v.1 : ℂ) : OnePoint ℂ)) = _
      rw [if_neg v.2.1, one_div]
      rfl)
    (fun _ _ _ => rfl)
    (by
      rw [OnePoint.compl_range_coe, range_const]
      change _ = {if (0 : ℂ) = 0 then OnePoint.infty else ((1 / 0 : ℂ) : OnePoint ℂ)}
      rw [if_pos rfl])
  refine ⟨planeAtInfinity, fun _ => rfl, h, h₁, ?_⟩
  rw [← planeAtInfinity.disc_zero () (v := ⟨0, Metric.mem_ball_self one_pos⟩) rfl, h₂]
  exact if_pos rfl

/-! ### Punctured surfaces -/

/-- If filling in the punctures of `X` gives a closed surface of genus `g`, then `X` is a punctured
surface of genus `g`, with the given punctures. -/
theorem isPuncturedSurface_inclusion [Finite ι] {g : ℕ} (h : Surface.IsOfType P.Filled g 0 0) :
    Surface.IsPuncturedSurface P.inclusion g (Nat.card ι) := by
  have hr : (range P.inclusion)ᶜ = range P.point := by
    ext y
    obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := P.exists_inclusion_or_point y
    · simpa using fun i h => P.inclusion_ne_point x i h.symm
    · simpa using fun x h => P.inclusion_ne_point x i h
  refine ⟨h, P.isOpenEmbedding_inclusion, hr ▸ finite_range _, ?_⟩
  rw [hr, ← image_univ, ncard_image_of_injective _ P.point_injective, ncard_univ]

/-- Every punctured surface `j : X → Y` of the library, a closed surface `Y` without finitely many
points, has punctures at these points, and filling them in gives the closed surface back. -/
theorem exists_punctures_of_isPuncturedSurface {Y : Type*} [TopologicalSpace Y] {j : X → Y}
    {g p : ℕ} (h : Surface.IsPuncturedSurface j g p) :
    ∃ (P : Punctures ℂ X ((range j)ᶜ : Set Y)) (k : P.Filled ≃ₜ Y),
      (∀ x, k (P.inclusion x) = j x) ∧ ∀ y, k (P.point y) = y := by
  have : T2Space Y := h.1.t2Space
  obtain ⟨φ, hφ, hφ₀, hφd⟩ := Surface.exists_isOpenEmbedding_pairwiseDisjoint h.2.2.1
    fun q _ => h.1.isPlanarAt q
  have hr (y : ((range j)ᶜ : Set Y)) (v : puncturedBall ℂ) : φ y v.1 ∈ range j := by
    by_contra hv
    by_cases hy : φ y v.1 = y
    · exact v.2.1 ((hφ y y.2).injective (hy.trans (hφ₀ y y.2).symm))
    · exact disjoint_left.1 (hφd y.2 hv (Ne.symm hy)) (mem_range_self _) ⟨0, hφ₀ _ hv⟩
  choose c hc using hr
  have hcd (y : ((range j)ᶜ : Set Y)) : j ∘ c y = φ y ∘ Subtype.val := funext (hc y)
  let P : Punctures ℂ X ((range j)ᶜ : Set Y) :=
    { chart := c
      isOpenEmbedding_chart y := by
        refine .of_comp _ h.2.1 ?_
        rw [hcd]
        exact (hφ y y.2).comp (puncturedBall ℂ).isOpen.isOpenEmbedding_subtypeVal
      disjoint_range_chart y z hyz := by
        refine disjoint_left.2 ?_
        rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
        refine disjoint_left.1 (hφd y.2 z.2 fun h => hyz (Subtype.ext h)) (mem_range_self v.1)
          ⟨w.1, ?_⟩
        rw [← hc, ← hc, hw]
      isClosed_image_chart y r hr := by
        have : c y '' {v | ‖v.1‖ ≤ r} = j ⁻¹' (φ y '' Metric.closedBall 0 r) := by
          ext x
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨v.1, mem_closedBall_zero_iff.2 hv, (hc y v).symm⟩
          · rintro ⟨v, hv, hvx⟩
            rw [mem_closedBall_zero_iff] at hv
            have hv₀ : v ≠ 0 := fun h₀ => y.2 ⟨x, by rw [← hvx, h₀, hφ₀ y y.2]⟩
            exact ⟨⟨v, hv₀, hv.trans_lt hr⟩, hv, h.2.1.injective ((hc y _).trans hvx)⟩
        rw [this]
        exact ((isCompact_closedBall _ _).image (hφ y y.2).continuous).isClosed.preimage
          h.2.1.continuous }
  obtain ⟨k, hk₁, hk₂⟩ := P.exists_homeomorph h.2.1 (d := fun y v => φ y v.1)
    (fun y => (hφ y y.2).comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
    (fun y v => (hc y v).symm) (fun y z hyz => by
      have : φ y 0 = φ z 0 := hyz
      rw [hφ₀ y y.2, hφ₀ z z.2] at this
      exact Subtype.ext this)
    (by
      ext y
      refine ⟨fun hy => ⟨⟨y, hy⟩, hφ₀ y hy⟩, ?_⟩
      rintro ⟨z, rfl⟩
      change φ z 0 ∈ _
      rw [hφ₀ z z.2]
      exact z.2)
  refine ⟨P, k, hk₁, fun y => ?_⟩
  rw [← P.disc_zero y (v := ⟨0, Metric.mem_ball_self one_pos⟩) rfl, hk₂]
  exact hφ₀ y y.2

/-! ### What fails -/

/-- A point of the plane is no puncture of the plane: no puncture has the coordinate `z`, because
the centre of this coordinate is not missing. -/
theorem not_chart_eq_coe (P : Punctures ℂ ℂ Unit) : P.chart () ≠ fun v => v.1 := fun h => by
  have hc := P.isClosed_image_chart () (1 / 2) (by norm_num)
  rw [h] at hc
  have h₀ : (0 : ℂ) ∈ closure ((fun v : puncturedBall ℂ => v.1) '' {v | ‖v.1‖ ≤ 1 / 2}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hδ : 0 < min (ε / 2) (1 / 2) := by positivity
    have hn : ‖((min (ε / 2) (1 / 2) : ℝ) : ℂ)‖ = min (ε / 2) (1 / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
    refine ⟨_, ⟨⟨(min (ε / 2) (1 / 2) : ℝ), ?_, ?_⟩, ?_, rfl⟩, ?_⟩
    · exact norm_pos_iff.1 (by rw [hn]; exact hδ)
    · rw [hn]
      exact (min_le_right _ _).trans_lt (by norm_num)
    · rw [mem_ofPred_eq, hn]
      exact min_le_right _ _
    · rw [dist_zero_left, hn]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [hc.closure_eq] at h₀
  obtain ⟨v, -, hv⟩ := h₀
  exact v.2.1 hv

/-- Different punctures have different coordinates. -/
theorem chart_ne_chart (P : Punctures ℂ X ι) {i j : ι} (h : i ≠ j) : P.chart i ≠ P.chart j := by
  intro hij
  let v : puncturedBall ℂ := ⟨1 / 2, by norm_num, by norm_num⟩
  exact disjoint_left.1 (P.disjoint_range_chart h) (mem_range_self v) ⟨v, by rw [hij]⟩

end Published2.Punctures.FilledSanity
