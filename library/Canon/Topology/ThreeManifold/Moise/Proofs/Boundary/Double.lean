import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Sides
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Double

/-!
# The double of a triangulated 3-manifold with boundary

For weights and nonnegative signs of the vertices the double is the set of points over the space
at plus or minus their height: two copies glued at height zero.  It carries weights with a vertex
for each vertex of sign zero and two for each other, and vertex maps sided for the signs are
doubled by the reflection in the plane.  When the points of height zero are the boundary points of
a manifold with boundary the double is a manifold without boundary.

## Main definitions

* `Manifold3.Weights.Double`
* `Manifold3.Weights.double`: the weights on the double.
* `Manifold3.VertexMaps.double`: the vertex maps on the double.

## Main results

* `Manifold3.VertexMaps.isSided_double`
* `Manifold3.Weights.exists_chartedSpace_double`
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {V : Type*}

namespace Weights

variable (W : Weights M V) (side : V → SignType)

/-- The points over the space at plus or minus their height. -/
abbrev Double : Type _ := {x : M × ℝ // |x.2| = W.height side x.1}

variable {W side}

theorem height_nonneg (hside : ∀ u, 0 ≤ side u) (p : M) : 0 ≤ W.height side p :=
  Finset.sum_nonneg fun u _ => mul_nonneg (W.weight_nonneg u p) (by
    have := hside u; revert this; cases side u <;> simp)

theorem height_eq_zero_iff_of_nonneg (hside : ∀ u, 0 ≤ side u) {p : M} :
    W.height side p = 0 ↔ ∀ u ∈ W.carrier p, side u = 0 := by
  rw [Weights.height, Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (W.weight_nonneg u p)
    (by have := hside u; revert this; cases side u <;> simp)]
  refine forall₂_congr fun u hu => ?_
  rw [mul_eq_zero, or_iff_right (W.mem_carrier.1 hu).ne']
  cases side u <;> simp

/-- Where the height is positive some vertex of the carrier has sign one. -/
theorem exists_side_eq_one (hside : ∀ u, 0 ≤ side u) {p : M} (h : W.height side p ≠ 0) :
    ∃ u ∈ W.carrier p, side u = 1 := by
  by_contra! hall
  refine h ((height_eq_zero_iff_of_nonneg hside).2 fun u hu => ?_)
  have h1 := hall u hu
  have h2 := hside u
  revert h1 h2
  cases side u <;> simp

variable (W) in
/-- The point of the double over a point on the side of a sign. -/
def toDouble (hside : ∀ u, 0 ≤ side u) (τ : SignType) (hτ : τ ≠ 0) (p : M) : W.Double side :=
  ⟨(p, (τ : ℝ) * W.height side p), by
    rw [abs_mul, abs_of_nonneg (height_nonneg hside p)]
    cases τ <;> simp at hτ ⊢⟩

theorem continuous_toDouble (hside : ∀ u, 0 ≤ side u) {τ : SignType} (hτ : τ ≠ 0) :
    Continuous (W.toDouble hside τ hτ) :=
  (continuous_id.prodMk (continuous_const.mul (continuous_height side))).subtype_mk _

theorem isClosedEmbedding_toDouble (hside : ∀ u, 0 ≤ side u) {τ : SignType} (hτ : τ ≠ 0) :
    IsClosedEmbedding (W.toDouble hside τ hτ) := by
  refine ⟨IsEmbedding.of_leftInverse (f := fun x : W.Double side => x.1.1) (fun _ => rfl)
    (continuous_fst.comp continuous_subtype_val) (continuous_toDouble hside hτ), ?_⟩
  have h : range (W.toDouble hside τ hτ) =
      {x : W.Double side | x.1.2 = (τ : ℝ) * W.height side x.1.1} := by
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; rfl, fun h => ⟨x.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩⟩
  exact h ▸ isClosed_eq (continuous_snd.comp continuous_subtype_val)
    (continuous_const.mul ((continuous_height side).comp
      (continuous_fst.comp continuous_subtype_val)))

/-- The copy of the positive side is the set of points of nonnegative height. -/
theorem range_toDouble_one (hside : ∀ u, 0 ≤ side u) :
    range (W.toDouble hside 1 (by decide)) = {x | 0 ≤ x.1.2} := by
  ext x
  refine ⟨?_, fun h => ⟨x.1.1, Subtype.ext (Prod.ext rfl ?_)⟩⟩
  · rintro ⟨p, rfl⟩
    simpa [toDouble] using height_nonneg hside p
  · simp [toDouble, ← x.2, abs_of_nonneg (show 0 ≤ x.1.2 from h)]

variable [DecidableEq V]

variable (side) in
/-- The vertex over a vertex on the side of a sign. -/
abbrev liftVertex (τ : SignType) (u : V) : V × SignType := (u, τ * side u)

omit [DecidableEq V] in
theorem liftVertex_injective (τ : SignType) : Function.Injective (liftVertex side τ) :=
  fun _ _ h => congrArg Prod.fst h

/-- A carrier on height zero lifts alike to both sides. -/
theorem exists_image_liftVertex_eq (hside : ∀ u, 0 ≤ side u) (x : W.Double side) :
    ∃ τ : SignType, τ ≠ 0 ∧
      (W.carrier x.1.1).image (liftVertex side (SignType.sign x.1.2)) =
        (W.carrier x.1.1).image (liftVertex side τ) := by
  by_cases h : x.1.2 = 0
  · refine ⟨1, by decide, Finset.image_congr fun u hu => ?_⟩
    have h0 : W.height side x.1.1 = 0 := by rw [← x.2, h, abs_zero]
    simp [liftVertex, (height_eq_zero_iff_of_nonneg hside).1 h0 u (Finset.mem_coe.1 hu)]
  · exact ⟨_, sign_ne_zero.2 h, rfl⟩

variable (W) in
/-- The weights on the double. -/
def double (hside : ∀ u, 0 ≤ side u) : Weights (W.Double side) (V × SignType) where
  faces := {F | ∃ s ∈ W.faces, ∃ τ : SignType, τ ≠ 0 ∧ F = s.image (liftVertex side τ)}
  nonempty := by
    rintro _ ⟨s, hs, τ, -, rfl⟩
    exact (W.nonempty s hs).image _
  mono := by
    rintro _ ⟨s, hs, τ, hτ, rfl⟩ G hG hne
    have h : (s.filter fun u => liftVertex side τ u ∈ G).image (liftVertex side τ) = G := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨u, hu, he⟩ => he ▸ hu.2, fun he => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hG he)
      exact ⟨u, ⟨hu, he⟩, rfl⟩
    exact ⟨_, W.mono s hs _ (Finset.filter_subset _ _) (Finset.image_nonempty.1 (h.symm ▸ hne)),
      τ, hτ, h.symm⟩
  weight e x := if e.2 = SignType.sign x.1.2 * side e.1 then W.weight e.1 x.1.1 else 0
  continuous_weight := by
    rintro ⟨u, e⟩
    have hh : Continuous fun x : W.Double side => x.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hw : Continuous fun x : W.Double side => W.weight u x.1.1 :=
      (W.continuous_weight u).comp (continuous_fst.comp continuous_subtype_val)
    by_cases hu : side u = 0
    · simp only [hu, mul_zero]
      split_ifs
      exacts [hw, continuous_const]
    have hu1 : side u = 1 := by
      have := hside u; revert hu this; cases side u <;> simp
    have hzero : ∀ x : W.Double side, x.1.2 = 0 → W.weight u x.1.1 = 0 := fun x hx =>
      weight_eq_zero fun hc => hu ((height_eq_zero_iff_of_nonneg hside).1
        (by rw [← x.2, hx, abs_zero]) u hc)
    simp only [hu1, mul_one]
    rcases SignType.trichotomy e with rfl | rfl | rfl
    · refine (Continuous.if_le hw continuous_const hh continuous_const
        fun x hx => hzero x hx).congr fun x => ?_
      rcases lt_trichotomy x.1.2 0 with h | h | h
      · simp [h.le, sign_neg h]
      · simp [h, hzero x h]
      · simp [h.not_ge, sign_pos h]
    · refine continuous_const.congr (f := fun _ => (0 : ℝ)) fun x => ?_
      split_ifs with h
      · exact (hzero x (sign_eq_zero_iff.1 h.symm)).symm
      · rfl
    · refine (Continuous.if_le hw continuous_const continuous_const hh
        fun x hx => hzero x hx.symm).congr fun x => ?_
      rcases lt_trichotomy x.1.2 0 with h | h | h
      · simp [h.not_ge, sign_neg h]
      · simp [h, hzero x h]
      · simp [h.le, sign_pos h]
  weight_nonneg e x := by
    split_ifs
    exacts [W.weight_nonneg _ _, le_rfl]
  carrier x := (W.carrier x.1.1).image (liftVertex side (SignType.sign x.1.2))
  mem_carrier := by
    rintro ⟨u, e⟩ x
    simp only [Finset.mem_image, liftVertex, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', rfl, rfl⟩
      rw [if_pos rfl]
      exact W.mem_carrier.1 hu'
    · intro h
      split_ifs at h with he
      · exact ⟨u, W.mem_carrier.2 h, rfl, he.symm⟩
      · exact absurd h (lt_irrefl _)
  carrier_mem x := by
    obtain ⟨τ, hτ, h⟩ := exists_image_liftVertex_eq hside x
    exact ⟨_, W.carrier_mem _, τ, hτ, h⟩
  sum_carrier x := by
    rw [Finset.sum_image (liftVertex_injective _).injOn]
    simpa [liftVertex] using W.sum_carrier x.1.1
  eq_of_weight x y h := by
    have hle : ∀ a b : W.Double side, (∀ e : V × SignType,
        (if e.2 = SignType.sign a.1.2 * side e.1 then W.weight e.1 a.1.1 else 0) =
          if e.2 = SignType.sign b.1.2 * side e.1 then W.weight e.1 b.1.1 else 0) →
        ∀ u, W.weight u a.1.1 ≤ W.weight u b.1.1 := fun a b hab u => by
      have h1 := hab (u, SignType.sign a.1.2 * side u)
      simp only [if_pos] at h1
      rw [h1]
      split_ifs
      exacts [le_rfl, W.weight_nonneg _ _]
    have hp : x.1.1 = y.1.1 := W.eq_of_weight _ _ fun u =>
      le_antisymm (hle x y h u) (hle y x (fun e => (h e).symm) u)
    refine Subtype.ext (Prod.ext hp ?_)
    rcases abs_eq_abs.1 (x.2.trans ((congrArg _ hp).trans y.2.symm)) with heq | heq
    · exact heq
    by_contra hne
    have hx0 : x.1.2 ≠ 0 := fun h0 => hne (by rw [h0] at heq ⊢; linarith)
    obtain ⟨u, hu, hu1⟩ := exists_side_eq_one (W := W) hside (p := x.1.1) (by
      rw [← x.2]; exact abs_ne_zero.2 hx0)
    have h1 := h (u, SignType.sign x.1.2 * side u)
    rw [if_pos rfl, hu1, heq, Left.sign_neg, mul_one, mul_one, if_neg] at h1
    · exact (W.mem_carrier.1 hu).ne' h1
    · have hy0 : y.1.2 ≠ 0 := fun h0 => hx0 (by rw [heq, h0, neg_zero])
      have := sign_ne_zero.2 hy0
      revert this
      cases SignType.sign y.1.2 <;> simp
  exists_point := by
    rintro _ ⟨s, hs, τ, hτ, rfl⟩ w hw hw1
    obtain ⟨p, hp⟩ := W.exists_point s hs (fun u => w (liftVertex side τ u))
      (fun u hu => hw _ (Finset.mem_image_of_mem _ hu))
      (by rwa [Finset.sum_image (liftVertex_injective _).injOn] at hw1)
    refine ⟨W.toDouble hside τ hτ p, fun ⟨u, e⟩ => ?_⟩
    have hsign : SignType.sign ((τ : ℝ) * W.height side p) =
        τ * SignType.sign (W.height side p) := by
      rw [sign_mul]; cases τ <;> simp
    simp only [toDouble, hsign]
    by_cases hu : u ∈ s
    swap
    · rw [hp u, indicator_of_notMem (fun h => hu (Finset.mem_coe.1 h)),
        indicator_of_notMem, ite_self]
      rw [Finset.coe_image]
      rintro ⟨u', hu', he⟩
      exact hu ((show u' = u from congrArg Prod.fst he) ▸ Finset.mem_coe.1 hu')
    rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
    by_cases he : e = τ * side u
    · subst he
      rw [indicator_of_mem (by rw [Finset.coe_image]; exact mem_image_of_mem _ hu)]
      show _ = w (liftVertex side τ u)
      by_cases hz : w (liftVertex side τ u) = 0
      · simp [hz]
      by_cases hsu : side u = 0
      · simp [hsu]
      have hpos : 0 < W.height side p := (height_nonneg hside p).lt_of_ne' fun h0 => hsu
        ((height_eq_zero_iff_of_nonneg hside).1 h0 u (W.mem_carrier.2 (by
          rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
          exact (hw _ (Finset.mem_image_of_mem _ hu)).lt_of_ne' hz)))
      rw [sign_pos hpos, mul_one, if_pos rfl]
    · rw [indicator_of_notMem]
      swap
      · rw [Finset.coe_image]
        rintro ⟨u', -, hu'⟩
        obtain ⟨rfl, h2⟩ := Prod.mk.inj hu'
        exact he h2.symm
      split_ifs with h
      swap
      · rfl
      by_contra hz
      by_cases hsu : side u = 0
      · exact he (by simp [h, hsu])
      have hpos : 0 < W.height side p := (height_nonneg hside p).lt_of_ne' fun h0 => hsu
        ((height_eq_zero_iff_of_nonneg hside).1 h0 u (W.mem_carrier.2 (by
          rw [hp u, indicator_of_mem (Finset.mem_coe.2 hu)]
          exact (hw _ (Finset.mem_image_of_mem _ hu)).lt_of_ne' hz)))
      exact he (by rw [h, sign_pos hpos, mul_one])
  finite_star := by
    rintro ⟨u, e⟩
    refine (((W.finite_star u).prod (finite_univ : (univ : Set SignType).Finite)).image
      fun q => q.1.image (liftVertex side q.2)).subset ?_
    rintro _ ⟨⟨s, hs, τ, -, rfl⟩, hu⟩
    obtain ⟨u', hu', he⟩ := Finset.mem_image.1 hu
    obtain rfl : u' = u := congrArg Prod.fst he
    exact ⟨(s, τ), ⟨⟨hs, hu'⟩, mem_univ _⟩, rfl⟩
  isCompact_face := by
    rintro _ ⟨s, hs, τ, hτ, rfl⟩
    suffices h : {x : W.Double side | (W.carrier x.1.1).image
        (liftVertex side (SignType.sign x.1.2)) ⊆ s.image (liftVertex side τ)} =
        W.toDouble hside τ hτ '' W.closedFace s by
      exact h ▸ (W.isCompact_face s hs).image (continuous_toDouble hside hτ)
    ext x
    constructor
    · intro hx
      refine ⟨x.1.1, fun u hu => ?_, Subtype.ext (Prod.ext rfl ?_)⟩
      · obtain ⟨u', hu', he⟩ := Finset.mem_image.1 (hx (Finset.mem_image_of_mem _ hu))
        exact (show u' = u from congrArg Prod.fst he) ▸ hu'
      show (τ : ℝ) * W.height side x.1.1 = x.1.2
      by_cases h0 : W.height side x.1.1 = 0
      · rw [h0, mul_zero]
        exact (abs_eq_zero.1 (x.2.trans h0)).symm
      obtain ⟨u, hu, hu1⟩ := exists_side_eq_one hside h0
      obtain ⟨u', -, he⟩ := Finset.mem_image.1 (hx (Finset.mem_image_of_mem _ hu))
      obtain ⟨rfl, he⟩ := Prod.mk.inj he
      rw [hu1, mul_one, mul_one] at he
      rw [he, ← x.2, sign_mul_abs]
    · rintro ⟨p, hp, rfl⟩
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      refine Finset.mem_image.2 ⟨u, hp hu, Prod.ext rfl ?_⟩
      show τ * side u = SignType.sign ((τ : ℝ) * W.height side p) * side u
      by_cases hsu : side u = 0
      · simp [hsu]
      have hpos : 0 < W.height side p := (height_nonneg hside p).lt_of_ne' fun h0 =>
        hsu ((height_eq_zero_iff_of_nonneg hside).1 h0 u hu)
      rw [sign_mul, sign_pos hpos, mul_one]
      cases τ <;> simp

theorem height_double (hside : ∀ u, 0 ≤ side u) (x : W.Double side) :
    (W.double hside).height Prod.snd x = x.1.2 := by
  show ∑ e ∈ (W.carrier x.1.1).image _, _ = _
  rw [Finset.sum_image (liftVertex_injective _).injOn]
  calc ∑ u ∈ W.carrier x.1.1, _ =
      ∑ u ∈ W.carrier x.1.1, ((SignType.sign x.1.2 : SignType) : ℝ) *
        (W.weight u x.1.1 * (side u : ℝ)) := Finset.sum_congr rfl fun u _ => by
        simp only [double, liftVertex, if_pos]
        rw [SignType.coe_mul]
        ring
    _ = _ := by rw [← Finset.mul_sum, ← Weights.height, ← x.2, sign_mul_abs]

/-- On the positive copy the weights at the lifts to that side are the weights. -/
theorem weight_double_toDouble (hside : ∀ u, 0 ≤ side u) (u : V) (q : M) :
    (W.double hside).weight (liftVertex side 1 u) (W.toDouble hside 1 (by decide) q) =
      W.weight u q := by
  simp only [double, toDouble, liftVertex, SignType.coe_one, one_mul]
  rcases (height_nonneg (W := W) hside q).lt_or_eq with h | h
  · rw [sign_pos h, one_mul, if_pos rfl]
  · by_cases hu : side u = 0
    · simp [hu]
    · rw [← h, sign_zero, zero_mul, if_neg hu, weight_eq_zero fun hc =>
        hu ((height_eq_zero_iff_of_nonneg hside).1 h.symm u hc)]

/-- On the positive copy the carriers are lifted to that side. -/
theorem carrier_double_toDouble (hside : ∀ u, 0 ≤ side u) (q : M) :
    (W.double hside).carrier (W.toDouble hside 1 (by decide) q) =
      (W.carrier q).image (liftVertex side 1) := by
  refine Finset.image_congr fun u hu => Prod.ext rfl ?_
  show SignType.sign ((1 : SignType) * W.height side q : ℝ) * side u = 1 * side u
  rcases (height_nonneg (W := W) hside q).lt_or_eq with h | h
  · simp [sign_pos h]
  · simp [(height_eq_zero_iff_of_nonneg hside).1 h.symm u (Finset.mem_coe.1 hu)]

omit [DecidableEq V] in
/-- When the points of height zero are the boundary points, the double is a manifold without
boundary. -/
theorem exists_chartedSpace_double (hside : ∀ u, 0 ≤ side u)
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (hb : ∀ p, W.height side p = 0 ↔ p ∈ Canon.manifoldBoundary 3 M) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (W.Double side)) := by
  have hcover : range (W.toDouble hside 1 (by decide)) ∪ range (W.toDouble hside (-1) (by decide)) =
      univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases le_total 0 x.1.2 with h | h
    · exact Or.inl (by rw [range_toDouble_one]; exact h)
    · exact Or.inr ⟨x.1.1, Subtype.ext (Prod.ext rfl (by
        simp [toDouble, ← x.2, abs_of_nonpos h]))⟩
  have hglue : ∀ p q, W.toDouble hside 1 (by decide) p = W.toDouble hside (-1) (by decide) q ↔
      p = q ∧ p ∈ TopManifold.boundary 3 M := by
    intro p q
    rw [hM.boundary_eq_other, ← hb p]
    simp only [toDouble, Subtype.ext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨rfl, h⟩
      simp at h
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simp [h]⟩
  have h := TopManifold.exists_chart_of_glued hM.toOther.exists_chart
    (isClosedEmbedding_toDouble hside _) (isClosedEmbedding_toDouble hside _) hcover hglue
  choose c hc using h
  exact ⟨⟨range c, c, hc, mem_range_self⟩⟩

end Weights

/-- The reflection of space in the plane where the first coordinate vanishes. -/
def reflectFst : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 ![-y 0, y 1, y 2]
  map_add' y z := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r y := by ext i; fin_cases i <;> simp

theorem reflectFst_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : reflectFst y 0 = -y 0 := rfl

theorem reflectFst_of_eq_zero {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) :
    reflectFst y = y := by
  ext i
  fin_cases i <;> simp [reflectFst, h]

theorem reflectFst_injective : Function.Injective reflectFst :=
  Function.LeftInverse.injective (g := reflectFst) fun y => by
    ext i
    fin_cases i <;> simp [reflectFst]

namespace VertexMaps

open Weights

variable {W : Weights M V} {side : V → SignType} [DecidableEq V] (P : VertexMaps W)

/-- The vertex maps on the double: at the vertices of sign zero the negative side is reflected. -/
def double (hP : P.IsSided side) (hside : ∀ u, 0 ≤ side u) : VertexMaps (W.double hside) where
  pos e e' := if e.2 = 0 ∧ e'.2 = -1 then reflectFst (P.pos e.1 e'.1) else P.pos e.1 e'.1
  injOn := by
    rintro ⟨v, e⟩ x hx y hy hxy
    -- on the star the map is that of the vertex, reflected on the negative side
    have key : ∀ x ∈ (W.double hside).openStar {(v, e)}, x.1.1 ∈ W.openStar {v} ∧
        e = SignType.sign x.1.2 * side v ∧
        (W.double hside).linearMapAt (fun e' => if e = 0 ∧ e'.2 = -1 then
          reflectFst (P.pos v e'.1) else P.pos v e'.1) (v, e) x =
        if e = 0 ∧ SignType.sign x.1.2 = -1 then
          reflectFst (W.linearMapAt (P.pos v) v x.1.1) else W.linearMapAt (P.pos v) v x.1.1 := by
      intro x hx
      obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (Finset.singleton_subset_iff.1 hx)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hu' : x.1.1 ∈ W.openStar {u} := Finset.singleton_subset_iff.2 hu
      refine ⟨hu', rfl, ?_⟩
      rw [Weights.linearMapAt_eq_carrier _ hx, Weights.linearMapAt_eq_carrier _ hu']
      show ∑ e' ∈ (W.carrier x.1.1).image _, _ = _
      rw [Finset.sum_image (liftVertex_injective _).injOn]
      simp only [Weights.double, liftVertex, if_pos]
      by_cases hcase : SignType.sign x.1.2 * side u = 0 ∧ SignType.sign x.1.2 = -1
      swap
      · rw [if_neg hcase]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : SignType.sign x.1.2 * side u = 0 ∧ SignType.sign x.1.2 * side k = -1
        · refine absurd ⟨hk.1, ?_⟩ hcase
          have := hside k
          revert this
          cases hsk : side k <;> cases hsx : SignType.sign x.1.2 <;> simp [hsk, hsx] at hk ⊢
        · rw [if_neg hk]
      obtain ⟨he0, hneg⟩ := hcase
      have hu0 : side u = 0 := by simpa [hneg] using he0
      rw [if_pos ⟨he0, hneg⟩, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_smul]
      by_cases hk1 : side k = 0
      · have h0 : P.pos u k 0 = 0 := sign_eq_zero_iff.1
          ((hP.sign_coord _ (W.carrier_mem _) u hu hu0 k hk).trans hk1)
        simp [hk1, reflectFst_of_eq_zero h0]
      · have : side k = 1 := by
          have := hside k; revert hk1 this; cases side k <;> simp
        rw [if_pos ⟨he0, by rw [hneg, this, mul_one]⟩]
    obtain ⟨hx', hex, hgx⟩ := key x hx
    obtain ⟨hy', hey, hgy⟩ := key y hy
    have hxy' := hgx.symm.trans (hxy.trans hgy)
    -- the sign of the height is told by the map
    have hsign : SignType.sign x.1.2 = SignType.sign y.1.2 := by
      by_cases hv : side v = 0
      · have hval : ∀ z : W.Double side, z.1.1 ∈ W.openStar {v} → SignType.sign z.1.2 =
            SignType.sign ((if e = 0 ∧ SignType.sign z.1.2 = -1 then
              reflectFst (W.linearMapAt (P.pos v) v z.1.1)
              else W.linearMapAt (P.pos v) v z.1.1) 0) := by
          intro z hz
          have he0 : e = 0 := by rw [hex, hv, mul_zero]
          have h1 := hP.sign_linearMapAt hv hz
          rw [← z.2] at h1
          rcases lt_trichotomy z.1.2 0 with h | h | h
          · rw [if_pos ⟨he0, sign_neg h⟩, reflectFst_apply_zero, Left.sign_neg, h1,
              sign_pos (abs_pos.2 h.ne), sign_neg h]
          · rw [if_neg (by simp [h]), h1, h, abs_zero]
          · rw [if_neg (by simp [sign_pos h]), h1, abs_of_pos h]
        rw [hval x hx', hval y hy', hxy']
      · have hv1 : side v = 1 := by
          have := hside v; revert hv this; cases side v <;> simp
        rw [hv1, mul_one] at hex hey
        exact hex.symm.trans hey
    have hpq : x.1.1 = y.1.1 := by
      refine P.injOn v hx' hy' ?_
      rw [hsign] at hxy'
      split_ifs at hxy'
      exacts [reflectFst_injective hxy', hxy']
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← sign_mul_abs x.1.2, ← sign_mul_abs y.1.2, hsign, x.2, y.2, hpq]

/-- The doubled vertex maps are sided for the sides. -/
theorem isSided_double (hP : P.IsSided side) (hside : ∀ u, 0 ≤ side u) :
    (P.double hP hside).IsSided Prod.snd := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, -, τ, hτ, rfl⟩
    rcases SignType.trichotomy τ with rfl | rfl | rfl
    · refine Or.inr fun e he => ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 he
      have := hside u
      show (-1 : SignType) * side u ≤ 0
      revert this
      cases side u <;> simp
    · exact absurd rfl hτ
    · refine Or.inl fun e he => ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 he
      simpa [liftVertex] using hside u
  · rintro _ ⟨s, hs, τ, hτ, rfl⟩ a ha ha0 b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hb
    have hv0 : side v = 0 := (mul_eq_zero.1 ha0).resolve_left hτ
    have h := hP.sign_coord s hs v hv hv0 u hu
    simp only [double, liftVertex, hv0, mul_zero, true_and]
    have := hside u
    revert this h hτ
    cases τ <;> cases side u <;>
      simp (config := { decide := true }) [reflectFst_apply_zero, Left.sign_neg]

end VertexMaps

end Manifold3
