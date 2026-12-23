/-
Tests for `Canon.Published2.Hyperbolic.IdealLink`: links of ideal vertices.
-/
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Published2.Hyperbolic.IdealLink
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for links of ideal vertices

* The link at `∞` consists of vertical half-lines: it is a set of points of the plane
  (`mem_idealLink_infty_iff`), and isometries carry links to links (`image_smul_mem_idealLink_iff`).
* The link of an ideal tetrahedron at `∞` is a Euclidean triangle (`idealLink_idealSimplex`), that
  of a horoball at its centre is a plane, and a region that stays away from `v` has the empty link
  at `v`.
* Without gluings the link of a glued complex is that of the polyhedron (`exists_equiv_gluedLink`).
  When the opposite sides of a square column are glued, its link at `∞` is a torus
  (`exists_equiv_torus`).
-/

namespace Published2.Hyperbolic.IdealLinkSanity

open _root_.Hyperbolic Filter Topology
open scoped MatrixGroups OnePoint Pointwise

/-- The vertical half-line over a point of the plane. -/
def vertical (b : ℂ) : Set UpperHalfSpace :=
  {p | p.z = b}

/-- The point of height `t` tends to `∞` on a vertical half-line. -/
theorem tendsto_mk (b : ℂ) : Tendsto (fun t : ℝ => UpperHalfSpace.mk b (max t 1)
    (lt_max_of_lt_right one_pos)) atTop (idealNhds ∞) :=
  tendsto_idealNhds_infty_of_t (tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id)

/-- Near `∞` the points leave every compact set of coordinates. -/
theorem eventually_notMem {K : Set (ℂ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ p : UpperHalfSpace in idealNhds ∞, (p.z, p.t) ∉ K :=
  (tendsto_idealNhds_infty_iff.1 tendsto_id).eventually hK.compl_mem_cocompact

/-- **The link at `∞` consists of vertical half-lines**: those which above some height lie in the
region. -/
theorem mem_idealLink_infty_iff {P L : Set UpperHalfSpace} :
    L ∈ idealLink P ∞ ↔
      ∃ b, L = vertical b ∧ ∃ T : ℝ, ∀ p : UpperHalfSpace, p.z = b → T ≤ p.t → p ∈ P := by
  constructor
  · rintro ⟨⟨b, rfl⟩ | ⟨c, u, r, -, -, rfl⟩, hL, hP⟩
    · refine ⟨b, rfl, ?_⟩
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_mk b).eventually hP)
      refine ⟨max T 1, fun p hp ht => ?_⟩
      have h1 := hT p.t (le_of_max_le_left ht) rfl
      have h2 : p = UpperHalfSpace.mk b (max p.t 1) (lt_max_of_lt_right one_pos) :=
        UpperHalfSpace.ext hp (max_eq_left (le_of_max_le_right ht)).symm
      rwa [h2]
    · refine absurd ?_ hL
      filter_upwards [eventually_notMem ((isCompact_closedBall c |r|).prod
        (isCompact_Icc (a := 0) (b := |r|)))] with p hp
      rintro ⟨-, h⟩
      have h1 := Complex.normSq_nonneg (p.z - c)
      refine hp ⟨?_, p.t_pos.le, ?_⟩
      · rw [mem_closedBall_iff_norm, ← abs_norm, ← sq_le_sq, ← Complex.normSq_eq_norm_sq]
        nlinarith [p.t_pos]
      · exact (le_abs_self _).trans (sq_le_sq.1 (by nlinarith))
  · rintro ⟨b, rfl, T, hT⟩
    refine ⟨Or.inl ⟨b, rfl⟩, (tendsto_mk b).frequently (Frequently.of_forall fun t => rfl), ?_⟩
    filter_upwards [eventually_notMem ((isCompact_singleton (x := b)).prod
      (isCompact_Icc (a := 0) (b := T)))] with p hp hb
    exact hT p hb (not_lt.1 fun h => hp ⟨hb, p.t_pos.le, h.le⟩)

/-- The link of an ideal tetrahedron at its vertex `∞` is the Euclidean triangle whose corners are
its other vertices. -/
theorem idealLink_idealSimplex (a b c : ℂ) :
    idealLink (idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)]) ∞ =
      vertical '' convexHull ℝ {a, b, c} := by
  ext L
  rw [mem_idealLink_infty_iff]
  constructor
  · rintro ⟨z, rfl, T, hT⟩
    have h1 := hT (.mk z (max T 1) (lt_max_of_lt_right one_pos)) rfl (le_max_left T 1)
    obtain ⟨w, hw, hsum, hz, -⟩ := (mem_idealSimplex_infty_iff a b c _).1 h1
    exact ⟨z, (mem_convexHull_triple_iff a b c z).2 ⟨w, hw, hsum, hz⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hsum, hz⟩ := (mem_convexHull_triple_iff a b c z).1 hz
    set S := w 0 * Complex.normSq a + w 1 * Complex.normSq b + w 2 * Complex.normSq c
    refine ⟨z, rfl, max S 1, fun p hp ht => (mem_idealSimplex_infty_iff a b c p).2
      ⟨w, hw, hsum, hp.trans hz, ?_⟩⟩
    have h1 := Complex.normSq_nonneg p.z
    have h2 : 1 ≤ p.t := le_of_max_le_right ht
    have h3 : S ≤ p.t := le_of_max_le_left ht
    nlinarith

/-- The link at `∞` of the horoball of the points of height at least `h`, and of the whole of
hyperbolic space, is the plane. -/
theorem idealLink_horoball (h : ℝ) : idealLink {p | h ≤ p.t} ∞ = Set.range vertical := by
  ext L
  rw [mem_idealLink_infty_iff]
  exact ⟨fun ⟨b, hL, _⟩ => ⟨b, hL.symm⟩, fun ⟨b, hL⟩ => ⟨b, hL.symm, h, fun _ _ ht => ht⟩⟩

/-- The link of hyperbolic space at `∞` has no half-circles. -/
theorem eq_vertical_of_mem : ∀ L ∈ idealLink Set.univ ∞, ∃ b, L = {p | p.z = b} := fun _ hL =>
  let ⟨b, h, _⟩ := mem_idealLink_infty_iff.1 hL
  ⟨b, h⟩

/-- The ray needs to lie in the region from some point on only. -/
theorem mem_idealLink_horoball : {p | p.z = 0} ∈ idealLink {p | 2 ≤ p.t} ∞ :=
  mem_idealLink_infty_iff.2 ⟨0, rfl, 2, fun _ _ ht => ht⟩

/-- The axis of a vertical cylinder is in the link of the cylinder at `∞`. -/
theorem mem_idealLink_cylinder : {p | p.z = 0} ∈ idealLink {p | ‖p.z‖ ≤ 1} ∞ :=
  mem_idealLink_infty_iff.2 ⟨0, rfl, 0, fun p hp _ => by simp [hp]⟩

/-- A region that stays away from `v` has the empty link at `v`. -/
theorem idealLink_eq_empty {P : Set UpperHalfSpace} {v : OnePoint ℂ}
    (h : ∀ᶠ p in idealNhds v, p ∉ P) : idealLink P v = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun L ⟨_, hL, hP⟩ => hL ?_
  filter_upwards [h, hP] with p h1 h2 h3 using h1 (h2 h3)

/-- An isometry carries the neighbourhoods of a point at infinity to those of its image. -/
theorem map_smul_idealNhds (g : SL(2, ℂ)) (v : OnePoint ℂ) :
    map (g • ·) (idealNhds v) = idealNhds (Matrix.SpecialLinearGroup.toGL g • v) := by
  refine le_antisymm (tendsto_smul_idealNhds g v) ?_
  have h := tendsto_smul_idealNhds g⁻¹ (Matrix.SpecialLinearGroup.toGL g • v)
  rw [map_inv, inv_smul_smul] at h
  have h1 := map_mono (m := (g • · : UpperHalfSpace → UpperHalfSpace)) h
  rw [map_map] at h1
  simpa [Function.comp_def] using h1

/-- An isometry carries geodesic lines to geodesic lines. -/
theorem isGeodesicLine_smul (g : SL(2, ℂ)) {L : Set UpperHalfSpace} (hL : IsGeodesicLine L) :
    IsGeodesicLine (g • L) := by
  obtain ⟨h, rfl⟩ := (Geodesic.verticalLine_or_halfCircle_iff L).1 hL
  exact (Geodesic.verticalLine_or_halfCircle_iff _).2 ⟨g * h, Geodesic.image_smul_image_smul g h _⟩

/-- An isometry of hyperbolic space carries the link of a region at `v` to the link of its image at
the image of `v`. -/
theorem smul_mem_idealLink_iff (g : SL(2, ℂ)) (P L : Set UpperHalfSpace) (v : OnePoint ℂ) :
    g • L ∈ idealLink (g • P) (Matrix.SpecialLinearGroup.toGL g • v) ↔ L ∈ idealLink P v := by
  have h : IsGeodesicLine (g • L) ↔ IsGeodesicLine L :=
    ⟨fun h => by simpa using isGeodesicLine_smul g⁻¹ h, isGeodesicLine_smul g⟩
  simp only [idealLink, Set.mem_ofPred_eq, h, ← map_smul_idealNhds, frequently_map, eventually_map,
    Set.smul_mem_smul_set_iff]

/-- The isometries that fix `∞` act on the link at `∞` by similarities of the plane. -/
theorem smul_vertical (g : SL(2, ℂ)) (hg : g 1 0 = 0) (b : ℂ) :
    g • vertical b = vertical ((g 0 0 * b + g 0 1) / g 1 1) := by
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
  ext p
  have h := Geodesic.smul_z_of_lower_left_eq_zero g hg (g⁻¹ • p)
  rw [smul_inv_smul] at h
  rw [Set.mem_smul_set_iff_inv_smul_mem, vertical, vertical, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    h, div_left_inj' (right_ne_zero_of_mul_eq_one hdet), add_left_inj,
    mul_right_inj' (left_ne_zero_of_mul_eq_one hdet)]

/-- The link of an ideal vertex of a single polyhedron, none of whose faces are glued, is the set of
the rays in the polyhedron. -/
theorem exists_equiv_gluedLink (P : Set UpperHalfSpace) (v : OnePoint ℂ) :
    ∃ f : idealLink P v ≃ gluedLink (fun _ : Unit => P) (fun _ _ => ∅) (Quot.mk _ ((), v)),
      ∀ L, (f L).1 = Quot.mk _ ⟨(((), v), L.1), L.2⟩ := by
  have h1 (r s : rays fun _ : Unit => P)
      (h : (Quot.mk _ r : Quot (IsGlued (fun _ : Unit => P) fun _ _ => ∅)) = Quot.mk _ s) :
      r = s := by
    have := congrArg (Quot.lift id fun a b ⟨_, h, _⟩ => h.elim) h
    exact this
  refine ⟨.ofBijective (fun L => ⟨Quot.mk _ ⟨(((), v), L.1), L.2⟩, rfl⟩) ⟨fun L M h => ?_, ?_⟩,
    fun _ => rfl⟩
  · exact Subtype.ext (congrArg (fun r => r.1.2) (h1 _ _ (congrArg Subtype.val h)))
  · rintro ⟨⟨⟨⟨⟨⟩, w⟩, L⟩, hL⟩, h⟩
    have h2 : w = v := congrArg (Quot.lift (fun a : Unit × OnePoint ℂ => a.2)
      fun a b ⟨r, s, ⟨_, h, _⟩, _⟩ => h.elim) h
    subst h2
    exact ⟨⟨L, hL⟩, rfl⟩

/-- Numbers of the unit interval with the same class in the circle are equal or are its ends. -/
theorem eq_or_of_coe_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h : (x : UnitAddCircle) = y) : x = y ∨ y = x + 1 ∨ x = y + 1 := by
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) |>.1
    ((AddCircle.coe_sub _ _ _).trans (sub_eq_zero.2 h))
  rw [zsmul_one] at hn
  have h1 : -2 < n := by exact_mod_cast (by linarith [hx.1, hy.2] : (-2 : ℝ) < n)
  have h2 : n < 2 := by exact_mod_cast (by linarith [hx.2, hy.1] : (n : ℝ) < 2)
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · exact Or.inr (Or.inl (by push_cast at hn; linarith))
  · exact Or.inl (by push_cast at hn; linarith)
  · exact Or.inr (Or.inr (by push_cast at hn; linarith))

/-- A translation of the plane carries the neighbourhoods of a point at infinity to those of `∞`
only if the point is `∞`. -/
theorem map_translation {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a : ℂ}
    (hg : ∀ p, (g p).z = p.z + a ∧ (g p).t = p.t) : map g (idealNhds ∞) = idealNhds ∞ := by
  have h : ∀ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a : ℂ),
      (∀ p, (g p).z = p.z + a ∧ (g p).t = p.t) → Tendsto g (idealNhds ∞) (idealNhds ∞) :=
    fun g a hg => by
      rw [tendsto_idealNhds_infty_iff]
      have h1 := (Homeomorph.addRight ((a, 0) : ℂ × ℝ)).isClosedEmbedding.tendsto_cocompact.comp
        (tendsto_idealNhds_infty_iff.1 tendsto_id)
      refine h1.congr fun p => ?_
      simp [hg]
  refine le_antisymm (h g a hg) ?_
  have h1 := map_mono (m := g) (h g.symm (-a) fun p => by
    have := hg (g.symm p)
    rw [g.apply_symm_apply] at this
    exact ⟨by rw [this.1]; ring, this.2.symm⟩)
  rw [map_map] at h1
  simpa [Function.comp_def] using h1

/-- Only the point `∞` has its neighbourhoods. -/
theorem eq_infty_of_idealNhds_eq {v : OnePoint ℂ} (h : idealNhds v = idealNhds ∞) : v = ∞ := by
  have := (tendsto_mk 0).neBot
  exact eq_of_tendsto_idealNhds (h := id) (by rw [h]; exact tendsto_id) tendsto_id

/-- The column over the unit square, two of whose pairs of opposite sides are glued by the
translations by `1` and `i`: the link of its ideal vertex `∞` is a torus. The vertical half-line
over `x + y i` is the point `(x, y)` of the torus. -/
theorem exists_equiv_torus {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ p, (g p).z = p.z + 1 ∧ (g p).t = p.t)
    (hh : ∀ p, (h p).z = p.z + Complex.I ∧ (h p).t = p.t) :
    ∃ f : gluedLink (fun _ : Unit => {p | p.z.re ∈ Set.Icc 0 1 ∧ p.z.im ∈ Set.Icc 0 1})
        (fun _ _ => {g, h}) (Quot.mk _ ((), ∞)) ≃ UnitAddCircle × UnitAddCircle,
      ∀ ρ r b, ρ.1 = Quot.mk _ r → r.1.2 = {p | p.z = b} → f ρ = (↑b.re, ↑b.im) := by
  set P : Unit → Set UpperHalfSpace :=
    fun _ => {p | p.z.re ∈ Set.Icc 0 1 ∧ p.z.im ∈ Set.Icc 0 1}
  set φ : Unit → Unit → Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun _ _ => {g, h}
  have hv : ∀ {b c : ℂ}, vertical b = vertical c → b = c := fun {b c} e => by
    have h1 : UpperHalfSpace.mk b 1 one_pos ∈ vertical b := rfl
    rwa [e] at h1
  have him : ∀ {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a : ℂ},
      (∀ p, (k p).z = p.z + a ∧ (k p).t = p.t) → ∀ b, k '' vertical b = vertical (b + a) :=
    fun {k a} hk b => by
      ext p
      have h1 := (hk (k.symm p)).1
      rw [k.apply_symm_apply] at h1
      refine (Set.ext_iff.1 (k.toEquiv.image_eq_preimage_symm (vertical b)) p).trans ?_
      change (k.symm p).z = b ↔ p.z = b + a
      rw [h1, add_left_inj]
  have hgh : ∀ k ∈ ({g, h} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), ∃ a : ℂ,
      (∀ p, (k p).z = p.z + a ∧ (k p).t = p.t) ∧ ∀ b : ℂ,
        (((b + a).re : UnitAddCircle), ((b + a).im : UnitAddCircle)) = (↑b.re, ↑b.im) := by
    rintro k (rfl | rfl)
    · exact ⟨1, hg, fun b => by simp⟩
    · exact ⟨Complex.I, hh, fun b => by simp⟩
  -- the foot of a ray
  have hfoot : ∀ r : rays P, r.1.1.2 = ∞ → ∃ b : ℂ, b.re ∈ Set.Icc (0 : ℝ) 1 ∧
      b.im ∈ Set.Icc (0 : ℝ) 1 ∧ r.1.2 = vertical b := by
    rintro ⟨⟨⟨u, w⟩, L⟩, hL⟩ (rfl : w = ∞)
    obtain ⟨b, rfl, T, hT⟩ := mem_idealLink_infty_iff.1 hL
    have h1 := hT (.mk b (max T 1) (lt_max_of_lt_right one_pos)) rfl (le_max_left T 1)
    exact ⟨b, h1.1, h1.2, rfl⟩
  -- the vertex `∞` is not identified with others
  have hend : ∀ r s : rays P, IsGlued P φ r s → (r.1.1.2 = ∞ ↔ s.1.1.2 = ∞) := by
    rintro r s ⟨k, hk, -, h1⟩
    obtain ⟨a, ha, -⟩ := hgh k hk
    have h0 := map_translation ha
    constructor
    · intro e
      rw [e, h0] at h1
      exact eq_infty_of_idealNhds_eq h1.symm
    · intro e
      rw [e, ← h0] at h1
      exact eq_infty_of_idealNhds_eq (map_injective k.injective h1)
  classical
  let F : rays P → UnitAddCircle × UnitAddCircle := fun r =>
    if h : r.1.1.2 = ∞ then (↑(hfoot r h).choose.re, ↑(hfoot r h).choose.im) else 0
  have hF : ∀ r b, r.1.1.2 = ∞ → r.1.2 = vertical b → F r = (↑b.re, ↑b.im) := fun r b h h1 => by
    have h2 := hv (h1.symm.trans (hfoot r h).choose_spec.2.2)
    simp only [F, dif_pos h, ← h2]
  have hF' : ∀ r s, IsGlued P φ r s → F r = F s := fun r s hrs => by
    by_cases h1 : r.1.1.2 = ∞
    · have h2 := (hend r s hrs).1 h1
      obtain ⟨k, hk, h3, -⟩ := hrs
      obtain ⟨a, ha, ha'⟩ := hgh k hk
      obtain ⟨b, -, -, hb⟩ := hfoot r h1
      rw [hb, him ha] at h3
      rw [hF r b h1 hb, hF s _ h2 h3.symm, ha']
    · simp only [F, dif_neg h1, dif_neg (mt (hend r s hrs).2 h1)]
  have hray : ∀ ρ : gluedLink P φ (Quot.mk _ ((), ∞)), ∀ r, ρ.1 = Quot.mk _ r → r.1.1.2 = ∞ := by
    rintro ⟨_, h⟩ r rfl
    have h1 : (r.1.1.2 = ∞) = (∞ = (∞ : OnePoint ℂ)) := congrArg
      (Quot.lift (fun a : Unit × OnePoint ℂ => a.2 = ∞) fun a b ⟨r, s, h, h1, h2⟩ => by
        rw [← h1, ← h2]
        exact propext (hend r s h)) h
    exact h1.mpr rfl
  let ray : ∀ b : ℂ, b.re ∈ Set.Icc (0 : ℝ) 1 ∧ b.im ∈ Set.Icc (0 : ℝ) 1 → rays P := fun b hb =>
    ⟨(((), ∞), vertical b), mem_idealLink_infty_iff.2 ⟨b, rfl, 0, fun p hp _ => by
      rw [← hp] at hb
      exact hb⟩⟩
  have hglue : ∀ k ∈ ({g, h} : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)), ∀ a : ℂ,
      (∀ p, (k p).z = p.z + a ∧ (k p).t = p.t) → ∀ b c hb hc, c = b + a →
        Quot.mk (IsGlued P φ) (ray b hb) = Quot.mk _ (ray c hc) := fun k hk a ha b c hb hc e =>
    Quot.sound ⟨k, hk, (him ha b).trans (congrArg vertical e.symm), map_translation ha⟩
  refine ⟨.ofBijective (fun ρ => Quot.lift F hF' ρ.1) ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨r⟩, hr⟩ ⟨⟨s⟩, hs⟩ hrs
    have hr1 := hray ⟨_, hr⟩ r rfl
    have hs1 := hray ⟨_, hs⟩ s rfl
    obtain ⟨b, hb1, hb2, hb⟩ := hfoot r hr1
    obtain ⟨c, hc1, hc2, hc⟩ := hfoot s hs1
    have h1 : (((b.re : UnitAddCircle), (b.im : UnitAddCircle)) : UnitAddCircle × UnitAddCircle) =
        (↑c.re, ↑c.im) := (hF r b hr1 hb).symm.trans (Eq.trans hrs (hF s c hs1 hc))
    have h2 : r = ray b ⟨hb1, hb2⟩ := Subtype.ext (Prod.ext (Prod.ext rfl hr1) hb)
    have h3 : s = ray c ⟨hc1, hc2⟩ := Subtype.ext (Prod.ext (Prod.ext rfl hs1) hc)
    apply Subtype.ext
    change Quot.mk _ r = Quot.mk _ s
    rw [h2, h3]
    let d : ℂ := ⟨c.re, b.im⟩
    have hd : d.re ∈ Set.Icc (0 : ℝ) 1 ∧ d.im ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1, hb2⟩
    trans Quot.mk _ (ray d hd)
    · obtain h4 | h4 | h4 := eq_or_of_coe_eq hb1 hc1 (congrArg Prod.fst h1)
      · simp only [d, ← h4]
      · exact hglue g (Or.inl rfl) 1 hg b d ⟨hb1, hb2⟩ hd (Complex.ext h4 (add_zero _).symm)
      · exact (hglue g (Or.inl rfl) 1 hg d b hd ⟨hb1, hb2⟩ (Complex.ext h4 (add_zero _).symm)).symm
    · obtain h4 | h4 | h4 := eq_or_of_coe_eq hb2 hc2 (congrArg Prod.snd h1)
      · simp only [d, h4]
      · exact hglue h (Or.inr rfl) _ hh d c hd ⟨hc1, hc2⟩ (Complex.ext (add_zero _).symm h4)
      · exact (hglue h (Or.inr rfl) _ hh c d ⟨hc1, hc2⟩ hd (Complex.ext (add_zero _).symm h4)).symm
  · rintro ⟨⟨x⟩, ⟨y⟩⟩
    have h1 (x : ℝ) : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have h2 (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = x := by
      rw [← Int.self_sub_floor, AddCircle.coe_sub, sub_eq_self]
      exact AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) |>.2 ⟨⌊x⌋, zsmul_one _⟩
    exact ⟨⟨Quot.mk _ (ray ⟨Int.fract x, Int.fract y⟩ ⟨h1 x, h1 y⟩), rfl⟩,
      (hF _ _ rfl rfl).trans (Prod.ext (h2 x) (h2 y))⟩
  · intro ρ r b h1 h2
    change Quot.lift F hF' ρ.1 = _
    rw [h1]
    exact hF r b (hray ρ r h1) h2

end Published2.Hyperbolic.IdealLinkSanity
