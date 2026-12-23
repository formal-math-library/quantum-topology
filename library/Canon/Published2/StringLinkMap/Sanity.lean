/-
Tests for string link maps and their link homotopy.
-/
import Canon.Published2.StringLinkMap
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.Links2.StringLinkMap.Homotopy
import Canon.Models.LinkingNumber.DiscStringLink

/-!
# Tests for string link maps

* Every string link over points of the open disc is a string link map, and two string links are
  link-homotopic as such exactly when they are link-homotopic as string link maps.
* A strand may meet itself; over two equal points there is no string link map.
* The mirror image of the mirror image is the string link map itself, and the mirror image of a
  geometric braid is the braid of the reversed loop.
* The string link maps whose strands rise at unit speed are those of loops of configurations, and
  homotopic loops give link-homotopic ones.
* Over one point all string link maps are link-homotopic; over two points there is one that is not
  link-homotopic to the vertical strands.
-/

namespace Published2.StringLinkMap.Sanity

open Set unitInterval
open DiscStringLink (cylinder centres openDisc)

variable {n m : ℕ} {p : Fin n → ℂ}

/-! ### The points -/

/-- Property. The points of a string link map are distinct. -/
theorem injective_points (γ : StringLinkMap p) : Function.Injective p := by
  intro i j h
  by_contra hij
  refine γ.strand_ne hij 0 0 ?_
  rw [(γ.strand i).source, (γ.strand j).source, h]

/-- Property. The points of a string link map lie in the closed unit disc. -/
theorem norm_point_le (γ : StringLinkMap p) (i : Fin n) : ‖p i‖ ≤ 1 := by
  simpa using γ.norm_le i 0

/-- Non-example. Over a point taken twice there is no string link map. -/
theorem isEmpty_of_eq : IsEmpty (StringLinkMap fun _ : Fin 2 => (0 : ℂ)) :=
  ⟨fun γ => zero_ne_one (injective_points γ (a₁ := 0) (a₂ := 1) rfl)⟩

/-- Non-example. Over a point off the closed unit disc there is no string link map. -/
theorem isEmpty_of_one_lt : IsEmpty (StringLinkMap fun _ : Fin 1 => (2 : ℂ)) :=
  ⟨fun γ => absurd (norm_point_le γ 0) (by norm_num)⟩

/-- Property. Two string link maps with the same strands are equal. -/
theorem ext {γ δ : StringLinkMap p} (h : ∀ i t, γ.strand i t = δ.strand i t) : γ = δ := by
  have h' : γ.strand = δ.strand := funext fun i => Path.ext (funext (h i))
  cases γ
  cases δ
  cases h'
  rfl

/-! ### Examples -/

/-- Example. A string link over points of the open disc, as a string link map. -/
noncomputable def ofStringLink {p : Fin n ↪ openDisc} (γ : DiscStringLink p) : StringLinkMap (centres p) where
  strand i :=
    { toFun := fun t => γ.curve i t
      continuous_toFun := (γ.continuous_curve i).comp continuous_subtype_val
      source' := γ.curve_zero i
      target' := γ.curve_one i }
  norm_le i t := mem_closedBall_zero_iff.1 (γ.curve_mem_cylinder i t.2).1
  height_mem i t h0 h1 :=
    γ.height_mem_Ioo i (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1)
  disjoint i j hij := disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact γ.curve_ne hij s t ht.symm

/-- Example. A strand may meet itself: the vertical line through the origin can be run with a
stretch downwards. -/
theorem exists_not_injective :
    ∃ γ : StringLinkMap fun _ : Fin 1 => (0 : ℂ), ¬ Function.Injective (γ.strand 0) := by
  let h (t : ℝ) : ℝ := 1 / 2 + 16 / 3 * ((t - 1 / 4) * (t - 1 / 2) * (t - 3 / 4))
  refine ⟨⟨fun _ => ⟨⟨fun t => (0, h t), by fun_prop⟩, by norm_num [h], by norm_num [h]⟩,
    fun _ _ => by simp, fun _ t h0 h1 => ?_,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, fun hi => ?_⟩
  · have h0' : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
    have h1' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
    change 0 < h t ∧ h t < 1
    have e0 : h t = t * (16 / 3 * (t - 3 / 4) ^ 2 + 2 / 3) := by simp only [h]; ring
    have e1 : 1 - h t = (1 - t) * (16 / 3 * (t - 1 / 4) ^ 2 + 2 / 3) := by simp only [h]; ring
    refine ⟨?_, sub_pos.1 ?_⟩
    · rw [e0]
      positivity
    · rw [e1]
      have := sub_pos.2 h1'
      positivity
  · have := @hi ⟨1 / 4, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩
      (Prod.ext rfl (by norm_num [h]))
    have := congrArg Subtype.val this
    norm_num at this

/-! ### Mirror images -/

/-- Property. The mirror image of the mirror image is the string link map itself. -/
theorem reflect_reflect (γ : StringLinkMap p) : γ.reflect.reflect = γ :=
  ext fun i t => by simp [reflect]

/-- Property. The strands of the mirror image are the images of the strands under the reflection of
the cylinder in its middle level. -/
theorem range_reflect (γ : StringLinkMap p) (i : Fin n) :
    range (γ.reflect.strand i) = (fun x : ℂ × ℝ => (x.1, 1 - x.2)) '' range (γ.strand i) := by
  rw [← range_comp]
  exact symm_bijective.surjective.range_comp fun t => ((γ.strand i t).1, 1 - (γ.strand i t).2)

/-! ### Some of the strands -/

/-- Property. All strands together are the string link map itself. -/
theorem restrict_refl (γ : StringLinkMap p) : γ.restrict (.refl _) = γ := rfl

/-- Property. Strands of some of the strands are strands of the string link map. -/
theorem restrict_restrict {l : ℕ} (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m) (γ : StringLinkMap p) :
    (γ.restrict f).restrict g = γ.restrict (g.trans f) := rfl

/-! ### The complement -/

/-- Property. At the bottom of the cylinder all points of the disc but the given ones belong to the
complement. -/
theorem mem_complement_zero_iff (γ : StringLinkMap p) {z : ℂ} :
    (z, (0 : ℝ)) ∈ γ.complement ↔ ‖z‖ ≤ 1 ∧ ∀ i, z ≠ p i := by
  have h : (z, (0 : ℝ)) ∈ cylinder ↔ ‖z‖ ≤ 1 := by
    simp [cylinder]
  rw [complement, mem_sdiff, h, mem_iUnion, not_exists]
  refine and_congr_right fun _ => forall_congr' fun i => not_congr ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    have h0 : t = 0 := by
      by_contra h0
      by_cases h1 : t = 1
      · rw [h1, (γ.strand i).target] at ht
        exact one_ne_zero (congrArg Prod.snd ht)
      · have := (γ.height_mem i t h0 h1).1
        rw [ht] at this
        exact lt_irrefl _ this
    rw [h0, (γ.strand i).source] at ht
    exact (congrArg Prod.fst ht).symm
  · rintro rfl
    exact ⟨0, (γ.strand i).source⟩

/-- Property. A strand runs in the complement of the other strands. -/
theorem strand_mem_complement {p : Fin (n + 1) → ℂ} (γ : StringLinkMap p) (k : Fin (n + 1))
    (t : I) : γ.strand k t ∈ (γ.restrict k.succAboveEmb).complement := by
  refine ⟨γ.strand_mem_cylinder k t, fun h => ?_⟩
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
  exact γ.strand_ne (Fin.succAbove_ne k j) s t hs

/-- Property. The complement is open in the cylinder. -/
theorem exists_isOpen_complement (γ : StringLinkMap p) :
    ∃ U : Set (ℂ × ℝ), IsOpen U ∧ γ.complement = cylinder ∩ U :=
  ⟨_, (isCompact_iUnion fun i => isCompact_range (γ.strand i).continuous).isClosed.isOpen_compl,
    rfl⟩

/-- Comparison. The complement is that of the strands as curves, `DiscStringLink.complement`. -/
theorem complement_eq (γ : StringLinkMap p) :
    γ.complement = DiscStringLink.complement fun i => (γ.strand i).extend := by
  have h (i) : (γ.strand i).extend '' Icc 0 1 = range (γ.strand i) :=
    (γ.strand i).image_extend_of_subset subset_rfl
  rw [complement, DiscStringLink.complement, iUnion_congr h]
  rfl

/-! ### Geometric braids -/

section Loop

variable {x : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)} {l l' : Path x x}

/-- Value. If the points do not move, the strands are the vertical lines over them. -/
theorem ofLoop_refl (i : Fin n) (t : I) : (ofLoop (.refl x)).strand i t = ((x.1 i : ℂ), (t : ℝ)) :=
  rfl

/-- Property. The mirror image of a geometric braid is the braid of the reversed motion. -/
theorem reflect_ofLoop : (ofLoop l).reflect = ofLoop l.symm :=
  ext fun i t => Prod.ext rfl (by simp [reflect, ofLoop])

/-- Property. The braid of two motions one after the other has the first one in its lower half: at
half the height its strands are where those of the first braid are. -/
theorem ofLoop_trans_apply (i : Fin n) {s t : I} (h : (s : ℝ) = t / 2) :
    ((ofLoop (l.trans l')).strand i s).1 = ((ofLoop l).strand i t).1 := by
  have hs : (s : ℝ) ≤ 1 / 2 := by linarith [t.2.2]
  have ht : (l.trans l') s = l t := by
    rw [Path.trans_apply, dif_pos hs]
    exact congrArg l (Subtype.ext (by linarith))
  exact congrArg (fun y : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1) =>
    (y.1 i : ℂ)) ht

/-- Property. The string link maps whose strands rise at unit speed are the geometric braids, each
of one loop. -/
theorem existsUnique_ofLoop_eq (γ : StringLinkMap fun i => (x.1 i : ℂ))
    (h : ∀ i t, (γ.strand i t).2 = t) : ∃! l : Path x x, ofLoop l = γ := by
  have hi (t : I) : Function.Injective fun i =>
      (⟨(γ.strand i t).1, mem_closedBall_zero_iff.2 (γ.norm_le i t)⟩ :
        Metric.closedBall (0 : ℂ) 1) := fun i j hij => by
    by_contra hne
    exact γ.strand_ne hne t t (Prod.ext (congrArg Subtype.val hij) ((h i t).trans (h j t).symm))
  let l : Path x x :=
    { toFun := fun t => ⟨_, hi t⟩
      continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun i =>
        (continuous_fst.comp (γ.strand i).continuous).subtype_mk _
      source' := Subtype.ext <| funext fun i => Subtype.ext <| by simp
      target' := Subtype.ext <| funext fun i => Subtype.ext <| by simp }
  refine ⟨l, ext fun i t => Prod.ext rfl (h i t).symm, fun l' hl' => Path.ext (funext fun t => ?_)⟩
  refine Subtype.ext (funext fun i => Subtype.ext ?_)
  have := congrArg (fun δ : StringLinkMap _ => (δ.strand i t).1) hl'
  exact this

end Loop

/-! ### Link homotopy -/

/-- Comparison. A link homotopy consists of homotopies of paths, in the sense of Mathlib, that stay
in the cylinder and keep different strands disjoint at every time. -/
theorem linkHomotopy_iff {γ δ : StringLinkMap p} :
    linkHomotopy p γ δ ↔ ∃ H : ∀ i, (γ.strand i).Homotopy (δ.strand i),
      (∀ i w, H i w ∈ cylinder) ∧ ∀ t i j, i ≠ j → ∀ s s', H i (t, s) ≠ H j (t, s') :=
  DiscStringLink.linkHomotopic_extend_iff

/-- Comparison. Two string links over points of the open disc are link-homotopic as string link maps
exactly when their classes in the monoid of Habegger and Lin are equal. -/
theorem linkHomotopy_ofStringLink_iff {p : Fin n ↪ openDisc} {γ δ : DiscStringLink p} :
    linkHomotopy _ (ofStringLink γ) (ofStringLink δ) ↔
      DiscStringLink.HomotopyClass.mk γ = .mk δ :=
  (DiscStringLink.linkHomotopic_congr (fun _ _ hs => Path.extend_apply _ hs)
    fun _ _ hs => Path.extend_apply _ hs).trans DiscStringLink.HomotopyClass.mk_eq_mk_iff.symm

/-- Value. Over one point all string link maps are link-homotopic. -/
theorem linkHomotopy_of_one {p : Fin 1 → ℂ} (γ δ : StringLinkMap p) : linkHomotopy p γ δ := by
  have hc : Convex ℝ cylinder := (convex_closedBall 0 1).prod (convex_Icc 0 1)
  refine linkHomotopy_iff.2 ⟨fun i =>
    { toFun := fun w => (1 - (w.1 : ℝ)) • γ.strand i w.2 + (w.1 : ℝ) • δ.strand i w.2
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := ?_ }, fun i w => ?_, fun t i j hij => (hij (Subsingleton.elim i j)).elim⟩
  · rintro t _ (rfl | rfl)
    · change (1 - (t : ℝ)) • γ.strand i 0 + (t : ℝ) • δ.strand i 0 = γ.strand i 0
      rw [(γ.strand i).source, (δ.strand i).source, ← add_smul, sub_add_cancel, one_smul]
    · change (1 - (t : ℝ)) • γ.strand i 1 + (t : ℝ) • δ.strand i 1 = γ.strand i 1
      rw [(γ.strand i).target, (δ.strand i).target, ← add_smul, sub_add_cancel, one_smul]
  · exact hc (γ.strand_mem_cylinder i _) (δ.strand_mem_cylinder i _)
      (sub_nonneg.2 w.1.2.2) w.1.2.1 (by ring)

/-- Property. Homotopic loops of configurations have link-homotopic braids. -/
theorem linkHomotopy_ofLoop
    {x : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)} {l l' : Path x x}
    (h : l.Homotopic l') : linkHomotopy _ (ofLoop l) (ofLoop l') := by
  obtain ⟨F⟩ := h
  refine linkHomotopy_iff.2 ⟨fun i =>
    { toFun := fun w => (((F w).1 i : ℂ), (w.2 : ℝ))
      continuous_toFun := (continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_induced_dom.comp F.continuous))).prodMk
          (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun t => by
        rw [F.apply_zero]
        rfl
      map_one_left := fun t => by
        rw [F.apply_one]
        rfl
      prop' := ?_ }, fun i w => ⟨((F w).1 i).2, w.2.2⟩, fun t i j hij s s' h => ?_⟩
  · rintro t _ (rfl | rfl)
    · change (((F (t, 0)).1 i : ℂ), ((0 : I) : ℝ)) = (ofLoop l).strand i 0
      rw [F.source, (ofLoop l).strand i |>.source]
      rfl
    · change (((F (t, 1)).1 i : ℂ), ((1 : I) : ℝ)) = (ofLoop l).strand i 1
      rw [F.target, (ofLoop l).strand i |>.target]
      rfl
  · obtain rfl : s = s' := Subtype.ext (congrArg Prod.snd h)
    exact hij ((F (t, s)).2 (Subtype.ext (congrArg Prod.fst h)))

/-- Property. The mirror images of link-homotopic string link maps are link-homotopic. -/
theorem linkHomotopy_reflect {γ δ : StringLinkMap p} (h : linkHomotopy p γ δ) :
    linkHomotopy p γ.reflect δ.reflect := by
  obtain ⟨H, hm, hd⟩ := linkHomotopy_iff.1 h
  refine linkHomotopy_iff.2 ⟨fun i =>
    { toFun := fun w => ((H i (w.1, σ w.2)).1, 1 - (H i (w.1, σ w.2)).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by
        rw [(H i).apply_zero]
        rfl
      map_one_left := fun t => by
        rw [(H i).apply_one]
        rfl
      prop' := ?_ }, fun i w => ?_, fun t i j hij s s' h => ?_⟩
  · rintro t _ (rfl | rfl)
    · change ((H i (t, σ 0)).1, 1 - (H i (t, σ 0)).2) = γ.reflect.strand i 0
      rw [symm_zero, (H i).target, (γ.reflect.strand i).source, sub_self]
    · change ((H i (t, σ 1)).1, 1 - (H i (t, σ 1)).2) = γ.reflect.strand i 1
      rw [symm_one, (H i).source, (γ.reflect.strand i).target, sub_zero]
  · exact ⟨(hm i _).1, sub_nonneg.2 (hm i _).2.2, sub_le_self 1 (hm i _).2.1⟩
  · have h' : (H i (t, σ s)).1 = (H j (t, σ s')).1 ∧
        1 - (H i (t, σ s)).2 = 1 - (H j (t, σ s')).2 := Prod.ext_iff.1 h
    exact hd t i j hij _ _ (Prod.ext h'.1 (sub_right_injective h'.2))

/-- Property. Strands may be deleted from a link homotopy. -/
theorem linkHomotopy_restrict (f : Fin m ↪ Fin n) {γ δ : StringLinkMap p}
    (h : linkHomotopy p γ δ) : linkHomotopy _ (γ.restrict f) (δ.restrict f) := by
  obtain ⟨H, hm, hd⟩ := linkHomotopy_iff.1 h
  exact linkHomotopy_iff.2 ⟨fun i => H (f i), fun i => hm (f i), fun t i j hij =>
    hd t _ _ (f.injective.ne hij)⟩

/-- Non-example. A strand that runs once around another one cannot be straightened. -/
theorem exists_not_linkHomotopy :
    ∃ γ δ : StringLinkMap (centres DiscStringLink.twistPts), ¬ linkHomotopy _ γ δ :=
  ⟨ofStringLink DiscStringLink.twist, ofStringLink (.trivial _), fun h =>
    DiscStringLink.mk_twist_ne_one (linkHomotopy_ofStringLink_iff.1 h)⟩

end Published2.StringLinkMap.Sanity
