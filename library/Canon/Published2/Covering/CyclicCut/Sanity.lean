import Canon.Published2.Covering.CyclicCut
import Canon.Lemmas.Links2.Covering.CyclicCut
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Topology.Covering.InfiniteCyclicCover
import Canon.Topology.InfiniteCyclicCovering

/-!
# Tests for infinite cyclic covers by cutting and pasting

* The projection is a covering map onto the space, the powers of the shift act freely and their
  orbits are the fibres; so a path connected cover is an infinite cyclic covering.
* A path that crosses the hypersurface from below to above leads from each copy of the piece to
  the next one.
* The cover that a map to the circle induces, the fibre product with the line, is the cover for
  the cut along the preimage of a point; the shift raises the real coordinate by one.  For the
  circle itself the cover is the line.
* When the hypersurface has no lower side, the cover is a disjoint union of copies of the space.
-/

namespace Published2.Covering.CyclicCutSanity

open Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

section General

variable (c : CyclicCut X)

/-- The cover is a covering space of `X`. -/
theorem isCoveringMap_proj : IsCoveringMap c.proj :=
  c.isCoveringMap_proj

/-- The covering transformations `t ^ n`, where `t` is the shift, carry any two points over the
same point of `X` to each other, and none but the identity has a fixed point. -/
theorem proj_eq_proj_iff (d e : c.Cover) :
    c.proj d = c.proj e ↔ ∃! n : ℤ, (c.shift ^ n) d = e := by
  refine ⟨fun h => ?_, fun ⟨n, hn, _⟩ => c.proj_eq_proj_iff.2 ⟨n, hn⟩⟩
  obtain ⟨n, rfl⟩ := c.proj_eq_proj_iff.1 h
  refine ⟨n, rfl, fun m hm => ?_⟩
  have h : (c.shift ^ (m - n)) d = d := by
    rw [sub_eq_neg_add, zpow_add, Homeomorph.mul_apply, hm, ← Homeomorph.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  exact sub_eq_zero.1 (c.eq_zero_of_shift_zpow_eq h)

/-- A cover is an infinite cyclic covering, with the shift as the generator of its group of
covering transformations, exactly when it is path connected. -/
theorem isInfiniteCyclicCovering_iff :
    IsInfiniteCyclicCovering c.proj c.shift ↔ PathConnectedSpace c.Cover :=
  ⟨fun h => h.2.2.1, fun h => ⟨c.isCoveringMap_proj, c.proj_surjective, h,
    fun _ _ => c.proj_eq_proj_iff, fun _ _ => c.eq_zero_of_shift_zpow_eq⟩⟩

/-- A path that crosses the hypersurface inside its collar, from a point `x` below it to a point
`y` above it, lifts to a path from the copy `i` of `x` to the copy `i + 1` of `y`. -/
theorem exists_lift_of_crossing {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ c.collar)
    (hx : x ∈ c.below) (hy : y ∈ c.above) (hx' : x ∈ c.piece) (hy' : y ∈ c.piece) (i : ℤ) :
    ∃ Γ : Path (Quot.mk _ (Sum.inl (⟨x, hx'⟩, i)) : c.Cover)
      (Quot.mk _ (Sum.inl (⟨y, hy'⟩, i + 1))), ∀ t, c.proj (Γ t) = γ t :=
  ⟨{ toFun := fun t => Quot.mk _ (Sum.inr (⟨γ t, hγ t⟩, i + 1))
     continuous_toFun := continuous_quot_mk.comp <| continuous_inr.comp <|
       Continuous.prodMk (γ.continuous.subtype_mk hγ) continuous_const
     source' := (c.ofPiece_eq_ofCollar_iff.2 ⟨γ.source.symm, Or.inr ⟨hx, rfl⟩⟩).symm
     target' := (c.ofPiece_eq_ofCollar_iff.2 ⟨γ.target.symm, Or.inl ⟨hy, rfl⟩⟩).symm },
    fun _ => rfl⟩

/-- A path that crosses the hypersurface inside its collar from below to above, from `x` to `y`,
lifts to a path from each copy of `x` to the image of the same copy of `y` under the shift. -/
theorem exists_lift_to_shift {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ c.collar)
    (hx : x ∈ c.below) (hy : y ∈ c.above) (hx' : x ∈ c.piece) (hy' : y ∈ c.piece) (i : ℤ)
    (p q : c.Cover) (hp : p = Quot.mk _ (Sum.inl (⟨x, hx'⟩, i)))
    (hq : q = Quot.mk _ (Sum.inl (⟨y, hy'⟩, i))) :
    ∃ Γ : Path p (c.shift q), ∀ t, c.proj (Γ t) = γ t := by
  subst hp hq
  exact exists_lift_of_crossing c γ hγ hx hy hx' hy' i

/-- When the hypersurface has no lower side, nothing is glued to another copy: the cover is the
disjoint union of one copy of `X` for every integer. -/
theorem exists_homeomorph_of_below_eq_empty (h : c.below = ∅) :
    ∃ f : c.Cover ≃ₜ X × ℤ, (∀ e, (f e).1 = c.proj e) ∧ ∀ e, (f (c.shift e)).2 = (f e).2 + 1 := by
  have hc : Continuous c.label := by
    refine continuous_quot_lift _ (Continuous.sumElim (by fun_prop) ?_)
    simp only [h, mem_empty_iff_false, if_false]
    fun_prop
  have h1 : IsCoveringMap (Prod.fst : X × ℤ → X) := fun x =>
    (isEvenlyCovered_of_isOpenEmbedding isOpen_univ
      ((Homeomorph.Set.univ X).isOpenEmbedding.prodMap .id) (fun _ => rfl)
      (fun e _ => ⟨(⟨e.1, mem_univ _⟩, e.2), rfl⟩) (mem_univ x)).to_isEvenlyCovered_preimage
  have h2 : IsLocalHomeomorph (Prod.fst ∘ c.label) := by
    rw [show Prod.fst ∘ c.label = c.proj from funext c.label_fst]
    exact c.isCoveringMap_proj.isLocalHomeomorph
  exact ⟨(h2.of_comp h1.isLocalHomeomorph hc).toHomeomorphOfBijective
    ⟨c.label_injective, c.label_surjective⟩, c.label_fst,
    fun e => congrArg Prod.snd (c.label_shift e)⟩

end General

/-! ### The cut along the preimage of a point under a map to the circle -/

/-- Every point of the circle is the class of a number in `[0, 1)`. -/
theorem exists_rep (z : AddCircle (1 : ℝ)) : ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = z := by
  have h : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ z
  rwa [zero_add] at h

/-- The class of a number in `[0, 1)` lies in the image of a subset of `[0, 1)` exactly when the
number lies in the subset. -/
theorem coe_mem_image_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {I : Set ℝ} (hI : I ⊆ Ico (0 : ℝ) 1) :
    (t : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' I ↔ t ∈ I := by
  refine ⟨fun ⟨s, hs, h⟩ => ?_, mem_image_of_mem _⟩
  rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
    (by rw [zero_add]; exact hI hs) (by rwa [zero_add])).1 h]

/-- The cut of `X` along the preimage of `0` under a map to the circle `ℝ / ℤ`: the collar is the
complement of the preimage of `1 / 2`, and the upper side of the hypersurface in it consists of
the points with values in the open interval from `0` to `1 / 2`. -/
def ofMap (φ : C(X, AddCircle (1 : ℝ))) : CyclicCut X where
  piece := φ ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) '' {0})ᶜ
  collar := φ ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) '' {1 / 2})ᶜ
  above := φ ⁻¹' ((↑) '' Ioo (0 : ℝ) (1 / 2))
  below := φ ⁻¹' ((↑) '' Ioo (1 / 2 : ℝ) 1)
  isOpen_piece := by
    rw [image_singleton]
    exact isOpen_compl_singleton.preimage φ.continuous
  isOpen_collar := by
    rw [image_singleton]
    exact isOpen_compl_singleton.preimage φ.continuous
  isOpen_above := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage φ.continuous
  isOpen_below := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage φ.continuous
  piece_union_collar := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨t, ht, hx⟩ := exists_rep (φ x)
    rw [mem_union, mem_preimage, mem_preimage, ← hx, mem_compl_iff, mem_compl_iff,
      coe_mem_image_iff ht (by simp), coe_mem_image_iff ht (by norm_num)]
    by_contra! h
    exact absurd (h.1.symm.trans h.2) (by norm_num)
  piece_inter_collar := by
    ext x
    obtain ⟨t, ht, hx⟩ := exists_rep (φ x)
    rw [mem_inter_iff, mem_union, mem_preimage, mem_preimage, mem_preimage, mem_preimage, ← hx,
      mem_compl_iff, mem_compl_iff, coe_mem_image_iff ht (by simp),
      coe_mem_image_iff ht (by norm_num),
      coe_mem_image_iff ht fun s hs => ⟨hs.1.le, hs.2.trans (by norm_num)⟩,
      coe_mem_image_iff ht fun s hs => ⟨le_trans (by norm_num) hs.1.le, hs.2⟩]
    simp only [mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (h | h) <;> constructor <;> intro h' <;> subst h' <;> norm_num at h
  disjoint_above_below := by
    refine disjoint_left.2 fun x h h' => ?_
    obtain ⟨t, ht, hx⟩ := exists_rep (φ x)
    rw [mem_preimage, ← hx, coe_mem_image_iff ht fun s hs => ⟨hs.1.le, hs.2.trans (by norm_num)⟩]
      at h
    rw [mem_preimage, ← hx, coe_mem_image_iff ht fun s hs => ⟨le_trans (by norm_num) hs.1.le, hs.2⟩]
      at h'
    exact lt_asymm h.2 h'.1

/-- The real number in `[a, a + 1)` with the given class in the circle. -/
def height (a : ℝ) (z : AddCircle (1 : ℝ)) : ℝ := AddCircle.equivIco 1 a z

theorem coe_height (a : ℝ) (z : AddCircle (1 : ℝ)) : (height a z : AddCircle (1 : ℝ)) = z :=
  AddCircle.coe_equivIco

theorem height_coe {a t : ℝ} (ht : t ∈ Ico a (a + 1)) : height a t = t :=
  AddCircle.equivIco_coe_of_mem ht

theorem continuousAt_height {a : ℝ} {z : AddCircle (1 : ℝ)} (hz : z ≠ a) :
    ContinuousAt (height a) z :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 a hz)

/-- The class of a real number does not change when an integer is added. -/
theorem coe_add_int (t : ℝ) (n : ℤ) : ((t + n : ℝ) : AddCircle (1 : ℝ)) = t := by
  rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, zsmul_one n⟩, add_zero]

/-- The map from the cover given by the cut along the preimage of `0` to the fibre product: the
copy `i` of the piece has the heights between `i` and `i + 1`, and the copy `i` of the collar
those between `i - 1 / 2` and `i + 1 / 2`. -/
def toPullback (φ : C(X, AddCircle (1 : ℝ))) : (ofMap φ).Cover → φ.infiniteCyclicCover :=
  Quot.lift (Sum.elim
    (fun p => ⟨(p.1, height 0 (φ p.1) + p.2), by
      change φ p.1 = ((height 0 (φ p.1) + p.2 : ℝ) : AddCircle (1 : ℝ))
      rw [coe_add_int, coe_height]⟩)
    (fun p => ⟨(p.1, height (-1 / 2) (φ p.1) + p.2), by
      change φ p.1 = ((height (-1 / 2) (φ p.1) + p.2 : ℝ) : AddCircle (1 : ℝ))
      rw [coe_add_int, coe_height]⟩)) fun _ _ h => by
    obtain ⟨⟨x, _⟩, ⟨_, _⟩, i, rfl, rfl, ⟨⟨t, ht, h⟩, rfl⟩ | ⟨⟨t, ht, h⟩, rfl⟩⟩ := h
    · refine Subtype.ext (Prod.ext rfl ?_)
      change height 0 (φ x) + i = height (-1 / 2) (φ x) + i
      change (t : AddCircle (1 : ℝ)) = φ x at h
      rw [← h, height_coe ⟨ht.1.le, by linarith [ht.2]⟩,
        height_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    · refine Subtype.ext (Prod.ext rfl ?_)
      change height 0 (φ x) + i = height (-1 / 2) (φ x) + (i + 1 : ℤ)
      change (t : AddCircle (1 : ℝ)) = φ x at h
      have h' : ((t - 1 : ℝ) : AddCircle (1 : ℝ)) = φ x := by
        rw [← h]
        simp [AddCircle.coe_period]
      rw [← h, height_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩, h, ← h',
        height_coe ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      push_cast
      ring

theorem toPullback_fst (φ : C(X, AddCircle (1 : ℝ))) (e : (ofMap φ).Cover) :
    (toPullback φ e : X × ℝ).1 = (ofMap φ).proj e := by
  rcases e with ⟨p | p⟩ <;> rfl

theorem toPullback_shift (φ : C(X, AddCircle (1 : ℝ))) (e : (ofMap φ).Cover) :
    toPullback φ ((ofMap φ).shift e) =
      (ContinuousMap.infiniteCyclicCover.downShift φ).symm (toPullback φ e) := by
  rcases e with ⟨⟨x, i⟩ | ⟨x, i⟩⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change height 0 (φ x) + (i + 1 : ℤ) = height 0 (φ x) + i + 1
    push_cast
    ring
  · refine Subtype.ext (Prod.ext rfl ?_)
    change height (-1 / 2) (φ x) + (i + 1 : ℤ) = height (-1 / 2) (φ x) + i + 1
    push_cast
    ring

theorem toPullback_snd (φ : C(X, AddCircle (1 : ℝ))) (e : (ofMap φ).Cover) :
    (toPullback φ e : X × ℝ).2 =
      height 0 (φ ((ofMap φ).proj e)) + ((ofMap φ).label e).2 := by
  rcases (ofMap φ).exists_rep e with ⟨p, rfl⟩ | ⟨x, i, hx, rfl⟩
  · rfl
  · obtain ⟨_, rfl, h⟩ := not_not.1 hx
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = φ x at h
    rw [(ofMap φ).label_ofCollar_of_notMem fun h => hx ((ofMap φ).mem_piece_of_mem_below h)]
    change height (-1 / 2) (φ x) + i = height 0 (φ x) + i
    rw [← h, height_coe (by norm_num), height_coe (by norm_num)]

theorem toPullback_bijective (φ : C(X, AddCircle (1 : ℝ))) :
    Function.Bijective (toPullback φ) := by
  constructor
  · intro d e h
    have h1 : (ofMap φ).proj d = (ofMap φ).proj e := by
      rw [← toPullback_fst, h, toPullback_fst]
    have h2 := toPullback_snd φ d
    rw [h, toPullback_snd, h1, add_right_inj, Int.cast_inj] at h2
    exact (ofMap φ).label_injective
      (Prod.ext (by rw [CyclicCut.label_fst, h1, CyclicCut.label_fst]) h2.symm)
  · rintro ⟨⟨x, r⟩, h⟩
    change φ x = (r : AddCircle (1 : ℝ)) at h
    have h0 : ((r - height 0 (φ x) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, coe_height, h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    obtain ⟨e, he⟩ := (ofMap φ).label_surjective (x, n)
    have h1 : (ofMap φ).proj e = x := by rw [← CyclicCut.label_fst, he]
    refine ⟨e, Subtype.ext (Prod.ext ((toPullback_fst φ e).trans h1) ?_)⟩
    rw [toPullback_snd, h1, he]
    simp only [zsmul_one] at hn ⊢
    linarith

theorem continuous_toPullback (φ : C(X, AddCircle (1 : ℝ))) : Continuous (toPullback φ) := by
  refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
  · refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.add ?_ ?_)) _
    · refine continuous_iff_continuousAt.2 fun p => ?_
      refine ContinuousAt.comp (f := fun p : (ofMap φ).piece × ℤ => φ p.1)
        (continuousAt_height fun h => p.1.2 ⟨0, rfl, h.symm⟩) (by fun_prop)
    · fun_prop
  · refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.add ?_ ?_)) _
    · refine continuous_iff_continuousAt.2 fun p => ?_
      refine ContinuousAt.comp (f := fun p : (ofMap φ).collar × ℤ => φ p.1)
        (continuousAt_height fun h => p.1.2 ⟨1 / 2, rfl, ?_⟩) (by fun_prop)
      rw [h, ← coe_add_int (-1 / 2) 1]
      norm_num
    · fun_prop

/-- The fibre product of a map to the circle with the line is the infinite cyclic cover for the
cut along the preimage of a point of the circle, over `X`.  The shift of the cover raises the real
coordinate by one. -/
theorem exists_homeomorph_infiniteCyclicCover (φ : C(X, AddCircle (1 : ℝ))) :
    ∃ h : (ofMap φ).Cover ≃ₜ φ.infiniteCyclicCover,
      (∀ e, ContinuousMap.infiniteCyclicCover.proj φ (h e) = (ofMap φ).proj e) ∧
        ∀ e, h ((ofMap φ).shift e) =
          (ContinuousMap.infiniteCyclicCover.downShift φ).symm (h e) := by
  have h1 : IsLocalHomeomorph (ContinuousMap.infiniteCyclicCover.proj φ) :=
    (AddCircle.isCoveringMap_pullback_fst φ).isLocalHomeomorph
  have h2 : IsLocalHomeomorph (ContinuousMap.infiniteCyclicCover.proj φ ∘ toPullback φ) := by
    rw [show ContinuousMap.infiniteCyclicCover.proj φ ∘ toPullback φ = (ofMap φ).proj from
      funext (toPullback_fst φ)]
    exact (ofMap φ).isCoveringMap_proj.isLocalHomeomorph
  exact ⟨(h2.of_comp h1 (continuous_toPullback φ)).toHomeomorphOfBijective
    (toPullback_bijective φ), toPullback_fst φ, toPullback_shift φ⟩

/-- The circle cut at a point: the cover is the line, with the quotient map as the projection and
the translation by one as the shift. -/
theorem exists_homeomorph_real :
    ∃ h : (ofMap (ContinuousMap.id (AddCircle (1 : ℝ)))).Cover ≃ₜ ℝ,
      (∀ e, (h e : AddCircle (1 : ℝ)) = (ofMap (ContinuousMap.id _)).proj e) ∧
        ∀ e, h ((ofMap (ContinuousMap.id _)).shift e) = h e + 1 := by
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_infiniteCyclicCover (ContinuousMap.id (AddCircle (1 : ℝ)))
  let f : (ContinuousMap.id (AddCircle (1 : ℝ))).infiniteCyclicCover ≃ₜ ℝ :=
    { toFun := fun z => z.1.2
      invFun := fun t => ⟨(t, t), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := Continuous.subtype_mk
        ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_id) _ }
  exact ⟨h.trans f, fun e => (h e).2.symm.trans (h1 e), fun e => congrArg f (h2 e)⟩

end

end Published2.Covering.CyclicCutSanity
