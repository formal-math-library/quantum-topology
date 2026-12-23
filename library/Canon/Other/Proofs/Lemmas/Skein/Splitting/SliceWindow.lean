import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slices
import Canon.Other.Proofs.Lemmas.Skein.Splitting.CutStates
import Canon.Other.Proofs.Lemmas.Skein.Splitting.CutWindow

/-!
# State sums at the window of a slice

The window of an elementary slice is a window at the cut that the straight strands avoid. The
state sum of classes of a tangle that is upright in it is a sum over the signs at the points over
the cuts outside and inside the window of values of the two slots.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct Topology

namespace Canon.Skein

open SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ}

/-- A position on a cut is no end of a tangle. -/
lemma notMem_endPoints_of_notMem_offCut (α : StatedTangle S.punctured) {y : S.punctured × ℝ}
    (hy : y.1 ∉ G.offCut) (q : α.End) : (α.endPoint q).proj ≠ y := by
  rintro rfl
  obtain ⟨c, hc⟩ : ∃ c, ((α.endPoint q).proj.1 : S.carrier) ∈ (G.cutArc c).inner := by
    simpa [SurfaceGluing.offCut] using hy
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hc)
    (((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).1 (α.isTangleBand.end_boundary q.1 q.2))

open scoped Classical in
/-- The signs by position follow a choice at a position on a cut. -/
lemma endSign_update (α : StatedTangle S.punctured) {y : S.punctured × ℝ} (hy : y.1 ∉ G.offCut)
    (σ : S.punctured × ℝ → ℤˣ) (a : ℤˣ) :
    endSign α (update σ y a) = update (endSign α σ) y a := by
  funext x
  by_cases hx : ∃ q, (α.endPoint q).proj = x
  · obtain ⟨q, rfl⟩ := hx
    rw [update_of_ne (notMem_endPoints_of_notMem_offCut α hy q), endSign, endSign]
    simp only [Injective.extend_apply (f := fun q => (α.endPoint q).proj)
      fun q q' e => α.endPoint_proj_inj e]
  · rcases eq_or_ne x y with rfl | h
    · rw [update_self, endSign, extend_apply' _ _ _ hx, update_self]
    · rw [update_of_ne h, endSign, endSign, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx,
        update_of_ne h]

namespace Splitting

namespace CutWindow

variable {b : LevelBand S.punctured}

/-- The window of a slice: its middle, its radius measured in places and in the interval of
heights, and the straight strands outside. -/
theorem exists_sliceWindow (B : BandSides G b) {w ρ : ℝ} {p : ℂ} {N : ℕ} {τ : Fin N → ℂ}
    (hw : 0 < w) (h : IsWindow ρ p τ) :
    ∃ (W : CutWindow G b) (κ : ℝ), W.sides = B ∧ W.width = w ∧ W.place = p.re ∧ W.unit = 4 * ρ ∧
      W.center = p.im ∧ κ ∈ Ioo (1 / 8 : ℝ) (1 / 4) ∧ κ * W.size = ρ ∧
      ∀ j, (τ j).im ∉ Ioo (W.center - W.size / 2) (W.center + W.size / 2) := by
  have hρ := h.radius_pos
  obtain ⟨h0, h1⟩ : 0 < p.im - 2 * ρ ∧ p.im + 2 * ρ < 1 :=
    ⟨(h.window_mem (left_mem_Icc.2 (by linarith))).1,
      (h.window_mem (right_mem_Icc.2 (by linarith))).2⟩
  have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 ∧ η < p.im - 2 * ρ ∧ η < 1 - (p.im + 2 * ρ) ∧
      η < ρ ∧ ∀ j, (τ j).im ∉ Icc (p.im - 2 * ρ - η) (p.im + 2 * ρ + η) := by
    refine nhdsWithin_le_nhds ?_
    refine (eventually_lt_nhds one_pos).and ((eventually_lt_nhds h0).and
      ((eventually_lt_nhds (sub_pos.2 h1)).and ((eventually_lt_nhds hρ).and
        (Filter.eventually_all.2 fun j => ?_))))
    rcases lt_or_ge (τ j).im (p.im - 2 * ρ) with hl | hl
    · filter_upwards [eventually_lt_nhds (sub_pos.2 hl)] with η hη hj
      linarith [hj.1]
    rcases lt_or_ge (p.im + 2 * ρ) (τ j).im with hr | hr
    · filter_upwards [eventually_lt_nhds (sub_pos.2 hr)] with η hη hj
      linarith [hj.2]
    exact absurd ⟨hl, hr⟩ (h.outside j)
  obtain ⟨η, ⟨-, hη0, hη1, hηρ, hτ⟩, hpos⟩ := (h4.and self_mem_nhdsWithin).exists
  have hpos' : 0 < η := hpos
  refine ⟨⟨B, w, p.re, 4 * ρ, p.im, 4 * ρ + 2 * η, hw, by linarith, by linarith, by linarith,
    by linarith⟩, ρ / (4 * ρ + 2 * η), rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_⟩,
    div_mul_cancel₀ _ (by positivity), fun j hj => hτ j ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- The framed points of a member of a slice pair outside the window. -/
def sliceRest (b : LevelBand S.punctured) (w : ℝ) {N : ℕ} (τ : Fin N → ℂ)
    (T : StatedTangle S.punctured) : Set (FramedPoint S.punctured) :=
  {q ∈ T.support | q.proj.1 ∉ b.strip (-w) w} ∪ b.point '' straightPart w τ

/-- A member of a slice pair is the outside and the special part. -/
lemma support_eq_sliceRest {w : ℝ} {N : ℕ} {τ : Fin N → ℂ} {T : StatedTangle S.punctured}
    {X : Set ((ℝ × ℂ) × (ℝ × ℂ))}
    (h : {q ∈ T.support | q.proj.1 ∈ b.strip (-w) w} = b.point '' (straightPart w τ ∪ X)) :
    T.support = sliceRest b w τ T ∪ b.point '' X := by
  rw [sliceRest, union_assoc, ← image_union, ← h]
  ext q
  by_cases hq : q.proj.1 ∈ b.strip (-w) w <;> simp [hq]

/-- The outside avoids the window. -/
lemma avoids_sliceRest (W : CutWindow G b) {N : ℕ} {τ : Fin N → ℂ}
    (hτ : ∀ j, (τ j).im ∉ Ioo (W.center - W.size / 2) (W.center + W.size / 2))
    (T : StatedTangle S.punctured) : W.Avoids (sliceRest b W.width τ T) := by
  rintro q (hq | ⟨_, ⟨j, x, hx, rfl⟩, rfl⟩) hs
  exacts [absurd hs hq.2, hτ j]

variable (W : CutWindow G b) {K : Set (FramedPoint S.punctured)}

/-- Only the signs outside the window matter for what lies outside the slots. -/
lemma pair_congr (hK : W.Avoids K) {sgn sgn' : S.punctured × ℝ → ℤˣ}
    (h : ∀ q ∈ K, q.proj.1 ∉ G.offCut ∨ (𝓡∂ 2).IsBoundaryPoint q.proj.1 →
      sgn q.proj = sgn' q.proj) :
    W.pair hK sgn = W.pair hK sgn' := by
  unfold pair
  congr 1
  funext k
  ext e
  refine and_congr_right fun ⟨q, hq, hqe⟩ => and_congr_right fun hb => ?_
  have e1 : (G.framedProj k q).proj = G.thickProj k e.1 := hqe ▸ rfl
  rw [← e1, h _ hq ?_]
  rcases G.boundaryOverCutOrBoundary k e.1.1 hb with hb' | ⟨c, hc⟩
  · exact .inr (by rw [e1]; exact hb')
  · refine .inl ?_
    rw [e1]
    exact fun hoff => hoff c hc

variable {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured} {A : Set (ℝ × ℂ)}

/-- The lifts with signs by position fill the two slots, and their product is the value. -/
theorem exists_isFilled_signLift (hK : W.Avoids K) (h : G.IsPreimage α.toTangle β)
    (hα : α.support = K ∪ b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A))
    (σ : S.punctured × ℝ → ℤˣ) :
    (∃ T, (W.pair hK (endSign α σ)).IsFilled (W.sideSigned A (endSign α σ)) T) ∧
      (G.signValue u α β σ :
          ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
        (W.pair hK (endSign α σ)).value u (W.sideSigned A (endSign α σ)) := by
  have hf := W.isFilled_pair hK (T := signLift α β σ) (A := A) (sgn := endSign α σ)
    (fun k => (h k).trans (by rw [hα])) fun _ _ => rfl
  refine ⟨⟨_, hf⟩, ?_⟩
  rw [SlotPair.value_eq hf]
  exact congrArg _ (funext fun k =>
    StatedSkeinAlgebra.mk_congr ((signLift α β σ k).isIsotopic_scale _))

/-- The points outside the window over the cuts form a finite set. -/
lemma exists_outerSet (h : G.IsPreimage α.toTangle β) (hKα : K ⊆ α.support) :
    ∃ C : Finset (S.punctured × ℝ),
      ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut := by
  classical
  refine ⟨(crossings α β).filter fun y => ∃ q ∈ K, q.proj = y, fun y => ?_⟩
  rw [Finset.mem_filter, mem_crossings_iff h]
  exact ⟨fun ⟨⟨_, h'⟩, hq⟩ => ⟨hq, h'⟩, fun ⟨hq, h'⟩ =>
    ⟨⟨hq.imp fun _ hq' => ⟨hKα hq'.1, hq'.2⟩, h'⟩, hq⟩⟩

variable {C : Finset (S.punctured × ℝ)}

open scoped Classical in
/-- With no point over the cuts in the window the sum runs over the signs outside. -/
theorem classSum_eq_sum_value (hK : W.Avoids K) (h : G.IsPreimage α.toTangle β)
    (hα : α.support = K ∪ b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A))
    (hC : ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut)
    (hA : ∀ a ∈ A, (b.thick a).1 ∈ G.offCut) :
    (G.classSum u α β : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      ∑ f : C → ℤˣ, (W.pair hK (endSign α (extend Subtype.val f 1))).value u
        (W.sideSigned A (endSign α (extend Subtype.val f 1))) := by
  rw [classSum_eq_sum_signValue h (C := C) fun y => (hC y).trans ⟨fun ⟨hq, h'⟩ =>
    ⟨hq.imp fun q hq => ⟨hα.ge (.inl hq.1), hq.2⟩, h'⟩, fun ⟨⟨q, hq, hqy⟩, h'⟩ => ?_⟩]
  · exact Finset.sum_congr rfl fun f _ => (W.exists_isFilled_signLift hK h hα _).2
  refine ⟨⟨q, (hα.subset hq).resolve_right ?_, hqy⟩, h'⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact h' (hqy ▸ hA a ha)

open scoped Classical in
/-- Changing the signs at two positions on the cuts in the window changes only the signs of the
parts in the slots. -/
lemma isFilled_update (hK : W.Avoids K) (h : G.IsPreimage α.toTangle β)
    (hα : α.support = K ∪ b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A))
    (hC : ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut) {y y' : S.punctured × ℝ}
    (hy : y ∉ C) (hy' : y' ∉ C) (hyc : y.1 ∉ G.offCut) (hyc' : y'.1 ∉ G.offCut)
    (σ : S.punctured × ℝ → ℤˣ) (a a' : ℤˣ) :
    (∃ T, (W.pair hK (endSign α σ)).IsFilled
        (W.sideSigned A (update (update (endSign α σ) y' a') y a)) T) ∧
      (G.signValue u α β (update (update σ y' a') y a) :
          ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
        (W.pair hK (endSign α σ)).value u
          (W.sideSigned A (update (update (endSign α σ) y' a') y a)) := by
  obtain ⟨hT, hv⟩ :=
    W.exists_isFilled_signLift (u := u) (R := R) hK h hα (update (update σ y' a') y a)
  have hy2 : ∀ {q : FramedPoint S.punctured} {z : S.punctured × ℝ}, q ∈ K → z.1 ∉ G.offCut →
      z ∉ C → q.proj ≠ z := by
    rintro q z hq hz hzC rfl
    exact hzC ((hC _).2 ⟨⟨q, hq, rfl⟩, hz⟩)
  have hp : W.pair hK (endSign α (update (update σ y' a') y a)) = W.pair hK (endSign α σ) := by
    refine W.pair_congr hK fun q hq _ => ?_
    rw [endSign_update α hyc, endSign_update α hyc', update_of_ne (hy2 hq hyc hy),
      update_of_ne (hy2 hq hyc' hy')]
  rw [hp] at hT hv
  simp only [endSign_update α hyc, endSign_update α hyc'] at hT hv
  exact ⟨hT, hv⟩

open scoped Classical in
/-- With two points over the cuts in the window their signs are summed for each choice of signs
outside. -/
theorem classSum_eq_sum_sum_value (hK : W.Avoids K) (h : G.IsPreimage α.toTangle β)
    (hα : α.support = K ∪ b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A))
    (hC : ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut)
    {y y' : S.punctured × ℝ} (hne : y ≠ y') (hy : y ∉ C) (hy' : y' ∉ C)
    (hA : ∀ z, (z = y ∨ z = y') ↔ (∃ a ∈ A, b.thick a = z) ∧ z.1 ∉ G.offCut) :
    (G.classSum u α β : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      ∑ f : C → ℤˣ, ∑ a : ℤˣ, ∑ a' : ℤˣ,
        (W.pair hK (endSign α (extend Subtype.val f 1))).value u
          (W.sideSigned A (update (update (endSign α (extend Subtype.val f 1)) y' a') y a)) := by
  have hyc := ((hA y).1 (.inl rfl)).2
  have hyc' := ((hA y').1 (.inr rfl)).2
  have hmem : ∀ z, z ∈ insert y (insert y' C) ↔
      (∃ q ∈ α.support, q.proj = z) ∧ z.1 ∉ G.offCut := by
    intro z
    rw [Finset.mem_insert, Finset.mem_insert, ← or_assoc, hA, hC]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, h'⟩ | ⟨⟨q, hq, rfl⟩, h'⟩)
      exacts [⟨⟨_, hα.ge (.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩), rfl⟩, h'⟩,
        ⟨⟨q, hα.ge (.inl hq), rfl⟩, h'⟩]
    · rintro ⟨⟨q, hq, rfl⟩, h'⟩
      rcases hα.subset hq with hq | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exacts [.inr ⟨⟨q, hq, rfl⟩, h'⟩, .inl ⟨⟨a, ha, rfl⟩, h'⟩]
  refine (classSum_eq_sum_signValue h hmem).trans ((sum_insert_sign (by simp [hne, hy])
    fun σ => (G.signValue u α β σ :
      ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u)).trans
    ((sum_insert_sign hy' fun σ => ∑ a : ℤˣ, G.signValue u α β (update σ y a)).trans ?_))
  refine Finset.sum_congr rfl fun f _ => (Finset.sum_comm).trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_)
  exact (W.isFilled_update hK h hα hC hy hy' hyc hyc' _ a a').2

end CutWindow

end Splitting

end Canon.Skein

end
