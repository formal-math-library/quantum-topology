import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.LineConfiguration

/-!
# Diagrams slid between configurations of the first coordinate

Diagrams placed by one configuration of the first coordinate and slid, as the height rises, to a
second one have a class that any smooth family of configurations with these ends gives as well.
So slides compose, a slide of lines without a move is the identity, and sliding commutes with the
diagrams slid.

## Main definitions

* `Canon.Skein.PlaneGraphs.LineConfiguration.IsArranged`: objects placed by a configuration.
* `Canon.Skein.PlaneGraphs.LineConfiguration.slide`: diagrams slid from one configuration to
  another.
* `Canon.Skein.PlaneGraphs.LineConfiguration.slideIso`: the isomorphism of slid lines.

## Main results

* `Canon.Skein.PlaneGraphs.LineConfiguration.move_eq_slide`: any family with the same ends gives
  the class of the slide.
* `Canon.Skein.PlaneGraphs.LineConfiguration.slide_comp`,
  `Canon.Skein.PlaneGraphs.LineConfiguration.slide_natural`,
  `Canon.Skein.PlaneGraphs.LineConfiguration.slide_refine`.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.Skein.PlaneGraphs

universe u v

/-- The parameter of a slide: `0` near the bottom face, `1` near the top one. -/
def riseTime (h : ℝ) : ℝ := Real.smoothTransition (3 * h - 1)

/-- Below a third the parameter is `0`. -/
lemma riseTime_of_le {h : ℝ} (hh : h ≤ 1 / 3) : riseTime h = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Above two thirds the parameter is `1`. -/
lemma riseTime_of_ge {h : ℝ} (hh : 2 / 3 ≤ h) : riseTime h = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The parameter is a path from `0` to `1`. -/
lemma isHeightPath_riseTime : IsHeightPath riseTime 0 1 :=
  ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    1 / 3, by norm_num, fun _ hh => riseTime_of_le hh, fun _ hh => riseTime_of_ge (by linarith)⟩

namespace LineConfiguration

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {n m : ℕ}
  {X Y Y' : Fin n → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  {Z W W' Z' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- The lines over `Z` are those over the objects moved by the maps of the configuration. -/
def IsArranged (c : LineConfiguration n)
    (X : Fin n → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ J, Z.column (CouponColour V) J = RibbonPicture.iUnion fun j =>
    ((X j).column (CouponColour V) J).map (Prod.map (c.map j) id)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {u : Q → LineConfiguration n}
  {hu : IsSmoothFamily u} {c d e : LineConfiguration n}

/-- An object placed by a member of a family is arranged at that parameter. -/
lemma IsArranged.at_eq (h : c.IsArranged X Z) {q : Q} (hq : u q = c) :
    (arrangement u hu).IsArranged q X Z := by
  subst hq
  exact h

/-- Diagrams placed by `c` and slid to `d` as the height rises, as one class. -/
def slide (c d : LineConfiguration n) (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W)
    (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    RibbonIsotopyCategory.obj Z ⟶ RibbonIsotopyCategory.obj W :=
  Arrangement.move
    (A := arrangement (fun s : ℝ => c.mix d s) ((isSmoothFamily_const c).mix
      (isSmoothFamily_const d) contDiff_id))
    (isPath_arrangement isHeightPath_riseTime) (hZ.at_eq (mix_zero c d)) (hW.at_eq (mix_one c d)) T

/-- Any smooth family of configurations along a path between `c` and `d` gives the class of the
slide. -/
theorem move_eq_slide {a : ℝ → Q} {q₀ q₁ : Q} (ha : (arrangement u hu).IsPath a q₀ q₁)
    (h0 : u q₀ = c) (h1 : u q₁ = d) (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W)
    (hZ' : (arrangement u hu).IsArranged q₀ X Z) (hW' : (arrangement u hu).IsArranged q₁ Y W)
    (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    Arrangement.move ha hZ' hW' T = slide c d hZ hW T := by
  obtain ⟨η, hη, ha0, ha1⟩ := ha.isHeightPath.ends
  set ε : ℝ := min η (1 / 3) with hε
  have hεpos : 0 < ε := lt_min hη (by norm_num)
  set β : ℝ → ℝ := fun t =>
    Real.smoothTransition (2 * t / ε - 1) * Real.smoothTransition (2 * (1 - t) / ε - 1) with hβ
  have hθ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun t => Real.smoothTransition (f t) :=
    fun hf => Real.smoothTransition.contDiff.comp hf
  have hβs : ContDiff ℝ ∞ β :=
    (hθ (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const)).mul
      (hθ (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε).sub contDiff_const))
  have hβ0 : ∀ t, t ≤ ε / 2 ∨ 1 - ε / 2 ≤ t → β t = 0 := by
    rintro t (ht | ht) <;> simp only [hβ]
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [sub_nonpos, div_le_one hεpos]; linarith
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 - t) / ε - 1), mul_zero]
      rw [sub_nonpos, div_le_one hεpos]; linarith
  have hβ1 : ∀ t, ε ≤ t → t ≤ 1 - ε → β t = 1 := fun t ht ht' => by
    simp only [hβ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one] <;>
      · rw [le_sub_iff_add_le, le_div_iff₀ hεpos]; linarith
  let w : Q × ℝ × ℝ → LineConfiguration n := fun p => (u p.1).mix (c.mix d p.2.1) p.2.2
  have hw : IsSmoothFamily w :=
    (hu.comp contDiff_fst).mix (((isSmoothFamily_const c).mix (isSmoothFamily_const d)
      contDiff_id).comp (contDiff_fst.comp contDiff_snd)) (contDiff_snd.comp contDiff_snd)
  have hr := isHeightPath_riseTime
  have hg : IsHeightPath (fun t => (a t, riseTime t, (0 : ℝ))) (q₀, 0, 0) (q₁, 1, 0) :=
    ⟨ha.isHeightPath.smooth.prodMk (hr.smooth.prodMk contDiff_const), ε, hεpos,
      fun t ht => by rw [ha0 t (ht.trans (min_le_left _ _)),
        riseTime_of_le (ht.trans (min_le_right _ _))],
      fun t ht => by rw [ha1 t (by linarith [min_le_left η (1 / 3 : ℝ)]),
        riseTime_of_ge (by linarith [min_le_right η (1 / 3 : ℝ)])]⟩
  have hg' : IsHeightPath (fun t => (a t, riseTime t, β t)) (q₀, 0, 0) (q₁, 1, 0) :=
    ⟨ha.isHeightPath.smooth.prodMk (hr.smooth.prodMk hβs), ε / 2, half_pos hεpos,
      fun t ht => by rw [ha0 t (by linarith [min_le_left η (1 / 3 : ℝ)]),
        riseTime_of_le (by linarith [min_le_right η (1 / 3 : ℝ)]), hβ0 t (.inl ht)],
      fun t ht => by rw [ha1 t (by linarith [min_le_left η (1 / 3 : ℝ)]),
        riseTime_of_ge (by linarith [min_le_right η (1 / 3 : ℝ)]), hβ0 t (.inr ht)]⟩
  have hwZ : (arrangement w hw).IsArranged (q₀, 0, 0) X Z := hZ.at_eq (by simp [w, h0])
  have hwW : (arrangement w hw).IsArranged (q₁, 1, 0) Y W := hW.at_eq (by simp [w, h1])
  refine (Arrangement.move_eq_of_motion_eq ha (isPath_arrangement (hu := hw) hg) hZ' hW' hwZ hwW
    (fun j t => ?_) T).trans ((Arrangement.move_eq_of_convex (isPath_arrangement (hu := hw) hg)
      (isPath_arrangement hg') (fun _ _ _ => mem_univ _) hwZ hwW T).trans
      (Arrangement.move_eq_of_motion_eq _ _ hwZ hwW _ _ (fun j t => ?_) T))
  · show (u (a t)).map j = (w (a t, riseTime t, 0)).map j
    simp [w]
  · show (w (a t, riseTime t, β t)).map j = (c.mix d (riseTime t)).map j
    rcases lt_or_ge t ε with ht | ht
    · rw [show w (a t, riseTime t, β t) = c.mix d (riseTime t) by
        simp [w, ha0 t (ht.le.trans (min_le_left _ _)),
          riseTime_of_le (ht.le.trans (min_le_right _ _)), h0]]
    rcases lt_or_ge (1 - ε) t with ht' | ht'
    · rw [show w (a t, riseTime t, β t) = c.mix d (riseTime t) by
        simp [w, ha1 t (by linarith [min_le_left η (1 / 3 : ℝ)]),
          riseTime_of_ge (by linarith [min_le_right η (1 / 3 : ℝ)] : 2 / 3 ≤ t), h1]]
    · simp [w, hβ1 t ht ht']

/-- A diagram with the picture of diagrams placed by one configuration has the class of their
slide at rest. -/
lemma mk_eq_slide_self (hZ : c.IsArranged X Z) (hW : c.IsArranged Y W)
    {T : ∀ j, SkeinDiagram (X j) (Y j)} {U : SkeinDiagram Z W}
    (hU : U.picture = RibbonPicture.iUnion fun j => (T j).picture.map (Prod.map (c.map j) id)) :
    RibbonIsotopyCategory.mk U = slide c c hZ hW T := by
  refine Arrangement.mk_eq_move _ _ _
    (hU.trans (congrArg RibbonPicture.iUnion (funext fun j => ?_)))
  have h : heightMap ((arrangement (fun s : ℝ => c.mix c s) ((isSmoothFamily_const c).mix
      (isSmoothFamily_const c) contDiff_id)).motion j) riseTime = Prod.map (c.map j) id :=
    funext fun z => by simp [heightMap, arrangement, Prod.map]
  rw [h]

/-- Diagrams placed by a configuration form a diagram. -/
lemma exists_picture (hZ : c.IsArranged X Z) (hW : c.IsArranged Y W)
    (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    ∃ U : SkeinDiagram Z W,
      U.picture = RibbonPicture.iUnion fun j => (T j).picture.map (Prod.map (c.map j) id) := by
  let h := isSmoothFamily_const (Q := ℝ) c
  obtain ⟨U, hU⟩ := Arrangement.exists_isMoved
    (isPath_arrangement (hu := h) (isHeightPath_const (0 : ℝ))) (hZ.at_eq (q := 0) rfl)
    (hW.at_eq (q := 0) rfl) T
  exact ⟨U, hU⟩

/-- Componentwise isotopic diagrams have one slide. -/
theorem slide_congr (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W)
    {T T' : ∀ j, SkeinDiagram (X j) (Y j)} (h : ∀ j, (T j).IsIsotopic (T' j)) :
    slide c d hZ hW T = slide c d hZ hW T' :=
  Arrangement.move_congr _ _ _ h

/-- Slides of diagrams compose. -/
theorem slide_comp (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W) (hW' : e.IsArranged Y' W')
    {T : ∀ j, SkeinDiagram (X j) (Y j)} {T' : ∀ j, SkeinDiagram (Y j) (Y' j)}
    {U : ∀ j, SkeinDiagram (X j) (Y' j)} (h : ∀ j, (T j).IsStack (T' j) (U j)) :
    slide c d hZ hW T ≫ slide d e hW hW' T' = slide c e hZ hW' U := by
  let w : ℝ × ℝ → LineConfiguration n := fun p => (c.mix d p.1).mix e p.2
  have hw : IsSmoothFamily w :=
    (((isSmoothFamily_const c).mix (isSmoothFamily_const d) contDiff_id).comp contDiff_fst).mix
      (isSmoothFamily_const e) contDiff_snd
  have hr := isHeightPath_riseTime
  obtain ⟨η, hη, hr0, hr1⟩ := hr.ends
  have ha : (arrangement w hw).IsPath (fun t => (riseTime t, (0 : ℝ))) (0, 0) (1, 0) :=
    isPath_arrangement ⟨hr.smooth.prodMk contDiff_const, η, hη,
      fun t ht => by rw [hr0 t ht], fun t ht => by rw [hr1 t ht]⟩
  have hb : (arrangement w hw).IsPath (fun t => ((1 : ℝ), riseTime t)) (1, 0) (1, 1) :=
    isPath_arrangement ⟨contDiff_const.prodMk hr.smooth, η, hη,
      fun t ht => by rw [hr0 t ht], fun t ht => by rw [hr1 t ht]⟩
  have hA : (arrangement w hw).IsArranged (0, 0) X Z := hZ.at_eq (by simp [w])
  have hB : (arrangement w hw).IsArranged (1, 0) Y W := hW.at_eq (by simp [w])
  have hC : (arrangement w hw).IsArranged (1, 1) Y' W' := hW'.at_eq (by simp [w])
  rw [← move_eq_slide ha (by simp [w]) (by simp [w]) hZ hW hA hB,
    ← move_eq_slide hb (by simp [w]) (by simp [w]) hW hW' hB hC, Arrangement.move_comp ha hb hA hB
      hC h, move_eq_slide (ha.concat hb) (by simp [w]) (by simp [w]) hZ hW' hA hC]

/-- Vertical lines slid from a configuration to itself are the identity. -/
theorem slide_eq_id (hZ : c.IsArranged X Z) {T : ∀ j, SkeinDiagram (X j) (X j)}
    (hT : ∀ j, (T j).IsVerticalLines) : slide c c hZ hZ T = 𝟙 (RibbonIsotopyCategory.obj Z) := by
  obtain ⟨U, hU⟩ := exists_picture hZ hZ T
  rw [← mk_eq_slide_self hZ hZ hU]
  refine RibbonIsotopyCategory.mk_eq_id (hU.trans ((congrArg RibbonPicture.iUnion
    (funext fun j => ?_)).trans (hZ (Icc 0 1)).symm))
  rw [show (T j).picture = _ from hT j]

/-- Lines slid there and back are the identity. -/
def slideIso (c d : LineConfiguration n) (hZ : c.IsArranged X Z) (hW : d.IsArranged X W) :
    RibbonIsotopyCategory.obj Z ≅ RibbonIsotopyCategory.obj W where
  hom := slide c d hZ hW fun j => .lines (X j)
  inv := slide d c hW hZ fun j => .lines (X j)
  hom_inv_id := (slide_comp hZ hW hZ fun j => SkeinDiagram.isStack_lines (X j)).trans
    (slide_eq_id hZ fun j => SkeinDiagram.isVerticalLines_lines (X j))
  inv_hom_id := (slide_comp hW hZ hW fun j => SkeinDiagram.isStack_lines (X j)).trans
    (slide_eq_id hW fun j => SkeinDiagram.isVerticalLines_lines (X j))

/-- Sliding commutes with the diagrams slid. -/
theorem slide_natural (hZ : c.IsArranged X Z) (hW : c.IsArranged Y W) (hZ' : d.IsArranged X Z')
    (hW' : d.IsArranged Y W') (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    slide c c hZ hW T ≫ slide c d hW hW' (fun j => .lines (Y j)) =
      slide c d hZ hZ' (fun j => .lines (X j)) ≫ slide d d hZ' hW' T := by
  let hu := (isSmoothFamily_const (Q := ℝ) c).mix (isSmoothFamily_const d) contDiff_id
  have ha := isPath_arrangement (hu := hu) isHeightPath_riseTime
  have h := Arrangement.move_natural ha (hZ.at_eq (mix_zero c d)) (hW.at_eq (mix_zero c d))
    (hZ'.at_eq (mix_one c d)) (hW'.at_eq (mix_one c d)) T
  rw [move_eq_slide _ (mix_zero c d) (mix_zero c d) hZ hW,
    move_eq_slide _ (mix_one c d) (mix_one c d) hZ' hW'] at h
  exact h.1.trans h.2.symm

/-- Diagrams that are themselves made of placed diagrams slide as their parts do. -/
theorem slide_refine {c' d' : LineConfiguration m} (p : Fin m → Fin n) (f : Fin m → ℝ → ℝ)
    (hc : ∀ i, c'.line i = c.line (p i) ∘ f i) (hd : ∀ i, d'.line i = d.line (p i) ∘ f i)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {X' Y'' : Fin m → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    {T : ∀ j, SkeinDiagram (X j) (Y j)} {T' : ∀ i, SkeinDiagram (X' i) (Y'' i)}
    (hT : ∀ j, (T j).picture = RibbonPicture.iUnion fun i : {i // p i = j} =>
      (T' i).picture.map (Prod.map (productMap (f i) id) id))
    (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W) (hZ' : c'.IsArranged X' Z)
    (hW' : d'.IsArranged Y'' W) :
    slide c d hZ hW T = slide c' d' hZ' hW' T' := by
  obtain ⟨U, hU⟩ := Arrangement.exists_isMoved
    (A := arrangement (fun s : ℝ => c.mix d s) ((isSmoothFamily_const c).mix
      (isSmoothFamily_const d) contDiff_id))
    (isPath_arrangement isHeightPath_riseTime) (hZ.at_eq (mix_zero c d))
    (hW.at_eq (mix_one c d)) T
  rw [slide, ← Arrangement.mk_eq_move _ _ _ hU, slide]
  refine Arrangement.mk_eq_move _ _ _ (hU.trans ?_)
  have key : ∀ i, (T' i).picture.map
      (heightMap ((arrangement (fun s : ℝ => c'.mix d' s) ((isSmoothFamily_const c').mix
        (isSmoothFamily_const d') contDiff_id)).motion i) riseTime) =
      ((T' i).picture.map (Prod.map (productMap (f i) id) id) :
        RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)).map
        (heightMap ((arrangement (fun s : ℝ => c.mix d s) ((isSmoothFamily_const c).mix
          (isSmoothFamily_const d) contDiff_id)).motion (p i)) riseTime) := fun i => by
    refine Eq.trans ?_ (RibbonPicture.map_map (T' i).picture
      (mdifferentiable_prodMap_productMap (hf i))
      ((contMDiff_heightMap ((arrangement _ _).isImmersionFamily _)
        isHeightPath_riseTime.smooth).mdifferentiable (by simp))).symm
    refine congrArg (fun g => RibbonPicture.map g (T' i).picture) (funext fun z => ?_)
    refine Prod.ext (PiLp.ext fun l => ?_) rfl
    fin_cases l
    · simp [heightMap, arrangement, mix, hc i, hd i]
    · simp [heightMap, arrangement, mix]
  simp only [hT, RibbonPicture.map_iUnion, key]
  refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_) <;>
  · simp only [RibbonPicture.iUnion, RibbonPicture.ribbons, RibbonPicture.coupons, mem_iUnion,
      Subtype.exists]
    constructor
    · rintro ⟨_, i, rfl, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨_, i, rfl, hx⟩

end LineConfiguration

end Canon.Skein.PlaneGraphs

end
