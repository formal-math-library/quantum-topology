import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Word
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkContraction

/-!
# The word of the model graph as a network

With colours of weight modules, the word of the model graph is, slice for slice, the network of
its two halves: below the circle of the pair the lower coupons, what is put on the points and the
handles of the holes under the pair, above it the upper coupons and the handles of the holes over
the pair. So a value of the network is a value of the word, the circles numbered by their holes.

## Main definitions

* `Canon.JohnsonModel.Colouring.withCircles`: the same legs with other colours of the circles.

## Main results

* `Canon.JohnsonModel.exists_boxes`: morphisms of the network serve as the coupons of the model.
* `Canon.JohnsonModel.map_whisker_loopsClosure`: handles in a row are nested handles.
* `Canon.JohnsonModel.isExtendedRenormalizedValue_word`: values of the network are values of the
  word.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.JohnsonModel

open SlicedTangle UnrolledWeightModule RenormalizedInvariant

universe u v

variable {l : Layout} {a b : ℕ}

lemma holes_succ (hab : a ≤ b) (hb : b < l.genus) :
    holes l a (b + 1) = ⟨b, hb⟩ :: holes l a b :=
  (eq_holes (List.pairwise_cons.2 ⟨fun _ hi => Fin.lt_def.2 (mem_holes.1 hi).2, pairwise_holes⟩)
    fun i => by simp only [List.mem_cons, mem_holes, Fin.ext_iff]; omega).symm

lemma length_holes (hb : b ≤ l.genus) : (holes l a b).length = b - a := by
  rw [holes_eq_ofFn hb, List.length_ofFn]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The mirror of a row is the row of dual ends. -/
lemma Colouring.mirrorEnds_eq_dualEnds (s : List (TangleEnd κ)) :
    Colouring.mirrorEnds s = dualEnds s := by
  simp [Colouring.mirrorEnds, dualEnds, List.map_reverse]

/-- The same legs with the colours `c` of the circles. -/
def Colouring.withCircles (C : Colouring l κ) (c : Fin l.genus → κ) : Colouring l κ :=
  { C with circle := c }

/-- The same morphisms for a colouring with other colours of the circles. -/
def Boxes.withCircles {C : Colouring l κ} (B : Boxes C Coupon) (c : Fin l.genus → κ) :
    Boxes (C.withCircles c) Coupon :=
  ⟨B.lower, B.lowerMirror, B.upper, B.upperMirror⟩

/-- Coupons between rows equal to those of the model serve as its coupons. -/
lemma exists_boxes (C : Colouring l κ) {s t m m' u u' : List (TangleEnd κ)}
    (hs : s = C.lowerEnds) (ht : t = Colouring.mirrorEnds C.lowerEnds) (hm : m = C.middleEnds)
    (hm' : m' = Colouring.mirrorEnds C.middleEnds) (hu : u = C.upperEnds)
    (hu' : u' = Colouring.mirrorEnds C.upperEnds)
    (B₀ : Coupon [] s) (B₀' : Coupon [] t) (A₀ : Coupon m u) (A₀' : Coupon m' u') :
    ∃ B : Boxes C Coupon, (Generator.coupon B.lower : Generator κ Coupon) = .coupon B₀ ∧
      (Generator.coupon B.lowerMirror : Generator κ Coupon) = .coupon B₀' ∧
      (Generator.coupon B.upper : Generator κ Coupon) = .coupon A₀ ∧
      (Generator.coupon B.upperMirror : Generator κ Coupon) = .coupon A₀' := by
  subst hs ht hm hm' hu hu'
  exact ⟨⟨B₀, B₀', A₀, A₀'⟩, rfl, rfl, rfl, rfl⟩

/-- The maxima of the points are nested. -/
lemma pointCaps_eq (C : Colouring l κ) : ∀ k ≤ l.points,
    pointCaps (Coupon := Coupon) C k = (capsWord ((List.ofFn C.point).take k)).map
      (Slice.whisker · (C.legPairs (holes l 0 (l.pair + 1)))
        (Colouring.mirrorEnds (C.legPairs (holes l 0 (l.pair + 1)))))
  | 0, _ => by simp [pointCaps, capsWord]
  | k + 1, hk => by
    have hk' : k < l.points := hk
    rw [pointCaps, dif_pos hk', pointCaps_eq C k hk'.le,
      List.take_add_one, show (List.ofFn C.point)[k]?.toList = [C.point ⟨k, hk'⟩] by simp [hk'],
      capsWord_append]
    simp [Slice.whisker, Colouring.pointRow, Colouring.mirrorEnds_eq_dualEnds, capsWord]

variable {r : ℕ} [r.AtLeastTwo] (C : Colouring l (UnrolledWeightModule r))
  (L : Fin l.genus → UnrolledWeightModule r)

/-- Handles in a row are nested handles, the last outermost. -/
theorem map_whisker_loopsClosure {row : List (TangleEnd (UnrolledWeightModule r))}
    (d : WeightDiagram row []) {top : ℕ} (htop : top ≤ l.genus) :
    ∀ b, a ≤ b → b ≤ top →
      (∀ i : Fin l.genus, a ≤ i.1 → i.1 < b → i.1 ≠ l.pair ∧ C.left i = (L i, false)) →
      ∀ hs, hs = holes l a b → ∀ Ls : List (UnrolledWeightModule r), (hl : Ls = hs.map L) →
      ∀ c : Fin Ls.length → UnrolledWeightModule r,
        (∀ (j : ℕ) (h : j < hs.length),
          c ⟨j, by rw [hl, List.length_map]; exact h⟩ = C.circle hs[j]) →
        (loopsClosure true d Ls c).slices.map (Slice.whisker ·
            (C.legPairs (holes l b top)) (Colouring.mirrorEnds (C.legPairs (holes l b top)))) =
          d.slices.map (Slice.whisker · (C.legPairs (holes l b top) ++ C.legPairs (holes l a b))
            (Colouring.mirrorEnds (C.legPairs (holes l b top) ++ C.legPairs (holes l a b)))) ++
            handlesWord C a top b
  | 0, hab, _, _, hs, hh, Ls, hl, c, _ => by
    obtain rfl : a = 0 := by omega
    rw [holes_eq_nil le_rfl] at hh
    subst hh hl
    rw [show (loopsClosure true d (List.map L ([] : List (Fin l.genus))) c).slices = d.slices
      from rfl]
    simp [handlesWord, holes_eq_nil, Colouring.legPairs]
  | b + 1, hab, hb, hloop, hs, hh, Ls, hl, c, hc => by
    rcases hab.eq_or_lt with rfl | hab'
    · rw [holes_eq_nil le_rfl] at hh
      subst hh hl
      rw [show (loopsClosure true d (List.map L ([] : List (Fin l.genus))) c).slices = d.slices
        from rfl]
      simp [handlesWord, holes_eq_nil le_rfl, Colouring.legPairs]
    have hb' : b < l.genus := by omega
    rw [holes_succ (by omega) hb'] at hh
    subst hh hl
    obtain ⟨hi, hl⟩ := hloop ⟨b, hb'⟩ (show a ≤ b by omega) (Nat.lt_succ_self b)
    have ih := map_whisker_loopsClosure d htop b (show a ≤ b by omega) (by omega)
      (fun i h h' => hloop i h (by omega)) (holes l a b) rfl _ rfl (c ∘ Fin.succ) fun j h => by
        exact hc (j + 1) (Nat.succ_lt_succ h)
    have h1 : C.legPairs (holes l b top) =
        C.legPairs (holes l (b + 1) top) ++ [(L ⟨b, hb'⟩, false), (L ⟨b, hb'⟩, true)] := by
      rw [C.legPairs_holes (show b < top by omega) hb']
      simp [Colouring.legEnd, hi, hl, TangleEnd.flip]
    have h3 : C.legPairs (holes l a (b + 1)) =
        [(L ⟨b, hb'⟩, false), (L ⟨b, hb'⟩, true)] ++ C.legPairs (holes l a b) := by
      rw [holes_succ (show a ≤ b by omega) hb']
      simp [Colouring.legPairs, Colouring.legEnd, hi, hl, TangleEnd.flip]
    have h0 : c ⟨0, by simp⟩ = C.circle ⟨b, hb'⟩ := hc 0 (by simp)
    have hcons : (loopsClosure true d (List.map L (⟨b, hb'⟩ :: holes l a b)) c).slices =
        (((loopsClosure true d (List.map L (holes l a b)) (c ∘ Fin.succ)).slices.map
          (Slice.whisker · [(L ⟨b, hb'⟩, false), (L ⟨b, hb'⟩, true)] [])).map
            (Slice.whisker · [] [(L ⟨b, hb'⟩, false), (L ⟨b, hb'⟩, true)])) ++
          (loopClosure true (L ⟨b, hb'⟩) (c ⟨0, by simp⟩)).slices := rfl
    rw [hcons, h0]
    rw [handlesWord, dif_pos ⟨by omega, hb'⟩, h3, ← List.append_assoc _ _ (C.legPairs _), ← h1,
      ← List.append_assoc, ← ih]
    simp [h1, loopClosure, capPair, handleWord, circleWord, encircling, SlicedTangle.comp,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, SlicedTangle.ofGenerator, Slice.whisker,
      Colouring.mirrorEnds, Colouring.legEnd, hi, hl, TangleEnd.flip, Function.comp_def]

/-- The legs of loops of colours `V_j`. -/
lemma legPairs_eq_loopEnds {j : Fin l.genus → ℂ} {hs : List (Fin l.genus)}
    (h : ∀ i ∈ hs, i.1 ≠ l.pair ∧ C.left i = (highestWeightModule r (j i), false)) :
    C.legPairs hs = loopEnds r (hs.map j) := by
  rw [Colouring.legPairs, loopEnds, List.flatMap_map]
  exact List.flatMap_congr fun i hi => by
    simp [Colouring.legEnd, (h i hi).1, (h i hi).2, TangleEnd.flip]

variable {m n : ℕ}

/-- The open colours may be numbered anew. -/
lemma isExtendedRenormalizedValue_reindex (e : Fin m ≃ Fin n)
    {G : (Fin n → UnrolledWeightModule r) → ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    {Ω : Fin n → UnrolledWeightModule r →₀ ℂ} {x : ℂ}
    (h : IsExtendedRenormalizedValue (fun c => G (c ∘ e.symm)) (Ω ∘ e) x) :
    IsExtendedRenormalizedValue G Ω x := by
  classical
  obtain ⟨value, hv, rfl⟩ := h
  have hmem : ∀ c : Fin n → UnrolledWeightModule r,
      (c ∘ e ∈ Fintype.piFinset fun i => ((Ω ∘ e) i).support) ↔
        c ∈ Fintype.piFinset fun i => (Ω i).support := fun c => by
    simp only [Fintype.mem_piFinset, Function.comp_apply]
    exact e.forall_congr_left.trans (by simp)
  refine ⟨fun c => value (c ∘ e), fun c hc => ?_, ?_⟩
  · simpa [Function.comp_def] using hv _ ((hmem c).2 hc)
  · refine Finset.sum_bij' (fun c _ => c ∘ e.symm) (fun c _ => c ∘ e) (fun c hc => ?_)
      (fun c hc => (hmem c).2 hc) (fun c _ => by simp [Function.comp_def])
      (fun c _ => by simp [Function.comp_def]) fun c _ => ?_
    · exact (hmem _).1 (by simpa [Function.comp_def] using hc)
    · simp [← e.prod_comp fun i => Ω i (c (e.symm i)), Function.comp_def]

/-- **Values of the network are values of the word.** The legs of the pair have the colours `V'`
and `V`, the loops the colours `V_(j i)`, `J` and `J'` listing those under and over the pair from
the top, and `M` is put on the points. -/
theorem isExtendedRenormalizedValue_word (B : Boxes C (CouponColour (UnrolledWeightModule r)))
    {V' V : UnrolledWeightModule r}
    (hx : C.left ⟨l.pair, l.pair_lt⟩ = (V', true)) (hy : C.right = (V, true))
    (j : Fin l.genus → ℂ)
    (hloop : ∀ i : Fin l.genus, i.1 ≠ l.pair → C.left i = (highestWeightModule r (j i), false))
    {v : List (TangleEnd (UnrolledWeightModule r))} (hv : List.ofFn C.point = v)
    {J J' : List ℂ} (hJ : (holes l 0 l.pair).map j = J)
    (hJ' : (holes l (l.pair + 1) l.genus).map j = J')
    {B₀ : CouponColour (UnrolledWeightModule r) [] ((V', true) :: (V, true) :: (loopEnds r J ++ v))}
    {B₀' : CouponColour (UnrolledWeightModule r) []
      (dualEnds ((V, true) :: (loopEnds r J ++ v)) ++ [(V', false)])}
    {A₀ : CouponColour (UnrolledWeightModule r) [(V', true), (V, true)] (loopEnds r J')}
    {A₀' : CouponColour (UnrolledWeightModule r) [(V, false), (V', false)]
      (dualEnds (loopEnds r J'))}
    (hB : (Generator.coupon B.lower : Generator _ (CouponColour (UnrolledWeightModule r))) =
      .coupon B₀)
    (hB' : (Generator.coupon B.lowerMirror : Generator _ (CouponColour (UnrolledWeightModule r))) =
      .coupon B₀')
    (hA : (Generator.coupon B.upper : Generator _ (CouponColour (UnrolledWeightModule r))) =
      .coupon A₀)
    (hA' : (Generator.coupon B.upperMirror : Generator _ (CouponColour (UnrolledWeightModule r))) =
      .coupon A₀')
    (M : WeightDiagram v v)
    {mid : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hmid : IsPath (Colouring.rowEnds C.lowerEnds) mid (Colouring.rowEnds C.lowerEnds))
    (hM : mid = M.slices.map (Slice.whisker · ((V', true) :: (V, true) :: loopEnds r J)
      (dualEnds v ++ (dualEnds (loopEnds r J) ++ [(V, false), (V', false)]))))
    (Ω : Fin l.genus → UnrolledWeightModule r →₀ ℂ) {x : ℂ}
    (h : IsExtendedRenormalizedValue
      (fun c => network true V' V
        (bottomNetwork (x := (V', true)) (y := (V, true)) J B₀ B₀' M
          ((c ∘ Fin.castAdd _) ∘ Fin.castAdd 1))
        ((c ∘ Fin.castAdd _) (Fin.natAdd _ 0))
        (topNetwork (x := (V', true)) (y := (V, true)) J' A₀ A₀' (c ∘ Fin.natAdd _)))
      (Fin.append (Fin.append
        (fun i => Ω ((holes l 0 l.pair)[i.1]'(by subst hJ; simpa using i.2)))
        fun _ : Fin 1 => Ω ⟨l.pair, l.pair_lt⟩)
        fun i => Ω ((holes l (l.pair + 1) l.genus)[i.1]'(by subst hJ'; simpa using i.2))) x) :
    IsExtendedRenormalizedValue
      (fun c => ⟨word (C.withCircles c) (B.withCircles c) mid,
        isPath_word (C.withCircles c) (B.withCircles c) hmid⟩) Ω x := by
  classical
  subst hv hJ hJ'
  let p : Fin l.genus := ⟨l.pair, l.pair_lt⟩
  let H₀ : List (Fin l.genus) := holes l 0 l.pair
  let H₁ : List (Fin l.genus) := holes l (l.pair + 1) l.genus
  let idx₀ : Fin ((H₀.map j).map (highestWeightModule r)).length → Fin l.genus :=
    fun k => H₀[k.1]'(by simpa using k.2)
  let idx₁ : Fin ((H₁.map j).map (highestWeightModule r)).length → Fin l.genus :=
    fun k => H₁[k.1]'(by simpa using k.2)
  let idx := Fin.append (Fin.append idx₀ fun _ : Fin 1 => p) idx₁
  have hidx : Function.Bijective idx := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun i => ?_, ?_⟩
    · rcases lt_trichotomy i.1 l.pair with h | h | h
      · obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1
          (show i ∈ H₀ from mem_holes.2 ⟨Nat.zero_le _, h⟩)
        exact ⟨Fin.castAdd _ (Fin.castAdd 1 ⟨k, by simpa using hk⟩),
          (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans e)⟩
      · exact ⟨Fin.castAdd _ (Fin.natAdd _ 0), by simp [idx, p, Fin.ext_iff, h]⟩
      · obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1
          (show i ∈ H₁ from mem_holes.2 ⟨h, i.2⟩)
        exact ⟨Fin.natAdd _ ⟨k, by simpa using hk⟩, (Fin.append_right _ _ _).trans e⟩
    · have := l.pair_lt
      simp [H₀, H₁, length_holes, length_holes this.le]
      omega
  let e := Equiv.ofBijective idx hidx
  refine isExtendedRenormalizedValue_reindex e ?_
  convert h using 1
  · funext c
    refine SlicedTangle.ext ?_
    set C' := C.withCircles (c ∘ e.symm) with hC'
    let Lf : Fin l.genus → UnrolledWeightModule r := fun i => highestWeightModule r (j i)
    have hsym : ∀ k, (c ∘ e.symm) (idx k) = c k := fun k =>
      congrArg c (e.symm_apply_apply k)
    have hloop' : ∀ i : Fin l.genus, i.1 ≠ l.pair → C'.left i = (Lf i, false) := hloop
    have e₀ : C'.legPairs (holes l 0 l.pair) = loopEnds r ((holes l 0 l.pair).map j) :=
      legPairs_eq_loopEnds C' fun i hi => ⟨(mem_holes.1 hi).2.ne, hloop i (mem_holes.1 hi).2.ne⟩
    have e₁ : C'.legPairs H₁ = loopEnds r (H₁.map j) :=
      legPairs_eq_loopEnds C' fun i hi =>
        have hi' : i.1 ≠ l.pair := by have := (mem_holes.1 hi).1; omega
        ⟨hi', hloop i hi'⟩
    have hP : C'.legPairs (holes l l.pair (l.pair + 1)) = [(V', true), (V, true)] := by
      rw [holes_succ le_rfl l.pair_lt, holes_eq_nil le_rfl]
      simp [Colouring.legPairs, Colouring.legEnd, C', Colouring.withCircles, hx, hy]
    have hH : C'.legPairs (holes l 0 (l.pair + 1)) =
        [(V', true), (V, true)] ++ loopEnds r (H₀.map j) := by
      rw [holes_succ (Nat.zero_le _) l.pair_lt, ← e₀]
      simp [Colouring.legPairs, Colouring.legEnd, C', Colouring.withCircles, hx, hy]
    have hcirc : circleWord (Coupon := CouponColour (UnrolledWeightModule r)) C' p [] =
        (encirclingWord true [(V, true), (V, false)] (C'.circle p)).map (Slice.whisker ·
          [(V', true)] [(V', false)]) := by
      simp [circleWord, p, C', Colouring.withCircles, Colouring.legEnd, Colouring.mirrorEnds,
        hx, hy, TangleEnd.flip]
    have hp : C'.circle p = (c ∘ Fin.castAdd _) (Fin.natAdd _ 0) :=
      (congrArg (c ∘ e.symm) ((Fin.append_left _ _ _).trans (Fin.append_right _ _ _))).symm.trans
        (hsym (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1))))
    -- the maxima of the points and the handles under the pair
    have hloop₀ : ∀ R, M.slices.map (Slice.whisker · ((V', true) :: (V, true) ::
          loopEnds r (H₀.map j)) (dualEnds (List.ofFn C.point) ++
            (dualEnds (loopEnds r (H₀.map j)) ++ [(V, false), (V', false)]))) ++
          (pointCaps C' l.points ++ (handlesWord C' 0 (l.pair + 1) l.pair ++ R)) =
        (loopsClosure true ((M.whiskerRight (dualEnds (List.ofFn C.point))).comp
          (nestedMaxima (List.ofFn C.point))) ((H₀.map j).map (highestWeightModule r))
          ((c ∘ Fin.castAdd _) ∘ Fin.castAdd 1)).slices.map (Slice.whisker ·
            [(V', true), (V, true)] [(V, false), (V', false)]) ++ R := by
      intro R
      have hm : Colouring.mirrorEnds [(V', true), (V, true)] = [(V, false), (V', false)] := rfl
      rw [← hm, ← hP, map_whisker_loopsClosure C' Lf _ (top := l.pair + 1) l.pair_lt l.pair
        (Nat.zero_le _) (Nat.le_succ _) (fun i _ h => ⟨h.ne, hloop' i h.ne⟩) H₀ rfl _
        (List.map_map.trans rfl) _ fun k hk =>
          (hsym (Fin.castAdd _ (Fin.castAdd 1 ⟨k, by simpa using hk⟩))).symm.trans
            (congrArg (c ∘ e.symm) ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _))),
        pointCaps_eq C' _ le_rfl, hP, hH, List.take_of_length_le (by simp)]
      simp [e₀, H₀, show C'.point = C.point from rfl, SlicedTangle.comp, SlicedTangle.whiskerRight,
        nestedMaxima, Slice.whisker, Colouring.mirrorEnds_eq_dualEnds, Function.comp_def,
        TangleEnd.flip]
    -- the handles over the pair
    have hloop₁ : handlesWord C' (l.pair + 1) l.genus l.genus =
        (loopsClosure true (SlicedTangle.id []) ((H₁.map j).map (highestWeightModule r))
          (c ∘ Fin.natAdd _)).slices := by
      have w₁ := map_whisker_loopsClosure C' Lf (SlicedTangle.id []) (top := l.genus) le_rfl
        l.genus l.pair_lt le_rfl (fun i h _ => ⟨by omega, hloop' i (by omega)⟩) H₁ rfl _
        (List.map_map.trans rfl) (c ∘ Fin.natAdd _) fun k hk =>
          (hsym (Fin.natAdd _ ⟨k, by simpa using hk⟩)).symm.trans
            (congrArg (c ∘ e.symm) (Fin.append_right _ _ _))
      simp only [holes_eq_nil le_rfl, SlicedTangle.slices_id, List.map_nil, List.nil_append,
        Colouring.legPairs, List.flatMap_nil, Colouring.mirrorEnds, List.reverse_nil,
        Slice.whisker_nil, List.map_id'] at w₁
      exact w₁.symm
    have hlow : C'.lowerEnds =
        (V', true) :: (V, true) :: (loopEnds r (H₀.map j) ++ List.ofFn C.point) := by
      rw [C'.lowerEnds_eq, Colouring.pointRow, List.take_of_length_le (by simp), hH]
      simp [C', Colouring.withCircles]
    have hmid' : Colouring.mirrorEnds C'.middleEnds = [(V, false), (V', false)] := by
      rw [C'.middleEnds_eq, hP]; rfl
    have hup : C'.upperEnds = loopEnds r (H₁.map j) := C'.upperEnds_eq.trans e₁
    simp only [word, hM, List.append_assoc]
    rw [hloop₀, hloop₁, hcirc, hp]
    simp [network, bottomNetwork, topNetwork, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, SlicedTangle.ofGenerator, encircling,
      Boxes.withCircles, Slice.whisker, Function.comp_def, TangleEnd.flip]
    exact ⟨hB, ⟨hlow, hB'⟩, congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl (congrArg₂ List.cons
      (Slice.ext rfl hA hmid') (congrArg₂ List.cons (Slice.ext hup hA' rfl) rfl)))⟩
  · have hcomp : ∀ {i₀ i₁ i₂ : ℕ} (f : Fin i₀ → Fin l.genus) (g : Fin i₁ → Fin l.genus)
        (g' : Fin i₂ → Fin l.genus),
        Fin.append (Fin.append (Ω ∘ f) (Ω ∘ g)) (Ω ∘ g') = Ω ∘ Fin.append (Fin.append f g) g' := by
      intros
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
      · simp
    exact (hcomp idx₀ (fun _ => p) idx₁).symm

end Canon.JohnsonModel

end
