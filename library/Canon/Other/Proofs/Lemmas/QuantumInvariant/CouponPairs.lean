import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Pairs of coupons joined by nested maxima

Two diagrams side by side whose ends are joined by nested maxima, except an outer pair. When the
second is a morphism with nested minima beside it, the whole straightens to the composite of that
morphism with the first, beside the outer strand.

## Main definitions

* `Canon.SlicedTangle.bottomPair`: two diagrams without lower ends, an outer pair left on top.
* `Canon.SlicedTangle.topPair`: two diagrams with maxima above, an outer pair left below.

## Main results

* `Canon.SlicedTangle.eval_bottomPair_bent`, `Canon.SlicedTangle.eval_topPair_bent`
-/

open CategoryTheory MonoidalCategory

namespace Canon.SlicedTangle

universe v u w w'

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  {x y : TangleEnd κ} {s t : List (TangleEnd κ)}

/-- The diagram of nested maxima. -/
def nestedMaxima (s : List (TangleEnd κ)) : SlicedTangle κ Coupon (s ++ dualEnds s) [] :=
  ⟨capsWord s, isPath_capsWord s⟩

/-- The diagram of nested minima. -/
def nestedMinima (s : List (TangleEnd κ)) : SlicedTangle κ Coupon [] (dualEnds s ++ s) :=
  ⟨cupsWord (dualEnds s), by simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)⟩

/-- `B` with `B'` to its right, `M` on the ends of `B` but the first, and maxima joining all ends
but the outer ones. -/
def bottomPair (B : SlicedTangle κ Coupon [] (x :: s))
    (B' : SlicedTangle κ Coupon [] (dualEnds s ++ [x.flip])) (M : SlicedTangle κ Coupon s s) :
    SlicedTangle κ Coupon [] [x, x.flip] :=
  (B.comp ((B'.whiskerLeft (x :: s)).copy (List.append_nil _)
    (t' := [x] ++ (s ++ (dualEnds s ++ [x.flip]))) (by simp))).comp
    (((M.whiskerRight (dualEnds s ++ [x.flip])).whiskerLeft [x]).comp
      ((((nestedMaxima s).whiskerRight [x.flip]).whiskerLeft [x]).copy (by simp) (by simp)))

/-- A minimum `y` between the outer ends, `A` with `A'` to its right on the four ends, and maxima
joining all their upper ends. -/
def topPair (A : SlicedTangle κ Coupon [x, y] t)
    (A' : SlicedTangle κ Coupon [y.flip, x.flip] (dualEnds t)) :
    SlicedTangle κ Coupon [x, x.flip] [] :=
  ((((ofGenerator (.cup y)).whiskerRight [x.flip]).whiskerLeft [x]).copy
      (s' := [x, x.flip]) rfl (t' := [x, y] ++ [y.flip, x.flip]) rfl).comp
    (((A.whiskerRight [y.flip, x.flip]).comp (A'.whiskerLeft t)).comp (nestedMaxima t))

/-- A diagram above a minimum. -/
def aboveMinimum (g : SlicedTangle κ Coupon [x.flip] s) : SlicedTangle κ Coupon [] (x :: s) :=
  (ofGenerator (.cup x)).comp (g.whiskerLeft [x])

/-- A diagram beside nested minima. -/
def besideMinima (Φ : SlicedTangle κ Coupon s [x.flip]) :
    SlicedTangle κ Coupon [] (dualEnds s ++ [x.flip]) :=
  (nestedMinima s).comp (Φ.whiskerLeft (dualEnds s))

/-- A diagram under a maximum on its last upper end. -/
def underMaximum (g : SlicedTangle κ Coupon [x] (t ++ [y.flip])) :
    SlicedTangle κ Coupon [x, y] t :=
  (g.whiskerRight [y]).comp (((ofGenerator (.cap y.flip)).whiskerLeft t).copy
    (by simp [Generator.src]) (by simp [Generator.tgt]))

/-- A diagram bent by nested minima and closed by a maximum on the right. -/
def bentMaximum (Φ : SlicedTangle κ Coupon (t ++ [y.flip]) [x]) :
    SlicedTangle κ Coupon [y.flip, x.flip] (dualEnds t) :=
  (((nestedMinima t).whiskerRight [y.flip, x.flip]).copy rfl
      (t' := dualEnds t ++ ((t ++ [y.flip]) ++ [x.flip])) (by simp)).comp
    (((Φ.whiskerRight [x.flip]).whiskerLeft (dualEnds t)).comp
      (((ofGenerator (.cap x)).whiskerLeft (dualEnds t)).copy rfl (List.append_nil _)))

/-- The straightening of a bottom pair. -/
theorem wordIsotopic_bottomPair (g : SlicedTangle κ Coupon [x.flip] s)
    (M : SlicedTangle κ Coupon s s) (Φ : SlicedTangle κ Coupon s [x.flip]) :
    WordIsotopic [] [x, x.flip] (bottomPair (aboveMinimum g) (besideMinima Φ) M).slices
      ((ofGenerator (.cup x)).comp ((g.comp (M.comp Φ)).whiskerLeft [x])).slices := by
  have pc : IsPath (Coupon := Coupon) (s ++ dualEnds s)
      (M.slices.map (Slice.whisker · [] (dualEnds s)) ++ capsWord s) [] :=
    (show IsPath _ _ (s ++ dualEnds s) by simpa using M.isPath.whisker [] (dualEnds s)).append
      (isPath_capsWord s)
  have pn : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds s)) (dualEnds s ++ s) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)
  have h₁ := (wordIsotopic_comm pc Φ.isPath []).symm
  have h₂ := (wordIsotopic_comm M.isPath pn []).symm
  have pu : IsPath (Coupon := Coupon) [] (aboveMinimum g).slices ([x] ++ s) :=
    (aboveMinimum g).isPath
  have h₁' := ((h₁.whisker [x] []).cast (s' := [x] ++ (s ++ (dualEnds s ++ s)))
    (t' := [x, x.flip]) (by simp) (by simp)).appendLeft
      (pu.append (by simpa using (pn.whisker ([x] ++ s) [])))
  have pΦ : IsPath (Coupon := Coupon) ([x] ++ s) (Φ.slices.map (Slice.whisker · [x] []))
      [x, x.flip] := by simpa using Φ.isPath.whisker [x] []
  have h₂' := (((h₂.whisker [x] []).cast (s' := [x] ++ s)
    (t' := [x] ++ (s ++ (dualEnds s ++ s))) (by simp) (by simp)).appendRight
      ((show IsPath (Coupon := Coupon) _ ((capsWord s).map (Slice.whisker · [x] s)) ([x] ++ s) by
        simpa using (isPath_capsWord (Coupon := Coupon) s).whisker [x] s).append pΦ)).appendLeft pu
  have z : WordIsotopic (Coupon := Coupon) s s ((cupsWord (dualEnds s)).map
      (Slice.whisker · s []) ++
      (capsWord s).map (Slice.whisker · [] s)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds s)
  have h₃ := (((z.whisker [x] []).cast (s' := [x] ++ s) (t' := [x] ++ s) (by simp)
    (by simp)).appendRight pΦ).appendLeft
      (pu.append (show IsPath (Coupon := Coupon) _ (M.slices.map (Slice.whisker · [x] []))
        ([x] ++ s) by simpa using M.isPath.whisker [x] []))
  simp only [aboveMinimum, bottomPair, besideMinima, nestedMinima, nestedMaxima, comp, copy,
    whiskerLeft, whiskerRight, List.map_nil, List.map_append,
    List.map_map, Function.comp_def, Slice.whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] at h₁' h₂' h₃ ⊢
  exact h₁'.trans (h₂'.trans h₃)

/-- The straightening of a top pair. -/
theorem wordIsotopic_topPair (g : SlicedTangle κ Coupon [x] (t ++ [y.flip]))
    (Φ : SlicedTangle κ Coupon (t ++ [y.flip]) [x]) :
    WordIsotopic [x, x.flip] [] (topPair (underMaximum g) (bentMaximum Φ)).slices
      (((g.comp Φ).whiskerRight [x.flip]).comp (ofGenerator (.cap x))).slices := by
  have py : IsPath (Coupon := Coupon) [] (ofGenerator (.cup y)).slices [y, y.flip] :=
    (ofGenerator (.cup y)).isPath
  have hg := ((wordIsotopic_comm g.isPath py []).symm.whisker [] [x.flip])
  have pn : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds t)) (dualEnds t ++ t) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds t)
  have pA' : IsPath (t ++ [y.flip, x.flip]) ((bentMaximum Φ).slices.map (Slice.whisker · t []))
      (t ++ dualEnds t) := by simpa using (bentMaximum Φ).isPath.whisker t []
  have pt : IsPath (Coupon := Coupon) (t ++ dualEnds t) (capsWord t) [] := isPath_capsWord t
  have pcap : IsPath (Coupon := Coupon) (t ++ [y.flip, y, y.flip, x.flip])
      [⟨t, .cap y.flip, [y.flip, x.flip]⟩] (t ++ [y.flip, x.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (hg.cast (s' := [x, x.flip]) (t' := t ++ [y.flip, y, y.flip, x.flip])
    (by simp) (by simp)).appendRight (pcap.append (pA'.append pt))
  have pg : IsPath (Coupon := Coupon) [x, x.flip] (g.slices.map (Slice.whisker · [] [x.flip]))
      (t ++ [y.flip, x.flip]) := by simpa using g.isPath.whisker [] [x.flip]
  have h₂ := (((wordIsotopic_cup_cap_left (Coupon := Coupon) y.flip t [x.flip]).cast
    (s' := t ++ [y.flip, x.flip]) (t' := t ++ [y.flip, x.flip]) (by simp) (by simp)).appendRight
      (pA'.append pt)).appendLeft pg
  have pΦ : IsPath (Coupon := Coupon) (t ++ [y.flip, x.flip])
      (Φ.slices.map (Slice.whisker · [] [x.flip]) ++ (ofGenerator (.cap x)).slices) [] :=
    (show IsPath _ _ [x, x.flip] by simpa using Φ.isPath.whisker [] [x.flip]).append
      (ofGenerator (.cap x)).isPath
  have h₃ := ((wordIsotopic_comm pt pΦ []).symm.cast
    (s' := t ++ (dualEnds t ++ (t ++ [y.flip, x.flip]))) (t' := []) (by simp) (by simp)).appendLeft
      (pg.append (show IsPath (Coupon := Coupon) _ _ (t ++ (dualEnds t ++ (t ++ [y.flip, x.flip])))
        by simpa using pn.whisker t [y.flip, x.flip]))
  have z : WordIsotopic (Coupon := Coupon) t t ((cupsWord (dualEnds t)).map
      (Slice.whisker · t []) ++
      (capsWord t).map (Slice.whisker · [] t)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds t)
  have h₄ := (((z.whisker [] [y.flip, x.flip]).cast (s' := t ++ [y.flip, x.flip])
    (t' := t ++ [y.flip, x.flip]) (by simp) (by simp)).appendRight pΦ).appendLeft pg
  simp only [topPair, underMaximum, bentMaximum, nestedMinima, nestedMaxima, comp, copy,
    whiskerLeft, whiskerRight, ofGenerator, TangleEnd.flip_flip,
    List.map_cons, List.map_nil, List.map_append,
    List.map_map, Function.comp_def, Slice.whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] at h₁ h₂ h₃ h₄ ⊢
  rw [show (fun z : Slice κ Coupon => (⟨z.left, z.gen, z.right⟩ : Slice κ Coupon)) = _root_.id
    from rfl, List.map_id] at h₃
  exact h₁.trans (h₂.trans (h₃.trans h₄))

section Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {F : κ → C}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}

/-- The value of a bottom pair depends only on the values of its three parts. -/
theorem eval_bottomPair_congr {B C' : SlicedTangle κ Coupon [] (x :: s)}
    {B' D' : SlicedTangle κ Coupon [] (dualEnds s ++ [x.flip])} {M N : SlicedTangle κ Coupon s s}
    (hB : B.eval F G = C'.eval F G) (hB' : B'.eval F G = D'.eval F G)
    (hM : M.eval F G = N.eval F G) :
    (bottomPair B B' M).eval F G = (bottomPair C' D' N).eval F G := by
  simp only [bottomPair, eval_comp, eval_copy, eval_whiskerLeft, eval_whiskerRight, hB, hB', hM]

/-- The value of a top pair depends only on the values of its two parts. -/
theorem eval_topPair_congr {A B : SlicedTangle κ Coupon [x, y] t}
    {A' B' : SlicedTangle κ Coupon [y.flip, x.flip] (dualEnds t)}
    (hA : A.eval F G = B.eval F G) (hA' : A'.eval F G = B'.eval F G) :
    (topPair A A').eval F G = (topPair B B').eval F G := by
  rw [topPair, topPair, eval_comp, eval_comp, eval_comp, eval_comp, eval_comp, eval_comp,
    eval_whiskerRight F G A, eval_whiskerRight F G B,
    eval_whiskerLeft F G t A', eval_whiskerLeft F G t B', hA, hA']

/-- A bottom pair of bent diagrams whose composite is the identity is a minimum. -/
theorem eval_bottomPair_bent (g : SlicedTangle κ Coupon [x.flip] s)
    (M : SlicedTangle κ Coupon s s) (Φ : SlicedTangle κ Coupon s [x.flip])
    (h : g.eval F G ≫ M.eval F G ≫ Φ.eval F G = 𝟙 _) :
    (bottomPair (aboveMinimum g) (besideMinima Φ) M).eval F G =
      (ofGenerator (.cup x) : SlicedTangle κ Coupon [] [x, x.flip]).eval F G := by
  refine (eval_eq_of_equivalent (respectsCouponMoves F G)
    (d' := (ofGenerator (.cup x)).comp ((g.comp (M.comp Φ)).whiskerLeft [x])) ?_).trans ?_
  · obtain ⟨_, _, hw⟩ := wordIsotopic_bottomPair g M Φ
    exact hw
  · have hid : ((g.comp (M.comp Φ)).whiskerLeft [x]).eval F G = 𝟙 _ := by
      rw [eval_whiskerLeft, eval_comp, eval_comp, h]
      simp [padLeft]
    exact (eval_comp F G _ _).trans ((congrArg _ hid).trans (Category.comp_id _))

/-- A top pair of bent diagrams whose composite is the identity is a maximum. -/
theorem eval_topPair_bent (g : SlicedTangle κ Coupon [x] (t ++ [y.flip]))
    (Φ : SlicedTangle κ Coupon (t ++ [y.flip]) [x])
    (h : g.eval F G ≫ Φ.eval F G = 𝟙 _) :
    (topPair (underMaximum g) (bentMaximum Φ)).eval F G =
      (ofGenerator (.cap x) : SlicedTangle κ Coupon [x, x.flip] []).eval F G := by
  refine (eval_eq_of_equivalent (respectsCouponMoves F G)
    (d' := ((g.comp Φ).whiskerRight [x.flip]).comp (ofGenerator (.cap x))) ?_).trans ?_
  · obtain ⟨_, _, hw⟩ := wordIsotopic_topPair g Φ
    exact hw
  · have hid : ((g.comp Φ).whiskerRight [x.flip]).eval F G = 𝟙 _ := by
      rw [eval_whiskerRight, eval_comp, h]
      simp [padRight]
    exact (eval_comp F G _ _).trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _))

end Evaluation

end Canon.SlicedTangle
