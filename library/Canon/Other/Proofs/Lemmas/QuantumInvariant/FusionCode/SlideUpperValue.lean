import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Rotate
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SlideUpperData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideUpper
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarUnion

/-!
# The value of a code does not see slides of upper circles

Reversing the two circles and moving the starting point of the slid one brings every slide to one
over the right side in the same direction at the start of the list. A slide over a circle without
crossings only renumbers.

## Main results

* `Canon.CrossingCode.IsPlanar.reverseUpper`: reversing an upper circle keeps the code planar;
* `Canon.CrossingCode.categoryValue_slideUpper`: an upper circle slid over another.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

namespace StringNet.PlanarWords

variable {κ : Type*}

/-- Changing the directions of some edges keeps a collection planar. -/
theorem IsPlanar.reverseEdges {W : List (List (TangleEnd κ))} (h : IsPlanar W) (rev : κ → Bool) :
    IsPlanar (W.map fun w => w.map fun a => (a.1, a.2 ^^ rev a.1)) := by
  set g : TangleEnd κ → TangleEnd κ := fun a => (a.1, a.2 ^^ rev a.1) with hg
  have hgg : ∀ a, g (g a) = a := fun a => by simp [g]
  have hflip : ∀ a, g a.flip = (g a).flip := fun a => by simp [g, TangleEnd.flip]
  have hflat : (W.map fun w => w.map g).flatten = W.flatten.map g := List.map_flatten.symm
  show IsPlanar (W.map fun w => w.map g)
  refine ⟨?_, fun a ha => ?_, fun E hE => ?_⟩
  · rw [hflat]; exact h.nodup.map (Function.Involutive.injective hgg)
  · rw [hflat, List.mem_map] at ha ⊢
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b.flip, h.flip_mem b hb, hflip b⟩
  have hpar : ∀ w : List (TangleEnd κ), parity E (w.map g) = parity E w := fun w => by
    simp only [parity, List.map_map]; rfl
  obtain ⟨c, h1, h2⟩ := h.exists_colour E fun w hw => by
    rw [← hpar]; exact hE _ (List.mem_map.2 ⟨w, hw, rfl⟩)
  refine ⟨c ∘ g, fun a ha => ?_, fun w hw => ?_⟩
  · rw [hflat, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [Function.comp_apply, Function.comp_apply, ← hflip, hgg, hgg]
    exact h1 b hb
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨x, hx⟩ := h2 w hw'
    have key : ∀ (w : List (TangleEnd κ)) (x y : Bool),
        Follows E c x w y → Follows E (c ∘ g) x (w.map g) y := by
      intro w
      induction w with
      | nil => exact fun x y hxy => hxy
      | cons a w ih =>
        intro x y hxy
        refine ⟨by simpa [hgg, g] using hxy.1, ?_⟩
        simpa [hgg] using ih _ _ hxy.2
    exact ⟨x, key w x x hx⟩

end StringNet.PlanarWords

namespace CrossingCode

variable {g g' n n₁ : ℕ}

/-- Reversing an upper circle only changes the names of the side ends, so it keeps the code
planar. -/
theorem IsPlanar.reverseUpper {c : CrossingCode g g' n} (h : c.IsPlanar) (hc : c.IsSimple)
    (i : Fin g) : (c.reverseUpper i).IsPlanar := by
  have h' := (StringNet.PlanarWords.IsPlanar.reverseEdges h fun p => decide (p ∈ c.upper i)).map
    (c.upper i).formPerm.injective
  refine (congrArg StringNet.PlanarWords.IsPlanar ?_).mp h'
  simp only [sideWords, List.map_flatMap, List.map_cons, List.map_nil]
  refine List.flatMap_congr fun j _ => ?_
  have hw : ∀ left, ((c.sideWord j left).map fun a => (a.1, a.2 ^^ decide (a.1 ∈ c.upper i))).map
      (fun a => ((c.upper i).formPerm a.1, a.2)) = (c.reverseUpper i).sideWord j left :=
          fun left => by
    simp only [sideWord, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]
    rw [← hc.sideEnd_reverseUpper i left p]
    refine Prod.ext rfl (congrArg _ ?_)
    have hq : (c.sideEnd left p).1 ∈ c.upper i ↔ p ∈ c.upper i := by
      cases hb : (left == c.isPositive p)
      · simp only [sideEnd, hb, cond_false]
        obtain ⟨i', h1, h2⟩ := hc.exists_mem_upper_nextUpper (c.nextUpper.symm p)
        rw [Equiv.apply_symm_apply] at h2
        exact ⟨fun hm => (hc.existsUnique_upper _).unique h1 hm ▸ h2,
          fun hm => (hc.existsUnique_upper _).unique h2 hm ▸ h1⟩
      · simp [sideEnd, hb]
    simp only [hq]
  rw [hw true, hw false]

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} [Fintype ι] [DecidableEq ι] {J : ι → C} {c : CrossingCode g g' n}
  {c₁ : CrossingCode g g' n₁}

/-- A slide over the right side of a circle with crossings, in its direction, keeps the value. -/
theorem categoryValue_slideUpper_right (hJ : IsCompleteSimpleFamily k J) {r j : Fin g}
    {old mate : Fin n → Fin n₁} {u v : List (Fin n)} (h : c.IsSimple) (hc : c.IsPlanar)
    (h₁ : c₁.IsPlanar) (hrj : r ≠ j) (hne : c.upper j ≠ [])
    (hbij : Function.Bijective (Sum.elim old fun p : {p // p ∈ c.upper j} => mate p))
    (hr : c.upper r = u ++ v)
    (hu : ∀ i, c₁.lower i =
      (c.lower i).flatMap (withCopy old mate c.isPositive (c.upper j) false))
    (hlr : c₁.upper r = u.map old ++ ((c.upper j).map mate ++ v.map old))
    (hl : ∀ i, i ≠ r → c₁.upper i = (c.upper i).map old)
    (hold : ∀ p, c₁.isPositive (old p) = c.isPositive p)
    (hmate : ∀ p ∈ c.upper j, c₁.isPositive (mate p) = c.isPositive p) :
    c₁.categoryValue k J = c.categoryValue k J := by
  have hs₁ : c₁.IsSimple := (IsSlide.isSimple (c := c.swap) (c₁ := c₁.swap)
      ⟨r, j, false, false, old,
    mate, u, v, hrj, hbij, hr, hu, by simpa [CrossingCode.swap] using hlr, hl, hold,
    fun p hp => by simpa [CrossingCode.swap] using hmate p hp⟩ h.swap).swap
  let c' : CrossingCode g g' n := { c with upper := Function.update c.upper r (v ++ u) }
  let c₁' : CrossingCode g g' n₁ := { c₁ with
    upper := Function.update c₁.upper r ((c.upper j).map mate ++ (v ++ u).map old) }
  have el : ∀ i, c.upper i ~r c'.upper i := fun i => by
    rcases eq_or_ne i r with rfl | hi
    · simpa [c', hr] using List.isRotated_append
    · simp [c', hi, List.IsRotated.refl]
  have el₁ : ∀ i, c₁.upper i ~r c₁'.upper i := fun i => by
    rcases eq_or_ne i r with rfl | hi
    · simpa [c₁', hlr] using
        List.isRotated_append (l := u.map old) (l' := (c.upper j).map mate ++ v.map old)
    · simp [c₁', hi, List.IsRotated.refl]
  have h' : c'.IsSimple := h.of_isRotated (.refl _) (.refl _) (.refl _)
    (fun i => by simpa using el i) fun i => by simp [c', List.IsRotated.refl]
  have e : c'.categoryValue k J = c.categoryValue k J :=
    categoryValue_eq_of_isRotated k J h (.refl _) (.refl _) (.refl _)
      (fun i => by simpa using el i) (fun i => by simp [c', List.IsRotated.refl]) fun p => rfl
  have e₁ : c₁'.categoryValue k J = c₁.categoryValue k J :=
    categoryValue_eq_of_isRotated k J hs₁ (.refl _) (.refl _) (.refl _)
      (fun i => by simpa using el₁ i) (fun i => by simp [c₁', List.IsRotated.refl]) fun p => rfl
  have hj' : c'.upper j = c.upper j := by simp [c', hrj.symm]
  let d : SlideUpperData c' c₁' :=
    { slid := r
      over := j
      old := old
      mate := mate
      slid_ne_over := hrj
      bijective := by rw [hj']; exact hbij
      lower_eq := fun i => by rw [hj']; exact hu i
      upper_slid := by simp [c₁', c', hrj.symm]
      upper_of_ne := fun i hi => by simp [c₁', c', hi, hl i hi]
      isPositive_old := hold
      isPositive_mate := fun p hp => hmate p (hj' ▸ hp) }
  rw [← e, ← e₁]
  exact d.categoryValue_eq k hJ h' (hc.of_isRotated h el (fun _ => .refl _) rfl)
    (h₁.of_isRotated hs₁ el₁ (fun _ => .refl _) rfl) (hj' ▸ hne)

/-- Sliding an upper circle over another does not change the value. -/
theorem categoryValue_slideUpper (hJ : IsCompleteSimpleFamily k J) (h : c.IsSimple)
    (hc : c.IsPlanar) (h₁ : c₁.IsPlanar) (hs : c.swap.IsSlide c₁.swap) :
    c₁.categoryValue k J = c.categoryValue k J := by
  have hsimple : c₁.IsSimple := (hs.isSimple h.swap).swap
  obtain ⟨r, j, left, rev, old, mate, u, v, hrj, hbij, hr, hu, hlr, hl, hold, hmate⟩ := hs
  change c.upper r = u ++ v at hr
  change ∀ i, c₁.lower i = (c.lower i).flatMap (withCopy old mate c.isPositive (c.upper j) left)
    at hu
  change c₁.upper r = u.map old ++
    ((bif rev then (c.upper j).reverse else c.upper j).map mate ++ v.map old) at hlr
  change ∀ i, i ≠ r → c₁.upper i = (c.upper i).map old at hl
  change ∀ p, c₁.isPositive (old p) = c.isPositive p at hold
  change ∀ p ∈ c.upper j, c₁.isPositive (mate p) = (c.isPositive p ^^ rev) at hmate
  by_cases hne : c.upper j = []
  · -- nothing to slide over: the crossings are renumbered
    have hbij' : Function.Bijective old := by
      refine ⟨fun p q e => Sum.inl_injective (hbij.1 (a₁ := .inl p) (a₂ := .inl q) e), fun x => ?_⟩
      obtain ⟨p | ⟨p, hp⟩, rfl⟩ := hbij.2 x
      · exact ⟨p, rfl⟩
      · exact absurd hp (by simp [CrossingCode.swap, hne])
    refine categoryValue_eq_of_isRotated k J h (Equiv.ofBijective old hbij') (.refl _) (.refl _)
      (fun i => ?_) (fun i => ?_) hold
    · rcases eq_or_ne i r with rfl | hi
      · cases rev <;> simp [hlr, hr, hne, List.IsRotated.refl]
      · simp [hl i hi, List.IsRotated.refl]
    · rw [Equiv.refl_apply, hu i]
      have : ((c.lower i).flatMap (withCopy old mate c.isPositive (c.upper j) left)) =
          (c.lower i).map old := by
        rw [← List.flatMap_pure_eq_map]
        exact List.flatMap_congr fun p _ => by simp [withCopy, hne]
      simp [this, List.IsRotated.refl]
  -- slides over the right side, in either direction
  have key : ∀ {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} (rev : Bool)
      (u v : List (Fin n)), c.IsSimple → c₁.IsSimple → c.IsPlanar → c₁.IsPlanar →
      c.upper j ≠ [] →
      Function.Bijective (Sum.elim old fun p : {p // p ∈ c.upper j} => mate p) →
      c.upper r = u ++ v →
      (∀ i, c₁.lower i =
        (c.lower i).flatMap (withCopy old mate c.isPositive (c.upper j) false)) →
      c₁.upper r = u.map old ++
        ((bif rev then (c.upper j).reverse else c.upper j).map mate ++ v.map old) →
      (∀ i, i ≠ r → c₁.upper i = (c.upper i).map old) →
      (∀ p, c₁.isPositive (old p) = c.isPositive p) →
      (∀ p ∈ c.upper j, c₁.isPositive (mate p) = (c.isPositive p ^^ rev)) →
      c₁.categoryValue k J = c.categoryValue k J := by
    intro c c₁ rev u v h hs₁ hc h₁ hne hbij hr hu hlr hl hold hmate
    cases rev
    · exact categoryValue_slideUpper_right k hJ h hc h₁ hrj hne hbij hr hu (by simpa using hlr) hl
        hold fun p hp => by simpa using hmate p hp
    have hinj : ∀ {p q}, old p = old q → p = q := fun e => Sum.inl_injective (hbij.1 e)
    have hnem : ∀ p {q}, q ∈ c.upper j → old p ≠ mate q := fun p q hq e =>
      Sum.inl_ne_inr (hbij.1 (a₁ := .inl p) (a₂ := .inr ⟨q, hq⟩) e)
    have hnot : ∀ p ∈ c.upper j, p ∉ c.upper r := fun p hp hp' =>
      hrj ((h.existsUnique_upper p).unique hp' hp)
    have hold' : ∀ p, old p ∈ c₁.upper r ↔ p ∈ c.upper r := fun p => by
      simp only [hlr, hr, List.mem_append, List.mem_map, cond_true, List.mem_reverse]
      refine ⟨?_, fun h => h.elim (fun h => .inl ⟨p, h, rfl⟩) fun h => .inr (.inr ⟨p, h, rfl⟩)⟩
      rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      exacts [.inl (hinj e ▸ hq), (hnem p hq e.symm).elim, .inr (hinj e ▸ hq)]
    have hmate' : ∀ p ∈ c.upper j, mate p ∈ c₁.upper r := fun p hp => by
      simpa [hlr] using Or.inr (Or.inl ⟨p, hp, rfl⟩)
    rw [← categoryValue_reverseUpper k J hJ h r, ← categoryValue_reverseUpper k J hJ hs₁ r]
    have hj : (c.reverseUpper r).upper j = c.upper j := by
      simp [CrossingCode.reverseUpper, hrj.symm]
    refine categoryValue_slideUpper_right k hJ (h.reverseUpper r) (hc.reverseUpper h r)
      (h₁.reverseUpper hs₁ r) hrj (by rw [hj]; exact hne) (u := v.reverse) (v := u.reverse)
      (by rw [hj]; exact hbij) ?_ (fun i => ?_) ?_ (fun i hi => ?_) (fun p => ?_) fun p hp => ?_
    · simp [CrossingCode.reverseUpper, hr]
    · rw [hj]
      show c₁.lower i = _
      rw [hu i]
      refine List.flatMap_congr fun p _ => ?_
      by_cases hp : p ∈ c.upper j
      · simp [withCopy, hp, CrossingCode.reverseUpper, hnot p hp]
      · simp [withCopy, hp]
    · rw [hj]
      simp [CrossingCode.reverseUpper, hlr, List.map_reverse]
    · simp [CrossingCode.reverseUpper, hi, hl i hi]
    · by_cases hp : p ∈ c.upper r <;> simp [CrossingCode.reverseUpper, hold, hold', hp]
    · rw [hj] at hp
      simp [CrossingCode.reverseUpper, hmate p hp, hmate' p hp, hnot p hp]
  cases left
  · exact key rev u v h hsimple hc h₁ hne hbij hr hu hlr hl hold hmate
  -- the left side is the right side of the reversed circle
  have hinj : ∀ {p q}, old p = old q → p = q := fun e => Sum.inl_injective (hbij.1 e)
  have hold' : ∀ p, old p ∈ c₁.upper j ↔ p ∈ c.upper j := fun p => by
    simp only [hl j hrj.symm, List.mem_map]
    exact ⟨fun ⟨q, hq, e⟩ => hinj e ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  have hmate' : ∀ p ∈ c.upper j, mate p ∉ c₁.upper j := fun p hp hm => by
    rw [hl j hrj.symm, List.mem_map] at hm
    obtain ⟨q, -, e⟩ := hm
    exact Sum.inl_ne_inr (hbij.1 (a₁ := .inl q) (a₂ := .inr ⟨p, hp⟩) e)
  rw [← categoryValue_reverseUpper k J hJ h j, ← categoryValue_reverseUpper k J hJ hsimple j]
  have hj : (c.reverseUpper j).upper j = (c.upper j).reverse := by
    simp [CrossingCode.reverseUpper]
  refine key (!rev) u v (h.reverseUpper j) (hsimple.reverseUpper j) (hc.reverseUpper h j)
    (h₁.reverseUpper hsimple j) (by rw [hj]; simpa using hne) ?_ ?_ (fun i => ?_) ?_
    (fun i hi => ?_) (fun p => ?_) fun p hp => ?_
  · rw [hj]
    convert hbij.comp (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun p => List.mem_reverse (as := c.upper j))).bijective using 1
    funext x
    rcases x with x | x <;> rfl
  · simp [CrossingCode.reverseUpper, hr, hrj]
  · rw [hj]
    show c₁.lower i = _
    rw [hu i]
    refine List.flatMap_congr fun p _ => ?_
    by_cases hp : p ∈ c.upper j
    · cases hb : c.isPositive p <;> simp [withCopy, hp, hb, CrossingCode.reverseUpper]
    · simp [withCopy, hp]
  · rw [hj]
    cases rev <;> simp [CrossingCode.reverseUpper, hlr, hrj]
  · rcases eq_or_ne i j with rfl | hij
    · simp [CrossingCode.reverseUpper, hl i hi, List.map_reverse]
    · simp [CrossingCode.reverseUpper, hl i hi, hij]
  · by_cases hp : p ∈ c.upper j <;> simp [CrossingCode.reverseUpper, hold, hold', hp]
  · rw [hj, List.mem_reverse] at hp
    cases rev <;> simp [CrossingCode.reverseUpper, hmate p hp, hmate' p hp, hp]

end CrossingCode

end Canon
