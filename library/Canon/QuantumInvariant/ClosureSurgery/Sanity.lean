/-
Tests for framed closures of braid words and surgery along them.
-/
import Canon.QuantumInvariant.ClosureSurgery
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureStaircase
import Canon.Lemmas.Braid.ClosureSurgeryOriented
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Braid.FramedClosureVertical
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Manifold3.Models.Standard

/-!
# Tests for `Braid.IsFramedClosure` and `Braid.IsClosureSurgery`

* Every word has a framed closure, and every framed link in the 3-sphere is the framed closure
  of some word; the empty link and the unknot with framing `0` are the framed closures of the
  empty words on no strands and on one strand; the unknot with framing `1` or `-1` is the framed
  closure of `σ₀` or `σ₀⁻¹` on two strands, and the left trefoil with framing `-3` that of
  `σ₀⁻³`.
* In a framed closure the naming `e` is a bijection from the components of the link to the
  cycles of the word; the framings are those of the word (`0` for the empty word, `1` for `σ₀`,
  `-1` for `σ₀⁻¹`, `0` and `0` for the Hopf link `σ₀²`, `3` for the trefoil `σ₀³`); the linking
  numbers of two different components are the entries of the linking matrix of the word at their
  cycles (`1` for the Hopf link `σ₀²`, `-1` for `σ₀⁻²`; for `σ₀²` on three strands `1` between the
  two strands that cross and `0` with the third, which no letter touches); the relation
  is invariant under isotopy with the same framings; forgetting the framing gives a link
  isotopic to the image of a closed braid of the word; two framed closures of a word with the
  same naming are isotopic and have the same framings; the framing of a component is its linking
  number with its push-off along the axis of the closed braid; the relation agrees with
  `Braid.IsBlackboardClosure` for links in `ℝ³`.  The unknot with a wrong framing, a link
  with a wrong number of components and the left trefoil are not framed closures of the empty
  word on one strand.
* Surgery along the empty closed braid gives exactly the oriented manifolds diffeomorphic to the
  3-sphere; surgery along `σ₀` or `σ₀⁻¹` on two strands gives the 3-sphere, and surgery along the
  empty word on one strand gives `S¹ × S²`, which is not obtained along the empty closed braid; a
  manifold obtained by surgery along a closed braid is not empty, compact, connected and of
  dimension 3; the relation is invariant under diffeomorphisms that keep the orientation, also
  between manifolds over different model spaces: `S¹ × S²` charted over `ℝ³` is obtained along
  the empty word on one strand.
* The orientation of the result is part of the relation: the lens space `L(4, 1)` is obtained
  along `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands with the orientation that comes from the 3-sphere
  and not with the opposite one.
-/

namespace Braid

open scoped Manifold ContDiff

open ReshetikhinTuraev ClosedBraid

section Framed

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → Component w}

/-- Every word has a framed closure: its closed braid, seen in the 3-sphere, with the framings
on the diagonal of its linking matrix. -/
theorem exists_isFramedClosure (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (e : Fin m → Component w), IsFramedClosure w L e :=
  ⟨numCycles (strandPerm w),
    ⟨(closedBraid w (cycleMin (strandPerm w))
      (existsUnique_sameCycle_cycleMin (strandPerm w))).toSphere,
      fun c => linkingMatrix w (Component.mk w (cycleMin (strandPerm w) c))
        (Component.mk w (cycleMin (strandPerm w) c))⟩,
    fun c => Component.mk w (cycleMin (strandPerm w) c), cycleMin (strandPerm w), _,
    isClosedBraidFrom_closedBraid _ _ _, Knot.Link.IsotopicB.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Every framed link in the 3-sphere, with any integers on its components, is the framed
closure of some braid word: by Alexander's theorem the link is isotopic to a closed braid, and
stabilisations of the word add kinks that give every component its integer. -/
theorem exists_isFramedClosure_of_link
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w), IsFramedClosure w L e :=
  L.exists_isFramedClosure

/-- Every framed link without components is the framed closure of the empty word on no
strands. -/
theorem isFramedClosure_empty_link
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (e : Fin 0 → Component ([] : List (Fin (0 - 1) × Bool))) :
    IsFramedClosure ([] : List (Fin (0 - 1) × Bool)) L e :=
  ⟨fun c => c.elim0, closedBraid _ (fun c => c.elim0) fun k => k.elim0,
    isClosedBraidFrom_closedBraid _ _ _, Knot.Link.isotopic_of_zero _ _,
    fun c => c.elim0, fun c => c.elim0⟩

/-- The unknot with framing `0`, seen in the 3-sphere, is the framed closure of the empty word
on one strand. -/
theorem isFramedClosure_unknot_zero :
    IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      ⟨Knot.unknot.toSphere, fun _ => 0⟩ (fun _ => Component.mk [] 0) := by
  obtain ⟨f, hf⟩ := isClosedBraid_nil_unknot
  refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _, fun c => ?_, fun c => ?_⟩
  · rw [Subsingleton.elim (f c) 0]
  · rw [linkingMatrix_nil]
    rfl

/-- In a framed closure the naming `e` is a bijection from the components of the link to the
cycles of the permutation of the word. -/
theorem IsFramedClosure.bijective_naming (h : IsFramedClosure w L e) :
    Function.Bijective e := by
  obtain ⟨f, L₀, ⟨hf, -⟩, -, he, -⟩ := h
  constructor
  · intro c c' hcc
    rw [he c, he c', Component.mk_eq_mk_iff] at hcc
    obtain ⟨c₀, -, huniq⟩ := hf (f c')
    rw [huniq c hcc, huniq c' (Equiv.Perm.SameCycle.refl _ _)]
  · intro k
    obtain ⟨a, rfl⟩ := Component.mk_surjective w k
    obtain ⟨c, hc, -⟩ := hf a
    exact ⟨c, by rw [he c, Component.mk_eq_mk_iff]; exact hc⟩

/-- A framed closure of the empty word has all framings `0`. -/
theorem IsFramedClosure.framing_nil {e : Fin m → Component ([] : List (Fin (n - 1) × Bool))}
    (h : IsFramedClosure ([] : List (Fin (n - 1) × Bool)) L e) (c : Fin m) :
    L.framing c = 0 := by
  obtain ⟨f, L₀, -, -, -, hfr⟩ := h
  rw [hfr c, linkingMatrix_nil]
  rfl

/-- A framed closure of the word `σ₀` on two strands, a diagram of the unknot with one positive
crossing, has the framing `1`. -/
theorem IsFramedClosure.framing_pos_crossing
    {e : Fin m → Component ([(0, true)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true)] : List (Fin (2 - 1) × Bool)) L e) (c : Fin m) :
    L.framing c = 1 := by
  obtain ⟨f, L₀, -, -, -, hfr⟩ := h
  have hl : linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => 1 := by
    decide
  rw [hfr c, hl]
  rfl

/-- A framed closure of the word `σ₀⁻¹` on two strands, a diagram of the unknot with one
negative crossing, has the framing `-1`. -/
theorem IsFramedClosure.framing_neg_crossing
    {e : Fin m → Component ([(0, false)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, false)] : List (Fin (2 - 1) × Bool)) L e) (c : Fin m) :
    L.framing c = -1 := by
  obtain ⟨f, L₀, -, -, -, hfr⟩ := h
  have hl : linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool)) =
      Matrix.of fun _ _ => -1 := by
    decide
  rw [hfr c, hl]
  rfl

/-- The unknot with framing `1` is not the framed closure of the empty word on one strand. -/
theorem not_isFramedClosure_nil_unknot_one
    (e : Fin 1 → Component ([] : List (Fin (1 - 1) × Bool))) :
    ¬ IsFramedClosure ([] : List (Fin (1 - 1) × Bool)) ⟨Knot.unknot.toSphere, fun _ => 1⟩ e :=
  fun h => one_ne_zero (h.framing_nil 0)

/-- A link with two components is not a framed closure of a word on one strand. -/
theorem not_isFramedClosure_two_of_one_strand
    (w : List (Fin (1 - 1) × Bool))
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (e : Fin 2 → Component w) : ¬ IsFramedClosure w L e := by
  intro h
  have h01 : e 0 = e 1 := by
    obtain ⟨a, ha⟩ := Component.mk_surjective w (e 0)
    obtain ⟨b, hb⟩ := Component.mk_surjective w (e 1)
    rw [← ha, ← hb, Subsingleton.elim a b]
  exact absurd (h.bijective_naming.1 h01) (by decide)

/-- Framed closures are invariant under isotopies that keep the labels and the orientations of
the components, the framings being kept. -/
theorem IsFramedClosure.of_isotopic (h : IsFramedClosure w L e)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hiso : L'.toLink.IsotopicB L.toLink) (hfr : L'.framing = L.framing) :
    IsFramedClosure w L' e := by
  obtain ⟨f, L₀, hL₀, hi, he, hf⟩ := h
  exact ⟨f, L₀, hL₀, hiso.trans hi, he, fun c => by rw [hfr, hf c]⟩

/-- Forgetting the framing: the underlying link of a framed closure of `w` is isotopic to the
image in the 3-sphere of a closed braid of `w`, in the sense of `Braid.IsClosedBraid`. -/
theorem IsFramedClosure.exists_isClosedBraid (h : IsFramedClosure w L e) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraid w K ∧ L.toLink.IsotopicB K.toSphere := by
  obtain ⟨f, L₀, hL₀, hi, -, -⟩ := h
  exact ⟨L₀, ⟨f, hL₀⟩, hi⟩

/-- The unknot with framing `1`, seen in the 3-sphere, is the framed closure of the word `σ₀` on
two strands: a real diagram with one positive crossing, which is isotopic to the round circle. -/
theorem isFramedClosure_pos_crossing_unknot :
    IsFramedClosure ([(0, true)] : List (Fin (2 - 1) × Bool))
      ⟨Knot.unknot.toSphere, fun _ => 1⟩ (fun _ => Component.mk [(0, true)] 0) :=
  isFramedClosure_pos_kink

/-- The unknot with framing `-1`, seen in the 3-sphere, is the framed closure of the word `σ₀⁻¹`
on two strands. -/
theorem isFramedClosure_neg_crossing_unknot :
    IsFramedClosure ([(0, false)] : List (Fin (2 - 1) × Bool))
      ⟨Knot.unknot.toSphere, fun _ => -1⟩ (fun _ => Component.mk [(0, false)] 0) :=
  isFramedClosure_neg_kink

/-- The left trefoil with framing `-3`, seen in the 3-sphere, is the framed closure of the word
`σ₀⁻³` on two strands: the blackboard framing of its diagram with three negative crossings. -/
theorem isFramedClosure_inv_cube_leftTrefoil_neg_three :
    IsFramedClosure ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))
      ⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩
      (fun _ => Component.mk [(0, false), (0, false), (0, false)] 0) :=
  isFramedClosure_inv_cube_leftTrefoil

/-- A framed closure of the word `σ₀ σ₀` on two strands, the Hopf link, has the framings `0`:
neither component crosses itself. -/
theorem IsFramedClosure.framing_hopf
    {e : Fin m → Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L e) (c : Fin m) :
    L.framing c = 0 := by
  obtain ⟨f, L₀, -, -, -, hfr⟩ := h
  rw [hfr c]
  generalize e c = q
  revert q
  decide

/-- A framed closure of the word `σ₀ σ₀ σ₀` on two strands, the right trefoil, has the framing
`3`. -/
theorem IsFramedClosure.framing_cube
    {e : Fin m → Component ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L e)
    (c : Fin m) : L.framing c = 3 := by
  obtain ⟨f, L₀, -, -, -, hfr⟩ := h
  rw [hfr c]
  generalize e c = q
  revert q
  decide

/-- In a framed closure the linking numbers, in the 3-sphere, of two different components are
read off the word: the linking number of the components `a` and `b` is the entry of the linking
matrix of the word at the cycles `e a` and `e b`, half the sum of the signs of the crossings
between the strands of the two cycles. -/
theorem IsFramedClosure.sphereLinkingNumber_eq (h : IsFramedClosure w L e) {a b : Fin m}
    (hab : a ≠ b) : L.toLink.sphereLinkingNumber a b = linkingMatrix w (e a) (e b) := by
  have h1 := h.linkingMatrix_apply a b
  change (if a = b then L.framing a else L.toLink.sphereLinkingNumber a b) = _ at h1
  rwa [if_neg hab] at h1

/-- In a framed closure of the word `σ₀ σ₀` on two strands, the Hopf link with two positive
crossings, two different components have the linking number `1` in the 3-sphere: a letter is a
positive crossing of the closed braid. -/
theorem IsFramedClosure.sphereLinkingNumber_hopf
    {e : Fin m → Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L e) {a b : Fin m}
    (hab : a ≠ b) : L.toLink.sphereLinkingNumber a b = 1 := by
  rw [h.sphereLinkingNumber_eq hab]
  have hne : e a ≠ e b := fun heq => hab (h.bijective_naming.1 heq)
  obtain ⟨x, hx⟩ := Component.mk_surjective _ (e a)
  obtain ⟨y, hy⟩ := Component.mk_surjective _ (e b)
  rw [← hx, ← hy] at hne ⊢
  clear hx hy
  revert x y
  decide

/-- In a framed closure of the word `σ₀⁻¹ σ₀⁻¹` on two strands, the Hopf link with two negative
crossings, two different components have the linking number `-1` in the 3-sphere. -/
theorem IsFramedClosure.sphereLinkingNumber_inv_hopf
    {e : Fin m → Component ([(0, false), (0, false)] : List (Fin (2 - 1) × Bool))}
    (h : IsFramedClosure ([(0, false), (0, false)] : List (Fin (2 - 1) × Bool)) L e)
    {a b : Fin m} (hab : a ≠ b) : L.toLink.sphereLinkingNumber a b = -1 := by
  rw [h.sphereLinkingNumber_eq hab]
  have hne : e a ≠ e b := fun heq => hab (h.bijective_naming.1 heq)
  obtain ⟨x, hx⟩ := Component.mk_surjective _ (e a)
  obtain ⟨y, hy⟩ := Component.mk_surjective _ (e b)
  rw [← hx, ← hy] at hne ⊢
  clear hx hy
  revert x y
  decide

/-- In a framed closure of the word `σ₀ σ₀` on three strands, a Hopf link on the slots `0` and
`1` and an unknot on the slot `2`, which no letter touches, the component named by the cycle of
the slot `2` has the linking number `0` with every other component: the strands of the closed
braid lie in the slots of the word, counted from `0`. -/
theorem IsFramedClosure.sphereLinkingNumber_hopf_free
    {e : Fin m → Component ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) L e) {a b : Fin m}
    (hab : a ≠ b) (ha : e a = Component.mk [(0, true), (0, true)] 2) :
    L.toLink.sphereLinkingNumber a b = 0 := by
  rw [h.sphereLinkingNumber_eq hab, ha]
  generalize e b = q
  revert q
  decide

/-- In the same framed closure of `σ₀ σ₀` on three strands the components named by the cycles of
the slots `0` and `1`, the two strands that cross, have the linking number `1`. -/
theorem IsFramedClosure.sphereLinkingNumber_hopf_crossed
    {e : Fin m → Component ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool))}
    (h : IsFramedClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) L e) {a b : Fin m}
    (ha : e a = Component.mk [(0, true), (0, true)] 0)
    (hb : e b = Component.mk [(0, true), (0, true)] 1) :
    L.toLink.sphereLinkingNumber a b = 1 := by
  have hab : a ≠ b := by
    rintro rfl
    rw [ha] at hb
    revert hb
    decide
  rw [h.sphereLinkingNumber_eq hab, ha, hb]
  decide

/-- The left trefoil, with any framing, is not a framed closure of the empty word on one strand,
whose closed braid is the round unknot: the link type matters. -/
theorem not_isFramedClosure_nil_of_leftTrefoil (k : Fin 1 → ℤ)
    (e : Fin 1 → Component ([] : List (Fin (1 - 1) × Bool))) :
    ¬ IsFramedClosure ([] : List (Fin (1 - 1) × Bool)) ⟨Knot.leftTrefoil.toSphere, k⟩ e :=
  not_isFramedClosure_nil_leftTrefoil k e

/-- The framed closure of a word is unique: two framed closures with the same naming of the
components are isotopic, with the labels and the orientations of the components kept, and have
the same framings. -/
theorem IsFramedClosure.isotopic_and_framing_eq (h : IsFramedClosure w L e)
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h' : IsFramedClosure w L' e) : L.toLink.IsotopicB L'.toLink ∧ L.framing = L'.framing :=
  h.isotopic h'

/-- The framing of a framed closure is the blackboard framing: draw the closed braid of the word
around the vertical axis of `ℝ³`, with its component `c` named by the same cycle, and push this
component off a little along the axis; the linking number of the component with its push-off, as
a Gauss integral, is the framing of the component `c` of the framed closure. -/
theorem IsFramedClosure.linkingIntegral_pushoff_eq (h : IsFramedClosure w L e)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {f : Fin m → Fin n}
    (hK : IsClosedBraidFrom w f K.toLink) (hb : ∀ i t, K.framing i t = !₂[0, 0, 1])
    {c : Fin m} (hc : Component.mk w (f c) = e c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun c) (fun t => K.toFun c t + ε • K.framing c t) =
        4 * Real.pi * L.framing c := by
  obtain ⟨f₀, L₀, -, -, -, hfr⟩ := h
  rw [hfr c, ← hc]
  exact hK.exists_pos_linkingIntegral_pushoff_eq (isBlackboard_of_framing_eq hb) c

/-- Two notions of the framed closure of a braid agree. Let `K` be a framed link in `ℝ³`, with a
field of vectors along its components, and let `L` be its image in the 3-sphere, each component
with its self-linking number as an integer. Then `K` is a closure of the braid `β` with the
blackboard framing (`Braid.IsBlackboardClosure`) exactly when `L` is the framed closure of a word
of `β`. -/
theorem isBlackboardClosure_iff_exists_isFramedClosure {β : BraidGroup n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink = K.toLink.toSphere)
    (hK : ∀ c, (K.component c).IsSelfLinkingNumber (L.framing c)) :
    IsBlackboardClosure β K ↔
      ∃ (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
        BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsFramedClosure w L e := by
  constructor
  · rintro ⟨w, K₀, hw, ⟨f, h₀⟩, hb, hiso⟩
    refine ⟨w, fun c => Component.mk w (f c), hw, f, K₀.toLink, h₀, ?_, fun _ => rfl, fun c => ?_⟩
    · rw [hL]
      exact Knot.Link.isotopic_toSphere_iff.2 hiso.toLink.symm
    · obtain ⟨δ₁, hδ₁, e₁⟩ := (hK c).exists_linkingIntegral_pushoff_eq
      obtain ⟨δ₂, hδ₂, e₂⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
      obtain ⟨δ₃, hδ₃, e₃⟩ := h₀.exists_pos_linkingIntegral_pushoff_eq hb c
      have hδ : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      have h := (e₂ _ hδ ((min_le_right _ _).trans (min_le_left _ _)) c).trans
        (e₁ _ hδ (min_le_left _ _))
      rw [e₃ _ hδ ((min_le_right _ _).trans (min_le_right _ _))] at h
      exact Int.cast_injective (mul_left_cancel₀ (by positivity) h.symm)
  · rintro ⟨w, e, rfl, h⟩
    obtain ⟨f, L₀, h₀, -, hiso⟩ := h.exists_isotopicB_upright hL hK
    exact (isBlackboardClosure_upright ⟨f, h₀⟩).of_isotopic hiso.symm

end Framed

section Surgery

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Surgery along the closure of the empty word on no strands, the empty link, gives exactly the
oriented manifolds that are diffeomorphic, with their orientation, to the 3-sphere with its
standard orientation. -/
theorem isClosureSurgery_nil_zero_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) :
    IsClosureSurgery ([] : List (Fin (0 - 1) × Bool)) N o ↔
      (Manifold.sphereOrientation 3).Diffeomorphic o := by
  constructor
  · rintro ⟨m, L, e, hL, hs⟩
    have hm : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact h0
      · obtain ⟨a, -⟩ := Component.mk_surjective _ (e ⟨0, hpos⟩)
        exact a.elim0
    subst hm
    exact (Kirby.isSurgery_fin_zero_iff L o).mp hs
  · intro hd
    exact ⟨0, ⟨(closedBraid ([] : List (Fin (0 - 1) × Bool)) (fun c : Fin 0 => c.elim0)
      fun k => k.elim0).toSphere, fun c => c.elim0⟩, fun c => c.elim0,
      isFramedClosure_empty_link _ _, (Kirby.isSurgery_fin_zero_iff _ o).mpr hd⟩

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
empty word on no strands. -/
theorem isClosureSurgery_empty_link_sphere :
    IsClosureSurgery ([] : List (Fin (0 - 1) × Bool))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨0, ⟨(closedBraid ([] : List (Fin (0 - 1) × Bool)) (fun c : Fin 0 => c.elim0)
    fun k => k.elim0).toSphere, fun c => c.elim0⟩, fun c => c.elim0,
    isFramedClosure_empty_link _ _, Kirby.isSurgery_sphere_of_fin_zero _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A manifold obtained by surgery along a closed braid is obtained by surgery on a framed link
in the 3-sphere with as many components as the word has cycles. -/
theorem IsClosureSurgery.exists_isSurgery (h : IsClosureSurgery w M o) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Fintype.card (Component w)), Kirby.IsSurgery L M o := by
  obtain ⟨m, L, e, hL, hs⟩ := h
  have hm : m = Fintype.card (Component w) := by
    rw [← Fintype.card_fin m]
    exact Fintype.card_of_bijective hL.bijective_naming
  subst hm
  exact ⟨L, hs⟩

/-- A manifold obtained by surgery along a closed braid is not empty. -/
theorem IsClosureSurgery.nonempty_target (h : IsClosureSurgery w M o) : Nonempty M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.nonempty

/-- A manifold obtained by surgery along a closed braid is compact. -/
theorem IsClosureSurgery.compactSpace_target (h : IsClosureSurgery w M o) : CompactSpace M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.compactSpace

/-- A manifold obtained by surgery along a closed braid is connected. -/
theorem IsClosureSurgery.connectedSpace_target (h : IsClosureSurgery w M o) : ConnectedSpace M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.connectedSpace

/-- A manifold obtained by surgery along a closed braid has dimension 3. -/
theorem IsClosureSurgery.finrank_target (h : IsClosureSurgery w M o) : Module.finrank ℝ E = 3 :=
  h.finrank_eq

/-- An empty manifold is not obtained by surgery along a closed braid. -/
theorem not_isClosureSurgery_of_isEmpty [IsEmpty M] : ¬ IsClosureSurgery w M o := fun h =>
  h.nonempty_target.elim isEmptyElim

/-- A manifold that is not compact, such as `ℝ³`, is not obtained by surgery along a closed
braid. -/
theorem not_isClosureSurgery_of_noncompactSpace [NoncompactSpace M] :
    ¬ IsClosureSurgery w M o := fun h =>
  have := h.compactSpace_target
  not_compactSpace_iff.2 ‹NoncompactSpace M› this

/-- Surgery presentations along closed braids pass to oriented manifolds related by a
diffeomorphism that carries one orientation to the other. -/
theorem IsClosureSurgery.of_diffeomorphic_target [IsManifold I ∞ M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} (h : IsClosureSurgery w M o)
    (hd : o.Diffeomorphic o') : IsClosureSurgery w M' o' := by
  obtain ⟨m, L, e, hL, hs⟩ := h
  exact ⟨m, L, e, hL, hs.of_diffeomorphic hd⟩

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
word `σ₀` on two strands, the unknot with framing `1`. -/
theorem isClosureSurgery_pos_crossing_sphere :
    IsClosureSurgery ([(0, true)] : List (Fin (2 - 1) × Bool))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  isClosureSurgery_pos_kink_sphere

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
word `σ₀⁻¹` on two strands, the unknot with framing `-1`. -/
theorem isClosureSurgery_neg_crossing_sphere :
    IsClosureSurgery ([(0, false)] : List (Fin (2 - 1) × Bool))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  isClosureSurgery_neg_kink_sphere

/-- The product `S¹ × S²`, with any orientation, is obtained by surgery along the closure of the
empty word on one strand, the unknot with framing `0`. -/
theorem isClosureSurgery_nil_one_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsClosureSurgery ([] : List (Fin (1 - 1) × Bool))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o :=
  isClosureSurgery_nil_circle_prod_sphere o

/-- The product `S¹ × S²` is not obtained by surgery along the closure of the empty word on no
strands, which gives the 3-sphere: the result depends on the word. -/
theorem not_isClosureSurgery_nil_zero_of_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsClosureSurgery ([] : List (Fin (0 - 1) × Bool))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o :=
  not_isClosureSurgery_nil_zero_circle_prod_sphere o

/-- The product `S¹ × S²` charted over `ℝ³`, with any orientation, is obtained by surgery along
the closure of the empty word on one strand: the relation does not depend on the model space
over which the manifold is charted. -/
theorem isClosureSurgery_nil_one_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsClosureSurgery ([] : List (Fin (1 - 1) × Bool))
      (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o := by
  let Φ : (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯
      Manifold.OverEuclidean 3 Manifold3.CircleSphere :=
    Manifold3.CircleSphere.ofProd.trans
      (Manifold.OverEuclidean.diffeomorph 3 Manifold3.CircleSphere ∞)
  obtain ⟨o₀, ho₀, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by norm_num) o Φ.symm
  exact (isClosureSurgery_nil_circle_prod_sphere o₀).of_diffeomorphic ⟨Φ, ho₀.diffeomorph_symm⟩

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The lens space `L(4, 1)`, with the orientation that comes from the 3-sphere, is obtained by
surgery along the closure of `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands. -/
theorem isClosureSurgery_neg_four_lens :
    IsClosureSurgery ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere] at h
  exact ⟨1, _, _, isFramedClosure_staircase false, h⟩

/-- The orientation matters: the same word does not give the lens space `L(4, 1)` with the
opposite orientation. -/
theorem not_isClosureSurgery_neg_four_lens_neg :
    ¬ IsClosureSurgery ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro h
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    isClosureSurgery_neg_four_lens.exists_homeomorph_contMDiffOn_preservesAt h
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

end Lens

end Surgery

end Braid
