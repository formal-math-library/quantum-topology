/-
Tests for the closure of a string link.
-/
import Canon.Tangle.StringLinkClosure
import Canon.Lemmas.Aarhus.StraightStrand
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Tangle.Closure.CoplanarLinking
import Canon.Lemmas.Tangle.Closure.ClaspClosure
import Canon.Lemmas.Aarhus.Closure.Direction
import Canon.Lemmas.Aarhus.Closure.Unique
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for the closure of a string link

* The straight strand closes to the unknot, given by the round circle or by the hump.
* A closure is kept by an isotopy of the link and by a fixed-end isotopy of the string link.
* Every string link has a closure, and every link is the closure of a string link.
* Closures of one string link are isotopic, so the straight strand closes to unknots alone.
* The closure has the direction of the strands: a knot that is not isotopic to its reverse runs
  down the strand of a string link, and its reverse is no closure of it.
* The empty string link closes to the empty link.
* A tangle that is no string link has no closure: a strand in a box of width two, and a tangle
  whose strand runs upwards.
* Two straight strands do not close to the Hopf link; a clasp of two strands does. Beside a
  third strand the closure of the clasp keeps the numbering of the strands.
-/

noncomputable section

open scoped Manifold
open Set

namespace TangleB

namespace StringLinkClosureSanity

/-- The straight strand closes to the hump. -/
theorem straightStrand_closesTo_hump : Aarhus.straightStrand.ClosesTo Kontsevich.hump :=
  Aarhus.straightStrand_closesTo

/-- A link isotopic to a closure is a closure. -/
theorem closesTo_of_isotopicB {n : ℕ} {T : TangleB n 0}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L'.IsotopicB L)
    (hL : T.ClosesTo L) : T.ClosesTo L' := by
  obtain ⟨hp, T', K, hT, ho, hK, hf⟩ := hL
  exact ⟨hp, T', K, hT, ho, h.trans hK, hf⟩

/-- The straight strand closes to the round circle. -/
theorem straightStrand_closesTo_unknot : Aarhus.straightStrand.ClosesTo Knot.unknot :=
  closesTo_of_isotopicB Kontsevich.Invariance.unknot_isotopic_hump straightStrand_closesTo_hump

/-- String links related by a fixed-end isotopy that keeps the numbering have the same closures. -/
theorem closesTo_of_fixedEndIsotopic {n : ℕ} {T T₂ : TangleB n 0}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : T₂.FixedEndIsotopic T)
    (h0 : ∀ i, T.arc i 0 = T₂.arc i 0)
    {p : Fin n → ℝ} (hp : T₂.IsStringLink p) (hL : T.ClosesTo L) : T₂.ClosesTo L := by
  obtain ⟨-, T', K, hT, ho, hK, hf⟩ := hL
  exact ⟨⟨p, hp⟩, T', K, h.trans hT, fun i => (ho i).trans (h0 i), hK, hf⟩

/-- Some string link on one strand has a closure. -/
theorem exists_closesTo : ∃ (T : TangleB 1 0) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
    T.ClosesTo L :=
  ⟨Aarhus.straightStrand, Knot.unknot, straightStrand_closesTo_unknot⟩

/-- The tangle without strands in the unit box. -/
def emptyStringLink : TangleB 0 0 :=
  verticalStrands 1 1 one_pos one_pos (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

/-- The empty string link closes to the empty link. -/
theorem emptyStringLink_closesTo (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    emptyStringLink.ClosesTo L :=
  ⟨⟨fun i => i.elim0, rfl, fun i => i.elim0⟩, emptyStringLink, L,
    FixedEndIsotopic.refl _, fun i => i.elim0, ⟨fun _ => L, fun i => i.elim0, rfl, rfl⟩, fun i => i.elim0⟩

/-- The straight strand in a box of width two. -/
def wideStrand : TangleB 1 0 :=
  verticalStrands 2 1 two_pos one_pos (fun _ => 1) (fun i j _ => Subsingleton.elim i j)
    (fun _ => by norm_num)

/-- A tangle in a box of width two has no closure. -/
theorem wideStrand_not_closesTo (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ wideStrand.ClosesTo L := fun ⟨⟨_, hw, _⟩, _⟩ => by
  norm_num [wideStrand, verticalStrands, ofStrands] at hw

/-- Without strands too, the box of a string link has width one. -/
theorem not_closesTo_of_width_ne_one {n : ℕ} {T : TangleB n 0} (h : T.width ≠ 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ¬ T.ClosesTo L :=
  fun ⟨⟨_, hw, _⟩, _⟩ => h hw

/-- A tangle whose strand does not run from the top to the bottom has no closure. -/
theorem not_closesTo_of_upwards {T : TangleB 1 0} (x : ℝ) (h0 : T.arc 0 0 = (x, 0, 0))
    (hh : 0 < T.height) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ T.ClosesTo L := fun ⟨⟨p, _, hp⟩, _⟩ => by
  have h := (hp 0).1
  rw [h0] at h
  exact hh.ne (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h)

/-- Two straight strands in the plane of projection. -/
def twoStraightStrands : TangleB 2 0 :=
  verticalStrands 1 1 one_pos one_pos ![1 / 3, 2 / 3]
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
    (fun i => by fin_cases i <;> norm_num)

/-- Two straight strands do not close to the Hopf link: the returning arcs stay in the plane of
projection, so they make no crossing. -/
theorem twoStraightStrands_not_closesTo_hopfLink :
    ¬ twoStraightStrands.ClosesTo Knot.hopfLink := fun h => by
  have h0 := h.linkingNumber_eq_zero_of_coplanar (fun i s _ => by
    simp [twoStraightStrands, verticalStrands_arc]) 0 1
  rw [Knot.Link.linkingNumber_hopfLink (by decide)] at h0
  norm_num at h0

/-- A clasp of two strands closes to the Hopf link. -/
theorem clasp_closesTo_hopfLink : (ClaspLoops.clasp Fin.castSuccEmb).ClosesTo Knot.hopfLink :=
  ClaspLoops.clasp_closesTo_hopfLink

/-- A clasp of the first two of three strands closes to three loops of which only the first two
are linked. -/
theorem clasp_closesTo_loops :
    (ClaspLoops.clasp (Function.Embedding.refl (Fin 3))).ClosesTo ClaspLoops.loops :=
  closesTo_of_isotopicB (Knot.Link.IsotopicB.refl _) (ClaspLoops.clasp_closesTo _)

/-- The numbering of the strands is felt: these loops with the first and the third exchanged
are no closure of that clasp. -/
theorem not_clasp_closesTo_swap :
    ¬ (ClaspLoops.clasp (Function.Embedding.refl (Fin 3))).ClosesTo
        (ClaspLoops.loops.reindex (Equiv.swap 0 2)) :=
  ClaspLoops.not_clasp_closesTo_swap

/-- The closure is unique: two closures of a string link are isotopic. -/
theorem closesTo_unique {n : ℕ} {T : TangleB n 0}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : T.ClosesTo L)
    (hL' : T.ClosesTo L') : L.IsotopicB L' :=
  hL.isotopicB hL'

/-- So the straight strand closes to no knot that is not isotopic to the unknot. -/
theorem isotopicB_unknot_of_straightStrand_closesTo
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Aarhus.straightStrand.ClosesTo L) :
    L.IsotopicB Knot.unknot :=
  h.isotopicB straightStrand_closesTo_unknot

/-- Every string link has a closure. -/
theorem exists_closesTo_of_isStringLink {n : ℕ} {T : TangleB n 0} {p : Fin n → ℝ}
    (hT : T.IsStringLink p) : ∃ L, T.ClosesTo L :=
  hT.exists_closesTo

/-- Every link is the closure of a string link. -/
theorem exists_stringLink_closesTo {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ∃ T : TangleB n 0, T.ClosesTo L :=
  let ⟨T, _, hT⟩ := exists_isMorse_closesTo L
  ⟨T, hT⟩

/-- The closure has the direction of the strands: some knot runs down the strand of a string link
and returns in the plane of projection outside the box, and its reverse is no closure of this
string link. -/
theorem exists_not_closesTo_reverse :
    ∃ (T : TangleB 1 0) (p : Fin 1 → ℝ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      T.IsStringLink p ∧ (∀ s ∈ Icc (0 : ℝ) 1, K 0 (Real.pi * s) = toSpace (T.arc 0 s)) ∧
      (∀ t ∈ Ioo Real.pi (2 * Real.pi), K 0 t 1 = 0 ∧
        ¬(K 0 t 0 ∈ Icc 0 T.width ∧ K 0 t 2 ∈ Icc 0 T.height)) ∧
      ¬ T.ClosesTo K.reverse :=
  TangleB.exists_not_closesTo_reverse

end StringLinkClosureSanity

end TangleB

end
