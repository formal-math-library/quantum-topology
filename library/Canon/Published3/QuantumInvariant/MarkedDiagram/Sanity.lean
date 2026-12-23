/-
Tests for the surgery formula on a marked diagram.
-/
import Canon.Published3.QuantumInvariant.MarkedDiagram
import Canon.Published3.WRT.SurgeryValue
import Canon.Export.TQFT.LevelConstants
import Canon.Knot.SurgerySignature
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.LinkTrace
import Canon.WRT.Pair.Sanity
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.OrientationChange
import Canon.Lemmas.WRT.SO3PairHopf

/-!
# Tests for the surgery formula on a marked diagram

* The signature is the signature of the surgery link that the diagram draws; linking numbers count,
  link components and the orientation do not.
* The bracket on diagrams without crossings and on the Hopf link, where a surgery component with
  framing `0` kills a strand with the usual colour; its relation to the brackets of the library.
* The number of a pair is the one of which the invariants of 3-manifolds are made; its values for
  links in the 3-sphere, and for surgery circles that give the 3-sphere and `S¹ × S²`.
-/

namespace Published3.MarkedDiagramSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial MarkedDiagram

section Signature

/-- Property. Let the diagram draw a framed link of the 3-sphere with `k + l` components, the first
`k` of which are the surgery components.  Then the signature is that of the framed link formed by
the first `k` components, regarded as a surgery presentation. -/
theorem signature_eq_surgerySignature :
    ∀ (k l : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + l))
      (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool)
      (e : D.Component → Fin (k + l)), WRT.IsFramedDiagramVia D o f e L →
      (∀ a, c a = true ↔ ∃ i : Fin k, e a = Fin.castAdd l i) →
      signature D o f c = Knot.IntFramedLink.surgerySignature
        ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (Fin.castAdd l i)⟩ := by
  intro k l L D o f c e hD hc
  have hlink := WRT.PairSanity.linking_eq_of_isFramedDiagramVia _ D o f e L hD
  obtain ⟨hbij, -, -, -, -, -, -, -, -, hf⟩ := hD
  choose j hj using fun a : {a // c a = true} => (hc a).1 a.2
  have hjb : Function.Bijective j := by
    refine ⟨fun a b hab => Subtype.ext (hbij.injective ?_), fun i => ?_⟩
    · rw [hj, hj, hab]
    · obtain ⟨a, ha⟩ := hbij.surjective (Fin.castAdd l i)
      exact ⟨⟨a, (hc a).2 ⟨i, ha⟩⟩, Fin.castAdd_injective k l ((hj _).symm.trans ha)⟩
  have hM : ((WRT.framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ) = (((L.toLink.sublink (Fin.castAddEmb l)).linkingMatrix
        fun i => L.framing (Fin.castAdd l i)).map (Int.cast : ℤ → ℝ)).submatrix
          (Equiv.ofBijective j hjb) (Equiv.ofBijective j hjb) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.submatrix_apply, WRT.framedLinkingMatrix,
      Knot.Link.linkingMatrix, Matrix.of_apply, Equiv.ofBijective_apply, hjb.injective.eq_iff,
      Subtype.val_inj, Int.cast_inj]
    split_ifs with hab
    · rw [hf, hj]
    · rw [hlink _ _ fun h => hab (Subtype.ext h), hj, hj, Knot.Link.sphereLinkingNumber_sublink]
      rfl
  unfold signature Knot.IntFramedLink.surgerySignature
  rw [hM, Matrix.signature_submatrix_equiv]

/-- Property. The signature does not depend on the orientation of the diagram. -/
theorem signature_orientation (D : PD) (o o' : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) : signature D o' f c = signature D o f c := by
  let E : Matrix {a // c a = true} {a // c a = true} ℝ :=
    Matrix.diagonal fun a => (o.relSign o' a : ℝ)
  have hE : E * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact_mod_cast PD.Orientation.relSign_mul_self o o' (a : D.Component)
  have hM : ((WRT.framedLinkingMatrix D o' f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ) =
        E * (((WRT.framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ) * E) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Matrix.submatrix_apply,
      WRT.framedLinkingMatrix_orientation D o o' f a b]
    push_cast
    ring
  unfold signature Matrix.signature Matrix.posInertia Matrix.negInertia
  rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hE, Matrix.mul_one]

/-- Value. On a diagram without crossings, which draws an unlink, the signature is the number of
surgery circles with positive framing minus the number of those with negative framing. -/
theorem signature_of_numCrossings_eq_zero :
    ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      D.numCrossings = 0 →
      signature D o f c = (Fintype.card {a : {a // c a = true} // 0 < f a} : ℤ) -
        Fintype.card {a : {a // c a = true} // f a < 0} := by
  intro D o f c h0
  unfold signature Matrix.signature
  rw [WRT.posInertia_submatrix_of_numCrossings_eq_zero D o f c h0,
    WRT.negInertia_submatrix_of_numCrossings_eq_zero D o f c h0]

/-- Value. On the Hopf link with framings `a` and `b`, `a b ≤ 0`, the linking matrix has
determinant `a b - 1 < 0`, so the signature is `0`, whatever the signs of `a` and `b`. If only the
first component is a surgery component, the signature is the sign of `a`. -/
theorem signature_hopf :
    ∀ (f : Example.hopfCode.Component → ℤ),
      f (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
        f (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) ≤ 0 →
      signature Example.hopfCode Example.hopfCodeOrientation f (fun _ => true) = 0 ∧
        signature Example.hopfCode Example.hopfCodeOrientation f
            (fun a => decide (a = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
          Int.sign (f (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))) := by
  intro f hf
  constructor
  · obtain ⟨hp, hn⟩ := WRT.inertia_framedLinkingMatrix_hopfCode f (by omega)
    let u : {a : Example.hopfCode.Component // (fun _ => true) a = true} ≃
      Example.hopfCode.Component := Equiv.subtypeUnivEquiv fun _ => rfl
    have h := Matrix.signature_submatrix_equiv u
      ((WRT.framedLinkingMatrix Example.hopfCode Example.hopfCodeOrientation f).map
        (Int.cast : ℤ → ℝ))
    refine h.trans ?_
    unfold Matrix.signature
    rw [hp, hn, sub_self]
  · have hc : ∀ a, decide (a = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = true ↔
        a = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) := fun a => decide_eq_true_iff
    unfold signature Matrix.signature
    rw [WRT.posInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.negInertia_submatrix_of_forall_iff _ _ _ _ hc]
    rcases lt_trichotomy (f (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))) 0 with
      h | h | h
    · rw [if_neg (by omega), if_pos h, Int.sign_eq_neg_one_of_neg h]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), h]
      rfl
    · rw [if_pos h, if_neg (by omega), Int.sign_eq_one_of_pos h]
      rfl

end Signature

section Bracket

variable {R : Type*} [CommRing R]

/-- Value. On a diagram without crossings, which draws an unlink, the bracket is the product of the
brackets of the coloured unknots: a surgery circle with framing `n` contributes
`∑_{i ∈ s} ⟨e_i⟩² μ_i ^ n`, and a link circle with colour `i` and framing `n` contributes
`μ_i ^ n ⟨e_i⟩`, where `μ_i = (-1) ^ i A ^ (i (i + 2))`. -/
theorem bracket_of_numCrossings_eq_zero (A : Rˣ) (s : Finset ℕ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) (m : D.Component → ℕ)
    (h0 : D.numCrossings = 0) :
    bracket A s D o f c m = ∏ a, if c a = true then
        ∑ i ∈ s, (Chebyshev.S R i).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 *
          ((((-1) ^ i * A ^ (i * (i + 2))) ^ f a : Rˣ) : R)
      else ((((-1) ^ m a * A ^ (m a * (m a + 2))) ^ f a : Rˣ) : R) *
        (Chebyshev.S R (m a)).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  unfold bracket
  rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h0, sub_zero]
  split_ifs with hca
  · unfold WRT.twistedColor WRT.twistFactor
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, WRT.neg_sq_sub_inv_sq]
    ring
  · rw [eval_mul, eval_C]
    rfl

/-- Property. If every component has its writhe as framing, no twists are needed: at `s = {0, …,
r - 2}` the surgery components carry the Kirby colour `ω_r` and the link components their
Chebyshev polynomials. -/
theorem bracket_blackboard (A : Rˣ) (r : ℕ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) (m : D.Component → ℕ) (hf : ∀ a, f a = D.linking o a a) :
    bracket A (Finset.range (r - 1)) D o f c m = LinkPoly.multiBracketAt A D fun a =>
      if c a = true then WRT.kirbyColor A r else Chebyshev.S R (m a) := by
  unfold bracket
  congr 1
  funext a
  simp [hf, WRT.twistedColor, WRT.kirbyColor]

/-- Property. At the colours of level `p` the surgery components carry the colour `ω_p`, if their
framings are their writhes. -/
theorem bracket_level (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) (m : D.Component → ℕ) (hf : ∀ a, f a = D.linking o a a) :
    bracket A (WRT.levelColours p) D o f c m = LinkPoly.multiBracketAt A D fun a =>
      if c a = true then Export.levelKirbyColour p A else Chebyshev.S ℂ (m a) := by
  unfold bracket
  congr 1
  funext a
  simp [hf, Export.levelKirbyColour]

/-- Property. With surgery components only, the bracket is the one of the surgery formula of a
closed 3-manifold. -/
theorem bracket_true (A : Rˣ) (s : Finset ℕ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
    (m : D.Component → ℕ) : bracket A s D o f (fun _ => true) m = WRT.colouredSum A s D o f := by
  simp [bracket, WRT.colouredSum]

/-- Property. With link components of colour `1` only, the bracket is the Kauffman state sum of the
diagram, times `-A³` for every full twist by which a framing exceeds the writhe. -/
theorem bracket_false_one (A : Rˣ) (s : Finset ℕ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    bracket A s D o f (fun _ => false) (fun _ => 1) =
      (∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : Rˣ) : R)) * LinkPoly.bracketAt A D := by
  rw [← LinkPoly.multiBracketAt_C_mul_X]
  simp [bracket, WRT.twistFactor]

/-- Property. The bracket of the normalised trace of a banded link, whose components carry the
colours `m a + 1`, is this bracket. -/
theorem traceBracket_eq_bracket (A : Rˣ) (r : ℕ) (D : PD) (o : D.Orientation) {n k : ℕ}
    (lab : D.Component → Fin (n + k)) (f : Fin (n + k) → ℤ) (c : Fin k → ℕ) (m : D.Component → ℕ)
    (hm : ∀ a j, lab a = Fin.natAdd n j → c j = m a + 1) :
    WRT.traceBracket A r D o lab f c =
      bracket A (Finset.range (r - 1)) D o (fun a => f (lab a))
        (fun a => decide ((lab a : ℕ) < n)) m := by
  unfold WRT.traceBracket bracket
  congr 1
  funext a
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ : (∃ i : Fin n, lab a = Fin.castAdd k i) ∨
      ∃ j : Fin k, lab a = Fin.natAdd n j := by
    refine Fin.addCases (motive := fun x => (∃ i : Fin n, x = Fin.castAdd k i) ∨
      ∃ j : Fin k, x = Fin.natAdd n j) (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) _
  · rw [hi, Fin.addCases_left, if_pos (by simp [hi])]
    simp only [hi]
  · rw [hj, Fin.addCases_right, if_neg (by simp [hj]), hm a j hj]
    simp [WRT.bandColor, hj]

open LinkPoly.HomflyExample in
/-- Value. On the Hopf link with the first component for surgery: a link component of colour `0`
does not count, and one of colour `1` is a strand through the surgery circle, at which the surgery
colour is evaluated at `-A⁴ - A⁻⁴`. -/
theorem bracket_hopf (A : Rˣ) (r : ℕ) (f : hopf.Component → ℤ) :
    bracket A (Finset.range (r - 1)) hopf Kirby.flatHopfOrientation f
        (fun a => decide (a = hopf.componentOf (hopfCrossing 0, 0))) (fun _ => 0) =
      WRT.colouredStabilizer A (Finset.range (r - 1)) (f (hopf.componentOf (hopfCrossing 0, 0))) ∧
    bracket A (Finset.range (r - 1)) hopf Kirby.flatHopfOrientation f
        (fun a => decide (a = hopf.componentOf (hopfCrossing 0, 0))) (fun _ => 1) =
      (WRT.twistedColor A (Finset.range (r - 1)) (f (hopf.componentOf (hopfCrossing 0, 0)))).eval
          (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) *
        ((((-A ^ 3) ^ f (hopf.componentOf (hopfCrossing 0, 1)) : Rˣ) : R) *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  have hab : hopf.componentOf (hopfCrossing 0, 1) ≠ hopf.componentOf (hopfCrossing 0, 0) :=
    fun h => hopf_component.1 h.symm
  constructor
  · unfold bracket
    rw [LinkPoly.multiBracketAt_hopf_of_support_subset_zero]
    · simp [hab, Kirby.linking_flatHopfOrientation, WRT.colouredStabilizer, WRT.twistFactor]
    · simp only [hab, decide_false, Bool.false_eq_true, if_false, Nat.cast_zero, Chebyshev.S_zero,
        mul_one]
      exact support_C_subset _
  · unfold bracket
    rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one]
    · simp [hab, Kirby.linking_flatHopfOrientation, WRT.twistFactor]
    · simp only [hab, decide_false, Bool.false_eq_true, if_false, Nat.cast_one, Chebyshev.S_one,
        C_mul_X_eq_monomial]
      exact support_monomial_subset 1 _

open LinkPoly.HomflyExample in
/-- Property of the Kirby colour. At a primitive `4r`-th root of unity, `r ≥ 3`, a surgery circle
with framing `0` kills a strand of colour `1` that passes through it and does not kill the empty
strand. -/
theorem bracket_hopf_eq_zero {K : Type} [Field K] [CharZero K] (A : Kˣ) (r : ℕ) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) (f : hopf.Component → ℤ)
    (hf : f (hopf.componentOf (hopfCrossing 0, 0)) = 0) :
    bracket A (Finset.range (r - 1)) hopf Kirby.flatHopfOrientation f
        (fun a => decide (a = hopf.componentOf (hopfCrossing 0, 0))) (fun _ => 1) = 0 ∧
      bracket A (Finset.range (r - 1)) hopf Kirby.flatHopfOrientation f
        (fun a => decide (a = hopf.componentOf (hopfCrossing 0, 0))) (fun _ => 0) ≠ 0 := by
  obtain ⟨h0, h1⟩ := bracket_hopf A r f
  obtain ⟨-, hsq, -, -⟩ := WRT.BracketSanity.colouredStabilizer_mul K A r (by omega) hA
  rw [h0, h1, hf, WRT.eval_twistedColor_zero_eq_zero A hr hA, zero_mul]
  refine ⟨rfl, fun h => ?_⟩
  rw [h, mul_zero] at hsq
  have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_ne_zero (neg_ne_zero.2 two_ne_zero) hr0 hsq.symm

end Bracket

section PairValue

/-- Property. It is the number of which the invariants of 3-manifolds with a framed link are made.
-/
theorem pairValue_eq_pairDiagramValue (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) :
    pairValue p A D o f c = WRT.pairDiagramValue p A D o f c := by
  simp [pairValue, WRT.pairDiagramValue, Export.levelEta, Export.levelKappa, signature, bracket]

/-- Property. The values of the invariant of a 3-manifold with a framed link in it are these
numbers, for the diagrams that present the pair. -/
theorem isPairValue_iff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M) (Λ : Skein.FramedLink (𝓡 3) M)
    (p : ℕ) (A : ℂˣ) (z : ℂ) : WRT.IsPairValue p A M oM Λ z ↔
      ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
        WRT.IsPairDiagram D o f c M oM Λ ∧ z = pairValue p A D o f c := by
  simp only [pairValue_eq_pairDiagramValue]
  rfl

/-- Property. The values of the invariant, as a function of a framed link in the 3-sphere, are these
numbers for the diagrams of the link in which every component is a surgery component. -/
theorem isSurgeryValue_iff {n : ℕ} (p : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) :
    Published3.WRT.IsSurgeryValue p A L z ↔ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L ∧ z = pairValue p A D o f fun _ => true := by
  simp only [pairValue_eq_pairDiagramValue]
  rfl

/-- Value. A link in the 3-sphere, with no surgery component, has the number `η ⟨L'⟩`: `η` times its
Kauffman bracket. The empty diagram has the number `η`. -/
theorem pairValue_false (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ) :
    pairValue p A D o f (fun _ => false) = Export.levelEta p A *
        ((∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * LinkPoly.bracketAt A D) ∧
      (IsEmpty D.Component → ∀ c, pairValue p A D o f c = Export.levelEta p A) := by
  simp only [pairValue_eq_pairDiagramValue]
  exact ⟨WRT.PairSanity.pairDiagramValue_of_forall_false p A D o f,
    fun h c => WRT.PairSanity.pairDiagramValue_of_isEmpty p A D o f c h⟩

/-- Value. At `p = 2r`, `r ≥ 2`, and a primitive `4r`-th root of unity, a surgery circle with
framing `1` or `-1`, which gives the 3-sphere again, has the number `η` of the empty diagram. -/
theorem pairValue_circle (r : ℕ) (A : ℂˣ) (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (o : LinkPoly.roundCircle.Orientation) :
    pairValue (2 * r) A LinkPoly.roundCircle o (fun _ => ε) (fun _ => true) =
      Export.levelEta (2 * r) A :=
  (pairValue_eq_pairDiagramValue ..).trans
    ((WRT.PairSanity.isPairDiagram_sphere_circle ε o hε).2 r A hr hA)

/-- Value. At an odd `p ≥ 3` and `A = exp (π i / p)` a surgery circle has the number `η` for the
framings `1` and `-1` and the number `1` for the framing `0`, which gives `S¹ × S²`. -/
theorem pairValue_circle_odd (p : ℕ) (hp : Odd p) (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / p)) (o : LinkPoly.roundCircle.Orientation) :
    pairValue p A LinkPoly.roundCircle o (fun _ => 1) (fun _ => true) = Export.levelEta p A ∧
      pairValue p A LinkPoly.roundCircle o (fun _ => -1) (fun _ => true) = Export.levelEta p A ∧
      pairValue p A LinkPoly.roundCircle o (fun _ => 0) (fun _ => true) = 1 := by
  simp only [pairValue_eq_pairDiagramValue]
  refine ⟨((WRT.PairSanity.isPairValue_odd p hp h3 A hA o).1 1 (Or.inl rfl)).2,
    ((WRT.PairSanity.isPairValue_odd p hp h3 A hA o).1 (-1) (Or.inr rfl)).2, ?_⟩
  refine (WRT.PairSanity.pairDiagramValue_circle p A o 0).trans ?_
  rw [← WRT.eta_sq_mul_colouredStabilizer_zero_of_coe_eq hp h3 A hA]
  simp

end PairValue

end Published3.MarkedDiagramSanity
