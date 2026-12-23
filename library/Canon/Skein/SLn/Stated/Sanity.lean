/-
Tests for the SLn skein algebras.
-/
import Canon.Skein.SLn.Stated
import Canon.Lemmas.SLnSkein.RelatorExamples
import Canon.Lemmas.SLnSkein.Stacking
import Canon.Lemmas.SLnSkein.Deformation
import Canon.Lemmas.SLnSkein.WallWord
import Canon.Lemmas.SLnSkein.SmallWebs
import Canon.Lemmas.Skein.SLnSkein.Coefficients
import Canon.Lemmas.Skein.SLnSkein.StateWeight
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Skein.SLn.Relations.Sanity
import Canon.Skein.SLn.Web.Sanity
import Canon.Manifold.Orientation.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the `SLₙ` skein algebras

* Values: the empty web is `1`; the trivial circle of the plane is `(-1)^(n-1) [n]`, that is
  `-(q + q⁻¹)` for `n = 2` and `q² + 1 + q⁻²` for `n = 3`; the trivial arc at the wall of the
  half-plane is `δ c_i`.
* Relations, for `n = 2`: crossing, twist, sink next to source, vertex, arc turning back and
  crossing next to the wall hold on classes, at `q^(1/n) = v²` for stated webs; for `n = 3` the
  six coefficients of a vertex next to a wall.
* Grading: weights of the states give the marking automorphism of the boundary, under which the
  class of every web is an eigenvector.
* Laws: isotopic webs are equal, the product is stacking with the first factor above, and the
  classes of webs span.
* What survives: for `n = 1` every web can be sent to `1`, so neither algebra collapses, and for
  `n ≥ 2` the stated algebra of the half-plane is not zero, at every parameter; for
  `n = 2` over `ℤ/17` the circle of the plane is not `1`, in either algebra; over the interval the
  two states give
  different classes and the products of two webs in the two orders differ.
* Without boundary the stated algebra at `v` is the algebra of closed webs at `v²`.
* Universal property: every assignment that respects isotopy, the relations, the empty web and
  stacking extends to a homomorphism, and closed webs map to stated webs.
-/

noncomputable section

namespace Skein.SLnStatedSanity

open Skein.FramedWeb Skein.WebPicture Skein.SLnRelationsSanity Skein.SLnWebSanity Set
open scoped Manifold ContDiff

variable {R : Type} [CommRing R]

/-- A permutation of one letter has no inversion. -/
theorem invCount_one (σ : Equiv.Perm (Fin 1)) : Garside.Perm.invCount σ = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => by
    simp [Garside.Perm.inversions, Subsingleton.elim x.1 x.2] at hx)

/-- The trivial circle as a closed web. -/
def closedUnknot (n : ℕ) :
    {W : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n // W.IsClosed} :=
  ⟨unknotWeb n, fun _ => rfl⟩

/-- `(-1)^(n-1) [n]` at `p = q^(1/n)`. -/
def circleValue (n : ℕ) (p : Rˣ) : R :=
  (-1) ^ (n - 1) * ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)

theorem mk_empty {n : ℕ} (v p : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v
        (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) = 1 ∧
      SLnSkeinAlgebra.mk planeOr R p
        ⟨(∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n), fun _ => rfl⟩ = 1 :=
  ⟨(RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _),
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)⟩

/-- The trivial circle has the value `(-1)^(n-1) [n]` among the closed webs. -/
theorem closed_circle (n : ℕ) (p : Rˣ) :
    SLnSkeinAlgebra.mk planeOr R p ⟨unknotWeb n, fun _ => rfl⟩ = algebraMap R _ ((-1) ^ (n - 1) *
      ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) := by
  show SLnSkeinAlgebra.mk planeOr R p (closedUnknot n) = algebraMap R _ (circleValue n p)
  have h : slnSkeinRel n planeOr R p
      (Finsupp.linearCombination R (FreeAlgebra.ι R) (Finsupp.single (closedUnknot n) (1 : R) -
        Finsupp.single ⟨∅, fun _ => rfl⟩ (circleValue n p))) 0 := by
    refine .inr (.inl ⟨_, ?_, rfl, rfl⟩)
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact unknot_mem n R p
  have h' := RingQuot.mkAlgHom_rel R h
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_sub,
    map_smul, map_smul, map_zero, one_smul, sub_eq_zero] at h'
  rw [Algebra.algebraMap_eq_smul_one, ← (mk_empty (n := n) p p).2]
  exact h'

/-- For `n = 2` the circle is `-(q + q⁻¹)` with `q = p²`. -/
theorem closed_circle_two (p : Rˣ) :
    SLnSkeinAlgebra.mk planeOr R p (closedUnknot 2) =
      algebraMap R _ (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) := by
  rw [show closedUnknot 2 = ⟨unknotWeb 2, fun _ => rfl⟩ from rfl, closed_circle]
  congr 1
  simp [Finset.sum_range_succ, pow_two]

/-- The trivial circle has the value `(-1)^(n-1) [n]` at `q^(1/n) = v²` among the stated webs. -/
theorem stated_circle (n : ℕ) (v : Rˣ) :
    StatedSLnSkein.mk planeOr R v (unknotWeb n) = algebraMap R _ (circleValue n (v ^ 2)) := by
  have h' := RingQuot.mkAlgHom_rel R (show statedSLnSkeinRel n planeOr R v _ _ from
    .inr (.inl ⟨_, .inl (unknot_mem n R (v ^ 2)), rfl, rfl⟩))
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_sub,
    map_smul, map_smul, map_zero, one_smul, sub_eq_zero] at h'
  have h₁ : StatedSLnSkein.mk planeOr R v
      (∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  rw [Algebra.algebraMap_eq_smul_one, ← h₁]
  exact h'

/-- For `n = 3` the circle is `q² + 1 + q⁻²` with `q = v⁶`. -/
theorem stated_circle_three (v : Rˣ) :
    StatedSLnSkein.mk planeOr R v (unknotWeb 3) =
      algebraMap R _ ((v : R) ^ 12 + 1 + ((v⁻¹ : Rˣ) : R) ^ 12) := by
  rw [stated_circle]
  congr 1
  simp [circleValue, Finset.sum_range_succ, ← pow_mul]

/-- The arc at the wall has the value `δ c_i`. -/
theorem stated_arc {n : ℕ} (i j : Fin n) (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (capWeb i j) =
      algebraMap R _ (if i = Fin.rev j then (arcConstant n v i : R) else 0) := by
  have h' := RingQuot.mkAlgHom_rel R (show statedSLnSkeinRel n halfPlaneOrientation R v _ _ from
    .inr (.inl ⟨_, .inr (cap_mem i j R v), rfl, rfl⟩))
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_sub,
    map_smul, map_smul, map_zero, one_smul, sub_eq_zero] at h'
  rw [Algebra.algebraMap_eq_smul_one, ← (mk_empty (n := n) v v).1]
  exact h'

/-- For `n = 2` the arcs are `-v⁵` for the states `(0, 1)`, `v` for `(1, 0)` and `0` for equal
states. -/
theorem stated_arc_two (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (capWeb (0 : Fin 2) 1) =
        algebraMap R _ (-(v : R) ^ 5) ∧
      StatedSLnSkein.mk halfPlaneOrientation R v (capWeb (1 : Fin 2) 0) = algebraMap R _ (v : R) ∧
      StatedSLnSkein.mk halfPlaneOrientation R v (capWeb (0 : Fin 2) 0) = 0 := by
  have hc := arcConstant_values R v
  refine ⟨?_, ?_, ?_⟩
  · rw [stated_arc, if_pos (by decide), hc.1]
    simp
  · rw [stated_arc, if_pos (by decide), hc.2.1]
  · rw [stated_arc, if_neg (by decide), map_zero]

/-- A relator between stated webs vanishes on their classes. -/
theorem stated_relator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {o : Manifold.Orientation I S} {v : Rˣ}
    {c : FramedWeb I S n →₀ R}
    (hc : c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v) :
    Finsupp.linearCombination R (StatedSLnSkein.mk o R v) c = 0 := by
  have h' := RingQuot.mkAlgHom_rel R (show statedSLnSkeinRel n o R v _ _ from
    .inr (.inl ⟨_, hc, rfl, rfl⟩))
  rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum] at h'
  simp only [map_smul] at h'
  rw [Finsupp.linearCombination_apply]
  exact h'

/-- A relator between closed webs vanishes on their classes. -/
theorem closed_relator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {o : Manifold.Orientation I S} {p : Rˣ}
    {c : {W : FramedWeb I S n // W.IsClosed} →₀ R}
    (hc : c.mapDomain Subtype.val ∈ interiorRelators n o p) :
    Finsupp.linearCombination R (SLnSkeinAlgebra.mk o R p) c = 0 := by
  have h' := RingQuot.mkAlgHom_rel R (show slnSkeinRel n o R p _ _ from
    .inr (.inl ⟨c, hc, rfl, rfl⟩))
  rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum] at h'
  simp only [map_smul] at h'
  rw [Finsupp.linearCombination_apply]
  exact h'

/-- The crossing webs of the plane are closed. -/
theorem isClosed_crossingWebs (i : Fin 3) : (crossingWebs i).IsClosed := fun k => by
  fin_cases i
  · exact states_planeWeb (isEdgePair_pair (b := -1 / 2) (h := 1) (Or.inr ⟨rfl, one_ne_zero⟩)) k
  · exact states_planeWeb
      (isEdgePair_pair (b := -1 / 2) (h := -1) (Or.inr ⟨rfl, by norm_num⟩)) k
  · exact states_planeWeb (isEdgePair_pair (b := 1 / 2) (h := 0) (Or.inl rfl)) k

/-- The crossing relation among closed webs: `q^(1/n)` belongs to the positive crossing, here
`p X₊ - p⁻¹ X₋ = (p² - p⁻²) ‖` for `n = 2`. -/
theorem closed_crossing (p : Rˣ) :
    (p : R) • SLnSkeinAlgebra.mk planeOr R p ⟨crossingWebs 0, isClosed_crossingWebs 0⟩ -
        ((p⁻¹ : Rˣ) : R) •
          SLnSkeinAlgebra.mk planeOr R p ⟨crossingWebs 1, isClosed_crossingWebs 1⟩ =
      (((p ^ 2 : Rˣ) : R) - (((p ^ 2)⁻¹ : Rˣ) : R)) •
        SLnSkeinAlgebra.mk planeOr R p ⟨crossingWebs 2, isClosed_crossingWebs 2⟩ := by
  set d : R := ((p ^ 2 : Rˣ) : R) - (((p ^ 2)⁻¹ : Rˣ) : R)
  have h := closed_relator (o := planeOr) (p := p) (c :=
    Finsupp.single ⟨crossingWebs 0, isClosed_crossingWebs 0⟩ (p : R) -
      Finsupp.single ⟨crossingWebs 1, isClosed_crossingWebs 1⟩ ((p⁻¹ : Rˣ) : R) -
      Finsupp.single ⟨crossingWebs 2, isClosed_crossingWebs 2⟩ d) (by
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    exact crossing_mem R p)
  simp only [map_sub, Finsupp.linearCombination_single] at h
  exact sub_eq_zero.1 h

/-- A full positive twist of the framing is `-p³` times the straight strand among closed webs, for
`n = 2`. -/
theorem closed_twist (p : Rˣ) :
    SLnSkeinAlgebra.mk planeOr R p ⟨twistWebs 0, states_twistWebs 0⟩ =
      -((p : R) ^ 3) • SLnSkeinAlgebra.mk planeOr R p ⟨twistWebs 1, states_twistWebs 1⟩ := by
  have h := closed_relator (o := planeOr) (p := p) (c :=
    Finsupp.single ⟨twistWebs 0, states_twistWebs 0⟩ (1 : R) +
      Finsupp.single ⟨twistWebs 1, states_twistWebs 1⟩ ((p : R) ^ 3)) (by
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    exact twist_mem R p)
  simp only [map_add, Finsupp.linearCombination_single, one_smul] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- A sink next to a source is `-p² ‖ + p X₊` among closed webs, for `n = 2`. -/
theorem closed_sinkSource (p : Rˣ) :
    SLnSkeinAlgebra.mk planeOr R p ⟨sinkSourceWeb, sinkSourceWeb_picture.2.2.1⟩ =
      (p : R) • SLnSkeinAlgebra.mk planeOr R p
          ⟨braidWeb (Equiv.swap 0 1), (braidWeb_picture _).2.2⟩ -
        ((p : R) ^ 2) • SLnSkeinAlgebra.mk planeOr R p ⟨braidWeb 1, (braidWeb_picture _).2.2⟩ := by
  have h₀ : sinkSourceWeb.IsClosed := sinkSourceWeb_picture.2.2.1
  have hb : ∀ σ, (braidWeb σ).IsClosed := fun σ => (braidWeb_picture σ).2.2
  have h := closed_relator (o := planeOr) (p := p) (c :=
    Finsupp.single ⟨sinkSourceWeb, h₀⟩ (1 : R) + Finsupp.single ⟨braidWeb 1, hb _⟩ ((p : R) ^ 2) -
      Finsupp.single ⟨braidWeb (Equiv.swap 0 1), hb _⟩ (p : R)) (by
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    exact sinkSource_mem R p)
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- Among stated webs the crossing relation holds at `q^(1/n) = v²`, here
`v² X₊ - v⁻² X₋ = (v⁴ - v⁻⁴) ‖` for `n = 2`. -/
theorem stated_crossing (v : Rˣ) :
    ((v ^ 2 : Rˣ) : R) • StatedSLnSkein.mk planeOr R v (crossingWebs 0) -
        (((v ^ 2)⁻¹ : Rˣ) : R) • StatedSLnSkein.mk planeOr R v (crossingWebs 1) =
      ((((v ^ 2) ^ 2 : Rˣ) : R) - ((((v ^ 2) ^ 2)⁻¹ : Rˣ) : R)) •
        StatedSLnSkein.mk planeOr R v (crossingWebs 2) := by
  have h := stated_relator (o := planeOr) (v := v) (.inl (crossing_mem R (v ^ 2)))
  simp only [map_sub, Finsupp.linearCombination_single] at h
  exact sub_eq_zero.1 h

/-- A full positive twist of the framing is `-v⁶` times the straight strand among stated webs,
for `n = 2`. -/
theorem stated_twist (v : Rˣ) :
    StatedSLnSkein.mk planeOr R v (twistWebs 0) =
      -((v : R) ^ 6) • StatedSLnSkein.mk planeOr R v (twistWebs 1) := by
  have h := stated_relator (o := planeOr) (v := v) (.inl (twist_mem R (v ^ 2)))
  simp only [map_add, Finsupp.linearCombination_single, one_smul, Units.val_pow_eq_pow_val,
    ← pow_mul] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- For `n = 2` the vertex next to the wall is `v⁻⁵ P(1,0) - v⁻¹ P(0,1)`, `P(a,b)` two strands
with the states `a` below and `b` above. -/
theorem stated_vertex (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v sunkVertex =
      (((v ^ 5)⁻¹ : Rˣ) : R) •
          StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![1, 0]) -
        ((v⁻¹ : Rˣ) : R) • StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![0, 1]) := by
  have h := stated_relator (o := halfPlaneOrientation) (v := v) (.inr (vertex_mem R v))
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- An arc turning back in front of the wall is `v⁻¹ L(0,1) - v⁻⁵ L(1,0)` for `n = 2`, `L(a,b)`
two strands with the states `a` below and `b` above. -/
theorem stated_capNearWall (k₀ : Fin 2) (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (turnWeb k₀) =
      ((v⁻¹ : Rˣ) : R) • StatedSLnSkein.mk halfPlaneOrientation R v (legsWeb k₀ ![0, 1]) -
        (((v ^ 5)⁻¹ : Rˣ) : R) •
          StatedSLnSkein.mk halfPlaneOrientation R v (legsWeb k₀ ![1, 0]) := by
  have h := stated_relator (o := halfPlaneOrientation) (v := v)
    (.inr (capNearWall_mem_two k₀ R v))
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- A crossing next to the wall with equal states is `q^(-1/n) q = v²` times two strands, for
`n = 2`. -/
theorem stated_crossingAtWall (i : Fin 2) (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (sunkCrossing ![i, i]) =
      ((v : R) ^ 2) • StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![i, i]) := by
  have h := stated_relator (o := halfPlaneOrientation) (v := v)
    (.inr (crossingAtWall_mem i i R v))
  simp only [lt_irrefl, if_false, if_true, map_sub, Finsupp.linearCombination_single, one_smul,
    zero_smul, sub_zero] at h
  rw [show (v : R) ^ 2 = (((v ^ 2)⁻¹ * v ^ 4 : Rˣ) : R) by
    rw [show (v ^ 2)⁻¹ * v ^ 4 = v ^ 2 by group, Units.val_pow_eq_pow_val]]
  exact sub_eq_zero.1 h

/-- A crossing next to the wall with different states, for `n = 2`: with the lower state `1` it
is `v⁻² (v⁴ - v⁻⁴) P(1,0) + v⁻² P(0,1)`, with the lower state `0` it is `v⁻² P(1,0)`: the term
`q - q⁻¹` is there exactly when the second state is the smaller one. -/
theorem stated_crossingAtWall_ne (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (sunkCrossing ![1, 0]) =
        ((((v ^ 2)⁻¹ : Rˣ) : R) * (((v ^ 4 : Rˣ) : R) - (((v ^ 4)⁻¹ : Rˣ) : R))) •
            StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![1, 0]) +
          (((v ^ 2)⁻¹ : Rˣ) : R) •
            StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![0, 1]) ∧
      StatedSLnSkein.mk halfPlaneOrientation R v (sunkCrossing ![0, 1]) =
        (((v ^ 2)⁻¹ : Rˣ) : R) •
            StatedSLnSkein.mk halfPlaneOrientation R v (sunkParallel ![1, 0]) := by
  constructor
  · have h := stated_relator (o := halfPlaneOrientation) (v := v)
      (.inr (crossingAtWall_mem 1 0 R v))
    simp only [show (0 : Fin 2) < 1 by decide, show (1 : Fin 2) ≠ 0 by decide, if_true, if_false,
      map_sub, Finsupp.linearCombination_single, one_smul] at h
    rw [← sub_eq_zero, ← h]
    abel
  · have h := stated_relator (o := halfPlaneOrientation) (v := v)
      (.inr (crossingAtWall_mem 0 1 R v))
    simp only [show ¬ (1 : Fin 2) < 0 by decide, show (0 : Fin 2) ≠ 1 by decide, if_false,
      map_sub, Finsupp.linearCombination_single, one_smul, zero_smul, sub_zero] at h
    exact sub_eq_zero.1 h

/-- For `n = 3` the vertex next to a wall is, in any surface,
`v⁻²¹ P(123) - v⁻¹⁵ (P(213) + P(132)) + v⁻⁹ (P(312) + P(231)) - v⁻³ P(321)`, `P(abc)` three
strands with the states `σ(1), σ(2), σ(3)` from the top. -/
theorem stated_vertex_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (v : Rˣ) (b : Bool) (W₀ : FramedWeb I S 3)
    (W : Equiv.Perm (Fin 3) → FramedWeb I S 3)
    (hW : IsWallMove o (fun i : Option (Equiv.Perm (Fin 3)) => i.elim W₀ W)
      (fun i => i.elim (vertexNearWall 3 b) fun _ => WebPicture.wallStrands 3 b)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k))) :
    StatedSLnSkein.mk o R v W₀ =
      (((v ^ 21)⁻¹ : Rˣ) : R) • StatedSLnSkein.mk o R v (W 1) -
        (((v ^ 15)⁻¹ : Rˣ) : R) • (StatedSLnSkein.mk o R v (W (Equiv.swap 0 1)) +
          StatedSLnSkein.mk o R v (W (Equiv.swap 1 2))) +
        (((v ^ 9)⁻¹ : Rˣ) : R) • (StatedSLnSkein.mk o R v (W (finRotate 3)) +
          StatedSLnSkein.mk o R v (W (finRotate 3).symm)) -
        (((v ^ 3)⁻¹ : Rˣ) : R) • StatedSLnSkein.mk o R v (W (Equiv.swap 0 2)) := by
  classical
  have h := stated_relator (o := o) (v := v) (c := _)
    (.inr (Or.inl (Or.inl (Or.inl ⟨b, W₀, W, hW, rfl⟩))))
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 1 2,
    finRotate 3, (finRotate 3).symm, Equiv.swap 0 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul,
    show Nat.choose 3 2 * (2 * 3 + 1) = 21 from rfl, show 2 * 3 = 6 from rfl,
    show Garside.Perm.invCount (1 : Equiv.Perm (Fin 3)) = 0 by decide,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 by decide,
    show Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2) = 1 by decide,
    show Garside.Perm.invCount (finRotate 3) = 2 by decide,
    show Garside.Perm.invCount (finRotate 3).symm = 2 by decide,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 2) = 3 by decide] at h
  have e : ∀ a b : ℕ, a + b = 21 → (((v ^ a)⁻¹ : Rˣ) : R) =
      (((v ^ 21)⁻¹ : Rˣ) : R) * ((v ^ b : Rˣ) : R) := fun a b hab => by
    rw [← Units.val_mul, ← hab, pow_add, mul_inv_rev, mul_comm _ (v ^ a)⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [e 15 6 rfl, e 9 12 rfl, e 3 18 rfl, ← sub_eq_zero, ← h]
  simp only [Units.val_pow_eq_pow_val]
  module

/-- Moving an arc up does not change its class. -/
theorem stated_isotopy (n : ℕ) (c : ℝ) (s s' : Fin n) (v : Rˣ) :
    StatedSLnSkein.mk halfPlaneOrientation R v (arcWeb n 0 s s') =
      StatedSLnSkein.mk halfPlaneOrientation R v (arcWeb n c s s') :=
  RingQuot.mkAlgHom_rel R (.inl ⟨_, _, isotopic_arcWeb n c s s', rfl, rfl⟩)

/-- The product of an arc with the states `0, 0` and one with `1, 1` is imposed to be a web in which
the ends with the state `0` are above and those with the state `1` below. -/
theorem stated_product_above (v : Rˣ) :
    ∃ W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2,
      (∀ z ∈ W.states 0, 0 < z.2) ∧ (∀ z ∈ W.states 1, z.2 < 0) ∧
      statedSLnSkeinRel 2 halfPlaneOrientation R v
        (FreeAlgebra.ι R (capWeb (0 : Fin 2) 0) * FreeAlgebra.ι R (capWeb (1 : Fin 2) 1))
        (FreeAlgebra.ι R W) ∧
      StatedSLnSkein.mk halfPlaneOrientation R v (capWeb (0 : Fin 2) 0) *
          StatedSLnSkein.mk halfPlaneOrientation R v (capWeb (1 : Fin 2) 1) =
        StatedSLnSkein.mk halfPlaneOrientation R v W := by
  obtain ⟨W, hW, -⟩ := FramedWeb.exists_isStack (capWeb (0 : Fin 2) 0) (capWeb (1 : Fin 2) 1)
  have hst : ∀ {s k : Fin 2}, k ≠ s → (capWeb s s).states k = ∅ := fun {s k} hk =>
    eq_empty_iff_forall_notMem.2 fun p hp => by
      rw [states_capWeb] at hp
      obtain ⟨m, hm, -⟩ := hp
      fin_cases m <;> exact hk hm.symm
  have hcar : ∀ (U : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2) (k : Fin 2),
      U.states k ⊆ U.carrier := by
    intro U k p hp
    obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := U.exists_param
    rw [hs] at hp
    obtain ⟨-, x, rfl, -⟩ := hp
    show (endFrame e x).proj ∈ Sigma.fst '' U.frames
    rw [hf]
    refine ⟨⟨(endFrame e x).proj, _, _⟩, Or.inr (mem_iUnion.2
      ⟨x.1, endTime x.2, ?_, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
    cases x.2 <;> simp [endTime]
  refine ⟨W, fun z hz => ?_, fun z hz => ?_, .inr (.inr (.inr ⟨_, _, W, hW, rfl, rfl⟩)),
    (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨_, _, W, hW, rfl, rfl⟩))))⟩ <;>
    obtain ⟨U₁, U₂, h₁, h₂, hp, hn, -, -, hs⟩ := hW <;> rw [hs] at hz <;> rcases hz with hz | hz
  · exact hp z (hcar U₁ 0 hz)
  · rw [(FramedWeb.Isotopic.states_eq_empty_iff le_rfl isClosed_boundary_halfPlane h₂ 0).1
      (hst (by decide))] at hz
    exact hz.elim
  · rw [(FramedWeb.Isotopic.states_eq_empty_iff le_rfl isClosed_boundary_halfPlane h₁ 1).1
      (hst (by decide))] at hz
    exact hz.elim
  · exact hn z (hcar U₂ 1 hz)

/-- The classes of webs span. -/
theorem spans (n : ℕ) (v p : Rˣ) :
    Submodule.span R (range (StatedSLnSkein.mk (n := n) halfPlaneOrientation R v)) = ⊤ ∧
      Submodule.span R (range (SLnSkeinAlgebra.mk (n := n) planeOr R p)) = ⊤ :=
  ⟨StatedSLnSkein.span_range_mk v, SLnSkeinAlgebra.span_range_mk p⟩

/-- At `v = 2` the circle plus `257/16 = q + q⁻¹` times the empty web is imposed to vanish for
`n = 2`, where `q = v⁴ = 16`. -/
theorem stated_circle_imposed :
    statedSLnSkeinRel 2 planeOr ℚ (Units.mk0 (2 : ℚ) (by norm_num))
      (Finsupp.linearCombination ℚ (FreeAlgebra.ι ℚ)
        (Finsupp.single (unknotWeb 2) 1 + Finsupp.single ∅ (257 / 16 : ℚ))) 0 ∧
      StatedSLnSkein.mk planeOr ℚ (Units.mk0 (2 : ℚ) (by norm_num)) (unknotWeb 2) =
        algebraMap ℚ _ (-(257 / 16)) := by
  refine ⟨.inr (.inl ⟨_, .inl ?_, rfl, rfl⟩), ?_⟩
  · convert! unknot_mem_two ℚ ((Units.mk0 (2 : ℚ) (by norm_num)) ^ 2) using 3
    norm_num
  · rw [stated_circle]
    norm_num [circleValue, Finset.sum_range_succ]

/-- At `v = 2` the arc with the states `0` below and `1` above plus `32 = v⁵` times the empty web
is imposed to vanish for `n = 2`. -/
theorem stated_arc_imposed :
    statedSLnSkeinRel 2 halfPlaneOrientation ℚ (Units.mk0 (2 : ℚ) (by norm_num))
      (Finsupp.linearCombination ℚ (FreeAlgebra.ι ℚ)
        (Finsupp.single (capWeb (0 : Fin 2) 1) 1 + Finsupp.single ∅ (32 : ℚ))) 0 ∧
      StatedSLnSkein.mk halfPlaneOrientation ℚ (Units.mk0 (2 : ℚ) (by norm_num))
          (capWeb (0 : Fin 2) 1) =
        algebraMap ℚ _ (-32) := by
  refine ⟨.inr (.inl ⟨_, .inr ?_, rfl, rfl⟩), ?_⟩
  · convert! (cap_mem_two ℚ (Units.mk0 (2 : ℚ) (by norm_num))).1 using 4
  · rw [(stated_arc_two _).1]
    norm_num

/-- For `n = 1` the stated algebra of any surface maps to the ring, every web to `1`. -/
theorem stated_one_survives {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (v : Rˣ) :
    ∃ ε : StatedSLnSkein 1 o R v →ₐ[R] R, ∀ W, ε (StatedSLnSkein.mk o R v W) = 1 := by
  classical
  let g : FreeAlgebra R (FramedWeb I S 1) →ₐ[R] R := FreeAlgebra.lift R fun _ => (1 : R)
  have hg : ∀ W, g (FreeAlgebra.ι R W) = 1 := fun W => by simp [g]
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)⟩
  rcases h with ⟨W, W', -, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨W₁, W₂, W, -, rfl, rfl⟩
  · rw [hg, hg]
  · rw [map_zero, show g (Finsupp.linearCombination R (FreeAlgebra.ι R) c) =
        Finsupp.linearCombination R (fun _ => (1 : R)) c from DFunLike.congr_fun
      (Finsupp.lhom_ext (fun W r => by simp [hg]) : g.toLinearMap ∘ₗ
        Finsupp.linearCombination R (FreeAlgebra.ι R) =
          Finsupp.linearCombination R fun _ => (1 : R)) c]
    rcases hc with (((⟨W, -, rfl⟩ | ⟨W, -, rfl⟩) | ⟨W, -, rfl⟩) | ⟨W₀, W, -, rfl⟩) |
      (((⟨b, W₀, W, -, rfl⟩ | ⟨b, i, j, W, -, rfl⟩) | ⟨b, W₀, W, -, rfl⟩) |
        ⟨b, i, j, W, -, rfl⟩)
    all_goals simp [Finsupp.linearCombination_single, invCount_one, arcConstant,
      eq_iff_true_of_subsingleton]
  · rw [hg, map_one]
  · rw [map_mul, hg, hg, hg, one_mul]

/-- So the stated algebra is not zero: the empty web is not `0`. -/
theorem stated_one_ne_zero (v : ℚˣ) :
    StatedSLnSkein.mk (n := 1) halfPlaneOrientation ℚ v ∅ ≠ 0 := fun h => by
  obtain ⟨ε, hε⟩ := stated_one_survives halfPlaneOrientation v
  simpa [hε] using congrArg ε h

/-- For `n = 1` the algebra of closed webs of the plane maps to the ring, every web to `1`. -/
theorem closed_one_survives (p : Rˣ) :
    ∃ ε : SLnSkeinAlgebra 1 planeOr R p →ₐ[R] R, ∀ W, ε (SLnSkeinAlgebra.mk planeOr R p W) = 1 := by
  classical
  let g : FreeAlgebra R {W : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 1 // W.IsClosed} →ₐ[R] R :=
    FreeAlgebra.lift R fun _ => (1 : R)
  have hg : ∀ W, g (FreeAlgebra.ι R W) = 1 := fun W => by simp [g]
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)⟩
  rcases h with ⟨W, W', -, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨W₁, W₂, W, -, rfl, rfl⟩
  · rw [hg, hg]
  · rw [map_zero, show g (Finsupp.linearCombination R (FreeAlgebra.ι R) c) =
        Finsupp.linearCombination R (fun _ => (1 : R)) (c.mapDomain Subtype.val) from
      DFunLike.congr_fun (Finsupp.lhom_ext (fun W r => by simp [hg]) : g.toLinearMap ∘ₗ
        Finsupp.linearCombination R (FreeAlgebra.ι R) =
          Finsupp.linearCombination R (fun _ => (1 : R)) ∘ₗ
            Finsupp.lmapDomain R R Subtype.val) c]
    rcases hc with ((⟨W, -, h⟩ | ⟨W, -, h⟩) | ⟨W, -, h⟩) | ⟨W₀, W, -, h⟩ <;> rw [h]
    all_goals simp [Finsupp.linearCombination_single, invCount_one]
  · rw [hg, map_one]
  · rw [map_mul, hg, hg, hg, one_mul]

/-- For `n = 1` the circle is not `0` among the closed webs. -/
theorem closed_circle_ne_zero (p : ℚˣ) :
    SLnSkeinAlgebra.mk planeOr ℚ p (closedUnknot 1) ≠ 0 := fun h => by
  obtain ⟨ε, hε⟩ := closed_one_survives p
  simpa [hε] using congrArg ε h

/-! ### Laws on every surface -/

section Laws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} (o : Manifold.Orientation I S) (R : Type*) [CommRing R]

/-- The empty web is the unit. -/
theorem mk_empty_eq_one (v : Rˣ) : StatedSLnSkein.mk o R v (∅ : FramedWeb I S n) = 1 :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)

/-- The empty web is the unit of the algebra of closed webs. -/
theorem mk_empty_eq_one_closed (p : Rˣ) :
    SLnSkeinAlgebra.mk o R p (⟨∅, fun _ => rfl⟩ : {W : FramedWeb I S n // W.IsClosed}) = 1 :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)

/-- Isotopic webs have one class. -/
theorem mk_eq_of_isotopic (v : Rˣ) {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' :=
  RingQuot.mkAlgHom_rel R (.inl ⟨W, W', h, rfl, rfl⟩)

/-- Isotopic closed webs have one class. -/
theorem mk_eq_of_isotopic_closed (p : Rˣ) {W W' : {W : FramedWeb I S n // W.IsClosed}}
    (h : W.1.Isotopic W'.1) : SLnSkeinAlgebra.mk o R p W = SLnSkeinAlgebra.mk o R p W' :=
  RingQuot.mkAlgHom_rel R (.inl ⟨W, W', h, rfl, rfl⟩)

/-- The first factor is above: a web at positive heights times one at negative heights is their
union. -/
theorem mk_mul_of_above (v : Rˣ) {W₁ W₂ W : FramedWeb I S n}
    (h₁ : ∀ z ∈ W₁.carrier, 0 < z.2) (h₂ : ∀ z ∈ W₂.carrier, z.2 < 0)
    (hf : W.frames = W₁.frames ∪ W₂.frames) (hv : W.vertices = W₁.vertices ∪ W₂.vertices)
    (hs : ∀ k, W.states k = W₁.states k ∪ W₂.states k) :
    StatedSLnSkein.mk o R v W₁ * StatedSLnSkein.mk o R v W₂ = StatedSLnSkein.mk o R v W :=
  (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr
    ⟨W₁, W₂, W, ⟨W₁, W₂, .refl _, .refl _, h₁, h₂, hf, hv, hs⟩, rfl, rfl⟩))))

/-- The first factor is above, for closed webs. -/
theorem mk_mul_of_above_closed (p : Rˣ) {W₁ W₂ W : {W : FramedWeb I S n // W.IsClosed}}
    (h₁ : ∀ z ∈ W₁.1.carrier, 0 < z.2) (h₂ : ∀ z ∈ W₂.1.carrier, z.2 < 0)
    (hf : W.1.frames = W₁.1.frames ∪ W₂.1.frames)
    (hv : W.1.vertices = W₁.1.vertices ∪ W₂.1.vertices)
    (hs : ∀ k, W.1.states k = W₁.1.states k ∪ W₂.1.states k) :
    SLnSkeinAlgebra.mk o R p W₁ * SLnSkeinAlgebra.mk o R p W₂ = SLnSkeinAlgebra.mk o R p W :=
  (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr
    ⟨W₁, W₂, W, ⟨W₁.1, W₂.1, .refl _, .refl _, h₁, h₂, hf, hv, hs⟩, rfl, rfl⟩))))

/-- Every two webs multiply to a web, and webs span. -/
theorem exists_mk_eq_mul (v : Rˣ) (W₁ W₂ : FramedWeb I S n) :
    (∃ W, StatedSLnSkein.mk o R v W₁ * StatedSLnSkein.mk o R v W₂ = StatedSLnSkein.mk o R v W) ∧
      Submodule.span R (range (StatedSLnSkein.mk (n := n) o R v)) = ⊤ := by
  obtain ⟨W, hW, -⟩ := exists_isStack W₁ W₂
  exact ⟨⟨W, (map_mul _ _ _).symm.trans
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩))))⟩,
    StatedSLnSkein.span_range_mk v⟩

/-- An assignment of values to stated webs that is invariant under isotopy, kills the relators,
is `1` at the empty web and turns stacks into products extends to the algebra. -/
theorem exists_algHom (v : Rˣ) {A : Type*} [Ring A] [Algebra R A] (f : FramedWeb I S n → A)
    (hi : ∀ W W', W.Isotopic W' → f W = f W')
    (hr : ∀ c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v,
      Finsupp.linearCombination R f c = 0)
    (h1 : f ∅ = 1) (hm : ∀ W₁ W₂ W, IsStack W₁ W₂ W → f W₁ * f W₂ = f W) :
    ∃ g : StatedSLnSkein n o R v →ₐ[R] A, ∀ W, g (StatedSLnSkein.mk o R v W) = f W := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f W)⟩
  rcases h with ⟨W, W', hW, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨W₁, W₂, W, hW, rfl, rfl⟩
  · simp [hi W W' hW]
  · rw [map_zero, ← hr c hc]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  · simp [h1]
  · simp [hm W₁ W₂ W hW]

/-- The same for closed webs. -/
theorem exists_algHom_closed (p : Rˣ) {A : Type*} [Ring A] [Algebra R A]
    (f : {W : FramedWeb I S n // W.IsClosed} → A)
    (hi : ∀ W W', W.1.Isotopic W'.1 → f W = f W')
    (hr : ∀ c : {W : FramedWeb I S n // W.IsClosed} →₀ R,
      c.mapDomain Subtype.val ∈ interiorRelators n o p → Finsupp.linearCombination R f c = 0)
    (h1 : f ⟨∅, fun _ => rfl⟩ = 1)
    (hm : ∀ W₁ W₂ W, IsStack W₁.1 W₂.1 W.1 → f W₁ * f W₂ = f W) :
    ∃ g : SLnSkeinAlgebra n o R p →ₐ[R] A, ∀ W, g (SLnSkeinAlgebra.mk o R p W) = f W := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f W)⟩
  rcases h with ⟨W, W', hW, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨W₁, W₂, W, hW, rfl, rfl⟩
  · simp [hi W W' hW]
  · rw [map_zero, ← hr c hc]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  · simp [h1]
  · simp [hm W₁ W₂ W hW]

/-- Closed webs at `p = v²` map to stated webs. -/
theorem closed_to_stated (v : Rˣ) :
    ∃ g : SLnSkeinAlgebra n o R (v ^ 2) →ₐ[R] StatedSLnSkein n o R v,
      ∀ W, g (SLnSkeinAlgebra.mk o R (v ^ 2) W) = StatedSLnSkein.mk o R v W.1 :=
  SLnSkeinAlgebra.exists_algHom_stated v

omit [FiniteDimensional ℝ E] in
/-- Without boundary every web is closed. -/
theorem isClosed_of_boundary_eq_empty (hb : I.boundary S = ∅) (W : FramedWeb I S n) :
    W.IsClosed := fun k => by
  obtain ⟨nC, nE, c, e, s, -, -, -, hs⟩ := W.exists_param
  rw [hs]
  exact eq_empty_of_forall_notMem fun x hx => by simpa [hb] using hx.1

/-- For a surface without boundary the stated algebra at `v` is the algebra of closed webs at
`v²`: the walls, and with them the states and the wall relations, are absent. -/
theorem stated_equiv_closed (hb : I.boundary S = ∅) (v : Rˣ) :
    ∃ e : StatedSLnSkein n o R v ≃ₐ[R] SLnSkeinAlgebra n o R (v ^ 2),
      ∀ W : {W : FramedWeb I S n // W.IsClosed},
        e (StatedSLnSkein.mk o R v W.1) = SLnSkeinAlgebra.mk o R (v ^ 2) W := by
  classical
  let sec : FramedWeb I S n → {W : FramedWeb I S n // W.IsClosed} := fun W =>
    ⟨W, isClosed_of_boundary_eq_empty hb W⟩
  obtain ⟨f, hf⟩ := exists_algHom o R v (fun W => SLnSkeinAlgebra.mk o R (v ^ 2) (sec W))
    (fun W W' h => mk_eq_of_isotopic_closed o R _ h)
    (fun c hc => by
      rcases hc with hc | hc
      · have hmap : (c.mapDomain sec).mapDomain Subtype.val = c := by
          rw [← Finsupp.mapDomain_comp]
          exact Finsupp.mapDomain_id
        have h := RingQuot.mkAlgHom_rel R (s := slnSkeinRel n o R (v ^ 2))
          (.inr (.inl ⟨c.mapDomain sec, hmap.symm ▸ hc, rfl, rfl⟩))
        rw [map_zero, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
          map_finsuppSum] at h
        simp only [Function.comp, map_smul] at h
        rw [Finsupp.linearCombination_apply]
        exact h
      · refine absurd (?_ : ∃ x : S, x ∈ I.boundary S) (by simp [hb])
        rcases hc with ((⟨_, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩) | ⟨_, _, _, h, -⟩) |
          ⟨_, _, _, _, h, -⟩ <;> obtain ⟨ψ, _, hψ, -⟩ := h <;>
          exact ⟨ψ 0, (hψ.2.2.2 0).2 rfl⟩)
    (mk_empty_eq_one_closed o R _)
    fun W₁ W₂ W hW => (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R
      (.inr (.inr (.inr ⟨sec W₁, sec W₂, sec W, hW, rfl, rfl⟩))))
  obtain ⟨g, hg⟩ := closed_to_stated o R v (n := n)
  have hfg : f.comp g = AlgHom.id R _ := RingQuot.ringQuot_ext' R _ _
    (FreeAlgebra.hom_ext (funext fun W =>
      show f (g (SLnSkeinAlgebra.mk o R _ W)) = SLnSkeinAlgebra.mk o R _ W by rw [hg, hf]))
  have hgf : g.comp f = AlgHom.id R _ := RingQuot.ringQuot_ext' R _ _
    (FreeAlgebra.hom_ext (funext fun W =>
      show g (f (StatedSLnSkein.mk o R v W)) = StatedSLnSkein.mk o R v W by rw [hf, hg]))
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, fun W => hf W.1⟩

end Laws

/-- For `n ≥ 2` the relations at a wall are consistent: the algebra of the half-plane is not zero
at any parameter, over any nonzero ring. -/
theorem stated_halfPlane_ne_zero [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (v : Rˣ) :
    StatedSLnSkein.mk (n := n) halfPlaneOrientation R v ∅ ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, ⟨h1, -, -⟩, -⟩ := SLnCounit.exists_isEvaluation v hn
  intro h
  rw [mk_empty_eq_one] at h
  exact one_ne_zero (h1 ▸ (congrArg ε h).trans (map_zero ε) : (1 : R) = 0)

/-- For every `n ≥ 2` the half-plane has a linear functional with the value `1` at the empty web.
The trivial arc at the wall with the states `i` and `n + 1 - i` is there
`(-1)^(n-i) v^(n-1) v^(2n(n-i))`, counted from `i = 1`, so it is not zero. -/
theorem stated_arc_evaluation [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (v : Rˣ) :
    ∃ ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R, ε 1 = 1 ∧
      ε (StatedSLnSkein.mk halfPlaneOrientation R v (capWeb i (Fin.rev i))) =
        (-1) ^ (n - 1 - (i : ℕ)) * (v : R) ^ (n - 1 + 2 * n * (n - 1 - (i : ℕ))) ∧
      StatedSLnSkein.mk halfPlaneOrientation R v (capWeb i (Fin.rev i)) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, ⟨h1, -, -⟩, -⟩ := SLnCounit.exists_isEvaluation v hn
  have h : ε (StatedSLnSkein.mk halfPlaneOrientation R v (capWeb i (Fin.rev i))) =
      (arcConstant n v i : R) := by
    rw [stated_arc, if_pos (Fin.rev_rev i).symm, Algebra.algebraMap_eq_smul_one, map_smul, h1,
      smul_eq_mul, mul_one]
  refine ⟨ε, h1, ?_, fun h0 => ?_⟩
  · rw [h, arcConstant, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_pow_eq_pow_val, neg_pow, ← pow_mul, pow_add]
    ring
  · rw [h0, map_zero] at h
    exact (arcConstant n v i).ne_zero h.symm

/-- The marking automorphism of the boundary: for weights `η` with product `1` and
`η k η (n + 1 - k) = 1` the class of every web is an eigenvector, with the product of the weights of
its states as eigenvalue, of an algebra endomorphism.  So the states give a grading. -/
theorem stated_markingAut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
    (o : Manifold.Orientation I S) (hn : 2 ≤ n) (v : Rˣ) (η : Fin n → Rˣ)
    (h1 : ∏ k, η k = 1) (hη : ∀ k, η k * η (Fin.rev k) = 1) :
    ∃ φ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o R v, ∀ W,
      φ (StatedSLnSkein.mk o R v W) =
        ((∏ k, η k ^ (W.states k).ncard : Rˣ) : R) • StatedSLnSkein.mk o R v W :=
  StatedSLnSkein.exists_markingAut hn v η h1 hη

/-! ### The plane at `ℤ/17` -/

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `2` as a unit of `ℤ/17`, a primitive eighth root of `1`. -/
abbrev two17 : (ZMod 17)ˣ :=
  ⟨2, 9, by decide, by decide⟩

open Classical in
/-- The algebra of closed webs of the plane is not zero: a nonempty web may be `0`. -/
theorem exists_counit_closed :
    ∃ g : SLnSkeinAlgebra 2 planeOr (ZMod 17) two17 →ₐ[ZMod 17] ZMod 17,
      g (SLnSkeinAlgebra.mk planeOr _ _ (closedUnknot 2)) = 0 := by
  have key : ∀ W : {W : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 // W.IsClosed},
      W.1 = ∅ ↔ W = ⟨∅, fun _ => rfl⟩ := fun W => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  obtain ⟨g, hg⟩ := exists_algHom_closed planeOr (ZMod 17) two17
    (fun W : {W : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 // W.IsClosed} =>
      if W.1 = ∅ then (1 : ZMod 17) else 0)
    (fun W W' h => by simp only [h.eq_empty_iff])
    (fun c hc => by
      have h := interiorRelators_apply_empty planeOr (by decide) hc
      have h' : c ⟨∅, fun _ => rfl⟩ = 0 :=
        (Finsupp.mapDomain_apply Subtype.val_injective c ⟨∅, fun _ => rfl⟩).symm.trans h
      simp only [key, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq']
      split_ifs <;> simp [h'])
    (if_pos rfl)
    (by
      rintro ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ ⟨W, hW⟩ ⟨U₁, U₂, hi₁, hi₂, -, -, hf, -, -⟩
      replace hf : W.frames = U₁.frames ∪ U₂.frames := hf
      replace hi₁ : W₁.Isotopic U₁ := hi₁
      replace hi₂ : W₂.Isotopic U₂ := hi₂
      have h : W = ∅ ↔ W₁ = ∅ ∧ W₂ = ∅ := by
        rw [hi₁.eq_empty_iff, hi₂.eq_empty_iff]
        refine ⟨fun h => ?_, fun ⟨a, b⟩ => eq_empty_of_frames ?_⟩
        · rw [h] at hf
          exact ⟨eq_empty_of_frames (union_empty_iff.1 hf.symm).1,
            eq_empty_of_frames (union_empty_iff.1 hf.symm).2⟩
        · rw [hf, a, b]
          exact union_empty _
      dsimp only
      by_cases a : W₁ = ∅ <;> by_cases b : W₂ = ∅ <;> simp [h, a, b])
  refine ⟨g, (hg _).trans (if_neg fun h => ?_)⟩
  have hne : (unknotWeb 2).frames.Nonempty := ⟨_, Or.inl (mem_iUnion.2
    ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)⟩
  rw [show unknotWeb 2 = ∅ from h] at hne
  exact not_nonempty_empty hne

/-- The circle of the plane is not the unit. -/
theorem unknot_ne_one :
    SLnSkeinAlgebra.mk planeOr (ZMod 17) two17 (closedUnknot 2) ≠ 1 := fun h => by
  obtain ⟨g, hg⟩ := exists_counit_closed
  rw [h, map_one] at hg
  exact one_ne_zero hg

/-- `6` as a unit of `ℤ/17`, a square root of `2`. -/
abbrev six17 : (ZMod 17)ˣ :=
  ⟨6, 3, by decide, by decide⟩

/-- For `n = 2` the stated algebra of the plane does not collapse: over `ℤ/17` at `v = 6` the
class of the circle is not that of the empty web. -/
theorem stated_unknot_ne_one :
    StatedSLnSkein.mk planeOr (ZMod 17) six17 (unknotWeb 2) ≠ 1 := fun h => by
  obtain ⟨e, he⟩ := stated_equiv_closed (n := 2) planeOr (ZMod 17)
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 2)) six17
  have h2 : six17 ^ 2 = two17 := Units.ext (by decide)
  refine unknot_ne_one ?_
  rw [← h2, ← he (closedUnknot 2)]
  exact (congrArg e h).trans (map_one e)

/-! ### The interval -/

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The orientation of the interval. -/
abbrev intervalOr : Manifold.Orientation (𝓡∂ 1) (Icc (0 : ℝ) 1) :=
  Manifold.Orientation.icc 0 1

/-- The word of states on the lower wall gives a homomorphism over the interval. -/
theorem exists_wallHom :
    ∃ g : StatedSLnSkein 2 intervalOr ℚ 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ∀ W, g (StatedSLnSkein.mk intervalOr ℚ 1 W) =
        W.wallMatrix (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≠ 2 := by simp
  have hb : _root_.IsClosed ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) := by
    rw [boundary_Icc]
    exact (toFinite _).isClosed
  refine exists_algHom intervalOr ℚ 1 _ (fun W W' h => h.wallMatrix_eq hb _) (fun c hc => ?_)
    (wallMatrix_empty _) fun W₁ W₂ W ⟨U₁, U₂, hi₁, hi₂, h₁, h₂, _, _, hs⟩ => ?_
  · rw [interiorRelators_eq_empty _ hE, wallRelators_eq_empty _ hE] at hc
    simp at hc
  · rw [hi₁.wallMatrix_eq hb, hi₂.wallMatrix_eq hb, wallMatrix_union h₁ h₂ hs]

/-- The word of one segment across is the letter of its state. -/
theorem wallMatrix_acrossAt (h : ℝ) :
    (acrossAt 2 h 0).wallMatrix (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥) =
        !![0, 1; 0, 1] ∧
      (acrossAt 2 h 1).wallMatrix (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥) =
        !![1, 0; 0, 0] := by
  have h₁ : ∀ s k : Fin 2, HasEndOn (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥) k
      (acrossAt 2 h s) ↔ k = s := fun s k =>
    ⟨fun ⟨_, hp, _⟩ => (mem_states_acrossAt.1 hp).1,
      fun hk => ⟨(⊥, h), mem_states_acrossAt.2 ⟨hk, Or.inl rfl⟩, rfl⟩⟩
  have h₂ : ∀ s : Fin 2, ¬ HasAboveOn (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥)
      0 1 (acrossAt 2 h s) := fun s ⟨_, hp, _, _, hq, _⟩ =>
    zero_ne_one ((mem_states_acrossAt.1 hp).1.trans (mem_states_acrossAt.1 hq).1.symm)
  constructor <;> simp [wallMatrix, h₁, h₂, letterMatrix]

/-- The two states give different classes. -/
theorem mk_across_ne :
    StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 1 0) ≠
      StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 1 1) := fun h => by
  obtain ⟨g, hg⟩ := exists_wallHom
  have h' := congrArg g h
  rw [hg, hg, (wallMatrix_acrossAt 1).1, (wallMatrix_acrossAt 1).2] at h'
  simpa using congrFun (congrFun h' 0) 0

/-- Two segments at heights of opposite signs multiply to their union. -/
theorem exists_mk_mul_across :
    ∃ W : FramedWeb (𝓡∂ 1) (Icc (0 : ℝ) 1) 2,
      W.frames = (acrossAt 2 1 0).frames ∪ (acrossAt 2 (-1) 1).frames ∧
      StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 1 0) *
        StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 (-1) 1) =
          StatedSLnSkein.mk intervalOr ℚ 1 W := by
  have h₁ : ∀ z ∈ (acrossAt 2 1 0).carrier, 0 < z.2 := fun z hz => by
    rw [snd_of_mem_acrossAt hz]; exact one_pos
  have h₂ : ∀ z ∈ (acrossAt 2 (-1) 1).carrier, z.2 < 0 := fun z hz => by
    rw [snd_of_mem_acrossAt hz]; norm_num
  obtain ⟨W, hf, hv, hs⟩ := exists_union h₁ h₂
  exact ⟨W, hf, mk_mul_of_above intervalOr ℚ 1 h₁ h₂ hf hv hs⟩

/-- The order of the factors matters. -/
theorem mk_mul_across_ne :
    StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 1 0) *
        StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 (-1) 1) ≠
      StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 (-1) 1) *
        StatedSLnSkein.mk intervalOr ℚ 1 (acrossAt 2 1 0) := fun h => by
  obtain ⟨g, hg⟩ := exists_wallHom
  have h' := congrArg g h
  simp only [map_mul, hg, (wallMatrix_acrossAt 1).1, (wallMatrix_acrossAt (-1)).2] at h'
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h' 0) 1

end Skein.SLnStatedSanity

end
