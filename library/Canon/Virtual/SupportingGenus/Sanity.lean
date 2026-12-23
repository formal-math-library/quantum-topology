/-
Tests for the genus of a virtual link diagram and the supporting genus.
-/
import Canon.Virtual.SupportingGenus
import Canon.Virtual.DiagramMoves.Sanity
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Lemmas.Virtual.Arrow.GenusLoops
import Canon.Lemmas.FurtherTheory.VirtualGenus
import Canon.Lemmas.FurtherTheory.VirtualGenusRibbon

/-!
# Tests: genus of the surface of a diagram and supporting genus
-/

namespace Virtual.SupportingGenusSanity

open Witnesses OrientedDiagram DiagramMovesSanity Diagram

/-- Diagrams in the plane without virtual crossings lie on spheres. -/
theorem genus_classical :
    trefoil.genus = 0 ∧ hopf.genus = 0 ∧ kinkPositive.genus = 0 ∧ bigon.genus = 0 ∧
      (circles 2).genus = 0 ∧ triangleBefore.genus = 0 := by
  decide +kernel

/-- Virtual crossings alone need no handle: the strands pass each other. -/
theorem genus_virtual_only :
    kinkVirtual.genus = 0 ∧ bigonVirtual.genus = 0 ∧ virtualTriangleBefore.genus = 0 := by
  decide +kernel

/-- If every dart is reached from every other within `m` steps, the surface has one piece. -/
theorem numPieces_eq_one (D : LinkDiagram) [Nonempty D.code.Dart] (m : ℕ)
    (hm : m ≤ 4 * D.code.numCrossings)
    (h : ∀ d, (D.reach d m).card = Fintype.card D.code.Dart) : D.numPieces = 1 := by
  have mono : ∀ d k, D.reach d k ⊆ D.reach d (k + 1) := fun d k x hx => by
    simp only [LinkDiagram.reach, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_insert_self _ _⟩
  have hr : (fun d => D.reach d (4 * D.code.numCrossings)) = fun _ => Finset.univ := by
    funext d
    exact Finset.univ_subset_iff.1 (Finset.eq_univ_of_card _ (h d) ▸
      monotone_nat_of_le_succ (mono d) hm)
  rw [LinkDiagram.numPieces, hr, Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

/-- The virtual Hopf link and the virtual trefoil lie on the torus. -/
theorem genus_virtual : virtualHopf.genus = 1 ∧ virtualTrefoil.genus = 1 := by
  decide +kernel

/-- The virtualised trefoil lies on the torus. -/
theorem genus_virtualisedTrefoil : virtualisedTrefoil.genus = 1 := by
  have : Nonempty virtualisedTrefoil.code.Dart := ⟨(⟨0, by decide⟩, 0)⟩
  rw [LinkDiagram.genus, numPieces_eq_one _ 9 (by decide) (by decide +kernel)]
  decide +kernel

/-- The diagram of Kishino needs genus 2. -/
theorem genus_kishino : kishino.genus = 2 := by
  have : Nonempty kishino.code.Dart := ⟨(⟨0, by decide⟩, 0)⟩
  rw [LinkDiagram.genus, numPieces_eq_one _ 9 (by decide) (by decide +kernel)]
  decide +kernel

instance : Fact (IsPlanarPairing (gluing (n := 3) [7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8])) :=
  ⟨by decide +kernel⟩

/-- A virtual Hopf link next to an unknot with a virtual curl. -/
def virtualHopfNextToKink : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- Every piece of a disconnected diagram counts: a sphere next to a torus makes genus 1. -/
theorem genus_virtualHopfNextToKink : virtualHopfNextToKink.genus = 1 := by decide +kernel

/-- The supporting genus is at most the genus of every diagram of the link and is attained. -/
theorem supportingGenus_spec (X : OrientedDiagram) :
    (∀ Y, X.Equivalent Y → X.supportingGenus ≤ Y.genus) ∧
      ∃ Y, X.Equivalent Y ∧ Y.genus = X.supportingGenus :=
  ⟨fun Y h => Nat.sInf_le ⟨Y, h, rfl⟩,
    Nat.sInf_mem (s := {g | ∃ Y, X.Equivalent Y ∧ Y.genus = g}) ⟨_, X, .refl _, rfl⟩⟩

/-- The unknot with a virtual curl has supporting genus 0. -/
theorem supportingGenus_kinkVirtual : kinkVirtual.supportingGenus = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have h := (supportingGenus_spec kinkVirtual).1 (circles 1)
    (equivalent_of_move (.inr (.inr (.inr (.inr curl_virtual.2.2.1)))))
  exact h.trans_eq genus_circle
where
  genus_circle : (circles 1).genus = 0 := by decide +kernel

/-- The supporting genus belongs to the link, not to the diagram. -/
theorem supportingGenus_congr {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    X.supportingGenus = Y.supportingGenus := by
  refine congrArg sInf (Set.ext fun k => ?_)
  exact ⟨fun ⟨Z, hZ, hk⟩ => ⟨Z, .trans _ _ _ (.symm _ _ h) hZ, hk⟩,
    fun ⟨Z, hZ, hk⟩ => ⟨Z, .trans _ _ _ h hZ, hk⟩⟩

/-- The virtual Hopf link has supporting genus 1: it lies on the torus and on no sphere. -/
theorem supportingGenus_virtualHopf : virtualHopf.supportingGenus = 1 := by
  refine le_antisymm (((supportingGenus_spec virtualHopf).1 virtualHopf (.refl _)).trans_eq
    genus_virtual.1) ?_
  exact (one_le_supportingGenus_of_invariant virtualHopf
    (fun Z hZ => (Arrow.invariant_of_equivalent hZ).2 (by decide +kernel))
    (fun Z hZ s => Multiset.sum_eq_zero_iff.2 fun _ hn =>
      Arrow.loopSums_smooth_eq_zero_of_genus_eq_zero Z.toLinkDiagram Z.orientation hZ s hn)
    (by rw [ArrowPolynomialSanity.kDegree_virtualHopf])).1

open LaurentPolynomial MvPolynomial in
/-- The virtualised trefoil is a knot of supporting genus 1. -/
theorem supportingGenus_virtualisedTrefoil : virtualisedTrefoil.supportingGenus = 1 := by
  refine le_antisymm (((supportingGenus_spec virtualisedTrefoil).1 virtualisedTrefoil
    (.refl _)).trans_eq genus_virtualisedTrefoil) ?_
  refine (one_le_supportingGenus_of_invariant virtualisedTrefoil
    (fun Z hZ => (Arrow.invariant_of_equivalent hZ).2 (by decide +kernel))
    (fun Z hZ s => Multiset.sum_eq_zero_iff.2 fun _ hn =>
      Arrow.loopSums_smooth_eq_zero_of_genus_eq_zero Z.toLinkDiagram Z.orientation hZ s hn)
    ?_).1
  have hm : (Finsupp.single (1 : ℕ+) 2) ∈ virtualisedTrefoil.arrowPolynomial.support := by
    rw [ArrowPolynomialSanity.arrowPolynomial_virtualisedTrefoil, mem_support_iff,
      mul_comm _ (MvPolynomial.C (LaurentPolynomial.T (-5))),
      mul_comm _ (MvPolynomial.C (LaurentPolynomial.T 3)), X_pow_eq_monomial, coeff_C_mul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul,
      coeff_monomial, if_pos rfl, MvPolynomial.coeff_C,
      if_neg (by simp [eq_comm, Finsupp.single_eq_zero]), zero_add, mul_one, mul_one]
    refine mul_ne_zero (neg_ne_zero.2 (isUnit_T (R := ℤ) (-3)).ne_zero) (sub_ne_zero.2 fun h => ?_)
    exact absurd ((LaurentPolynomial.degree_T (R := ℤ) (-5)).symm.trans
      ((congrArg LaurentPolynomial.degree h).trans (LaurentPolynomial.degree_T 3))) (by decide)
  have h := Finset.le_sup (f := Finsupp.weight fun n : ℕ+ => (n : ℕ)) hm
  rw [Finsupp.weight_single] at h
  exact le_trans (by norm_num) h

/-- The torus is needed for the virtual Hopf link. -/
theorem genus_virtualHopf : virtualHopf.genus = 1 := by decide +kernel

/-- Two circles meeting in two virtual crossings lie on two spheres. -/
theorem genus_bigonVirtual : bigonVirtual.genus = 0 := by decide +kernel

/-- The supporting genus is that of the best diagram: this diagram of the unknot lies on a torus
and its supporting genus is 0. -/
theorem supportingGenus_curledBigon :
    curledBigon.genus = 1 ∧ curledBigon.supportingGenus = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  have h : IsClassicalMove2 curledBigon kinkVirtual := by decide +kernel
  rw [supportingGenus_congr (equivalent_of_move (.inr (.inr (.inl h)))),
    supportingGenus_kinkVirtual]

/-- The count under the genus is exact: twice the genus and the boundary circles together make the
classical crossings and twice the pieces. -/
theorem genus_euler (D : LinkDiagram) :
    2 * D.genus + numCycles D.nextCorner = D.numClassical + 2 * D.numPieces :=
  FurtherTheory.VirtualGenus.two_mul_genus_add D

/-- The genus is that of the closed surface: with a vertex for the square of each classical
crossing and one on each band at a virtual crossing, the arcs as edges and the boundary circles
as faces, `V - E + F = 2 c - 2 g` for the `c` components. -/
theorem genus_euler_characteristic (D : LinkDiagram) :
    CombinatorialMapB.numOrbits ({D.turn} : Set (Equiv.Perm D.code.Dart)) +
        CombinatorialMapB.numOrbits ({D.turn * D.code.edgePerm} : Set (Equiv.Perm D.code.Dart)) +
        2 * D.genus =
      CombinatorialMapB.numOrbits ({D.code.edgePerm} : Set (Equiv.Perm D.code.Dart)) +
        2 * CombinatorialMapB.numOrbits
          ({D.turn, D.code.edgePerm} : Set (Equiv.Perm D.code.Dart)) :=
  FurtherTheory.VirtualGenus.carrier_euler D

/-- The pieces are the connected components of the surface: ends are on one piece if they are
joined by arcs, by the squares of classical crossings and along single bands at virtual
crossings. -/
theorem numPieces_components (D : LinkDiagram) :
    D.numPieces = Nat.card (Quotient (Relation.EqvGen.setoid fun d e : D.code.Dart =>
      e = D.code.edge d ∨ (e.1 = d.1 ∧ (D.isVirtual d.1 = false ∨ e.2 = d.2 + 2)))) :=
  FurtherTheory.VirtualGenus.numPieces_eq_classes D

/-- Every classical diagram in the plane lies on spheres. -/
theorem genus_eq_zero_of_classical (D : LinkDiagram) (h : ∀ c, D.isVirtual c = false) :
    D.genus = 0 :=
  FurtherTheory.VirtualGenus.genus_eq_zero_of_no_virtual D h

/-- Curves with virtual crossings alone lie on spheres, however they cross each other. -/
theorem genus_eq_zero_of_virtual (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = true) :
    X.genus = 0 :=
  FurtherTheory.VirtualGenus.genus_eq_zero_of_all_virtual X h

/-- The virtual moves and the mixed move keep the surface of a diagram. -/
theorem genus_virtualMove {X Y : OrientedDiagram} (h : IsVirtualMove X Y) : X.genus = Y.genus :=
  FurtherTheory.VirtualGenus.genus_eq_of_isVirtualMove h

/-- An isotopy of the sphere keeps the surface of a diagram. -/
theorem genus_planarIsotopic {X Y : OrientedDiagram} (h : IsPlanarIsotopic X Y) :
    X.genus = Y.genus := by
  obtain ⟨-, e, r, hedge, hvirt, -, -⟩ := h
  exact (FurtherTheory.VirtualGenus.genus_congr e r hedge hvirt).symm

/-- The surface does not see which strand is over. -/
theorem genus_levels (D : LinkDiagram) (isOver : D.code.Dart → Bool)
    (h : ∀ c i, isOver (c, i + 1) = !isOver (c, i))
    (hv : ∀ c, D.isVirtual c = true → isOver (c, 1) = false) :
    (⟨{ D.code with isOver := isOver, isOver_rot := h }, D.isVirtual, hv⟩ : LinkDiagram).genus =
      D.genus :=
  FurtherTheory.VirtualGenus.genus_congr (Equiv.refl _) (fun _ => 0)
    (fun x i => by simp) fun _ => rfl

/-- A checkerboard colourable diagram and the ribbon graph of its black regions lie on one
surface. -/
theorem genus_ribbonGraph (D : LinkDiagram) (χ : D.code.Dart → Bool)
    (hχ : D.IsCheckerboardColouring χ) : (D.ribbonGraph χ hχ).genus = D.genus :=
  FurtherTheory.VirtualGenus.genus_eq_ribbonGraph_genus hχ

instance : Fact (IsPlanarPairing (gluing (n := 4)
    [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 12, 11, 3, 9, 8])) :=
  ⟨by decide +kernel⟩

/-- The closure of `σ₁ v₁ v₂²`: a virtual Hopf link and a circle that crosses one of its curves in
two virtual crossings. -/
def virtualHopfWithCircle : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 12, 11, 3, 9, 8]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A circle that crosses a diagram on the torus in virtual crossings alone is a piece of its own,
a sphere with two boundary circles capped, and leaves the genus 1. -/
theorem genus_virtualHopfWithCircle :
    virtualHopfWithCircle.genus = 1 ∧ virtualHopfWithCircle.numPieces = 2 ∧
      numCycles virtualHopfWithCircle.nextCorner = numCycles virtualHopf.nextCorner + 2 := by
  decide +kernel

instance : Fact (IsPlanarPairing (gluing (n := 6)
    [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 21, 18, 3, 9, 8, 23, 22, 12, 20, 19, 11, 17, 16])) :=
  ⟨by decide +kernel⟩

/-- The closure of `σ₁ v₁ v₂² σ₃ v₃`: two virtual Hopf links drawn across each other with
virtual crossings. -/
def crossedVirtualHopfs : OrientedDiagram where
  code :=
    { numCrossings := 6
      edge := gluing
          [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 21, 18, 3, 9, 8, 23, 22, 12, 20, 19, 11, 17, 16]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true, true, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- Two tori whose curves cross in virtual crossings alone are two pieces of total genus 2. -/
theorem genus_crossedVirtualHopfs :
    crossedVirtualHopfs.numPieces = 2 ∧ crossedVirtualHopfs.genus = 2 := by
  decide +kernel

end Virtual.SupportingGenusSanity
