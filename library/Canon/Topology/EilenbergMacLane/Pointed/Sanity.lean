/-
Sanity checks for pointed Eilenberg–MacLane spaces.
-/
import Canon.Topology.EilenbergMacLane.Pointed
import Canon.Topology.EilenbergMacLane.Sanity

/-!
# Sanity checks for `PointedEilenbergMacLaneOne`

Examples: the pointed circle is a pointed `K(ℤ, 1)` in which the loop winding `k` times is `k`,
and a pointed vector space is a pointed `K(1, 1)`.  Properties: the circle has exactly two identifications, an identification is bijective and
turns concatenation into the product, a base point carries the structure exactly when the space is
a `K(G, 1)`, and two identifications differ by a unique automorphism of `G`.  Non-examples: two
points, the circle for the trivial group and the 2-sphere.
-/

namespace PointedEilenbergMacLaneOne

open scoped Topology

variable {G H : Type*} [Group G] [Group H] {X : Type*} [TopologicalSpace X] {x : X}

/-! ### Properties -/

/-- The identification takes the concatenation `p` then `q` to the product, `p` first. -/
theorem fundamentalGroupEquiv_trans (T : PointedEilenbergMacLaneOne G X x) (p q : Path x x) :
    T.fundamentalGroupEquiv (FundamentalGroup.Concat.mk (p.trans q)) =
      T.fundamentalGroupEquiv (FundamentalGroup.Concat.mk p) *
        T.fundamentalGroupEquiv (FundamentalGroup.Concat.mk q) := by
  rw [← FundamentalGroup.Concat.mk_mul_mk, map_mul]

/-- Every element of `G` is the class of one homotopy class of loops at the base point. -/
theorem bijective_fundamentalGroupEquiv (T : PointedEilenbergMacLaneOne G X x) :
    Function.Bijective ⇑T.fundamentalGroupEquiv :=
  T.fundamentalGroupEquiv.bijective

/-- The space has trivial homotopy groups in the dimensions at least two. -/
theorem subsingleton_pi (T : PointedEilenbergMacLaneOne G X x) (y : X) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (π_ n X y) :=
  (T.isEilenbergMacLaneOne.2 y).2 n hn

/-- A base point of a space carries the structure of a pointed `K(G, 1)` exactly when the space
is a `K(G, 1)`. -/
theorem nonempty_iff : Nonempty (PointedEilenbergMacLaneOne G X x) ↔
    IsEilenbergMacLaneOneB G X := by
  refine ⟨fun ⟨T⟩ => T.isEilenbergMacLaneOne, fun h => ?_⟩
  obtain ⟨e⟩ := (h.2 x).1
  exact ⟨⟨h, e.op.trans (MulEquiv.inv' G).symm⟩⟩

/-- An isomorphism of groups carries a pointed `K(G, 1)` to a pointed `K(H, 1)`. -/
noncomputable def congr (T : PointedEilenbergMacLaneOne G X x) (e : G ≃* H) :
    PointedEilenbergMacLaneOne H X x :=
  ⟨T.isEilenbergMacLaneOne.congr_mulEquiv e, T.fundamentalGroupEquiv.trans e⟩

/-- Two identifications at one base point differ by exactly one automorphism of `G`. -/
theorem existsUnique_congr_eq (T T' : PointedEilenbergMacLaneOne G X x) :
    ∃! e : G ≃* G, T.congr e = T' := by
  obtain ⟨hT, φ⟩ := T
  obtain ⟨hT', φ'⟩ := T'
  refine ⟨φ.symm.trans φ', ?_, fun e he => ?_⟩
  · simp only [congr, mk.injEq]
    ext a
    simp
  · simp only [congr, mk.injEq] at he
    subst he
    ext g
    simp

/-! ### Examples -/

/-- The circle, pointed anywhere, is a pointed `K(ℤ, 1)` by the winding number. -/
noncomputable def circle (z : Circle) :
    PointedEilenbergMacLaneOne (Multiplicative ℤ) Circle z :=
  ⟨IsEilenbergMacLaneOneB.circle,
    (Circle.fundamentalGroupEquiv z).op.trans MulOpposite.opMulEquiv.symm⟩

/-- In the pointed circle the loop winding `k` times is the integer `k`. -/
theorem circle_loop (a : ℝ) (k : ℤ) :
    (circle (Circle.exp a)).fundamentalGroupEquiv
      (FundamentalGroup.Concat.mk (Circle.loop a k)) = Multiplicative.ofAdd k :=
  Circle.fundamentalGroupEquiv_loop a k

/-- The circle pointed at `1` is a pointed `K(ℤ, 1)` in exactly two ways, one for each
generator of `ℤ`. -/
theorem card_circle :
    Nat.card (PointedEilenbergMacLaneOne (Multiplicative ℤ) Circle 1) = 2 := by
  let e : PointedEilenbergMacLaneOne (Multiplicative ℤ) Circle 1 ≃
      MulAut (Multiplicative ℤ) :=
    { toFun := fun T => (circle 1).fundamentalGroupEquiv.symm.trans T.fundamentalGroupEquiv
      invFun := fun a => (circle 1).congr a
      left_inv := fun T => by
        obtain ⟨h, φ⟩ := T
        simp only [congr, mk.injEq]
        ext a
        simp
      right_inv := fun a => by
        ext g
        simp [congr] }
  rw [Nat.card_congr e, Nat.card_congr (AddEquiv.toMultiplicative (G := ℤ) (H := ℤ)).symm]
  rw [Nat.card_eq_two_iff]
  refine ⟨AddEquiv.refl ℤ, AddEquiv.neg ℤ, fun h => ?_, Set.eq_univ_of_forall fun f => ?_⟩
  · simpa using DFunLike.congr_fun h 1
  · rcases Int.addEquiv_eq_refl_or_neg f with h | h <;> simp [h]

/-- A pointed Euclidean space is a pointed `K(1, 1)`. -/
theorem nonempty_euclideanSpace (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Nonempty (PointedEilenbergMacLaneOne Unit (EuclideanSpace ℝ (Fin n)) v) :=
  nonempty_iff.2 (IsEilenbergMacLaneOneB.euclideanSpace n)

/-! ### Non-examples -/

/-- Two points with a base point are no pointed `K(1, 1)`, although the fundamental group there
is trivial: the space is not path-connected. -/
theorem isEmpty_bool : IsEmpty (PointedEilenbergMacLaneOne Unit Bool false) :=
  ⟨fun T => IsEilenbergMacLaneOneB.not_unit_bool T.isEilenbergMacLaneOne⟩

/-- The pointed circle is no pointed `K(1, 1)`. -/
theorem isEmpty_addCircle (p : ℝ) [Fact (0 < p)] :
    IsEmpty (PointedEilenbergMacLaneOne Unit (AddCircle p) 0) :=
  ⟨fun T => IsEilenbergMacLaneOneB.not_unit_addCircle p T.isEilenbergMacLaneOne⟩

/-- The simply connected 2-sphere is no pointed `K(1, 1)`. -/
theorem isEmpty_sphere_two (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsEmpty (PointedEilenbergMacLaneOne Unit (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v) :=
  ⟨fun T => IsEilenbergMacLaneOneB.not_sphere_two Unit T.isEilenbergMacLaneOne⟩

end PointedEilenbergMacLaneOne
