import Canon.RepresentationTheory.Groupoid.TwoRepresentation
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Models.CircleOneType

universe w v u u₁ v₁ w₁

open CategoryTheory Bicategory
open scoped Topology

namespace TwoRepresentationSanity

/-- In a discrete space every homotopy group `πᵢ`, `i > 0`, is trivial. -/
theorem subsingleton_homotopyGroup_of_discrete (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] (i : ℕ) (hi : 0 < i) (x : X) : Subsingleton (π_ i X x) := by
  have h0 : (0 : Fin i → unitInterval) ∈ Cube.boundary (Fin i) := ⟨⟨0, hi⟩, Or.inl rfl⟩
  have hsub : Subsingleton (GenLoop (Fin i) X x) := ⟨fun p q => GenLoop.ext p q fun y => by
    have ep : p y = p 0 := PreconnectedSpace.constant inferInstance (map_continuous p.1)
    have eq : q y = q 0 := PreconnectedSpace.constant inferInstance (map_continuous q.1)
    rw [ep, eq, GenLoop.boundary p 0 h0, GenLoop.boundary q 0 h0]⟩
  show Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin i) x))
  infer_instance

/-- In a discrete space two points lie in the same path component only if they are equal. -/
theorem zerothHomotopy_mk_injective_of_discrete (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : Function.Injective (ZerothHomotopy.mk : X → ZerothHomotopy X) := by
  intro a b h
  obtain ⟨γ⟩ := (Quotient.exact h : Joined a b)
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa only [Path.source, Path.target] using this

/-- A discrete space is a 0-groupoid (a set). -/
theorem isNTruncated_zero_of_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    IsNTruncated 0 X :=
  fun i hi x => subsingleton_homotopyGroup_of_discrete X i hi x

/-- The discrete two-point space is a 0-groupoid with two components: truncation leaves `π₀`
free. -/
theorem bool_isNTruncated_zero_and_nontrivial :
    IsNTruncated 0 Bool ∧ Nontrivial (ZerothHomotopy Bool) :=
  ⟨isNTruncated_zero_of_discrete Bool, ⟨⟨.mk true, .mk false,
    fun h => nomatch zerothHomotopy_mk_injective_of_discrete Bool h⟩⟩⟩

/-- Non-instance: the circle is not a 0-groupoid (`π₁(S¹, 1)` is nontrivial). The covering
`exp : ℝ → S¹` lifts some loop at `1` to a path from `0` to `2π`, which the trivial loop cannot
do. -/
theorem not_isNTruncated_zero_circle : ¬ IsNTruncated 0 Circle := by
  intro h
  have hs := h 1 one_pos 1
  have : Subsingleton (FundamentalGroup Circle 1) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Circle) (x := 1)).symm.injective.subsingleton
  let e : (Circle.exp ⁻¹' {1}) := ⟨0, by simp⟩
  obtain ⟨γ, hγ⟩ := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_surjective e
    (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))
  rw [Subsingleton.elim γ 1, map_one] at hγ
  have := congrArg (fun g => ((Multiplicative.toAdd g.unop :
    AddSubgroup.zmultiples (2 * Real.pi)) : ℝ)) hγ
  simp only [MulOpposite.unop_one, toAdd_one, ZeroMemClass.coe_zero, MulOpposite.unop_op,
    toAdd_ofAdd] at this
  linarith [Real.pi_pos]

/-- Every homotopy group of the one-point space is trivial. -/
theorem subsingleton_homotopyGroup_punit (i : ℕ) (x : PUnit.{u + 1}) :
    Subsingleton (π_ i PUnit.{u + 1} x) := by
  have hsub : Subsingleton (GenLoop (Fin i) PUnit.{u + 1} x) :=
    ⟨fun p q => GenLoop.ext p q fun _ => Subsingleton.elim _ _⟩
  show Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin i) x))
  infer_instance

/-- Degenerate case: the one-point space (the trivial group) is a `k`-fold monoidal `n`-group
for all `k`, `n`. -/
theorem isKFoldMonoidalNGroup_punit (k n : ℕ) : IsKFoldMonoidalNGroup k n PUnit.{u + 1} where
  isNTruncated i _ x := subsingleton_homotopyGroup_punit i x
  subsingleton_zerothHomotopy _ := inferInstance
  pathConnectedSpace _ := { nonempty := ⟨PUnit.unit⟩, joined := fun _ _ => Joined.refl _ }
  subsingleton_homotopyGroup i x _ _ := subsingleton_homotopyGroup_punit i x

/-- Characterisation (the fields of `IsNGroup 1`): a 1-group `(*, π₁)` is path connected and
`π₁` is its only homotopy group. -/
theorem isNGroup_one {X : Type u} [TopologicalSpace X] (h : IsNGroup 1 X) :
    PathConnectedSpace X ∧ ∀ i : ℕ, 1 < i → ∀ x : X, Subsingleton (π_ i X x) :=
  ⟨h.pathConnectedSpace one_pos, fun i hi x => h.isNTruncated i hi x⟩

/-- Characterisation (the fields of `IsKFoldMonoidalNGroup 2 1`): a 2-fold monoidal 1-group
`(*, *, π₂)` is path connected and `π₂` is its only homotopy group. -/
theorem isKFoldMonoidalNGroup_two_one {X : Type u} [TopologicalSpace X]
    (h : IsKFoldMonoidalNGroup 2 1 X) :
    PathConnectedSpace X ∧ ∀ i : ℕ, 0 < i → i ≠ 2 → ∀ x : X, Subsingleton (π_ i X x) := by
  refine ⟨h.pathConnectedSpace two_pos, fun i hi h2 x => ?_⟩
  rcases Nat.lt_or_gt_of_ne h2 with hlt | hgt
  · exact h.subsingleton_homotopyGroup i x hi hlt
  · exact h.isNTruncated i hgt x

/-- Test (a group is a grouplike monoidal 0-groupoid, denoted `π₁`): in a 1-group the group
`π₁(X, x)` does not depend on the basepoint, so ⸢the group `π₁`⸣ of a 1-group is well defined. -/
theorem isNGroup_one_pi1_mulEquiv {X : Type u} [TopologicalSpace X] (h : IsNGroup 1 X)
    (x y : X) : Nonempty (π_ 1 X x ≃* π_ 1 X y) := by
  have := h.pathConnectedSpace one_pos
  exact ⟨HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).trans
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm)⟩

/-- Degenerate case `k = n = 0`: a 0-fold monoidal 0-group is a `(-1)`-groupoid, and the empty
space is one. -/
theorem isKFoldMonoidalNGroup_zero_zero_empty : IsKFoldMonoidalNGroup 0 0 Empty where
  isNTruncated _ _ x := x.elim
  subsingleton_zerothHomotopy _ :=
    ⟨fun a _ => ZerothHomotopy.mk_surjective a |>.elim fun x _ => x.elim⟩
  pathConnectedSpace h := absurd h (lt_irrefl 0)
  subsingleton_homotopyGroup _ x _ _ := x.elim

/-- Non-instance, `k = n = 0`: two discrete points form a 0-groupoid but not a `(-1)`-groupoid,
so they are not a 0-fold monoidal 0-group (the level `n + k - 1` is `-1`, not `0`). -/
theorem not_isKFoldMonoidalNGroup_zero_zero_bool : ¬ IsKFoldMonoidalNGroup 0 0 Bool := fun h =>
  have := h.subsingleton_zerothHomotopy rfl
  nomatch zerothHomotopy_mk_injective_of_discrete Bool
    (Subsingleton.elim (ZerothHomotopy.mk true) (ZerothHomotopy.mk false))

/-- Non-instance: the empty space is not an `n`-group (`n`-groups are nonempty). -/
theorem not_isNGroup_empty (n : ℕ) : ¬ IsNGroup n Empty := fun h =>
  (h.pathConnectedSpace one_pos).nonempty.elim fun x => x.elim

/-- Non-instance: two discrete points do not form an `n`-group (not connected). -/
theorem not_isNGroup_bool (n : ℕ) : ¬ IsNGroup n Bool := fun h => by
  have := h.pathConnectedSpace one_pos
  obtain ⟨γ⟩ := PathConnectedSpace.joined true false
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp only [Path.source, Path.target, Bool.true_eq_false] at this

/-- A groupoid, as a locally discrete bicategory (trivial `π₂`), is a 2-groupoid. -/
theorem isTwoGroupoid_locallyDiscrete (G : Type u₁) [Groupoid.{v₁} G] :
    IsTwoGroupoid (LocallyDiscrete G) where
  isLocallyGroupoid a b := inferInstanceAs (IsGroupoid (Discrete (a.as ⟶ b.as)))
  exists_weakInverse {a b} f := ⟨(Discrete.mk (Groupoid.inv f.as) : b ⟶ a),
    ⟨eqToIso (Discrete.ext (by simp only [Groupoid.inv_eq_inv, LocallyDiscrete.comp_as,
      IsIso.hom_inv_id, LocallyDiscrete.id_as]))⟩,
    ⟨eqToIso (Discrete.ext (by simp only [Groupoid.inv_eq_inv, LocallyDiscrete.comp_as,
      IsIso.inv_hom_id, LocallyDiscrete.id_as]))⟩⟩

/-- Non-instance: the multiplicative monoid `ℕ`, as a one-object locally discrete bicategory,
is not a 2-groupoid: the 1-morphism `0` is not an equivalence. -/
theorem not_isTwoGroupoid_nat : ¬ IsTwoGroupoid (LocallyDiscrete (SingleObj ℕ)) := by
  intro h
  obtain ⟨g, ⟨e⟩, -⟩ := h.exists_inverse (a := ⟨SingleObj.star ℕ⟩) (b := ⟨SingleObj.star ℕ⟩)
    (Discrete.mk (0 : ℕ))
  have h1 := congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.hom)
  rw [LocallyDiscrete.comp_as, LocallyDiscrete.id_as, SingleObj.comp_as_mul,
    SingleObj.id_as_one] at h1
  simp only [reduceCtorEq] at h1

variable (K : Type w) [Field K]

/-- Representations of the point with trivial automorphism group are vector spaces,
`Rep(*, *) ≌ Vect`. -/
theorem groupoidRep_point : Nonempty (GroupoidRep K (Discrete PUnit.{u + 1}) ≌ FGModuleCat.{w} K) :=
  ⟨Functor.equiv⟩

/-- The values of a groupoid representation are finite-dimensional (`Vect` is finite-dimensional
vector spaces). -/
theorem groupoidRep_finiteDimensional {G : Type u₁} [Groupoid.{v₁} G] (V : GroupoidRep K G)
    (x : G) : FiniteDimensional K (V.obj x) :=
  inferInstance

/-- Agreement: for a group `G`, `Rep(*, G)` is Mathlib's `FDRep K G`. -/
theorem groupoidRep_singleObj_equiv_fdRep (G : Type w) [Group G] :
    Nonempty (GroupoidRep K (SingleObj G) ≌ FDRep K G) :=
  ⟨(Action.functorCategoryEquivalence _ _).symm⟩

/-- Agreement: `S`-graded vector spaces are `S`-indexed families of vector spaces. -/
theorem gradedVect_equiv_pi (S : Type u₁) :
    Nonempty (GradedVect K S ≌ (S → FGModuleCat.{w} K)) :=
  ⟨(piEquivalenceFunctorDiscrete S (FGModuleCat.{w} K)).symm⟩

/-- The grading is remembered: a `Bool`-graded space with `K` in degree `true` and `0` in degree
`false`. -/
theorem gradedVect_bool_finrank : ∃ V : GradedVect K Bool,
    Module.finrank K (V.obj ⟨true⟩) = 1 ∧ Module.finrank K (V.obj ⟨false⟩) = 0 :=
  ⟨Discrete.functor fun b => cond b (FGModuleCat.of K (Fin 1 → K)) (FGModuleCat.of K (Fin 0 → K)),
    Module.finrank_fin_fun K, Module.finrank_fin_fun K⟩

/-- The values of a 2-representation are finite semisimple and Hom-finite (objects of `2Vect`,
not merely linear categories). -/
theorem twoGroupoidRep_value_finiteSemisimple {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [IsTwoGroupoid B] (V : TwoGroupoidRep.{w, v} K B) (x : B) :
    IsFiniteSemisimpleCategory (V.toPseudofunctor.obj x).carrier ∧
      Linear.HomFinite K (V.toPseudofunctor.obj x).carrier :=
  ⟨inferInstance, inferInstance⟩

/-- A 2-representation is a weak (pseudo) 2-functor, not a lax one: its unit comparison
`V(𝟙 x) ⟶ 𝟙 (V x)` is invertible. -/
theorem twoGroupoidRep_mapId_isIso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [IsTwoGroupoid B] (V : TwoGroupoidRep.{w, v} K B) (x : B) :
    IsIso (V.toPseudofunctor.mapId x).hom :=
  inferInstance

/-- Agreement: 2-representations of a groupoid with trivial `π₂` are the graded 2-vector spaces
`2Vect(π₀, π₁) = [(π₀, π₁, *), 2Vect]`. -/
theorem twoGroupoidRep_locallyDiscrete (G : Type u₁) [Groupoid.{v₁} G] :
    letI := isTwoGroupoid_locallyDiscrete G
    TwoGroupoidRep.{w, v} K (LocallyDiscrete G) = GradedTwoVect.{w, v} K G :=
  rfl

/-- Non-vacuity: every object `c` of `2Vect` is the value at `x` of a 2-representation of any
2-groupoid (the constant one, all 1-cells acting by `𝟙 c`). -/
theorem twoGroupoidRep_exists_obj {B : Type u₁} [Bicategory.{w₁, v₁} B] [IsTwoGroupoid B]
    (c : FinSemisimpleLinCat.{w, v, v + 1} K) (x : B) :
    ∃ V : TwoGroupoidRep.{w, v} K B, V.toPseudofunctor.obj x = c :=
  ⟨⟨{ obj _ := c
      map _ := 𝟙 c
      map₂ _ := 𝟙 _
      mapId _ := Iso.refl _
      mapComp _ _ := (λ_ (𝟙 c)).symm
      map₂_whisker_left := by
        intros; simp only [Iso.symm_hom, unitors_inv_equal, whiskerLeft_id, Iso.symm_inv,
          unitors_equal, Category.id_comp, Iso.inv_hom_id]
      map₂_whisker_right := by
        intros; simp only [Iso.symm_hom, unitors_inv_equal, whiskerRight_id, Category.id_comp,
          Iso.hom_inv_id, Iso.symm_inv, unitors_equal, Iso.inv_hom_id]
      map₂_associator := by
        intros; simp only [Iso.symm_hom, unitors_inv_equal, whiskerRight_id,
          Iso.hom_inv_id_assoc, Iso.symm_inv, unitors_equal, whiskerLeft_rightUnitor,
          Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      map₂_left_unitor := by
        intros; simp only [Iso.symm_hom, unitors_inv_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Iso.inv_hom_id]
      map₂_right_unitor := by
        intros; simp only [Iso.symm_hom, unitors_inv_equal, Iso.refl_hom, whiskerLeft_id,
          Category.id_comp, Iso.inv_hom_id] }⟩, rfl⟩

/-- Degenerate case: the empty 2-groupoid has at most one 2-representation (any two
pseudofunctors out of it agree), as for `[∅, 2Vect]`. -/
theorem twoGroupoidRep_empty_subsingleton :
    letI := isTwoGroupoid_locallyDiscrete (Discrete PEmpty.{u₁ + 1})
    Subsingleton (TwoGroupoidRep.{w, v} K (LocallyDiscrete (Discrete PEmpty.{u₁ + 1}))) := by
  refine ⟨fun ⟨V⟩ ⟨W⟩ => ?_⟩
  congr 1
  obtain ⟨⟨⟨⟨objV, mapV⟩, map₂V⟩, _, _⟩, mapIdV, mapCompV, _, _, _, _, _⟩ := V
  obtain ⟨⟨⟨⟨objW, mapW⟩, map₂W⟩, _, _⟩, mapIdW, mapCompW, _, _, _, _, _⟩ := W
  obtain rfl : objV = objW := funext fun x => x.as.as.elim
  obtain rfl : @mapV = @mapW := funext fun x => x.as.as.elim
  obtain rfl : @map₂V = @map₂W := funext fun x => x.as.as.elim
  obtain rfl : @mapIdV = @mapIdW := funext fun x => x.as.as.elim
  obtain rfl : @mapCompV = @mapCompW := funext fun x => x.as.as.elim
  rfl

/-- Truncation is monotone in the level: an `m`-groupoid is an `n`-groupoid for `m ≤ n`. -/
theorem isNTruncated_mono {X : Type u} [TopologicalSpace X] {m n : ℕ} (hmn : m ≤ n)
    (h : IsNTruncated m X) : IsNTruncated n X :=
  fun i hi x => h i (lt_of_le_of_lt hmn hi) x

/-- The discrete space `ℕ` is a 0-groupoid with infinitely many path components: truncation says
nothing about `π₀`. -/
theorem nat_isNTruncated_zero_and_infinite :
    IsNTruncated 0 ℕ ∧ Infinite (ZerothHomotopy ℕ) :=
  ⟨isNTruncated_zero_of_discrete ℕ,
    Infinite.of_injective _ (zerothHomotopy_mk_injective_of_discrete ℕ)⟩

/-- Degenerate witness (part (a)): the one-point space is a `1`-fold monoidal `1`-group — the
trivial group `(∗, ∗)`. No binders; `PUnit` is a degenerate literal. -/
theorem isKFoldMonoidalNGroup_one_one_punit : IsKFoldMonoidalNGroup 1 1 PUnit.{1} :=
  isKFoldMonoidalNGroup_punit 1 1

/-- A 1-group `(∗, π₁)` is a 1-groupoid: its truncation field, at level `n + k - 1 = 1`, already
kills `π₂`. Catches a definition truncating at `n + k` instead of `n + k - 1` (under which the
truncation field says nothing about `π₂` of a 1-group, and e.g. `S²` would count as one).
Catalogue: qt-def-n-group-connected-n-groupoid-k-fold-monoidal-n-group. -/
theorem isNGroup_one_pi_two_subsingleton {X : Type u} [TopologicalSpace X] (h : IsNGroup 1 X)
    (x : X) :
    letI := h.isNTruncated 2 (by norm_num) x
    ∀ a b : π_ 2 X x, a = b :=
  fun a b => @Subsingleton.elim _ (h.isNTruncated 2 (by norm_num) x) a b

end TwoRepresentationSanity

namespace TwoRepresentationSanity

open scoped Topology

/-- The notion of a `k`-fold monoidal `n`-group is the one of Douglas–Reutter, Notation 1.4.17
(p. 33); the circle itself is not an example given there.
The circle `S¹` is a `1`-fold monoidal `1`-group, i.e. a 1-group `(∗, π₁)`; `π₁` is proved
infinite, `π₁ ≅ ℤ` is not proved here. At `k = n = 1` the fields `subsingleton_homotopyGroup`
(the clause `0 < i < k` is empty) and `subsingleton_zerothHomotopy` are vacuous.
Identification: the carrier is Mathlib's unit circle `Circle ⊆ ℂ`; it is path connected (one
component), and `πᵢ(S¹, x)` is trivial for every `i ≥ 2` (covering `ℝ → S¹`), while
`π₁(S¹, 1)` is infinite (`circle_pi_one_infinite`), so this is not the point. -/
theorem isKFoldMonoidalNGroup_one_one_circle : IsKFoldMonoidalNGroup 1 1 Circle :=
  { isNTruncated := fun i hi x => CircleOneType.subsingleton_homotopyGroup_circle i hi x
    subsingleton_zerothHomotopy := fun h => absurd h (by norm_num)
    pathConnectedSpace := fun _ => inferInstance
    subsingleton_homotopyGroup := fun _ _ _ h1 => absurd h1 (by omega) }

/-- The group `π₁(S¹, 1)` of the 1-group `isKFoldMonoidalNGroup_one_one_circle` is infinite
(it maps onto the deck group `2πℤ` of the covering `exp : ℝ → S¹`). -/
theorem circle_pi_one_infinite : Infinite (π_ 1 Circle 1) :=
  CircleOneType.infinite_pi_one_circle

/-- The circle is a 1-groupoid and not a 0-groupoid: its `π_i` vanish for `i ≥ 2`, and `π₁` is
infinite. -/
theorem circle_isNTruncated_one_and_not_zero :
    IsNTruncated 1 Circle ∧ ¬ IsNTruncated 0 Circle :=
  ⟨isKFoldMonoidalNGroup_one_one_circle.isNTruncated, fun h => by
    have := h 1 one_pos (1 : Circle)
    have := circle_pi_one_infinite
    exact not_finite (π_ 1 Circle 1)⟩

/-- Well-definedness of the notation; not an assertion of the source (Notation 1.4.17 states no
theorem) and not a separation. The general `isNGroup_one_pi1_mulEquiv` read at the circle; it
holds in every path connected space, the point included. Notation 1.4.17 (printed and pdf
p. 33) says a group, as a grouplike monoidal 0-groupoid, is ⸢denoted π1⸣. At the circle,
`π₁(S¹, x) ≃* π₁(S¹, y)` for all base points `x`, `y`. -/
theorem circle_pi1_basepoint_mulEquiv (x y : Circle) :
    Nonempty (π_ 1 Circle x ≃* π_ 1 Circle y) :=
  isNGroup_one_pi1_mulEquiv isKFoldMonoidalNGroup_one_one_circle x y

/-- Separation from the degenerate term on record (`isKFoldMonoidalNGroup_one_one_punit`, the
point): the group `π₁` of the circle is not in bijection with that of the point, which is
trivial. -/
theorem circle_pi_one_ne_punit :
    IsEmpty (π_ 1 Circle 1 ≃ π_ 1 PUnit.{1} PUnit.unit) := by
  refine ⟨fun e => ?_⟩
  have := circle_pi_one_infinite
  have := subsingleton_homotopyGroup_punit.{0} 1 PUnit.unit
  have := Finite.of_injective e e.injective
  exact not_finite (π_ 1 Circle 1)

/-- The point as a `1`-fold monoidal `1`-group (the trivial group `(∗, ∗)`), the degenerate
term. The same statement as `isKFoldMonoidalNGroup_one_one_punit`, under a short name. -/
theorem kFoldNGroup_punit : IsKFoldMonoidalNGroup 1 1 PUnit.{1} :=
  isKFoldMonoidalNGroup_punit 1 1

/-- The circle `S¹` as a `1`-fold monoidal `1`-group `(∗, π₁)` (`k = n = 1`, `π₁` infinite);
Douglas–Reutter, Notation 1.4.17, p. 33, gives the notion only, not this example.
The same statement as `isKFoldMonoidalNGroup_one_one_circle`, under a short name. -/
theorem kFoldNGroup_circle : IsKFoldMonoidalNGroup 1 1 Circle :=
  isKFoldMonoidalNGroup_one_one_circle

/-- Non-example: the clause `0 < i < k` can bite; it is empty at `kFoldNGroup_circle`. The
circle is a path connected 2-groupoid but not a `2`-fold monoidal `1`-group, since `π₁(S¹, 1)`
is infinite, not trivial. -/
theorem circle_not_kFoldNGroup_two_one :
    IsNTruncated 2 Circle ∧ PathConnectedSpace Circle ∧ ¬ IsKFoldMonoidalNGroup 2 1 Circle := by
  refine ⟨isNTruncated_mono (m := 1) one_le_two
    isKFoldMonoidalNGroup_one_one_circle.isNTruncated, inferInstance, fun h => ?_⟩
  have := h.subsingleton_homotopyGroup 1 1 one_pos one_lt_two
  have := circle_pi_one_infinite
  exact not_finite (π_ 1 Circle 1)

/-- Non-example: the circle is not a `0`-group (a connected `0`-groupoid): the truncation clause
bites, since `π₁(S¹, 1)` is nontrivial. -/
theorem not_isNGroup_zero_circle : ¬ IsNGroup 0 Circle := fun h =>
  not_isNTruncated_zero_circle h.isNTruncated

end TwoRepresentationSanity
