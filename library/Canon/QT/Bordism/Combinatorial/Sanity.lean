import Canon.QT.Bordism.Combinatorial
import Mathlib.Data.Fintype.Perm

namespace Bordism.Combinatorial.Sanity

open CategoryTheory MonoidalCategory Bordism.Combinatorial OrientedPoints OneCob

/-- Carqueville–Runkel's object (3.2) `•+ ⊔ •− ⊔ •+ ⊔ •−`. -/
def crSource : OrientedPoints := ⟨Fin 4, ![true, false, true, false]⟩

/-- The object `•+ ⊔ •−`. -/
def crTarget : OrientedPoints := ⟨Fin 2, ![true, false]⟩

/-- The gluing data of a morphism of the shape of Carqueville–Runkel (3.3): a cap on the source
points `0, 1`, a strand from source `2` to target `0`, a strand from target `1` to source `3`. -/
def crNF : NormalForm (Fin 4) (Fin 2) :=
  ⟨Components.ker (Sum.elim ![(0 : Fin 3), 0, 1, 2] ![1, 2]), 0⟩

/-- The gluing data above is an oriented 1-manifold `crSource → crTarget`. -/
theorem crNF_isOneManifold : IsOneManifold crSource crTarget crNF := by
  unfold IsOneManifold Components.IsPairing
  decide

/-- Carqueville–Runkel's morphism (3.3)-shape
`•+ ⊔ •− ⊔ •+ ⊔ •− → •+ ⊔ •−`. -/
def crMorphism : OneCob.Hom crSource crTarget := ofNF crNF crNF_isOneManifold

/-- The S-diagram on `•+`, as the zigzag identity of the rigid structure.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem zigzag_plus :
    η_ plusPt plusPt.dual ▷ plusPt ≫ (α_ _ _ _).hom ≫ plusPt ◁ ε_ plusPt plusPt.dual =
      (λ_ plusPt).hom ≫ (ρ_ plusPt).inv :=
  ExactPairing.evaluation_coevaluation _ _

/-- The S-diagram on `•+`, on raw data: the glued arcs join the source `+` to the target `+` and
no circle is formed.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem zigzag_plus_raw :
    OneCob.Hom.circles (η_ plusPt plusPt.dual ▷ plusPt ≫ (α_ _ _ _).hom ≫
      plusPt ◁ ε_ plusPt plusPt.dual) = 0 := by
  decide

/-- The source `+` of the S-diagram on `•+`, as a tail. -/
def zzTail : (𝟙_ OrientedPoints ⊗ plusPt).Tail (plusPt ⊗ 𝟙_ OrientedPoints) :=
  Sum.inl ⟨(Sum.inr 0 : Empty ⊕ Fin 1), rfl⟩

/-- The target `+` of the S-diagram on `•+`, as a head. -/
def zzHead : (𝟙_ OrientedPoints ⊗ plusPt).Head (plusPt ⊗ 𝟙_ OrientedPoints) :=
  Sum.inr ⟨(Sum.inl 0 : Fin 1 ⊕ Empty), rfl⟩

/-- The S-diagram on `•+`, on raw data: the arc from the source `+` ends at the target `+`.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem zigzag_plus_arc :
    OneCob.Hom.arc (η_ plusPt plusPt.dual ▷ plusPt ≫ (α_ _ _ _).hom ≫
      plusPt ◁ ε_ plusPt plusPt.dual) zzTail = zzHead := by
  decide

/-- The `−` point is the dual of the `+` point (the dual has the opposite sign), and `•+` is not
isomorphic to `•−` (no morphism preserves the signs of a single point).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem dual_plus_is_minus :
    Nonempty (plusPt.dual ≅ minusPt) ∧ IsEmpty (plusPt ⟶ minusPt) :=
  ⟨⟨isoOfEquiv (M := plusPt.dual) (N := minusPt) (Equiv.refl (Fin 1)) (fun _ => rfl)⟩,
    ⟨fun f => by
      rcases OneCob.Hom.arc f (Sum.inl ⟨(0 : Fin 1), rfl⟩) with ⟨x, hx⟩ | ⟨x, hx⟩
      · simp [plusPt] at hx
      · simp [minusPt] at hx⟩⟩

/-- The circle `∅ → •+ ⊔ •− → •− ⊔ •+ → ∅` has one closed component and is
not the empty
bordism (the circle count is part of the morphism).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem circle_count :
    OneCob.Hom.circles circle = 1 ∧ circle ≠ 𝟙 (𝟙_ OrientedPoints) := by
  decide

/-- Gluing the arc `∅ → •− ⊔ •+` to the arc `•− ⊔ •+ → ∅` forms one loop in
the middle.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem loop_in_middle :
    OneCob.Hom.circles (η_ plusPt.dual plusPt ≫ ε_ plusPt plusPt.dual) = 1 := by
  decide

/-- Circle counts add under composition and under disjoint union (`End ∅ = ℕ`).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem circles_add :
    OneCob.Hom.circles (circle ≫ circle) = 2 ∧ OneCob.Hom.circles
        (circle ⊗ₘ circle) = 2 := by
  decide

/-- An isomorphism of `Cob(1)` has no circles.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem iso_circles_zero {X Y : OrientedPoints} (f : X ≅ Y) : OneCob.Hom.circles f.hom = 0 := by
  have h := congrArg OneCob.Hom.circles f.hom_inv_id
  change Multiset.card (NormalForm.comp (toNF f.hom) (toNF f.inv)).closed =
    Multiset.card (NormalForm.ofEquiv (Equiv.refl X.Pt)).closed at h
  simp only [NormalForm.comp, toNF, NormalForm.ofEquiv, Multiset.card_add,
    Multiset.card_replicate, Multiset.card_zero] at h
  omega

/-- Khovanov's object `m` with `m = 2`: two plus and two minus points. -/
abbrev khTwo : OrientedPoints := ⟨Fin 4, ![true, true, false, false]⟩

/-- The cylinders along the transposition of the two plus points of `2`. -/
def khSwapPlus : khTwo ≅ khTwo :=
  isoOfEquiv (M := khTwo) (N := khTwo) (Equiv.swap (0 : Fin 4) (1 : Fin 4)) (by decide)

/-- The cylinders along the transposition of the two minus points of `2`. -/
def khSwapMinus : khTwo ≅ khTwo :=
  isoOfEquiv (M := khTwo) (N := khTwo) (Equiv.swap (2 : Fin 4) (3 : Fin 4)) (by decide)

/-- The cylinders along both transpositions. -/
def khSwapBoth : khTwo ≅ khTwo :=
  isoOfEquiv (M := khTwo) (N := khTwo)
    ((Equiv.swap (0 : Fin 4) (1 : Fin 4)).trans (Equiv.swap (2 : Fin 4) (3 : Fin 4))) (by decide)

/-- The four sign-preserving permutations of the points of `2` (`S₂ × S₂`) give four distinct
isomorphisms.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem mapping_class_group_two :
    khSwapPlus.hom ≠ 𝟙 khTwo ∧ khSwapMinus.hom ≠ 𝟙 khTwo ∧
      khSwapBoth.hom ≠ 𝟙 khTwo ∧
      khSwapPlus.hom ≠ khSwapMinus.hom ∧ khSwapPlus.hom ≠ khSwapBoth.hom ∧
      khSwapMinus.hom ≠ khSwapBoth.hom := by
  decide

/-- The plus point `0` of `2`, as a tail. -/
def khTail0 : khTwo.Tail khTwo := Sum.inl ⟨(0 : Fin 4), rfl⟩

/-- The plus point `1` of `2`, as a tail. -/
def khTail1 : khTwo.Tail khTwo := Sum.inl ⟨(1 : Fin 4), rfl⟩

/-- The target minus point `2`, as a tail. -/
def khTail2 : khTwo.Tail khTwo := Sum.inr ⟨(2 : Fin 4), rfl⟩

/-- The target plus point `0`, as a head. -/
def khHead0 : khTwo.Head khTwo := Sum.inr ⟨(0 : Fin 4), rfl⟩

/-- The target plus point `1`, as a head. -/
def khHead1 : khTwo.Head khTwo := Sum.inr ⟨(1 : Fin 4), rfl⟩

/-- The source minus point `3`, as a head. -/
def khHead3 : khTwo.Head khTwo := Sum.inl ⟨(3 : Fin 4), rfl⟩

/-- An isomorphism given by a sign-preserving permutation joins source points to target points
only (no arc returns to the side it started from): here the plus points `0, 1` cross to the target
plus points `1, 0` and the target minus point `2` to the source minus point `3`.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem iso_arcs_cross :
    OneCob.Hom.arc khSwapBoth.hom khTail0 = khHead1 ∧
      OneCob.Hom.arc khSwapBoth.hom khTail1 = khHead0 ∧
      OneCob.Hom.arc khSwapBoth.hom khTail2 = khHead3 := by
  decide

/-- `Hom(∅, ∅) ≃ ℕ` by the number of circles; the identity of `∅` is the empty 1-manifold.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem hom_unit_unit :
    ∃ e : (𝟙_ OrientedPoints ⟶ 𝟙_ OrientedPoints) ≃ ℕ, e
        (𝟙 _) = 0 ∧ e circle = 1 := by
  have : IsEmpty ((𝟙_ OrientedPoints).Tail (𝟙_ OrientedPoints)) :=
    ⟨fun t => by rcases t with ⟨x, _⟩ | ⟨x, _⟩ <;> exact x.elim⟩
  have : IsEmpty ((𝟙_ OrientedPoints).Head (𝟙_ OrientedPoints)) :=
    ⟨fun t => by rcases t with ⟨x, _⟩ | ⟨x, _⟩ <;> exact x.elim⟩
  refine ⟨⟨OneCob.Hom.circles, fun k => ⟨Equiv.equivOfIsEmpty _ _, k⟩,
    fun f => Hom.ext' (Equiv.ext fun t => isEmptyElim t) rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rfl
  · exact circle_count.1

/-- There is no 1-cobordism `•+ → ∅` (convention: the sources are silent; an arc has one end
of
each boundary sign).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem no_hom_plus_empty : IsEmpty (plusPt ⟶ 𝟙_ OrientedPoints) :=
  ⟨fun f => by
    rcases OneCob.Hom.arc f (Sum.inl ⟨(0 : Fin 1), rfl⟩) with ⟨x, hx⟩ | ⟨x, _⟩
    · exact Bool.false_ne_true (hx.symm.trans rfl)
    · exact x.elim⟩

/-- There is no 1-cobordism `•+ ⊔ •+ → ∅` (no arc joins two plus points of the source).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem no_hom_plus_plus_empty : IsEmpty (plusPt ⊗ plusPt ⟶ 𝟙_ OrientedPoints) :=
  ⟨fun f => by
    rcases OneCob.Hom.arc f (.inl ⟨(Sum.inl 0 : Fin 1 ⊕ Fin 1), rfl⟩) with ⟨x, hx⟩ | ⟨x,
        _⟩
    · rcases x with x | x <;> exact Bool.false_ne_true (hx.symm.trans rfl)
    · exact x.elim⟩

/-- Khovanov's object `n`: `n` plus points followed by `n` minus points. -/
abbrev kh (n : ℕ) : OrientedPoints := ⟨Fin (2 * n), fun k => decide ((k : ℕ) < n)⟩

/-- Khovanov's count: there are `(n + m)!` basic (circle-free) `(m, n)`-cobordisms, here from
the object `1` to the object `2` (`(1 + 2)! = 6`).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem basic_count :
    Nonempty ({f : OneCob.Hom (kh 1) (kh 2) // f.circles = 0} ≃
      ((kh 1).Tail (kh 2) ≃ (kh 1).Head (kh 2))) ∧
    Fintype.card ((kh 1).Tail (kh 2) ≃ (kh 1).Head (kh 2)) = (1 + 2).factorial := by
  refine ⟨⟨{ toFun := fun f => f.1.arc
             invFun := fun a => ⟨⟨a, 0⟩, rfl⟩
             left_inv := fun f => Subtype.ext (Hom.ext' rfl f.2.symm)
             right_inv := fun _ => rfl }⟩, ?_⟩
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by decide))]
  decide

open TwoCobSkel

/-- The object `2` of the skeleton. -/
def skelTwo : TwoCobSkel := ⟨2⟩

/-- The pair of pants `2 → 1` of the skeleton. -/
def pantsSkel : TwoCobSkel.Hom ⟨2⟩ ⟨1⟩ := TwoCobSkel.mul

/-- The connected genus-`0` cobordism `2 → 2` (the value of the Frobenius composites). -/
def frobX : NormalForm (Fin 2) (Fin 2) := NormalForm.connected 0

/-- The components of the twist `2 → 2`: `{in 0, out 1}` and `{in 1, out 0}`. -/
def twistComponents : Components (Fin 2 ⊕ Fin 2) := NormalForm.part TwoCobSkel.twist

/-- The finite set of two circles. -/
def circlesTwo : CircleSet := ⟨Fin 2⟩

/-- The generators are what they claim: pants and copants are connected of genus `0` on their
three circles, birth and death are discs, and the twist is two cylinders with crossed boundary
assignment.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem generators :
    (NormalForm.part TwoCobSkel.mul).rel (.inl 0) (.inl 1) = true ∧
    (NormalForm.part TwoCobSkel.mul).rel (.inl 1) (.inr 0) = true ∧
    (NormalForm.part TwoCobSkel.mul).genus (.inr 0) = 0 ∧
    (NormalForm.part TwoCobSkel.comul).rel (.inl 0) (.inr 1) = true ∧
    (NormalForm.part TwoCobSkel.comul).genus (.inl 0) = 0 ∧
    (NormalForm.part birth).genus (.inr 0) = 0 ∧ NormalForm.closed birth = 0 ∧
    (NormalForm.part death).genus (.inl 0) = 0 ∧ NormalForm.closed death = 0 ∧
    (NormalForm.part twist).rel (.inl 0) (.inr 1) = true ∧
    (NormalForm.part twist).rel (.inl 0) (.inr 0) = false ∧ cyl = 𝟙 _ := by
  decide

/-- The twist is not the identity, is its own inverse, and is absorbed by the pants
(commutativity) and by the copants (cocommutativity).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem twist_relations :
    twist ≠ 𝟙 _ ∧ twist ≫ twist = 𝟙 _ ∧ twist ≫ TwoCobSkel.mul = TwoCobSkel.mul ∧
      TwoCobSkel.comul ≫ twist = TwoCobSkel.comul := by
  decide

/-- The handle `comul ≫ mul` is the connected `1 → 1` cobordism of genus `1`, not the cylinder,
and two handles have genus `2`.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem handle_genus :
    handle = (NormalForm.connected 1 : (⟨1⟩ : TwoCobSkel) ⟶ ⟨1⟩) ∧ handle ≠ 𝟙 _ ∧
      handle ≫ handle = (NormalForm.connected 2 : (⟨1⟩ : TwoCobSkel) ⟶ ⟨1⟩) := by
  decide

/-- The Frobenius relation: the three composites `2 → 2` are equal, each the connected
genus-`0` cobordism.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem frobenius_relation :
    TwoCobSkel.comul ▷ (⟨1⟩ : TwoCobSkel) ≫
        (α_ (⟨1⟩ : TwoCobSkel) ⟨1⟩ ⟨1⟩).hom ≫
        (⟨1⟩ : TwoCobSkel) ◁ TwoCobSkel.mul = TwoCobSkel.mul ≫ TwoCobSkel.comul ∧
      TwoCobSkel.mul ≫ TwoCobSkel.comul = (⟨1⟩ : TwoCobSkel) ◁ TwoCobSkel.comul ≫
        (α_ (⟨1⟩ : TwoCobSkel) ⟨1⟩ ⟨1⟩).inv ≫ TwoCobSkel.mul ▷
            (⟨1⟩ : TwoCobSkel) ∧
      TwoCobSkel.mul ≫ TwoCobSkel.comul =
          (NormalForm.connected 0 : (⟨2⟩ : TwoCobSkel) ⟶ ⟨2⟩) := by
  decide

/-- Euler characteristic count: `mul ≫ comul ≫ mul` is the connected `2 → 1` cobordism of
genus
`1` (two multiplications, one comultiplication: `a = m + g − 1`, `b = n + g − 1`).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem euler_count :
    TwoCobSkel.mul ≫ TwoCobSkel.comul ≫ TwoCobSkel.mul =
      (NormalForm.connected 1 : (⟨2⟩ : TwoCobSkel) ⟶ ⟨1⟩) := by
  decide

/-- Normal forms of connected cobordisms with `m, n ≤ 2`, `g ≤ 1`:
`μ^(m−1) ≫ handle^g ≫ δ^(n−1)`
(birth for `m = 0`, death for `n = 0`).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem normal_forms :
    (NormalForm.connected 1 : (⟨2⟩ : TwoCobSkel) ⟶ ⟨2⟩) =
        TwoCobSkel.mul ≫ handle ≫ TwoCobSkel.comul ∧
      (NormalForm.connected 0 : (⟨0⟩ : TwoCobSkel) ⟶ ⟨2⟩) = birth ≫ TwoCobSkel.comul ∧
      (NormalForm.connected 1 : (⟨0⟩ : TwoCobSkel) ⟶ ⟨2⟩) =
        birth ≫ handle ≫ TwoCobSkel.comul ∧
      (NormalForm.connected 0 : (⟨2⟩ : TwoCobSkel) ⟶ ⟨0⟩) = TwoCobSkel.mul ≫ death ∧
      (NormalForm.connected 1 : (⟨2⟩ : TwoCobSkel) ⟶ ⟨0⟩) =
        TwoCobSkel.mul ≫ handle ≫ death ∧
      (NormalForm.connected 1 : (⟨1⟩ : TwoCobSkel) ⟶ ⟨2⟩) =
        handle ≫ TwoCobSkel.comul := by
  decide

/-- Closed surfaces in `Hom(0, 0)`: the sphere `birth ≫ death` and the torus
`birth ≫ comul ≫ mul ≫ death`, recorded by their genera.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem closed_surfaces :
    NormalForm.closed (birth ≫ death) = {0} ∧
      NormalForm.closed (birth ≫ TwoCobSkel.comul ≫ TwoCobSkel.mul ≫ death) = {1} := by
  decide

/-- The commutative Frobenius object: the circle with pants, disc, copants and disc is a
commutative monoid object, a comonoid object, and satisfies the Frobenius relation.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem circle_commutative_frobenius :
    (MonObj.mul : (⟨1⟩ : TwoCobSkel) ⊗ ⟨1⟩ ⟶ ⟨1⟩) = TwoCobSkel.mul ∧
    (MonObj.one : 𝟙_ TwoCobSkel ⟶ ⟨1⟩) = birth ∧
    (ComonObj.comul : (⟨1⟩ : TwoCobSkel) ⟶ ⟨1⟩ ⊗ ⟨1⟩) = TwoCobSkel.comul ∧
    (ComonObj.counit : (⟨1⟩ : TwoCobSkel) ⟶ 𝟙_ TwoCobSkel) = death ∧
    (β_ (⟨1⟩ : TwoCobSkel) ⟨1⟩).hom ≫ MonObj.mul = MonObj.mul ∧
    ComonObj.comul ≫ (β_ (⟨1⟩ : TwoCobSkel) ⟨1⟩).hom = ComonObj.comul ∧
    ComonObj.comul ▷ (⟨1⟩ : TwoCobSkel) ≫
        (α_ (⟨1⟩ : TwoCobSkel) ⟨1⟩ ⟨1⟩).hom ≫
        (⟨1⟩ : TwoCobSkel) ◁ MonObj.mul = MonObj.mul ≫ ComonObj.comul :=
  ⟨rfl, rfl, rfl, rfl, IsCommMonObj.mul_comm _, by decide, frobenius_relation.1⟩

/-- `Hom(0, 0)` is the multiset of genera of closed surfaces; the empty surface is `𝟙 0`, and `0`
is the monoidal unit.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem hom_zero_zero :
    (𝟙_ TwoCobSkel) = ⟨0⟩ ∧
      ∃ e : ((⟨0⟩ : TwoCobSkel) ⟶ ⟨0⟩) ≃ Multiset ℕ, e (𝟙 _) = 0 ∧ e
          (birth ≫ death) = {0} := by
  refine ⟨rfl, ⟨NormalForm.closed, fun s => ⟨Components.full 0, s⟩, fun f => ?_,
      fun _ => rfl⟩,
    rfl, closed_surfaces.1⟩
  refine NormalForm.ext' (Components.ext' ?_ ?_) rfl
  · funext x; rcases x with x | x <;> exact x.elim0
  · funext x; rcases x with x | x <;> exact x.elim0

/-- Closed components inside a cobordism `1 → 1` are recorded (convention: the sources are
silent): the cylinder with a sphere beside it is not the cylinder.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem closed_inside :
    NormalForm.closed (cyl ⊗ₘ (birth ≫ death)) = {0} ∧ cyl ⊗ₘ
        (birth ≫ death) ≠ 𝟙 _ := by
  decide

/-- Non-example: the twist and the identity on `2` have the same manifold type (two components,
all of genus `0`, no closed component) but are different morphisms — a record of the manifold
type alone is not a morphism.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem twist_not_identity :
    twist ≠ 𝟙 _ ∧
      (Finset.univ.image (NormalForm.part twist).cls).card =
        (Finset.univ.image (NormalForm.part (𝟙 (⟨2⟩ : TwoCobSkel))).cls).card ∧
      (NormalForm.part twist).genus = (NormalForm.part (𝟙 (⟨2⟩ : TwoCobSkel))).genus ∧
      NormalForm.closed twist = NormalForm.closed (𝟙 (⟨2⟩ : TwoCobSkel)) := by
  decide

/-- The middle-four interchange sends the second summand of the first block to the first summand
of the second block (and back), so it is not the identity of `(Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)`.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem shuffleEquiv_test :
    shuffleEquiv (P := Bool) (Q := Bool) (R := Bool) (S := Bool) (.inl (.inr true)) =
        .inr (.inl true) ∧
      (shuffleEquiv (P := Bool) (Q := Bool) (R := Bool) (S := Bool)).symm (.inl (.inr false)) =
        .inr (.inl false) := by
  decide

/-- The setoid of the twist's components relates in-circle `0` to out-circle `1` and not to
out-circle `0`: it is neither the full relation nor equality.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem toSetoid_test :
    (Components.toSetoid (NormalForm.part twist)).r (.inl 0) (.inr 1) ∧
      ¬ (Components.toSetoid (NormalForm.part twist)).r (.inl 0) (.inr 0) := by
  refine ⟨?_, ?_⟩
  · change (NormalForm.part twist).rel (.inl 0) (.inr 1) = true
    decide
  · change ¬ (NormalForm.part twist).rel (.inl 0) (.inr 0) = true
    decide

/-- With one middle circle `b`, the `B`-pairs of the three-fold glued space are the single pair
(outgoing copy of `b`, incoming copy of `b`), not the empty multiset.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem pairsB_test :
    NormalForm.pairsB Empty (Fin 1) Empty Empty =
      {(.inl (.inl (.inr 0)), .inl (.inr (.inl 0)))} := by
  decide

/-- With one middle circle `c`, the `C`-pairs of the three-fold glued space are the single pair
(outgoing copy of `c`, incoming copy of `c`), not the empty multiset.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem pairsC_test :
    NormalForm.pairsC Empty Empty (Fin 1) Empty = {(.inl (.inr (.inr 0)), .inr (.inl 0))} := by
  decide

/-- The embedding for `(f ≫ g) ≫ h` sends an outgoing circle of `g` to the `g`-side copy of it
in the three-fold glued space.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem assocL_test :
    NormalForm.assocL (A := Empty) (B := Fin 1) (C := Fin 1) (D := Empty) (.inl (.inr 0)) =
      .inl (.inr (.inr 0)) := by
  decide

/-- The embedding for `f ≫ (g ≫ h)` sends an incoming circle of `g` to the `g`-side copy and an
outgoing circle of `h` to the outer `D` circle.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem assocR_test :
    NormalForm.assocR (A := Empty) (B := Fin 1) (C := Empty) (D := Fin 1) (.inr (.inl 0)) =
        .inl (.inr (.inl 0)) ∧
      NormalForm.assocR (A := Empty) (B := Fin 1) (C := Empty) (D := Fin 1) (.inr (.inr 0)) =
        .inr (.inr 0) := by
  decide

/-- The partial inverse of `assocL` is undefined on a `B`-circle and defined on a `C`-circle of
`g`: it is neither always `none` nor always `some`.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem assocLInv_test :
    NormalForm.assocLInv (A := Empty) (B := Fin 1) (C := Fin 1) (D := Empty)
        (.inl (.inl (.inr 0))) = none ∧
      NormalForm.assocLInv (A := Empty) (B := Fin 1) (C := Fin 1) (D := Empty)
        (.inl (.inr (.inr 0))) = some (.inl (.inr 0)) := by
  decide

/-- The partial inverse of `assocR` is undefined on a `C`-circle of `g` and defined on a
`B`-circle of `g`: it is neither always `none` nor always `some`.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem assocRInv_test :
    NormalForm.assocRInv (A := Empty) (B := Fin 1) (C := Fin 1) (D := Empty)
        (.inl (.inr (.inr 0))) = none ∧
      NormalForm.assocRInv (A := Empty) (B := Fin 1) (C := Fin 1) (D := Empty)
        (.inl (.inr (.inl 0))) = some (.inr (.inl 0)) := by
  decide

/-- An `A`-circle of the three-fold glued space is outer, a `B`-circle is not: the predicate is
neither constantly `true` nor constantly `false`.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem isOuter3_test :
    NormalForm.isOuter3 (A := Fin 1) (B := Fin 1) (C := Empty) (D := Empty)
        (.inl (.inl (.inl 0))) = true ∧
      NormalForm.isOuter3 (A := Fin 1) (B := Fin 1) (C := Empty) (D := Empty)
        (.inl (.inl (.inr 0))) = false := by
  decide

/-- Gluing the cylinder over the glued circle `0` moves the in-end `a` of the cylinder to the
incoming copy of `0` (not the identity relabelling).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem cylL_test :
    NormalForm.cylL (C := Empty) (Equiv.refl (Fin 1)) {0} (.inl (.inl 0)) = .inr (.inl 0) ∧
      NormalForm.cylL (C := Empty) (Equiv.refl (Fin 1)) {0} (.inl (.inr 0)) = .inr (.inl 0) := by
  decide

/-- Gluing the cylinder on the right over the glued circle `0` moves the incoming copy of `0`
and the out-end of the cylinder to the outgoing copy of `0` (not the identity relabelling).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem cylR_test :
    NormalForm.cylR (A := Empty) (Equiv.refl (Fin 1)) {0} (.inr (.inl 0)) = .inl (.inr 0) ∧
      NormalForm.cylR (A := Empty) (Equiv.refl (Fin 1)) {0} (.inr (.inr 0)) = .inl (.inr 0) := by
  decide

/-- The morphisms `1 → 1` of the skeleton are not empty or a point: the cylinder (genus `0`) and
the handle (genus `1`) are two different elements.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem hom_test : Nontrivial (TwoCobSkel.Hom ⟨1⟩ ⟨1⟩) :=
  ⟨⟨NormalForm.connected 0, NormalForm.connected 1, by decide⟩⟩

/-- The inclusion of the skeleton into finite sets of circles sends the sphere `birth ≫ death` to
a cobordism with one closed component of genus `0`, and the twist to a non-identity.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem twoCobSkel_toCircleSet_test :
    NormalForm.closed (TwoCobSkel.toCircleSet.map (birth ≫ death)) = {0} ∧
      (NormalForm.part (TwoCobSkel.toCircleSet.map twist)).rel
        (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 1 : Fin 2 ⊕ Fin 2) = true ∧
      (NormalForm.part (TwoCobSkel.toCircleSet.map twist)).rel
        (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 0 : Fin 2 ⊕ Fin 2) = false := by
  decide

/-- The thickening functor sends the circle `∅ → ∅` to the cobordism with one closed component
of genus `1` (a torus), not to the empty one, and `crSource` to four circles.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem orientedPoints_toCircleSet_test :
    NormalForm.closed (OrientedPoints.toCircleSet.map circle) = {1} ∧
      Fintype.card (OrientedPoints.toCircleSet.obj crSource).carrier = 4 := by
  decide

/-- The tensorator of the skeleton's inducing data on `1 ⊗ 1` joins the second circle of
`1 ⊔ 1` to circle `1` of `2` and not to circle `0` (the `finSumFinEquiv` convention).
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem twoCobSkel_inducingData_test :
    (NormalForm.part (TwoCobSkel.inducingData.μIso ⟨1⟩ ⟨1⟩).hom).rel
        (Sum.inl (Sum.inr 0 : Fin 1 ⊕ Fin 1) : (Fin 1 ⊕ Fin 1) ⊕ Fin 2)
        (Sum.inr 1 : (Fin 1 ⊕ Fin 1) ⊕ Fin 2) = true ∧
      (NormalForm.part (TwoCobSkel.inducingData.μIso ⟨1⟩ ⟨1⟩).hom).rel
        (Sum.inl (Sum.inr 0 : Fin 1 ⊕ Fin 1) : (Fin 1 ⊕ Fin 1) ⊕ Fin 2)
        (Sum.inr 0 : (Fin 1 ⊕ Fin 1) ⊕ Fin 2) = false := by
  decide

/-- The thickening functor is strictly monoidal: the tensorator of its inducing data on
`•+ ⊗ •−` is the identity (its true value is the identity, which is also the fallback value).
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem orientedPoints_inducingData_mu :
    (OrientedPoints.inducingData.μIso plusPt minusPt).hom = 𝟙 _ :=
  rfl

/-- The cylinder joins its in-circle to its out-circle, has genus `0`, no closed component, and
differs from the handle; its value is the identity of `1`, the fallback value itself.
Catalogue: qt-con-skeletal-2cob-combinatorial-normal-form. -/
theorem cyl_values :
    (NormalForm.part cyl).rel (.inl 0) (.inr 0) = true ∧
      (NormalForm.part cyl).genus (.inl 0) = 0 ∧ NormalForm.closed cyl = 0 ∧ cyl ≠ handle := by
  decide

/-- Carqueville–Runkel's gluing data pair the points of `crSource ⊔ crTarget` with opposite
roles, while the pants `2 → 1` (one component on three circles) is no pairing; rules out both
⸤always True⸥ and ⸤always False⸥.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem isPairing_test :
    Components.IsPairing (X := crSource.Pt ⊕ crTarget.Pt) crNF.part (crSource.role crTarget) ∧
      ¬ Components.IsPairing (NormalForm.part TwoCobSkel.mul)
        (Sum.elim (fun _ => true) (fun _ => false)) := by
  unfold Components.IsPairing
  decide

/-- With every point live, Carqueville–Runkel's gluing data satisfy the invariant; with no point
live they do not (their genus-`0` components would have to be closed loops of genus `1`); rules
out both ⸤always True⸥ and ⸤always False⸥.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem oneInv_test :
    Components.OneInv (X := crSource.Pt ⊕ crTarget.Pt) crNF.part (crSource.role crTarget)
        (fun _ => True) ∧
      ¬ Components.OneInv (X := crSource.Pt ⊕ crTarget.Pt) crNF.part (crSource.role crTarget)
        (fun _ => False) := by
  refine ⟨⟨fun p _ => ?_, fun p _ => crNF_isOneManifold.2.1 p, fun p h => ?_⟩, fun h => ?_⟩
  · obtain ⟨q, hq, hρ, hz⟩ := crNF_isOneManifold.1 p
    exact ⟨q, trivial, hq, hρ, fun z _ => hz z⟩
  · exact Bool.noConfusion ((crNF.part.rel_refl p).symm.trans (h p trivial))
  · exact Nat.zero_ne_one ((crNF_isOneManifold.2.1 (Sum.inl (0 : Fin 4))).symm.trans
      (h.2.2 (Sum.inl (0 : Fin 4)) (fun _ hz => hz.elim)))

/-- Carqueville–Runkel's gluing data are an oriented 1-manifold `crSource → crTarget`; the
connected genus-`0` surface on the same six points is not; rules out both ⸤always True⸥ and
⸤always False⸥.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem isOneManifold_test :
    IsOneManifold crSource crTarget crNF ∧
      ¬ IsOneManifold crSource crTarget (NormalForm.connected 0) := by
  refine ⟨crNF_isOneManifold, ?_⟩
  unfold IsOneManifold Components.IsPairing
  decide

/-- After gluing the middle point `0` of `khTwo`, the other middle point `1` is still live and
both copies of `0` are not; rules out both ⸤always True⸥ and ⸤always False⸥.
Catalogue: qt-con-oriented-1cob-combinatorial-normal-form. -/
theorem live_test :
    OneCob.Live (M := khTwo) (N := khTwo) (P := khTwo) {0} (.inl (.inr 1)) ∧
      ¬ OneCob.Live (M := khTwo) (N := khTwo) (P := khTwo) {0} (.inl (.inr 0)) ∧
      ¬ OneCob.Live (M := khTwo) (N := khTwo) (P := khTwo) {0} (.inr (.inl 0)) := by
  unfold OneCob.Live
  decide

end Bordism.Combinatorial.Sanity

