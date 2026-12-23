/-
Tests for multiplicity pairings and normalised 6j-symbols.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.SpinSymbol
import Canon.Lemmas.FurtherTheory.ShadowGraphLink
import Canon.Lemmas.FurtherTheory.TensorCat.Shadow.VectorContraction
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.Symmetry
import Canon.Lemmas.FurtherNotions.ShadowPairing
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.Shadow.Contraction
import Canon.Lemmas.TensorCat.Shadow.Perfect
import Canon.Lemmas.TensorCat.Shadow.PointedModels
import Canon.Lemmas.TensorCat.Shadow.PointedSymbol
import Canon.TensorCat.Shadow.TetrahedralSymbol
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for multiplicity pairings and normalised 6j-symbols

* In the pointed category of a bicharacter with its quadratic form as twist every simple object
  has dimension `1`: the pairing and the 6j-symbol are products of the scalars of the vectors.
* For objects of dimension `-1`, as fermions with trivial braiding and twist `-1`, a pairing
  changes sign with the direction of one leg, and a 6j-symbol can be `-1`.
* In every ribbon category the caps are those of the spherical pivotal structure of the twist:
  loops through them are the dimension, from either side; with bilinear tensor product the
  pairing and the 6j-symbol are linear in every vector.
* The normalised transpositions are involutions and keep the pairing; their braid relation
  holds.
* In a ribbon category the pairing is symmetric and perfect and the 6j-symbol is invariant under
  two generators of the symmetries of the tetrahedron; for spin one at `q = 1` the theta graph is
  `-6`, the tetrahedron `6`.
* In a ribbon fusion category the pairing and the 6j-symbol are the values of the planar theta
  and tetrahedral graphs in the graphical calculus on the sphere, scalars of the unit.
* In a ribbon category the pairing is that of the morphisms from the unit to three factors and to
  their duals in the opposite order; with simple colours it is the modified pairing for the
  dimension, so that it is `0` at a colour of dimension `0`.
* For `2 ^ (x y)` on `ℤ/3` over `ℤ/7` the transpositions fix three legs of colour `1` with the
  root `4` of the twist `2` and negate them with the root `3`.
* For quantum `sl₂` at a `q` that is no root of unity the 6j-symbols of dual vectors multiply to the
  square of the quantum 6j-symbol of half-integer spins, and the 6j-symbol is `0` when the spins at
  a node are not admissible.
-/

namespace TensorCat.TetrahedralSymbolSanity

open CategoryTheory MonoidalCategory Pointed Pointed.ShadowModels

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k} {ι : Type*}
  (V : ι → Pointed b)

/-- All caps of the quadratic twist are `1`. -/
theorem capFactor_quadratic (ℓ : ι × Bool) : capFactor V b.quadratic ℓ = 1 := by
  obtain ⟨i, _ | _⟩ := ℓ
  · rfl
  · rw [capFactor, if_pos rfl, ← Units.val_mul, Bicharacter.quadratic_mul_neg]
    rfl

/-- With all dimensions `1` the pairing is the product of the scalars. -/
theorem multiplicityPairing_quadratic {x y z : ι × Bool} (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k (autOfUnits (b := b) b.quadratic) V f g = scalar f * scalar g := by
  simp [multiplicityPairing_eq, capFactor_quadratic]

/-- With all dimensions `1` the 6j-symbol is the product of the four scalars. -/
theorem normalisedSixJ_quadratic {x₁ x₂ x₃ x₄ x₅ x₆ : ι × Bool}
    (f₀ : multiplicitySpace V x₁ x₂ x₃) (f₁ : multiplicitySpace V (negLeg x₃) x₄ x₅)
    (f₂ : multiplicitySpace V (negLeg x₅) x₆ (negLeg x₁))
    (f₃ : multiplicitySpace V (negLeg x₆) (negLeg x₄) (negLeg x₂)) :
    normalisedSixJ k (autOfUnits (b := b) b.quadratic) V f₀ f₁ f₂ f₃ =
      scalar f₀ * scalar f₁ * scalar f₂ * scalar f₃ := by
  simp [normalisedSixJ_eq, capFactor_quadratic]

/-- Three legs that admit a vector have degrees with sum `0`. -/
theorem deg_add_eq_zero {x y z : ι × Bool} {f : multiplicitySpace V x y z} (hf : scalar f ≠ 0) :
    (legObj V x).deg + ((legObj V y).deg + (legObj V z).deg) = 0 := by
  by_contra h
  exact hf (scalar_eq_zero f fun e => h e.symm)

/-- The twist of a leg is that of its colour. -/
theorem quadratic_legObj (x : ι × Bool) :
    b.quadratic (legObj V x).deg = b.quadratic (V x.1).deg := by
  obtain ⟨i, _ | _⟩ := x
  · show b.quadratic (-(V i).deg) = _
    simp [Bicharacter.quadratic, Bicharacter.neg_left, Bicharacter.neg_right]
  · rfl

/-- The transposition of the first two legs is an involution. -/
theorem swapFirst_swapFirst (r : ι → k) (hr : ∀ i, r i ^ 2 = b.quadratic (V i).deg)
    {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapFirst k V r (swapFirst k V r f) = f := by
  apply hom_ext
  rw [scalar_swapFirst, scalar_swapFirst]
  by_cases hf : scalar f = 0
  · simp [hf]
  have hz : (legObj V z).deg = -((legObj V x).deg + (legObj V y).deg) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, add_assoc]
    exact deg_add_eq_zero V hf
  have hq : ((b.quadratic (legObj V z).deg : kˣ) : k) =
      b.quadratic (legObj V x).deg * b.quadratic (legObj V y).deg *
        (b.toFun (legObj V x).deg (legObj V y).deg *
          b.toFun (legObj V y).deg (legObj V x).deg) := by
    rw [hz]
    simp only [Bicharacter.quadratic, Bicharacter.neg_left, Bicharacter.neg_right, mul_inv_rev,
      b.map_add_left, b.map_add_right, inv_inv, Units.val_mul]
    ring
  have hne : ∀ i, r i ≠ 0 := fun i h => by
    have h2 := hr i
    rw [h, zero_pow (by norm_num)] at h2
    exact Units.ne_zero _ h2.symm
  simp only [quadratic_legObj, ← hr] at hq
  field_simp [hne]
  linear_combination -hq

/-- The braid relation of the two transpositions. -/
theorem swap_braid_relation (r : ι → k) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapFirst k V r (swapLast k V r (swapFirst k V r f)) =
      swapLast k V r (swapFirst k V r (swapLast k V r f)) := by
  apply hom_ext
  simp only [scalar_swapFirst, scalar_swapLast]
  ring

/-- The transposition of the first two legs of two opposite germs keeps their pairing. -/
theorem multiplicityPairing_swap (r : ι → k) (hr : ∀ i, r i ^ 2 = b.quadratic (V i).deg)
    {x y z : ι × Bool} (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k (autOfUnits (b := b) b.quadratic) V (swapFirst k V r f)
        (swapLast k V r g) =
      multiplicityPairing k (autOfUnits (b := b) b.quadratic) V f g := by
  rw [multiplicityPairing_quadratic, multiplicityPairing_quadratic]
  have h := congrArg scalar (swapFirst_swapFirst V r hr f)
  rw [scalar_swapFirst, scalar_swapFirst] at h
  have hneg : ∀ ℓ : ι × Bool, (legObj V (negLeg ℓ)).deg = -(legObj V ℓ).deg := by
    rintro ⟨i, _ | _⟩
    · show (V i).deg = -(-(V i).deg)
      simp
    · rfl
  rw [scalar_swapFirst, scalar_swapLast, hneg, hneg, Bicharacter.neg_left, Bicharacter.neg_right,
    inv_inv]
  linear_combination (scalar g) * h

/-! ### Fermions and roots of unity -/

section Signs

/-- Two opposite directions among two fermion legs give the pairing `-1`. -/
theorem multiplicityPairing_fermion :
    multiplicityPairing ℚ (autOfUnits (b := flat) signTwist) fermions
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (1, true) (1, false) (0, true))
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (0, false) (1, true) (1, false)) = -1 := by
  refine (multiplicityPairing_eq fermions signTwist (ofScalar 1 _)
    (ofScalar 1 _)).trans ?_
  simp [capFactor, fermions, signTwist, flat]
  exact mul_one (1 : ℚ)

/-- Two equal directions give `1`. -/
theorem multiplicityPairing_fermion_pair :
    multiplicityPairing ℚ (autOfUnits (b := flat) signTwist) fermions
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (1, true) (1, true) (0, true))
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (0, false) (1, false) (1, false)) = 1 := by
  refine (multiplicityPairing_eq fermions signTwist (ofScalar 1 _)
    (ofScalar 1 _)).trans ?_
  simp [capFactor, fermions, signTwist, flat]
  exact mul_one (1 : ℚ)

/-- A 6j-symbol with four fermion edges, three of them forwards, is `-1`. -/
theorem normalisedSixJ_fermion :
    normalisedSixJ ℚ (autOfUnits (b := flat) signTwist) fermions
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (1, true) (1, true) (0, true))
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (0, false) (1, true) (1, false))
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (1, true) (0, true) (1, false))
      (ofScalar 1 (by decide) :
        multiplicitySpace fermions (0, false) (1, false) (1, false)) = -1 := by
  refine (normalisedSixJ_eq fermions signTwist (ofScalar 1 _)
    (ofScalar 1 _) (ofScalar 1 _)
    (ofScalar 1 _)).trans ?_
  simp [capFactor, fermions, signTwist, flat]
  show (1 : ℚ) * 1 * 1 * 1 = 1
  norm_num

/-- With the root `4` of the twist `2` a transposition fixes three legs of colour `1`. -/
theorem swapFirst_anyon :
    scalar (swapFirst (ZMod 7) anyons (fun i => if i = 0 then 1 else 4)
      (ofScalar 1 (by decide) :
        multiplicitySpace anyons (1, true) (1, true) (1, true))) = 1 := by
  rw [scalar_swapFirst]
  simp [anyons, bicharThree, cubeRootSeven, legObj]
  decide

/-- With the root `3` it negates them. -/
theorem swapLast_anyon :
    scalar (swapLast (ZMod 7) anyons (fun i => if i = 0 then 1 else 3)
      (ofScalar 1 (by decide) :
        multiplicitySpace anyons (1, true) (1, true) (1, true))) = -1 := by
  rw [scalar_swapLast]
  simp [anyons, bicharThree, cubeRootSeven, legObj]
  decide

/-- With the twist `b x x` two opposite legs of colour `1` pair to `1`. -/
theorem multiplicityPairing_anyon :
    multiplicityPairing (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (ofScalar 1 (by decide) : multiplicitySpace anyons (1, true) (1, false) (0, true))
      (ofScalar 1 (by decide) : multiplicitySpace anyons (0, false) (1, true) (1, false)) = 1 := by
  refine (multiplicityPairing_quadratic anyons (ofScalar 1 _) (ofScalar 1 _)).trans ?_
  exact mul_one (1 : ZMod 7)

end Signs

/-! ### The caps of a ribbon category -/

section Ribbon

universe w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C)

/-- A forward cap is the evaluation of the right dual after the pivotal isomorphism
`drinfeldMorphism ∘ θ`. -/
theorem legPairing_eq_pivotal (i : ι) :
    legPairing θ V (i, true) =
      (θ.hom.app (V i) ≫ drinfeldMorphism (V i)) ▷ ((V i)ᘁ : C) ≫
        ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) := by
  rw [comp_whiskerRight, Category.assoc]
  exact (θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫=
    drinfeldMorphism_whiskerRight_comp_evaluation (V i)).symm

/-- A loop through a forward cap is the dimension. -/
theorem loop_forward (i : ι) :
    η_ (V i) ((V i)ᘁ : C) ≫ legPairing θ V (i, true) = ribbonDim θ (V i) := by
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
  rfl

/-- For a ribbon structure a loop through a backward cap is the same dimension: the pivotal
structure is spherical. -/
theorem loop_backward (hθ : IsRibbon θ) (i : ι) :
    (let _ := twistedPairing θ (V i)
     η_ ((V i)ᘁ : C) (V i)) ≫ legPairing θ V (i, false) = ribbonDim θ (V i) := by
  have h := hθ.leftTrace_id (V i)
  simpa [Pivotal.leftTrace, legPairing] using h

variable {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- When the unit has only scalar endomorphisms, the pairing is linear in both vectors. -/
theorem multiplicityPairing_smul (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃! a : k, a • 𝟙 _ = e) (a b : k)
    {x y z : ι × Bool} (f f' : multiplicitySpace V x y z)
    (g g' : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V (a • f + f') (b • g + g') =
      a * b * multiplicityPairing k θ V f g + a * multiplicityPairing k θ V f g' +
        b * multiplicityPairing k θ V f' g + multiplicityPairing k θ V f' g' := by
  have hs : ∀ e : 𝟙_ C ⟶ 𝟙_ C, endScalar k e • 𝟙 (𝟙_ C) = e := fun e => by
    unfold endScalar
    rw [dif_pos (h e)]
    exact (h e).choose_spec.1
  have hu : ∀ (c : k) (e : 𝟙_ C ⟶ 𝟙_ C), c • 𝟙 (𝟙_ C) = e → endScalar k e = c :=
    fun c e hc => (h e).unique (hs e) hc
  unfold multiplicityPairing
  apply hu
  simp only [bendLeg, add_smul, mul_smul, hs, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_smul, Linear.smul_comp, smul_add, whiskerLeft_comp, Category.assoc]
  module

/-- When the unit has only scalar endomorphisms, the 6j-symbol is linear in every vector. -/
theorem normalisedSixJ_smul (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃! a : k, a • 𝟙 _ = e) (a b c d : k)
    {x₁ x₂ x₃ x₄ x₅ x₆ : ι × Bool}
    (f₀ : multiplicitySpace V x₁ x₂ x₃) (f₁ : multiplicitySpace V (negLeg x₃) x₄ x₅)
    (f₂ : multiplicitySpace V (negLeg x₅) x₆ (negLeg x₁))
    (f₃ : multiplicitySpace V (negLeg x₆) (negLeg x₄) (negLeg x₂)) :
    normalisedSixJ k θ V (a • f₀) (b • f₁) (c • f₂) (d • f₃) =
      a * b * c * d * normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  have hs : ∀ e : 𝟙_ C ⟶ 𝟙_ C, endScalar k e • 𝟙 (𝟙_ C) = e := fun e => by
    unfold endScalar
    rw [dif_pos (h e)]
    exact (h e).choose_spec.1
  have hu : ∀ (r : k) (e : 𝟙_ C ⟶ 𝟙_ C), r • 𝟙 (𝟙_ C) = e → endScalar k e = r :=
    fun r e hr => (h e).unique (hs e) hr
  unfold normalisedSixJ
  apply hu
  simp only [bendLeg, mul_smul, hs, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  module

end Ribbon

/-! ### The graphs -/

section Graphs

open Shadow CategoryTheory.PivotalCategoryB FurtherTheory.ShadowGraph

universe w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a ribbon fusion category the pairing is the Reshetikhin–Turaev value of the planar theta
graph. -/
theorem multiplicityPairing_eq_reshetikhinTuraev (hθ : IsRibbon θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    (letI := twistPivotal θ hθ.1
     letI : TensorCat.IsSphericalFusion k C :=
       { leftTrace_eq_rightTrace := (isSpherical_twistPivotal hθ).leftTrace_eq_rightTrace }
     reshetikhinTuraev k (Quot.mk _ (thetaDrawing (graphCoupons C) (legEnd V x) (legEnd V y)
       (legEnd V z) (legVector V f) (legVector V g)))) = multiplicityPairing k θ V f g :=
  reshetikhinTuraev_thetaDrawing V hθ f g

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a ribbon fusion category the 6j-symbol is the Reshetikhin–Turaev value of the planar
tetrahedral graph. -/
theorem normalisedSixJ_eq_reshetikhinTuraev (hθ : IsRibbon θ) {a b c d e g : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) g (negLeg a))
    (f₃ : multiplicitySpace V (negLeg g) (negLeg d) (negLeg b)) :
    (letI := twistPivotal θ hθ.1
     letI : TensorCat.IsSphericalFusion k C :=
       { leftTrace_eq_rightTrace := (isSpherical_twistPivotal hθ).leftTrace_eq_rightTrace }
     reshetikhinTuraev k (Quot.mk _ (tetraDrawing (graphCoupons C) (legEnd V a) (legEnd V b)
       (legEnd V c) (legEnd V d) (legEnd V e) (legEnd V g) (legVector V f₀) (legVector V f₁)
       (legVector V f₂) (legVector V f₃)))) = normalisedSixJ k θ V f₀ f₁ f₂ f₃ :=
  reshetikhinTuraev_tetraDrawing V hθ f₀ f₁ f₂ f₃

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Both values are scalars of the unit: the default of `endScalar` does not occur. -/
theorem values_smul_id {a b c d e g : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) g (negLeg a))
    (f₃ : multiplicitySpace V (negLeg g) (negLeg d) (negLeg b))
    (h : multiplicitySpace V (negLeg c) (negLeg b) (negLeg a)) :
    multiplicityPairing k θ V f₀ h • 𝟙 (𝟙_ C) =
        pairVectors (tripleCap (legPairing θ V a) (legPairing θ V b) (legPairing θ V c)) f₀ h ∧
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ • 𝟙 (𝟙_ C) =
        tetValue (legPairing θ V a) (legPairing θ V b) (legPairing θ V c) (legPairing θ V d)
          (legPairing θ V e) (legPairing θ V g) f₀ f₁ f₂ f₃ := by
  have hu := IsTensor.unit_end (k := k) (C := C)
  rw [multiplicityPairing_eq_pairVectors, normalisedSixJ_eq_pairVectors]
  exact ⟨endScalar_smul_id_eq hu _, endScalar_smul_id_eq hu _⟩

end Graphs

/-! ### Symmetry and perfectness -/

section Symmetry

open Shadow

universe w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} {V : ι → C} {r : ι → k}
  {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing does not depend on which of the two germs is read first. -/
theorem multiplicityPairing_comm (hθ : IsTwist θ) {x y z : ι}
    (f : multiplicitySpace V (x, true) (y, true) (z, true))
    (g : multiplicitySpace V (z, false) (y, false) (x, false)) :
    multiplicityPairing k θ V (x := (z, false)) (y := (y, false)) (z := (x, false)) g f =
      multiplicityPairing k θ V (x := (x, true)) (y := (y, true)) (z := (z, true)) f g := by
  simpa using FurtherTheory.TetrahedralSymbol.multiplicityPairing_symm (x := (x, true))
    (y := (y, true)) (z := (z, true)) hθ f g

/-- The pairing is invariant under cyclic permutations: both germs relisted by the two normalised
transpositions that move the first leg to the end. -/
theorem multiplicityPairing_cyclic (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V (swapLast k V r (swapFirst k V r f))
        (swapFirst k V r (swapLast k V r g)) =
      multiplicityPairing k θ V f g := by
  rw [multiplicityPairing_swapLast, Shadow.swapFirst_swapFirst hθ h hr,
    multiplicityPairing_swapFirst, Shadow.swapLast_swapLast hθ h hr]

/-- **Tetrahedral symmetry**, first generator: turning the graph about a node, so that the nodes
`0, 1, 2` move on by one, keeps the 6j-symbol. -/
theorem normalisedSixJ_tetrahedral [IsTensor k C] (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0) {a b c d e f : ι}
    (f₀ : multiplicitySpace V (a, true) (b, true) (c, true))
    (f₁ : multiplicitySpace V (c, false) (d, true) (e, true))
    (f₂ : multiplicitySpace V (e, false) (f, true) (a, false))
    (f₃ : multiplicitySpace V (f, false) (d, false) (b, false)) :
    normalisedSixJ k θ V (a := (c, false)) (b := (d, true)) (c := (e, true)) (d := (f, true))
        (e := (a, false)) (f := (b, true))
        f₁ f₂ f₀ (swapFirst k V r (swapLast k V r f₃)) =
      normalisedSixJ k θ V (a := (a, true)) (b := (b, true)) (c := (c, true)) (d := (d, true))
        (e := (e, true)) (f := (f, true)) f₀ f₁ f₂ f₃ := by
  simpa using FurtherTheory.TetrahedralSymbol.normalisedSixJ_rotate (a := (a, true))
    (b := (b, true)) (c := (c, true)) (d := (d, true)) (e := (e, true)) (f := (f, true))
    hθ h hr f₀ f₁ f₂ f₃

/-- **Tetrahedral symmetry**, second generator: exchanging two nodes, every vector relisted by a
normalised transposition, keeps the 6j-symbol. -/
theorem normalisedSixJ_tetrahedral_mirror [IsTensor k C] (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0) {a b c d e f : ι}
    (f₀ : multiplicitySpace V (a, true) (b, true) (c, true))
    (f₁ : multiplicitySpace V (c, false) (d, true) (e, true))
    (f₂ : multiplicitySpace V (e, false) (f, true) (a, false))
    (f₃ : multiplicitySpace V (f, false) (d, false) (b, false)) :
    normalisedSixJ k θ V (a := (b, true)) (b := (a, true)) (c := (c, true)) (d := (e, true))
        (e := (d, true)) (f := (f, false))
        (swapFirst k V r f₀) (swapLast k V r f₁) (swapFirst k V r f₃) (swapFirst k V r f₂) =
      normalisedSixJ k θ V (a := (a, true)) (b := (b, true)) (c := (c, true)) (d := (d, true))
        (e := (e, true)) (f := (f, true)) f₀ f₁ f₂ f₃ := by
  simpa using FurtherTheory.TetrahedralSymbol.normalisedSixJ_mirror (a := (a, true))
    (b := (b, true)) (c := (c, true)) (d := (d, true)) (e := (e, true)) (f := (f, true))
    hθ h hr f₀ f₁ f₂ f₃

variable (V) in
/-- **The pairing is perfect in a ribbon fusion category**: each basis at a germ has exactly one
dual family at the opposite germ. -/
theorem multiplicityPairing_perfect [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) {x y z : ι × Bool}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k (multiplicitySpace V x y z))
    (i : κ) :
    ∃! g, ∀ j, multiplicityPairing k θ V (b j) g = if j = i then 1 else 0 := by
  obtain ⟨b', -, h⟩ := exists_dual_multiplicityPairing V k θ b
  exact ⟨b' i, (h i _).2 rfl, fun g hg => (h i g).1 hg⟩

end Symmetry

/-! ### The other pairings of the library -/

section Pairings

open CategoryTheory.PivotalCategoryB FurtherNotions.ShadowPairing

universe w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} {θ : 𝟭 C ≅ 𝟭 C} (V : ι → C) {k : Type w} [Field k]
  [Preadditive C] [Linear k C]

/-- **The pairing of the source.** In a ribbon category it is the pairing of the morphisms from `𝟙`
to `X ⊗ Y ⊗ Z` with those to `Z* ⊗ Y* ⊗ X*`, for the pivotal structure of the twist. -/
theorem multiplicityPairing_eq_dualityPairing (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z) (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V f g =
      (letI := twistPivotal θ hθ; dualityPairing k V [x, y, z] f g) :=
  (FurtherTheory.DualityPairing.dualityPairing_twistPivotal V k hθ f g).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **With simple colours** the pairing is the modified one whose modified dimension is the
dimension: the theta graph may be cut open at its first edge. -/
theorem multiplicityPairing_eq_thetaPairing (hθ : IsTwist θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {i j l : ι}
    (hV : Function.Bijective (algebraMap k (End (V i)))) (f : 𝟙_ C ⟶ V i ⊗ (V j ⊗ V l))
    (g : 𝟙_ C ⟶ ((V l)ᘁ : C) ⊗ (((V j)ᘁ : C) ⊗ ((V i)ᘁ : C))) :
    multiplicityPairing k θ V (x := (i, true)) (y := (j, true)) (z := (l, true)) f g =
      (letI := twistPivotal θ hθ
       thetaPairing k ⊤ (ribbonScalarDim k θ) (e₁ := (V i, true)) (e₂ := (V j, true))
         (e₃ := (V l, true)) f g) :=
  (thetaPairing_ribbonScalarDim V hθ hu trivial hV f g).symm

/-- At a simple colour of dimension zero the pairing is zero: there the modified pairing, for
another modified dimension, is a different one. -/
theorem multiplicityPairing_of_dim_eq_zero (hθ : IsTwist θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {i j l : ι}
    (hV : Function.Bijective (algebraMap k (End (V i)))) (h₀ : ribbonScalarDim k θ (V i) = 0)
    (f : 𝟙_ C ⟶ V i ⊗ (V j ⊗ V l)) (g : 𝟙_ C ⟶ ((V l)ᘁ : C) ⊗ (((V j)ᘁ : C) ⊗ ((V i)ᘁ : C))) :
    multiplicityPairing k θ V (x := (i, true)) (y := (j, true)) (z := (l, true)) f g = 0 :=
  multiplicityPairing_eq_zero V hθ hu hV h₀ f g

end Pairings

/-! ### Spin one at `q = 1` -/

section Vectors

open FurtherTheory.ShadowVectorSpaces

/-- The invariant tensor of three copies of the vector representation of `so(3)`: the sign of
`i, j, l`. -/
def levi (i j l : Fin 3) : ℚ :=
  ((j : ℚ) - i) * ((l : ℚ) - j) * ((l : ℚ) - i) / 2

/-- **The theta graph of spin one**: two invariant tensors in the opposite cyclic orders
pair to `-6`. -/
theorem multiplicityPairing_spinOne :
    multiplicityPairing ℚ (Iso.refl _) (space 3)
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), true) ((), true) ((), true))
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), false) ((), false) ((), false)) =
        -6 := by
  refine (multiplicityPairing_tensorVector 3 levi levi).trans ?_
  decide +kernel

/-- **The tetrahedron of spin one** has the value `6`, which is `{1 1 1; 1 1 1} = 1/6` for
tensors of norm `1`. -/
theorem normalisedSixJ_spinOne :
    normalisedSixJ ℚ (Iso.refl _) (space 3)
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), true) ((), true) ((), true))
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), false) ((), true) ((), true))
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), false) ((), true) ((), false))
      (tensorVector 3 levi : multiplicitySpace (space 3) ((), false) ((), false) ((), false)) =
        6 := by
  refine (normalisedSixJ_tensorVector 3 levi levi levi levi).trans ?_
  decide +kernel

/-- Which legs meet: four tensors concentrated on the indices `010`, `011`, `100`, `011` fit along
the six edges, and with the first two legs of the last node exchanged they do not. -/
theorem normalisedSixJ_wiring :
    let u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ :=
      fun a b c i j l => if i = a ∧ j = b ∧ l = c then 1 else 0
    normalisedSixJ ℚ (Iso.refl _) (space 2)
      (tensorVector 2 (u 0 1 0) : multiplicitySpace (space 2) ((), true) ((), true) ((), true))
      (tensorVector 2 (u 0 1 1) : multiplicitySpace (space 2) ((), false) ((), true) ((), true))
      (tensorVector 2 (u 1 0 0) : multiplicitySpace (space 2) ((), false) ((), true) ((), false))
      (tensorVector 2 (u 0 1 1) : multiplicitySpace (space 2) ((), false) ((), false) ((), false)) =
        1 ∧
    normalisedSixJ ℚ (Iso.refl _) (space 2)
      (tensorVector 2 (u 0 1 0) : multiplicitySpace (space 2) ((), true) ((), true) ((), true))
      (tensorVector 2 (u 0 1 1) : multiplicitySpace (space 2) ((), false) ((), true) ((), true))
      (tensorVector 2 (u 1 0 0) : multiplicitySpace (space 2) ((), false) ((), true) ((), false))
      (tensorVector 2 (u 1 0 1) : multiplicitySpace (space 2) ((), false) ((), false) ((), false)) =
        0 := by
  intro u
  refine ⟨(normalisedSixJ_tensorVector 2 _ _ _ _).trans ?_,
    (normalisedSixJ_tensorVector 2 _ _ _ _).trans ?_⟩
  all_goals decide +kernel

end Vectors

section Anyons

/-- The planar tetrahedron of anyons has no crossing: with all dimensions `1` and four vectors `1`
it is `1`. -/
theorem normalisedSixJ_anyon :
    normalisedSixJ (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (ofScalar 1 (by decide) : multiplicitySpace anyons (1, true) (1, true) (1, true))
      (ofScalar 1 (by decide) : multiplicitySpace anyons (1, false) (2, true) (2, true))
      (ofScalar 1 (by decide) : multiplicitySpace anyons (2, false) (0, true) (1, false))
      (ofScalar 1 (by decide) : multiplicitySpace anyons (0, false) (2, false) (1, false)) = 1 := by
  refine (normalisedSixJ_quadratic anyons (ofScalar 1 _) (ofScalar 1 _) (ofScalar 1 _)
    (ofScalar 1 _)).trans ?_
  show (1 : ZMod 7) * 1 * 1 * 1 = 1
  norm_num

end Anyons

/-! ### Quantum `sl₂` -/

section QuantumSl2

open QuantumGroup QuantumSl2 FurtherTheory.QuantumSixJ

variable {s : ℂˣ} (hs : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)

/-- The simple modules of quantum `sl₂` at `q = s ^ 2`, not a root of unity, as colours: the colour
`n` is the module of spin `n / 2`. -/
noncomputable abbrev spins : ℕ → FundamentalCat (s ^ 2) :=
  colour fun n => isFundamentalSummand_of_generic hs (vermaQuotient (s ^ 2) n)

/-- A vector at three legs and a vector at the opposite ones that is dual to it. -/
structure DualVectors (x y z : ℕ × Bool) where
  vec : multiplicitySpace (spins hs) x y z
  dual : multiplicitySpace (spins hs) (negLeg z) (negLeg y) (negLeg x)
  pairing_eq_one : multiplicityPairing ℂ (FundamentalCat.twist s) (spins hs) vec dual = 1

/-- There are such vectors exactly when the triple of spins is admissible. -/
theorem nonempty_dualVectors_iff {x y z : ℕ × Bool} :
    Nonempty (DualVectors hs x y z) ↔ IsAdmissibleSpinTriple (x.1 / 2) (y.1 / 2) (z.1 / 2) := by
  refine ⟨fun ⟨u⟩ => ?_, fun h => ?_⟩
  · refine isAdmissibleSpinTriple_iff_exists_strands.2
      (not_imp_comm.1 (multiplicitySpace_eq_zero _ hs u.vec) fun h => ?_)
    simpa [h, multiplicityPairing, endScalar_zero] using u.pairing_eq_one
  · obtain ⟨i, j, l, hx, hy, hz⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h
    obtain ⟨f, g, h⟩ := exists_multiplicityPairing_eq_one _ hs hx hy hz
    exact ⟨⟨f, g, h⟩⟩

/-- **The quantum 6j-symbol of half-integer spins.** For dual vectors at the four nodes the
tetrahedron of one of each pair times that of the others is the square of the quantum 6j-symbol,
triangle coefficients included, up to the sign of its power of `i`. -/
theorem normalisedSixJ_spins {a b c d e f : ℕ} (u₀ : DualVectors hs (a, true) (b, true) (c, true))
    (u₁ : DualVectors hs (c, false) (d, true) (e, true))
    (u₂ : DualVectors hs (e, false) (f, true) (a, false))
    (u₃ : DualVectors hs (f, false) (d, false) (b, false)) :
    normalisedSixJ ℂ (FundamentalCat.twist s) (spins hs) u₀.vec u₁.vec u₂.vec u₃.vec *
        normalisedSixJ ℂ (FundamentalCat.twist s) (spins hs) u₂.dual u₁.dual u₀.dual u₃.dual =
      (-1) ^ (a + b + c + d + e + f) *
        spinSixJSymbol (s ^ 2) (a / 2) (b / 2) (c / 2) (d / 2) (e / 2) (f / 2) ^ 2 := by
  have key {x y z : ℕ} {i j l : Bool} (u : DualVectors hs (x, i) (y, j) (z, l)) :
      IsAdmissibleSpinTriple (x / 2) (y / 2) (z / 2) := (nonempty_dualVectors_iff hs).1 ⟨u⟩
  have turn {x y z : ℕ} (h : IsAdmissibleSpinTriple (x / 2) (y / 2) (z / 2)) :
      IsAdmissibleSpinTriple (y / 2) (z / 2) (x / 2) := by
    obtain ⟨i, j, l, hx, hy, hz⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h
    exact isAdmissibleSpinTriple_iff_exists_strands.2
      ⟨j, l, i, (add_comm j i).trans hy, hz, (add_comm l i).trans hx⟩
  refine (normalisedSixJ_mul_eq_spinSixJSymbol_sq hs _ (key u₀) (turn (turn (key u₂)))
    (turn (key u₃)) (turn (key u₁)) u₀.vec u₀.dual u₁.vec u₁.dual u₂.vec u₂.dual u₃.vec
    u₃.dual).trans ?_
  have h := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) u₀.pairing_eq_one
    u₁.pairing_eq_one) u₂.pairing_eq_one) u₃.pairing_eq_one
  exact (congrArg _ h).trans (by ring)

/-- The 6j-symbol vanishes when the spins at one node are not admissible. -/
theorem normalisedSixJ_spins_eq_zero {a b c d e f : ℕ × Bool}
    (h : ¬(IsAdmissibleSpinTriple (a.1 / 2) (b.1 / 2) (c.1 / 2) ∧
      IsAdmissibleSpinTriple (a.1 / 2) (e.1 / 2) (f.1 / 2) ∧
      IsAdmissibleSpinTriple (d.1 / 2) (b.1 / 2) (f.1 / 2) ∧
      IsAdmissibleSpinTriple (d.1 / 2) (e.1 / 2) (c.1 / 2)))
    (f₀ : multiplicitySpace (spins hs) a b c) (f₁ : multiplicitySpace (spins hs) (negLeg c) d e)
    (f₂ : multiplicitySpace (spins hs) (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace (spins hs) (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ ℂ (FundamentalCat.twist s) (spins hs) f₀ f₁ f₂ f₃ = 0 := by
  have h' : f₀ = 0 ∨ f₁ = 0 ∨ f₂ = 0 ∨ f₃ = 0 := by
    contrapose! h
    have key {x y z : ℕ × Bool} {v : multiplicitySpace (spins hs) x y z} (hv : v ≠ 0) :=
      not_imp_comm.1 (multiplicitySpace_eq_zero _ hs v) hv
    obtain ⟨ab, bc, ac, ha, hb, hc⟩ := key h.1
    obtain ⟨cd, de, ce, hc', hd, he⟩ := key h.2.1
    obtain ⟨ef, fa, ea, he', hf, ha'⟩ := key h.2.2.1
    obtain ⟨df, bd, bf, hf', hd', hb'⟩ := key h.2.2.2
    dsimp only [negLeg] at hc' he' ha' hf' hd' hb'
    simp only [isAdmissibleSpinTriple_iff_exists_strands]
    exact ⟨⟨ab, bc, ac, ha, hb, hc⟩, ⟨ea, ef, fa, by omega, by omega, by omega⟩,
      ⟨bd, bf, df, by omega, by omega, by omega⟩, ⟨de, ce, cd, by omega, by omega, by omega⟩⟩
  rcases h' with rfl | rfl | rfl | rfl <;> simp [normalisedSixJ, bendLeg, endScalar_zero]

end QuantumSl2

end TensorCat.TetrahedralSymbolSanity
