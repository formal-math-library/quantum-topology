/-
Tests for `Canon.SurgeredRibbon.FramingConstant`.
-/
import Canon.SurgeredRibbon.FramingConstant
import Canon.SurgeredRibbon.Bracket.Sanity
import Canon.Lemmas.SurgeredRibbon.BracketTurn
import Canon.Lemmas.Hennings.CyclicCharacters

/-!
# Tests for the framing-change constants

* The band of `u = 1` is the right-handed full turn and the band of `u = -1` the full turn the
  other way.
* Values: `C₊` has the value `∑_{a ∈ L} (dim a / X) tr θ_a` and `C₋` has the value
  `∑_{a ∈ L} (dim a / X) tr θ_a⁻¹`, whatever the colour of the band and the drawing chosen.
* Concrete values: for finite-dimensional vector spaces with the trivial twist both constants
  have the value `X`, and `X` is `1` or `-1` when the unit object is the only label; over the
  rational numbers, with the unit object as only label and `X = 1`, both are `1`.
* The setting of the source: the representations of a ribbon Hopf algebra; for the group
  algebra of the group of order three, with its three characters as labels, the constants are
  the two Gauss sums `(1 + 2 ζ) / X` and `(1 + 2 ζ²) / X`, with `X² = 3`, which are different
  and have the product `1`; over the complex numbers, with `X = √3`, they are `i` and `-i`.
* The values are the only ones when the tensor product is bilinear.
* The law that the constants are for: adjoining an unknotted surgery ribbon with framing `±1`,
  unlinked from the rest, multiplies the bracket by a value of `C±`.
* Failing examples: there is no value without labels, and `X` must be a non-zero square root
  of the sum of the squares of the dimensions of the labels.
-/

namespace RibbonGraphB

namespace FramingConstantSanity

open CategoryTheory MonoidalCategory Set TensorCat ESRG ESRG.Rep

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

omit [BraidedCategory C] [Preadditive C] in
/-- The band of `u = 1` is the right-handed full turn. -/
theorem turn_one (V : C) :
    IsFramingConstant.turn 1 V = RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)) :=
  if_pos rfl

omit [BraidedCategory C] [Preadditive C] in
/-- The band of `u = -1` is the full turn the other way. -/
theorem turn_neg_one (V : C) :
    IsFramingConstant.turn (-1) V =
      RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V, true)) :=
  if_neg (by decide)

omit [Preadditive C] in
/-- The functor of Reshetikhin and Turaev sends the band of `u = 1` to the twist `θ_V`: the
full turn of this band is the positive one. -/
theorem eval_turn_one (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    RibbonDiagramB.eval θ (IsFramingConstant.turn 1 V) = θ.hom.app V := by
  rw [turn_one]
  rfl

omit [Preadditive C] in
/-- The functor of Reshetikhin and Turaev sends the band of `u = -1` to the inverse twist
`θ_V⁻¹`. -/
theorem eval_turn_neg_one (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    RibbonDiagramB.eval θ (IsFramingConstant.turn (-1) V) = θ.inv.app V := by
  rw [turn_neg_one]
  rfl

/-- Value of `C₊`: the sum over the labels `a` of the traces of the twists `θ_a`, with the
weights `dim a / X`. -/
theorem isFramingConstant_one {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) :
    IsFramingConstant k θ L X 1
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a)) := by
  obtain ⟨Λ, R, hΛ, hg, hb⟩ := exists_isBracket_closure_twist k hθ L hX hX2 (𝟙_ C) (∅ : Set C)
  exact ⟨𝟙_ C, Λ, R, (turn_one (𝟙_ C)).symm ▸ hΛ, hg, hb.2.2.2.1.2.2.symm, hb⟩

/-- Value of `C₋`: the sum over the labels `a` of the traces of the inverse twists `θ_a⁻¹`,
with the weights `dim a / X`. -/
theorem isFramingConstant_neg_one {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) :
    IsFramingConstant k θ L X (-1)
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.inv.app a)) := by
  obtain ⟨Λ, R, hΛ, hg, -, hΛR⟩ := exists_closure
    (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (𝟙_ C, true)) : RibbonDiagramB C _ _)
    (RibbonDiagramB.figure_twistInv_snd _) (RibbonDiagramB.isDrawn_twistInv _) (∅ : Set C)
  exact ⟨𝟙_ C, Λ, R, (turn_neg_one (𝟙_ C)).symm ▸ hΛ, hg, hΛR.2.2.symm,
    BracketSanity.isBracket_closure_twistInv k hθ L hX hX2 hΛ R hg hΛR⟩

/-- The choices in the definition play no role for the value of `C₊`. Whatever the colour `V`
of the band, the closed ribbon `Λ` with the figure of its closure and the ribbon diagram with
surgery ribbons `R`, with an empty graph and the surgery ribbon of `Λ`, the bracket of `R` for
the direction of `Λ` has the value `∑_{a ∈ L} (dim a / X) tr θ_a`. -/
theorem isBracket_of_figure_eq_closure_turn_one (P : Set C) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C)
    {X : k} (hX : X ≠ 0) (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2) {V : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (IsFramingConstant.turn 1 V).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a)) := by
  rw [turn_one] at hΛ
  exact BracketSanity.isBracket_closure_twist k hθ L hX hX2 hΛ R hg hΛR

/-- The choices in the definition play no role for the value of `C₋`: as above, with the value
`∑_{a ∈ L} (dim a / X) tr θ_a⁻¹`. -/
theorem isBracket_of_figure_eq_closure_turn_neg_one (P : Set C) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (L : Finset C) {X : k} (hX : X ≠ 0) (hX2 : X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2)
    {V : C} {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (IsFramingConstant.turn (-1) V).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) :
    IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R Λ
      (∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.inv.app a)) := by
  rw [turn_neg_one] at hΛ
  exact BracketSanity.isBracket_closure_twistInv k hθ L hX hX2 hΛ R hg hΛR

/-- The constant `C₊` is well defined as soon as the functor of Reshetikhin and Turaev is well
defined on ribbon graphs: if any two expressions in elementary graphs that draw isomorphic
ribbon diagrams have the same image, then `∑_{a ∈ L} (dim a / X) tr θ_a` is the only value of
`C₊`, whatever the colour of the band and the drawing chosen. -/
theorem IsFramingConstant.eq_of_invariant_one {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {f : 𝟙_ C ⟶ 𝟙_ C}
    (hinv : ∀ (D D' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (E E' : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      E.figure = D.figure → E'.figure = D'.figure → E.Isomorphic E' →
      RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D')
    (h : IsFramingConstant k θ L X 1 f) :
    f = ∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a) := by
  obtain ⟨V, Λ, R, hΛ, hg, -, hb⟩ := h
  exact BracketSanity.IsBracket.eq_of_invariant (S := FreeMonoidalCategory.unit)
    (T := FreeMonoidalCategory.unit) k hinv hb
    (isBracket_of_figure_eq_closure_turn_one k ∅ hb.1 L hb.2.1 hb.2.2.1 hΛ R hg hb.2.2.2.1)

/-- The constant `C₋` is well defined as soon as the functor of Reshetikhin and Turaev is well
defined on ribbon graphs: under the same condition, `∑_{a ∈ L} (dim a / X) tr θ_a⁻¹` is the
only value of `C₋`. -/
theorem IsFramingConstant.eq_of_invariant_neg_one {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {f : 𝟙_ C ⟶ 𝟙_ C}
    (hinv : ∀ (D D' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (E E' : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      E.figure = D.figure → E'.figure = D'.figure → E.Isomorphic E' →
      RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D')
    (h : IsFramingConstant k θ L X (-1) f) :
    f = ∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.inv.app a) := by
  obtain ⟨V, Λ, R, hΛ, hg, -, hb⟩ := h
  exact BracketSanity.IsBracket.eq_of_invariant (S := FreeMonoidalCategory.unit)
    (T := FreeMonoidalCategory.unit) k hinv hb
    (isBracket_of_figure_eq_closure_turn_neg_one k ∅ hb.1 L hb.2.1 hb.2.2.1 hΛ R hg hb.2.2.2.1)

/-- Uniqueness. With a bilinear tensor product the framing-change constants are well defined:
`C₊` has only the value `∑_{a ∈ L} (dim a / X) tr θ_a` and `C₋` only the value
`∑_{a ∈ L} (dim a / X) tr θ_a⁻¹`. -/
theorem IsFramingConstant.eq [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {f : 𝟙_ C ⟶ 𝟙_ C} :
    (IsFramingConstant k θ L X 1 f →
        f = ∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.hom.app a)) ∧
      (IsFramingConstant k θ L X (-1) f →
        f = ∑ a ∈ L, (ribbonScalarDim k θ a / X) • ribbonTrace θ (θ.inv.app a)) := by
  have key : ∀ {u : ℤˣ}, IsFramingConstant k θ L X u f → IsRibbon θ :=
    fun ⟨_, _, _, _, _, _, hb⟩ => hb.1
  exact ⟨fun h => IsFramingConstant.eq_of_invariant_one k
      (BracketSanity.eval_eq_of_isomorphic (key h)) h,
    fun h => IsFramingConstant.eq_of_invariant_neg_one k
      (BracketSanity.eval_eq_of_isomorphic (key h)) h⟩

/-- The colours allowed on the graph play no role, since the graph is empty: the values of the
framing-change constant are the brackets of the ribbon diagrams with surgery ribbons, with
colours in any set `P`, that have an empty graph and the surgery ribbon of the closure of the
band. -/
theorem isFramingConstant_iff_rep (P : Set C) (θ : 𝟭 C ≅ 𝟭 C) (L : Finset C) (X : k) (u : ℤˣ)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    IsFramingConstant k θ L X u f ↔
      ∃ (V : C) (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
        (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty),
        Λ.figure = (IsFramingConstant.turn u V).closure.figure ∧
        R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
        R.ribbons = Λ.figure.bands ∧
        IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R
          Λ f := by
  constructor
  · rintro ⟨V, Λ, R, hΛ, hg, hr, hb⟩
    have hc : ∀ r, R.graph.colouring.ribbon r ∈ P := fun r => (R.colour_mem r).elim
    exact ⟨V, Λ, ⟨R.1, hc, R.2.2⟩, hΛ, hg, hr, hb⟩
  · rintro ⟨V, Λ, R, hΛ, hg, hr, hb⟩
    have hc : ∀ r, R.graph.colouring.ribbon r ∈ (∅ : Set C) := fun r =>
      (Fin.cast (congrArg (fun D : Diagram _ _ => D.graph.ribbons) hg) r).elim0
    exact ⟨V, Λ, ⟨R.1, hc, R.2.2⟩, hΛ, hg, hr, hb⟩

/-- `X` is a non-zero square root of the sum of the squares of the dimensions of the labels,
as for every bracket. -/
theorem IsFramingConstant.sq_eq {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k} {u : ℤˣ}
    {f : 𝟙_ C ⟶ 𝟙_ C} (h : IsFramingConstant k θ L X u f) :
    X ≠ 0 ∧ X ^ 2 = ∑ a ∈ L, ribbonScalarDim k θ a ^ 2 := by
  obtain ⟨V, Λ, R, -, -, -, hb⟩ := h
  exact ⟨hb.2.1, hb.2.2.1⟩

/-- Failing example. Without labels the framing-change constants have no value. -/
theorem not_isFramingConstant_empty (θ : 𝟭 C ≅ 𝟭 C) (X : k) (u : ℤˣ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsFramingConstant k θ ∅ X u f := by
  rintro ⟨V, Λ, R, -, -, -, hb⟩
  exact BracketSanity.not_isBracket_empty (S := FreeMonoidalCategory.unit)
    (T := FreeMonoidalCategory.unit) k θ X R Λ f hb

/-- Failing example. With the unit object as only label, for a twist, the framing-change
constants have a value only for `X = 1` and `X = -1`. -/
theorem eq_or_eq_neg_of_isFramingConstant_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (h1 : 𝟙 (𝟙_ C) ≠ 0) {X : k} {u : ℤˣ} {f : 𝟙_ C ⟶ 𝟙_ C}
    (h : IsFramingConstant k θ {𝟙_ C} X u f) : X = 1 ∨ X = -1 := by
  obtain ⟨V, Λ, R, -, -, -, hb⟩ := h
  exact BracketSanity.eq_or_eq_neg_of_isBracket_unit (S := FreeMonoidalCategory.unit)
    (T := FreeMonoidalCategory.unit) k hθ h1 hb

/-- One surgery ribbon and nothing else. In every instance of the definition the closed ribbon
`Λ` has exactly one ribbon and no coupon, the graph of `R` has no point, and the set of the
surgery ribbons of `R` is not empty. -/
theorem IsFramingConstant.exists_one_ribbon {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k} {u : ℤˣ}
    {f : 𝟙_ C ⟶ 𝟙_ C} (h : IsFramingConstant k θ L X u f) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep (∅ : Set C) (Boundary.empty : Boundary C) Boundary.empty),
      Λ.graph.ribbons = 1 ∧ Λ.graph.coupons = 0 ∧ R.graph.support = ∅ ∧ R.ribbons ≠ ∅ ∧
      IsBracket (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) k θ L X R
        Λ f := by
  obtain ⟨V, Λ, R, hΛ, hg, hr, hb⟩ := h
  have hT2 : (IsFramingConstant.turn u V).figure.2 = ∅ := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [turn_one]
      exact RibbonDiagramB.figure_twist_snd _
    · rw [turn_neg_one]
      exact RibbonDiagramB.figure_twistInv_snd _
  have hTh : Figure.horizontal (IsFramingConstant.turn u V).figure = ∅ := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [turn_one]
      exact RibbonDiagramB.horizontal_figure_twist _
    · rw [turn_neg_one]
      exact RibbonDiagramB.horizontal_figure_twistInv _
  have hs := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure _ hT2 hTh Λ hΛ
  obtain ⟨r₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have h1 : Λ.graph.ribbons = 1 := by
    have h0 : Λ.graph.ribbons ≠ 0 := fun h0 => (Fin.cast h0 r₀).elim0
    have h2 : Λ.graph.ribbons ≤ 1 := by
      by_contra hlt
      have hlt' : 1 < Λ.graph.ribbons := Nat.lt_of_not_le hlt
      have := hs.elim (⟨0, by omega⟩ : Fin Λ.graph.ribbons) ⟨1, hlt'⟩
      exact absurd (congrArg Fin.val this) (by simp)
    omega
  refine ⟨Λ, R, h1, hb.2.2.2.1.1, ?_, ?_, hb⟩
  · rw [hg, Diagram.void_support]
  · intro h0
    have hb0 : Λ.figure.bands = ∅ := hr.symm.trans h0
    have := (Figure.bands_eq_empty_iff _).1 hb0
    rw [Λ.figure_fst_eq_empty_iff] at this
    omega

/-- The law that the constants are for, when the tensor product of the category is bilinear:
adjoining an unknotted surgery ribbon with framing `u`, unlinked from the rest, multiplies the
bracket by the framing-change constant. If `f` is a value of the bracket of `R₁`, for the
directions `Λ₁`, and `c` a value of `C₊`, for `u = 1`, or of `C₋`, for `u = -1`, then `f ⊗ c`
is a value of the bracket of a ribbon diagram with surgery ribbons `R`: its graph is the graph
of `R₁` beside the empty graph, and its surgery ribbons are those of `R₁`, retracted into the
half `y < 1 / 2` of the cube, and the band of the closure of a vertical band with one full
turn, retracted into the half `y > 1 / 2`. -/
theorem IsFramingConstant.exists_adjoin [MonoidalPreadditive C] [MonoidalLinear k C]
    {P : Set C} {S T : FreeMonoidalCategory (C × Bool)} {θ : 𝟭 C ≅ 𝟭 C} {L : Finset C} {X : k}
    {u : ℤˣ} {R₁ : ESRG.Rep P (RibbonDiagramB.boundary S) (RibbonDiagramB.boundary T)}
    {Λ₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {f : RibbonDiagramB.obj S ⟶ RibbonDiagramB.obj T} {c : 𝟙_ C ⟶ 𝟙_ C}
    (h₁ : IsBracket k θ L X R₁ Λ₁ f) (hc : IsFramingConstant k θ L X u c) :
    ∃ (V : C) (Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (RibbonDiagramB.boundary (S.tensor FreeMonoidalCategory.unit))
        (RibbonDiagramB.boundary (T.tensor FreeMonoidalCategory.unit)))
      (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      Λ₂.figure = (IsFramingConstant.turn u V).closure.figure ∧
      R₁.graph.IsTensor (Diagram.void Boundary.empty_pts Boundary.empty_pts) R.graph ∧
      R.ribbons = Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands Λ₂.figure.bands ∧
      Λ.figure = Λ₁.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        Λ₂.figure.map (Block.tube fun _ => Block.rHalf) ∧
      IsBracket (S := S.tensor FreeMonoidalCategory.unit)
        (T := T.tensor FreeMonoidalCategory.unit) k θ L X R Λ (f ⊗ₘ c) := by
  obtain ⟨V, Λ₂, R₂, hΛ₂, hg₂, hr₂, hb₂⟩ := (isFramingConstant_iff_rep k P θ L X u c).1 hc
  obtain ⟨R, Λ, hG, hR, hΛ, hb⟩ := BracketSanity.exists_isBracket_juxtaposition k h₁ hb₂
  exact ⟨V, Λ₂, R, Λ, hΛ₂, hg₂ ▸ hG, hr₂ ▸ hR, hΛ, hb⟩

/-- Concrete values. For finite-dimensional vector spaces with the trivial twist and a finite
set `L` of them as labels, `X` is a non-zero square root of the sum of the squares of their
dimensions, and both framing-change constants have the value `X`. -/
theorem isFramingConstant_fgModuleCat_refl (K : Type u) [Field K]
    (L : Finset (FGModuleCat.{u} K)) {X : K} (hX : X ≠ 0)
    (hX2 : X ^ 2 = ∑ a ∈ L, (Module.finrank K a : K) ^ 2) (u : ℤˣ) :
    IsFramingConstant K (Iso.refl (𝟭 (FGModuleCat.{u} K))) L X u
      (X • 𝟙 (𝟙_ (FGModuleCat.{u} K))) := by
  have hd : ∀ a : FGModuleCat.{u} K,
      ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) a = (Module.finrank K a : K) :=
    fun a => fgModuleCat_endScalar_ribbonDim_refl K a
  have hX2' : X ^ 2 = ∑ a ∈ L, ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) a ^ 2 := by
    rw [hX2]
    exact Finset.sum_congr rfl fun a _ => by rw [hd]
  have hs : ∑ a ∈ L, (ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) a / X) •
      ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} K))) (𝟙 a) =
      X • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
    have ht : ∀ a ∈ L, (ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) a / X) •
        ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} K))) (𝟙 a) =
        ((Module.finrank K a : K) ^ 2 / X) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
      intro a _
      have e : ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} K))) (𝟙 a) =
          (Module.finrank K a : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := fgModuleCat_ribbonDim_refl K a
      rw [e, hd, smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl ht, ← Finset.sum_smul, ← Finset.sum_div, ← hX2, sq,
      mul_div_assoc, div_self hX, mul_one]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [← hs]
    exact isFramingConstant_one K isRibbon_refl_of_symmetric L hX hX2'
  · rw [← hs]
    exact isFramingConstant_neg_one K isRibbon_refl_of_symmetric L hX hX2'

/-- A closed instance. For finite-dimensional rational vector spaces with the trivial twist, the
unit object as only label and `X = 1`, both framing-change constants have the value `1`, the
identity of the unit object. -/
theorem isFramingConstant_rat_unit (u : ℤˣ) :
    IsFramingConstant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) {𝟙_ (FGModuleCat.{0} ℚ)} 1 u
      (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) := by
  have hr : (Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) : ℚ) = 1 := by
    exact_mod_cast Module.finrank_self ℚ
  have h := isFramingConstant_fgModuleCat_refl ℚ {𝟙_ (FGModuleCat.{0} ℚ)} (X := 1) one_ne_zero
    (by rw [Finset.sum_singleton, hr]) u
  rwa [one_smul] at h

/-- The setting of the source. For a ribbon Hopf algebra `U` over a field, with the braiding of
its universal R-matrix and the twist of its ribbon element on its finite-dimensional
representations, and a finite set `L` of representations as labels: `C₊` has the value
`∑_{a ∈ L} (dim a / X) tr θ_a` and `C₋` has the value `∑_{a ∈ L} (dim a / X) tr θ_a⁻¹`, where
`θ_a` is the action of the inverse of the ribbon element on `a`. -/
theorem isFramingConstant_rep {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {R₀ : TensorProduct k U U} {v : U} (hv : Hopf.IsRibbonElement k R₀ v) :
    letI := Hopf.FDRep.ribbonBraiding hv
    ∀ (L : Finset (Hopf.FDRep k U)) {X : k}, X ≠ 0 →
      X ^ 2 = ∑ a ∈ L, ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a ^ 2 →
      IsFramingConstant k (Hopf.FDRep.ribbonTwist hv).1 L X 1
          (∑ a ∈ L, (ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a / X) •
            ribbonTrace (Hopf.FDRep.ribbonTwist hv).1
              ((Hopf.FDRep.ribbonTwist hv).1.hom.app a)) ∧
        IsFramingConstant k (Hopf.FDRep.ribbonTwist hv).1 L X (-1)
          (∑ a ∈ L, (ribbonScalarDim k (Hopf.FDRep.ribbonTwist hv).1 a / X) •
            ribbonTrace (Hopf.FDRep.ribbonTwist hv).1
              ((Hopf.FDRep.ribbonTwist hv).1.inv.app a)) := by
  let := Hopf.FDRep.ribbonBraiding hv
  intro L X hX hX2
  exact ⟨isFramingConstant_one k (Hopf.FDRep.ribbonTwist hv).2 L hX hX2,
    isFramingConstant_neg_one k (Hopf.FDRep.ribbonTwist hv).2 L hX hX2⟩

/-- The setting of the source, with a twist that is not trivial. Let `ζ` be a primitive cube
root of unity in a field `K` in which `3` is invertible, and take the group algebra of the group
of order three with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, its Drinfeld element for ribbon
element and the three characters `g ↦ ζ^j` for labels. They have dimension `1`, so that `X` is
a square root of `3`, and the twist is `1`, `ζ`, `ζ` on them: `C₊` has the value
`(1 + 2 ζ) / X` and `C₋` has the value `(1 + 2 ζ²) / X`. These two Gauss sums have the product
`1`, and they are different when `2 ≠ 0`. -/
theorem isFramingConstant_cyclicThree {K : Type u} [Field K] [Invertible (3 : K)] {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    [DecidableEq (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))] {X : K}
    (hX : X ^ 2 = 3) :
    letI := Hopf.FDRep.ribbonBraiding (Hennings.isRibbonElement_cyclic hζ)
    (IsFramingConstant K (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
        (Finset.univ.image fun j : Fin 3 =>
          Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j)) X 1
        (((1 + 2 * ζ) / X) •
          𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3)))))) ∧
      IsFramingConstant K (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
        (Finset.univ.image fun j : Fin 3 =>
          Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j)) X (-1)
        (((1 + 2 * ζ ^ 2) / X) •
          𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))))) ∧
      (1 + 2 * ζ) / X * ((1 + 2 * ζ ^ 2) / X) = 1 ∧
      ((2 : K) ≠ 0 → (1 + 2 * ζ) / X ≠ (1 + 2 * ζ ^ 2) / X) := by
  let := Hopf.FDRep.ribbonBraiding (Hennings.isRibbonElement_cyclic hζ)
  have h3 : (3 : K) ≠ 0 := Invertible.ne_zero 3
  have h3' : ⅟(3 : K) * 3 = 1 := invOf_mul_self 3
  have h1 : 𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))) ≠ 0 :=
    Hopf.FDRep.id_unit_ne_zero
  have hinj := Hennings.injective_ofChar_powerCharacter hζ hζ3
  have hX0 : X ≠ 0 := by
    rintro rfl
    exact h3 (by rw [← hX]; ring)
  have hd : ∀ j : ℕ,
      ribbonScalarDim K (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
        (Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j)) = 1 := by
    intro j
    rw [ribbonScalarDim, ribbonDim, Hennings.ribbonTrace_cyclic hζ]
    have e : LinearMap.trace K K (LinearMap.id : K →ₗ[K] K) = 1 :=
      (LinearMap.trace_id K K).trans (by rw [Module.finrank_self, Nat.cast_one])
    exact (congrArg (fun c : K => endScalar K (c • 𝟙 (𝟙_ (Hopf.FDRep K
      (MonoidAlgebra K (Multiplicative (ZMod 3))))))) e).trans (endScalar_smul_id K h1 1)
  have hX2 : X ^ 2 = ∑ a ∈ Finset.univ.image fun j : Fin 3 =>
      Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j),
      ribbonScalarDim K (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1 a ^ 2 := by
    rw [Finset.sum_image hinj.injOn, Fin.sum_univ_three, hd, hd, hd, hX]
    norm_num
  have hp : ∀ j : ℕ,
      ribbonTrace (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
        ((Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1.hom.app
          (Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j))) =
      (⅟3 * ((1 + 2 * ζ) + (2 + ζ ^ 2) * (ζ ^ j + (ζ ^ j) ^ 2))) •
        𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))) := by
    intro j
    rw [Hennings.ribbonTrace_cyclic hζ]
    exact congrArg (· • 𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))))
      ((Hopf.FDRep.trace_ofChar _ _).trans
        (Hennings.powerCharacter_inverse_cyclicRibbon hζ hζ3 j))
  have hm : ∀ j : ℕ,
      ribbonTrace (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
        ((Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1.inv.app
          (Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j))) =
      (⅟3 * ((1 + 2 * ζ ^ 2) + (2 + ζ) * (ζ ^ j + (ζ ^ j) ^ 2))) •
        𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))) := by
    intro j
    rw [Hennings.ribbonTrace_cyclic hζ]
    exact congrArg (· • 𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))))
      ((Hopf.FDRep.trace_ofChar _ _).trans (Hennings.powerCharacter_cyclicRibbon hζ3 j))
  have h := isFramingConstant_one K
    (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).2 _ hX0 hX2
  have h' := isFramingConstant_neg_one K
    (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).2 _ hX0 hX2
  rw [Finset.sum_image hinj.injOn, Fin.sum_univ_three] at h h'
  simp only [hd, hp, smul_smul, ← add_smul] at h
  simp only [hd, hm, smul_smul, ← add_smul] at h'
  refine ⟨⟨?_, ?_⟩, ?_, fun h2 he => ?_⟩
  · convert h using 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linear_combination (-(1 / X * ⅟3)) * ((2 + ζ ^ 2) * (2 * hζ + ζ * hζ3)) -
      ((1 + 2 * ζ) / X) * h3'
  · convert h' using 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linear_combination (-(1 / X * ⅟3)) * ((2 + ζ) * (2 * hζ + ζ * hζ3)) -
      ((1 + 2 * ζ ^ 2) / X) * h3'
  · rw [div_mul_div_comm, ← sq, hX, div_eq_one_iff_eq h3]
    linear_combination 2 * hζ + 4 * hζ3
  · have he' : 1 + 2 * ζ = 1 + 2 * ζ ^ 2 := by
      rw [div_left_inj' hX0] at he
      exact he
    have hz : ζ - ζ ^ 2 = 0 := by
      have : 2 * (ζ - ζ ^ 2) = 0 := by linear_combination he'
      exact (mul_eq_zero.1 this).resolve_left h2
    exact h3 (by linear_combination (3 - 2 * ζ) * hζ - (2 * ζ + 1) * hz)

/-- A closed instance with a twist that is not trivial. For the group algebra of the group of
order three over the complex numbers, with the primitive cube root of unity
`ζ = (-1 + √3 i) / 2`, its three characters as labels and `X = √3`, the framing-change constant
`C₊` has the value `i` and `C₋` has the value `-i`. -/
theorem isFramingConstant_cyclicThree_complex
    [DecidableEq (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 3))))] :
    ∃ (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1), ζ = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∧
      letI := Hopf.FDRep.ribbonBraiding (Hennings.isRibbonElement_cyclic hζ)
      IsFramingConstant ℂ (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
          (Finset.univ.image fun j : Fin 3 =>
            Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter ℂ hζ3 j)) (Real.sqrt 3 : ℂ) 1
          (Complex.I • 𝟙 (𝟙_ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 3)))))) ∧
        IsFramingConstant ℂ (Hopf.FDRep.ribbonTwist (Hennings.isRibbonElement_cyclic hζ)).1
          (Finset.univ.image fun j : Fin 3 =>
            Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter ℂ hζ3 j)) (Real.sqrt 3 : ℂ) (-1)
          ((-Complex.I) • 𝟙 (𝟙_ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 3)))))) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hζ : (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 + (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      nlinarith [h3]
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hζ3 : (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 3 = 1 := by
    linear_combination ((⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) - 1) * hζ
  have hX : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, h3]
    norm_num
  have hX0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hX
    norm_num at hX
  have e1 : (1 + 2 * (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)) / ((Real.sqrt 3 : ℝ) : ℂ) = Complex.I := by
    rw [div_eq_iff hX0]
    apply Complex.ext <;> simp <;> ring
  have e2 : (1 + 2 * (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2) / ((Real.sqrt 3 : ℝ) : ℂ) =
      -Complex.I := by
    rw [← e1, ← neg_div]
    congr 1
    linear_combination 2 * hζ
  obtain ⟨⟨hp, hm⟩, -, -⟩ := isFramingConstant_cyclicThree hζ hζ3 hX
  exact ⟨_, hζ, hζ3, rfl, e1 ▸ hp, e2 ▸ hm⟩

end FramingConstantSanity

end RibbonGraphB
