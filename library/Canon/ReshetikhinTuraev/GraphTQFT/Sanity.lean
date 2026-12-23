/-
Tests for the Reshetikhin–Turaev graph invariant and field theory.
-/
import Canon.DGGPR.DecoratedCobordism.Sanity
import Canon.Lemmas.CGP.Keychain.Halves
import Canon.Lemmas.CGP.Keychain.SurgeryMap
import Canon.Lemmas.CGP.Keychain.Value
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.DGGPR.TorusCylinder
import Canon.Lemmas.FurtherTheory.GraphTheory.CircleTrace
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Dimension
import Canon.Lemmas.FurtherTheory.GraphTheory.Regular
import Canon.Lemmas.FurtherTheory.GraphTheory.Restriction
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.RoundLinkPresentation
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.Examples
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.CGP.SurgeryPresentation.Sanity
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.ReshetikhinTuraev.GraphTQFT
import Canon.ReshetikhinTuraev.UniversalConstruction.Sanity

/-!
# Tests for the graph invariant and the graph field theory

* A graph in the 3-sphere presented by an expression of value `a` has the invariant `a D⁻¹` at
  weight `0` and `(D/Δ)^n a D⁻¹` at weight `n`; the empty graph has `D⁻¹`, the invariant of the
  3-sphere.
* With a surgery link: the unknot with framing `0` gives the invariant `1` of `S² × S¹`, also
  for the semion category.
* The framings count: for vector spaces and `D = -1` a manifold without graph whose fundamental
  group has no map onto `ℤ`, as the 3-sphere, has the invariant `-1` and no other.
* There is no invariant when `D²` is not the dimension or the category is not modular.
* A field theory gives the 3-sphere of weight `n` the number `(D/Δ)^n D⁻¹`, `i D⁻¹` for the semion
  theory and weight `2`; so the zero functor is none.
* Only a modular category has a theory, and `D` is a non-zero square root of its dimension.
* Closed values are multiplicative, and the vector of a disjoint union of fillings is the product
  of their vectors.
* The universal construction in a theory: the kernel is the radical of the pairing, and the
  numbers of closed cobordisms determine the spaces.
* The graph counts: with a closed graph of value `a` the 3-sphere has the number `D⁻¹ a`, thus
  `D⁻¹ dim U` with the unknot coloured by `U` and `D⁻¹ s_{U,V}`, the S-matrix, with the Hopf link.
* Regularity: the numbers are linear in the part of the graph inside a ball, and depend on it only
  through its morphism.
* A theory has a line for the empty surface and gives `S² × S¹` the number `1`.
* The spaces of surfaces without marked points have finite dimension, and the dimension is the
  number of a product with the circle, for connected surfaces its surgery invariant: so for the
  3-torus.
* The space of the sphere is a line, the surgery on the unknot of framing `0` being `S² × S¹`;
  with three marked points of the colours `X`, `Y`, `Z` it has the dimension of `Hom(Z, X ⊗ Y)`.
* The sign of the signature: a knot with framing `±1` on which the colours give `θ^(±1) dim`
  presents the value `D⁻¹` of the 3-sphere in the semion category.
* A theory presents every connected closed manifold by surgery on a link, so that theories exist
  contains the theorem of Lickorish and Wallace.  It is the theorem of Reshetikhin and Turaev,
  proved as `DefectTQFT.RT.exists_isGraphTQFT`, and for the semion category as
  `Checks.exists_isGraphTQFT_semion`.
-/

noncomputable section

namespace RibbonDiagramB

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product of the morphisms `e V` over a row, to the unit. -/
def toOne (e : ∀ V : C, V ⟶ 𝟙_ C) (e' : ∀ V : C, 𝟙_ C ⟶ V) :
    (X : FreeMonoidalCategory (C × Bool)) → (obj X ⟶ 𝟙_ C)
  | .of (V, true) => e V
  | .of (V, false) => (ρ_ Vᘁ).inv ≫ Vᘁ ◁ e' V ≫ ε_ V Vᘁ
  | .unit => 𝟙 _
  | .tensor X Y => (toOne e e' X ⊗ₘ toOne e e' Y) ≫ (λ_ (𝟙_ C)).hom

variable (e : ∀ V : C, V ⟶ 𝟙_ C) (e' : ∀ V : C, 𝟙_ C ⟶ V)

/-- Rebracketings commute with the products. -/
theorem map_comp_toOne {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    (FreeMonoidalCategory.project signedObj).map s ≫ toOne e e' Y = toOne e e' X := by
  have ha : ∀ {A B D : C} (a : A ⟶ 𝟙_ C) (b : B ⟶ 𝟙_ C) (d : D ⟶ 𝟙_ C),
      (α_ A B D).hom ≫ (a ⊗ₘ (b ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom =
        ((a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom ⊗ₘ d) ≫ (λ_ (𝟙_ C)).hom := fun a b d => by
    rw [← Category.comp_id a, ← Category.comp_id d, ← tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, id_tensorHom, tensorHom_id,
      Category.assoc, Category.assoc, ← associator_naturality_assoc, triangle_assoc, unitors_equal]
  have hr : ∀ {A : C} (a : A ⟶ 𝟙_ C), (ρ_ A).hom ≫ a = (a ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom :=
    fun a => by rw [tensorHom_id, unitors_equal, rightUnitor_naturality]
  have hl : ∀ {A : C} (a : A ⟶ 𝟙_ C), (λ_ A).hom ≫ a = (𝟙 (𝟙_ C) ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom :=
    fun a => by rw [id_tensorHom, leftUnitor_naturality]
  have ht : ∀ {A B A' B' : C} {f : A ⟶ A'} {g : B ⟶ B'} {p : A ⊗ B ⟶ A' ⊗ B'} {a : A ⟶ 𝟙_ C}
      {b : B ⟶ 𝟙_ C} {a' : A' ⟶ 𝟙_ C} {b' : B' ⟶ 𝟙_ C}, f ⊗ₘ g = p → f ≫ a' = a → g ≫ b' = b →
        p ≫ (a' ⊗ₘ b') ≫ (λ_ (𝟙_ C)).hom = (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rw [tensorHom_comp_tensorHom_assoc]
  induction s using Quotient.inductionOn with | _ f => ?_
  change FreeMonoidalCategory.projectMapAux signedObj f ≫ toOne e e' Y = toOne e e' X
  induction f with
  | id => exact Category.id_comp _
  | α_hom X Y Z => exact ha _ _ _
  | α_inv X Y Z => exact (Iso.inv_comp_eq _).2 (ha _ _ _).symm
  | l_hom X => exact hl _
  | l_inv X => exact (Iso.inv_comp_eq _).2 (hl _).symm
  | ρ_hom X => exact hr _
  | ρ_inv X => exact (Iso.inv_comp_eq _).2 (hr _).symm
  | comp f g hf hg => exact (Category.assoc _ _ _).trans ((congrArg _ hg).trans hf)
  | whiskerLeft X f hf =>
    exact ht (id_tensorHom _ _) (Category.id_comp _) hf
  | whiskerRight f X hf =>
    exact ht (tensorHom_id _ _) hf (Category.id_comp _)
  | tensor f g hf hg => exact ht rfl hf hg

variable [BraidedCategory C]

/-- An expression without coupons whose colours are isomorphic to the unit by `e` and `e'` goes to
a morphism that commutes with the products of the `e V`. -/
theorem eval_comp_toOne {θ : 𝟭 C ≅ 𝟭 C} (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) (h : couponArrows T = ∅)
    (he : ∀ V ∈ strandColours T, e V ≫ e' V = 𝟙 V ∧ e' V ≫ e V = 𝟙 (𝟙_ C)) :
    eval θ T ≫ toOne e e' Y = toOne e e' X := by
  have hb : ∀ {A B : C} (a : A ⟶ 𝟙_ C) (b : B ⟶ 𝟙_ C),
      (β_ A B).hom ≫ (b ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom = (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom := fun a b => by
    rw [← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor, unitors_equal]
  have ht : ∀ {A : C} (a : A ⟶ 𝟙_ C), θ.hom.app A ≫ a = a := fun a =>
    (θ.hom.naturality a).symm.trans ((congrArg (a ≫ ·) hθ).trans (Category.comp_id a))
  induction T with
  | id X => exact Category.id_comp _
  | comp f g hf hg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    rw [eval_comp, Category.assoc, hg h2 fun V hV => he V (Or.inr hV),
      hf h1 fun V hV => he V (Or.inl hV)]
  | tensor f g hf hg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    change (eval θ f ⊗ₘ eval θ g) ≫ (_ ⊗ₘ _) ≫ _ = (_ ⊗ₘ _) ≫ _
    rw [tensorHom_comp_tensorHom_assoc, hg h2 fun V hV => he V (Or.inr hV),
      hf h1 fun V hV => he V (Or.inl hV)]
  | struct s => exact map_comp_toOne e e' s
  | crossing X Y => exact hb _ _
  | crossingInv X Y => exact (Iso.inv_comp_eq _).2 (hb _ _).symm
  | twist X => exact ht _
  | twistInv X => exact (Iso.inv_comp_eq (θ.app (obj X))).2 (ht _).symm
  | cup V =>
    refine Eq.trans ?_ (he V rfl).2
    change η_ V Vᘁ ≫ (e V ⊗ₘ (ρ_ Vᘁ).inv ≫ Vᘁ ◁ e' V ≫ ε_ V Vᘁ) ≫ (λ_ (𝟙_ C)).hom = e' V ≫ e V
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality, whiskerLeft_comp,
      whiskerLeft_comp, Category.assoc, Category.assoc, whiskerLeft_rightUnitor_inv, Category.assoc,
      rightUnitor_inv_naturality_assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ExactPairing.evaluation_coevaluation_assoc,
      Iso.inv_hom_id_assoc, leftUnitor_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]
  | cap V =>
    change ε_ V Vᘁ ≫ 𝟙 _ = ((ρ_ Vᘁ).inv ≫ Vᘁ ◁ e' V ≫ ε_ V Vᘁ ⊗ₘ e V) ≫ (λ_ (𝟙_ C)).hom
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality, Iso.hom_inv_id_assoc,
      ← whiskerLeft_comp_assoc, (he V rfl).1, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  | coupon X Y f => exact absurd h (singleton_ne_empty _)

/-- **The colour of the unit does not count**: an expression without ends and coupons whose colours
are isomorphic to the unit has the value `1`. -/
theorem eval_eq_id_of_unit_colours [Limits.HasZeroMorphisms C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : couponArrows T = ∅) (hT : ∀ V ∈ strandColours T, Nonempty (V ≅ 𝟙_ C)) :
    eval θ T = 𝟙 (𝟙_ C) := by
  classical
  have h1 := eval_comp_toOne (fun V => if h : Nonempty (V ≅ 𝟙_ C) then h.some.hom else 0)
    (fun V => if h : Nonempty (V ≅ 𝟙_ C) then h.some.inv else 0) hθ T h fun V hV => by
      simp only [dif_pos (hT V hV), Iso.hom_inv_id, Iso.inv_hom_id, and_self]
  exact (Category.comp_id _).symm.trans h1

end RibbonDiagramB

namespace ReshetikhinTuraev.GraphTQFTTest

open CategoryTheory MonoidalCategory BordismB RibbonGraphB TensorCat Metric Set DGGPR
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

universe w v u

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A graph presented by the empty link and an expression of value `a` has the invariant
`D⁻¹ a`. -/
theorem isGraphInvariant_of_emptyTube (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    {T : InManifold C o} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons} (hP : CGP.IsSurgeryPresentation CGP.emptyTube φ Λ κ T)
    (G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : Λ.IsPresentedBy G) (a : k) (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    IsGraphInvariant k θ D T 0 (D⁻¹ * a) := by
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  refine ⟨⟨hθ, hS⟩, hD, inferInstance, 0, _, CGP.emptyTube, φ, Λ, κ, fun _ => a, hP,
    fun col => ⟨Λ, G, ⟨rfl, ?_⟩, hG, ha⟩, ?_⟩
  · ext ⟨p, t, f, X⟩
    refine ⟨fun h => ⟨X, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩
    rintro ⟨Y, h, ⟨-, h'⟩ | ⟨i, -⟩⟩
    · subst h'
      exact h
    · exact i.elim0
  · simp only [anomalyFactor, zpow_zero, surgeryFactor, Matrix.signature_of_isEmpty,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Finset.univ_unique, Finset.sum_singleton]
    simp

/-- The empty graph of the 3-sphere has the invariant `D⁻¹`, that of the 3-sphere, in both
models of the 3-sphere. -/
theorem isGraphInvariant_sphere_empty (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    IsGraphInvariant k θ D (sphereGraph (Diagram.void rfl rfl :
        Diagram (Boundary.empty : Boundary C) Boundary.empty)) 0 D⁻¹ ∧
      IsGraphInvariant k θ D (CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
        Diagram (Boundary.empty : Boundary C) Boundary.empty)) 0 D⁻¹ ∧
      IsInvariant k θ D (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) D⁻¹ := by
  have hv : (Diagram.void rfl rfl : Diagram (Boundary.empty : Boundary C) Boundary.empty
      ).IsPresentedBy (RibbonDiagramB.id FreeMonoidalCategory.unit) := by
    refine ⟨Diagram.void rfl rfl, ?_, Diagram.IsDeformableTo.refl _⟩
    refine (Diagram.void_figure _ _).trans ?_
    change (∅, ∅) = (Boundary.empty : Boundary C).cylinder
    simp [Boundary.cylinder, Boundary.empty_pts]
  have h1 : RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit) =
      (1 : k) • 𝟙 (𝟙_ C) := by
    rw [RibbonDiagramB.eval_id, one_smul]
    rfl
  refine ⟨?_, ?_, isInvariant_sphere_inv k θ D hθ hS hD⟩
  · simpa using isGraphInvariant_of_emptyTube hθ hS hD
      (CGP.isSurgeryPresentation_sphereGraph _ (fun i => i.elim0)) _ hv 1 h1
  · simpa using isGraphInvariant_of_emptyTube hθ hS hD
      (CGP.isSurgeryPresentation_halfSpaceSphereGraph _ (fun i => i.elim0)) _ hv 1 h1

/-- A value with a surgery link: the round circle framed by its vertical push-offs presents the
empty graph of `S² × S¹`, whose invariant is `1`: with `σ = 0` and one component, `D⁻²` times the
sum of the squares of the dimensions. -/
theorem exists_isGraphInvariant_roundLink (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (T : InManifold C o),
      T.support = ∅ ∧ IsGraphInvariant k θ D T 0 1 := by
  obtain ⟨M, _, _, _, o, φ, T, hT, hP⟩ := CGP.exists_isSurgeryPresentation_roundLinkTube (𝟙_ C)
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  let d : TensorCat.SimpleClass C → k := fun a => ribbonScalarDim k θ a.out
  have hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f = endScalar k f • 𝟙 (𝟙_ C) := fun f => by
    have hb := hθ.1.1.unit_end
    have h : ∃! a : k, a • 𝟙 (𝟙_ C) = f := by
      obtain ⟨a, ha⟩ := hb.2 f
      rw [Algebra.algebraMap_eq_smul_one] at ha
      exact ⟨a, ha, fun b hb' => hb.1 (by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact hb'.trans ha.symm)⟩
    rw [endScalar, dif_pos h]
    exact h.choose_spec.1.symm
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, hT, ⟨hθ, hS⟩, hD, inferInstance,
    1, CGP.roundLink, CGP.roundLinkTube, φ, Diagram.roundAnnulus (𝟙_ C) true, fun _ => (0 : Fin 1),
    fun col => d (col 0), hP, fun col => ?_, ?_⟩
  · obtain ⟨D', hD', hiso⟩ :=
      RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus ((col 0).out)
    refine ⟨Diagram.roundAnnulus (col 0).out true, _, ?_,
      ⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩, ?_⟩
    · have e : (fun j => (col j).out) = fun _ : Fin 1 => (col 0).out :=
        funext fun j => by rw [Subsingleton.elim j 0]
      rw [e]
      exact Diagram.isRecolouring_roundAnnulus _ _ true _
    · refine Eq.trans ?_ (hunit (ribbonDim θ (col 0).out))
      rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
      rfl
  · have hB : (CGP.roundLink.linkingMatrix fun j =>
        (CGP.roundLinkTube.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal fun _ => (0 : ℝ) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Knot.Link.linkingMatrix, CGP.sphereLinkingNumber_corePair_roundLinkTube]
    have hsum : ∑ col : Fin 1 → TensorCat.SimpleClass C, (∏ j, d (col j)) * d (col 0) = D ^ 2 := by
      rw [hD, premodularDim, if_pos hθ.1, premodularDimAux, finsum_eq_sum_of_fintype]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (TensorCat.SimpleClass C)) _ _ fun col => by
        simp [d, sq]
    rw [anomalyFactor, zpow_zero, one_mul, hsum, hB, surgeryFactor, Matrix.signature,
      Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
    simp
    field_simp

/-- Non-example: no invariant when `D²` is not the dimension. -/
theorem not_isGraphInvariant_of_sq_ne (T : InManifold C o) (n : ℤ) (z : k)
    (hD : D ^ 2 ≠ premodularDim k θ) : ¬ IsGraphInvariant k θ D T n z :=
  fun h => hD h.2.1

/-- The weight: weight `n` multiplies every invariant by `(D/Δ)^n`. -/
theorem isGraphInvariant_weight {T : InManifold C o} {z : k}
    (hz : IsGraphInvariant k θ D T 0 z) (n : ℤ) :
    IsGraphInvariant k θ D T n ((D / gaussSum k θ (-1)) ^ n * z) :=
  SkeinStructure.IsGraphInvariant.iff_weightless.2 ⟨z, hz, rfl⟩

end Invariant

/-- Non-example: with vector spaces and `D² ≠ 1` the empty graph of the 3-sphere has no
invariant. -/
theorem not_isGraphInvariant_vec (D : ℂ) (hD : D ^ 2 ≠ 1) (z : ℂ) :
    ¬ IsGraphInvariant ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) D
        (sphereGraph (Diagram.void rfl rfl :
          Diagram (Boundary.empty : Boundary (FGModuleCat.{0} ℂ)) Boundary.empty)) 0 z :=
  not_isGraphInvariant_of_sq_ne _ 0 z (by rwa [premodularDim_fgModuleCat_refl])

/-- **The framings count**: for vector spaces and `D = -1` a manifold without graph whose
fundamental group has no map onto `ℤ` has the invariant `-1` and no other.  In a surgery
presentation the linking matrix, with the framings on the diagonal, is then invertible, and its
signature has the parity of the number of components. -/
theorem eq_neg_one_of_isGraphInvariant_vec {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (x : M)
    (hM : ∀ ψ : FundamentalGroup M x →* Multiplicative ℤ, ψ = 1) {z : ℂ}
    (hz : IsGraphInvariant ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) (-1)
      (InManifold.void o : InManifold (FGModuleCat.{0} ℂ) o) 0 z) : z = -1 := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ :=
    SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  have hdet : (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).det ≠ 0 :=
    fun h0 => by
      obtain ⟨ψ, hψ⟩ := (hP.1.det_linkingMatrix_eq_zero_iff x).1 h0
      exact hψ (hM ψ)
  have hσ := Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero
    (L.linkingMatrix_isSymm _) hdet
  rw [Fintype.card_fin] at hσ
  have := fgModuleCatSimpleClassUnique ℂ
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hP.2.2.2
  have h1' := image_eq_empty.1 h1.symm
  have h2' : Λ.figure.2 = ∅ := eq_empty_iff_forall_notMem.2 fun w hw =>
    h2.symm.le (show (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ _ from ⟨w, hw, rfl, IsSameCoupon.refl _⟩)
  have hF1 : ∀ col, F col = 1 := fun col => by
    obtain ⟨Λ', G, ⟨hc, hr⟩, ⟨D, hD, hdef⟩, hG⟩ := hF col
    have hcoupon : RibbonDiagramB.couponArrows G = ∅ := by
      rw [← RibbonDiagramB.arrows_figure, ← hD, Figure.arrows, hdef.couponColours_eq, hc, h2',
        image_empty]
    have hcol : ∀ V ∈ RibbonDiagramB.strandColours G, Nonempty (V ≅ 𝟙_ (FGModuleCat.{0} ℂ)) := by
      intro V hV
      have h := RibbonDiagramB.strandColours_subset_colours_figure G hV
      rw [← hD, hdef.colours_eq] at h
      obtain ⟨y, hy, rfl⟩ := h
      rw [hr] at hy
      obtain ⟨X, hX, ⟨hy1, -⟩ | ⟨i, s, -, -, hy2⟩⟩ := hy
      · refine absurd h1' (Nonempty.ne_empty ⟨_, hX, fun i s hs => hy1 i (Int.fract s)
          ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (hs.trans ?_)⟩)
        have h := (Λ.annular_periodic _ (hP.2.2.1 i).1).1.sub_int_mul_eq ⌊s⌋ (x := s)
        rw [mul_one] at h
        exact h.symm
      · exact hy2 ▸ fgModuleCat_simple_iso (col i).out
    have h := RibbonDiagramB.eval_eq_id_of_unit_colours (θ := Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) rfl
      G hcoupon hcol
    exact smul_left_injective ℂ (fgModuleCat_id_tensorUnit_ne_zero ℂ)
      ((hG.symm.trans h).trans (one_smul ℂ _).symm)
  rw [Fintype.sum_eq_single (fun _ => default) fun col _ => absurd (Subsingleton.elim col _) ‹_›,
    hF1, mul_one, Finset.prod_eq_one fun j _ => by
      rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl,
        fgModuleCat_finrank_simpleClass_out, Nat.cast_one], mul_one, surgeryFactor,
    fgModuleCat_gaussSum_refl, one_zpow, one_mul]
  refine Odd.neg_one_zpow ⟨-((L.linkingMatrix fun i =>
    (Tb.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).posInertia - 1, ?_⟩
  rw [Matrix.signature]
  linear_combination (Nat.cast_add _ _).symm.trans (congrArg (Nat.cast : ℕ → ℤ) hσ)

/-- For vector spaces and `D = -1` the 3-sphere has the invariant `-1` and no other. -/
theorem isGraphInvariant_vec_neg_one_iff (z : ℂ) :
    IsGraphInvariant ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) (-1)
        (sphereGraph (Diagram.void rfl rfl :
          Diagram (Boundary.empty : Boundary (FGModuleCat.{0} ℂ)) Boundary.empty)) 0 z ↔
      z = -1 := by
  constructor
  · intro hz
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have h0 : (sphereGraph (Diagram.void rfl rfl : Diagram (Boundary.empty :
        Boundary (FGModuleCat.{0} ℂ)) Boundary.empty)).support = ∅ :=
      (sphereGraph_support _).trans
        ((congrArg _ (Diagram.void_support rfl rfl)).trans (image_empty _))
    rw [InManifold.eq_of_support_eq_empty h0 (InManifold.void_support _)] at hz
    exact eq_neg_one_of_isGraphInvariant_vec (Classical.arbitrary _)
      (fun ψ => MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, map_one]) hz
  · rintro rfl
    have h := (isGraphInvariant_sphere_empty (k := ℂ) (D := -1) (isModular_fgModuleCat_refl ℂ)
      (fun X hX => (fgModuleCat_bijective_algebraMap_end_iff X).2
        ((fgModuleCat_simple_iff_finrank_eq_one X).1 hX))
      (by rw [premodularDim_fgModuleCat_refl]; norm_num)).1
    rwa [inv_neg_one] at h

/-- The category of super vector spaces, with the fermion's braiding. -/
abbrev Fermion := VecG ℂ (toCocycle VecG.fermion)

/-- Non-example: a category that is not modular gives no invariant. -/
theorem not_isGraphInvariant_fermion (D z : ℂ) :
    ¬ IsGraphInvariant ℂ (VecG.twist VecG.fermion) D
        (sphereGraph (Diagram.void rfl rfl :
          Diagram (Boundary.empty : Boundary Fermion) Boundary.empty)) 0 z :=
  fun h => VecG.not_isModular_fermion h.1.1

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The 3-sphere of weight `n` with the empty graph. -/
def voidSphere (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
  ⟨DecoratedCobordismTest.sphereThree, DecoratedCobordismTest.void rfl rfl _, n⟩

/-- The value of a field theory on the 3-sphere of weight `n` is `(D/Δ)^n D⁻¹`. -/
theorem map_voidSphere {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hZ : IsGraphTQFT k θ D obj map μ u) (n : ℤ) :
    u.hom ≫ map (voidSphere C n) ≫ u.inv =
      ((D / gaussSum k θ (-1)) ^ n * D⁻¹) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have hconn : ConnectedSpace (voidSphere C n).toBordismB.carrier :=
    DecoratedCobordismTest.connectedSpace_sphereThree
  obtain ⟨T, hT, -, hval⟩ :=
    SkeinStructure.IsGraphTQFT.closed_weightless hZ (voidSphere C n) hconn
  have hfig : (CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty)).figure = (∅, ∅) := by
    rw [CGP.halfSpaceSphereGraph, InManifold.Drawing.figure_graph]
    have h : (CGP.halfSpaceSphereDrawing (Diagram.void rfl rfl :
        Diagram (Boundary.empty : Boundary C) Boundary.empty)).diagram.figure = (∅, ∅) :=
      Diagram.void_figure rfl rfl
    rw [h]
    exact Prod.ext (image_empty _) (eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
  have hTe : T = CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty) :=
    InManifold.ext_figure ((Eq.trans hT (DecoratedCobordismTest.figure_void rfl rfl _)).trans
      hfig.symm)
  rw [← anomalyFactor]
  exact hval _ (hTe ▸ (isGraphInvariant_sphere_empty hθ hS hD).2.1)

/-- The space of the empty surface is a line. -/
theorem finrank_obj_empty {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (_ : IsGraphTQFT k θ D obj map μ u) : Module.finrank k (obj DecoratedSurface.empty) = 1 :=
  u.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)

/-- Closed values are multiplicative: the number of a composite of closed cobordisms is the
product of their numbers. -/
theorem map_gluing {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT k θ D obj map μ u)
    {M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (h : M.IsGluing N X) {a b : k}
    (ha : u.hom ≫ map M ≫ u.inv = a • 𝟙 (𝟙_ (ModuleCat.{v} k)))
    (hb : u.hom ≫ map N ≫ u.inv = b • 𝟙 (𝟙_ (ModuleCat.{v} k))) :
    u.hom ≫ map X ≫ u.inv = (b * a) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have e : u.hom ≫ map X ≫ u.inv = (u.hom ≫ map M ≫ u.inv) ≫ (u.hom ≫ map N ≫ u.inv) := by
    have e₁ : map X = map M ≫ map N := hZ.1.map_comp M N X h
    rw [e₁]
    simp
  rw [e, ha, hb]
  simp [smul_smul]

/-- The universal construction in a theory: a combination of fillings vanishes exactly when its
composites with all cofillings have numbers that sum to zero. -/
theorem combination_eq_zero_iff {θ : 𝟭 C ≅ 𝟭 C} {D : k}
    {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT k θ D obj map μ u) (S : DecoratedSurface C)
    (c : DecoratedCobordism DecoratedSurface.empty S →₀ k) :
    (c.sum fun H a => a • (u.hom ≫ map H).hom (1 : k)) = 0 ↔
      ∀ (N : DecoratedCobordism S DecoratedSurface.empty)
        (X : DecoratedCobordism DecoratedSurface.empty S →
          DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty),
        (∀ H, DecoratedCobordism.IsGluing H N (X H)) →
          (c.sum fun H a => a * u.inv.hom ((u.hom ≫ map (X H)).hom (1 : k))) = 0 := by
  simpa [cobordismVector, Finsupp.linearCombination_apply] using hZ.2.1.vector_eq_zero_iff S c

/-- Only zero is killed by all cobordisms into the empty surface. -/
theorem eq_zero_of_forall {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT k θ D obj map μ u) (S : DecoratedSurface C) (x : obj S)
    (hx : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) : x = 0 :=
  UniversalConstructionTest.eq_zero_of_forall hZ.2.1 S x hx

/-- Uniqueness: two theories with the same numbers of closed cobordisms have isomorphic spaces,
vectors of fillings going to vectors of fillings. -/
theorem exists_iso_of_closed_eq {θ : 𝟭 C ≅ 𝟭 C} {D : k}
    {obj obj' : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {μ' : ∀ S T : DecoratedSurface C, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    {u' : 𝟙_ (ModuleCat.{v} k) ≅ obj' DecoratedSurface.empty}
    (hZ : IsGraphTQFT k θ D obj map μ u) (hZ' : IsGraphTQFT k θ D obj' map' μ' u')
    (h : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, u.hom ≫ map X ≫ u.inv = u'.hom ≫ map' X ≫ u'.inv)
    (S : DecoratedSurface C) :
    ∃ e : obj S ≅ obj' S, ∀ H : DecoratedCobordism DecoratedSurface.empty S,
      u.hom ≫ map H ≫ e.hom = u'.hom ≫ map' H := by
  have hX (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) : u.inv.hom ((u.hom ≫ map X).hom (1 : k)) =
      u'.inv.hom ((u'.hom ≫ map' X).hom (1 : k)) :=
    congrArg (fun f => f.hom (1 : k)) (h X)
  have h' := hZ'.2.1
  rw [← funext hX] at h'
  obtain ⟨e, he⟩ := UniversalConstructionTest.exists_linearEquiv hZ.2.1 h' S
  exact ⟨e.toModuleIso, fun H => ModuleCat.hom_ext (LinearMap.ext_ring (he H))⟩

end Theory

section Values

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- Only a modular category has a theory, and `D` is a non-zero square root of its dimension. -/
theorem isModular_of_isGraphTQFT (hZ : IsGraphTQFT k θ D obj map μ u) :
    (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧ D ^ 2 = premodularDim k θ ∧
      D ≠ 0 := by
  obtain ⟨_, -, ⟨_, hz⟩, -⟩ :=
    hZ.2.2 (voidSphere C 0) DecoratedCobordismTest.connectedSpace_sphereThree
  refine ⟨hz.1, hz.2.1, fun h => ?_⟩
  refine ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hz.1.1.1
    hz.1.2).1 hz.1.1).1 (hz.2.1.symm.trans ?_)
  rw [h, zero_pow two_ne_zero]

/-- **A theory presents every connected closed manifold by surgery** on a framed link of the
3-sphere: its existence contains the theorem of Lickorish and Wallace. -/
theorem exists_isSurgeryMap (hZ : IsGraphTQFT k θ D obj map μ u)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [hX : ConnectedSpace X.toBordismB.carrier] :
    ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.toBordismB.carrier),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 X.toBordismB.orientation φ := by
  obtain ⟨_, -, ⟨_, -, -, _, m, L, Tb, φ, _, _, _, hP, -⟩, -⟩ := hZ.2.2 X hX
  exact ⟨m, L, Tb, φ, hP.1⟩

/-- The filling `Y` of `S ⊔ S'` is the disjoint union of the fillings `H` and `H'`: this union
starts at `∅ ⊔ ∅` and is `Y` after the mapping cylinder of `∅ ⊔ ∅ ≅ ∅`. -/
def IsUnionFilling {S S' : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
    (H' : DecoratedCobordism DecoratedSurface.empty S')
    (Y : DecoratedCobordism DecoratedSurface.empty (S.sum S')) : Prop :=
  ∃ (X : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum S'))
    (L : DecoratedCobordism ((DecoratedSurface.empty : DecoratedSurface C).sum
      DecoratedSurface.empty) DecoratedSurface.empty),
    H.IsDisjointUnion H' X ∧ L.IsGluing Y X ∧
      L.IsMappingCylinder (ClosedOrientedManifold.emptySum DecoratedSurface.empty.surface)

open scoped TensorProduct in
/-- **Disjoint unions give tensor products**: `μ` takes the product of the vectors of two fillings
to the vector of their disjoint union. -/
theorem μ_vector_tmul_vector (hZ : IsGraphTQFT k θ D obj map μ u) {S S' : DecoratedSurface C}
    {H : DecoratedCobordism DecoratedSurface.empty S}
    {H' : DecoratedCobordism DecoratedSurface.empty S'}
    {Y : DecoratedCobordism DecoratedSurface.empty (S.sum S')} (h : IsUnionFilling H H' Y) :
    (μ S S').hom.hom ((u.hom ≫ map H).hom (1 : k) ⊗ₜ[k] (u.hom ≫ map H').hom (1 : k)) =
      (u.hom ≫ map Y).hom (1 : k) := by
  obtain ⟨X, L, hX, hY, hL⟩ := h
  have h1 := congrArg (fun f => f.hom (u.hom.hom (1 : k) ⊗ₜ[k] u.hom.hom (1 : k)))
    ((hZ.1.μ_natural H H' X hX).trans (congrArg ((μ _ _).hom ≫ ·) (hZ.1.map_comp L Y X hY)))
  have h2 := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] u.hom.hom (1 : k)))
    (hZ.1.left_unitality DecoratedSurface.empty L hL)
  refine Eq.trans h1 (congrArg (map Y).hom (h2.symm.trans ?_))
  exact one_smul k _

/-- The closed cobordism `X` is a 3-sphere with the graph drawn by `Λ`. -/
def IsSphereGraph
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) : Prop :=
  ∃ (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
    (hψ : (Manifold.sphereOrientation 3).Preserves X.toBordismB.orientation ψ),
    X.HasClosedGraph ((sphereGraph Λ).mapDiffeomorph ψ hψ)

omit [Preadditive C] [BraidedCategory C] in
/-- Every graph drawn in the plane is that of a 3-sphere, of any weight. -/
theorem exists_isSphereGraph (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (n : ℤ) :
    ∃ X, IsSphereGraph X Λ ∧ X.weight = n := by
  let M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let W : BordismB (DecoratedSurface.empty (C := C)).surface
      (DecoratedSurface.empty (C := C)).surface :=
    BordismB.ofClosed (Manifold.OverHalfSpace (2 + 1) M)
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation 3))
  let ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier := Manifold.OverHalfSpace.diffeomorph (2 + 1) M ∞
  have hψ : (Manifold.sphereOrientation 3).Preserves W.orientation ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨g, hg⟩ := DecoratedCobordismTest.exists_hasClosedGraph
    (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
    ((sphereGraph Λ).mapDiffeomorph ψ hψ) n
  exact ⟨⟨W, g, n⟩, ⟨ψ, hψ, hg⟩, rfl⟩

/-- **The graph counts**: a 3-sphere of weight `n` with a graph of value `a` has the number
`(D/Δ)^n D⁻¹ a`. -/
theorem map_sphereGraph (hZ : IsGraphTQFT k θ D obj map μ u)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hX : IsSphereGraph X Λ)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    u.hom ≫ map X ≫ u.inv =
      ((D / gaussSum k θ (-1)) ^ X.weight * (D⁻¹ * a)) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨⟨hθ, hS⟩, hD, -⟩ := isModular_of_isGraphTQFT hZ
  obtain ⟨ψ, hψ, hX⟩ := hX
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hc : ConnectedSpace X.toBordismB.carrier := connectedSpace_iff_univ.2 (by
    rw [← ψ.surjective.range_eq]
    exact isConnected_range ψ.continuous)
  obtain ⟨T, hT, -, hval⟩ := hZ.2.2 X hc
  obtain rfl : T = (sphereGraph Λ).mapDiffeomorph ψ hψ := InManifold.ext_figure (hT.trans hX.symm)
  obtain ⟨hθ', hD', i, m, L, Tb, φ, Λ', κ, F, hP', hF, hv⟩ :=
    isGraphInvariant_weight (isGraphInvariant_of_emptyTube hθ hS hD
      (CGP.isSurgeryPresentation_sphereGraph Λ fun i => i.elim0) G hG a ha) X.weight
  exact hval _ ⟨hθ', hD', i, m, L, Tb, _, Λ', κ, F, hP'.comp_diffeomorph ψ hψ, hF, hv⟩

/-- The 3-sphere with the unknot coloured by `U` has the number `D⁻¹ dim U`. -/
theorem map_unknot (hZ : IsGraphTQFT k θ D obj map μ u) (U : C)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : IsSphereGraph X (Diagram.roundAnnulus U true)) (hn : X.weight = 0) :
    u.hom ≫ map X ≫ u.inv = (D⁻¹ * ribbonScalarDim k θ U) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have hθ := (isModular_of_isGraphTQFT hZ).1.1
  obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus U
  refine (map_sphereGraph hZ hX
    ⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩
    (Eq.trans ?_ (endScalar_smul_id_eq hθ.1.1.unit_end (ribbonDim θ U)).symm)).trans ?_
  · rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  · rw [hn, zpow_zero, one_mul]
    rfl

/-- The Hopf link coloured by `U` and `V`, the closure of the double crossing. -/
def hopfLink (U V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  RibbonDiagramB.closure ((RibbonDiagramB.crossing (.of (U, true)) (.of (V, true))).comp
    (RibbonDiagramB.crossing (.of (V, true)) (.of (U, true))))

/-- **The S-matrix**: the 3-sphere with the Hopf link coloured by `U` and `V` has the number
`D⁻¹ s_{U,V}`. -/
theorem map_hopfLink (hZ : IsGraphTQFT k θ D obj map μ u) (U V : C)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hX : IsSphereGraph X Λ)
    (hn : X.weight = 0) (hΛ : Λ.figure = (hopfLink U V).figure) :
    u.hom ≫ map X ≫ u.inv =
      (D⁻¹ * endScalar k (sPairing θ U V)) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have hθ := (isModular_of_isGraphTQFT hZ).1.1
  refine (map_sphereGraph hZ hX ⟨Λ, hΛ, Diagram.IsDeformableTo.refl _⟩
    (Eq.trans ?_ (endScalar_smul_id_eq hθ.1.1.unit_end (sPairing θ U V)).symm)).trans ?_
  · rw [hopfLink, RibbonDiagramB.eval_closure_row hθ.1.2, RibbonDiagramB.eval_comp,
      RibbonDiagramB.eval_crossing, RibbonDiagramB.eval_crossing]
    rfl
  · rw [hn, zpow_zero, one_mul]

/-- The closed cobordisms `X i` are one connected manifold, got by surgery on one framed link, with
graphs that agree outside a cube off this link and show in it the drawings of the graphs `P i`. -/
def DifferInCube {n : ℕ}
    (X : Fin n → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty)
    {A B : FreeMonoidalCategory (C × Bool)} (P : Fin n → RibbonDiagramB C A B) : Prop :=
  ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface
      (DecoratedSurface.empty (C := C)).surface)
    (g : Fin n → CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) W) (l : ℤ)
    (T : Fin n → InManifold C W.orientation) (m : ℕ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W.carrier)
    (Λ : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : ∀ i, Fin m → Fin (Λ i).graph.ribbons)
    (Q : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ),
    ConnectedSpace W.carrier ∧ X = (fun i => ⟨W, g i, l⟩) ∧
    (∀ i, DecoratedCobordism.HasClosedGraph ⟨W, g i, l⟩ (T i)) ∧
    (∀ i, CGP.IsSurgeryPresentation Tb φ (Λ i) (κ i) (T i)) ∧
    (∀ i, (Q i).figure = (P i).figure) ∧
    SurfaceDiagram.IsCubePicture ε (fun i => (Q i).figure) (fun i => (Λ i).toSurface) ∧
    ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, surfacePt ((Λ i).strand (κ i j) s) ∉ ε '' Icc 0 1

/-- **Regularity**: the number is linear in the part of the graph in a cube, and depends on it only
through its morphism: numbers of graphs that differ in a cube satisfy every linear relation of the
morphisms there. -/
theorem sum_smul_map_eq_zero (hZ : IsGraphTQFT k θ D obj map μ u) {n : ℕ}
    {X : Fin n → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {A B : FreeMonoidalCategory (C × Bool)} {P : Fin n → RibbonDiagramB C A B}
    (hX : DifferInCube X P) (a : Fin n → k) (ha : ∑ i, a i • RibbonDiagramB.eval θ (P i) = 0) :
    ∑ i, a i • (u.hom ≫ map (X i) ≫ u.inv) = 0 := by
  obtain ⟨⟨hθ, hS⟩, hD, -⟩ := isModular_of_isGraphTQFT hZ
  obtain ⟨W, g, l, T, m, L, Tb, φ, Λ, κ, Q, ε, hc, rfl, hT, hP, hQ, hcube, hoff⟩ := hX
  obtain ⟨z, hz, hrel⟩ := FurtherTheory.GraphTheory.exists_isGraphInvariant_of_isCubePicture hθ hS
    hD hP hQ hcube hoff l
  have hval : ∀ i, u.hom ≫ map ⟨W, g i, l⟩ ≫ u.inv = z i • 𝟙 (𝟙_ (ModuleCat.{v} k)) := fun i => by
    obtain ⟨T', hT', -, h⟩ := hZ.2.2 ⟨W, g i, l⟩ hc
    obtain rfl : T' = T i := InManifold.ext_figure (hT'.trans (hT i).symm)
    exact h _ (hz i)
  simp only [hval, smul_smul, ← Finset.sum_smul, hrel a ha, zero_smul]

end Values

/-- The semion category. -/
abbrev Semion := VecG ℂ (toCocycle VecG.semion)

/-- The simple objects of the semion category have only scalar endomorphisms. -/
theorem isSimpleObject_semion (X : Semion) (hX : Simple X) : IsSimpleObject ℂ X := by
  have := VecG.isModular_semion.1.1
  exact (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX

/-- The semion category gives `S² × S¹` the invariant `1`. -/
theorem exists_isGraphInvariant_roundLink_semion {D : ℂ} (hD : D ^ 2 = 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (T : InManifold Semion o),
      T.support = ∅ ∧ IsGraphInvariant ℂ (VecG.twist VecG.semion) D T 0 1 := by
  have hdim : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.premodularDim_twist]
    simp
  exact exists_isGraphInvariant_roundLink VecG.isModular_semion isSimpleObject_semion
    (hD.trans hdim.symm) (by rintro rfl; norm_num at hD)

/-- The weight: at weight `2` the empty graph of the 3-sphere has the invariant `i D⁻¹` in the
semion category. -/
theorem isGraphInvariant_sphere_weightTwo_semion {D : ℂ} (hD : D ^ 2 = 2) :
    IsGraphInvariant ℂ (VecG.twist VecG.semion) D (CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary Semion) Boundary.empty)) 2 (Complex.I * D⁻¹) := by
  have hdim : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.premodularDim_twist]
    simp
  have hg : gaussSum ℂ (VecG.twist VecG.semion) (-1) = 1 - Complex.I := by
    rw [VecG.gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, VecG.genTwo} by decide, Finset.sum_pair VecG.one_ne_genTwo]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit, sub_eq_add_neg]
  have hsq : ((1 : ℂ) - Complex.I) ^ 2 = -2 * Complex.I := by
    linear_combination Complex.I_sq
  have e : (D / gaussSum ℂ (VecG.twist VecG.semion) (-1)) ^ (2 : ℤ) = Complex.I := by
    rw [hg, div_zpow, zpow_two, zpow_two, ← sq, ← sq, hD, hsq]
    field_simp
    simp [Complex.I_sq]
  have h := isGraphInvariant_weight (isGraphInvariant_sphere_empty VecG.isModular_semion
    isSimpleObject_semion (hD.trans hdim.symm)).2.1 2
  rwa [e] at h

/-- The anomaly: weight `2` multiplies by `i` and weight `-1` by `Δ / D` in the semion theory. -/
theorem anomalyFactor_semion {D : ℂ} (hD : D ^ 2 = 2) :
    anomalyFactor ℂ (VecG.twist VecG.semion) D 2 = Complex.I ∧
      anomalyFactor ℂ (VecG.twist VecG.semion) D (-1) = (1 - Complex.I) / D := by
  have hg : gaussSum ℂ (VecG.twist VecG.semion) (-1) = 1 - Complex.I := by
    rw [VecG.gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, VecG.genTwo} by decide, Finset.sum_pair VecG.one_ne_genTwo]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit, sub_eq_add_neg]
  have hsq : ((1 : ℂ) - Complex.I) ^ 2 = -2 * Complex.I := by
    linear_combination Complex.I_sq
  constructor
  · rw [anomalyFactor, hg, div_zpow, zpow_two, zpow_two, ← sq, ← sq, hD, hsq]
    field_simp
    simp [Complex.I_sq]
  · rw [anomalyFactor, hg, zpow_neg_one, inv_div]

/-- A value: the semion theory gives the 3-sphere of weight `2` the number `i D⁻¹`. -/
theorem map_voidSphere_semion {D : ℂ} (hD : D ^ 2 = 2)
    {obj : DecoratedSurface Semion → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface Semion}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface Semion, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT ℂ (VecG.twist VecG.semion) D obj map μ u) :
    u.hom ≫ map (voidSphere Semion 2) ≫ u.inv = (Complex.I * D⁻¹) • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  have hdim : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.premodularDim_twist]
    simp
  rw [map_voidSphere VecG.isModular_semion isSimpleObject_semion
    (hD.trans hdim.symm) hZ 2]
  have hg : gaussSum ℂ (VecG.twist VecG.semion) (-1) = 1 - Complex.I := by
    rw [VecG.gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, VecG.genTwo} by decide, Finset.sum_pair VecG.one_ne_genTwo]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit, sub_eq_add_neg]
  have hsq : ((1 : ℂ) - Complex.I) ^ 2 = -2 * Complex.I := by
    linear_combination Complex.I_sq
  rw [hg, div_zpow, zpow_two, zpow_two, ← sq, ← sq, hD, hsq]
  congr 2
  field_simp
  simp [Complex.I_sq]

/-- A value: two linked semions give the 3-sphere the number `-D⁻¹`. -/
theorem map_hopfLink_semion {D : ℂ} {obj : DecoratedSurface Semion → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface Semion}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface Semion, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT ℂ (VecG.twist VecG.semion) D obj map μ u) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface Semion)
        DecoratedSurface.empty) (Λ : Diagram (Boundary.empty : Boundary Semion) Boundary.empty),
      Λ.figure = (hopfLink (VecG.semionClass VecG.genTwo).out
        (VecG.semionClass VecG.genTwo).out).figure ∧ IsSphereGraph X Λ ∧ X.weight = 0 ∧
      u.hom ≫ map X ≫ u.inv = (-D⁻¹) • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn (hopfLink (VecG.semionClass VecG.genTwo).out
    (VecG.semionClass VecG.genTwo).out)
  obtain ⟨X, hX, hn⟩ := exists_isSphereGraph Λ 0
  refine ⟨X, Λ, hΛ, hX, hn, (map_hopfLink hZ _ _ hX hn hΛ).trans ?_⟩
  rw [VecG.semionClass, VecG.endScalar_sPairing_twist_out, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
  simp [VecG.imagUnit]

/-- Non-example: all spaces the line and all maps zero is no field theory, the 3-sphere having a
non-zero number. -/
theorem not_isGraphTQFT_zero {D : ℂ} (hD : D ^ 2 = 2) :
    ¬ IsGraphTQFT ℂ (VecG.twist VecG.semion) D
      (fun _ : DecoratedSurface Semion => 𝟙_ (ModuleCat.{0} ℂ))
      (fun {_ _} _ => 0) (fun _ _ => λ_ _) (Iso.refl _) := by
  intro hZ
  have h := map_voidSphere_semion hD hZ
  rw [Limits.zero_comp, Limits.comp_zero] at h
  have hD0 : D ≠ 0 := by
    rintro rfl
    norm_num at hD
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) h
  simp at h1
  exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hD0) h1.symm

/-- Non-example: the theory of the cobordisms without points is a functor and a universal
construction, but gives the 3-sphere the number `0`. -/
theorem not_isGraphTQFT_emptyTheory {D : ℂ} (hD : D ^ 2 = 2) :
    ¬ IsGraphTQFT ℂ (VecG.twist VecG.semion) D (EmptyTheory.obj (C := Semion)) EmptyTheory.map
      EmptyTheory.mul EmptyTheory.unit := by
  intro hZ
  have h := map_voidSphere_semion hD hZ
  have : Nonempty (voidSphere Semion 2).toBordismB.carrier :=
    DecoratedCobordismTest.connectedSpace_sphereThree.toNonempty
  rw [EmptyTheory.map_eq_zero, Limits.zero_comp, Limits.comp_zero] at h
  have hD0 : D ≠ 0 := by
    rintro rfl
    norm_num at hD
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) h
  simp at h1
  exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hD0) h1.symm

/-- Non-example: a category that is not modular has no field theory, whatever the data, as its
3-sphere would have an invariant. -/
theorem not_isGraphTQFT_fermion {D : ℂ} {obj : DecoratedSurface Fermion → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface Fermion}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface Fermion, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty} :
    ¬ IsGraphTQFT ℂ (VecG.twist VecG.fermion) D obj map μ u := by
  intro hZ
  obtain ⟨_, -, ⟨_, hz⟩, -⟩ :=
    hZ.2.2 (voidSphere Fermion 0) DecoratedCobordismTest.connectedSpace_sphereThree
  exact VecG.not_isModular_fermion hz.1.1

/-- The normalisation: with a kink of framing `±1` the factor takes the Gauss sum to `D⁻¹`, the
number of the 3-sphere, here in the semion category. -/
theorem surgeryFactor_kink_semion {D : ℂ} (hD : D ^ 2 = 2) :
    surgeryFactor ℂ (VecG.twist VecG.semion) D 1 1 * gaussSum ℂ (VecG.twist VecG.semion) 1 =
        D⁻¹ ∧
      surgeryFactor ℂ (VecG.twist VecG.semion) D (-1) 1 *
        gaussSum ℂ (VecG.twist VecG.semion) (-1) = D⁻¹ := by
  have hg : ∀ ε : ℤˣ, gaussSum ℂ (VecG.twist VecG.semion) ε =
      1 + Complex.I ^ (ε : ℤ) := fun ε => by
    rw [VecG.gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, VecG.genTwo} by decide, Finset.sum_pair VecG.one_ne_genTwo]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit]
  have hI : (1 : ℂ) + -Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hD0 : D ≠ 0 := by
    rintro rfl
    norm_num at hD
  constructor
  · rw [surgeryFactor, hg, hg, show (-1 - ((1 : ℕ) : ℤ) - 1) = -((3 : ℕ) : ℤ) by norm_num]
    simp only [Units.val_neg, Units.val_one, zpow_one, zpow_neg, zpow_natCast, Complex.inv_I]
    field_simp
    linear_combination -hD - Complex.I_sq
  · rw [surgeryFactor, hg, show (- -1 - ((1 : ℕ) : ℤ) - 1) = -1 by norm_num]
    simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, Complex.inv_I]
    field_simp

/-- The linking matrix of a one-component link with framing `ε = ±1` has signature `ε`. -/
theorem signature_linkingMatrix_sign
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L} (ε : ℤˣ)
    (hε : (Tb.corePair 0).sphereLinkingNumber 0 1 = (ε : ℤ)) :
    ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ)).signature = (ε : ℤ) := by
  have hB : (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => ((ε : ℤ) : ℝ) := Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Knot.Link.linkingMatrix, hε]
  rw [hB, Matrix.signature, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> norm_num [Fintype.card_subtype]

/-- The great circle with the tube twisted once to the right or to the left has framing `±1`, so
the signature in the surgery formula is `±1`. -/
theorem signature_linkingMatrix_sphereTube (ε : ℤˣ) :
    ((Knot.SphereTube.greatCircle.linkingMatrix fun j =>
      ((Knot.SphereTube.tube (ε : ℤ)).corePair j).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature = (ε : ℤ) :=
  signature_linkingMatrix_sign ε (Knot.SphereTube.sphereLinkingNumber_corePair_tube (ε : ℤ))

/-- **The sign of the signature**: a presentation by one knot with framing `ε = ±1`, the framing
being that of the knot with its own parallel, on which the colour `a` gives `θ_a^ε dim a`, as a
kink does, has in the semion category the invariant `D⁻¹` of the 3-sphere, for both signs. -/
theorem isGraphInvariant_kink_semion {D : ℂ} (hD : D ^ 2 = 2)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary Semion) Boundary.empty}
    {κ : Fin 1 → Fin Λ.graph.ribbons} {T : InManifold Semion o}
    (hP : CGP.IsSurgeryPresentation Tb φ Λ κ T) (ε : ℤˣ)
    (hε : (Tb.corePair 0).sphereLinkingNumber 0 1 = (ε : ℤ))
    (hkink : ∀ col : Fin 1 → TensorCat.SimpleClass Semion, ∃ Λ' G,
      Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G ∧
        RibbonDiagramB.eval (VecG.twist VecG.semion) G =
          (twistScalar ℂ (VecG.twist VecG.semion) (col 0).out ^ (ε : ℤ) *
            ribbonScalarDim ℂ (VecG.twist VecG.semion) (col 0).out) • 𝟙 (𝟙_ Semion)) :
    IsGraphInvariant ℂ (VecG.twist VecG.semion) D T 0 D⁻¹ := by
  have hθ : IsModular ℂ (VecG.twist VecG.semion) := VecG.isModular_semion
  have hdim : D ^ 2 = premodularDim ℂ (VecG.twist VecG.semion) := by
    rw [hD, VecG.premodularDim_twist]
    simp
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass Semion) := Fintype.ofFinite _
  refine ⟨⟨hθ, isSimpleObject_semion⟩, hdim, inferInstance, 1, L, Tb, φ, Λ, κ, _, hP, hkink, ?_⟩
  have hsum : ∑ col : Fin 1 → TensorCat.SimpleClass Semion,
      (∏ j, ribbonScalarDim ℂ (VecG.twist VecG.semion) (col j).out) *
        (twistScalar ℂ (VecG.twist VecG.semion) (col 0).out ^ (ε : ℤ) *
          ribbonScalarDim ℂ (VecG.twist VecG.semion) (col 0).out) =
      gaussSum ℂ (VecG.twist VecG.semion) ε := by
    rw [TensorCat.gaussSum, if_pos hθ.1, gaussSumAux, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => by simp [sq]; ring
  rw [anomalyFactor, zpow_zero, one_mul, hsum, signature_linkingMatrix_sign ε hε]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · exact (surgeryFactor_kink_semion hD).1.symm
  · exact (surgeryFactor_kink_semion hD).2.symm

section SurfaceSpaces

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- The space of a surface without marked points has finite dimension. -/
theorem finiteDimensional_obj_of_marks_eq_empty (hZ : IsGraphTQFT ℂ θ D obj map μ u)
    (E : BordismB.ExtendedSurface) :
    FiniteDimensional ℂ (obj (DecoratedSurface.ofExtended E)) := by
  obtain ⟨Z, -, -⟩ := FurtherTheory.GraphTheory.exists_extendedTheory hZ.1
  exact (Z.finiteDimensional_and_bijective_pairing E).1

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- A number of the restricted theory, read as an endomorphism of the line. -/
theorem map_eq_smul_of_number {V : ModuleCat.{0} ℂ} (v : 𝟙_ (ModuleCat.{0} ℂ) ≅ V) (f : V ⟶ V)
    {a : ℂ} (h : v.toLinearEquiv.symm (f.hom (v.hom.hom (1 : ℂ))) = a) :
    v.hom ≫ f ≫ v.inv = a • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact h.trans (mul_one a).symm

/-- A multiple of the identity of the line determines its factor. -/
theorem eq_of_smul_id_eq {a b : ℂ}
    (h : a • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) = b • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) : a = b := by
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) h
  simpa using h1

/-- **The product with the circle is the trace**: every surface without marked points has a
closed cobordism without graph, homeomorphic to its product with the circle, whose number is the
dimension of the space of the surface; when it is connected this number is its surgery
invariant. -/
theorem exists_prod_circle_finrank (hZ : IsGraphTQFT ℂ θ D obj map μ u)
    (E : BordismB.ExtendedSurface) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      Nonempty (X.toBordismB.carrier ≃ₜ E.surface.carrier × Circle) ∧
      X.graph.figure = (∅, ∅) ∧
      u.hom ≫ map X ≫ u.inv = (Module.finrank ℂ (obj (DecoratedSurface.ofExtended E)) : ℂ) •
        𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ∧
      (ConnectedSpace X.toBordismB.carrier →
        ∃ T : InManifold C X.toBordismB.orientation, T.figure = (∅, ∅) ∧
          IsGraphInvariant ℂ θ D T X.weight
            (Module.finrank ℂ (obj (DecoratedSurface.ofExtended E)) : ℂ)) := by
  obtain ⟨Z, hu, hmap⟩ := FurtherTheory.GraphTheory.exists_extendedTheory hZ.1
  obtain ⟨X, hX, hn⟩ := Z.exists_closed_prod_circle_eq_finrank E
  let P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl X.toBordismB X.weight
  have hP : P.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
  have hval : u.hom ≫ map P ≫ u.inv =
      (Module.finrank ℂ (obj (DecoratedSurface.ofExtended E)) : ℂ) •
        𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
    refine map_eq_smul_of_number u _ ?_
    rw [hu, hmap] at hn
    have hu' : ∀ w, Z.unit w = u.toLinearEquiv.symm w := fun w => by
      obtain ⟨a, rfl⟩ := Z.unit.symm.surjective w
      have h1 : Z.unit.symm a = u.toLinearEquiv a := by
        rw [← mul_one a, ← smul_eq_mul, map_smul, hu]
        exact (map_smul u.hom.hom a (1 : ℂ)).symm
      rw [LinearEquiv.apply_symm_apply, h1, LinearEquiv.symm_apply_apply]
    exact (hu' _).symm.trans hn
  refine ⟨P, hX, hP, hval, fun hc => ?_⟩
  obtain ⟨T, hT, ⟨z, hz⟩, hall⟩ := hZ.2.2 P hc
  refine ⟨T, Eq.trans hT hP, ?_⟩
  rwa [eq_of_smul_id_eq (hval.symm.trans (hall z hz))]

/-- The value of the 3-torus: some connected closed manifold homeomorphic to the product of the
torus and the circle has, without graph, the dimension of the space of the torus as invariant. -/
theorem exists_threeTorus_finrank (hZ : IsGraphTQFT ℂ θ D obj map μ u)
    {v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hv : v ≠ 0) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      Nonempty (X.toBordismB.carrier ≃ₜ Manifold.FlatTorus 2 × Circle) ∧
      ∃ T : InManifold C X.toBordismB.orientation, T.figure = (∅, ∅) ∧
        IsGraphInvariant ℂ θ D T X.weight
          (Module.finrank ℂ (obj (DecoratedSurface.ofExtended
            (lineTorus (C := C) v hv).toExtendedSurface)) : ℂ) := by
  obtain ⟨X, hX, -, -, hinv⟩ :=
    exists_prod_circle_finrank hZ (lineTorus (C := C) v hv).toExtendedSurface
  obtain ⟨e⟩ := hX
  have : ConnectedSpace (Manifold.FlatTorus 2) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hc : ConnectedSpace (Manifold.FlatTorus 2 × Circle) := inferInstance
  have : ConnectedSpace
      ((lineTorus (C := C) v hv).surface.carrier × Circle) := hc
  have hXc : ConnectedSpace X.toBordismB.carrier :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨X, ⟨e⟩, hinv hXc⟩

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- The surgery on the round circle of framing `0` presents `S² × S¹` without graph. -/
theorem isSurgeryPresentation_sphereCircle (U : C) :
    CGP.IsSurgeryPresentation CGP.Keychain.tube CGP.Keychain.surgeryMap
      (Diagram.roundAnnulus U true) (fun _ => (0 : Fin 1))
      (InManifold.void CGP.Keychain.orientation : InManifold C CGP.Keychain.orientation) := by
  refine ⟨CGP.Keychain.isSurgeryMap_surgeryMap, Function.injective_of_subsingleton _,
    fun i => ⟨rfl, rfl, by
      rw [Subsingleton.elim i 0]
      exact CGP.Keychain.isAnnulusOf_tube (fun _ => rfl) fun _ => rfl⟩, ?_⟩
  have he : ({z ∈ (Diagram.roundAnnulus U true).figure.1 | ∀ (i : Fin 1) s,
      z.1 ≠ (Diagram.roundAnnulus U true).strand ((fun _ => (0 : Fin 1)) i) s},
      (Diagram.roundAnnulus U true).figure.2) = ((∅, ∅) : Figure C) := by
    refine Prod.ext ?_ ?_
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, hz⟩
      exact hz 0 s rfl
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨c, -⟩
      exact c.elim0
  rw [he, Figure.image_empty, InManifold.void_figure]

/-- A value by surgery: `S² × S¹` without graph has the invariant `1`. -/
theorem isGraphInvariant_sphereCircle (hθ : IsModular ℂ θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject ℂ X) (hD : D ^ 2 = premodularDim ℂ θ) (hD0 : D ≠ 0) :
    IsGraphInvariant ℂ θ D
      (InManifold.void CGP.Keychain.orientation : InManifold C CGP.Keychain.orientation) 0 1 := by
  have := hθ.2.1
  let : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have hval : ∀ U : C, ∃ G, (Diagram.roundAnnulus U true).IsPresentedBy G ∧
      RibbonDiagramB.eval θ G = ribbonScalarDim ℂ θ U • 𝟙 (𝟙_ C) := fun U => by
    obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus U
    refine ⟨_, ⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩,
      Eq.trans ?_ (endScalar_smul_id_eq hθ.1.1.unit_end (ribbonDim θ U)).symm⟩
    rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  choose G hG hev using hval
  refine ⟨⟨hθ, hS⟩, hD, inferInstance, 1, _, CGP.Keychain.tube, CGP.Keychain.surgeryMap,
    Diagram.roundAnnulus (𝟙_ C) true, fun _ => (0 : Fin 1),
    fun col => ribbonScalarDim ℂ θ (col 0).out, isSurgeryPresentation_sphereCircle _,
    fun col => ⟨_, G (col 0).out, ?_, hG _, hev _⟩, ?_⟩
  · rw [funext fun j => congrArg (fun c => (col c).out) (Subsingleton.elim j 0)]
    exact Diagram.isRecolouring_roundAnnulus _ _ true _
  have hlink : ((CGP.roundLink.linkingMatrix fun j =>
      (CGP.Keychain.tube.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)) =
      Matrix.diagonal fun _ => (0 : ℝ) := Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Knot.Link.linkingMatrix,
      CGP.Keychain.sphereLinkingNumber_corePair_tube]
  have hsum : ∑ col : Fin 1 → TensorCat.SimpleClass C,
      (∏ j, ribbonScalarDim ℂ θ (col j).out) * ribbonScalarDim ℂ θ (col 0).out = D ^ 2 := by
    rw [hD, premodularDim, if_pos hθ.1, premodularDimAux, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => by simp [sq]
  rw [anomalyFactor, zpow_zero, one_mul, hsum, hlink, surgeryFactor, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp
  field_simp

/-- The sphere with its only Lagrangian subspace. -/
def sphereExtended : BordismB.ExtendedSurface :=
  ⟨ClosedOrientedManifold.sphere 2, ⊥,
    ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩

/-- **The space of the sphere is a line**, the invariant of `S² × S¹` being `1`. -/
theorem finrank_obj_sphere (hZ : IsGraphTQFT ℂ θ D obj map μ u) :
    Module.finrank ℂ (obj (DecoratedSurface.ofExtended sphereExtended)) = 1 := by
  obtain ⟨⟨hθ, hS⟩, hD, hD0⟩ := isModular_of_isGraphTQFT hZ
  obtain ⟨Z, hu, hmap⟩ := FurtherTheory.GraphTheory.exists_extendedTheory hZ.1
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      sphereExtended.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
  have hn := FurtherTheory.GraphTheory.number_bentGluing_eq_finrank (S := sphereExtended) Z
    (BordismB.isGluing_bentCylinder_loop (M := ClosedOrientedManifold.sphere 2)
      (X := CGP.Keychain.closedBordism) CGP.Keychain.isLocalDiffeomorph_slice
      CGP.Keychain.preserves_slice CGP.Keychain.slice_eq_slice_iff CGP.Keychain.surjective_slice hβ)
  let P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl CGP.Keychain.closedBordism 0
  have hP : P.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
  have hval : u.hom ≫ map P ≫ u.inv =
      (Module.finrank ℂ (obj (DecoratedSurface.ofExtended sphereExtended)) : ℂ) •
        𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
    refine map_eq_smul_of_number u _ ?_
    rw [hu, hmap] at hn
    have hu' : ∀ w, Z.unit w = u.toLinearEquiv.symm w := fun w => by
      obtain ⟨a, rfl⟩ := Z.unit.symm.surjective w
      have h1 : Z.unit.symm a = u.toLinearEquiv a := by
        rw [← mul_one a, ← smul_eq_mul, map_smul, hu]
        exact (map_smul u.hom.hom a (1 : ℂ)).symm
      rw [LinearEquiv.apply_symm_apply, h1, LinearEquiv.symm_apply_apply]
    exact (hu' _).symm.trans hn
  obtain ⟨T, hT, -, hall⟩ := hZ.2.2 P (inferInstanceAs (ConnectedSpace CGP.Keychain.Space))
  obtain rfl : T = InManifold.void CGP.Keychain.orientation :=
    InManifold.ext_figure ((Eq.trans hT hP).trans (InManifold.void_figure _).symm)
  have h1 := eq_of_smul_id_eq
    (hval.symm.trans (hall 1 (isGraphInvariant_sphereCircle hθ hS hD hD0)))
  exact_mod_cast h1

/-- A value: `S² × S¹` without graph has the number `1`. -/
theorem exists_map_sphereCircle (hZ : IsGraphTQFT ℂ θ D obj map μ u) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      Nonempty (X.toBordismB.carrier ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
      X.graph.figure = (∅, ∅) ∧ u.hom ≫ map X ≫ u.inv = 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  obtain ⟨X, hX, hG, h, -⟩ := exists_prod_circle_finrank hZ sphereExtended
  refine ⟨X, hX, hG, h.trans ?_⟩
  rw [finrank_obj_sphere hZ, Nat.cast_one, one_smul]

/-- **The sphere with three marked points** of the colours `X`, `Y`, `Z` and the signs `+`, `+`, `-`
has a space of the dimension of `Hom(Z, X ⊗ Y)`. -/
theorem finrank_obj_markedSphere (hZ : IsGraphTQFT ℂ θ D obj map μ u) (X Y Z : C) :
    ∃ (p : Fin 3 → MarkedPoint C (ClosedOrientedManifold.sphere 2))
      (hp : InjOn MarkedPoint.pt (range p)),
      (fun i => ((p i).colour, (p i).positive)) = ![(X, true), (Y, true), (Z, false)] ∧
      Module.finrank ℂ (obj ⟨sphereExtended, range p, finite_range p, hp⟩) =
        Module.finrank ℂ (Z ⟶ X ⊗ Y) := by
  obtain ⟨⟨hθ, hS⟩, hD, hD0⟩ := isModular_of_isGraphTQFT hZ
  refine ⟨FurtherTheory.GraphTheory.MarkedSphere.mark ![X, Y, Z],
    (FurtherTheory.GraphTheory.threeMarkedSphere ![X, Y, Z]).injOn_pt, ?_,
    FurtherTheory.GraphTheory.finrank_obj_threeMarkedSphere hθ hS hD hD0 hZ ![X, Y, Z]⟩
  funext i
  fin_cases i <;> rfl

/-- In a semion theory the space of the sphere is a line. -/
theorem finrank_obj_sphere_semion {D : ℂ}
    {obj : DecoratedSurface Semion → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface Semion}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface Semion, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphTQFT ℂ (VecG.twist VecG.semion) D obj map μ u)
    (hL : (ClosedOrientedManifold.sphere 2).IsLagrangianB ⊥) :
    Module.finrank ℂ (obj (DecoratedSurface.ofExtended
      (⟨ClosedOrientedManifold.sphere 2, ⊥, hL⟩ : BordismB.ExtendedSurface))) = 1 :=
  finrank_obj_sphere hZ

end SurfaceSpaces

end ReshetikhinTuraev.GraphTQFTTest

end
