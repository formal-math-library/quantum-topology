import Canon.AlgebraicTopology.TQFT.Extended.Family
import Canon.AlgebraicTopology.TQFT.Extended.Family.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.Analysis.Complex.Circle

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Family

/-- The map to `N(Codiscrete X)` with vertex function `g`. -/
noncomputable def ofVertices (B : SSet.{u}) {X : Type u} (g : B _⦋0⦌ → X) :
    B ⟶ nerve (Codiscrete X) where
  app n := ↾fun b => Codiscrete.equivFun.symm fun k =>
    g (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op b)
  naturality n m θ := by
    ext b k
    change g (B.map (SimplexCategory.const ⦋0⦌ m.unop k).op (B.map θ b)) =
      g (B.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom k)).op b)
    rw [← Functor.map_comp_apply]
    rfl

/-- A map to `N(Codiscrete X)` is its vertex function. -/
theorem eq_ofVertices {B : SSet.{u}} {X : Type u} (φ : B ⟶ nerve (Codiscrete X)) :
    φ = ofVertices B (fun b => Codiscrete.equivFun (φ.app _ b) 0) := by
  ext n b k
  change Codiscrete.equivFun (φ.app n b) k =
    Codiscrete.equivFun (φ.app _ (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op b)) 0
  rw [NatTrans.naturality_apply]
  rfl

/-- Maps to `N(Codiscrete X)` agreeing on vertices are equal. -/
theorem ext_of_vertices {B : SSet.{u}} {X : Type u} (φ ψ : B ⟶ nerve (Codiscrete X))
    (h : ∀ b : B _⦋0⦌, Codiscrete.equivFun (φ.app _ b) 0 = Codiscrete.equivFun (ψ.app _ b) 0) :
    φ = ψ := by
  rw [eq_ofVertices φ, eq_ofVertices ψ]
  simp only [h]

/-- The vertex function of `ofVertices B g` is `g`. -/
theorem ofVertices_app_zero (B : SSet.{u}) {X : Type u} (g : B _⦋0⦌ → X) (b : B _⦋0⦌) :
    Codiscrete.equivFun ((ofVertices B g).app _ b) 0 = g b := by
  change g (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b) = g b
  simp

/-- A commutative square from a monomorphism `i : A ⟶ B` to
`p : N(Codiscrete X) ⟶ T` has a lift when maps `B ⟶ T` are unique (`X` nonempty). -/
theorem hasLift {X : Type u} [Nonempty X] {A B T : SSet.{u}} {i : A ⟶ B} [Mono i]
    {p : nerve (Codiscrete X) ⟶ T} [∀ Y : SSet.{u}, Subsingleton (Y ⟶ T)]
    {a : A ⟶ nerve (Codiscrete X)} {b : B ⟶ T} (sq : CommSq a i p b) : sq.HasLift := by
  have hi : Function.Injective (i.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance _)
  let g : B _⦋0⦌ → X := Function.extend (i.app _)
    (fun x => Codiscrete.equivFun (a.app _ x) 0) (fun _ => Classical.arbitrary X)
  refine ⟨⟨{ l := ofVertices B g, fac_left := ?_, fac_right := Subsingleton.elim _ _ }⟩⟩
  refine ext_of_vertices _ _ fun x => ?_
  change Codiscrete.equivFun ((ofVertices B g).app _ (i.app _ x)) 0 = _
  rw [ofVertices_app_zero]
  exact hi.extend_apply _ _ x

/-- `N(Codiscrete X)` as an ∞-category. -/
noncomputable def codiscreteQCat (X : Type u) : SSet.QCat.{u} :=
  ⟨nerve (Codiscrete X), inferInstance⟩

instance (Y : SSet.{u}) : Subsingleton (Y ⟶ SSet.QCat.discretePoint.{u}.obj) := by
  refine ⟨fun f g => ?_⟩
  ext n σ
  exact ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

instance (Y : SSet.{u}) : Subsingleton (Y ⟶ 𝟙_ SSet.{u}) :=
  ⟨fun f g => toUnit_unique f g⟩

/-- The map `J ⟶ *` of `N(Codiscrete X)` to the point. -/
noncomputable def toPoint (X : Type u) :
    (codiscreteQCat X).obj ⟶ SSet.QCat.discretePoint.{u}.obj :=
  SSet.const (ComposableArrows.mk₀ (Discrete.mk default))

/-- `N(Codiscrete X) ⟶ *` is a coCartesian fibration (every horn fills, and the
degenerate edge at `x` lifts the degenerate edge of `*`). -/
theorem isCocartesianFibration_toPoint (X : Type u) [Nonempty X] :
    SSet.IsCocartesianFibration (toPoint X) := by
  refine ⟨fun A B i hi => ?_, fun x g _ => ⟨(codiscreteQCat X).obj.σ 0 x, ?_,
    ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _), ?_⟩⟩
  · have : Mono i := SSet.innerHornInclusions_le_monomorphisms i hi
    exact ⟨fun {a b} sq => hasLift sq⟩
  · change ((codiscreteQCat X).obj.σ 0 ≫ (codiscreteQCat X).obj.δ 1) x = x
    rw [SimplicialObject.δ_comp_σ_succ' (j := 1) (i := 0) _ rfl]
    rfl
  · intro n σ τ _ sq
    exact hasLift sq

/-- `* ⟶ 𝟙_` is a trivial fibration (the point is terminal). -/
theorem trivialFibrations_toUnit_discretePoint :
    SSet.trivialFibrations (toUnit SSet.QCat.discretePoint.{u}.obj) := by
  intro A B i _
  refine ⟨fun {a b} sq => ⟨⟨?_⟩⟩⟩
  exact
    { l := SSet.const (ComposableArrows.mk₀ (Discrete.mk default))
      fac_left := Subsingleton.elim _ _
      fac_right := Subsingleton.elim _ _ }

instance : IsIso (SSet.const (ComposableArrows.mk₀ (Discrete.mk default)) :
    𝟙_ SSet.{u} ⟶ SSet.QCat.discretePoint.{u}.obj) :=
  ⟨⟨toUnit _, toUnit_unique _ _, Subsingleton.elim _ _⟩⟩

/-- The vertex `true` of the walking isomorphism `J = N(Codiscrete Bool)`. -/
noncomputable def vertexTrue : (codiscreteQCat Bool).obj _⦋0⦌ :=
  Codiscrete.equivFun.symm fun _ => true

/-- A categorical chain complex of length `2` (Lurie, Definition 3.3.6): `C₁ = J` the walking
isomorphism over `Z₀ = *`, `Z₁ = J` its fibre over the unit, and `C₂ = J` over `Z₁`. -/
noncomputable def walkingIsoChainComplex : SSet.CategoricalChainComplex.{0} 2 where
  total _ := codiscreteQCat Bool
  base := Fin.cases SSet.QCat.discretePoint (fun _ => codiscreteQCat Bool)
  proj := Fin.cases (toPoint Bool) (fun _ => 𝟙 _)
  isCocartesianFibration := Fin.cases (isCocartesianFibration_toPoint Bool)
    (fun _ => SSet.FamilySanity.isCocartesianFibration_id _)
  base_zero _ := by
    change SSet.trivialFibrations (toUnit SSet.QCat.discretePoint.{0}.obj)
    exact trivialFibrations_toUnit_discretePoint
  unit := Fin.cases (ComposableArrows.mk₀ (Discrete.mk default)) (fun _ => vertexTrue)
  fiberInclusion _ _ := 𝟙 _
  isFiber k h := by
    obtain rfl : k = 0 := by omega
    change IsPullback (𝟙 (codiscreteQCat Bool).obj) (toUnit _) (toPoint Bool)
      (SSet.const (ComposableArrows.mk₀ (Discrete.mk default)))
    exact IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩

open TopCat in
/-- `(s, γ) ↦ γ(s · -)`, the path `γ` run up to time `s`. -/
noncomputable def pathUpTo (Y : TopCat.{u}) : C(unitInterval × C(unitInterval, Y),
    C(unitInterval, Y)) :=
  ContinuousMap.curry ⟨fun q => q.1.2 ⟨q.1.1.1 * q.2.1, unitInterval.mul_mem q.1.1.2 q.2.2⟩,
    by fun_prop⟩

open TopCat in
/-- The unit law of `Fam_1` (Lurie, Remark 3.2.3): `id_X ∘ id_X`, the space of paths in `X`, is
equivalent to `id_X` by evaluation at the start, with the legs homotopic by running the path. -/
noncomputable def idCompIdEquiv (X : TopCat.{u}) :
    Correspondence.HomotopyEquiv ((Correspondence.id X).comp (Correspondence.id X))
      (Correspondence.id X) where
  toHomotopyEquiv :=
    { toFun := ⟨fun t => t.1.1, by fun_prop⟩
      invFun := ⟨fun x => ⟨(x, ContinuousMap.const _ x, x), rfl, rfl⟩, by fun_prop⟩
      left_inv := ⟨{
        toFun := fun p => ⟨(p.2.1.1, pathUpTo X (p.1, p.2.1.2.1), p.2.1.2.1 p.1),
          (congrArg p.2.1.2.1 (Subtype.ext (mul_zero p.1.1))).trans p.2.2.1,
          congrArg p.2.1.2.1 (Subtype.ext (mul_one p.1.1))⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        map_zero_left := fun t => Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun r =>
          (congrArg t.1.2.1 (Subtype.ext (zero_mul r.1))).trans t.2.1) t.2.1))
        map_one_left := fun t => Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun r =>
          congrArg t.1.2.1 (Subtype.ext (one_mul r.1))) t.2.2)) }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  homotopic_toProd := ⟨{
    toFun := fun p => (p.2.1.1, p.2.1.2.1 p.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => Prod.ext rfl t.2.1
    map_one_left := fun t => Prod.ext rfl t.2.2 }⟩

/-- The unit law `id ∘ id ≃ id` of `Fam_1` at the circle `S¹`. -/
noncomputable def circleIdCompIdEquiv :
    TopCat.Correspondence.HomotopyEquiv
      ((TopCat.Correspondence.id (TopCat.of Circle)).comp
        (TopCat.Correspondence.id (TopCat.of Circle)))
      (TopCat.Correspondence.id (TopCat.of Circle)) :=
  idCompIdEquiv (TopCat.of Circle)

/-- The identity `S¹ ← S¹ → S¹` of the circle in `Fam_1`: the diagonal span. -/
noncomputable def circleDiagonalSpan :
    TopCat.Correspondence (TopCat.of Circle) (TopCat.of Circle) :=
  TopCat.Correspondence.id (TopCat.of Circle)

/-- The local system on `S¹` in `N(Codiscrete S¹)` sending each point to itself. -/
noncomputable def circleLocalSystem :
    TopCat.toSSet.obj (TopCat.of Circle) ⟶ (codiscreteQCat Circle).obj :=
  ofVertices _ TopCat.toSSetObj₀Equiv

/-- The object `(S¹, f)` of `Fam_n(C)` for `C = N(Codiscrete S¹)`, with `f` the tautological
local system `z ↦ z`. -/
noncomputable def circleFamily : SSet.Family (codiscreteQCat Circle) :=
  ⟨TopCat.of Circle, circleLocalSystem⟩

/-- The transformation `f ∘ p₁ ⟶ f ∘ p₂` on `S¹ × S¹`: on vertices `((z, w), 0) ↦ z`
and `((z, w), 1) ↦ w`. -/
noncomputable def productSpanTransformation :
    TopCat.toSSet.obj (TopCat.of (Circle × Circle)) ⊗ Δ[1] ⟶ (codiscreteQCat Circle).obj :=
  ofVertices _ fun v => if SSet.stdSimplex.obj₀Equiv v.2 = 0
    then (TopCat.toSSetObj₀Equiv v.1 : Circle × Circle).1
    else (TopCat.toSSetObj₀Equiv v.1 : Circle × Circle).2

/-- The 1-morphism `(S¹, f) → (S¹, f)` of `Fam_n(C)` given by the product correspondence
`S¹ ← S¹ × S¹ → S¹` with the transformation `f(z) ⟶ f(w)` at `(z, w)`. -/
noncomputable def circleProductSpanHom : SSet.Family.Hom circleFamily circleFamily where
  apex := TopCat.of (Circle × Circle)
  toProd := ContinuousMap.id _
  transformation := productSpanTransformation
  transformation_zero := ext_of_vertices _ _ fun b => by
    change Codiscrete.equivFun (productSpanTransformation.app _ (SSet.ι₀.app _ b)) 0 =
      Codiscrete.equivFun (circleLocalSystem.app _ ((TopCat.toSSet.map _).app _ b)) 0
    refine (ofVertices_app_zero _ _ _).trans ((if_pos ?_).trans
      (Eq.trans ?_ (ofVertices_app_zero _ _ _).symm))
    · rfl
    · rfl
  transformation_one := ext_of_vertices _ _ fun b => by
    change Codiscrete.equivFun (productSpanTransformation.app _ (SSet.ι₁.app _ b)) 0 =
      Codiscrete.equivFun (circleLocalSystem.app _ ((TopCat.toSSet.map _).app _ b)) 0
    refine (ofVertices_app_zero _ _ _).trans ((if_neg ?_).trans
      (Eq.trans ?_ (ofVertices_app_zero _ _ _).symm))
    · intro h
      change (1 : Fin 2) = 0 at h
      exact absurd h (by decide)
    · rfl

/-- The object `(S¹, f, 1)` of `Fam_n^*(C)`, `C = N(Codiscrete S¹)`: the tautological family
on the circle pointed at `1`. -/
noncomputable def circlePointedFamily : SSet.PointedFamily (codiscreteQCat Circle) :=
  ⟨circleFamily, (1 : Circle)⟩

/-- The 1-morphism `(S¹, f, 1) → (S¹, f, 1)` of `Fam_n^*(C)`: the product correspondence
`circleProductSpanHom` pointed at `(1, 1) ∈ S¹ × S¹`. -/
noncomputable def circlePointedProductSpanHom :
    SSet.PointedFamily.Hom circlePointedFamily circlePointedFamily where
  toHom := circleProductSpanHom
  basepoint := ((1, 1) : Circle × Circle)
  toProd_basepoint := rfl

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Family

