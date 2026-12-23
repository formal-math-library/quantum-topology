import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti
import Canon.AlgebraicGeometry.IndCoh.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

universe w v u₁ v₁ u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.BettiSanity

/-- The group element `g` labelling a morphism `x → g • x` of an action groupoid. -/
abbrev lbl {M : Type*} {Y : Type*} [Group M] {_ : MulAction M Y} {p q : ActionCategory M Y}
    (m : p ⟶ q) : M :=
  m.val

variable {C : Type u₁} [Category.{v₁} C]

/-- On a point, every element of `Ǧ(c)` labels a morphism between any two local systems:
`Loc_Ǧ(pt)(c)` is the classifying groupoid `BǦ(c)`. -/
theorem bettiLocalSystems_punit_app_surjective (G : C ⥤ GrpCat.{v}) (c : C)
    (F F' : (bettiLocalSystems G PUnit.{w + 1}).obj c) :
    Function.Surjective fun τ : F ⟶ F' => lbl (NatTrans.app τ ⟨PUnit.unit⟩) := by
  intro g
  refine ⟨NatTrans.mk (fun _ => Subtype.mk g rfl) ?_, rfl⟩
  rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  have h1 : lbl (CategoryTheory.Functor.map F (𝟙 (⟨PUnit.unit⟩ : FundamentalGroupoid PUnit))) = 1 :=
    congrArg Subtype.val (CategoryTheory.Functor.map_id F _)
  have h2 :
      lbl (CategoryTheory.Functor.map F' (𝟙 (⟨PUnit.unit⟩ : FundamentalGroupoid PUnit))) = 1 :=
    congrArg Subtype.val (CategoryTheory.Functor.map_id F' _)
  exact Subtype.ext (show g * lbl (CategoryTheory.Functor.map F (𝟙 _)) =
    lbl (CategoryTheory.Functor.map F' (𝟙 _)) * g by rw [h1, h2, mul_one, one_mul])

/-- On a path-connected space a morphism of `Ǧ`-local systems is determined by its component at
one base point (the monodromy along paths determines the others). -/
theorem bettiLocalSystems_app_injective (G : C ⥤ GrpCat.{v}) (c : C) {S : Type w}
    [TopologicalSpace S] [PathConnectedSpace S] (x₀ : S) (F F' : (bettiLocalSystems G S).obj c) :
    Function.Injective fun τ : F ⟶ F' => lbl (NatTrans.app τ ⟨x₀⟩) := by
  intro τ τ' h
  apply NatTrans.ext
  funext x
  let γ : (⟨x₀⟩ : FundamentalGroupoid S) ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x.as)
  have n : lbl (NatTrans.app τ x) * lbl (CategoryTheory.Functor.map F γ) =
      lbl (CategoryTheory.Functor.map F' γ) * lbl (NatTrans.app τ ⟨x₀⟩) :=
    congrArg Subtype.val (NatTrans.naturality τ γ)
  have n' : lbl (NatTrans.app τ' x) * lbl (CategoryTheory.Functor.map F γ) =
      lbl (CategoryTheory.Functor.map F' γ) * lbl (NatTrans.app τ' ⟨x₀⟩) :=
    congrArg Subtype.val (NatTrans.naturality τ' γ)
  have h' : lbl (NatTrans.app τ ⟨x₀⟩) = lbl (NatTrans.app τ' ⟨x₀⟩) := h
  rw [h'] at n
  have e : lbl (NatTrans.app τ x) = lbl (NatTrans.app τ' x) := mul_right_cancel (n.trans n'.symm)
  exact Subtype.ext e

section MappingStack

open MonoidalCategory Opposite

/-- The 1-groupoid step of `Loc_Ǧ(S) = Map(S_Betti, pt/Ǧ)` through the library's mapping stack,
at vertices: for any simplicial set `K` (for `Loc_Ǧ(S)`, `K = TopCat.toSSet S`, the singular
simplicial set), the global points of `mappingStack K (nerve ∘ pt/Ǧ)` at `c` are the functors
`τ₁K ⥤ BǦ(c)` out of the homotopy category of `K` (Mathlib's `nerveAdjunction`). -/
theorem mappingStack_classifyingPrestack_vertices (G : C ⥤ GrpCat.{v}) (K : SSet.{v}) (c : C) :
    Nonempty ((𝟙_ SSet ⟶ (mappingStack K (unopUnop C ⋙
      quotientPrestack G ((Functor.const C).obj PUnit.{v + 1})
        (inst := fun c => inferInstanceAs (MulAction (G.obj c) PUnit)) (fun _ _ _ => rfl) ⋙
          nerveFunctor)).obj (op (op c))) ≃
      (SSet.hoFunctor.obj K ⥤ ActionCategory (G.obj c) PUnit.{v + 1})) :=
  ⟨((ihom.adjunction K).homEquiv _ _).symm.trans <|
    ((ρ_ K).homCongr (Iso.refl _)).trans <| (nerveAdjunction.homEquiv _ _).symm.trans
      (Cat.Hom.equivFunctor _ _)⟩

end MappingStack

section Twisted

variable (G : C ⥤ GrpCat.{v}) (X : C ⥤ Type v) [∀ c, MulAction (G.obj c) (X.obj c)]
  (hX : ∀ {c c' : C} (f : c ⟶ c') (g : G.obj c) (x : X.obj c),
    X.map f (g • x) = (G.map f).hom g • X.map f x)

/-- Test (classical part): over a path-connected space, a flat section of `X̌` for the trivial
local system is constant, so the fibre of `Loc^X̌_Ǧ → Loc_Ǧ` over `ρ = 1` is `X̌(c)`
(`X̌ ⊗ H⁰(S)`). -/
theorem twistedBettiLocalSystems_flat_section_const {S : Type w} [TopologicalSpace S]
    [PathConnectedSpace S] (c : C) (x₀ : S) (F : (twistedBettiLocalSystems G X hX S).obj c)
    (hF : ∀ (x y : FundamentalGroupoid S) (γ : x ⟶ y),
      lbl (CategoryTheory.Functor.map F γ) = 1) (x : FundamentalGroupoid S) :
    ActionCategory.back (CategoryTheory.Functor.obj F x) =
      ActionCategory.back (CategoryTheory.Functor.obj F ⟨x₀⟩) := by
  let γ : (⟨x₀⟩ : FundamentalGroupoid S) ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x.as)
  have e : lbl (CategoryTheory.Functor.map F γ) •
      ActionCategory.back (CategoryTheory.Functor.obj F ⟨x₀⟩) =
        ActionCategory.back (CategoryTheory.Functor.obj F x) :=
    Subtype.prop (CategoryTheory.Functor.map F γ)
  rw [hF, one_smul] at e
  exact e.symm

/-- Test (classical part): every point `s ∈ X̌(c)` is the value of a flat section of the trivial
local system, the constant one. -/
theorem twistedBettiLocalSystems_exists_const {S : Type w} [TopologicalSpace S] (c : C)
    (s : X.obj c) :
    ∃ F : (twistedBettiLocalSystems G X hX S).obj c,
      (∀ (x y : FundamentalGroupoid S) (γ : x ⟶ y), lbl (CategoryTheory.Functor.map F γ) = 1) ∧
        ∀ x, ActionCategory.back (CategoryTheory.Functor.obj F x) = s :=
  ⟨(CategoryTheory.Functor.const (FundamentalGroupoid S)).obj
      (ActionCategory.objEquiv (G.obj c) (X.obj c) s),
    fun _ _ _ => rfl, fun _ => rfl⟩

/-- The projection `Loc^X̌_Ǧ → Loc_Ǧ` is faithful on `c`-points: a morphism of `X̌`-twisted local
systems is determined by its underlying morphism of local systems. -/
theorem twistedBettiLocalSystemsToBetti_faithful {S : Type w} [TopologicalSpace S] (c : C) :
    ((twistedBettiLocalSystemsToBetti G X hX S).app c).toFunctor.Faithful := by
  refine ⟨?_⟩
  intro F F' τ τ' h
  apply NatTrans.ext
  funext x
  exact Subtype.ext (congrArg
    (fun σ : ((twistedBettiLocalSystemsToBetti G X hX S).app c).toFunctor.obj F ⟶
      ((twistedBettiLocalSystemsToBetti G X hX S).app c).toFunctor.obj F' =>
        lbl (NatTrans.app σ x)) h)

end Twisted

/-- Over a finite-dimensional `k`-algebra (e.g. `R = k`), every local system has restricted
variation: `Loc^et_Ǧ(S)(R) = Loc_Ǧ(S)(R)`. -/
theorem restrictedVariationLocalSystems_of_finite {k : Type u} [Field k]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (S : Type w) [TopologicalSpace S] (R : CommAlgCat.{u} k)
    [Module.Finite k R] (F : (bettiLocalSystems G S).obj R) :
    restrictedVariationLocalSystems G S R F := by
  intro V _ _ _ ρ x v
  exact IsNoetherian.noetherian _

/-- Closure under base change: for `f : R → R'`, the base change along `Ǧ(R) → Ǧ(R')` of a local
system of restricted variation has restricted variation, so `Loc^et_Ǧ(S)` is a full sub-prestack
of `Loc_Ǧ(S)`. -/
theorem restrictedVariationLocalSystems_baseChange {k : Type u} [Field k]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (S : Type w) [TopologicalSpace S]
    {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (F : (bettiLocalSystems G S).obj R)
    (hF : restrictedVariationLocalSystems G S R F) :
    restrictedVariationLocalSystems G S R' (((bettiLocalSystems G S).map f).toFunctor.obj F) := by
  intro V _ _ _ ρ x w
  have key : ∀ (γ : x ⟶ x) (r : R') (v : V),
      ((show LinearMap.GeneralLinearGroup R' (R' ⊗[k] V) from (ρ.app R').hom
        (lbl ((((bettiLocalSystems G S).map f).toFunctor.obj F).map γ))) :
          Module.End R' (R' ⊗[k] V)) (r ⊗ₜ v) =
        r • f.hom.toLinearMap.rTensor V
          (((show LinearMap.GeneralLinearGroup R (R ⊗[k] V) from (ρ.app R).hom (lbl (F.map γ))) :
            Module.End R (R ⊗[k] V)) (1 ⊗ₜ v)) := by
    intro γ r v
    have h := congrArg (fun φ => φ.hom (lbl (F.map γ))) (ρ.naturality f)
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at h
    change ((show LinearMap.GeneralLinearGroup R' (R' ⊗[k] V) from
      (ρ.app R').hom ((G.map f).hom (lbl (F.map γ)))) : Module.End R' (R' ⊗[k] V)) _ = _
    rw [h]
    rfl
  induction w using TensorProduct.induction_on with
  | zero =>
    refine Submodule.fg_bot.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun γ => ?_))
    simp only [map_zero, SetLike.mem_coe, Submodule.mem_bot]
  | tmul r v =>
    let φ : R ⊗[k] V →ₗ[k] R' ⊗[k] V :=
      DistribSMul.toLinearMap k (R' ⊗[k] V) r ∘ₗ f.hom.toLinearMap.rTensor V
    refine ((hF V ρ x (1 ⊗ₜ v)).map φ).of_le ?_
    rw [← Submodule.span_image, ← Set.range_comp]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun γ => Submodule.subset_span ⟨γ, ?_⟩)
    exact (key γ r v).symm
  | add a b ha hb =>
    refine (ha.sup hb).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun γ => ?_))
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨γ, rfl⟩)
      (Submodule.subset_span ⟨γ, rfl⟩)

/-- Helper (linear algebra): the span of an infinite linearly independent family is not finitely
generated. -/
theorem not_fg_span_range_of_linearIndependent {k : Type u} [Field k] {ι V : Type*} [Infinite ι]
    [AddCommGroup V] [Module k V] {f : ι → V} (hf : LinearIndependent k f) :
    ¬ (Submodule.span k (Set.range f)).FG := by
  intro hfg
  have := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.not_linearIndependent_of_infinite (R := k)
    (fun i => (⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span k (Set.range f)))
    (LinearIndependent.of_comp (Submodule.span k (Set.range f)).subtype hf)

/-- `GL_1` over `k`, the library's `GL_V` for `V = k`. -/
abbrev glOne (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  Module.generalLinearGroupFunctor k k

/-- The Laurent polynomial ring `k[ℤ] = k[t, t⁻¹]`. -/
abbrev laurent (k : Type u) [Field k] : CommAlgCat.{u} k :=
  CommAlgCat.of k (AddMonoidAlgebra k ℤ)

/-- `m ↦ tᵐ ∈ GL_1(k[t, t⁻¹])`, acting on `k[t, t⁻¹] ⊗_k k` by multiplication. -/
def laurentMonodromy (k : Type u) [Field k] :
    Multiplicative ℤ →* (glOne k).obj (laurent k) :=
  (Units.map (DistribMulAction.toModuleEnd (laurent k) (laurent k ⊗[k] k))).comp
    (AddMonoidAlgebra.of k ℤ).toHomUnits

/-- `tᵐ` sends `1 ⊗ 1` to `tᵐ ⊗ 1`. -/
theorem laurentMonodromy_apply (k : Type u) [Field k] (m : Multiplicative ℤ) :
    ((show LinearMap.GeneralLinearGroup (laurent k) (laurent k ⊗[k] k) from laurentMonodromy k m) :
      Module.End (laurent k) (laurent k ⊗[k] k)) ((1 : laurent k) ⊗ₜ (1 : k)) =
        (AddMonoidAlgebra.of k ℤ m : laurent k) ⊗ₜ (1 : k) := by
  change (AddMonoidAlgebra.of k ℤ m : laurent k) • ((1 : laurent k) ⊗ₜ[k] (1 : k)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The orbit `{tᵐ ⊗ 1}` spans an infinite-dimensional `k`-subspace of
`k[t, t⁻¹] ⊗_k k`. -/
theorem not_fg_span_laurentMonodromy (k : Type u) [Field k] :
    ¬ (Submodule.span k (Set.range fun m : Multiplicative ℤ =>
      ((show LinearMap.GeneralLinearGroup (laurent k) (laurent k ⊗[k] k) from
        laurentMonodromy k m) : Module.End (laurent k) (laurent k ⊗[k] k))
          ((1 : laurent k) ⊗ₜ (1 : k)))).FG := by
  refine not_fg_span_range_of_linearIndependent ?_
  refine LinearIndependent.of_comp (TensorProduct.rid k (laurent k)).toLinearMap ?_
  have hb : LinearIndependent k (fun m : Multiplicative ℤ =>
      (AddMonoidAlgebra.basis ℤ k (Multiplicative.toAdd m) : laurent k)) :=
    (AddMonoidAlgebra.basis ℤ k).linearIndependent.comp _ Multiplicative.toAdd.injective
  refine (congrArg (fun v => LinearIndependent k v) (funext fun m => ?_)).mpr hb
  change TensorProduct.rid k (laurent k) (((show LinearMap.GeneralLinearGroup (laurent k)
    (laurent k ⊗[k] k) from laurentMonodromy k m) : Module.End (laurent k) (laurent k ⊗[k] k))
      ((1 : laurent k) ⊗ₜ (1 : k))) = _
  rw [laurentMonodromy_apply, TensorProduct.rid_tmul, one_smul, AddMonoidAlgebra.basis_apply]
  rfl

/-- The `GL_1(k[t, t⁻¹])`-local system on `Bℤ` with monodromy `t`. -/
def laurentLocSys (k : Type u) [Field k] :
    SingleObj (Multiplicative ℤ) ⥤ ActionCategory ((glOne k).obj (laurent k)) PUnit.{u + 1} where
  obj _ := ActionCategory.objEquiv _ _ PUnit.unit
  map m := ⟨laurentMonodromy k m, rfl⟩
  map_id _ := Subtype.ext (laurentMonodromy k).map_one
  map_comp f g := Subtype.ext ((laurentMonodromy k).map_mul g f)

/-- Non-instance on `Bℤ`: the rank-one local system with monodromy `t` over `k[t, t⁻¹]` is not of
restricted variation (for `V = k`, the orbit `{tᵐ ⊗ 1}` of `1 ⊗ 1` spans an infinite-dimensional
`k`-space). -/
theorem not_isRestrictedVariation_laurent (k : Type u) [Field k] :
    ¬ IsRestrictedVariation (glOne k) (laurentLocSys k) := by
  intro h
  exact not_fg_span_laurentMonodromy k (h k (𝟙 _) (SingleObj.star _) ((1 : laurent k) ⊗ₜ (1 : k)))

/-- The universal cover `exp : ℝ → S¹`, a quotient covering by the deck group `2πℤ`. -/
theorem circleCovering :
    IsQuotientCoveringMap Circle.exp (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) :=
  Circle.isAddQuotientCoveringMap_exp.toMultiplicative _

/-- A chosen lift to `ℝ` of each point of the circle. -/
def circleLift (x : Circle) : Circle.exp ⁻¹' {x} :=
  ⟨(circleCovering.surjective x).choose, (circleCovering.surjective x).choose_spec⟩

/-- The winding of a path class `γ : x → y` on the circle, the deck transformation `g`
with `g • lift(y) = γ̃(1)`, for `γ̃` the lift of `γ` starting at `lift(x)` (Mathlib's path
lifting, `IsCoveringMap.monodromy`). -/
def circleWinding {x y : FundamentalGroupoid Circle} (γ : x ⟶ y) :
    Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
  circleCovering.fiberEquivGroup (circleLift y.as)
    (circleCovering.isCoveringMap.monodromy γ (circleLift x.as))

/-- The winding of `γ` moves the chosen lift of its target to the end of the lift of `γ`. -/
theorem circleWinding_smul {x y : FundamentalGroupoid Circle} (γ : x ⟶ y) :
    circleWinding γ • (circleLift y.as : ℝ) =
      circleCovering.isCoveringMap.monodromy γ (circleLift x.as) :=
  circleCovering.fiberEquivGroup_smul_self _

/-- The constant path has winding `0`. -/
theorem circleWinding_id (x : FundamentalGroupoid Circle) : circleWinding (𝟙 x) = 1 := by
  rw [circleWinding, IsQuotientCoveringMap.fiberEquivGroup_eq_iff, one_smul]
  exact congrArg Subtype.val (congrFun circleCovering.isCoveringMap.monodromy_refl _)

/-- Windings add under concatenation of paths. -/
theorem circleWinding_comp {x y z : FundamentalGroupoid Circle} (γ : x ⟶ y) (δ : y ⟶ z) :
    circleWinding (γ ≫ δ) = circleWinding γ * circleWinding δ := by
  rw [circleWinding, IsQuotientCoveringMap.fiberEquivGroup_eq_iff, mul_smul, circleWinding_smul]
  have e : circleCovering.isCoveringMap.monodromy γ (circleLift x.as) =
      circleCovering.toPermFiber y.as (circleWinding γ) (circleLift y.as) :=
    Subtype.ext (circleWinding_smul γ).symm
  change (circleCovering.isCoveringMap.monodromy (γ.trans δ) (circleLift x.as) : ℝ) = _
  rw [IsCoveringMap.monodromy_trans_apply, e, circleCovering.monodromy_toPermFiber]
  rfl

/-- `2πℤ ≅ ℤ`, `2πm ↦ m`. -/
def circleDeckEquiv :
    Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) ≃* Multiplicative ℤ :=
  (((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * Real.pi)) fun m n h => by
    simpa [Real.pi_ne_zero] using h).trans
      (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom _))).symm).toMultiplicative

/-- The `GL_1(k[t, t⁻¹])`-local system on the circle with monodromy `t` (a path class
acts by `tᵐ`, `m` its winding number). -/
def circleLocSys (k : Type u) [Field k] :
    FundamentalGroupoid Circle ⥤ ActionCategory ((glOne k).obj (laurent k)) PUnit.{u + 1} where
  obj _ := ActionCategory.objEquiv _ _ PUnit.unit
  map γ := ⟨laurentMonodromy k (circleDeckEquiv (circleWinding γ)), rfl⟩
  map_id x := Subtype.ext (by
    change laurentMonodromy k (circleDeckEquiv (circleWinding (𝟙 x))) = 1
    rw [circleWinding_id, map_one, map_one])
  map_comp γ δ := Subtype.ext (by
    change laurentMonodromy k (circleDeckEquiv (circleWinding (γ ≫ δ))) =
      laurentMonodromy k (circleDeckEquiv (circleWinding δ)) *
        laurentMonodromy k (circleDeckEquiv (circleWinding γ))
    rw [circleWinding_comp, map_mul, mul_comm (circleDeckEquiv (circleWinding γ)), map_mul])

/-- Every winding is realised by a loop: `π₁(S¹, x) → 2πℤ` is onto. -/
theorem circleWinding_surjective (x : FundamentalGroupoid Circle) :
    Function.Surjective fun γ : x ⟶ x => circleWinding γ := by
  intro g
  obtain ⟨γ, hγ⟩ := circleCovering.fundamentalGroupToMulOpposite_surjective (circleLift x.as)
    (MulOpposite.op g)
  refine ⟨γ, ?_⟩
  change circleCovering.fiberEquivGroup (circleLift x.as)
    (circleCovering.isCoveringMap.monodromy γ (circleLift x.as)) = g
  rw [IsQuotientCoveringMap.fiberEquivGroup_eq_iff,
    ← circleCovering.unop_fundamentalGroupToMulOpposite_smul, hγ, MulOpposite.unop_op]

/-- Non-instance on a space: the rank-one local system on the circle `S¹` with monodromy `t`
over `k[t, t⁻¹]` is a point of `Loc_{GL_1}(S¹)(k[t, t⁻¹])` that is not of restricted variation. -/
theorem not_restrictedVariationLocalSystems_circle (k : Type u) [Field k] :
    ∃ F : (bettiLocalSystems (glOne k) Circle).obj (laurent k),
      ¬ restrictedVariationLocalSystems (glOne k) Circle (laurent k) F := by
  refine ⟨circleLocSys k, fun h => not_fg_span_laurentMonodromy k ?_⟩
  have hx := h k (𝟙 _) ⟨1⟩ ((1 : laurent k) ⊗ₜ (1 : k))
  refine hx.of_le (Submodule.span_mono (Set.range_subset_iff.2 fun m => ?_))
  obtain ⟨γ, hγ⟩ := circleWinding_surjective ⟨1⟩ (circleDeckEquiv.symm m)
  have hm : circleDeckEquiv (circleWinding γ) = m := by
    rw [show circleWinding γ = circleDeckEquiv.symm m from hγ, MulEquiv.apply_symm_apply]
  exact ⟨γ, congrArg (fun g : Multiplicative ℤ =>
    ((show LinearMap.GeneralLinearGroup (laurent k) (laurent k ⊗[k] k) from laurentMonodromy k g) :
      Module.End (laurent k) (laurent k ⊗[k] k)) ((1 : laurent k) ⊗ₜ (1 : k))) hm⟩

end AlgebraicGeometry.BettiSanity
