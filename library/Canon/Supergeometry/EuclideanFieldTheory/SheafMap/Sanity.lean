/-
Tests for smooth maps from supermanifolds to manifolds.
-/
import Canon.Lemmas.Checks.Supergeometry.GlobalFunctions
import Canon.Lemmas.Checks.Supergeometry.SheafMaps
import Canon.Lemmas.Supergeometry.DomainPoints
import Canon.Lemmas.Supergeometry.LineMaps
import Canon.Lemmas.Supergeometry.SheafMaps
import Canon.Lemmas.Supergeometry.Values
import Canon.Supergeometry.EuclideanFieldTheory.SheafMap

/-!
# Tests for smooth maps from supermanifolds to manifolds

The pullback of a function has the value of the function at the image point.  The maps to a
manifold are the homomorphisms from its smooth functions to the even functions on the supermanifold,
those to the line are the even functions, and the maps from `S × ℝ^{0|1}` are the families over `S`
of maps from `ℝ^{0|1}`.  The maps of an open set of `ℝ^p`, as a supermanifold, are the smooth maps.
-/

namespace Supermanifold.SheafMapTests

open TopologicalSpace
open scoped Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {M S : Supermanifold.{u}}

/-- The value of the pullback of a function at a point is that of the function at its image. -/
theorem evalAt_pullback (u : SheafMap I X M) {V : Opens X} (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯)
    (y : Opens.comap u.toContinuousMap V) :
    M.evalAt y (u.pullback V f) = f ⟨u.toContinuousMap y.1, y.2⟩ := by
  by_contra hne
  let r : ℝ := M.evalAt y (u.pullback V f)
  let W : Opens X := ⟨Subtype.val '' {x : V | f x ≠ r}, V.2.isOpenMap_subtype_val _
    (isOpen_ne_fun f.contMDiff.continuous continuous_const)⟩
  have hW : W ≤ V := by rintro _ ⟨x, -, rfl⟩; exact x.2
  let k : C^∞⟮I, W; 𝓘(ℝ), ℝ⟯ := restrictFunction I hW f - algebraMap ℝ _ r
  have hk (x : W) : k x ≠ 0 := by
    obtain ⟨_, x, hx, rfl⟩ := x
    exact sub_ne_zero.2 hx
  have hu : IsUnit k := IsUnit.of_mul_eq_one (⟨fun x => (k x)⁻¹, k.contMDiff.inv₀ hk⟩ :
    C^∞⟮I, W; 𝓘(ℝ), ℝ⟯) (ContMDiffMap.ext fun x => mul_inv_cancel₀ (hk x))
  refine evalAt_ne_zero (hu.map (u.pullback W))
    (⟨y.1, ⟨_, y.2⟩, Ne.symm hne, rfl⟩ : Opens.comap u.toContinuousMap W) ?_
  rw [map_sub, u.pullback_restrict, map_sub, evalAt_restrict, AlgHom.commutes, AlgHom.commutes]
  exact sub_self r

/-- The functions that are pulled back are even: no map from `S × ℝ^{0|1}` to the line has the
coordinate `θ`. -/
theorem pullback_ne_theta {S : Supermanifold.{0}} [Nonempty S.space]
    (u : SheafMap 𝓘(ℝ) ℝ (oddLine S)) (f : C^∞⟮𝓘(ℝ), (⊤ : Opens ℝ); 𝓘(ℝ), ℝ⟯) :
    u.pullback ⊤ f ≠ oddTheta _ := fun h => by
  obtain ⟨s⟩ := ‹Nonempty S.space›
  let y : Opens.comap u.toContinuousMap ⊤ := ⟨s, trivial⟩
  have k : S.evalAt y 1 = S.evalAt y (-1) :=
    congrArg (fun x => S.evalAt y (SuperCommAlgebra.ThetaPair.coeff x))
      ((h.symm.trans (u.parity_pullback ⊤ f).symm).trans ((congrArg _ h).trans (oddTheta_mem _)))
  rw [map_neg, map_one] at k
  norm_num at k

/-- The maps `S × ℝ^{0|1} → X` are the families over `S` of maps `ℝ^{0|1} → X`. -/
theorem bijective_ofOddPath :
    Function.Bijective (SheafMap.ofOddPath : OddPath I X S → SheafMap I X (oddLine S)) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun u => ⟨u.toContinuousMap, u.pullback, u.parity_pullback, u.pullback_restrict⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- The maps to a manifold are the homomorphisms from its smooth functions to the even functions. -/
theorem bijective_toGlobal [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] :
    Function.Bijective (SheafMap.toGlobal : SheafMap I X M → MapToManifold I X M) :=
  SheafMap.toGlobal_bijective

/-- **The maps to the line are the even functions**: each is the pullback of the coordinate by
exactly one map. -/
theorem existsUnique_pullback_coord {S : Supermanifold.{0}} (a : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) :
    ∃! u : SheafMap 𝓘(ℝ) ℝ S, u.toGlobal.pullback lineCoord = a := by
  obtain ⟨u, hu⟩ := bijective_toGlobal.2 (LineWitness.toLine a ha)
  refine ⟨u, (congrArg (·.pullback lineCoord) hu).trans (smoothEval_lineCoord a), fun v hv =>
    bijective_toGlobal.1 (Eq.trans (MapToManifold.ext ?_) hu.symm)⟩
  exact (eq_smoothEval _).trans (congrArg smoothEval hv)

/-- A map of `ℝ^{0|2}` to the line, given by a point and an odd tangent vector, under which the
coordinate pulls back to `x + θ η`. -/
theorem pullback_tangent (x : ℝ) :
    (SheafMap.ofOddPath (OddPath.tangent x)).pullback ⊤ ⟨Subtype.val, contMDiff_subtype_val⟩ =
      SuperCommAlgebra.ThetaPair.mk
        (A := oddPoint.functions (Opens.comap (OddPath.tangent x).toContinuousMap ⊤))
        (algebraMap ℝ _ x) (oddCoord _) := by
  have h : extendZero (V := (⊤ : Opens ℝ)) Subtype.val = id := funext fun t => by
    simp [extendZero, valueAt]
  let A := oddPoint.functions (Opens.comap (OddPath.tangent x).toContinuousMap ⊤)
  exact SuperCommAlgebra.ThetaPair.ext (congrArg (algebraMap ℝ A) (congrFun h x))
    ((congrArg (· • (oddCoord _ : A)) ((congrArg (deriv · x) h).trans (deriv_id x))).trans
      (one_smul ℝ (oddCoord _ : A)))

/-- On global functions the composites are those of the maps given by global functions. -/
theorem toGlobal_comp_push {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
    [SecondCountableTopology X] [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space Y]
    [SecondCountableTopology Y] (u : SheafMap I X M) (f : Hom S M) (g : C^∞⟮I, X; J, Y⟯) :
    (u.comp f).toGlobal = u.toGlobal.comp f ∧ (u.push g).toGlobal = u.toGlobal.push g := by
  refine ⟨MapToManifold.ext (AlgHom.ext fun a => ?_), rfl⟩
  refine Eq.symm ((congrArg (S.restrict _) (f.pullback_restrict _
    (u.pullback ⊤ (OddPath.toTop a)))).trans ?_)
  exact S.restrict_restrict _ _ _

end Supermanifold.SheafMapTests

namespace Supplements.SheafMapTests

open Supermanifold TopologicalSpace
open scoped Manifold ContDiff

/-- **The maps to the line are the even functions**: for each even function `a` there is exactly one
map to the line along which the identity function of the line pulls back to `a`. -/
theorem existsUnique_pullback_id {S : Supermanifold.{0}} (a : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) :
    ∃! u : SheafMap 𝓘(ℝ) ℝ S, u.pullback ⊤ ⟨Subtype.val, contMDiff_subtype_val⟩ = a := by
  have key (u : SheafMap 𝓘(ℝ) ℝ S) : u.toGlobal.pullback lineCoord =
      u.pullback ⊤ ⟨Subtype.val, contMDiff_subtype_val⟩ := S.restrict_refl _ _
  obtain ⟨u, hu, h⟩ := Supermanifold.SheafMapTests.existsUnique_pullback_coord a ha
  exact ⟨u, (key u).symm.trans hu, fun v hv => h v ((key v).trans hv)⟩

/-- **The maps of ordinary manifolds are the smooth maps**: the maps to `X` of an open set `W` of
`ℝ^p`, as a supermanifold with at most one odd coordinate, are the smooth maps `W → X` of manifolds,
with the same values. -/
theorem exists_equiv_contMDiffMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X] {p q : ℕ} (hq : q ≤ 1)
    (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ e : SheafMap I X (superDomain p q W) ≃ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; I, X⟯,
      ∀ (u : SheafMap I X (superDomain p q W)) (x : W), e u x = u.toContinuousMap x := by
  obtain ⟨e, he⟩ := Checks.GlobalFunctions.exists_equiv_contMDiffMap (I := I) (X := X) hq W
  refine ⟨(Equiv.ofBijective _ SheafMap.toGlobal_bijective).trans e, fun u x =>
    Checks.eq_of_forall_apply_eq (I := I) fun f => ?_⟩
  have h₁ := congrArg ExteriorAlgebra.algebraMapInv (he u.toGlobal f x)
  have h₂ := Supermanifold.SheafMapTests.evalAt_pullback u (V := ⊤) (OddPath.toTop f) ⟨x, trivial⟩
  have h₃ : (superDomain p q W).evalAt (U := ⊤) ⟨x, trivial⟩ (u.toGlobal.pullback f) =
      f (u.toContinuousMap x) := (evalAt_restrict le_rfl _ _).trans h₂
  exact ((ExteriorAlgebra.algebraMap_leftInverse _ _).symm.trans h₁.symm).trans
    ((evalAt_superDomain (V := ⊤) ⟨x, trivial⟩ _).symm.trans h₃)

end Supplements.SheafMapTests
