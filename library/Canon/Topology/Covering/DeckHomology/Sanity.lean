import Canon.Topology.Covering.DeckHomology
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Covering.MappingTorusCover
import Canon.Topology.InfiniteCyclicCovering

/-!
# Tests for the first homology as a module through a covering transformation

* `T` acts as the induced map, `T⁻¹` as the map of the inverse, integers as multiples;
* for an infinite cyclic covering the module is the Alexander module of the inverse monodromy;
* for a simply connected covering, as the line over the circle (the unknot), it is zero;
* for the mapping torus of `φ : F → F`, whose covering is `F × ℝ`, it is `H₁(F)` with `T` acting
  as `φ`;
* for the covering `S¹ × ℝ` of the torus the module is nonzero and `T` fixes the core;
* for the mapping torus of the quarter turn of the torus the two coordinate classes of the
  covering are carried one to the other, so
  `T` differs from `T⁻¹`, from the identity and from their negatives.
-/

namespace Homeomorph.DeckHomologySanity

open CategoryTheory AlgebraicTopology
open scoped LaurentPolynomial
open LaurentPolynomial

variable {E : Type} [TopologicalSpace E] {B : Type*} [TopologicalSpace B] {p : E → B}

/-- The functor `H₁(-; ℤ)` with the coefficients of the notion. -/
noncomputable abbrev H1 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- The variable acts as the map induced by the homeomorphism. -/
theorem T_one_smul (t : E ≃ₜ E) (h : IsInfiniteCyclicCovering p t) (x : DeckHomology t h) :
    (T 1 : ℤ[T;T⁻¹]) • x = (H1.map (TopCat.ofHom (t : C(E, E)))).hom x := by
  show (AddMonoidAlgebra.lift ℤ (Module.End ℤ ((singularChainComplexB ℤ E).homology 1)) ℤ
    ((Units.coeHom _).comp (zpowersHom _ (homologyAut t)))) (AddMonoidAlgebra.single 1 1) x = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp [homologyAut]
  rfl

/-- The inverse of the variable acts as the map induced by the inverse homeomorphism. -/
theorem T_neg_one_smul (t : E ≃ₜ E) (h : IsInfiniteCyclicCovering p t) (x : DeckHomology t h) :
    (T (-1) : ℤ[T;T⁻¹]) • x = (H1.map (TopCat.ofHom (t.symm : C(E, E)))).hom x := by
  let y : DeckHomology t h := (H1.map (TopCat.ofHom (t.symm : C(E, E)))).hom x
  have hy : (T 1 : ℤ[T;T⁻¹]) • y = x := by
    rw [T_one_smul t h]
    change (H1.map (TopCat.ofHom (t.symm : C(E, E))) ≫ H1.map (TopCat.ofHom (t : C(E, E)))).hom x = x
    rw [← H1.map_comp, show TopCat.ofHom (t.symm : C(E, E)) ≫ TopCat.ofHom (t : C(E, E)) =
      𝟙 (TopCat.of E) from by ext e; exact t.apply_symm_apply e, H1.map_id]
    rfl
  conv_lhs => rw [← hy, ← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

/-- On the class of a cycle the variable gives the class of the translated chain, as in the
the definition. -/
theorem T_one_smul_cycleClass (t : E ≃ₜ E) (h : IsInfiniteCyclicCovering p t)
    (c : (singularChainComplexB ℤ E).X 1)
    (hc : IsCycle ℤ (singularChainComplexB ℤ E) 1 c) (x : DeckHomology t h)
    (hx : x = cycleClass ℤ (singularChainComplexB ℤ E) 1 c) :
    (T 1 : ℤ[T;T⁻¹]) • x = cycleClass ℤ (singularChainComplexB ℤ E) 1
      (((singularChainMap ℤ (t : C(E, E))).f 1).hom c) := by
  subst hx
  exact (T_one_smul t h _).trans
    (homologyMap_cycleClass ℤ (singularChainMap ℤ (t : C(E, E))) 1 c hc)

/-- Constants act as integer multiples. -/
theorem C_smul (t : E ≃ₜ E) (h : IsInfiniteCyclicCovering p t) (n : ℤ) (x : DeckHomology t h) :
    (C n : ℤ[T;T⁻¹]) • x = n • x := by
  rw [show (C n : ℤ[T;T⁻¹]) = (n : ℤ[T;T⁻¹]) from map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) n,
    Int.cast_smul_eq_zsmul]

/-- Lifted integers are integers. -/
noncomputable def coeff : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

/-- For an infinite cyclic covering the module is the Alexander module of the inverse of the
monodromy of the generator, as for the complement of a knot. -/
theorem nonempty_linearEquiv_alexanderModule {X : Type} [TopologicalSpace X] {p : E → X}
    {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t) (e : E) :
    ∃ (ψ : FundamentalGroup X (p e) →* Multiplicative ℤ) (hψ : Function.Surjective ψ),
      (∀ γ : FundamentalGroup X (p e),
        (h.1.monodromy γ ⟨e, rfl⟩ : E) = (t ^ (-Multiplicative.toAdd (ψ γ))) e) ∧
      Nonempty (DeckHomology t h ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module ψ hψ) := by
  have := h.2.2.1
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ :=
    h.1.isAddQuotientCoveringMap_zpow h.2.1 h.2.2.2.1 fun n hn => h.2.2.2.2 n e (by
      rw [hn]; rfl)
  have hmap : (⟨fun y : E => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩ : C(E, E)) =
      (t : C(E, E)) :=
    ContinuousMap.ext fun y => congrArg (fun f : E ≃ₜ E => f y) (zpow_one t)
  refine ⟨(Hurewicz.monodromyInt hq e)⁻¹,
    Alexander.surjective_inv (Hurewicz.monodromyInt_surjective hq e), fun γ => ?_, ?_⟩
  · have h1 := (Hurewicz.monodromyInt_eq_iff hq e γ
      (Multiplicative.toAdd (Hurewicz.monodromyInt hq e γ))).1 rfl
    rw [MonoidHom.inv_apply, toAdd_inv, neg_neg]
    exact (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm
  · let η := (singularHomologyFunctor (ModuleCat ℤ) 1).mapIso coeff
    refine Alexander.nonempty_linearEquiv_module_of_homology_one hq e
      (η.app (TopCat.of E)).toLinearEquiv.toAddEquiv fun x => ?_
    rw [hmap]
    change (η.hom.app (TopCat.of E)).hom ((T 1 : ℤ[T;T⁻¹]) • x) = _
    rw [T_one_smul t h]
    exact congrArg (fun f => f.hom x) (η.hom.naturality (TopCat.ofHom (t : C(E, E))))

/-- A simply connected covering, such as the line over the circle, has the zero module. -/
theorem subsingleton_addRight
    (hcov : IsInfiniteCyclicCovering ((↑) : ℝ → AddCircle (1 : ℝ)) (Homeomorph.addRight (1 : ℝ))) :
    Subsingleton (DeckHomology (Homeomorph.addRight (1 : ℝ)) hcov) := by
  have h : Subsingleton (H1.obj (TopCat.of ℝ)) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (X := ℝ)
  unfold DeckHomology
  exact h

/-- Example.  The line over the circle is an infinite cyclic covering, so the last test applies. -/
theorem isInfiniteCyclicCovering_addRight :
    IsInfiniteCyclicCovering ((↑) : ℝ → AddCircle (1 : ℝ)) (Homeomorph.addRight (1 : ℝ)) :=
  ⟨AddCircle.isCoveringMap_coe 1, QuotientAddGroup.mk_surjective, inferInstance,
    AddCircle.coe_eq_coe_iff_exists_zpow_addRight 1, fun n x hx => by
      rw [Homeomorph.zpow_addRight_apply] at hx
      simpa using hx⟩

/-- The class of the circle has winding number `1`. -/
noncomputable def circleClass : H1.obj (TopCat.of Circle) :=
  (Hurewicz.circleHomologyOneEquiv (R := ℤ) ULift.moduleEquiv).symm 1

/-- The winding number. -/
noncomputable def winding (y : H1.obj (TopCat.of Circle)) : ℤ :=
  Hurewicz.circleHomologyOneEquiv (R := ℤ) ULift.moduleEquiv y

/-- A map circle → X → circle that is a power map has its exponent as winding number. -/
theorem winding_map {X : Type} [TopologicalSpace X] (i : C(Circle, X)) (q : C(X, Circle)) (n : ℤ)
    (hn : q.comp i = Circle.zpowMap n) :
    winding ((H1.map (TopCat.ofHom q)).hom ((H1.map (TopCat.ofHom i)).hom circleClass)) = n := by
  change winding ((H1.map (TopCat.ofHom i) ≫ H1.map (TopCat.ofHom q)).hom circleClass) = n
  rw [← H1.map_comp, show TopCat.ofHom i ≫ TopCat.ofHom q = TopCat.ofHom (q.comp i) from rfl, hn]
  refine (Hurewicz.circleHomologyOneEquiv_map_zpowMap _ n circleClass).trans ?_
  simp [circleClass]

/-- The covering transformation `(x, s) ↦ (φ x, s + 1)` of the covering `F × ℝ` of a
mapping torus. -/
noncomputable def torusShift {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F) : F × ℝ ≃ₜ F × ℝ :=
  φ.prodCongr (Homeomorph.addRight (1 : ℝ))

/-- The module of the infinite cyclic covering of a mapping torus. -/
noncomputable abbrev torusModule {F : Type} [TopologicalSpace F] [PathConnectedSpace F]
    (φ : F ≃ₜ F) : ModuleCat ℤ[T;T⁻¹] :=
  DeckHomology (torusShift φ) (MappingTorusB.isInfiniteCyclicCovering_mk φ)

/-- For a mapping torus the module is `H₁(F; ℤ)` with `T` acting as the monodromy; so it is
finitely generated over `ℤ` when `H₁(F; ℤ)` is. -/
theorem exists_addEquiv_mappingTorus {F : Type} [TopologicalSpace F] [PathConnectedSpace F]
    (φ : F ≃ₜ F) :
    ∃ Φ : torusModule φ ≃+ H1.obj (TopCat.of F),
      ∀ x, Φ ((T 1 : ℤ[T;T⁻¹]) • x) = (H1.map (TopCat.ofHom (φ : C(F, F)))).hom (Φ x) := by
  let π : C(F × ℝ, F) := ContinuousMap.fst
  let s : C(F, F × ℝ) := ⟨fun x => (x, 0), by fun_prop⟩
  have hsπ : H1.map (TopCat.ofHom π) ≫ H1.map (TopCat.ofHom s) = 𝟙 _ := by
    rw [← H1.map_comp, ← H1.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
      (f := TopCat.ofHom (s.comp π)) (g := TopCat.ofHom (ContinuousMap.id (F × ℝ)))
      ⟨{ toFun := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by simp [s, π]
         map_one_left := fun x => by simp }⟩
  have hπs : H1.map (TopCat.ofHom s) ≫ H1.map (TopCat.ofHom π) = 𝟙 _ := by
    rw [← H1.map_comp, ← H1.map_id]
    rfl
  let e : H1.obj (TopCat.of (F × ℝ)) ≅ H1.obj (TopCat.of F) := ⟨_, _, hsπ, hπs⟩
  refine ⟨e.toLinearEquiv.toAddEquiv, fun x => ?_⟩
  refine (congrArg e.toLinearEquiv.toAddEquiv
    (T_one_smul (torusShift φ) (MappingTorusB.isInfiniteCyclicCovering_mk φ) x)).trans ?_
  change
    (H1.map (TopCat.ofHom (torusShift φ : C(F × ℝ, F × ℝ))) ≫ H1.map (TopCat.ofHom π)).hom x =
    (H1.map (TopCat.ofHom π) ≫ H1.map (TopCat.ofHom (φ : C(F, F)))).hom x
  rw [← H1.map_comp, ← H1.map_comp]
  rfl

/-- The core class of the cylinder over a point of the line. -/
noncomputable def core : torusModule (Homeomorph.refl Circle) :=
  (H1.map (TopCat.ofHom (⟨fun z => (z, 0), by fun_prop⟩ : C(Circle, Circle × ℝ)))).hom circleClass

/-- On the covering `S¹ × ℝ` of the torus the module is nonzero. -/
theorem core_ne_zero : core ≠ 0 := by
  intro h
  have h1 := winding_map (⟨fun z => (z, 0), by fun_prop⟩ : C(Circle, Circle × ℝ))
    ContinuousMap.fst 1 (by ext z : 1; simp [Circle.zpowMap])
  rw [show (H1.map (TopCat.ofHom (⟨fun z => (z, 0), by fun_prop⟩ : C(Circle, Circle × ℝ)))).hom
    circleClass = 0 from h, map_zero] at h1
  exact zero_ne_one ((map_zero (Hurewicz.circleHomologyOneEquiv (R := ℤ) _)).symm.trans h1)

/-- The shift fixes the core, being homotopic to the identity. -/
theorem T_smul_core : (T 1 : ℤ[T;T⁻¹]) • core = core := by
  refine (T_one_smul (torusShift _) (MappingTorusB.isInfiniteCyclicCovering_mk (Homeomorph.refl Circle))
    core).trans ?_
  change (H1.map _ ≫ H1.map _).hom circleClass = (H1.map _).hom circleClass
  rw [← H1.map_comp]
  refine congrArg (fun f => ModuleCat.Hom.hom f circleClass)
    (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
      (f := TopCat.ofHom ((torusShift (Homeomorph.refl Circle) : C(Circle × ℝ, Circle × ℝ)).comp
        ⟨fun z => (z, 0), by fun_prop⟩))
      (g := TopCat.ofHom ⟨fun z => (z, 0), by fun_prop⟩) ?_)
  exact ⟨{ toFun := fun q => (q.2, 1 - (q.1 : ℝ))
           continuous_toFun := by fun_prop
           map_zero_left := fun z => by simp [torusShift]
           map_one_left := fun z => by simp }⟩

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)` of the torus. -/
noncomputable def quarter : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.prodComm Circle Circle).trans ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl _))

/-- The class of a coordinate circle of the torus at height zero. -/
noncomputable def coord (k : Fin 2) : torusModule quarter :=
  (H1.map (TopCat.ofHom ((⟨fun x => (x, 0), by fun_prop⟩ :
    C(Circle × Circle, (Circle × Circle) × ℝ)).comp (Torus.coordCircle k)))).hom circleClass

/-- The winding number in a coordinate. -/
noncomputable def windingOf (j : Fin 2) (x : torusModule quarter) : ℤ :=
  winding ((H1.map (TopCat.ofHom ((Torus.coordProj j).comp
    (ContinuousMap.fst : C((Circle × Circle) × ℝ, Circle × Circle))))).hom x)

/-- The coordinate classes are independent. -/
theorem windingOf_coord (j k : Fin 2) : windingOf j (coord k) = if j = k then 1 else 0 :=
  winding_map _ _ _ (by ext z : 1; fin_cases j <;> fin_cases k <;>
    simp [Torus.coordProj, Torus.coordCircle, Circle.zpowMap])

/-- In the covering of the mapping torus of the quarter turn `T` carries the first coordinate
class to the second. -/
theorem windingOf_T_smul_coord_zero (j : Fin 2) :
    windingOf j ((T 1 : ℤ[T;T⁻¹]) • coord 0) = if j = 1 then 1 else 0 := by
  refine (congrArg (windingOf j)
    (T_one_smul (torusShift quarter) (MappingTorusB.isInfiniteCyclicCovering_mk quarter) _)).trans ?_
  change winding ((H1.map (TopCat.ofHom (torusShift quarter :
      C((Circle × Circle) × ℝ, (Circle × Circle) × ℝ))) ≫
    H1.map (TopCat.ofHom ((Torus.coordProj j).comp ContinuousMap.fst))).hom _) = _
  rw [← H1.map_comp]
  exact winding_map _ ((Torus.coordProj j).comp
      ((ContinuousMap.fst : C((Circle × Circle) × ℝ, Circle × Circle)).comp
        (torusShift quarter : C((Circle × Circle) × ℝ, (Circle × Circle) × ℝ)))) _
    (by ext z : 1; fin_cases j <;>
      simp [Torus.coordProj, Torus.coordCircle, Circle.zpowMap, quarter, torusShift])

end Homeomorph.DeckHomologySanity
