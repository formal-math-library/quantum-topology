import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.ManifoldSpinStructure

/-!
# Classes of closed curves in first homology

Homotopic closed curves have the same class in singular homology, and the classes of closed curves
generate the first singular homology of any space, connected or not.

## Main results

* `Canon.closedCurveClass_eq_of_homotopic`
* `Canon.closure_range_closedCurveClass`
* `Canon.addMonoidHom_ext_closedCurveClass`
-/

noncomputable section

open CategoryTheory Limits Set Topology
open scoped unitInterval Simplicial Real

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The class of a closed curve is the image of the class of the circle. -/
theorem closedCurveClass_eq_map (γ : C(Circle, X)) :
    closedCurveClass γ =
      singularHomologyMap 1 γ (closedCurveClass (ContinuousMap.id Circle)) := by
  rw [singularHomologyMap_closedCurveClass, ContinuousMap.comp_id]

/-- Homotopic closed curves have the same class. -/
theorem closedCurveClass_eq_of_homotopic {γ δ : C(Circle, X)} (h : γ.Homotopic δ) :
    closedCurveClass γ = closedCurveClass δ := by
  rw [closedCurveClass_eq_map γ, closedCurveClass_eq_map δ,
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic h]

/-- Every loop runs once along a closed curve. -/
theorem exists_closedCurve_eq {a : X} (p : Path a a) :
    ∃ γ : C(Circle, X), ∀ t, γ (circlePath t) = p t := by
  have hs : Function.Surjective circlePath := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨⟨Int.fract (s / (2 * π)), (Int.fract_nonneg _), (Int.fract_lt_one _).le⟩, ?_⟩
    show Circle.exp (2 * π * Int.fract (s / (2 * π))) = _
    refine Circle.exp_eq_exp.2 ⟨-⌊s / (2 * π)⌋, ?_⟩
    push_cast
    rw [Int.fract]
    field_simp
    ring
  have hq : IsQuotientMap circlePath :=
    circlePath.continuous.isClosedMap.isQuotientMap circlePath.continuous hs
  have hf : Function.FactorsThrough p circlePath := by
    intro s t h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have hst : (s : ℝ) = t + n := by
      have := Real.two_pi_pos
      nlinarith
    have h1 : -1 ≤ n ∧ n ≤ 1 := by
      have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
      have ha : ((-1 : ℤ) : ℝ) ≤ n := by push_cast; linarith
      have hb : (n : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨Int.cast_le.1 ha, Int.cast_le.1 hb⟩
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at hst
      obtain rfl : s = 0 := Subtype.ext
        (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
      obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by simp at hst; linarith)
      rw [p.source, p.target]
    · exact congrArg p (Subtype.ext (by simpa using hst))
    · push_cast at hst
      obtain rfl : t = 0 := Subtype.ext
        (show (t : ℝ) = 0 by linarith [t.2.1, s.2.2])
      obtain rfl : s = 1 := Subtype.ext (show (s : ℝ) = 1 by simpa using hst)
      rw [p.source, p.target]
  exact ⟨(hq.lift (f := circlePath.toContinuousMap) p.toContinuousMap hf),
    fun t => DFunLike.congr_fun (hq.lift_comp (f := circlePath.toContinuousMap) p.toContinuousMap
      hf) t⟩

/-- A periodic curve is a loop on the circle. -/
theorem exists_circleMap_of_periodic {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f 1) : ∃ γ : C(Circle, X), ∀ t, γ (Circle.exp (2 * π * t)) = f t := by
  obtain ⟨γ, hγ⟩ := exists_closedCurve_eq
    ({ toFun := fun t => f t
       continuous_toFun := hf.comp continuous_subtype_val
       source' := rfl
       target' := by simpa using hp 0 } : Path (f 0) (f 0))
  refine ⟨γ, fun t => ?_⟩
  have h : Circle.exp (2 * π * t) = Circle.exp (2 * π * Int.fract t) :=
    Circle.exp_eq_exp.2 ⟨⌊t⌋, by rw [Int.fract]; ring⟩
  rw [h, show f t = f (Int.fract t) from (hp.sub_int_mul_eq ⌊t⌋).symm.trans
    (by rw [Int.fract, mul_one])]
  exact hγ ⟨_, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

open Hurewicz

/-- The class of a path does not see a renaming of its source. -/
private theorem pathClass_cast {a a' b : X} (r : Path a b) (h : a' = a) :
    pathClass (r.cast h rfl) = pathClass r := by
  subst h
  rfl

/-- The class of a path between points joined to one base point, closed up. -/
private theorem pathClass_closedUp {x y r r' : X} (p : Path x y) (u : Path r x) (v : Path r' y)
    (h : r = r') :
    pathClass ((u.trans p).trans (v.cast h rfl).symm) =
      pathClass p - (pathClass v - pathClass u) := by
  rw [pathClass_trans, pathClass_trans, pathClass_symm, pathClass_cast]
  abel

/-- The class of a closed curve, in chains modulo boundaries. -/
private theorem homologyι_closedCurveClass (γ : C(Circle, X)) :
    ((singularChainComplex X).homologyι 1).hom (closedCurveClass γ) =
      class' (pathSimplex (circlePath.map γ.continuous)) := by
  have e := congrArg (fun g => g.hom (abelianizedClass (curveClass γ))) (toHomology_ι (γ 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  exact e

/-- The class of a loop is that of a closed curve. -/
private theorem exists_homologyι_eq_pathClass {a : X} (p : Path a a) :
    ∃ γ : C(Circle, X),
      ((singularChainComplex X).homologyι 1).hom (closedCurveClass γ) = pathClass p := by
  obtain ⟨γ, hγ⟩ := exists_closedCurve_eq p
  refine ⟨γ, (homologyι_closedCurveClass γ).trans ?_⟩
  exact congrArg class' (ContinuousMap.ext fun t => hγ _)

/-- The classes of closed curves generate the first homology. -/
theorem closure_range_closedCurveClass :
    AddSubgroup.closure (range (closedCurveClass (X := X))) = ⊤ := by
  classical
  set ι := ((singularChainComplex X).homologyι 1).hom with hι
  set S : AddSubgroup ((singularChainComplex X).opcycles 1) :=
    (AddSubgroup.closure (range (closedCurveClass (X := X)))).map ι.toAddMonoidHom with hS
  let rep : X → X := fun x => Quotient.out (Quotient.mk (pathSetoid X) x)
  have hrep : ∀ x, Joined (rep x) x := fun x => Quotient.mk_out (s := pathSetoid X) x
  have hrepeq : ∀ {x y : X}, Joined x y → rep x = rep y := fun h =>
    congrArg Quotient.out (Quotient.sound (s := pathSetoid X) h)
  let q : ∀ x, (singularChainComplex X).opcycles 1 := fun x => pathClass (hrep x).somePath
  let B : (singularChainComplex X).X 0 ⟶ (singularChainComplex X).opcycles 1 :=
    Sigma.desc fun x => elementHom
      (q ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌) x (stdSimplex.vertex 0)))
  have hB : ∀ x, B.hom (pointChain x) = q x := fun x => by
    have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (simplex (ContinuousMap.const _ x)) ≫ B = _ := Sigma.ι_desc _ _
    have h := (congrArg (fun g => g.hom (1 : ℤ)) e).trans (elementHom_one _)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    refine h.trans ?_
    simp only [simplex]
    rw [Equiv.apply_symm_apply]
    rfl
  have hloop : ∀ {a : X} (p : Path a a), pathClass p ∈ S := fun {a} p => by
    obtain ⟨γ, hγ⟩ := exists_homologyι_eq_pathClass p
    exact ⟨closedCurveClass γ, AddSubgroup.subset_closure ⟨γ, rfl⟩, hγ⟩
  let d := ((singularChainComplex X).fromOpcycles 1 0).hom
  have hsimplex : ∀ f : C(stdSimplex ℝ (Fin 2), X), class' f - B.hom (d (class' f)) ∈ S :=
    fun f => by
    set p : Path (f (stdSimplex.vertex 0)) (f (stdSimplex.vertex 1)) :=
      ⟨f.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, _)),
        congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
          stdSimplexHomeomorphUnitInterval_zero.symm),
        congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
          stdSimplexHomeomorphUnitInterval_one.symm)⟩
    have hp : pathClass p = class' f := congrArg class'
      (ContinuousMap.ext fun s => congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_apply s))
    rw [show d (class' f) = _ from fromOpcycles_class' f, map_sub, hB, hB, ← hp]
    rw [← pathClass_closedUp p (hrep _).somePath (hrep _).somePath (hrepeq ⟨p⟩)]
    exact hloop _
  let π' : (singularChainComplex X).opcycles 1 →+ _ := QuotientAddGroup.mk' S
  let Φ : (singularChainComplex X).X 1 →+ _ :=
    π'.comp (AddMonoidHom.id _ - B.hom.toAddMonoidHom.comp d.toAddMonoidHom) |>.comp
      ((singularChainComplex X).pOpcycles 1).hom.toAddMonoidHom
  have hall : ∀ c, ((singularChainComplex X).pOpcycles 1).hom c -
      B.hom (d (((singularChainComplex X).pOpcycles 1).hom c)) ∈ S := by
    intro c
    suffices Φ c = 0 from (QuotientAddGroup.eq_zero_iff _).1 this
    let Φ' : (singularChainComplex X).X 1 ⟶
        ModuleCat.of ℤ ((singularChainComplex X).opcycles 1 ⧸ S) :=
      ModuleCat.ofHom
        { toFun := Φ
          map_add' := map_add _
          map_smul' := fun n a => ((congrArg Φ (int_smul_eq_zsmul _ n a)).trans
            (map_zsmul Φ n a)).trans (int_smul_eq_zsmul _ n (Φ a)).symm }
    have key : Φ' = 0 := by
      refine SSet.chainComplex_hom_ext fun x => ?_
      obtain ⟨f, rfl⟩ : ∃ f : C(stdSimplex ℝ (Fin 2), X), simplex f = x :=
        ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm.surjective x
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact (QuotientAddGroup.eq_zero_iff _).2 (hsimplex f)
    exact congrArg (fun g => g.hom c) key
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplex X).pOpcycles 1)) (ι z)
  have hd : d (ι z) = 0 := by
    exact congrArg (fun g => g.hom z)
      ((singularChainComplex X).homologyι_comp_fromOpcycles 1 0)
  have h := hall c
  rw [hc, hd, map_zero, sub_zero] at h
  obtain ⟨w, hw, hwz⟩ := h
  rwa [← (ModuleCat.mono_iff_injective ((singularChainComplex X).homologyι 1)).1 inferInstance hwz]

/-- A homomorphism out of the first homology is determined by its values on closed curves. -/
theorem addMonoidHom_ext_closedCurveClass {A : Type*} [AddCommGroup A]
    {φ ψ : singularHomology 1 X →+ A}
    (h : ∀ γ : C(Circle, X), φ (closedCurveClass γ) = ψ (closedCurveClass γ)) : φ = ψ :=
  AddMonoidHom.eq_of_eqOn_dense closure_range_closedCurveClass (by
    rintro _ ⟨γ, rfl⟩
    exact h γ)

end Canon

end
