/-
Tests of first cohomology classes as functions on loops.
-/
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.RelativeModular.Spherical.ClassOnLoops
import Canon.RelativeModular.Spherical.HTriangulation.Sanity

/-!
# Tests of first cohomology classes as functions on loops

* The value on a loop is the Kronecker pairing with its homology class, and on every space the
  functions on loops are exactly the classes: this is the identification of `H¹(X; A)` with
  `Hom(H₁(X; ℤ), A)` by the universal coefficient theorem.
* A class with coefficients in `ℂ/2ℤ` is integral exactly when some cocycle of the class has its
  values in `ℤ/2ℤ`. On the circle it is so exactly when its value on the circle is in `ℤ/2ℤ`.
* On the circle the class given by `a` has the value `n a` on a loop which runs `n` times around,
  and the class of a map to the circle counts the turns of the map along a loop.
* On an H-triangulation the values of a cocycle on the edges are a colouring that represents its
  class. For eight tetrahedra with a map to the circle these are the differences of the heights.
-/

noncomputable section

namespace RelativeModular.OnLoopsSanity

open AlgebraicTopology FundamentalGroup SingularCochain SingularSimplex SpineCalculus TuraevViro

universe u v

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- A singular cocycle satisfies the cocycle law of the first degree. -/
theorem mem_oneCocycles (c : singularCocyclesB ℤ X A 1) :
    (c : singularCochain X A 1) ∈ oneCocycles X A :=
  (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X A).le c.2)

/-- An additive, homotopy invariant function on paths is a singular cocycle. -/
theorem exists_cocycle (ψ : PathCocycle X A) : ∃ c : singularCocyclesB ℤ X A 1,
    ∀ {x y : X} (γ : Path x y), (c : singularCochain X A 1) (ofPath γ) = ψ.toFun γ := by
  have h : ∀ {x y : X} (γ : Path x y), ψ.toFun (edgePath (ofPath γ)) = ψ.toFun γ := fun γ =>
    ψ.apply_congr _ _ fun t => by
      change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
      rw [toMap_ofPath]
      congr 1
  refine ⟨⟨fun e => ψ.toFun (edgePath e), (singularCocycles_one_eq ℤ X A).ge
    ((mem_oneCocyclesSubmodule ℤ).2 fun s => ?_)⟩, h⟩
  rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl), h, h, h,
    ψ.homotopic (stdEdge_homotopic.map (toMap s)), Path.map_trans, ψ.trans]
  abel

section Coefficients

/-- Property. The value on a loop is the Kronecker pairing with the homology class of the loop. -/
theorem onLoops_eq_kronecker (φ : singularCohomologyB ℤ X A 1) {x : X} (γ : Path x x) :
    (onLoops φ).toFun γ = singularCohomologyB.kronecker ℤ X A 1 φ
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
        (Additive.ofMul (fromPath (.mk γ)))) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
  obtain ⟨z, hz, hk⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ φ γ
  refine hk.symm.trans (congrArg (singularCohomologyB.kronecker ℤ X A 1 _) ?_)
  have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hι (.trans ?_ (Hurewicz.homologyι_loopClass_mk (R := ℤ)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) γ).symm)
  have e := congrArg (fun f => f.hom z) ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homology_π_ι 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [e, hz, show Hurewicz.pathSimplex γ = ofPath γ from ext_toMap fun s => by
    rw [toMap_ofPath]; rfl]
  rfl

/-- Property. A class with the value zero on every loop is zero. -/
theorem eq_zero_of_forall_loop (φ : singularCohomologyB ℤ X A 1)
    (h : ∀ (x : X) (γ : Path x x), (onLoops φ).toFun γ = 0) : φ = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  exact (singularCoboundaries_one_eq ℤ X A).ge
    (mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨c.1, mem_oneCocycles c⟩ h)

/-- Property. On every space the functions on loops are exactly the classes of the first
cohomology: each comes from one class. -/
theorem bijective_onLoops :
    Function.Bijective (onLoops : singularCohomologyB ℤ X A 1 → FirstCohomologyClass X A) := by
  refine ⟨fun φ φ' h => sub_eq_zero.1 (eq_zero_of_forall_loop _ fun x γ => ?_), fun ω => ?_⟩
  · exact (map_sub (singularCohomologyB.evalLoop ℤ A γ) φ φ').trans
      (sub_eq_zero.2 (congrArg (fun ω : FirstCohomologyClass X A => ω.toFun γ) h))
  · obtain ⟨ψ, rfl⟩ := PathCocycle.exists_toClass_eq ω
    obtain ⟨c, hc⟩ := exists_cocycle ψ
    exact ⟨Submodule.Quotient.mk c, firstCohomologyClass_ext fun γ => hc γ⟩

/-- Property. The values of a sum of classes are the sums of their values. -/
theorem onLoops_add (φ ψ : singularCohomologyB ℤ X A 1) {x : X} (γ : Path x x) :
    (onLoops (φ + ψ)).toFun γ = (onLoops φ).toFun γ + (onLoops ψ).toFun γ :=
  map_add _ _ _

/-- Property. The values on loops lie in a subgroup exactly when some cocycle of the class has all
its values there. -/
theorem forall_onLoops_mem_iff (B : AddSubgroup A) (φ : singularCohomologyB ℤ X A 1) :
    (∀ (x : X) (γ : Path x x), (onLoops φ).toFun γ ∈ B) ↔
      ∃ c : singularCocyclesB ℤ X A 1, (∀ e, (c : singularCochain X A 1) e ∈ B) ∧
        Submodule.Quotient.mk c = φ := by
  constructor
  · intro h
    let ω : FirstCohomologyClass X B :=
      { toFun := fun γ => ⟨(onLoops φ).toFun γ, h _ γ⟩
        homotopic := fun hγ => Subtype.ext ((onLoops φ).homotopic hγ)
        trans := fun γ γ' => Subtype.ext ((onLoops φ).trans γ γ')
        conj := fun p γ => Subtype.ext ((onLoops φ).conj p γ) }
    obtain ⟨ψ, hψ⟩ := PathCocycle.exists_toClass_eq ω
    obtain ⟨c, hc⟩ := exists_cocycle (X := X) (A := A)
      ⟨fun γ => (ψ.toFun γ : A), fun hγ => congrArg Subtype.val (ψ.homotopic hγ),
        fun γ γ' => congrArg Subtype.val (ψ.trans γ γ')⟩
    refine ⟨c, fun e => ?_, bijective_onLoops.1 (firstCohomologyClass_ext fun {x} γ => ?_)⟩
    · rw [← ofPath_edgePath e, hc]
      exact SetLike.coe_mem _
    · exact (hc γ).trans (congrArg (fun ω : FirstCohomologyClass X B => (ω.toFun γ : A)) hψ)
  · rintro ⟨c, hc, rfl⟩ x γ
    exact hc _

/-- Property. A class in `H¹(X; ℂ/2ℤ)` is integral exactly when some cocycle of the class has its
values in `ℤ/2ℤ`. -/
theorem isIntegral_onLoops_iff
    (φ : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    (onLoops φ).IsIntegral ↔
      ∃ c : singularCocyclesB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
        (∀ e, ∃ n : ℤ, ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
          (c : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) e) ∧
          Submodule.Quotient.mk c = φ :=
  forall_onLoops_mem_iff ((QuotientAddGroup.mk' _).comp (Int.castAddHom ℂ)).range φ

end Coefficients

section Values

/-- Value. On a simply connected space every class has the value zero on every loop. -/
theorem onLoops_eq_zero [SimplyConnectedSpace X] (φ : singularCohomologyB ℤ X A 1) {x : X}
    (γ : Path x x) : (onLoops φ).toFun γ = 0 := by
  rw [@Subsingleton.elim _ (subsingleton_singularCohomology_one ℤ X A) φ 0]
  exact map_zero _

/-- Value. The class of the circle given by `a` under `H¹(S¹; A) = A` has the value `n a` on every
loop with a continuous angle that grows by `2 π n`. -/
theorem onLoops_circle (a : A) {z : Circle} (γ : Path z z) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (n : ℤ) (h : Γ 1 = Γ 0 + n * (2 * Real.pi)) :
    (onLoops ((singularCohomologyOneCircle ℤ A).symm a)).toFun γ = n • a := by
  have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff γ Γ hΓ n).2 h
  let p : Path z (Circle.exp 0) := PathConnectedSpace.somePath _ _
  have h2 := Circle.fundamentalGroupEquiv_mulEquivOfPath p (fromPath (.mk γ))
  rw [h1, ← MulEquiv.eq_symm_apply] at h2
  refine (singularCohomologyB.evalLoop_eq_equivHom (Circle.exp 0) _ γ p).trans ?_
  rw [h2, ← mul_one n, ← smul_eq_mul, ofAdd_zsmul, map_zpow, ofMul_zpow, map_zsmul,
    ← singularCohomologyOneCircle_apply, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Example and non-example. The class of the circle given by `a` in `ℂ/2ℤ` is integral exactly
when `a` lies in `ℤ/2ℤ`. -/
theorem isIntegral_circle_iff (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (onLoops ((singularCohomologyOneCircle ℤ _).symm a)).IsIntegral ↔
      ∃ n : ℤ, ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = a := by
  constructor
  · intro h
    have := h _ (Circle.loop 0 1)
    rw [onLoops_circle a (Circle.loop 0 1) ⟨fun t => 0 + (1 : ℤ) * t * (2 * Real.pi), by fun_prop⟩
      (fun _ => rfl) 1 (by simp), one_zsmul] at this
    exact this
  · intro ha z γ
    obtain ⟨Γ, hΓ⟩ := Circle.exists_angle (.id Circle) γ
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (Γ 1) = Circle.exp (Γ 0) by rw [hΓ, hΓ, γ.source, γ.target])
    rw [onLoops_circle a γ Γ hΓ n hn]
    exact AddSubgroup.zsmul_mem
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))).comp (Int.castAddHom ℂ)).range ha n

/-- Value. The class of a map to the circle, pulled back from the class `1` of the circle, counts
the turns of the map along a loop. -/
theorem onLoops_map_circle {X : Type} [TopologicalSpace X] (ℓ : C(X, Circle)) :
    onLoops (singularCohomologyB.map ℤ ℝ 1 ℓ ((singularCohomologyOneCircle ℤ ℝ).symm 1)) =
      Circle.displacementClass ℓ := by
  refine firstCohomologyClass_ext fun {x} γ => ?_
  obtain ⟨Γ, hΓ⟩ := Circle.exists_angle ℓ γ
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (Γ 1) = Circle.exp (Γ 0) by rw [hΓ, hΓ, γ.source, γ.target])
  rw [onLoops_map]
  refine (onLoops_circle (1 : ℝ) (γ.map ℓ.continuous) Γ hΓ n hn).trans ?_
  change _ = Circle.displacement ℓ γ
  rw [Circle.displacement_eq ℓ γ Γ hΓ, hn, zsmul_one]
  field_simp
  ring

end Values

section Triangulation

/-- Property. On an H-triangulation the values of a cocycle on the edges are a colouring, and it
represents the class of the cocycle. -/
theorem exists_colouring_represents {L : Set X} (H : HTriangulation X L)
    (c : singularCocyclesB ℤ X A 1) :
    ∃ Φ : H.Colouring A, Φ.Represents (onLoops (Submodule.Quotient.mk c)) ∧
      ∀ (t : H.tri.Tet) (a b : Fin 4) {x y : X} (γ : Path x y),
        (∀ s : unitInterval, ∃ p : TuraevViro.truncatedTetrahedron (H.tri.ideal t),
          (p : Fin 4 → ℝ) = (1 - (s : ℝ)) • Pi.single a 1 + (s : ℝ) • Pi.single b 1 ∧
            H.tri.tetrahedronMap t p = γ s) →
          Φ.value t a b = (c : singularCochain X A 1) (ofPath γ) := by
  let ψ : PathCocycle X A := ⟨fun γ => (c : singularCochain X A 1) (ofPath γ),
    map_ofPath_eq_of_homotopic (mem_oneCocycles c), map_ofPath_trans (mem_oneCocycles c)⟩
  exact ⟨cocycleColouring H ψ, cocycleColouring_represents H rfl, fun t a b x y γ hγ =>
    (ψ.apply_congr γ _ (apply_eq_edgePath H.tri H.quasiRegular.1 hγ)).symm⟩

/-- Example. The differences of the heights on the edges of the eight tetrahedra represent the
class of their map to the circle. -/
theorem eightColouring_represents_onLoops :
    (HTriangulationSanity.eightColouring ℝ).Represents (onLoops
      (singularCohomologyB.map ℤ ℝ 1 eightAngle ((singularCohomologyOneCircle ℤ ℝ).symm 1))) := by
  rw [onLoops_map_circle]
  exact HTriangulationSanity.eightColouring_represents

end Triangulation

end RelativeModular.OnLoopsSanity

end
