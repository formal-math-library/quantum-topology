/-
Tests for the pull-back of a group cocycle to the base of a principal bundle.
-/
import Canon.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Published2.FiniteGauge.PullbackCocycle
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `Published2.FiniteGauge.pullbackCocycle`

* The value on a singular simplex, read off a lift of the simplex to the total space: the cocycle
  at the quotients of the labels of successive vertices.
* It is a pull-back along a map to the classifying space: the transports along the edges are a
  map of simplicial sets from the singular simplices of the base to the nerve of the group, and
  the value on a simplex is the value of the cocycle on its image.
* Its class in cohomology is the characteristic class of the bundle, for all choices of points,
  and over a closed oriented `3`-manifold its value on a fundamental cycle is the exponentiated
  action.
* It is multiplicative in the cocycle, natural under maps of bundles, and constant relative to
  the points of a continuous section.
* Values: over the standard `1`-simplex with the trivial bundle a choice of points gives every
  value `χ g` of a homomorphism `χ`; over the lens space `L(3,1)` there is a bundle with the cyclic
  group of order three for which no choice of points makes the pull-back of the cocycle of that
  group trivial.
-/

namespace Published2.FiniteGauge.PullbackCocycleSanity

universe u v

open _root_.FiniteGauge AlgebraicTopology CategoryTheory Simplicial MulOpposite
open _root_.FiniteGauge.PrincipalBundleB

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (P : PrincipalBundleB Γ X)
  (S : ∀ x, P.proj ⁻¹' {x}) {n : ℕ} {α : (Fin n → Γ) → Circle}
  (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)

/-- The value on a singular simplex, read off a lift `σ'` of the simplex to the total space: if
the chosen point over the vertex `i` is the vertex `i` of the lift moved by `h i`, the value is
`α` at the quotients `(h 0)⁻¹ * h 1`, …, `(h (n - 1))⁻¹ * h n`. -/
theorem apply_eq_of_lift (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (σ' : C(stdSimplex ℝ (Fin (n + 1)), P.TotalSpace))
    (hσ' : ∀ z, P.proj (σ' z) = SingularSimplex.toMap σ z) (h : Fin (n + 1) → Γ)
    (hS : ∀ i, (S (SingularSimplex.toMap σ (stdSimplex.vertex i)) : P.TotalSpace) =
      op (h i) • σ' (stdSimplex.vertex i)) :
    (pullbackCocycle P α hα S).1 σ =
      Additive.ofMul (α fun i => (h i.castSucc)⁻¹ * h i.succ) := by
  have key : ∀ i j, P.transport S (SingularSimplex.vertexPath σ i j) = (h i)⁻¹ * h j := by
    intro i j
    rw [P.transport_eq_iff]
    have hc : Continuous fun t => op (h i) • σ' (SingularSimplex.stdVertexPath i j t) :=
      (P.isQuotientCoveringMap.continuous_const_smul _).comp
        (σ'.continuous.comp (SingularSimplex.stdVertexPath i j).continuous)
    rw [P.isQuotientCoveringMap.isCoveringMap.monodromy_mk_eq_of_lift _ _ hc
      (fun t => (P.isQuotientCoveringMap.map_smul _).trans (hσ' _))
      ((congrArg (fun z => op (h i) • σ' z) (SingularSimplex.stdVertexPath i j).source).trans
        (hS i).symm), hS j, (SingularSimplex.stdVertexPath i j).target, smul_smul, ← op_mul,
      mul_inv_cancel_left]
  change Additive.ofMul (α fun i => P.transport S (SingularSimplex.vertexPath σ _ _)) = _
  simp only [key]

/-- The underlying cochain is the cochain of the transports of the bundle, from which the
library's characteristic class is made. -/
theorem val_eq_transportCochain : (pullbackCocycle P α hα S).1 = P.transportCochain S α :=
  rfl

/-- The class of the pull-back in the cohomology of the base is the characteristic class of the
bundle, for every choice of points: the classifying maps are homotopic. -/
theorem mk_eq_charClass :
    (Submodule.Quotient.mk (pullbackCocycle P α hα S) :
      singularCohomologyB ℤ X (Additive Circle) n) = P.charClass α :=
  (P.charClass_eq_mk hα S).symm

/-- The pull-back of a product of cocycles is the sum of the pull-backs. -/
theorem mul_eq_add {β : (Fin n → Γ) → Circle}
    (hβ : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) β) :
    pullbackCocycle P (α * β) (hα.mul hβ) S = pullbackCocycle P α hα S + pullbackCocycle P β hβ S :=
  rfl

/-- Relative to the points of a continuous section the pull-back is constant: it is `α` at the
tuple of neutral elements. -/
theorem apply_of_continuous (hS : Continuous fun x => (S x : P.TotalSpace))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (pullbackCocycle P α hα S).1 σ = Additive.ofMul (α fun _ => 1) := by
  change Additive.ofMul (α fun i => P.transport S (SingularSimplex.vertexPath σ _ _)) = _
  simp only [P.transport_eq_one_of_continuous S hS]

/-- Naturality: a continuous map `F` of the total spaces of two bundles that commutes with the
group, covers a map `f` of the bases and carries chosen points to chosen points pulls the
cocycle of the target back to that of the source. -/
theorem eq_singularCochainMap {Y : Type u} [TopologicalSpace Y] (Q : PrincipalBundleB Γ Y)
    (f : C(Y, X)) {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) (S' : ∀ y, Q.proj ⁻¹' {y})
    (hS : ∀ y, F (S' y) = S (f y)) :
    (pullbackCocycle Q α hα S').1 =
      singularCochainMap ℤ (Additive Circle) n f (pullbackCocycle P α hα S).1 :=
  transportCochain_eq_singularCochainMap P Q f hF hFΓ hFp S S' hS α

end General

section Action

/-- Over a closed oriented `3`-manifold the value of the pull-back on a cycle that represents
the fundamental class is the exponentiated action of the bundle. -/
theorem closedAction_eq {Γ : Type v} [Group Γ] {M : BordismB.ClosedOrientedManifold 3}
    (P : PrincipalBundleB Γ M.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (x : BordismB.FundamentalCycle M) :
    P.closedAction ω hω S x = Additive.toMul (Finsupp.linearCombination ℤ
      (pullbackCocycle P (fun g => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf S).1 x.chain) :=
  rfl

end Action

section Nerve

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] (P : PrincipalBundleB Γ X)
  (S : ∀ x, P.proj ⁻¹' {x})

/-- The transports along the edges of a simplex `f^*σ` are transports along edges of `σ`. -/
theorem transport_vertexPath_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (m + 1)) :
    P.transport S (SingularSimplex.vertexPath ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) i j) =
      P.transport S (SingularSimplex.vertexPath σ (f.toOrderHom i) (f.toOrderHom j)) := by
  have hv : ∀ k, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)
      (stdSimplex.vertex k) = SingularSimplex.toMap σ (stdSimplex.vertex (f.toOrderHom k)) :=
    fun k => congrArg (SingularSimplex.toMap σ) (stdSimplex.map_vertex f.toOrderHom k)
  have h : SingularSimplex.vertexPath ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) i j =
      (SingularSimplex.vertexPath σ (f.toOrderHom i) (f.toOrderHom j)).cast (hv i) (hv j) := by
    ext t
    exact congrArg (SingularSimplex.toMap σ) (SingularSimplex.map_stdVertexPath f.toOrderHom i j t)
  rw [h]
  exact (P.toPathTransport S).map_cast _ _ _

/-- The classifying map of the chosen points: the map of simplicial sets from the singular
simplices of the base to the nerve of the group which sends a simplex to the transports along
its edges. -/
noncomputable def classifyingMap :
    TopCat.toSSet.obj (TopCat.of X) ⟶ nerve (SingleObj Γᵐᵒᵖ) where
  app Δ := ↾fun σ =>
    { obj := fun _ => SingleObj.star _
      map := fun {i j} _ => op (P.transport S (SingularSimplex.vertexPath σ i j))
      map_id := fun i => congrArg op ((P.toPathTransport S).edgeValue_self σ i)
      map_comp := fun {i j k} _ _ =>
        congrArg op ((P.toPathTransport S).edgeValue_mul σ i j k).symm }
  naturality Δ Δ' f := by
    ext σ
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact congrArg op (transport_vertexPath_map P S f.unop σ i j)

/-- The cochain of the nerve of the group that a function `α` of `n` group elements is: on an
`n`-simplex, a chain of `n` composable arrows, its value is `α` at the arrows. -/
def nerveCochain {n : ℕ} (α : (Fin n → Γ) → Circle) (c : ComposableArrows (SingleObj Γᵐᵒᵖ) n) :
    Circle :=
  α fun i => unop (c.map' i (i + 1))

/-- The pull-back is a pull-back along the classifying map: its value on a singular simplex is the
value of the cocycle on the image of the simplex in the nerve of the group. -/
theorem apply_eq_nerveCochain {n : ℕ} {α : (Fin n → Γ) → Circle}
    (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (pullbackCocycle P α hα S).1 σ =
      Additive.ofMul (nerveCochain α ((classifyingMap P S).app _ σ)) :=
  rfl

end Nerve

section Examples

/-- The trivial principal bundle `X × Γ` over `X`. -/
def trivialBundle (Γ : Type) [Group Γ] (X : Type) [TopologicalSpace X] : PrincipalBundleB Γ X :=
  @PrincipalBundleB.mk Γ _ X _ (X × Γ) (@instTopologicalSpaceProd X Γ _ ⊥)
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)

open Classical in
/-- A computed value in degree one.  A homomorphism `χ` from the group to the circle is a cocycle
of degree one.  In the trivial bundle over the standard `1`-simplex choose the point `(x, g)` over
the vertex `1` and the point `(x, 1)` over every other `x`: the pull-back of `χ` takes the value
`χ g` on the identity simplex. -/
theorem apply_trivialBundle {Γ : Type} [Group Γ] (χ : Γ →* Circle) (g : Γ) :
    (pullbackCocycle (trivialBundle Γ (stdSimplex ℝ (Fin 2))) (fun x : Fin 1 → Γ => χ (x 0))
        (groupCohomology.isMulCocycleOf_monoidHom χ)
        fun x => ⟨(x, if x = stdSimplex.vertex 1 then g else 1), rfl⟩).1
      (SingularSimplex.ofMap (ContinuousMap.id _)) = Additive.ofMul (χ g) := by
  have hne : (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) ≠ stdSimplex.vertex 1 := by
    intro h
    have := congrArg (fun x : stdSimplex ℝ (Fin 2) => x 0) h
    simp at this
  let _ : TopologicalSpace Γ := ⊥
  rw [apply_eq_of_lift (P := trivialBundle Γ (stdSimplex ℝ (Fin 2)))
    (σ' := ⟨fun x => (x, (1 : Γ)), continuous_id.prodMk continuous_const⟩)
    (hσ' := fun z => by rw [SingularSimplex.toMap_ofMap]; rfl)
    (h := fun i => if i = 1 then g else 1) (hS := fun i => ?_)]
  · simp
  · refine Prod.ext (by rw [SingularSimplex.toMap_ofMap]; rfl) ?_
    rw [SingularSimplex.toMap_ofMap]
    change (if (stdSimplex.vertex i : stdSimplex ℝ (Fin 2)) = stdSimplex.vertex 1 then g else 1) =
      1 * if i = 1 then g else 1
    rw [one_mul]
    fin_cases i
    · exact (if_neg hne).trans (if_neg (by decide)).symm
    · exact (if_pos rfl).trans (if_pos rfl).symm

/-- A bundle for which the pull-back is not trivial: over the triangulated lens space `L(3,1)`
there is a bundle with the cyclic group of order three such that, for every choice of points,
the class of the pull-back of the cocycle of that group takes the value `exp (2 * π * I / 3)` on
the fundamental class; so the pull-back is not a coboundary. -/
theorem exists_pullbackCocycle_lensSpace :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization,
      ∀ S : ∀ x, P.proj ⁻¹' {x},
        Additive.toMul (singularCohomologyB.kronecker ℤ LensThreeOne.complex.stdRealization
          (Additive Circle) 3 (Submodule.Quotient.mk (pullbackCocycle P
            (fun g => LensThreeOne.cocycle (g 0) (g 1) (g 2))
            LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf S))
          (LensThreeOne.triangulation.fundamentalClass LensThreeOne.orientation)) =
        ZMod.toCircle (1 : ZMod 3) := by
  obtain ⟨P, h⟩ := LensThreeOne.exists_toMul_kronecker_charClass_eq
  refine ⟨P, fun S => ?_⟩
  rw [mk_eq_charClass]
  exact h

end Examples

end Published2.FiniteGauge.PullbackCocycleSanity
