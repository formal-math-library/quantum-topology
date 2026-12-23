/-
The relative cohomology class of the logarithm of a function without zeros.
-/
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Published2.RelativeCohomology.Maps

/-!
# The class of a logarithm

A continuous complex function without zeros on a space has a continuous logarithm along every path.
Its change along the path depends only on the homotopy class of the path, and so the function has a
class in the first cohomology of the space, also relative to a set of base points.

## Main definitions

* `Published2.Winding.logCochain F χ`: the change of the logarithm of `F` along singular
  1-simplices.
* `Published2.Winding.logClass R hS F χ`: its class relative to a set `S` of base points.
-/

universe u v w

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Published2.Winding

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {S : Set X}

/-- The **logarithmic cochain** of a continuous function `F` on the space `X` with values in the
plane without the origin: the singular 1-cochain whose value on a singular 1-simplex is the change
of a continuous logarithm of `F` along it, from the vertex `0` to the vertex `1`. A homomorphism `χ`
of additive groups carries this complex number to the group `A` of coefficients.

See more: standard textbooks -/
def logCochain (F : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) : singularCochain X A 1 :=
  fun σ => χ (logChange (F.comp (edgePath σ)))

/-- The logarithmic cochain can be read off every continuous logarithm on the simplex. -/
private theorem logCochain_eq_sub (F : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A)
    {σ : (TopCat.toSSet.obj (TopCat.of X)).obj (.op (.mk 1))} (L : C(stdSimplex ℝ (Fin 2), ℂ))
    (hL : ∀ s, Complex.exp (L s) = F (toMap σ s)) :
    logCochain F χ σ = χ (L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0)) := by
  rw [logCochain, logChange_eq_sub (l := fun t => L (stdSimplexHomeomorphUnitInterval.symm t))
    (by fun_prop) fun t => hL _, ← stdSimplexHomeomorphUnitInterval_zero,
    ← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- A function without zeros has a continuous logarithm on every singular simplex. -/
private theorem exists_log_simplex (F : C(X, {z : ℂ // z ≠ 0})) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (.op (.mk n))) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), ℂ), ∀ s, Complex.exp (L s) = F (toMap σ s) := by
  obtain ⟨L, -, hL⟩ := Complex.isCoveringMap_exp.exists_lift_simplex (F.comp (toMap σ))
    (stdSimplex.vertex 0) (Subtype.ext (Complex.exp_log (F _).2))
  exact ⟨L, fun s => congrArg Subtype.val (hL s)⟩

/-- The logarithmic cochain is a cocycle that vanishes on the base points. -/
private theorem logCochain_mem (hS : ∀ x y : S, Joined x y → x = y) (F : C(X, {z : ℂ // z ≠ 0}))
    (χ : ℂ →+ A) : logCochain F χ ∈ relativeCocycles R X A S 1 := by
  refine ⟨(singularCochainMap_restrict_eq_zero_iff R).2 fun σ hσ => ?_, ?_⟩
  · have h : ∀ t, edgePath σ t = edgePath σ 0 := fun t => congrArg Subtype.val
      (hS ⟨edgePath σ t, hσ _⟩ ⟨edgePath σ 0, hσ _⟩ <| Joined.symm
        ⟨{ toFun := fun s => ⟨edgePath σ (s * t), hσ _⟩
           continuous_toFun := by fun_prop
           source' := Subtype.ext (congrArg (edgePath σ) (zero_mul t))
           target' := Subtype.ext (congrArg (edgePath σ) (one_mul t)) }⟩)
    rw [logCochain, logChange_eq_sub (l := fun _ => Complex.log (F (edgePath σ 0))) continuous_const
      fun t => ?_, sub_self, map_zero]
    rw [Complex.exp_log (F _).2]
    exact congrArg (fun x => (F x : ℂ)) (h t).symm
  · refine LinearMap.mem_ker.2 (funext fun τ => ?_)
    obtain ⟨L, hL⟩ := exists_log_simplex F τ
    have h1 : ∀ i : Fin 3, logCochain F χ ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
        χ (L (stdSimplex.vertex (i.succAbove 1)) - L (stdSimplex.vertex (i.succAbove 0))) := fun i => by
      rw [logCochain_eq_sub F χ (L.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)
        fun s => hL _]
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three, h1, h1, h1]
    simp [Fin.succAbove]

/-- The **class of the logarithm** of a continuous function `F` on the space `X` with values in the
plane without the origin, in the first cohomology `H^1(X, S; A)` of `X` relative to a set `S` of
base points: the class of the logarithmic cochain. On a path between base points its value is the
change of a continuous logarithm of `F` along the path, and on a closed path it is `2πi` times the
winding number of `F`, both carried to `A` by `χ`.

See more: standard textbooks
Convention: every path in the set `S` is constant, as in a finite set of points of a Hausdorff space. -/
def logClass (hS : ∀ x y : S, Joined x y → x = y) (F : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) :
    relativeCohomology R X A S 1 :=
  RelativeCohomology.cocycleClass R X A S 1 ⟨logCochain F χ, logCochain_mem R hS F χ⟩

end Published2.Winding
