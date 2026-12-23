import Canon.Published2.LogarithmChange
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.Topology.LogPieces

/-!
# Tests for the change of the logarithm along chains

A simplex is run from the vertex `0` to the vertex `1`, so that the simplex of a path `γ` gives the
change along `γ` from `γ 0` to `γ 1`.  The value on a simplex comes from any logarithm on the
simplex; its exponential is the quotient of the values at the vertices.  The boundary of a 2-chain
gives zero, a cycle gives an integer multiple of `2πi`, a product of functions gives the sum, and
composition with a map moves the chain.  The counterclockwise circle in the punctured plane gives
`2πi`, a loop gives `2πi` times its winding number, and the segment from `1` to `2` gives `log 2`.
-/

namespace LogarithmChangeSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology Published2.LogarithmChange
open scoped unitInterval Real

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The direction.** If the singular simplex `s` is at `γ t` in the point of the simplex with the
barycentric coordinates `(1 - t, t)`, then the value on `s` is the change of the logarithm along the
path `f ∘ γ`, from `γ 0` to `γ 1` and not backwards. -/
theorem alongChain_path (f : C(X, {z : ℂ // z ≠ 0})) (γ : C(I, X)) (s : C(stdSimplex ℝ (Fin 2), X))
    (h : ∀ (x : stdSimplex ℝ (Fin 2)) (t : I), ⇑x = ![1 - (t : ℝ), t] → s x = γ t) :
    alongChain f (simplexChain s) = Published2.Winding.logChange (f.comp γ) := by
  rw [alongChain, singularChainEval_simplexChain, Equiv.apply_symm_apply]
  exact congrArg _ (ContinuousMap.ext fun t => congrArg f (h _ t rfl))

/-- The value on a singular simplex `s` is the difference of the values at the vertices `1` and
`0` of any continuous logarithm of `f ∘ s` on the simplex. -/
theorem alongChain_simplex (f : C(X, {z : ℂ // z ≠ 0})) (s : C(stdSimplex ℝ (Fin 2), X))
    (L : C(stdSimplex ℝ (Fin 2), ℂ)) (h : ∀ x, Complex.exp (L x) = f (s x)) :
    alongChain f (simplexChain s) = L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0) := by
  have h0 : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm
  have h1 : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm
  rw [alongChain, singularChainEval_simplexChain, Equiv.apply_symm_apply,
    Published2.Winding.logChange_eq_sub
      (L.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2)))).continuous
      fun t => h _]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, h0, h1]

/-- Every continuous function without zeros on a simplex has a continuous logarithm. -/
theorem exists_log_simplex (n : ℕ) (g : C(stdSimplex ℝ (Fin (n + 1)), {z : ℂ // z ≠ 0})) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), ℂ), ∀ x, Complex.exp (L x) = g x := by
  classical
  let F : (Fin (n + 1) → ℝ) → ℂ := fun v => if h : v ∈ stdSimplex ℝ (Fin (n + 1)) then g ⟨v, h⟩ else 1
  have hF (x : stdSimplex ℝ (Fin (n + 1))) : F x = g x := dif_pos x.2
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_stdSimplex ℝ (Fin (n + 1))).starConvex (single_mem_stdSimplex ℝ 0))
    (single_mem_stdSimplex ℝ 0) (F := F)
    (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp g.continuous).congr
      fun x => (hF x).symm)) fun v hv => (hF ⟨v, hv⟩).trans_ne (g ⟨v, hv⟩).2
  exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 hL⟩, fun x => (he x x.2).trans (hF x)⟩

/-- The exponential of the change along a simplex is the quotient of the values of the function at
its end, the vertex `1`, and at its beginning, the vertex `0`. -/
theorem exp_alongChain_simplex (s : C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0})) :
    Complex.exp (alongChain (.id _) (simplexChain s)) =
      s (stdSimplex.vertex 1) / s (stdSimplex.vertex 0) := by
  obtain ⟨L, hL⟩ := exists_log_simplex 1 s
  rw [alongChain_simplex _ s L hL, Complex.exp_sub, hL, hL]

/-- Two additive maps on singular chains that agree on simplices are equal. -/
theorem chain_ext {n : ℕ} {φ ψ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] ℂ}
    (h : ∀ s : C(stdSimplex ℝ (Fin (n + 1)), X), φ (simplexChain s) = ψ (simplexChain s)) :
    φ = ψ :=
  singularChain_linearMap_ext ℤ fun s => by
    simpa only [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply] using
      h (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) s)

/-- The change of the logarithm along the boundary of a 2-chain is zero. -/
theorem alongChain_boundary (f : C(X, {z : ℂ // z ≠ 0}))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 2) :
    alongChain f (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom c) = 0 := by
  suffices h : alongChain f ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom = 0 from congr($h c)
  refine chain_ext fun s => ?_
  obtain ⟨L, hL⟩ := exists_log_simplex 2 (f.comp s)
  have hv (i : Fin 3) (j : Fin 2) : stdFace i (stdSimplex.vertex j) =
      (stdSimplex.vertex (i.succAbove j) : stdSimplex ℝ (Fin 3)) := stdSimplex.map_vertex _ _
  rw [LinearMap.comp_apply, d_simplexChain, map_sum, Fin.sum_univ_three]
  simp only [map_zsmul]
  rw [alongChain_simplex f _ (L.comp (stdFace 0)) fun x => hL _,
    alongChain_simplex f _ (L.comp (stdFace 1)) fun x => hL _,
    alongChain_simplex f _ (L.comp (stdFace 2)) fun x => hL _]
  simp only [ContinuousMap.comp_apply, hv]
  simp [Fin.succAbove]

/-- Along a cycle the change of the logarithm is an integer multiple of `2πi`. -/
theorem alongChain_cycle (f : C(X, {z : ℂ // z ≠ 0}))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1)
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom c = 0) :
    ∃ n : ℤ, alongChain f c = n * (2 * π * Complex.I) := by
  let ψ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ] Additive ℂˣ :=
    singularChainEval ℤ 0 fun s => Additive.ofMul (Units.mk0 _
      (f (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) s (stdSimplex.vertex 0))).2)
  have hψ (s : C(stdSimplex ℝ (Fin 1), X)) : ψ (simplexChain s) =
      Additive.ofMul (Units.mk0 _ (f (s (stdSimplex.vertex 0))).2) := by
    rw [singularChainEval_simplexChain, Equiv.apply_symm_apply]
  let e : ℂ →ₗ[ℤ] Additive ℂˣ := AddMonoidHom.toIntLinearMap
    { toFun := fun z => Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero z))
      map_zero' := by simp
      map_add' := fun z w => by
        rw [← ofMul_mul]
        exact congrArg _ (Units.ext (Complex.exp_add z w)) }
  have key : e ∘ₗ alongChain f = ψ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom := by
    refine singularChain_linearMap_ext ℤ fun s => ?_
    have hs : singularSimplexChain ℤ s =
        simplexChain (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) s) := by
      rw [simplexChain_eq_singularSimplexChain, Equiv.symm_apply_apply]
    rw [hs]
    generalize TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) s = s
    obtain ⟨L, hL⟩ := exists_log_simplex 1 (f.comp s)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, alongChain_simplex f s L hL, d_simplexChain,
      Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, hψ, hψ]
    have hv (i : Fin 2) : stdFace i (stdSimplex.vertex (0 : Fin 1)) =
      (stdSimplex.vertex (i.succAbove 0) : stdSimplex ℝ (Fin 2)) := stdSimplex.map_vertex _ _
    refine Additive.toMul.injective (Units.ext ?_)
    have h0 := hL (stdSimplex.vertex 0)
    have h1 := hL (stdSimplex.vertex 1)
    simp [e, hv, Complex.exp_sub, h0, h1, div_eq_mul_inv]
  have h := congr($key c)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, map_zero] at h
  exact Complex.exp_eq_one_iff.1 (congrArg (fun x : Additive ℂˣ => (x.toMul : ℂ)) h)

/-- The change of the logarithm of a product is the sum of the changes. -/
theorem alongChain_mul (f g h : C(X, {z : ℂ // z ≠ 0})) (hh : ∀ x, (h x : ℂ) = f x * g x) :
    alongChain h = alongChain f + alongChain g := by
  refine chain_ext fun s => ?_
  obtain ⟨L, hL⟩ := exists_log_simplex 1 (f.comp s)
  obtain ⟨M, hM⟩ := exists_log_simplex 1 (g.comp s)
  rw [LinearMap.add_apply, alongChain_simplex f s L hL, alongChain_simplex g s M hM,
    alongChain_simplex h s (L + M) fun x => by
      rw [ContinuousMap.add_apply, Complex.exp_add, hL, hM, hh]; rfl]
  simp only [ContinuousMap.add_apply]
  ring

/-- The change of the logarithm of `f` along the image of a chain under `p` is the change of the
logarithm of `f ∘ p` along the chain. -/
theorem alongChain_map (p : C(Y, X)) (f : C(X, {z : ℂ // z ≠ 0}))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X 1) :
    alongChain f (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom c) =
      alongChain (f.comp p) c := by
  suffices h : alongChain f ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom = alongChain (f.comp p) from
    congr($h c)
  refine chain_ext fun s => ?_
  obtain ⟨L, hL⟩ := exists_log_simplex 1 ((f.comp p).comp s)
  rw [LinearMap.comp_apply, map_simplexChain, alongChain_simplex f _ L hL,
    alongChain_simplex _ s L hL]

/-- The change of the logarithm of `z` along the circle `t ↦ e^{2πit}`, run once counterclockwise
from the vertex `0` to the vertex `1` of the simplex, is `2πi`, and twice the circle gives
`4πi`. -/
theorem alongChain_circle (s : C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0}))
    (h : ∀ x, (s x : ℂ) = Complex.exp (2 * π * (x 1 : ℝ) * Complex.I)) :
    alongChain (.id _) (simplexChain s) = 2 * π * Complex.I ∧
      alongChain (.id _) ((2 : ℤ) • simplexChain s) = 4 * π * Complex.I := by
  have key : alongChain (.id _) (simplexChain s) = 2 * π * Complex.I := by
    have hc : Continuous fun x : stdSimplex ℝ (Fin 2) => x 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    rw [alongChain_simplex _ s ⟨fun x => 2 * π * (x 1 : ℝ) * Complex.I,
        (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul continuous_const⟩
      fun x => (h x).symm]
    simp
  refine ⟨key, ?_⟩
  rw [map_zsmul, key]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- The change of the logarithm of `z - q` along a loop that misses `q` is `2πi` times the winding
number of the loop about `q`, where the counterclockwise direction is positive. -/
theorem alongChain_loop (q : ℂ) (γ : C(I, {z : ℂ // z ≠ q})) (hγ : γ 0 = γ 1)
    (f : C({z : ℂ // z ≠ q}, {z : ℂ // z ≠ 0})) (hf : ∀ z, (f z : ℂ) = z - q)
    (s : C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ q}))
    (h : ∀ (x : stdSimplex ℝ (Fin 2)) (t : I), ⇑x = ![1 - (t : ℝ), t] → s x = γ t) :
    alongChain f (simplexChain s) =
      2 * π * Published2.Winding.windingNumber q γ * Complex.I := by
  rw [alongChain_path _ γ s h]
  obtain ⟨l, hl⟩ := Published2.Winding.exists_log (f.comp γ)
  have hl' (t : I) : Complex.exp (l t) = γ t - q := (hl t).trans (hf _)
  rw [Published2.Winding.windingNumber_eq_of_exp l.continuous hl',
    Published2.Winding.logChange_eq_sub l.continuous hl]
  have hre : (l 1 - l 0).re = 0 := by
    have h0 := congrArg norm (hl' 0)
    have h1 := congrArg norm (hl' 1)
    rw [Complex.norm_exp] at h0 h1
    rw [← hγ, ← h0, Real.exp_eq_exp] at h1
    rw [Complex.sub_re, h1, sub_self]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  conv_lhs => rw [← Complex.re_add_im (l 1 - l 0), hre]
  push_cast
  field_simp
  ring

/-- The change of the logarithm of `z` along the segment from `1` to `2` is `log 2`: the absolute
value counts, and not only the argument. -/
theorem alongChain_segment (s : C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0}))
    (h : ∀ x, (s x : ℂ) = 1 + (x 1 : ℝ)) :
    alongChain (.id _) (simplexChain s) = Real.log 2 := by
  have hp (x : stdSimplex ℝ (Fin 2)) : (0 : ℝ) < 1 + x 1 := by
    have : 0 ≤ x 1 := x.2.1 1
    linarith
  have hc : Continuous fun x : stdSimplex ℝ (Fin 2) => 1 + x 1 :=
    continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)
  rw [alongChain_simplex _ s ⟨fun x => (Real.log (1 + x 1) : ℂ),
    Complex.continuous_ofReal.comp (hc.log fun x => (hp x).ne')⟩ fun x => ?_]
  · simp
    norm_num
  · rw [ContinuousMap.coe_mk, ← Complex.ofReal_exp, Real.exp_log (hp x), ContinuousMap.id_apply, h]
    push_cast
    rfl

end LogarithmChangeSanity
