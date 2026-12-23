import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.StructuredBoxBordism.Sanity
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Published5.BordismLoops
import Canon.Published5.ManifoldScanning.Sanity
import Canon.Published5.ManifoldSpectrum.Sanity

/-!
# Tests of the comparison map from bordisms to loops of closed manifolds

* The map may be computed in any `ℝ^r × ℝ^d` that contains the bordisms. The loops consist of the
  stretched bordisms, moved along the last `r` axes, as for the manifolds that are long in `d`
  directions.
* Two families of bordisms have the same image exactly when they become the same closed manifolds.
* The thickened point goes to `ℝ^n`, with the framing of the point in the coordinates of its box.
-/

namespace Published5.BordismLoopsSanity

open Bundle CategoryTheory CobordismProgram HigherBord HigherCat Limits Opposite Set
open scoped Simplicial unitInterval

section

variable {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d r n m : ℕ} {L : SimplexCategoryᵒᵖ}

/-- The simplex of the colimit given by a family of `r`-fold loops. -/
noncomputable def ofLoops (γ : C(stdSimplex ℝ (Fin (L.unop.len + 1)), TupleLoops F E n m d r)) :
    ((manifoldGamma F E n d).obj m).obj L :=
  (colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E n m) d)) r).app L
    ((TopCat.toSSetObjEquiv _ L).symm γ)

/-- Families of loops that agree in the colimit are equal. -/
theorem ofLoops_injective : Function.Injective
    (ofLoops : C(stdSimplex ℝ (Fin (L.unop.len + 1)), TupleLoops F E n m d r) → _) := by
  have hs (r : ℕ) : Function.Injective
      (loopStageSucc (spectrumShift (tupleSpectrum F E n m) d) r) := fun γ δ h =>
    GenLoop.ext _ _ fun t => DisjointManifolds.ext (funext fun S => by
      have := congrArg (fun γ => (γ.1 (Fin.cons ⟨1 / 2, by norm_num, by norm_num⟩ t)).part S) h
      exact StabilisationSanity.stabilise_injective (ManifoldSpectrumSanity.suspend_half.symm.trans
        (this.trans ManifoldSpectrumSanity.suspend_half)))
  have hm {r r' : ℕ} (h : r ≤ r') : Function.Injective
      (((loopSystem (spectrumShift (tupleSpectrum F E n m) d)).map (homOfLE h)).app L) := by
    induction r', h using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl r) = 𝟙 r from rfl, CategoryTheory.Functor.map_id]
      exact fun _ _ h => h
    | succ r' h ih =>
      rw [← homOfLE_comp h r'.le_succ, Functor.map_comp, SphereGamma.loopSystem_map_succ]
      refine fun x y hxy => ih ((TopCat.toSSetObjEquiv (TupleLoops F E n m d r') L).injective
        (ContinuousMap.ext fun t => hs r' ?_))
      exact DFunLike.congr_fun
        (congrArg (TopCat.toSSetObjEquiv (TupleLoops F E n m d (r' + 1)) L) hxy) t
  intro x y h
  obtain ⟨r', h1, h2, h'⟩ := ι_infiniteLoop_eq_iff.1 h
  exact (TopCat.toSSetObjEquiv _ L).symm.injective (hm h1 h')

end

section

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {d r n m : ℕ} {L : SimplexCategoryᵒᵖ}
  {p p' : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len} (hr : FitsIn p r)

/-- The map may be computed in any `ℝ^r × ℝ^d` that contains the bordisms. -/
theorem app_eq : ((bordismToLoops F E n d).app m).app L p = ofLoops (windowLoop hr) :=
  loopClass_eq _ _

include hr in
/-- Over `s` the loop has, at the point of the cube that belongs to `c`, the bordisms over `s`, with
the sides `(∑ s_j a_j, ∑ s_j b_j)` of their box stretched to `ℝ`, moved by `c` along the last `r`
axes. -/
theorem exists_app_eq : ∃ γ : C(stdSimplex ℝ (Fin (L.unop.len + 1)), TupleLoops F E n m d r),
    ((bordismToLoops F E n d).app m).app L p = ofLoops γ ∧ ∀ s S (c : Fin r → ℝ) y,
      y ∈ (((γ s).1 fun i => unitInterval.sigmoid (c i)).part S).manifold.1 ↔
        ∃ β ∈ S, (extendZero r (fun j => y (Fin.natAdd d j) - c j.rev),
          (fun i => AffineMap.lineMap (meanEnd (p.1.1 i).a (.ofStdSimplex s))
            (meanEnd (p.1.1 i).b (.ofStdSimplex s)) (Real.sigmoid (y (Fin.castAdd r i)))),
          ExtSimplex.ofStdSimplex s) ∈ GraphInf.support F E (p.1.2 β) := by
  refine ⟨windowLoop hr, app_eq hr, fun s S c y => ?_⟩
  change y ∈ (scanView ((windowTuple hr s).part S) (cubePoint r (WithLp.toLp 2 c))).manifold.1 ↔ _
  rw [scanView_eq_translate, scanVector_cubePoint]
  change y - scanAxes d r (WithLp.toLp 2 c) ∈ (windowManifold _ s).manifold.1 ↔ _
  obtain ⟨hI, hG⟩ := (hr.exists_iUnion S).choose_spec
  rw [mem_windowManifold_iff, hI, hG, GraphInf.support, image_iUnion₂, mem_iUnion₂]
  have hy : (windowTotal p.1.1 (.ofStdSimplex s) (y - scanAxes d r (WithLp.toLp 2 c))).toInf =
      (extendZero r (fun j => y (Fin.natAdd d j) - c j.rev),
        (fun i => AffineMap.lineMap (meanEnd (p.1.1 i).a (.ofStdSimplex s))
          (meanEnd (p.1.1 i).b (.ofStdSimplex s)) (Real.sigmoid (y (Fin.castAdd r i)))),
        ExtSimplex.ofStdSimplex s) := by
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)
    · exact congrArg (extendZero r) (funext fun j =>
        congrArg (y (Fin.natAdd d j) - ·) (scanAxes_natAdd _ j))
    · refine congrArg (fun x => AffineMap.lineMap (meanEnd (p.1.1 i).a (.ofStdSimplex s))
        (meanEnd (p.1.1 i).b (.ofStdSimplex s)) (Real.sigmoid x)) ?_
      exact (congrArg (y (Fin.castAdd r i) - ·) (scanAxes_castAdd _ i)).trans (sub_zero _)
  simp only [hy, exists_prop]
  rfl

/-- If the windows are bounded by `1` in the last `r` directions, the loops are those of the
scanning map of long manifolds. -/
theorem exists_app_eq_scan
    (h : ∀ s S, (windowTuple hr s).part S ∈ longManifolds F E n (d + r) d) :
    ∃ γ : C(stdSimplex ℝ (Fin (L.unop.len + 1)), TupleLoops F E n m d r),
      ((bordismToLoops F E n d).app m).app L p = ofLoops γ ∧
        ∀ s t S, ((γ s).1 t).part S = scanLong F E n d r ⟨_, h s S⟩ t :=
  ⟨windowLoop hr, app_eq hr, fun _ _ _ => rfl⟩

/-- In the middle of the cube the loop has the windows themselves. -/
theorem windowLoop_center (s : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    (windowLoop hr s).1 (fun _ => unitInterval.sigmoid 0) = windowTuple hr s := by
  refine DisjointManifolds.ext (funext fun S => ?_)
  generalize hM : (windowTuple hr s).part S = M
  change scanView ((windowTuple hr s).part S) (cubePoint r 0) = M
  rw [hM, scanView_eq_translate, scanVector_cubePoint, map_zero]
  exact ManifoldSpace.ext (Set.ext fun x => iff_of_eq (congrArg (· ∈ M.manifold.1) (sub_zero x)))
    fun z _ _ => congrArg M.toFun (Subtype.ext (Prod.ext (sub_zero z.1) rfl))

/-- Two families of bordisms have the same image exactly when they have the same windows. -/
theorem app_eq_iff (hr' : FitsIn p' r) : ((bordismToLoops F E n d).app m).app L p =
    ((bordismToLoops F E n d).app m).app L p' ↔ windowTuple hr = windowTuple hr' := by
  rw [app_eq hr, app_eq hr']
  refine ofLoops_injective.eq_iff.trans ⟨fun h => funext fun s => ?_, fun h => ?_⟩
  · rw [← windowLoop_center hr s, h, windowLoop_center]
  · exact ContinuousMap.ext fun s => GenLoop.ext _ _ fun t =>
      congrArg (scanTuple · t) (congrFun h s)

end

/-- The thickened point with the framing `b` goes to `ℝ^n`, with `b` in the coordinates of the box
`(0, 1)^n`. -/
theorem exists_app_point {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    ∃ γ : TupleLoops (EuclideanSpace ℝ (Fin n)) E n 1 n 0,
      ((bordismToLoops (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ)).app (op ⦋0⦌)
        (PBordStrGamma.point x b) = ofLoops (.const _ γ) ∧
      ∀ t y e, ((y, e), ⟨x, b.repr.symm (WithLp.toLp 2 fun i => deriv Real.sigmoid (y i) * e i)⟩) ∈
        ((γ.1 t).part univ).graph := by
  let p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 0) 0 :=
    PBordStrGamma.point x b
  have hp : FitsIn p 0 := fun _ => ⟨_, rfl, rfl⟩
  refine ⟨windowLoop hp (stdSimplex.vertex 0), (app_eq (L := op ⦋0⦌) hp).trans (congrArg ofLoops
    (ContinuousMap.ext fun s => congrArg (windowLoop hp) (Subsingleton.elim s _))),
      fun t y e => ?_⟩
  have h := congrArg (fun M => (M.part univ).graph)
    ((congrArg (windowLoop hp (stdSimplex.vertex 0)).1 (Subsingleton.elim t _)).trans
      (windowLoop_center (L := op ⦋0⦌) hp (stdSimplex.vertex 0)))
  refine h.ge ?_
  rw [graph_windowTuple]
  refine mem_iUnion₂.2 ⟨0, trivial, ?_⟩
  let s : ExtSimplex 0 := .ofStdSimplex (stdSimplex.vertex 0)
  have hM := windowTotal_mem_boxFamily p.1.1 (s := s) (stdSimplex.vertex 0).2.1 y
  refine ⟨⟨(windowTotal p.1.1 s y, fderiv ℝ (windowPoint p.1.1 s) y e), hM,
    (verticalSpace_box p.1.1 _ hM).ge trivial⟩, Prod.ext rfl (congrArg (TotalSpace.mk x) ?_)⟩
  refine congrArg (fun v => b.repr.symm (WithLp.toLp 2 v)) (funext fun i => ?_)
  change (fderiv ℝ (windowPoint p.1.1 s) y e).2 i = _
  rw [fderiv_windowPoint_apply]
  have h1 : meanEnd (p.1.1 i).b s - meanEnd (p.1.1 i).a s = 1 := by
    change ∑ j, s.1 j * 1 - ∑ j, s.1 j * 0 = 1
    simpa using s.2
  exact congrArg (· * e i) ((congrArg _ h1).trans (mul_one _))

end Published5.BordismLoopsSanity
