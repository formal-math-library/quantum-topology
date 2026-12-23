/-
Tests for the balls with one coupon.
-/
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.CGP.VectorEq
import Canon.Lemmas.Published5.CouponBall.Cobordism
import Canon.Lemmas.Published5.CouponBall.Unique
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Published5.CouponBall
import Canon.RibbonDiagram.Figure

/-!
# Tests for the balls with one coupon

The ball with a coupon exists exactly when one of the colours is projective, for every coupon; it is
unique up to diffeomorphism, and its class is the only state of the coupon.  The ball determines the
coupon, and its weight is `0`.
-/

namespace Published5

namespace CouponBallSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set CGP CGP.DecoratedSurface

variable {r : ℕ} [NeZero r]

/-! ### The object `F(U)` -/

/-- The object of the empty sequence, of a module with the sign `-`, and of two modules. -/
theorem signedProduct_eq (V W : WeightModuleB r) :
    signedProduct [] = 𝟙_ (WeightModuleB r) ∧ signedProduct [(V, false)] = Vᘁ ∧
      signedProduct [(V, true), (W, false)] = V ⊗ Wᘁ :=
  ⟨rfl, rfl, rfl⟩

/-- The object `F(U)` is the one that `RibbonDiagramB.obj` attaches to a bracketed row with the
entries `U`, up to the brackets. -/
theorem nonempty_iso_obj (X : FreeMonoidalCategory (WeightModuleB r × Bool)) :
    Nonempty (signedProduct (RibbonDiagramB.ends X) ≅ RibbonDiagramB.obj X) := by
  have key : ∀ X : FreeMonoidalCategory (WeightModuleB r × Bool),
      (RibbonDiagramB.ends X).map (fun u => if u.2 then u.1 else u.1ᘁ) =
        RibbonDiagramB.endObjs X := by
    intro X
    induction X with
    | of a =>
      obtain ⟨V, b⟩ := a
      cases b <;> rfl
    | unit => rfl
    | tensor X Y hX hY => exact List.map_append.trans (congrArg₂ _ hX hY)
  exact ⟨eqToIso (congrArg tensorList (key X)) ≪≫ RibbonDiagramB.rowIso X⟩

/-- The unit object has the degree `0`. -/
theorem hasDegree_tensorUnit : WeightModuleB.hasDegree r 0 (𝟙_ (WeightModuleB r)) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : (𝟙_ (WeightModuleB r)).obj.ρ H v = 0 := by
    change Coalgebra.counit (R := ℂ) (H : QuantumGroup.UnrolledSl2 ℂ _) • v = 0
    rw [counit_H, zero_smul]
  have h2 := (Module.End.mem_eigenspace_iff.1 hv.1).symm.trans h1
  rw [(smul_eq_zero.1 h2).resolve_right hv.2]
  rfl

/-- A module with a sign contributes its degree with the sign. -/
theorem hasDegree_ite {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {u : WeightModuleB r × Bool}
    (h : WeightModuleB.hasDegree r g u.1) :
    WeightModuleB.hasDegree r (if u.2 then g else -g) (if u.2 then u.1 else u.1ᘁ) := by
  split_ifs
  · exact h
  · exact WeightModuleB.hasDegree_dual h

/-- The object `F(U)` has the degree `∑ ε_k d_k`. -/
theorem hasDegree_signedProduct : ∀ (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (_ : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1),
    WeightModuleB.hasDegree r (∑ k : Fin U.length, if U[k].2 then d k else -d k)
      (signedProduct U)
  | [], _, _ => hasDegree_tensorUnit
  | [u], d, hd => (Fin.sum_univ_one fun k : Fin 1 => if [u][k].2 then d k else -d k).symm ▸
      hasDegree_ite (hd 0)
  | u :: v :: U, d, hd =>
    (Fin.sum_univ_succ fun k : Fin (U.length + 2) =>
        if (u :: v :: U)[k].2 then d k else -d k).symm ▸
      WeightModuleB.hasDegree_tensor (hasDegree_ite (hd 0))
        (hasDegree_signedProduct (v :: U) (fun k => d k.succ) fun k => hd k.succ)

variable {U : List (WeightModuleB r × Bool)}

/-! ### The figure -/

/-- The marked point `p_k` is the point given by the real number `k`. -/
theorem realPoint_add_one (n k : ℕ) : realPoint n (k + 1) = IsStandardSphere.point n k :=
  Subtype.ext (congrArg (IsStandardSphere.planeVector (IsStandardSphere.scale n))
    (by push_cast; rfl))

/-- The figure of a coupon is the figure of the graph constructed in the ball. -/
theorem couponFigure_eq (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) :
    couponFigure f = CouponModel.spaceFigure U (Arrow.mk f) :=
  CouponModel.eq_spaceFigure U (fun _ => rfl) _

/-! ### Existence -/

/-- **The ball with one coupon**: the ball with the constructed graph is a ball with the coupon `f`,
for every sequence `U` with a projective colour and every morphism `f`. -/
theorem isCouponBall_cobordism {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
    {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0} (B : UnitBall.Model)
    (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) (hp : ∃ k : Fin U.length, Projective U[k].1) :
    IsCouponBall f (CouponModel.cobordism B U d hd h0 f hp) :=
  ⟨⟨d, hd, h0, rfl⟩, rfl, B.ι, B.isSpaceModel, ⟨1 / 8, by norm_num, fun u hu x =>
    (B.ι_outCollar u hu x).trans (by simp [spherePoint])⟩,
    (CouponModel.image_figure_graph B U d hd h0 f).trans (couponFigure_eq f).symm, rfl⟩

variable {f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U} {S : DecoratedSurface r}
  {M M' : DecoratedCobordism (DecoratedSurface.empty r) S}

/-- The ribbons of the ball are coloured by the modules of the sequence. -/
theorem exists_ribbon_eq (h : IsCouponBall f M) (hne : M.graph.nhd.Nonempty)
    (ρ : Fin M.graph.diagram.graph.ribbons) :
    ∃ k : Fin U.length, M.graph.diagram.colouring.ribbon ρ = U[k].1 := by
  obtain ⟨-, -, ι, -, -, hfig, -⟩ := h
  have hmem : M.graph.diagram.strand ρ (1 / 2) ∈ openCube :=
    M.graph.diagram.strand_mem_openCube ρ (1 / 2) (by norm_num) fun e _ => by
      cases e <;> norm_num [level]
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  obtain ⟨z, hz, hzc⟩ : ∃ z ∈ M.graph.figure.1, z.2.2.2 = M.graph.diagram.colouring.ribbon ρ := by
    rw [h2]
    exact ⟨_, ⟨_, ⟨⟨ρ, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, hmem⟩, rfl⟩, rfl⟩
  obtain ⟨k, ρ', -, a, -, b, -, c, hs⟩ := mem_iUnion.1
    ((congrArg Prod.fst (hfig.trans (couponFigure_eq f))).le (mem_image_of_mem _ hz))
  exact ⟨k, hzc.symm.trans (congrArg (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
    WeightModuleB r => w.2.2.2) hs)⟩

/-- If the degrees are integers, so are the values of the class of the ball on the loops. -/
theorem exists_evalLoop_eq {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
    {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0}
    {M : DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0)}
    (h : IsCouponBall f M) (hn : ∀ k, ∃ n : ℤ, d k = ((n : ℂ) : ℂ ⧸ _))
    {y : ↥(M.graph.support)ᶜ} (γ : Path y y) :
    ∃ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      M.cohomologyClass = ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨-, hs, ι, hι, hcol, hfig, -⟩ := h
  have hout := CouponModel.apply_outEnd hcol
  have hfig' := hfig.trans (couponFigure_eq f)
  obtain ⟨j, hm, hj, -⟩ := M.restrict_out
  let κ : C(↥(M.graph.support)ᶜ, ℝ × ℝ × ℝ) :=
    ⟨fun w => ι w.1, hι.1.continuous.comp continuous_subtype_val⟩
  have hκ : ∀ w, CouponModel.radius (κ w) ≤ 1 ∧ κ w ∉ CouponModel.graphSet U.length := fun w =>
    ⟨Real.sqrt_le_one.2 (hι.2.2.1.le (mem_range_self w.1)), fun h =>
      w.2 ((CouponModel.mem_support_iff hι.2.1 hout hfig' _).2 h)⟩
  have hT : M.graph.basePoints.Subsingleton := by
    have key : ∀ y ∈ M.graph.basePoints,
        (y : M.toBordismB.carrier) = M.toBordismB.outEnd bottomPole := by
      rintro y (⟨x, -, -⟩ | ⟨x, ⟨i, hi⟩, hx⟩)
      · exact isEmptyElim x
      · rw [← hx, ← hi]
        rfl
    exact fun y hy y' hy' => Subtype.ext ((key y hy).trans (key y' hy').symm)
  rw [CouponModel.cohomologyClass_eq hι hout hfig' (CouponModel.sideClass κ hκ _ hT
    fun k => if U[k].2 then -d k else d k) ⟨j, hm, hj, CouponModel.map_sideClass κ hκ
      (IsStandardSphere.point_mem U d hd) j (fun x => (congrArg ι (hj x)).trans (hout x.1)) hT
        (subsingleton_preimage_range_const bottomPole) hm _⟩]
  have hz : ∀ x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∃ n : ℤ, x = ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ↔
        x ∈ AddSubgroup.zmultiples ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun x => by
    rw [AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun n => ?_
    rw [← QuotientAddGroup.mk_zsmul, zsmul_one, eq_comm]
  rw [hz, CouponModel.sideClass, map_sum]
  refine sum_mem fun k _ => ?_
  by_cases hk : (k : ℕ) = 0
  · rw [dif_pos hk, map_zero]
    exact zero_mem _
  · rw [dif_neg hk, evalLoop_windingClass]
    have := (hz _).1 (hn k)
    refine zsmul_mem ?_ _
    split_ifs
    · exact neg_mem this
    · exact this

/-- A module whose degree is not an integer is projective. -/
theorem projective_of_hasDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : ∀ n : ℤ, g ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r g V) : Projective V := by
  obtain ⟨n, γ, ι, π, -, -, h1, h2⟩ := WeightModuleB.exists_typicalModule_decomposition V
    (WeightModuleB.ne_intCast_of_hasDegree (fun ⟨n, hn⟩ => hg n hn.symm) hV)
  refine ⟨fun f e _ => ?_⟩
  have := fun i => WeightModuleB.projective_typicalModule (r := r) (Or.inl (h2 i).1)
  refine ⟨∑ i, π i ≫ Projective.factorThru (ι i ≫ f) e, ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, Projective.factorThru_comp]
  simp only [← Category.assoc, ← Preadditive.sum_comp, h1, Category.id_comp]

/-- **Existence**: for the standard sphere of the sequence `U` there is a ball with the coupon `f`
exactly when one of the colours is projective; otherwise it is not admissible.  For example there is
no ball without legs. -/
theorem exists_isCouponBall_iff (hS : IsStandardSphere U S)
    (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) :
    (∃ M : DecoratedCobordism (DecoratedSurface.empty r) S, IsCouponBall f M) ↔
      ∃ k : Fin U.length, Projective U[k].1 := by
  obtain ⟨d, hd, h0, rfl⟩ := hS
  constructor
  · rintro ⟨M, hM⟩
    by_cases hn : ∀ k, ∃ n : ℤ, d k = ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    · have he : Disjoint (connectedComponent (M.toBordismB.outEnd bottomPole))
          (range M.toBordismB.inEnd) := disjoint_right.2 fun _ ⟨x, _⟩ => isEmptyElim x
      rcases M.admissible _ he with ⟨y, γ, -, h⟩ | ⟨hne, ρ, -, -, -, h⟩
      · obtain ⟨n, h'⟩ := exists_evalLoop_eq hM hn γ
        exact absurd h' (h n)
      · obtain ⟨k, hk⟩ := exists_ribbon_eq hM hne ρ
        exact ⟨k, hk ▸ h⟩
    · push Not at hn
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, projective_of_hasDegree hk (hd k)⟩
  · intro hp
    obtain ⟨B⟩ := UnitBall.nonempty_model
    exact ⟨_, isCouponBall_cobordism B f hp⟩

/-! ### Uniqueness -/

/-- Two balls with the same coupon are diffeomorphic. -/
theorem isDiffeomorphic (h : IsCouponBall f M) (h' : IsCouponBall f M') : M.IsDiffeomorphic M' := by
  obtain ⟨⟨d, hd, h0, rfl⟩, hs, ι, hι, hcol, hfig, hw⟩ := h
  obtain ⟨-, hs', ι', hι', hcol', hfig', hw'⟩ := h'
  exact CouponModel.isDiffeomorphic hι hcol (hfig.trans (couponFigure_eq f)) hι' hcol'
    (hfig'.trans (couponFigure_eq f)) (hw.trans hw'.symm)

/-- **The state of a coupon**: if one of the colours is projective, there is exactly one, and
otherwise there is none. -/
theorem isCouponState (hS : IsStandardSphere U S) (f : 𝟙_ (WeightModuleB r) ⟶ signedProduct U) :
    ((∃ k : Fin U.length, Projective U[k].1) → ∃! v : StateSpace r S, IsCouponState f v) ∧
      ((∃ v : StateSpace r S, IsCouponState f v) → ∃ k : Fin U.length, Projective U[k].1) := by
  constructor
  · intro hp
    obtain ⟨M, hM⟩ := (exists_isCouponBall_iff hS f).2 hp
    refine ⟨_, ⟨M, hM, rfl⟩, ?_⟩
    rintro _ ⟨M', hM', rfl⟩
    exact (isDiffeomorphic hM' hM).mk_eq_mk
  · rintro ⟨_, M, hM, -⟩
    exact (exists_isCouponBall_iff hS f).1 ⟨M, hM⟩

/-- The ball determines the coupon. -/
theorem eq_of_isCouponBall {f' : 𝟙_ (WeightModuleB r) ⟶ signedProduct U} (h : IsCouponBall f M)
    (h' : IsCouponBall f' M) : f = f' := by
  obtain ⟨-, -, ι, -, -, hfig, -⟩ := h
  obtain ⟨-, -, ι', -, -, hfig', -⟩ := h'
  obtain ⟨w, hw, hwf⟩ := (congrArg Prod.snd hfig).ge (mem_singleton _)
  have h1 := mem_singleton_iff.1 ((congrArg Prod.snd hfig').le (mem_image_of_mem _ hw))
  have h2 : Arrow.mk f = Arrow.mk f' := (congrArg Prod.snd hwf).symm.trans (congrArg Prod.snd h1)
  exact Arrow.mk_injective _ _ h2

/-- The weight of the ball is `0`. -/
theorem isCouponBall_weight_iff (h : IsCouponBall f M) (n : ℤ) :
    IsCouponBall f { M with weight := n } ↔ n = 0 := by
  obtain ⟨hS, hs, ι, h1, h2, h3, -⟩ := h
  exact ⟨fun ⟨_, _, _, _, _, _, h⟩ => h, fun h => ⟨hS, hs, ι, h1, h2, h3, h⟩⟩

end CouponBallSanity

end Published5
