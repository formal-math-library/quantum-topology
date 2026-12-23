/-
The balls with one coupon are a basis of the space of a sphere with a row.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Swap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallVector
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.RowSpan
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Slide
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing

/-!
# Balls as a basis

The pairing with the balls read backwards shows that balls with different coupons differ, and a
sphere with a row is spanned by as many vectors as there are morphisms from the unit into the
row.  So the balls with one coupon give an isomorphism, also for a sphere without points with
the coupon under a roof.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.bijective_ballMap`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.injective_ballMap_roof`.
-/

open scoped ContDiff
open Set Function AlgebraicTopology BordismB RibbonGraphB CategoryTheory MonoidalCategory
open DGGPR DGGPR.Spanning TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

theorem Placement.injOn_pos {n : ℕ} (π : Placement n) : InjOn π.pos (Iio n) := by
  have key : ∀ j < n, ∀ i < j, π.pos i < π.pos j := fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro i hi
      have h := (π.gap j hj).1
      have := (π.slope_mem j (by omega)).1
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · linarith
      · linarith [ih (by omega) i hi]
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key j hj i h).ne
  · exact h
  · exact absurd e (key i hi j h).ne'

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] [MonoidalCategory C]
  [RigidCategory C] in
/-- No points give no cylinder. -/
theorem cylinder_empty : (Boundary.empty : Boundary C).cylinder = ⊥ := by
  refine Prod.ext (eq_empty_of_forall_notMem ?_) rfl
  rintro _ ⟨a, ha, -⟩
  exact ha.elim

variable {Y : FreeMonoidalCategory (C × Bool)}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The pairing for a ball with a closed drawing.**  If the drawing is that of `F` followed by
`k` at the heights `h₀ + d z`, the ball paired with the empty cap gives the trace at the row
between them. -/
theorem HasInvariantValue.value_drawnBall_comp_drawnCap_closed (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ} {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (M : CGP.UnitBall.Model) (hY : RibbonDiagramB.ends Y ≠ [])
    (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (k : RibbonDiagramB C Y FreeMonoidalCategory.unit) {h₀ d : ℝ} (hh : 0 ≤ h₀) (hd : 0 < d)
    (hd₁ : h₀ + d ≤ 1)
    (Da : Diagram (Boundary.empty : Boundary C)
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (Db : Diagram
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (Boundary.empty : Boundary C))
    (ha : Da.figure = (F.comp k).figure.map (heightMap fun z => h₀ + d * z))
    (hb : Db.figure = (RibbonDiagramB.id
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).figure)
    (hA : (drawnBall M Da).IsAdmissible) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
        (T := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
          (drawnBall M Da) hA ≫
      Cob.homMk (S := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
        (T := 𝟙_ _) (drawnCap M Db) (isAdmissible_drawnCap M Db)) =
      D⁻¹ * I.modTrace ⟨RibbonDiagramB.obj Y, allProjective h _⟩
        (RibbonDiagramB.eval θ k ≫ RibbonDiagramB.eval θ F) := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.W M.W.reverse
  obtain ⟨G, h1, h2⟩ := Da.exists_isStack Db
  have hG : G.figure = Da.figure.map (squeeze false) ⊔ Db.figure.map (squeeze true) :=
    Prod.ext h1 h2
  obtain ⟨T', hfig, hgl⟩ := exists_isGluing_seamGraph M hg Da Db G hG
  have hX : (⟨X, T', 0⟩ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty).IsAdmissible :=
    hgl.isAdmissible hA (isAdmissible_drawnCap M Db)
  refine (congrArg T.value (Cob.homMk_comp hA (isAdmissible_drawnCap M Db) hX hgl)).trans ?_
  obtain ⟨e, he⟩ := exists_diffeomorph_twoBalls M hg
  obtain ⟨E₀, hE₀⟩ := RibbonDiagramB.isDrawn (F.comp k)
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := heightMap fun z => (h₀ + d * z) / 2 with hf
  have hf' : f = squeeze false ∘ heightMap fun z => h₀ + d * z :=
    funext fun p => Prod.ext rfl (Prod.ext rfl (by simp [hf, heightMap, squeeze, level]))
  have hh' : ContDiff ℝ ∞ fun z : ℝ => (h₀ + d * z) / 2 := by fun_prop
  have hS : ContDiff ℝ ∞ f := contDiff_heightMap hh'
  have hsq : Differentiable ℝ (squeeze false) :=
    (contDiff_squeeze false).differentiable (by simp)
  have hid : (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C _ _).figure = (⊥ : Figure C) := cylinder_empty
  have hmap0 : ∀ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (⊥ : Figure C).map g = ⊥ := fun g => by
    simp [Figure.map]
    rfl
  have hGE : G.figure = E₀.figure.map f := by
    rw [hG, ha, hb, hid, hmap0, sup_bot_eq, hE₀, Figure.map_map
      ((contDiff_heightMap (by fun_prop : ContDiff ℝ ∞ fun z : ℝ => h₀ + d * z)).differentiable
        (by simp)) hsq, hf']
  have hcone : ∀ p ∈ coneSlab, f p ∈ coneSlab := fun p hp => by
    have := mul_pos hd hp.1
    have := mul_lt_of_lt_one_right hd hp.2
    constructor <;> simp only [hf, heightMap] <;> linarith
  refine hT.value_sphere h ⟨X, T', 0⟩ hX rfl e he (χ := seamChart M j₁ j₂ ∘ f)
    ((contMDiffOn_seamChart M hg).comp hS.contMDiff.contMDiffOn hcone)
    ((injOn_seamChart M hg).comp (fun p _ q _ e => ?_) hcone) (fun p hp => ?_) (G := E₀) ?_ hY
    F k hE₀
  · exact heightMap_injective (fun a b hab => mul_left_cancel₀ hd.ne'
      (by linarith [show (h₀ + d * a) / 2 = (h₀ + d * b) / 2 from hab])) e
  · refine ((seamChart_spec M hg (hcone p hp)).2).comp (preservesAt_space_of_det3_pos ?_)
      (((contMDiffOn_seamChart M hg).contMDiffAt
        (isOpen_coneSlab.mem_nhds (hcone p hp))).mdifferentiableAt (by simp))
      (hS.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have hdiff : DifferentiableAt ℝ (fun z : ℝ => (h₀ + d * z) / 2) p.2.2 := by fun_prop
    simp only [hf, det3, fderiv_heightMap hdiff, heightLin_apply,
      show deriv (fun z : ℝ => (h₀ + d * z) / 2) p.2.2 = d / 2 by simp [deriv_div_const]]
    ring_nf
    linarith
  · rw [hfig, hGE]
    have hin : ∀ {q}, q ∈ E₀.support → f q ∈ coneSlab := fun hq =>
      hcone _ (support_subset_openCube_of_pts_eq_empty E₀ rfl rfl hq).2
    exact (image_map_of_eventuallyEq (χ := seamChart M j₁ j₂ ∘ f)
      (hS.differentiable (by simp)) E₀.figure (fun z _ => Filter.EventuallyEq.rfl)
      (fun z hz => ((contMDiffOn_seamChart M hg).contMDiffAt (isOpen_coneSlab.mem_nhds
        (hin (E₀.fst_mem_support_of_mem_figure hz)))).mdifferentiableAt (by simp))
      fun _ _ _ => rfl).symm

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The pairing for a ball closed by its roof.** -/
theorem HasInvariantValue.value_ballExpr_comp_drawnCap (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hT : HasInvariantValue I D T) (M : CGP.UnitBall.Model)
    (hY : RibbonDiagramB.ends Y ≠ []) (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (k : RibbonDiagramB C Y FreeMonoidalCategory.unit)
    (Da : Diagram (Boundary.empty : Boundary C)
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (Db : Diagram
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (Boundary.empty : Boundary C))
    (ha : Da.figure = (ballExpr F k).figure)
    (hb : Db.figure = (RibbonDiagramB.id
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).figure)
    (hA : (drawnBall M Da).IsAdmissible) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
        (T := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
          (drawnBall M Da) hA ≫
      Cob.homMk (S := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩)
        (T := 𝟙_ _) (drawnCap M Db) (isAdmissible_drawnCap M Db)) =
      D⁻¹ * I.modTrace ⟨RibbonDiagramB.obj Y, allProjective h _⟩
        (RibbonDiagramB.eval θ k ≫ RibbonDiagramB.eval θ F) := by
  refine (hT.value_drawnBall_comp_drawnCap_closed h M hY (F.comp (RibbonDiagramB.id Y)) k
    (h₀ := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) Da Db ?_ hb hA).trans ?_
  · rw [ha]
    show (RibbonDiagramB.id _).figure.map (squeeze false) ⊔
      ((F.comp (RibbonDiagramB.id Y)).comp k).figure.map (squeeze true) = _
    rw [show (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
        RibbonDiagramB C _ _).figure = (⊥ : Figure C) from cylinder_empty,
      show (⊥ : Figure C).map (squeeze false) = ⊥ by simp [Figure.map]; rfl, bot_sup_eq]
    congr 1
    funext p
    simp [squeeze, heightMap, level]
    ring
  · simp [RibbonDiagramB.eval]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] in
/-- The scalar of a theory does not vanish. -/
theorem inv_ne_zero_of_sq (h : IsModular ℂ θ) {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) :
    D⁻¹ ≠ 0 :=
  inv_ne_zero (by rintro rfl; exact h.premodularDim_ne_zero ℂ (by simpa using hD.symm))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Preadditive C] [Linear ℂ C] [BraidedCategory C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- A filling with zero vector pairs to zero. -/
theorem GraphTheory.value_comp_eq_zero (T : GraphTheory C) {X : Cob (cobordismLaws C)}
    {f : 𝟙_ (Cob (cobordismLaws C)) ⟶ X} (hf : T.vector f = 0) (g : X ⟶ 𝟙_ _) :
    T.value (f ≫ g) = 0 := by
  have e : T.functor.map g (T.vector f) = 0 := by rw [hf, map_zero]
  rw [T.map_vector, T.vector_closed] at e
  refine (smul_eq_zero.1 e).resolve_right fun h0 => one_ne_zero (α := ℂ) ?_
  have h1 := congrArg T.monoidal.εIso.inv h0
  rw [map_zero] at h1
  exact (Iso.hom_inv_id_apply T.monoidal.εIso (1 : ℂ)).symm.trans h1

/-- **Balls with different coupons differ.** -/
theorem HasInvariantValue.injective_ballMap (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D T)
    (hθ : RespectsEval θ T) (hproj : AllProjective C) (M : CGP.UnitBall.Model)
    (hY : RibbonDiagramB.ends Y ≠ []) :
    Injective (ballMap hproj hY M (RibbonDiagramB.id Y) hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => by_contra fun hne => ?_
  obtain ⟨f, hf⟩ := InvariantData.exists_trace_ne_zero h I hne
  obtain ⟨Db, hDb⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.coupon Y FreeMonoidalCategory.unit f)
  have hv := T.value_comp_eq_zero hg (Cob.homMk (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
    (T := 𝟙_ _) (drawnCap M Db) (isAdmissible_drawnCap M Db))
  rw [hT.value_drawnBall_comp_drawnCap M h hY _ _ _ Db (figure_couponDrawing _ g) hDb,
    mul_eq_zero] at hv
  refine hf ((congrArg (I.modTrace _) ?_).trans (hv.resolve_left (inv_ne_zero_of_sq h hD)))
  simp [ballExpr, RibbonDiagramB.eval]
  erw [Category.comp_id]
  rfl

/-- **A coupon under a closing roof** is seen by its vector. -/
theorem HasInvariantValue.injective_ballMap_roof (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D T)
    (hθ : RespectsEval θ T) (hproj : AllProjective C) (M : CGP.UnitBall.Model)
    (hY : RibbonDiagramB.ends Y ≠ []) (k : RibbonDiagramB C Y FreeMonoidalCategory.unit)
    [IsIso (RibbonDiagramB.eval θ k)] :
    Injective (ballMap hproj hY M k hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => by_contra fun hne => ?_
  obtain ⟨Db, hDb⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C _ _)
  have hv := T.value_comp_eq_zero hg (Cob.homMk
    (S := ⟨faceSphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)⟩) (T := 𝟙_ _)
    (drawnCap M Db) (isAdmissible_drawnCap M Db))
  rw [hT.value_ballExpr_comp_drawnCap h M hY _ k _ Db (figure_couponDrawing _ g) hDb,
    mul_eq_zero] at hv
  have h0 := hv.resolve_left (inv_ne_zero_of_sq h hD)
  obtain ⟨f, hf⟩ := InvariantData.exists_trace_ne_zero h I hne
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  let ek : RibbonDiagramB.obj Y ⟶ 𝟙_ C := RibbonDiagramB.eval θ k
  have : IsIso ek := inferInstanceAs (IsIso (RibbonDiagramB.eval θ k))
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) (inv ek ≫ f)
  have hfk : f = c • ek := by
    rw [← IsIso.hom_inv_id_assoc ek f, ← hc]
    erw [Linear.comp_smul, Category.comp_id]
  have e : f ≫ g = c • (ek ≫ g) := by
    rw [hfk]
    exact Linear.smul_comp _ _ _ _ _ _
  refine hf ?_
  rw [e, map_smul, smul_eq_zero]
  exact Or.inr h0

/-- **The balls with one coupon are a basis** of the space of a sphere with a placed row. -/
theorem HasInvariantValue.bijective_ballMap (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} {T : GraphTheory C} (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D T)
    (hθ : RespectsEval θ T) (hproj : AllProjective C) (M : CGP.UnitBall.Model)
    (hY : RibbonDiagramB.ends Y ≠ []) {n : ℕ} {π : Placement n} {l : Fin n → C}
    (hπ : IsPlacedRow π l Y) :
    Bijective (ballMap hproj hY M (RibbonDiagramB.id Y) hθ) := by
  have := h.1.1
  have : FiniteDimensional ℂ (𝟙_ C ⟶ RibbonDiagramB.obj Y) := IsLocallyFinite.finite_hom _ _
  have hinj := hT.injective_ballMap h hD hθ hproj M hY
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
  have hlen : (RibbonDiagramB.ends Y).length = n := hπ.length_ends
  have hrow : ∀ j : Fin (RibbonDiagramB.ends Y).length,
      (RibbonDiagramB.ends Y)[(j : ℕ)] = (l (j.cast hlen), true) := fun j => by
    have e := List.getElem_of_eq hπ (i := (j : ℕ))
      (by simp [RibbonDiagramB.length_places])
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, Prod.mk.injEq] at e
    exact e.2.2
  have hmem : ∀ j : Fin (RibbonDiagramB.ends Y).length,
      ((((1 / 2 : ℝ), π.pos (j : ℕ) + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (j.cast hlen), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈ (RibbonDiagramB.boundary Y).pts := fun j => by
    rw [hπ.boundary_pts]
    exact ⟨j.cast hlen, rfl⟩
  let p : Fin (RibbonDiagramB.ends Y).length →
      MarkedPoint C (faceSphere (RibbonDiagramB.boundary Y)).surface :=
    fun j => faceMark (RibbonDiagramB.boundary Y) ⟨_, hmem j⟩
  have hp : Injective p := fun a b e => by
    have h1 := congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => x.1.2)
      (congrArg Subtype.val (injective_faceMark_pt _ (congrArg MarkedPoint.pt e)))
    refine Fin.ext (π.injOn_pos (by simp [← hlen]) (by simp [← hlen]) ?_)
    simpa using h1
  have hmarks : (faceSphere (RibbonDiagramB.boundary Y)).marks = range p := by
    refine Subset.antisymm ?_ (by rintro _ ⟨j, rfl⟩; exact mem_range_self _)
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨k, hk⟩ := hπ.boundary_pts ▸ ha
    exact ⟨k.cast hlen.symm, congrArg (faceMark _) (Subtype.ext hk)⟩
  have : ConnectedSpace (faceSphere (RibbonDiagramB.boundary Y)).surface.carrier :=
    CGP.connectedSpace_sphere
  have : Subsingleton
      (singularCohomologyB ℝ (faceSphere (RibbonDiagramB.boundary Y)).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  refine (hT.finrank_sphere_le h hD _ _ hY p hp hmarks hrow).trans_eq ?_
  have hobj : (RibbonDiagramB.ends Y).map endColour = RibbonDiagramB.endObjs Y := by
    rw [RibbonDiagramB.endObjs_eq_map]
    refine List.map_congr_left fun a _ => ?_
    obtain ⟨V, b⟩ := a
    cases b <;> rfl
  exact (Linear.homCongr ℂ (Iso.refl (𝟙_ C))
    (eqToIso (congrArg RibbonGraphB.tensorList hobj) ≪≫ RibbonDiagramB.rowIso Y)).finrank_eq

end BordismPresentation.ModularFunctor

end
