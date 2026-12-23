import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClopenParts
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorGlue
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing

/-!
# Classes dual to the middle circles of a composite

A function to the circle that winds once across some of the middle circles of a composite and is
constant elsewhere gives a class that vanishes on both pieces. Paired with a class it gives the
values of that class on those circles, so a class orthogonal to all classes that vanish on both
pieces vanishes on the middle circles.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

section Winding

variable {X : Type} [TopologicalSpace X]

/-- The number of turns a nowhere zero function makes along an edge. -/
def turnCochain (φ : C(X, {z : ℂ // z ≠ 0})) (σ : SingularSimplex X 1) : ℝ :=
  (logIncrement φ σ 0 1).im / (2 * Real.pi)

theorem isRealOneCocycle_turnCochain (φ : C(X, {z : ℂ // z ≠ 0})) :
    IsRealOneCocycle (turnCochain φ) := fun σ ↦ by
  simp only [turnCochain, ← σ.face_one_eq_edge, ← σ.face_two_eq_edge, ← σ.face_zero_eq_edge,
    logIncrement_face]
  rw [← add_div, ← Complex.add_im]
  congr 2
  simp only [logIncrement, Fin.succAbove, Fin.lt_def]
  norm_num

/-- Where the function is the exponential of `2πi F` the turns are the increase of `F`. -/
theorem turnCochain_eq_sub {φ : C(X, {z : ℂ // z ≠ 0})} {A : Type} [TopologicalSpace A]
    (f : C(A, X)) (F : C(A, ℝ))
    (h : ∀ p, ((φ (f p)) : ℂ) = Complex.exp ((2 * Real.pi * F p : ℝ) * Complex.I))
    (σ : SingularSimplex A 1) :
    turnCochain φ (f.comp σ) = F (σ (simplexVertex 1)) - F (σ (simplexVertex 0)) := by
  let L : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun p ↦ ((2 * Real.pi * F (σ p) : ℝ) : ℂ) * Complex.I,
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (F.continuous.comp σ.continuous))).mul continuous_const⟩
  rw [turnCochain, logIncrement_eq φ (f.comp σ) L fun p ↦ (h (σ p)).symm]
  simp [L]
  field_simp

end Winding

/-- A function supported on a compact part of an open subspace extends by zero. -/
theorem continuous_extend_zero {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {e : A → B} (he : IsOpenEmbedding e) {g : A → ℝ} (hg : Continuous g) {K : Set A}
    (hK : IsCompact K) (h : ∀ a ∉ K, g a = 0) : Continuous (Function.extend e g 0) := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  by_cases hb : b ∈ range e
  · obtain ⟨a, rfl⟩ := hb
    rw [← he.continuousAt_iff]
    exact hg.continuousAt.congr (Eventually.of_forall fun a ↦
      (he.injective.extend_apply g 0 a).symm)
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    have hm : (e '' K)ᶜ ∈ 𝓝 b := (hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨a, _, ha⟩ ↦ hb ⟨a, ha⟩
    filter_upwards [hm] with b' hb'
    by_cases h' : ∃ a, e a = b'
    · obtain ⟨a, rfl⟩ := h'
      rw [he.injective.extend_apply, h a fun ha ↦ hb' ⟨a, ha, rfl⟩]
    · rw [Function.extend_apply' _ _ _ h']
      rfl

namespace Bordism

open FiniteGauge (inInclusion outInclusion)
open Canon.Manifold (halfLineCoord)

variable {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism Y Z)

open scoped Classical in
/-- The half of the step across the middle circles in `U`, as a function on a collar. -/
def stepHeight (U : Set Y.carrier) (r : ℝ) (p : Y.Collar) : ℝ :=
  (if p.1 ∈ U then r else 0) * max (1 - halfLineCoord p.2) 0

theorem continuous_stepHeight {U : Set Y.carrier} (hU : IsClopen U) (r : ℝ) :
    Continuous (stepHeight U r) := by
  classical
  refine Continuous.mul ?_ ((continuous_const.sub
    (Manifold.continuous_halfLineCoord.comp continuous_snd)).max continuous_const)
  have hif : Continuous fun y : Y.carrier ↦ if y ∈ U then r else 0 :=
    continuous_if (fun y hy ↦ by
      rw [show {a | a ∈ U} = U from rfl, hU.frontier_eq] at hy
      exact hy.elim)
      continuousOn_const continuousOn_const
  exact hif.comp continuous_fst

theorem exists_stepExtension {B : Type} [TopologicalSpace B] [T2Space B] {e : Y.Collar → B}
    (he : IsOpenEmbedding e) {U : Set Y.carrier} (hU : IsClopen U) (r : ℝ) :
    ∃ F : C(B, ℝ), (∀ p, F (e p) = stepHeight U r p) ∧ ∀ b ∉ range e, F b = 0 := by
  have hK : IsCompact ((univ : Set Y.carrier) ×ˢ
      (Manifold.halfLineMk '' Icc (0 : ℝ) 1)) :=
    isCompact_univ.prod (isCompact_Icc.image Manifold.continuous_halfLineMk)
  refine ⟨⟨Function.extend e (stepHeight U r) 0,
    continuous_extend_zero he (continuous_stepHeight hU r) hK fun p hp ↦ ?_⟩,
    fun p ↦ he.injective.extend_apply _ _ p,
    fun b hb ↦ Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩⟩
  rw [stepHeight, max_eq_right, mul_zero]
  by_contra! h
  refine hp ⟨trivial, halfLineCoord p.2, ⟨Manifold.halfLineCoord_nonneg _, by linarith⟩, ?_⟩
  exact Manifold.halfLineMk_coord _

/-- A class of a composite that is orthogonal to the classes vanishing on both pieces vanishes on
the middle circles. -/
theorem map_middle_eq_zero_of_orthogonal {v : (W.comp V).interiorCohomology}
    (h : ∀ w : (W.comp V).interiorCohomology, RealFirstCohomology.map (W.compLeft V) w.1 = 0 →
      RealFirstCohomology.map (W.compRight V) w.1 = 0 → (W.comp V).interiorCupForm w v = 0) :
    RealFirstCohomology.map ((W.compLeft V).comp (outInclusion W))
      (v : RealFirstCohomology (W.comp V).carrier) = 0 := by
  classical
  set i : C(Y.carrier, (W.comp V).carrier) := (W.compLeft V).comp (outInclusion W) with hi
  have he : IsEmbedding (W.comp V).boundaryInclusion :=
    ((W.comp V).boundaryInclusion.continuous.isClosedEmbedding fun a a' e ↦
      (Prod.ext_iff.1 ((W.comp V).isOpenEmbedding_collars.injective e)).1).isEmbedding
  obtain ⟨b, hb, nb⟩ := exists_isRepresentedBy_null he v.2
  have hbc := isRealOneCocycle_of_cycleClass hb
  let B : SingularSimplex Y.carrier 1 → ℝ := fun σ ↦ b (i.comp σ)
  have hB : (RealFirstCohomology.map i v.1).IsRepresentedBy B :=
    RealFirstCohomology.IsRepresentedBy.map hb i
  obtain ⟨zX, hX⟩ := exists_isFundamentalCycle (m := 0) X.orientation
  obtain ⟨zY, hY⟩ := exists_isFundamentalCycle (m := 0) Y.orientation
  obtain ⟨zZ, hZ⟩ := exists_isFundamentalCycle (m := 0) Z.orientation
  obtain ⟨c, hc, hcb⟩ := W.exists_isFundamentalCycle_boundary_eq_zsmul hX hY
  obtain ⟨c', hc', hcb'⟩ := V.exists_isFundamentalCycle_boundary_eq_zsmul hY hZ
  obtain ⟨hC, -⟩ := W.isFundamentalCycle_comp_zsmul V hX hZ hc hcb hc' hcb'
  suffices key : ∀ U, IsClopen U → evalChain B (chainPart U 1 zY) = 0 by
    refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := cycleClass_surjective x
    rw [← hB z]
    exact Y.eval_eq_zero_of_clopen_parts (f := evalChain B)
      (fun w ↦ by
        rw [hB ⟨_, singularBoundary_boundary w⟩,
          (cycleClass_eq_zero_iff _).2 ⟨w, rfl⟩, map_zero])
      hY key z.2
  intro U hU
  obtain ⟨F, hF, hF'⟩ := exists_stepExtension W.isOpenEmbedding_outCollar hU (1 / 2)
  obtain ⟨G, hG, hG'⟩ := exists_stepExtension V.isOpenEmbedding_inCollar hU (-(1 / 2))
  have hFy : ∀ y, F (outInclusion W y) = if y ∈ U then 1 / 2 else 0 := fun y ↦ by
    show F (W.outCollar (y, 0)) = _
    rw [hF, stepHeight, Manifold.halfLineCoord_zero]
    simp
  have hGy : ∀ y, G (inInclusion V y) = if y ∈ U then -(1 / 2) else 0 := fun y ↦ by
    show G (V.inCollar (y, 0)) = _
    rw [hG, stepHeight, Manifold.halfLineCoord_zero]
    simp
  have hFx : ∀ x, F (inInclusion W x) = 0 := fun x ↦
    hF' _ fun ⟨p, hp⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨(x, 0), rfl⟩ ⟨p, hp⟩
  have hGz : ∀ z, G (outInclusion V z) = 0 := fun z ↦
    hG' _ fun ⟨p, hp⟩ ↦ disjoint_left.1 V.disjoint_collars ⟨p, hp⟩ ⟨(z, 0), rfl⟩
  let E : ℝ → {z : ℂ // z ≠ 0} := fun t ↦
    ⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I), Complex.exp_ne_zero _⟩
  have hE : Continuous E := Continuous.subtype_mk (by fun_prop) _
  have hglue : ∀ y, E (F ((W.gluing V).collar₁ (y, 0))) = E (G ((W.gluing V).collar₂ (y, 0))) := by
    intro y
    show E (F (outInclusion W y)) = E (G (inInclusion V y))
    rw [hFy, hGy]
    split_ifs
    · refine Subtype.ext ?_
      show Complex.exp _ = Complex.exp _
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    · rfl
  let φ : C((W.comp V).carrier, {z : ℂ // z ≠ 0}) :=
    ⟨(W.gluing V).desc (fun w ↦ E (F w)) (fun w ↦ E (G w)) hglue,
      (W.gluing V).continuous_desc (hE.comp F.continuous) (hE.comp G.continuous)⟩
  obtain ⟨w₀, hw₀⟩ := exists_isRepresentedBy_of_isRealOneCocycle (isRealOneCocycle_turnCochain φ)
  have hl : ∀ σ, turnCochain φ ((W.compLeft V).comp σ) =
      F (σ (simplexVertex 1)) - F (σ (simplexVertex 0)) :=
    turnCochain_eq_sub (W.compLeft V) F fun _ ↦ rfl
  have hr : ∀ σ, turnCochain φ ((W.compRight V).comp σ) =
      G (σ (simplexVertex 1)) - G (σ (simplexVertex 0)) :=
    turnCochain_eq_sub (W.compRight V) G fun _ ↦ rfl
  have hnull : ∀ σ : SingularSimplex (W.comp V).carrier 1,
      range σ ⊆ range (W.comp V).boundaryInclusion → turnCochain φ σ = 0 := fun σ hσ ↦ by
    rw [show σ = (ContinuousMap.id _).comp σ from rfl,
      show turnCochain φ ((ContinuousMap.id _).comp σ) = (0 : ℝ) - 0 from ?_, sub_zero]
    let L : C(stdSimplex ℝ (Fin 2), ℂ) := ContinuousMap.const _ 0
    rw [turnCochain, ContinuousMap.id_comp, logIncrement_eq φ σ L fun p ↦ ?_]
    · simp [L]
    · obtain ⟨x | z, hz⟩ := hσ ⟨p, rfl⟩
      · rw [← hz, show (φ ((W.comp V).boundaryInclusion (Sum.inl x)) : ℂ) =
          (E (F (inInclusion W x)) : ℂ) from rfl, hFx]
        simp [L, E]
      · rw [← hz, show (φ ((W.comp V).boundaryInclusion (Sum.inr z)) : ℂ) =
          (E (G (outInclusion V z)) : ℂ) from rfl, hGz]
        simp [L, E]
  have hmap : ∀ {A : Type} [TopologicalSpace A] (f : C(A, (W.comp V).carrier))
      (g : SingularSimplex A 0 → ℝ),
      (∀ σ : SingularSimplex A 1,
        turnCochain φ (f.comp σ) = g (σ.vertex 1) - g (σ.vertex 0)) →
        RealFirstCohomology.map f w₀ = 0 := fun {A} _ f g hg ↦ AddMonoidHom.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := cycleClass_surjective x
    rw [← RealFirstCohomology.IsRepresentedBy.map hw₀ f z,
      show evalChain (fun σ : SingularSimplex A 1 ↦ turnCochain φ (f.comp σ)) =
        (evalChain g).comp (singularBoundary A 0) from singularChains_addHom_ext fun σ ↦ by
          simp [σ.singularBoundary_eq_vertex, hg],
      AddMonoidHom.comp_apply, show singularBoundary A 0 z.1 = 0 from z.2, map_zero]
    rfl
  let fF : SingularSimplex W.carrier 0 → ℝ := fun ρ ↦ F (ρ (simplexVertex 0))
  let fG : SingularSimplex V.carrier 0 → ℝ := fun ρ ↦ G (ρ (simplexVertex 0))
  have hvert : ∀ {A : Type} [TopologicalSpace A] (σ : SingularSimplex A 1) (k : Fin 2),
      (σ.vertex k) (simplexVertex 0) = σ (simplexVertex k) := fun {A} _ σ k ↦
    congrArg σ (stdSimplex.map_vertex _ _)
  have hlf : ∀ σ : SingularSimplex W.carrier 1,
      turnCochain φ ((W.compLeft V).comp σ) = fF (σ.vertex 1) - fF (σ.vertex 0) :=
    fun σ ↦ by simp only [fF, hvert, hl]
  have hrf : ∀ σ : SingularSimplex V.carrier 1,
      turnCochain φ ((W.compRight V).comp σ) = fG (σ.vertex 1) - fG (σ.vertex 0) :=
    fun σ ↦ by simp only [fG, hvert, hr]
  have hw₁ := hmap _ fF hlf
  have hw₂ := hmap _ fG hrf
  have hint : w₀ ∈ (W.comp V).interiorCohomology :=
    AddMonoidHom.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := cycleClass_surjective x
      rw [← RealFirstCohomology.IsRepresentedBy.map hw₀ _ z]
      refine (evalChain_eq_zero_of_null (S := univ) (fun σ _ ↦ hnull _ ?_) ?_).trans rfl
      · rintro _ ⟨t, rfl⟩
        exact ⟨σ t, rfl⟩
      · rw [chainsWithin_univ]; exact AddSubgroup.mem_top _
  have e := h ⟨w₀, hint⟩ hw₁ hw₂
  rw [(W.comp V).interiorCupForm_eq_evalChain_of_isFundamentalCycle hC hw₀ hb hnull, map_add,
    evalChain_cup_pushChain, evalChain_cup_pushChain] at e
  have hbl : IsRealOneCocycle fun σ : SingularSimplex W.carrier 1 ↦ b ((W.compLeft V).comp σ) :=
    isRealOneCocycle_of_cycleClass (RealFirstCohomology.IsRepresentedBy.map hb (W.compLeft V))
  have hbr : IsRealOneCocycle fun σ : SingularSimplex V.carrier 1 ↦ b ((W.compRight V).comp σ) :=
    isRealOneCocycle_of_cycleClass (RealFirstCohomology.IsRepresentedBy.map hb (W.compRight V))
  have e₁ := evalChain_cup_coboundary hlf hbl c
  have e₂ := evalChain_cup_coboundary hrf hbr c'
  have hpush : ∀ {A A' : Type} [TopologicalSpace A] [TopologicalSpace A'] (f : C(A, A'))
      (a : SingularSimplex A' 1 → ℝ) (z : singularChains A 1),
      evalChain a (pushChain f 1 z) = evalChain (fun σ ↦ a (f.comp σ)) z :=
    fun {A A'} _ _ f a z ↦ DFunLike.congr_fun
      (singularChains_addHom_ext (f := (evalChain a).comp (pushChain f 1)) fun σ ↦ by
        simp) z
  rw [hcb, map_zsmul, map_sub, hpush, hpush] at e₁
  rw [hcb', map_zsmul, map_sub, hpush, hpush] at e₂
  replace e : evalChain (realCupCochain (fun σ ↦ turnCochain φ ((W.compLeft V).comp σ))
      fun σ : SingularSimplex W.carrier 1 ↦ b ((W.compLeft V).comp σ)) c +
      evalChain (realCupCochain (fun σ ↦ turnCochain φ ((W.compRight V).comp σ))
        fun σ : SingularSimplex V.carrier 1 ↦ b ((W.compRight V).comp σ)) c' = 0 := e
  rw [show evalChain (realCupCochain _ _) c = _ from e₁,
    show evalChain (realCupCochain _ _) c' = _ from e₂] at e
  have hX0 : ∀ σ : SingularSimplex X.carrier 1,
      fF (SingularSimplex.vertex ((inInclusion W).comp σ) 0) *
        b ((W.compLeft V).comp ((inInclusion W).comp σ))
        = 0 := fun σ ↦ by
    simp only [fF, hvert, ContinuousMap.comp_apply, hFx, zero_mul]
  have hZ0 : ∀ σ : SingularSimplex Z.carrier 1,
      fG (SingularSimplex.vertex ((outInclusion V).comp σ) 0) *
        b ((W.compRight V).comp ((outInclusion V).comp σ))
        = 0 := fun σ ↦ by
    simp only [fG, hvert, ContinuousMap.comp_apply, hGz, zero_mul]
  have hYl : ∀ σ : SingularSimplex Y.carrier 1,
      fF (SingularSimplex.vertex ((outInclusion W).comp σ) 0) *
        b ((W.compLeft V).comp ((outInclusion W).comp σ))
        = (if σ (simplexVertex (Fin.last 1)) ∈ U then 1 / 2 * B σ else 0) := fun σ ↦ by
    have hm : σ (simplexVertex 0) ∈ U ↔ σ (simplexVertex (Fin.last 1)) ∈ U := by
      rcases range_subset_or_of_isClopen hU σ with h' | h'
      · exact iff_of_true (h' ⟨_, rfl⟩) (h' ⟨_, rfl⟩)
      · exact iff_of_false (h' ⟨_, rfl⟩) (h' ⟨_, rfl⟩)
    simp only [fF, hvert, ContinuousMap.comp_apply, hFy, hm, ite_mul, zero_mul]
    rfl
  have hYr : ∀ σ : SingularSimplex Y.carrier 1,
      fG (SingularSimplex.vertex ((inInclusion V).comp σ) 0) *
        b ((W.compRight V).comp ((inInclusion V).comp σ))
        = (if σ (simplexVertex (Fin.last 1)) ∈ U then -(1 / 2) * B σ else 0) := fun σ ↦ by
    have hm : σ (simplexVertex 0) ∈ U ↔ σ (simplexVertex (Fin.last 1)) ∈ U := by
      rcases range_subset_or_of_isClopen hU σ with h' | h'
      · exact iff_of_true (h' ⟨_, rfl⟩) (h' ⟨_, rfl⟩)
      · exact iff_of_false (h' ⟨_, rfl⟩) (h' ⟨_, rfl⟩)
    simp only [fG, hvert, ContinuousMap.comp_apply, hGy, hm, ite_mul, zero_mul,
      show (W.compRight V).comp ((inInclusion V).comp σ) = i.comp σ from
        ContinuousMap.ext fun t ↦
          (DFunLike.congr_fun (W.compLeft_outInclusion V) (σ t)).symm]
    rfl
  simp only [hX0, hZ0, hYl, hYr] at e
  have hscale : ∀ r : ℝ, evalChain (fun σ : SingularSimplex Y.carrier 1 ↦
      if σ (simplexVertex (Fin.last 1)) ∈ U then r * B σ else 0) zY =
        r * evalChain B (chainPart U 1 zY) := fun r ↦ by
    rw [evalChain_chainPart]
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (g := (AddMonoidHom.mulLeft r).comp (evalChain fun σ : SingularSimplex Y.carrier 1 ↦
        if σ (simplexVertex (Fin.last 1)) ∈ U then B σ else 0)) fun σ ↦ ?_) zY
    simp [mul_ite]
  have hzero : ∀ {A : Type} [TopologicalSpace A] (z : singularChains A 1),
      evalChain (fun _ : SingularSimplex A 1 ↦ (0 : ℝ)) z = 0 := fun {A} _ z ↦
    DFunLike.congr_fun (singularChains_addHom_ext (g := 0) fun σ ↦ by simp) z
  rw [hzero, hzero, hscale, hscale] at e
  norm_num at e
  linarith

end Bordism

end Canon

end
