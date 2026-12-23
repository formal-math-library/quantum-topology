/-
A closed surface minus discs round marked points as a glued planar surface.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarGluing

/-!
# Gluings with free circles round marked points

Removing small discs round marked points from a closed surface leaves a planar surface with glued
circles, one circle round each point staying free.

## Main results

* `Surface.exists_holed_gluing`
-/

noncomputable section

open Set Function Metric Topology Manifold3
open scoped Manifold

namespace Surface

variable {X : Type} [TopologicalSpace X]

/-- The plane mapped onto the disc of radius `s`, the unit disc to that of radius `s / 2`. -/
private def halfDisc (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  discMap 0 s ((√3)⁻¹ • Complex.orthonormalBasisOneI.repr.symm v)

private theorem isOpenEmbedding_halfDisc {s : ℝ} (hs : 0 < s) :
    IsOpenEmbedding (halfDisc s) :=
  (isOpenEmbedding_discMap 0 hs).comp
    ((Homeomorph.smulOfNeZero (α := ℂ) ((√3)⁻¹ : ℝ) (by positivity)).isOpenEmbedding.comp
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding)

private theorem norm_halfDisc {s : ℝ} (hs : 0 < s) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖halfDisc s v‖ = s * ‖v‖ / √(3 + ‖v‖ ^ 2) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [halfDisc, discMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_smul, norm_inv, Real.norm_of_nonneg h3.le, LinearIsometryEquiv.norm_map]
  have e : 1 + ((√3)⁻¹ * ‖v‖) ^ 2 = (3 + ‖v‖ ^ 2) / 3 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [e, Real.sqrt_div (by positivity)]
  field_simp

private theorem norm_halfDisc_lt {s : ℝ} (hs : 0 < s) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖halfDisc s v‖ < s := by
  rw [norm_halfDisc hs, div_lt_iff₀ (by positivity)]
  refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) hs
  linarith

private theorem norm_halfDisc_le_iff {s : ℝ} (hs : 0 < s) (v : EuclideanSpace ℝ (Fin 2)) :
    (‖halfDisc s v‖ < s / 2 ↔ ‖v‖ < 1) ∧ (‖halfDisc s v‖ = s / 2 ↔ ‖v‖ = 1) := by
  have hr : √(3 + ‖v‖ ^ 2) ^ 2 = 3 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 < √(3 + ‖v‖ ^ 2) := by positivity
  have hn := norm_nonneg v
  rw [norm_halfDisc hs]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ h0 two_pos]
    constructor <;> intro h
    · nlinarith [lt_of_mul_lt_mul_left (show s * (‖v‖ * 2) < s * √(3 + ‖v‖ ^ 2) by linarith) hs.le]
    · have : ‖v‖ * 2 < √(3 + ‖v‖ ^ 2) := by nlinarith
      nlinarith
  · rw [div_eq_div_iff h0.ne' two_ne_zero, mul_assoc, mul_right_inj' hs.ne']
    constructor <;> intro h <;> nlinarith

/-- A point of the circle of radius `s / 2` in the source of `halfDisc`. -/
private theorem halfDisc_circlePlane {s : ℝ} (hs : 0 < s) (z : Circle) :
    halfDisc s (circlePlane z) = ((s / 2 : ℝ) : ℂ) * z := by
  have h1 : Complex.orthonormalBasisOneI.repr.symm (circlePlane z) = (z : ℂ) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [circlePlane]
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [halfDisc, h1, discMap, zero_add, norm_smul, norm_inv, Real.norm_of_nonneg h3.le,
    Circle.norm_coe, mul_one, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [inv_pow, Real.sq_sqrt (by norm_num), show (1 : ℝ) + 3⁻¹ = 2 ^ 2 / 3 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  field_simp

/-- **A holed gluing.**  Outside small discs round marked points of a closed surface lies a planar
surface with glued circles, whose free circles go round the points. -/
theorem exists_holed_gluing [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {m : ℕ} {ψ : Fin m → ℂ → X} (hψ : ∀ i, IsOpenEmbedding (ψ i))
    (hinj : Injective fun i => ψ i 0) :
    ∃ (a b : ℕ) (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (γf : Fin a → Circle → P) (γt : Fin b → Bool → Circle → P) (γd : Fin m → Circle → P)
      (q : P → X) (s : ℝ),
      IsOfType P 0 (a + 2 * b + m) 0 ∧ IsCircleGluing γf γt γd q ∧
      (∀ x, ¬ IsPlanarAt x → ∃ k u, x = gluingCircles γf γt γd k u) ∧
      0 < s ∧ (Pairwise fun i j => Disjoint (ψ i '' closedBall 0 s) (ψ j '' closedBall 0 s)) ∧
      range q = (⋃ i, ψ i '' ball 0 s)ᶜ ∧
      (∀ x i, q x ∈ ψ i '' closedBall 0 s → ∃ u, x = γd i u) ∧
      ∀ i (u : Circle), q (γd i u) = ψ i ((s : ℂ) * u) := by
  classical
  obtain ⟨a, b, P, _, _, _, γf, γt, q, σ, hP, hq, hqs, hσ, hσd, hσO⟩ :=
    exists_planar_gluing hψ hinj
  obtain ⟨hqU, hone⟩ := hq.isOpenEmbedding_planar hqs
  -- the discs lifted to the planar points
  have hmemO : ∀ i v, ψ i (halfDisc σ v) ∈ range fun x : {x : P // IsPlanarAt x} => q x := by
    intro i v
    obtain ⟨x, hx, hxe⟩ :=
      hσO i (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_halfDisc_lt hσ v).le))
    exact ⟨⟨x, hx⟩, hxe⟩
  choose lift hlift using hmemO
  have hlo : ∀ i, IsOpenEmbedding (lift i) := fun i =>
    IsOpenEmbedding.of_comp _ hqU (by
      rw [show (fun x : {x : P // IsPlanarAt x} => q x) ∘ lift i = ψ i ∘ halfDisc σ from
        funext fun v => hlift i v]
      exact (hψ i).comp (isOpenEmbedding_halfDisc hσ))
  let d : Fin m → EuclideanSpace ℝ (Fin 2) → P := fun i v => lift i v
  have hd : ∀ i, IsOpenEmbedding (d i) := fun i =>
    (isOpen_setOf_isPlanarAt (X := P)).isOpenEmbedding_subtypeVal.comp (hlo i)
  have hdq : ∀ i v, q (d i v) = ψ i (halfDisc σ v) := hlift
  -- a point over a closed disc is in the lifted disc
  have hback : ∀ x i, q x ∈ ψ i '' closedBall 0 (σ / 2) → ∃ v, ‖v‖ ≤ 1 ∧ x = d i v := by
    rintro x i ⟨z, hz, hzx⟩
    have hz' : z ∈ range (halfDisc σ) := by
      obtain ⟨w, hw⟩ : ∃ w, discMap 0 σ w = z := by
        rw [mem_closedBall_zero_iff] at hz
        have hzt : z ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) σ).target := by
          rw [OpenPartialHomeomorph.univBall_target _ hσ, mem_ball_zero_iff]
          linarith
        exact ⟨_, (congrFun (discMap_eq_univBall 0 hσ) _).trans
          ((OpenPartialHomeomorph.univBall (0 : ℂ) σ).right_inv hzt)⟩
      exact ⟨Complex.orthonormalBasisOneI.repr (√3 • w), by
        rw [halfDisc, LinearIsometryEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ (by positivity), one_smul, hw]⟩
    obtain ⟨v, rfl⟩ := hz'
    refine ⟨v, ?_, (hone _ _ (lift i v).2 ((hdq i v).trans hzx)).symm⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ((norm_halfDisc_le_iff hσ v).1.1 h).le
    · exact ((norm_halfDisc_le_iff hσ v).2.1 h).le
  -- the surface outside the discs
  set T : Set P := (⋃ i, d i '' ball 0 1)ᶜ with hT
  have hTc : IsClosed T := (isOpen_iUnion fun i => (hd i).isOpenMap _ isOpen_ball).isClosed_compl
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
    refine disjoint_left.1 (hσd hij)
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_halfDisc_lt hσ v).le))
      ⟨halfDisc σ w, mem_closedBall_zero_iff.2 (norm_halfDisc_lt hσ w).le, ?_⟩
    rw [← hdq, ← hdq, h]
  have hoff : ∀ (x : P), ¬ IsPlanarAt x → ∀ i v, d i v ≠ x := fun x hx i v h =>
    hx (h ▸ (lift i v).2)
  have hmemT : ∀ (x : P), ¬ IsPlanarAt x → x ∈ T := fun x hx h => by
    obtain ⟨i, v, -, hv⟩ := mem_iUnion.1 h
    exact hoff x hx i v hv
  have hdT : ∀ i (u : Circle), d i (circlePlane u) ∈ T := fun i u h => by
    obtain ⟨j, w, hw, hwu⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hdd hji)
      ⟨w, ball_subset_closedBall hw, hwu⟩
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_circlePlane u).le))
    rw [(hd j).injective hwu, mem_ball_zero_iff, norm_circlePlane] at hw
    exact lt_irrefl _ hw
  -- the type
  have hTtype : IsOfType ↥T 0 (a + 2 * b + m) 0 := by
    obtain ⟨D, Pf, hD, hDd, -, hcard, ⟨e⟩⟩ := hP
    obtain rfl : Pf = ∅ := Finset.card_eq_zero.1 hcard
    let e' := e.trans (Homeomorph.setCongr
      (show ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard 0)) : Set (standard 0)))ᶜ =
        (⋃ j, D j '' ball 0 1)ᶜ by simp))
    have hM : ∀ x : standard 0, IsPlanarAt x := StandardModel.exists_chart 0
    set O : Set (standard 0) := (⋃ j, D j '' closedBall 0 1)ᶜ
    have hO : IsOpen O := (isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall 0 1).image (hD j).continuous).isClosed).isOpen_compl
    have hplO : ∀ x, IsPlanarAt x → (e' x : standard 0) ∈ O := fun x hx h => by
      obtain ⟨j, w, hw, hwv⟩ := mem_iUnion.1 h
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
      · exact (e' x).2 (mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2 hlt, hwv⟩)
      · exact (not_isPlanarAt_compl_iUnion_iff hM (fun j => (hD j).continuous) (e' x)).2
          (mem_iUnion.2 ⟨j, w, mem_sphere_zero_iff_norm.2 heq, hwv⟩)
          ((isPlanarAt_homeomorph_iff e').2 hx)
    let Ed : Fin m → EuclideanSpace ℝ (Fin 2) → standard 0 := fun i v => e' (d i v)
    have hEd : ∀ i, IsOpenEmbedding (Ed i) := fun i => by
      refine .of_continuous_injective_isOpenMap
        (continuous_subtype_val.comp (e'.continuous.comp (hd i).continuous))
        (fun v w h => (hd i).injective (e'.injective (Subtype.ext h))) fun U hU => ?_
      obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 ((e'.isOpenEmbedding.comp (hd i)).isOpenMap U hU)
      have himg : Ed i '' U = V ∩ O := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨?_, hplO _ (lift i v).2⟩
          have h : e' (d i v) ∈ (e' ∘ d i) '' U := mem_image_of_mem _ hv
          rwa [← hVU] at h
        · rintro ⟨hyV, hyO⟩
          have hy : y ∈ (⋃ j, D j '' ball 0 1)ᶜ :=
            compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall) hyO
          have h : (⟨y, hy⟩ : ↥(⋃ j, D j '' ball 0 1)ᶜ) ∈ (e' ∘ d i) '' U := by
            rw [← hVU]
            exact hyV
          obtain ⟨v, hv, hvy⟩ := h
          exact ⟨v, hv, congrArg Subtype.val hvy⟩
      rw [himg]
      exact hV.inter hO
    let E : Fin (a + 2 * b + m) → EuclideanSpace ℝ (Fin 2) → standard 0 := Fin.append D Ed
    have hcompl : ∀ x : P, x ∈ T ↔ (e' x : standard 0) ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
      intro x
      constructor
      · intro hx h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        induction j using Fin.addCases with
        | left j =>
          simp only [E, Fin.append_left] at hj
          exact (e' x).2 (mem_iUnion.2 ⟨j, hj⟩)
        | right i =>
          simp only [E, Fin.append_right] at hj
          obtain ⟨v, hv, hvx⟩ := hj
          exact hx (mem_iUnion.2 ⟨i, v, hv, e'.injective (Subtype.ext hvx)⟩)
      · intro hx h
        obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 h
        exact hx (mem_iUnion.2 ⟨Fin.natAdd _ i, v, hv, by simp only [E, Fin.append_right, Ed]⟩)
    refine ⟨E, ∅, fun j => ?_, fun i j hij => ?_, fun j => by simp, rfl, ⟨?_⟩⟩
    · induction j using Fin.addCases <;> simp only [E, Fin.append_left, Fin.append_right]
      · exact hD _
      · exact hEd _
    · have hsep : ∀ i j, Disjoint (D i '' closedBall 0 1) (Ed j '' closedBall 0 1) := fun i j => by
        refine disjoint_left.2 ?_
        rintro _ h ⟨v, -, rfl⟩
        exact hplO _ (lift j v).2 (mem_iUnion.2 ⟨i, h⟩)
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [E, Fin.append_left, Fin.append_right]
      · exact hDd fun h => hij (by rw [h])
      · exact hsep _ _
      · exact (hsep _ _).symm
      · rename_i i j
        refine disjoint_left.2 ?_
        rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
        exact disjoint_left.1 (hdd fun h => hij (by rw [h])) (mem_image_of_mem _ hv)
          ⟨w, hw, e'.injective (Subtype.ext h)⟩
    · refine Homeomorph.trans
        { toFun := fun x : T => (⟨e' x.1, (hcompl x.1).1 x.2⟩ : ↥(⋃ j, E j '' ball 0 1)ᶜ)
          invFun := fun y => ⟨e'.symm ⟨y.1, fun h => y.2 (by
            obtain ⟨j, hj⟩ := mem_iUnion.1 h
            exact mem_iUnion.2 ⟨Fin.castAdd _ j, by simpa only [E, Fin.append_left] using hj⟩)⟩,
            (hcompl _).2 (by rw [e'.apply_symm_apply]; exact y.2)⟩
          left_inv := fun x => Subtype.ext (e'.symm_apply_apply _)
          right_inv := fun y => by
            apply Subtype.ext
            show (e' (e'.symm _) : standard 0) = y
            rw [e'.apply_symm_apply]
          continuous_toFun := (continuous_subtype_val.comp
            (e'.continuous.comp continuous_subtype_val)).subtype_mk _
          continuous_invFun :=
            (e'.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
        (Homeomorph.setCongr (by simp))
  -- the circles
  let γf' : Fin a → Circle → T := fun i u =>
    ⟨γf i u, hmemT _ (hq.not_isPlanarAt (Sum.inl i) u)⟩
  let γt' : Fin b → Bool → Circle → T := fun i c u =>
    ⟨γt i c u, hmemT _ (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, c))) u)⟩
  let γd' : Fin m → Circle → T := fun i u => ⟨d i (circlePlane u), hdT i u⟩
  have hold : ∀ x : T, ¬ IsPlanarAt (x : P) → ¬ IsPlanarAt x := fun x hx h => by
    refine hx ((isPlanarAt_coe_iff_of_mem_nhds ?_).2 h)
    have hcl : IsClosed (⋃ i, d i '' closedBall 0 1) := isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image (hd i).continuous).isClosed
    refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds fun h' => ?_)
      (compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall))
    obtain ⟨i, v, -, hv⟩ := mem_iUnion.1 h'
    exact hoff _ hx i v hv
  have hnew : ∀ i u, ¬ IsPlanarAt (γd' i u) := fun i u => by
    refine not_isPlanarAt_of_mem_closure_compl (hdT i u) (lift i _).2 ?_
    rw [compl_compl]
    refine closure_mono (subset_iUnion (fun j => d j '' ball 0 1) i)
      (image_closure_subset_closure_image (hd i).continuous ⟨circlePlane u, ?_, rfl⟩)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_circlePlane]
  have hγ : IsCircleGluing γf' γt' γd' (q ∘ Subtype.val) := by
    refine ⟨?_, ?_, ?_, ?_, hq.continuous.comp continuous_subtype_val, fun x y => ?_⟩
    · rintro (i | ⟨i, c⟩ | i)
      · exact (hq.continuous_circle (Sum.inl i)).subtype_mk _
      · exact (hq.continuous_circle (Sum.inr (Sum.inl (i, c)))).subtype_mk _
      · exact ((hd i).continuous.comp continuous_circlePlane).subtype_mk _
    · rintro (i | ⟨i, c⟩ | i) z w h
      · exact hq.injective_circle (Sum.inl i) (congrArg Subtype.val h)
      · exact hq.injective_circle (Sum.inr (Sum.inl (i, c))) (congrArg Subtype.val h)
      · exact injective_circlePlane ((hd i).injective (congrArg Subtype.val h :))
    · rintro (i | ⟨i, c⟩ | i) z
      · exact hold _ (hq.not_isPlanarAt (Sum.inl i) z)
      · exact hold _ (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, c))) z)
      · exact hnew i z
    · intro k l hkl
      refine disjoint_left.2 ?_
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      have hw' := congrArg Subtype.val hw
      rcases k with i | ⟨i, c⟩ | i <;> rcases l with j | ⟨j, c'⟩ | j
      · exact disjoint_left.1 (hq.pairwise_disjoint (i := Sum.inl i) (j := Sum.inl j)
          (by simpa using hkl)) ⟨z, rfl⟩ ⟨w, hw'⟩
      · exact disjoint_left.1 (hq.pairwise_disjoint (i := Sum.inl i)
          (j := Sum.inr (Sum.inl (j, c'))) Sum.inl_ne_inr) ⟨z, rfl⟩ ⟨w, hw'⟩
      · exact hoff _ (hq.not_isPlanarAt (Sum.inl i) z) j _ hw'
      · exact disjoint_left.1 (hq.pairwise_disjoint (i := Sum.inr (Sum.inl (i, c))) (j := Sum.inl j)
          Sum.inr_ne_inl) ⟨z, rfl⟩ ⟨w, hw'⟩
      · exact disjoint_left.1 (hq.pairwise_disjoint (i := Sum.inr (Sum.inl (i, c)))
          (j := Sum.inr (Sum.inl (j, c'))) (by simpa using hkl)) ⟨z, rfl⟩ ⟨w, hw'⟩
      · exact hoff _ (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, c))) z) j _ hw'
      · exact hoff _ (hq.not_isPlanarAt (Sum.inl j) w) i _ hw'.symm
      · exact hoff _ (hq.not_isPlanarAt (Sum.inr (Sum.inl (j, c'))) w) i _ hw'.symm
      · exact disjoint_left.1 (hdd (by simpa using hkl))
          ⟨_, mem_closedBall_zero_iff.2 (norm_circlePlane z).le, rfl⟩
          ⟨_, mem_closedBall_zero_iff.2 (norm_circlePlane w).le, hw'⟩
    · refine (hq.eq_iff x.1 y.1).trans ?_
      constructor
      · rintro (h | ⟨i, z, h1, h2⟩ | ⟨i, c, z, h1, h2⟩)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl ⟨i, z, Subtype.ext h1, Subtype.ext h2⟩)
        · exact Or.inr (Or.inr ⟨i, c, z, Subtype.ext h1, Subtype.ext h2⟩)
      · rintro (h | ⟨i, z, h1, h2⟩ | ⟨i, c, z, h1, h2⟩)
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl ⟨i, z, congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Or.inr (Or.inr ⟨i, c, z, congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
  have hcover : ∀ x : T, ¬ IsPlanarAt x → ∃ k u, x = gluingCircles γf' γt' γd' k u := by
    intro x hx
    let eι : Fin (a + 2 * b + m) ≃ Fin a ⊕ (Fin b × Bool) ⊕ Fin m :=
      (Fintype.equivFinOfCardEq (by simp; omega)).symm
    obtain ⟨j, u, hu⟩ := hTtype.exists_eq_of_not_isPlanarAt
      (γ := fun j => gluingCircles γf' γt' γd' (eι j)) (fun j => hγ.continuous_circle _)
      (fun j => hγ.injective_circle _) (fun j => hγ.not_isPlanarAt _)
      (fun i j hij => hγ.pairwise_disjoint (eι.injective.ne hij)) hx
    exact ⟨_, u, hu⟩
  refine ⟨a, b, ↥T, inferInstance, inferInstance, inferInstance, γf', γt', γd', q ∘ Subtype.val,
    σ / 2, hTtype, hγ, hcover, half_pos hσ,
    fun i j hij => (hσd hij).mono (image_mono (closedBall_subset_closedBall (by linarith)))
      (image_mono (closedBall_subset_closedBall (by linarith))), ?_, fun x i hx => ?_,
    fun i u => ?_⟩
  · rw [range_comp, Subtype.range_coe]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 h
      obtain ⟨v, hv, rfl⟩ := hback x i ⟨z, ball_subset_closedBall hz, hzx⟩
      refine hx (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 ?_, rfl⟩)
      refine (norm_halfDisc_le_iff hσ v).1.1 ?_
      rw [← mem_ball_zero_iff, ← (hψ i).injective.mem_set_image, ← hdq]
      exact mem_image_of_mem (ψ i) hz |> hzx.subst
    · intro hy
      obtain ⟨x, rfl⟩ := hqs y
      refine ⟨x, fun h => hy ?_, rfl⟩
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2
        ((norm_halfDisc_le_iff hσ v).1.2 (mem_ball_zero_iff.1 hv)), (hdq i v).symm⟩
  · obtain ⟨v, hv, hxv⟩ := hback x i hx
    rcases hv.lt_or_eq with h | h
    · exact (x.2 (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 h, hxv.symm⟩)).elim
    · obtain ⟨u, rfl⟩ : v ∈ range circlePlane := by rwa [range_circlePlane, mem_sphere_zero_iff_norm]
      exact ⟨u, Subtype.ext hxv⟩
  · show q (d i (circlePlane u)) = _
    rw [hdq, halfDisc_circlePlane hσ]

end Surface

end
