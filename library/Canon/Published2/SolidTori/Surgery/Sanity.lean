/-
Tests for surgery along open solid tori.
-/
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Links2.SolidTori.Periodic
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.Circle
import Canon.Published2.SolidTori.Surgery

/-!
# Tests for surgery along open solid tori

The result of a surgery is determined up to homeomorphism, and the dual surgery along the new solid
tori gives the first space back.  Surgery on the 3-sphere along the unknot with framing zero gives
`S² × S¹`.
-/

namespace Published2.SolidTori.SurgerySanity

open Topology
open Canon.Models.RiemannSphereOnePoint (sphereInvHomeomorph sphereInv_zero sphereInv_coe_of_ne)
open scoped ComplexConjugate

section General

variable {X M N ι : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
  {T : ι → Circle × ℂ → X} {f : {x : X // ∀ i z, T i (z, 0) ≠ x} → M} {T' : ι → Circle × ℂ → M}
  {g : {x : X // ∀ i z, T i (z, 0) ≠ x} → N} {T'' : ι → Circle × ℂ → N}

/-- A point of an open solid torus off its core lies off all the cores. -/
theorem notMem_cores (h : IsOpenFamily T) {i : ι} {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ∀ j z, T j (z, 0) ≠ T i p := by
  intro j z hz
  by_cases hij : j = i
  · subst hij
    exact hp (congrArg Prod.snd ((h.isOpenEmbedding j).injective hz)).symm
  · exact Set.disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, hz.symm⟩

/-- A complex number other than zero is a positive number times a point of the unit circle. -/
theorem exists_polar {v : ℂ} (hv : v ≠ 0) : ∃ (r : ℝ) (z : Circle), 0 < r ∧ v = r * z := by
  refine ⟨‖v‖, ⟨v / ‖v‖, ?_⟩, norm_pos_iff.2 hv, ?_⟩
  · simp [Submonoid.unitSphere, hv]
  · have : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
    simp only
    field_simp

/-- The complement of the old cores and the new cores cover the result of surgery. -/
theorem mem_range_or (h : IsSurgery T f T') (y : M) :
    (∃ x, f x = y) ∨ ∃ i w, T' i (w, 0) = y := by
  by_cases hy : y ∈ Set.range f
  · exact .inl hy
  · rw [h.range_eq] at hy
    exact .inr (by simpa using hy)

/-- The result of one surgery maps to that of another one along the same solid tori. -/
theorem exists_map (h : IsSurgery T f T') (h' : IsSurgery T g T'') :
    ∃ F : M → N, Continuous F ∧ (∀ x, F (f x) = g x) ∧ ∀ i p, F (T' i p) = T'' i p := by
  have hn : ∀ x i w, T' i (w, 0) ≠ f x := fun x i w =>
    (h.range_eq ▸ Set.mem_range_self x : f x ∈ {y | ∀ i w, T' i (w, 0) ≠ y}) i w
  have he : ∀ y, ∃ y' : N, (∃ x, f x = y ∧ g x = y') ∨
      ∃ i w, T' i (w, 0) = y ∧ T'' i (w, 0) = y' := fun y => by
    rcases mem_range_or h y with ⟨x, hx⟩ | ⟨i, w, hw⟩
    · exact ⟨g x, .inl ⟨x, hx, rfl⟩⟩
    · exact ⟨_, .inr ⟨i, w, hw, rfl⟩⟩
  choose F hF using he
  have h1 : ∀ x, F (f x) = g x := fun x => by
    rcases hF (f x) with ⟨x', hx, hg⟩ | ⟨i, w, hw, -⟩
    · rw [← hg, h.isOpenEmbedding.injective hx]
    · exact (hn x i w hw).elim
  have h2 : ∀ i p, F (T' i p) = T'' i p := by
    rintro i ⟨w, v⟩
    by_cases hv : v = 0
    · subst hv
      rcases hF (T' i (w, 0)) with ⟨x, hx, -⟩ | ⟨j, w', hw, hF'⟩
      · exact (hn x i w hx.symm).elim
      · by_cases hij : j = i
        · subst hij
          rw [← hF', (h.isOpenFamily_new.isOpenEmbedding j).injective hw]
        · exact (Set.disjoint_left.1 (h.isOpenFamily_new.disjoint hij) ⟨_, rfl⟩ ⟨_, hw.symm⟩).elim
    · obtain ⟨r, z, hr, rfl⟩ := exists_polar hv
      have hx := notMem_cores h.isOpenFamily (i := i) (p := (z, r * w))
        (mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero w))
      rw [← h.exchange i z w r ⟨_, hx⟩ hr rfl, h1, h'.exchange i z w r ⟨_, hx⟩ hr rfl]
  refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, h1, h2⟩
  rcases mem_range_or h y with ⟨x, rfl⟩ | ⟨i, w, rfl⟩
  · rw [← h.isOpenEmbedding.continuousAt_iff, show F ∘ f = g from funext h1]
    exact h'.isOpenEmbedding.continuous.continuousAt
  · rw [← (h.isOpenFamily_new.isOpenEmbedding i).continuousAt_iff,
      show F ∘ T' i = T'' i from funext (h2 i)]
    exact (h'.isOpenFamily_new.isOpenEmbedding i).continuous.continuousAt

/-- The result of surgery is determined up to a homeomorphism, by the solid tori. -/
theorem nonempty_homeomorph (h : IsSurgery T f T') (h' : IsSurgery T g T'') :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨F, hF, hf, hT⟩ := exists_map h h'
  obtain ⟨G, hG, hf', hT'⟩ := exists_map h' h
  refine ⟨⟨⟨F, G, fun y => ?_, fun y => ?_⟩, hF, hG⟩⟩
  · rcases mem_range_or h y with ⟨x, rfl⟩ | ⟨i, w, rfl⟩
    · rw [hf, hf']
    · rw [hT, hT']
  · rcases mem_range_or h' y with ⟨x, rfl⟩ | ⟨i, w, rfl⟩
    · rw [hf', hf]
    · rw [hT', hT]

/-- Surgery along the new solid tori gives the first space back: the new cores form the dual
link. -/
theorem exists_dual [T2Space X] [Finite ι] (h : IsSurgery T f T') :
    ∃ g : {y : M // ∀ i w, T' i (w, 0) ≠ y} → X, IsSurgery T' g T ∧
      ∀ x (y : {y : M // ∀ i w, T' i (w, 0) ≠ y}), f x = y → g y = x := by
  let e : {x : X // ∀ i z, T i (z, 0) ≠ x} ≃ₜ {y : M // ∀ i w, T' i (w, 0) ≠ y} :=
    h.isOpenEmbedding.isEmbedding.toHomeomorph.trans (.setCongr h.range_eq)
  have he : ∀ x, (e x : M) = f x := fun x => rfl
  have hopen : IsOpen {x : X | ∀ i z, T i (z, 0) ≠ x} := by
    have h1 : {x : X | ∀ i z, T i (z, 0) ≠ x} = (⋃ i, Set.range fun z => T i (z, 0))ᶜ := by
      ext x
      simp
    rw [h1, isOpen_compl_iff]
    exact isClosed_iUnion_of_finite fun i => (isCompact_range
      ((h.isOpenFamily.isOpenEmbedding i).continuous.comp (by fun_prop))).isClosed
  refine ⟨fun y => e.symm y, ⟨h.isOpenFamily_new, h.isOpenFamily,
    hopen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding, ?_, ?_⟩, fun x y hxy => ?_⟩
  · ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e.symm y).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
  · intro i z w r y hr hyT
    have hx := notMem_cores h.isOpenFamily (i := i) (p := (w, r * z))
        (mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero z))
    have h1 : e ⟨_, hx⟩ = y :=
      Subtype.ext ((he _).trans ((h.exchange i w z r ⟨_, hx⟩ hr rfl).trans hyT.symm))
    simp [← h1]
  · obtain rfl : y = e x := Subtype.ext (hxy.symm.trans (he x).symm)
    exact congrArg Subtype.val (e.symm_apply_apply x)

/-- A parallel of a component is the boundary of a meridian disc of the new solid torus: the disc
`{w} × D²` of the new solid torus has the boundary `f (T i (S¹ × {w}))`. -/
theorem parallel_eq (h : IsSurgery T f T') (i : ι) (z w : Circle) (x) (hx : x.1 = T i (z, w)) :
    f x = T' i (w, z) := by
  simpa using h.exchange i z w 1 x one_pos (by simpa using hx)

/-- Putting a solid torus back as it was is no surgery of this kind: it does not exchange the circle
coordinates. -/
theorem not_isSurgery_id :
    ¬ IsSurgery (fun (_ : Unit) (p : Circle × ℂ) => p) (fun x => x.1) fun _ p => p := by
  intro h
  have h0 := notMem_cores h.isOpenFamily (i := ()) (p := ((1 : Circle), (-1 : ℂ))) (by simp)
  have h1 := h.exchange () 1 (-1) 1 ⟨_, h0⟩ one_pos (by simp)
  have h2 : (1 : ℂ) = -1 := by simpa using congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) h1
  norm_num at h2

end General

section Smooth

open Metric
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation 𝓘(ℝ, E') M'}
  {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- The result of a surgery on an oriented manifold along a framed link is the result of the surgery
along the open solid tori that give the framed link. -/
theorem isSurgery_of_isFramedSurgery (h : Clasper.IsFramedSurgery o κ o' f ν) :
    IsSurgery (fun i p => κ i (Complex.arg p.1, Homeomorph.unitBall p.2)) (fun x => f x)
      fun i p => ν i (-Complex.arg p.1, Homeomorph.unitBall p.2) := by
  have hb : (Set.univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ Set.univ ×ˢ closedBall 0 1 :=
    Set.prod_mono le_rfl ball_subset_closedBall
  have he : ∀ s t : ℝ, Circle.exp s = Circle.exp t ↔
      Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := fun s t => by
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj]
  have hm : ∀ t (v : ℂ), (t, (Homeomorph.unitBall v : ℂ)) ∈ (Set.univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
    fun t v => ⟨trivial, (Homeomorph.unitBall v).2⟩
  have hcore : ∀ x : M,
      (∀ i (z : Circle), κ i (Complex.arg z, (Homeomorph.unitBall (0 : ℂ) : ℂ)) ≠ x) ↔
        x ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ := fun x => by
    simp only [Clasper.GraphClasper.tubeCores, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range,
      not_exists, Homeomorph.coe_unitBall_apply_zero]
    refine ⟨fun h' i t ht => h' i (Circle.exp t) (Eq.trans ?_ ht), fun h' i z => h' i _⟩
    exact (h.1.2.2.2 i i _ ⟨trivial, by simp⟩ _ ⟨trivial, by simp⟩).2
      ⟨rfl, rfl, (he _ _).1 (Circle.exp_arg _)⟩
  have hu : ∀ r : ℝ, 0 < r → ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : Circle,
      (Homeomorph.unitBall (r * w : ℂ) : ℂ) = ρ * Complex.exp (Complex.arg w * Complex.I) := by
    intro r hr
    have h1 : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨r / √(1 + r ^ 2), ⟨by positivity, (div_lt_one h1).2 ?_⟩, fun w => ?_⟩
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · have h2 : ∀ v : ℂ, (Homeomorph.unitBall v : ℂ) = (√(1 + ‖v‖ ^ 2))⁻¹ • v := fun _ => rfl
      rw [h2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Circle.coe_exp, Circle.exp_arg, Complex.real_smul]
      push_cast
      ring
  have hf := h.2.1.continuousOn
  refine ⟨isOpenFamily_of_periodic (fun i => ?_) (fun i W hW hWb => ?_) fun i j p hp q hq => ?_,
    isOpenFamily_of_periodic (κ := fun i p => ν i (-p.1, p.2)) (fun i => ?_)
      (fun i W hW hWb => ?_) fun i j p hp q hq => ?_,
    .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩
  · exact (h.1.2.1 i).continuousOn.mono hb
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) 1 (κ i) q :=
      (((h.1.2.1 i).mono hb).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds (hWb hq))).of_le
        (by simp)
    rw [← Manifold.map_nhds_eq_of_bijective_mfderiv h1
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.1.2.2.1 i q (hWb hq)))]
    exact Filter.image_mem_map (hW.mem_nhds hq)
  · rw [h.1.2.2.2 i j p (hb hp) q (hb hq), he]
  · exact (h.2.2.2.2.1 i).continuousOn.comp (by fun_prop) fun p hp => ⟨trivial, hp.2⟩
  · have h2 : (fun p : ℝ × ℂ => ν i (-p.1, p.2)) '' W =
        ν i '' ((Homeomorph.neg ℝ).prodCongr (.refl ℂ) '' W) := by
      rw [← Set.image_comp]
      rfl
    rw [h2]
    refine h.isOpen_image_newTube i (((Homeomorph.neg ℝ).prodCongr (.refl ℂ)).isOpenMap W hW) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨trivial, (hWb hq).2⟩
  · rw [h.2.2.2.2.2.2.1 i j (-p.1, p.2) ⟨trivial, hp.2⟩ (-q.1, q.2) ⟨trivial, hq.2⟩, ← he,
      Circle.exp_neg, Circle.exp_neg, inv_inj]
  · exact hf.comp_continuous continuous_subtype_val fun x => (hcore x).1 x.2
  · exact fun x y hxy => Subtype.ext (h.2.2.1 ((hcore x).1 x.2) ((hcore y).1 y.2) hxy)
  · intro U hU
    have h2 : (fun x : {x : M // ∀ i (z : Circle), κ i (Complex.arg z,
        (Homeomorph.unitBall (0 : ℂ) : ℂ)) ≠ x} => f x) '' U = f '' (Subtype.val '' U) := by
      rw [← Set.image_comp]
      rfl
    rw [h2]
    refine h.isOpen_image ?_ ?_
    · refine IsOpen.isOpenMap_subtype_val ?_ U hU
      rw [Set.ext hcore]
      exact h.1.isCompact_tubeCores.isClosed.isOpen_compl
    · rintro _ ⟨x, -, rfl⟩
      exact (hcore x).1 x.2
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ i w hw
      rw [Homeomorph.coe_unitBall_apply_zero] at hw
      exact h.2.2.2.2.2.2.2.1 i (-Complex.arg w) ⟨x, (hcore x).1 x.2, hw.symm⟩
    · intro hy
      rcases h.2.2.2.2.2.2.2.2.1.symm ▸ Set.mem_univ y with ⟨x, hx, rfl⟩ | hy'
      · exact ⟨⟨x, (hcore x).2 hx⟩, rfl⟩
      obtain ⟨i, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := Set.mem_iUnion.1 hy'
      have hv0 : v ≠ 0 := fun hv0 => hy i (Circle.exp (-s)) (by
        rw [Homeomorph.coe_unitBall_apply_zero, hv0]
        refine (h.2.2.2.2.2.2.1 i i _ ⟨trivial, by simp⟩ _ ⟨trivial, by simp⟩).2 ⟨rfl, rfl, ?_⟩
        rw [← he, Circle.exp_neg, Circle.exp_arg, Circle.exp_neg, inv_inv])
      have hv1 : ‖v‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, mem_ball_zero_iff.1 hv⟩
      have hx : κ i (Complex.arg v, ‖v‖ * Complex.exp ((-s : ℝ) * Complex.I)) ∈
          (Clasper.GraphClasper.tubeCores κ)ᶜ := by
        refine h.1.notMem_tubeCores i _ ?_ ?_
        · exact mul_ne_zero (by simpa using hv0) (Complex.exp_ne_zero _)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
        exact hv1.2.le
      refine ⟨⟨_, (hcore _).2 hx⟩, (h.2.2.2.2.2.2.2.2.2 i _ (-s) _ hv1).trans ?_⟩
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I]
  · intro i z w r x hr hx
    obtain ⟨ρ, hρ, hw⟩ := hu r hr
    rw [hx, hw, hw]
    exact h.2.2.2.2.2.2.2.2.2 i _ _ ρ hρ

end Smooth

/-- The 3-sphere, as the unit sphere of `ℂ²`. -/
abbrev Sphere : Type := {x : ℂ × ℂ // ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1}

/-- The unknotted circle of the points `(z, 0)` in the 3-sphere, with the framing by the circles
`z ↦ (z, v) / √(1 + |v|²)`; its open solid torus consists of the points whose first coordinate is
not zero. -/
noncomputable def tube : Circle × ℂ ≃ₜ {x : Sphere // x.1.1 ≠ 0} :=
  have hs (v : ℂ) : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs' (v : ℂ) : (√(1 + ‖v‖ ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (hs v).ne'
  have hn (z : Circle) (v : ℂ) : ‖(z : ℂ) / √(1 + ‖v‖ ^ 2)‖ = 1 / √(1 + ‖v‖ ^ 2) := by
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (hs v).le]
  have ho (v : {v : ℂ // v ≠ 0}) : (Circle.ofNonzero v : ℂ) = v / ‖(v : ℂ)‖ := rfl
  { toFun p := ⟨⟨(p.1 / √(1 + ‖p.2‖ ^ 2), p.2 / √(1 + ‖p.2‖ ^ 2)), by
      rw [hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs _).le, div_pow, div_pow,
        Real.sq_sqrt (by positivity), ← add_div, one_pow]
      exact div_self (by positivity)⟩, div_ne_zero (Circle.coe_ne_zero _) (hs' _)⟩
    invFun x := (Circle.ofNonzero ⟨x.1.1.1, x.2⟩, x.1.1.2 / ‖x.1.1.1‖)
    left_inv p := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · have := hs' p.2
        simp only [ho, hn]
        push_cast
        field_simp
      · have := hs' p.2
        simp only [hn]
        push_cast
        field_simp
    right_inv x := by
      obtain ⟨⟨⟨a, b⟩, h⟩, ha⟩ := x
      have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
      have h1 : √(1 + ‖b / ‖a‖‖ ^ 2) = ‖a‖⁻¹ := by
        rw [norm_div, Complex.norm_real, norm_norm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
          (by positivity)]
        simp only at h
        field_simp
        linarith
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
        simp only [ho, h1]
        push_cast
        field_simp
      · have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
        simp only [h1]
        push_cast
        field_simp
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (.prodMk ?_ ?_) _) _
      · exact .div (by fun_prop) (by fun_prop) fun p => hs' p.2
      · exact .div (by fun_prop) (by fun_prop) fun p => hs' p.2
    continuous_invFun := by
      refine .prodMk (Circle.ofNonzero.continuous.comp (by fun_prop)) ?_
      exact .div (by fun_prop) (by fun_prop) fun x => by simpa using x.2 }

theorem tube_fst (p : Circle × ℂ) : (tube p).1.1.1 = p.1 / √(1 + ‖p.2‖ ^ 2) := rfl

theorem tube_snd (p : Circle × ℂ) : (tube p).1.1.2 = p.2 / √(1 + ‖p.2‖ ^ 2) := rfl

/-- The core of the tube is the circle of the points whose second coordinate is zero. -/
theorem notMem_core_iff (x : Sphere) :
    (∀ (_ : Unit) (z : Circle), (tube (z, 0) : Sphere) ≠ x) ↔ x.1.2 ≠ 0 := by
  constructor
  · intro h hx
    have h1 : ‖x.1.1‖ = 1 := by
      have := x.2
      rw [hx, norm_zero, zero_pow two_ne_zero, add_zero] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    exact h () ⟨x.1.1, mem_sphere_zero_iff_norm.2 h1⟩
      (Subtype.ext (Prod.ext (by simp [tube]) (by simp [tube, hx])))
  · rintro h - z rfl
    simp [tube] at h

/-- The complement of the core of the tube, mapped to the tube by `(a, b) ↦ (b, ā)`. -/
noncomputable def exchange :
    {x : Sphere // ∀ (_ : Unit) (z : Circle), (tube (z, 0) : Sphere) ≠ x} ≃ₜ
      {x : Sphere // x.1.1 ≠ 0} where
  toFun x := ⟨⟨(x.1.1.2, conj x.1.1.1), by simpa [add_comm] using x.1.2⟩,
    (notMem_core_iff x.1).1 x.2⟩
  invFun x := ⟨⟨(conj x.1.1.2, x.1.1.1), by simpa [add_comm] using x.1.2⟩,
    (notMem_core_iff _).2 x.2⟩
  left_inv x := by simp
  right_inv x := by simp

/-- Surgery on the 3-sphere along the unknot with framing zero gives `S² × S¹`. -/
theorem exists_isSurgery_sphere :
    ∃ f T', IsSurgery (M := OnePoint ℂ × Circle) (fun (_ : Unit) p => (tube p : Sphere)) f T' := by
  have hc : IsOpenEmbedding fun p : Circle × ℂ => ((p.2 : OnePoint ℂ), p.1) :=
    (OnePoint.isOpenEmbedding_coe.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  refine ⟨fun x => (((tube.symm (exchange x)).2 : OnePoint ℂ), (tube.symm (exchange x)).1),
    fun _ p => (sphereInvHomeomorph (p.2 : OnePoint ℂ), p.1),
    ⟨⟨fun _ => ?_, fun i j hij => (hij rfl).elim⟩, ⟨fun _ => ?_, fun i j hij => (hij rfl).elim⟩,
      ?_, ?_, ?_⟩⟩
  · have h1 : Continuous fun x : Sphere => x.1.1 := by fun_prop
    exact (isOpen_ne.preimage h1).isOpenEmbedding_subtypeVal.comp tube.isOpenEmbedding
  · exact (sphereInvHomeomorph.isOpenEmbedding.prodMap .id).comp hc
  · exact hc.comp (exchange.trans tube.symm).isOpenEmbedding
  · ext ⟨p, w⟩
    induction p using OnePoint.rec with
    | infty => exact ⟨fun ⟨x, hx⟩ => (OnePoint.coe_ne_infty _ (congrArg Prod.fst hx)).elim,
        fun h => (h () w (Prod.ext (sphereInv_zero) rfl)).elim⟩
    | coe u => exact ⟨fun _ _ w' h => OnePoint.infty_ne_coe u
          (sphereInv_zero.symm.trans (congrArg Prod.fst h)),
        fun _ => ⟨exchange.symm (tube (w, u)), by simp⟩⟩
  · rintro - z w r x hr hx
    have h1 : tube.symm (exchange x) = (w, (r * z : ℂ)⁻¹) := by
      rw [tube.symm_apply_eq]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hs : √(1 + ‖(r * w : ℂ)‖ ^ 2) = √(1 + r ^ 2) := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hs' : √(1 + ‖(r * z : ℂ)⁻¹‖ ^ 2) = √(1 + r ^ 2) / r := by
        rw [norm_inv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le, eq_div_iff hr.ne', ← Real.sqrt_sq hr.le, ← Real.sqrt_mul
          (by positivity), Real.sqrt_sq hr.le]
        congr 1
        field_simp
        ring
      have h0 : (√(1 + r ^ 2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 1 + r ^ 2)).ne'
      have hz : conj (z : ℂ) = (z : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · show x.1.1.2 = _
        rw [hx, tube_snd, tube_fst, hs, hs']
        push_cast
        field_simp
      · show conj x.1.1.1 = _
        rw [hx, tube_fst, tube_snd, hs, hs', map_div₀, Complex.conj_ofReal, hz]
        push_cast
        field_simp
    have h2 : (r * z : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero z)
    simp only [h1]
    exact Prod.ext (sphereInv_coe_of_ne h2).symm rfl

end Published2.SolidTori.SurgerySanity
