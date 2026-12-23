import Canon.Skein.Surface.IntersectionForm
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.Skein.ChordBands
import Canon.Skein.Surface.SimpleDiagram.Sanity

/-! Tests for the intersection form: it counts crossings, is antisymmetric, reduces modulo two to
the number of crossings, is unchanged when the punctures are filled in, vanishes exactly on the
classes that die there, and takes the value `1` on the loops `a` and `b` of the torus. -/

namespace IntersectionFormSanity

open Set Topology FiniteTypeSurface SurfaceFramedLink
open Surface.PolygonIntersection ChordBands
open scoped Real

variable {g : ℕ} {V : Finset (ClosedSurface g)}

/-- On all surfaces the form is the crossing pairing of the classes in the closed surface. -/
theorem intersectionForm_eq (x y : FirstHomology g V) :
    intersectionForm g V x y =
      pairing g (homologyMap toCompletion x) (homologyMap toCompletion y) := by
  have h := (existsUnique_restrictsToIntersection g).unique
    (existsUnique_restrictsToIntersection g).exists.choose_spec (restrictsToIntersection_pairing g)
  simp only [intersectionForm, h]
  rfl

/-- On loops the number is the crossing pairing of their free classes in the closed surface. -/
theorem algebraicIntersection_eq (α β : C(Circle, FiniteTypeSurface g V)) :
    algebraicIntersection α β =
      pairing g (freeClass (toCompletion.comp α)) (freeClass (toCompletion.comp β)) := by
  rw [algebraicIntersection, intersectionForm_eq, loopClass_eq_freeClass, loopClass_eq_freeClass,
    homologyMap_freeClass, homologyMap_freeClass]

/-- The form is antisymmetric. -/
theorem intersectionForm_swap (x y : FirstHomology g V) :
    intersectionForm g V y x = -intersectionForm g V x y := by
  rw [intersectionForm_eq, intersectionForm_eq, pairing_swap]

/-- A class pairs to zero with itself. -/
theorem intersectionForm_self (x : FirstHomology g V) : intersectionForm g V x x = 0 := by
  have := intersectionForm_swap x x
  omega

/-- Filling in the punctures does not change the number. -/
theorem algebraicIntersection_toCompletion (α β : C(Circle, FiniteTypeSurface g V)) :
    algebraicIntersection α β =
      algebraicIntersection (up (toCompletion.comp α)) (up (toCompletion.comp β)) := by
  rw [algebraicIntersection_eq, algebraicIntersection_eq]
  rfl

/-- The signed number of crossings of transverse loops is the value of the form on their classes,
on any surface of finite type. -/
theorem algebraicIntersection_eq_of_isSignedCount {α β : C(Circle, FiniteTypeSurface g V)} {n : ℤ}
    (h : IsSignedCount α β n) : algebraicIntersection α β = n := by
  obtain ⟨v, w, hvw, hfin, rfl⟩ := h
  have hset : {p : Circle × Circle |
      up (toCompletion.comp α) p.1 = up (toCompletion.comp β) p.2} =
      {p : Circle × Circle | α p.1 = β p.2} :=
    Set.ext fun _ => by
      simp only [mem_ofPred_eq, ContinuousMap.coe_mk, Subtype.ext_iff]
      rfl
  rw [algebraicIntersection_toCompletion]
  have hc : IsSignedCount (up (toCompletion.comp α)) (up (toCompletion.comp β))
      (∑ᶠ p ∈ {p : Circle × Circle | α p.1 = β p.2}, crossingSign (v p.1) (w p.2)) :=
    ⟨v, w, fun s t e => hvw s t ((Set.ext_iff.1 hset (s, t)).1 e), hset.symm ▸ hfin,
      by rw [hset]⟩
  have := restrictsToIntersection_pairing g _ _ _ hc
  rw [algebraicIntersection_eq, ← loopClass_eq_freeClass, ← loopClass_eq_freeClass]
  exact this

/-- The number depends only on the isotopy classes: every signed count of isotopic transverse
loops is its value. -/
theorem algebraicIntersection_eq_of_isAlgebraicIntersection
    {α β : C(Circle, FiniteTypeSurface g V)} {n : ℤ} (h : IsAlgebraicIntersection α β n) :
    algebraicIntersection α β = n := by
  obtain ⟨α', β', ⟨H, -, h0, h1⟩, ⟨K, -, k0, k1⟩, hn⟩ := h
  have hα : α.Homotopic α' := ⟨⟨H, h0, h1⟩⟩
  have hβ : β.Homotopic β' := ⟨⟨K, k0, k1⟩⟩
  rw [algebraicIntersection, loopClass_eq_freeClass, loopClass_eq_freeClass,
    freeClass_eq_of_homotopic hα, freeClass_eq_of_homotopic hβ, ← loopClass_eq_freeClass,
    ← loopClass_eq_freeClass, ← algebraicIntersection]
  exact algebraicIntersection_eq_of_isSignedCount hn

/-- Modulo two the number is the number of crossing points. -/
theorem algebraicIntersection_modTwo {α β : C(Circle, FiniteTypeSurface g V)} {n : ℤ}
    (h : IsSignedCount α β n) :
    (algebraicIntersection α β : ZMod 2) =
      ({p : Circle × Circle | α p.1 = β p.2}.ncard : ZMod 2) := by
  rw [algebraicIntersection_eq_of_isSignedCount h]
  obtain ⟨v, w, hvw, hfin, rfl⟩ := h
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Int.cast_sum, Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne := (hvw p.1 p.2 (hfin.mem_toFinset.1 hp)).2.2
  simp only [crossingSign] at hne ⊢
  rcases lt_trichotomy ((v p.1).re * (w p.2).im - (v p.1).im * (w p.2).re) 0 with h | h | h
  · rw [sign_neg h]
    decide
  · simp [h] at hne
  · rw [sign_pos h]
    decide

/-- The classes of the peripheral loops lie in the kernel. -/
theorem intersectionForm_eq_zero_of_mem_peripheralHomology {x : FirstHomology g V}
    (hx : x ∈ peripheralHomology g V) : intersectionForm g V x = 0 := by
  have hle : peripheralHomology g V ≤
      (homologyMap (toCompletion (g := g) (V := V))).toAddMonoidHom.ker := by
    rw [peripheralHomology, AddSubgroup.closure_le]
    rintro _ ⟨δ, ⟨-, hδ⟩, rfl⟩
    show homologyMap toCompletion (loopClass ℤ δ) = 0
    rw [loopClass_eq_freeClass, homologyMap_freeClass, ← loopClass_eq_freeClass,
      FirstHomologyModPeripheralSanity.loopClass_eq_clsMap,
      FirstHomologyModPeripheralSanity.clsMap_toCompletion_eq_zero_of_isPeripheralCurve δ hδ]
  refine AddMonoidHom.ext fun y => ?_
  rw [intersectionForm_eq, show homologyMap toCompletion x = 0 from hle hx, map_zero]
  rfl

/-- The form descends to `H̄₁`. -/
theorem exists_form_on_firstHomologyModPeripheral (g : ℕ) (V : Finset (ClosedSurface g)) :
    ∃ B : FirstHomologyModPeripheral g V →+ FirstHomologyModPeripheral g V →+ ℤ, ∀ x y,
      B (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = intersectionForm g V x y := by
  let B₁ : FirstHomologyModPeripheral g V →+ FirstHomology g V →+ ℤ :=
    QuotientAddGroup.lift _ (intersectionForm g V) fun x hx =>
      intersectionForm_eq_zero_of_mem_peripheralHomology hx
  refine ⟨(QuotientAddGroup.lift _ B₁.flip fun y hy => AddMonoidHom.ext fun q => ?_).flip,
    fun x y => rfl⟩
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show intersectionForm g V x y = 0
    rw [intersectionForm_swap y x, intersectionForm_eq_zero_of_mem_peripheralHomology hy]
    simp

/-- Every class of the closed surface comes from a surface with finitely many punctures: some
chord loop of every side pair misses the punctures. -/
theorem surjective_homologyMap_toCompletion (g : ℕ) (V : Finset (ClosedSurface g)) :
    Function.Surjective (homologyMap (toCompletion (g := g) (V := V))) := by
  let R : AddSubgroup (Homology (Space g)) :=
    (homologyMap (toCompletion (g := g) (V := V))).toAddMonoidHom.range
  have h : QuotientAddGroup.mk' R = 0 := hom_eq_zero_of_chord fun k hk hk' => by
    let r : Fin (V.card + 1) → ℝ := fun i => 1 / ((i : ℕ) + 3)
    have hr : ∀ i, r i ∈ Ioo (0 : ℝ) (1 / 2) := fun i => by
      refine ⟨by positivity, ?_⟩
      refine one_div_lt_one_div_of_lt two_pos ?_
      linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have hr1 : ∀ i, r i ∈ Ioo (0 : ℝ) 1 := fun i => ⟨(hr i).1, by linarith [(hr i).2]⟩
    obtain ⟨i, hi⟩ : ∃ i, ∀ θ, chord g k (r i) θ ∉ V := by
      by_contra hc
      push Not at hc
      choose θ hθ using hc
      have hinj : Function.Injective fun i => (⟨_, hθ i⟩ : {x // x ∈ V}) := fun i j e => by
        by_contra hij
        refine chord_ne_chord hk hk' (hr1 i) (hr1 j) (fun e' => hij ?_)
          (fun e' => by linarith [(hr i).2, (hr j).2]) _ _ (congrArg Subtype.val e)
        simp only [r, one_div, inv_inj, add_left_inj, Nat.cast_inj] at e'
        exact Fin.ext e'
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    let γ : C(Circle, FiniteTypeSurface g V) := ⟨fun t => ⟨chord g k (r i) t, hi t⟩, by fun_prop⟩
    rw [freeClass_eq_of_homotopic
      (homotopic_chord hk hk' (r' := r i) ⟨by norm_num, by norm_num⟩ (hr1 i))]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨freeClass γ, homologyMap_freeClass toCompletion γ⟩
  intro z
  exact (QuotientAddGroup.eq_zero_iff z).1 (DFunLike.congr_fun h z)

/-- The kernel of the form consists of exactly the classes that vanish in the closed surface. -/
theorem intersectionForm_eq_zero_iff (x : FirstHomology g V) :
    intersectionForm g V x = 0 ↔ homologyMap toCompletion x = 0 := by
  refine ⟨fun h => (injective_iff_map_eq_zero _).1 (pairing_injective g) _
    (AddMonoidHom.ext fun z => ?_), fun h => AddMonoidHom.ext fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := surjective_homologyMap_toCompletion g V z
    rw [← intersectionForm_eq, h]
    rfl
  · rw [intersectionForm_eq, h, map_zero]
    rfl

/-- First homology modulo the kernel of the form is the first homology of the closed surface. -/
theorem nonempty_quotient_ker_intersectionForm (g : ℕ) (V : Finset (ClosedSurface g)) :
    Nonempty ((FirstHomology g V ⧸ (intersectionForm g V).ker) ≃+
      Homology (ClosedSurface g)) := by
  have hk : (intersectionForm g V).ker =
      (homologyMap (toCompletion (g := g) (V := V))).toAddMonoidHom.ker :=
    AddSubgroup.ext fun x => intersectionForm_eq_zero_iff x
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (surjective_homologyMap_toCompletion g V))⟩

/-- That isomorphism is the canonical one: filling in the punctures. -/
theorem exists_quotient_ker_intersectionForm_equiv (g : ℕ) (V : Finset (ClosedSurface g)) :
    ∃ e : (FirstHomology g V ⧸ (intersectionForm g V).ker) ≃+ Homology (ClosedSurface g),
      ∀ x, e (QuotientAddGroup.mk x) = homologyMap toCompletion x := by
  have hk : (intersectionForm g V).ker =
      (homologyMap (toCompletion (g := g) (V := V))).toAddMonoidHom.ker :=
    AddSubgroup.ext fun x => intersectionForm_eq_zero_iff x
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (surjective_homologyMap_toCompletion g V)), fun _ => rfl⟩

/-- Without punctures the kernel of the form is the group of peripheral classes, which is zero. -/
theorem intersectionForm_ker_closed (g : ℕ) :
    (intersectionForm g ∅).ker = peripheralHomology g (∅ : Finset (ClosedSurface g)) := by
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    intersectionForm_eq_zero_of_mem_peripheralHomology hx
  have h0 : homologyMap (toCompletion (g := g) (V := ∅)) x = 0 :=
    (intersectionForm_eq_zero_iff x).1 hx
  let back : C(ClosedSurface g, FiniteTypeSurface g ∅) :=
    ⟨fun y => ⟨y, Finset.notMem_empty y⟩, by fun_prop⟩
  have h1 : homologyMap (back.comp toCompletion) x = 0 := by
    have e : homologyMap (back.comp (toCompletion (g := g) (V := ∅))) x =
        homologyMap back (homologyMap toCompletion x) := by
      simp only [homologyMap]
      rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply]
    rw [e, h0, map_zero]
  rw [show back.comp toCompletion = ContinuousMap.id (FiniteTypeSurface g ∅) from
    ContinuousMap.ext fun _ => rfl] at h1
  have hid : homologyMap (ContinuousMap.id (FiniteTypeSurface g ∅)) x = x := by
    simp [homologyMap]
  rw [← hid, h1]
  exact zero_mem _

/-- The maps induced on first homology compose. -/
theorem homologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (k : C(X, Y)) (w : Homology X) :
    homologyMap (f.comp k) w = homologyMap f (homologyMap k w) := by
  simp only [homologyMap]
  rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- Every class of the circle is a multiple of the class of the circle. -/
theorem exists_eq_zsmul_circleClass (z : Homology Circle) : ∃ n : ℤ, z = n • circleClass := by
  let φ₀ : (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  let E := Hurewicz.circleHomologyOneEquiv φ₀
  have h1 : E circleClass = 1 := by
    have := circleHomologyOneEquiv_freeClass (ContinuousMap.id Circle)
    rw [freeClass, Circle.degree_id] at this
    simpa [homologyMap] using this
  exact ⟨E z, E.injective (by rw [map_zsmul, h1, smul_eq_mul, mul_one])⟩

/-- The cell without its centre, as a part of the closed surface. -/
abbrev puncturedCell (g : ℕ) : Set (ClosedSurface g) :=
  {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre}ᶜ ∩ range fun z : Metric.ball (0 : ℂ) 1 =>
    ClosedSurfaceSanity.mk g ⟨z, Metric.ball_subset_closedBall z.2⟩

/-- The punctured cell retracts, inside the punctured surface, on the peripheral circle of radius
one half. -/
theorem exists_homotopic_puncturedCell (g : ℕ)
    (j : C(puncturedCell g,
      FiniteTypeSurface g {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre}))
    (hj : ∀ y, (j y).1 = y.1) :
    ∃ (κ : C(Circle, FiniteTypeSurface g {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre}))
      (ρ : C(puncturedCell g, Circle)),
      (IsEmbedding κ ∧ IsPeripheralCurve (range κ)) ∧ j.Homotopic (κ.comp ρ) := by
  set c := ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre with hc
  let q : Metric.ball (0 : ℂ) 1 → ClosedSurface g := fun z =>
    ClosedSurfaceSanity.mk g ⟨z, Metric.ball_subset_closedBall z.2⟩
  have hq : IsOpenEmbedding q := ClosedSurfaceSanity.isOpenEmbedding_mk_ball g
  let Q : Set (ClosedSurface g) := puncturedCell g
  let e := hq.toIsEmbedding.toHomeomorph
  let w : C(Q, ℂ) := ⟨fun y => (e.symm ⟨y.1, y.2.2⟩ : Metric.ball (0 : ℂ) 1), by fun_prop⟩
  have hw : ∀ y : Q, ∃ h : ‖w y‖ < 1, ClosedSurfaceSanity.mk g
      ⟨w y, mem_closedBall_zero_iff.2 h.le⟩ = y.1 := fun y => by
    refine ⟨mem_ball_zero_iff.1 (e.symm ⟨y.1, y.2.2⟩).2, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.2⟩)
  have hw0 : ∀ y : Q, w y ≠ 0 := fun y h => y.2.1 (by
    obtain ⟨h1, h2⟩ := hw y
    show y.1 = c
    rw [← h2, hc]
    exact congrArg _ (Subtype.ext h))
  let ρ : C(Q, Circle) := ⟨fun y => ⟨w y / ‖w y‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw0 y))])⟩,
    (w.continuous.div (Complex.continuous_ofReal.comp w.continuous.norm) fun y =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 y))).subtype_mk _⟩
  let pt : ∀ u : ℂ, ‖u‖ < 1 → u ≠ 0 → FiniteTypeSurface g {c} := fun u h h' =>
    ⟨ClosedSurfaceSanity.mk g ⟨u, mem_closedBall_zero_iff.2 h.le⟩, by
      rw [Finset.mem_singleton, hc, ClosedSurfaceSanity.mk_eq_mk_iff_of_norm_lt g
        (by simp [PeripheralCurveSanity.centre])]
      exact fun e => h' (congrArg Subtype.val e)⟩
  have hhalf : ∀ θ : Circle, ‖((1 / 2 : ℝ) : ℂ) * θ‖ = 1 / 2 := fun θ => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  let κ : C(Circle, FiniteTypeSurface g {c}) :=
    ⟨fun θ => pt (((1 / 2 : ℝ) : ℂ) * θ) (by rw [hhalf]; norm_num)
      (norm_ne_zero_iff.1 (by rw [hhalf]; norm_num)), Continuous.subtype_mk
        ((ClosedSurfaceSanity.isQuotientMap_mk g).continuous.comp
          (Continuous.subtype_mk (by fun_prop) _)) _⟩
  have hm : ∀ (t : unitInterval) (y : Q), 0 < (1 - (t : ℝ)) * ‖w y‖ + t * (1 / 2) ∧
      (1 - (t : ℝ)) * ‖w y‖ + t * (1 / 2) < 1 := fun t y => by
    have := norm_pos_iff.2 (hw0 y)
    have := (hw y).1
    constructor
    · rcases t.2.2.lt_or_eq with h | h
      · nlinarith [t.2.1, mul_pos (sub_pos.2 h) (norm_pos_iff.2 (hw0 y))]
      · rw [h]; norm_num
    · rcases t.2.1.lt_or_eq with h | h
      · nlinarith [t.2.2, mul_le_mul_of_nonneg_left (hw y).1.le (sub_nonneg.2 t.2.2)]
      · rw [← h]; linarith
  have hnorm : ∀ (t : unitInterval) (y : Q),
      ‖(((1 - (t : ℝ)) * ‖w y‖ + t * (1 / 2) : ℝ) : ℂ) * (ρ y : ℂ)‖ =
        (1 - (t : ℝ)) * ‖w y‖ + t * (1 / 2) := fun t y => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hm t y).1]
  have hρ : ∀ y, (‖w y‖ : ℂ) * (ρ y : ℂ) = w y := fun y =>
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 y)))
  let H : C(unitInterval × Q, FiniteTypeSurface g {c}) :=
    ⟨fun p => pt ((((1 - (p.1 : ℝ)) * ‖w p.2‖ + p.1 * (1 / 2) : ℝ) : ℂ) * (ρ p.2 : ℂ))
      (by rw [hnorm]; exact (hm p.1 p.2).2)
      (norm_ne_zero_iff.1 (by rw [hnorm]; exact (hm p.1 p.2).1.ne')), Continuous.subtype_mk
        ((ClosedSurfaceSanity.isQuotientMap_mk g).continuous.comp
          (Continuous.subtype_mk (by fun_prop) _)) _⟩
  refine ⟨κ, ρ, ⟨?_, ?_⟩, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩
  · refine (κ.continuous.isClosedEmbedding fun θ θ' e => Circle.ext ?_).isEmbedding
    have h1 := congrArg Subtype.val ((ClosedSurfaceSanity.mk_eq_mk_iff_of_norm_lt g
      (by rw [hhalf]; norm_num)).1 (congrArg Subtype.val e))
    exact mul_left_cancel₀ (by norm_num) h1
  · have hr : range κ = {y | ∃ u : Metric.closedBall (0 : ℂ) 1,
        ‖(u : ℂ)‖ = 1 / 2 ∧ ClosedSurfaceSanity.mk g u = y.1} := by
      ext y
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨_, hhalf θ, rfl⟩
      · rintro ⟨u, hu, hy⟩
        refine ⟨⟨2 * (u : ℂ), mem_sphere_zero_iff_norm.2 (by rw [norm_mul, hu]; norm_num)⟩,
          Subtype.ext (Eq.trans (congrArg (ClosedSurfaceSanity.mk g) (Subtype.ext ?_)) hy)⟩
        push_cast
        ring
    rw [hr]
    exact PeripheralCurveSanity.isPeripheralCurve_circle g
  · refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ := hw y
    refine Eq.trans ?_ (h2.trans (hj y).symm)
    refine congrArg (ClosedSurfaceSanity.mk g) (Subtype.ext ?_)
    simpa using hρ y
  · refine Subtype.ext ?_
    refine congrArg (ClosedSurfaceSanity.mk g) (Subtype.ext ?_)
    simp

/-- With one puncture the kernel of the form is the group of the peripheral classes, and nothing
more: a loop that dies in the closed surface is a multiple of the circle about the puncture. -/
theorem intersectionForm_ker_oncePunctured (g : ℕ) :
    (intersectionForm g {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre}).ker =
      peripheralHomology g {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre} := by
  set c := ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre with hc
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    intersectionForm_eq_zero_of_mem_peripheralHomology hx
  have h0 := (intersectionForm_eq_zero_iff x).1 hx
  have := ClosedSurfaceSanity.t2Space g
  let q : Metric.ball (0 : ℂ) 1 → ClosedSurface g := fun z =>
    ClosedSurfaceSanity.mk g ⟨z, Metric.ball_subset_closedBall z.2⟩
  have hq : IsOpenEmbedding q := ClosedSurfaceSanity.isOpenEmbedding_mk_ball g
  have hmv : SingularHomology.IsCoverSquare (({c}ᶜ : Set (ClosedSurface g)) ∩ range q) {c}ᶜ
      (range q) univ :=
    ⟨isOpen_compl_singleton, hq.isOpen_range, rfl, eq_univ_of_forall fun y => by
      by_cases h : y = c
      · exact Or.inr ⟨⟨0, Metric.mem_ball_self one_pos⟩, h.symm⟩
      · exact Or.inl h⟩
  let φ : C(FiniteTypeSurface g {c}, ({c}ᶜ : Set (ClosedSurface g))) :=
    ⟨fun y => ⟨y.1, fun h => y.2 (Finset.mem_singleton.2 h)⟩, by fun_prop⟩
  let ψ : C(({c}ᶜ : Set (ClosedSurface g)), FiniteTypeSurface g {c}) :=
    ⟨fun y => ⟨y.1, fun h => y.2 (Finset.mem_singleton.1 h)⟩, by fun_prop⟩
  let incQ : C(puncturedCell g, ({c}ᶜ : Set (ClosedSurface g))) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, by fun_prop⟩
  -- Mayer–Vietoris: the class comes from the punctured cell
  obtain ⟨z, hz, -⟩ : ∃ z, homologyMap incQ z = homologyMap φ x ∧ True := by
    let uniU : C(({c}ᶜ : Set (ClosedSurface g)), (univ : Set (ClosedSurface g))) :=
      ⟨fun y => ⟨y.1, trivial⟩, by fun_prop⟩
    let uin : C(ClosedSurface g, (univ : Set (ClosedSurface g))) :=
      ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
    have hu : homologyMap uniU (homologyMap φ x) = 0 := by
      rw [← homologyMap_comp_apply, show uniU.comp φ = uin.comp toCompletion from rfl, homologyMap_comp_apply, h0, map_zero]
    obtain ⟨z, hz, -⟩ := (hmv.isMayerVietorisSquare.map_eq_map_iff (ModuleCat.of ℤ ℤ) 1
      (homologyMap φ x) 0).1 (by rw [map_zero]; exact hu)
    exact ⟨z, hz, trivial⟩
  have hx' : x = homologyMap (ψ.comp incQ) z := by
    rw [homologyMap_comp_apply, hz, ← homologyMap_comp_apply, show ψ.comp φ = ContinuousMap.id _ from rfl]
    simp [homologyMap]
  obtain ⟨κ, ρ, hκ, hhom⟩ := exists_homotopic_puncturedCell g (ψ.comp incQ) fun _ => rfl
  have hmap : homologyMap (ψ.comp incQ) z = homologyMap κ (homologyMap ρ z) := by
    rw [← homologyMap_comp_apply]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (C := ModuleCat.{0} ℤ) (f := TopCat.ofHom (ψ.comp incQ)) (g := TopCat.ofHom (κ.comp ρ))
        hhom.some _ 1)) _
  obtain ⟨n, hn⟩ := exists_eq_zsmul_circleClass (homologyMap ρ z)
  have hk : loopClass ℤ κ ∈ peripheralHomology g ({c} : Finset (ClosedSurface g)) :=
    AddSubgroup.subset_closure ⟨κ, hκ, rfl⟩
  rw [loopClass_eq_freeClass κ] at hk
  rw [hx', hmap, hn]
  have hl : homologyMap κ (n • circleClass) = n • freeClass κ := map_zsmul _ n _
  rw [hl]
  exact AddSubgroup.zsmul_mem _ hk n

/-- With one puncture `H̄₁` is the first homology of the closed surface. -/
theorem nonempty_firstHomologyModPeripheral_oncePunctured (g : ℕ) :
    Nonempty (FirstHomologyModPeripheral g
      {ClosedSurfaceSanity.mk g PeripheralCurveSanity.centre} ≃+ Homology (ClosedSurface g)) :=
  (nonempty_quotient_ker_intersectionForm g _).map fun e =>
    (QuotientAddGroup.quotientAddEquivOfEq (intersectionForm_ker_oncePunctured g).symm).trans e

/-- The number of two parallel chord loops is zero, and that of the chord loops of the two sides
of a handle is one. -/
theorem algebraicIntersection_chord {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : j < g) :
    algebraicIntersection (up (chord g (4 * j) r)) (up (chord g (4 * j + 1) r')) = 1 ∧
      algebraicIntersection (up (chord g (4 * j + 1) r')) (up (chord g (4 * j) r)) = -1 ∧
      algebraicIntersection (up (chord g (4 * j) r)) (up (chord g (4 * j) r')) = 0 := by
  have hk : (4 * j) % 4 < 2 ∧ 4 * j + 3 ≤ 4 * g := by omega
  have hl : (4 * j + 1) % 4 < 2 ∧ 4 * j + 1 + 3 ≤ 4 * g := by omega
  have hc : ∀ (k : ℕ) (t : ℝ), toCompletion.comp (up (chord g k t)) = chord g k t := fun _ _ => rfl
  simp only [algebraicIntersection_eq, hc]
  rw [pairing_chord hl.1 hl.2 hr', pairing_chord hk.1 hk.2 hr, pairing_chord hk.1 hk.2 hr',
    windingHom_freeClass, windingHom_freeClass, windingHom_freeClass,
    winding_chord hk.1 hk.2 hl.1 hl.2 hr, winding_chord hl.1 hl.2 hk.1 hk.2 hr',
    winding_chord hk.1 hk.2 hk.1 hk.2 hr, sideJump, sideJump, sideJump,
    if_pos ⟨rfl, by omega⟩, if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_neg (by omega),
    if_neg (by omega)]
  simp

/-- The form takes the value `1` on the classes of the loops `a`, `b` of a handle, in that order,
`-1` in the other, and `0` on two parallel loops. -/
theorem intersectionForm_chord {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : j < g) :
    intersectionForm g ∅ (loopClass ℤ (up (chord g (4 * j) r)))
        (loopClass ℤ (up (chord g (4 * j + 1) r'))) = 1 ∧
      intersectionForm g ∅ (loopClass ℤ (up (chord g (4 * j + 1) r')))
        (loopClass ℤ (up (chord g (4 * j) r))) = -1 ∧
      intersectionForm g ∅ (loopClass ℤ (up (chord g (4 * j) r)))
        (loopClass ℤ (up (chord g (4 * j) r'))) = 0 :=
  algebraicIntersection_chord hr hr' hj

/-- The two middle diagonals of the square cross positively: `a` followed by `b` is a positive
basis. -/
theorem crossingSign_chordVelocity :
    crossingSign (chordVelocity 1 0 (1 / 2)) (chordVelocity 1 1 (1 / 2)) = 1 := by
  · have e : ∀ u : ℝ, sidePoint 1 u = Circle.exp (u * (π / 2)) := fun u => by
      rw [sidePoint]
      congr 2
      push_cast
      ring
    have s1 := Real.sin_pi_div_four
    have c1 := Real.cos_pi_div_four
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [crossingSign]
    refine (congrArg (fun t : SignType => (t : ℤ)) (sign_pos ?_)).trans rfl
    simp only [chordVelocity, e, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_zero, add_zero]
    rw [show ((0 : ℝ) + 1 / 2) * (π / 2) = π / 4 by ring,
      show ((0 : ℝ) + 3 - 1 / 2) * (π / 2) = π / 4 + π by ring,
      show ((1 : ℝ) + 1 / 2) * (π / 2) = π - π / 4 by ring,
      show ((1 : ℝ) + 3 - 1 / 2) * (π / 2) = π - π / 4 + π by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub,
      Real.sin_pi_sub, s1, c1]
    have : 0 < 1 / (2 * π) * (1 / (2 * π)) := by positivity
    nlinarith

/-- A loop `a` and a loop `b` of the torus cross transversally inside the square, with signed
count one: the form on their classes is that count. -/
theorem isSignedCount_chord :
    IsSignedCount (up (chord 1 0 (1 / 3))) (up (chord 1 1 (1 / 2))) 1 := by
  have h3 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hX, hsub⟩ := chord_crossing (g := 1) (k := 0) (l := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h3 h2 (by norm_num) (by norm_num)
  have hc : IsSignedCount (up (chord 1 0 (1 / 3))) (up (chord 1 1 (1 / 2)))
      (∑ᶠ p ∈ {p : Circle × Circle |
          up (chord 1 0 (1 / 3)) p.1 = up (chord 1 1 (1 / 2)) p.2},
        crossingSign (chordVelocity 1 0 (1 / 3)) (chordVelocity 1 1 (1 / 2))) := by
    refine ⟨fun _ => chordVelocity 1 0 (1 / 3), fun _ => chordVelocity 1 1 (1 / 2),
      fun s t e => ?_, hsub.finite.subset fun p e => congrArg Subtype.val e, rfl⟩
    obtain ⟨a, b, c⟩ := hX s t (congrArg Subtype.val e)
    refine ⟨a, b, fun h0 => c ?_⟩
    change (SignType.sign (det (chordVelocity 1 0 (1 / 3)) (chordVelocity 1 1 (1 / 2))) : ℤ) = 0 at h0
    rcases lt_trichotomy (det (chordVelocity 1 0 (1 / 3)) (chordVelocity 1 1 (1 / 2))) 0 with
      hd | hd | hd
    · rw [sign_neg hd] at h0; simp at h0
    · exact hd
    · rw [sign_pos hd] at h0; simp at h0
  have h1 := (algebraicIntersection_chord (g := 1) (j := 0) h3 h2 one_pos).1
  simp only [Nat.mul_zero, zero_add] at h1
  rwa [← algebraicIntersection_eq_of_isSignedCount hc, h1] at hc

/-- The form of a closed surface with a handle is not zero. -/
theorem intersectionForm_ne_zero (hg : 0 < g) : intersectionForm g ∅ ≠ 0 := fun h => by
  have h1 := (algebraicIntersection_chord (g := g) (r := 1 / 2) (r' := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hg).1
  simp [algebraicIntersection, h] at h1

/-- The form of the classes of transverse loops, or of loops isotopic to them, is their signed
number of crossings. -/
theorem intersectionForm_loopClass_eq_count {α β : C(Circle, FiniteTypeSurface g V)} {n : ℤ}
    (h : IsAlgebraicIntersection α β n) :
    intersectionForm g V (loopClass ℤ α) (loopClass ℤ β) = n :=
  algebraicIntersection_eq_of_isAlgebraicIntersection h

/-- Modulo two the form of the classes of transverse loops is their number of crossings. -/
theorem intersectionForm_modTwo {α β : C(Circle, FiniteTypeSurface g V)} {n : ℤ}
    (h : IsSignedCount α β n) :
    (intersectionForm g V (loopClass ℤ α) (loopClass ℤ β) : ZMod 2) =
      ({p : Circle × Circle | α p.1 = β p.2}.ncard : ZMod 2) :=
  algebraicIntersection_modTwo h

/-- The form is bilinear. -/
theorem intersectionForm_add (x x' y : FirstHomology g V) :
    intersectionForm g V (x + x') y = intersectionForm g V x y + intersectionForm g V x' y ∧
      intersectionForm g V y (x + x') = intersectionForm g V y x + intersectionForm g V y x' := by
  simp

/-- The number of two diagrams changes sign when they are exchanged. -/
theorem diagramAlgebraicIntersection_swap
    (L L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :
    diagramAlgebraicIntersection L' L = -diagramAlgebraicIntersection L L' := by
  simp only [diagramAlgebraicIntersection, algebraicIntersection, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => intersectionForm_swap _ _

/-- A diagram has number zero with itself. -/
theorem diagramAlgebraicIntersection_self
    (L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :
    diagramAlgebraicIntersection L L = 0 := by
  have := diagramAlgebraicIntersection_swap L L
  omega

/-- The number is the intersection form of the sums of the classes of the loops. -/
theorem diagramAlgebraicIntersection_eq_intersectionForm
    (L L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :
    diagramAlgebraicIntersection L L' = intersectionForm g V (∑ k, loopClass ℤ (coreLoop L k))
      (∑ l, loopClass ℤ (coreLoop L' l)) := by
  simp only [diagramAlgebraicIntersection, algebraicIntersection, map_sum,
    AddMonoidHom.finsetSum_apply]
  exact Finset.sum_comm

/-- For transverse diagrams the number is the sum of the signed numbers of crossings of their
loops. -/
theorem diagramAlgebraicIntersection_eq_count
    {L L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)} {n : L.ι → L'.ι → ℤ}
    (h : ∀ k l, IsSignedCount (coreLoop L k) (coreLoop L' l) (n k l)) :
    diagramAlgebraicIntersection L L' = ∑ k, ∑ l, n k l :=
  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    algebraicIntersection_eq_of_isSignedCount (h k l)

/-- Modulo two the number of two transverse simple diagrams is their number of common points. -/
theorem diagramAlgebraicIntersection_modTwo
    {L L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)} (hL : IsSimpleDiagram L)
    (hL' : IsSimpleDiagram L') (h : ∀ k l, ∃ n, IsSignedCount (coreLoop L k) (coreLoop L' l) n) :
    (diagramAlgebraicIntersection L L' : ZMod 2) =
      (((⋃ k, range (core L k)) ∩ ⋃ l, range (core L' l)).ncard : ZMod 2) := by
  classical
  let T : L.ι × L'.ι → Set (Circle × Circle) :=
    fun q => {p | coreLoop L q.1 p.1 = coreLoop L' q.2 p.2}
  have hfin : ∀ q, (T q).Finite := fun q => by
    obtain ⟨n, v, w, -, hf, -⟩ := h q.1 q.2
    exact hf
  let P : Finset ((_ : L.ι × L'.ι) × Circle × Circle) :=
    Finset.univ.sigma fun q => (hfin q).toFinset
  have hP : ((⋃ k, range (core L k)) ∩ ⋃ l, range (core L' l)).ncard = P.card := by
    have e : (⋃ k, range (core L k)) ∩ ⋃ l, range (core L' l) =
        (fun x => core L x.1.1 x.2.1) '' (P : Set ((_ : L.ι × L'.ι) × Circle × Circle)) := by
      ext z
      simp only [mem_inter_iff, mem_iUnion, mem_range, mem_image, P, Finset.coe_sigma,
        Finset.coe_univ, mem_sigma_iff, mem_univ, true_and, Finite.coe_toFinset, T]
      constructor
      · rintro ⟨⟨k, s, rfl⟩, l, t, e⟩
        exact ⟨⟨(k, l), s, t⟩, e.symm, rfl⟩
      · rintro ⟨⟨⟨k, l⟩, s, t⟩, e, rfl⟩
        exact ⟨⟨k, s, rfl⟩, l, t, e.symm⟩
    rw [e, InjOn.ncard_image, ncard_coe_finset]
    rintro ⟨⟨k, l⟩, s, t⟩ hx ⟨⟨k', l'⟩, s', t'⟩ hy (e' : core L k s = core L k' s')
    simp only [P, Finset.coe_sigma, mem_sigma_iff, Finset.coe_univ, mem_univ, true_and,
      Finite.coe_toFinset, T, mem_ofPred_eq] at hx hy
    have h1 := hL.2.1 (a₁ := (k, s)) (a₂ := (k', s')) e'
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h2 := hL'.2.1 (a₁ := (l, t)) (a₂ := (l', t')) (hx.symm.trans hy)
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rfl
  rw [hP, Finset.card_sigma, diagramAlgebraicIntersection, ← Fintype.sum_prod_type', Int.cast_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := h q.1 q.2
  rw [algebraicIntersection_modTwo hn, ncard_eq_toFinset_card _ (hfin q)]

/-- On the torus one loop `a` and one loop `b` have number one, in that order. -/
theorem diagramAlgebraicIntersection_chordBands (c : ℝ) (hc : c ∈ Icc (1 / 8 : ℝ) (5 / 16)) :
    diagramAlgebraicIntersection
      (chordBands (k := 0) (by norm_num) (fun _ : Unit => c) (fun _ => hc)
        fun a b h => absurd (Subsingleton.elim a b) h)
      (chordBands (k := 1) (by norm_num) (fun _ : Unit => c) (fun _ => hc)
        fun a b h => absurd (Subsingleton.elim a b) h) = 1 := by
  show ∑ k : Unit, ∑ l : Unit, algebraicIntersection _ _ = 1
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [coreLoop_chordBands, coreLoop_chordBands]
  exact (algebraicIntersection_chord (g := 1) (j := 0)
    ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ one_pos).1

/-- On the torus two parallel loops `a` and one loop `b` have number two, and minus two in the
other order: all pairs of loops count, with sign. -/
theorem exists_diagramAlgebraicIntersection_eq_two :
    ∃ L L' : FramedLink (FiniteTypeSurface 1 ∅ × Ioo (-1 : ℝ) 1),
      IsVertical L ∧ IsVertical L' ∧ Fintype.card L.ι = 2 ∧ Fintype.card L'.ι = 1 ∧
        diagramAlgebraicIntersection L L' = 2 ∧ diagramAlgebraicIntersection L' L = -2 := by
  let L := chordBands (k := 0) (by norm_num) (fun b : Bool => cond b (5 / 16) (1 / 8))
    (fun b => by cases b <;> norm_num)
    (fun a b h => by cases a <;> cases b <;> first | exact absurd rfl h | norm_num [abs_of_nonneg, abs_of_neg])
  let L' := chordBands (k := 1) (by norm_num) (fun _ : Unit => 1 / 8)
    (fun _ => by norm_num) (fun a b h => absurd (Subsingleton.elim a b) h)
  have h2 : diagramAlgebraicIntersection L L' = 2 := by
    show ∑ k : Bool, ∑ l : Unit, algebraicIntersection (coreLoop L k) (coreLoop L' l) = 2
    have hone : ∀ (k : Bool) (l : Unit),
        algebraicIntersection (coreLoop L k) (coreLoop L' l) = 1 := fun k l => by
      simp only [L, L']
      rw [coreLoop_chordBands, coreLoop_chordBands]
      exact (algebraicIntersection_chord (g := 1) (j := 0)
        (by cases k <;> norm_num) (by norm_num) one_pos).1
    simp only [Finset.sum_const, hone, Finset.card_univ, Fintype.card_bool, Fintype.card_unit]
    norm_num
  exact ⟨L, L', fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, h2,
    by rw [diagramAlgebraicIntersection_swap, h2]⟩

/-- The empty diagram has algebraic intersection number zero with every diagram. -/
theorem diagramAlgebraicIntersection_empty {g : ℕ} {V : Finset (ClosedSurface g)}
    (L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :
    diagramAlgebraicIntersection (FramedLink.empty (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) L
      = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  exact k.elim

end IntersectionFormSanity
