import Canon.Published2.FigureEightGroup
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Skein.CharacterVariety.APolynomial

/-!
# Tests for the group of the figure-eight knot

The presentation has its universal property, and it presents the fundamental group of the complement
of the figure-eight knot in the 3-sphere, with the generator `a` as a meridian and `longitude` as
the longitude.
-/

namespace Published2.FigureEightGroupSanity

open Published2.FigureEightGroup

/-! ### The presentation -/

/-- Two elements of a group satisfy the relation exactly if they make the relator trivial. -/
theorem lift_relator_eq_one_iff {G : Type*} [Group G] (x y : G) :
    FreeGroup.lift ![x, y] relator = 1 ↔ x * y * x⁻¹ * y * x = y * x * y⁻¹ * x * y := by
  rw [relator, map_mul, map_inv, mul_inv_eq_one]
  simp

/-- The relation of the group. -/
theorem relation : a * b * a⁻¹ * b * a = b * a * b⁻¹ * a * b := by
  have h : PresentedGroup.mk {relator} relator = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  exact mul_inv_eq_one.1 h

/-- The universal property of the presentation: two elements of a group that satisfy the relation
are the images of the generators under exactly one homomorphism. -/
theorem existsUnique_hom {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ * y * x = y * x * y⁻¹ * x * y) :
    ∃! f : FigureEightGroup →* G, f a = x ∧ f b = y := by
  have hr : ∀ r ∈ ({relator} : Set (FreeGroup (Fin 2))), FreeGroup.lift ![x, y] r = 1 := by
    rintro r rfl
    exact (lift_relator_eq_one_iff x y).2 h
  refine ⟨PresentedGroup.toGroup hr, ⟨PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩,
    fun f hf => PresentedGroup.ext fun i => ?_⟩
  fin_cases i
  · exact hf.1.trans (PresentedGroup.toGroup.of hr (x := 0)).symm
  · exact hf.2.trans (PresentedGroup.toGroup.of hr (x := 1)).symm

/-- Two homomorphisms from the group that agree on both generators are equal. -/
theorem hom_ext {G : Type*} [Group G] {f g : FigureEightGroup →* G}
    (ha : f a = g a) (hb : f b = g b) : f = g :=
  (existsUnique_hom (by simp only [← map_mul, ← map_inv, relation])).unique ⟨rfl, rfl⟩
    ⟨ha.symm, hb.symm⟩

/-- The relation in the form `a⁻¹ b a b⁻¹ a b = b a⁻¹ b a`. -/
theorem relation_conj : a⁻¹ * b * a * b⁻¹ * a * b = b * a⁻¹ * b * a := by
  simpa only [mul_assoc, inv_mul_cancel_left] using (congrArg (a⁻¹ * ·) relation).symm

/-- The relation in the form `a w = w b` of a knot with two bridges, with `w = b⁻¹ a b a⁻¹`. -/
theorem relation_twoBridge : a * (b⁻¹ * a * b * a⁻¹) = b⁻¹ * a * b * a⁻¹ * b := by
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
    (congrArg (b⁻¹ * · * a⁻¹) relation).symm

/-- The group agrees with the group `FigureEightKnotGroup` of the library, which has the relation
of a knot with two bridges, and the longitudes are inverse to each other. -/
theorem exists_mulEquiv_figureEightKnotGroup : ∃ e : FigureEightKnotGroup ≃* FigureEightGroup,
    e (PresentedGroup.of 0) = a ∧ e (PresentedGroup.of 1) = b ∧
      e (PresentedGroup.mk _ FigureEightKnotGroup.longitude) = longitude⁻¹ := by
  have hr : ∀ r ∈ ({FigureEightKnotGroup.relator} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![a, b] r = 1 := by
    rintro r rfl
    rw [FigureEightKnotGroup.relator, map_mul, map_inv, mul_inv_eq_one]
    simpa [FigureEightKnotGroup.word] using relation_twoBridge
  set f : FigureEightKnotGroup →* FigureEightGroup := PresentedGroup.toGroup hr
  have hfa : f (PresentedGroup.of 0) = a := PresentedGroup.toGroup.of hr
  have hfb : f (PresentedGroup.of 1) = b := PresentedGroup.toGroup.of hr
  set x : FigureEightKnotGroup := PresentedGroup.of 0
  set y : FigureEightKnotGroup := PresentedGroup.of 1
  have h : x * (y⁻¹ * x * y * x⁻¹) = y⁻¹ * x * y * x⁻¹ * y := by
    have h1 : PresentedGroup.mk {FigureEightKnotGroup.relator} FigureEightKnotGroup.relator = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [FigureEightKnotGroup.relator, map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  obtain ⟨g, ⟨hga, hgb⟩, -⟩ := existsUnique_hom (x := x) (y := y) (by
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] using
      (congrArg (y * · * x) h).symm)
  refine ⟨f.toMulEquiv g (PresentedGroup.ext fun i => ?_) (hom_ext ?_ ?_), hfa, hfb, ?_⟩
  · fin_cases i
    · exact (congrArg g hfa).trans hga
    · exact (congrArg g hfb).trans hgb
  · exact (congrArg f hga).trans hfa
  · exact (congrArg f hgb).trans hfb
  · have h1 : PresentedGroup.mk _ FigureEightKnotGroup.longitude =
        y⁻¹ * x * y * x⁻¹ * x⁻¹ * y * x * y⁻¹ := rfl
    refine (congrArg f h1).trans ?_
    simp only [map_mul, map_inv, hfa, hfb, longitude]
    group

/-! ### The meridian and the longitude -/

/-- In a group with two elements that satisfy the relation, the relation `x y x⁻¹ y⁻¹ x =
y x⁻¹ y⁻¹ x y` holds as well. -/
theorem relation_commutator {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ * y * x = y * x * y⁻¹ * x * y) :
    x * y * x⁻¹ * y⁻¹ * x = y * x⁻¹ * y⁻¹ * x * y := by
  refine (mul_inv_eq_one.1 ?_).symm
  calc y * x⁻¹ * y⁻¹ * x * y * (x * y * x⁻¹ * y⁻¹ * x)⁻¹
      = y * x⁻¹ * y⁻¹ * (x * y * x⁻¹ * y * x * (y * x * y⁻¹ * x * y)⁻¹) *
        (y * x⁻¹ * y⁻¹)⁻¹ := by group
    _ = 1 := by rw [h, mul_inv_cancel, mul_one, mul_inv_cancel]

/-- The meridian and the longitude commute. -/
theorem commute_longitude : Commute a longitude := by
  have h1 := relation_commutator relation
  have h2 := relation_commutator relation.symm
  calc a * longitude = a * b * a⁻¹ * b⁻¹ * a * (a * b⁻¹ * a⁻¹ * b) := by
        simp only [longitude, pow_two, mul_assoc]
    _ = b * a⁻¹ * b⁻¹ * a * (b * a * b⁻¹ * a⁻¹ * b) := by
        rw [h1]
        simp only [mul_assoc]
    _ = longitude * a := by
        rw [h2]
        simp only [longitude, pow_two, mul_assoc]

/-- There is a homomorphism to the integers, the linking number with the knot, that takes the value
`1` at both generators and `0` at the longitude. -/
theorem exists_linkingNumber : ∃ f : FigureEightGroup →* Multiplicative ℤ,
    f a = Multiplicative.ofAdd 1 ∧ f b = Multiplicative.ofAdd 1 ∧
      f longitude = Multiplicative.ofAdd 0 := by
  obtain ⟨f, ⟨ha, hb⟩, -⟩ := existsUnique_hom (x := Multiplicative.ofAdd (1 : ℤ))
    (y := Multiplicative.ofAdd (1 : ℤ)) rfl
  refine ⟨f, ha, hb, ?_⟩
  simp only [longitude, map_mul, map_inv, map_pow, ha, hb]
  rfl

/-- The meridian generates the group as a normal subgroup. -/
theorem normalClosure_a : Subgroup.normalClosure {a} = (⊤ : Subgroup FigureEightGroup) := by
  have h : QuotientGroup.mk' (Subgroup.normalClosure {a}) = 1 := by
    have ha : QuotientGroup.mk' (Subgroup.normalClosure {a}) a = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    have h1 := congrArg (QuotientGroup.mk' (Subgroup.normalClosure {a})) relation
    simp only [map_mul, map_inv, ha, one_mul, mul_one, inv_one, mul_inv_cancel] at h1
    exact hom_ext ha (mul_eq_left.1 h1)
  rw [← QuotientGroup.ker_mk' (Subgroup.normalClosure {a}), h, MonoidHom.ker_one]

/-- The inversion of the knot: an automorphism of the group inverts the meridian and the
longitude. -/
theorem exists_mulAut_inv : ∃ e : FigureEightGroup ≃* FigureEightGroup,
    e a = a⁻¹ ∧ e longitude = longitude⁻¹ := by
  obtain ⟨f, ⟨ha, hb⟩, -⟩ := existsUnique_hom (x := a⁻¹) (y := b⁻¹) (by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (·⁻¹) relation)
  have h : f.comp f = MonoidHom.id _ := hom_ext
    (by simp only [MonoidHom.comp_apply, ha, map_inv, inv_inv, MonoidHom.id_apply])
    (by simp only [MonoidHom.comp_apply, hb, map_inv, inv_inv, MonoidHom.id_apply])
  refine ⟨f.toMulEquiv f h h, ha, ?_⟩
  change f longitude = _
  simp only [longitude, map_mul, map_inv, map_pow, ha, hb]
  group

/-- The figure-eight knot is isotopic to its mirror image: an automorphism of the group fixes the
meridian and inverts the longitude. -/
theorem exists_mulAut_mirror : ∃ e : FigureEightGroup ≃* FigureEightGroup,
    e a = a ∧ e longitude = longitude⁻¹ := by
  -- the automorphism carries `b` to `c`
  obtain ⟨c, hc⟩ : ∃ c, c = b * a * b⁻¹ := ⟨_, rfl⟩
  have h1 : c * a * c⁻¹ = a * b * a⁻¹ := by
    simpa only [hc, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel,
      mul_one] using (congrArg (· * (a⁻¹ * b⁻¹)) relation).symm
  have h2 : c * b = b * a := by rw [hc, inv_mul_cancel_right]
  have h3 : c * a = a * b * a⁻¹ * c := by rw [← h1, inv_mul_cancel_right]
  obtain ⟨f, ⟨ha, hb⟩, -⟩ := existsUnique_hom (x := a) (y := c) (by
    calc a * c * a⁻¹ * c * a = a * c * a⁻¹ * (c * a) := mul_assoc _ _ _
      _ = a * (c * b) * a⁻¹ * c := by rw [h3]; group
      _ = a * b * c := by rw [h2]; group
      _ = c * a * c⁻¹ * a * c := by rw [h1]; group)
  have hf : f.comp f = (MulAut.conj a).toMonoidHom := hom_ext (by simp [ha])
    (by
      simp only [MonoidHom.comp_apply, hb]
      rw [hc]
      simp only [map_mul, map_inv, ha, hb, h1]
      simp)
  have hbij : Function.Bijective (f ∘ f) := by
    rw [← MonoidHom.coe_comp, hf]
    exact (MulAut.conj a).bijective
  refine ⟨MulEquiv.ofBijective f ⟨hbij.1.of_comp, hbij.2.of_comp⟩, ha, ?_⟩
  change f longitude = _
  have h4 : f longitude = (c * a * c⁻¹)⁻¹ * a ^ 2 * c⁻¹ * a⁻¹ * c := by
    simp only [longitude, map_mul, map_inv, map_pow, ha, hb]
    group
  have h5 : a * c⁻¹ = c⁻¹ * (a * b * a⁻¹) := by rw [← h1]; group
  calc f longitude = a * b⁻¹ * (a * c⁻¹) * a⁻¹ * c := by rw [h4, h1]; group
    _ = a * (c * b)⁻¹ * a * b * a⁻¹ * a⁻¹ * c := by rw [h5]; group
    _ = longitude⁻¹ := by rw [h2, hc, longitude]; group

/-- The figure-eight knot is the closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, and its group in the
Artin presentation is isomorphic to the presented group, with the same longitude. -/
theorem exists_mulEquiv_artin :
    ∃ e : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord)) ≃*
      FigureEightGroup, e (PresentedGroup.of 0) = a ∧ e Braid.figureEightLongitude = longitude := by
  have hr : ∀ r ∈ Set.range (Braid.artinRelator Braid.figureEightWord),
      FreeGroup.lift ![a, a * b * a⁻¹, b] r = 1 := by
    refine Set.forall_mem_range.2 fun k => ?_
    rw [Braid.artinRelator]
    match k with
    | 0 =>
      rw [APolynomial.FigureEightArtin.artinWordEquiv_of_zero]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      trans b * a⁻¹ * b⁻¹ * (a * b * a⁻¹ * b * a) * b⁻¹ * a⁻¹
      · group
      · rw [relation]
        group
    | 1 =>
      rw [APolynomial.FigureEightArtin.artinWordEquiv_of_one]
      simp [mul_assoc]
    | 2 =>
      rw [APolynomial.FigureEightArtin.artinWordEquiv_of_two]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      trans b⁻¹ * b⁻¹ * a * b⁻¹ * a⁻¹ * (b * a * b⁻¹ * a * b) * a⁻¹ * b
      · group
      · rw [← relation]
        group
  set f := PresentedGroup.toGroup hr
  have hf (i : Fin 3) : f (PresentedGroup.of i) = ![a, a * b * a⁻¹, b] i :=
    PresentedGroup.toGroup.of hr
  have h0 := APolynomial.FigureEightArtin.of_zero_eq
  have h1 := APolynomial.FigureEightArtin.of_one_eq
  set x : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord)) :=
    PresentedGroup.of 0
  set y : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord)) :=
    PresentedGroup.of 2
  rw [h1] at h0
  obtain ⟨g, ⟨hga, hgb⟩, -⟩ := existsUnique_hom (x := x) (y := y) (by
    refine mul_inv_eq_one.1 ?_
    trans (y * x⁻¹ * y⁻¹)⁻¹ * (x⁻¹ * (x * y * x⁻¹ * y⁻¹ * (x * y * x⁻¹) * y * x * y⁻¹ * x⁻¹)) *
      (y * x⁻¹ * y⁻¹)
    · group
    · rw [← h0]
      group)
  refine ⟨f.toMulEquiv g (PresentedGroup.ext fun i => ?_) (hom_ext ?_ ?_), hf 0, ?_⟩
  · match i with
    | 0 => exact (congrArg g (hf 0)).trans hga
    | 1 =>
      refine (congrArg g (hf 1)).trans ?_
      simp [hga, hgb, h1]
    | 2 => exact (congrArg g (hf 2)).trans hgb
  · exact (congrArg f hga).trans (hf 0)
  · exact (congrArg f hgb).trans (hf 2)
  · change f Braid.figureEightLongitude = longitude
    simp only [Braid.figureEightLongitude, map_mul, map_inv, hf, Matrix.cons_val]
    rw [relation_commutator relation, longitude, pow_two]
    group

/-- The presentation gives the group of the figure-eight knot in the 3-sphere: for every meridian
and longitude of the knot an isomorphism of the fundamental group of the complement carries them
to `a` and `longitude`. -/
theorem exists_mulEquiv_of_isPeripheralPair {x : Knot.figureEight.toSphere.complement}
    {m l : FundamentalGroup Knot.figureEight.toSphere.complement x}
    (h : Knot.IsPeripheralPair Knot.figureEight.toSphere m l) :
    ∃ e : FundamentalGroup Knot.figureEight.toSphere.complement x ≃* FigureEightGroup,
      e m = a ∧ e l = longitude := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨y, m', l', f, h', hm', hl'⟩ := hL.exists_isPeripheralPair_figureEight
  obtain ⟨e, hem, hel⟩ :=
    (hiso'.symm.trans hiso).toSphere.symm.exists_mulEquiv_of_isPeripheralPair h h'
  obtain ⟨g, hga, hgl⟩ := exists_mulEquiv_artin
  obtain ⟨i, hia, hil⟩ := exists_mulAut_inv
  obtain ⟨j, hja, hjl⟩ := exists_mulAut_mirror
  have hm : g (f (e m)) = a ∨ g (f (e m)) = a⁻¹ := by
    simpa only [hem, ← hga, ← map_inv, g.injective.eq_iff] using hm'
  have hl : g (f (e l)) = longitude ∨ g (f (e l)) = longitude⁻¹ := by
    simpa only [hel, ← hgl, ← map_inv, g.injective.eq_iff] using hl'
  rcases hm with hm | hm <;> rcases hl with hl | hl
  · exact ⟨e.trans (f.trans g), hm, hl⟩
  · exact ⟨(e.trans (f.trans g)).trans j, by simp [hm, hja], by simp [hl, hjl]⟩
  · exact ⟨((e.trans (f.trans g)).trans i).trans j, by simp [hm, hia, hja], by simp [hl, hil, hjl]⟩
  · exact ⟨(e.trans (f.trans g)).trans i, by simp [hm, hia], by simp [hl, hil]⟩

/-- The figure-eight knot has a colouring with five colours: the generators go to two reflections of
a pentagon. -/
theorem exists_hom_dihedralGroup : ∃ f : FigureEightGroup →* DihedralGroup 5,
    f a = DihedralGroup.sr 0 ∧ f b = DihedralGroup.sr 1 :=
  (existsUnique_hom (x := DihedralGroup.sr 0) (y := DihedralGroup.sr 1) (by decide)).exists

/-- The group of the figure-eight knot is not commutative. -/
theorem a_mul_b_ne : a * b ≠ b * a := by
  intro h
  obtain ⟨f, ha, hb⟩ := exists_hom_dihedralGroup
  have h1 := congrArg f h
  rw [map_mul, map_mul, ha, hb] at h1
  exact absurd h1 (by decide)

/-! ### Representations by matrices -/

/-- An element `τ` is a root of the Riley polynomial exactly if the matrices with the parameters `μ`
and `τ` are the values of the generators under a representation of the group. -/
theorem isRoot_rileyPolynomial_iff {R : Type*} [CommRing R] (μ : Rˣ) (τ : R) :
    (rileyPolynomial μ).IsRoot τ ↔
      ∃ f : FigureEightGroup →* Matrix.SpecialLinearGroup (Fin 2) R,
        (f a).val = !![(μ : R), 1; 0, (μ⁻¹ : Rˣ)] ∧ (f b).val = !![(μ : R), 0; τ, (μ⁻¹ : Rˣ)] := by
  obtain ⟨m, hm⟩ : ∃ m : R, m = μ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : R, n = (μ⁻¹ : Rˣ) := ⟨_, rfl⟩
  have hmn : m * n = 1 := by rw [hm, hn, Units.mul_inv]
  rw [rileyPolynomial, ← hm, ← hn]
  obtain ⟨x, hx⟩ : ∃ x : Matrix.SpecialLinearGroup (Fin 2) R, x.val = !![m, 1; 0, n] :=
    ⟨⟨!![m, 1; 0, n], by simp [Matrix.det_fin_two_of, hmn]⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Matrix.SpecialLinearGroup (Fin 2) R, y.val = !![m, 0; τ, n] :=
    ⟨⟨!![m, 0; τ, n], by simp [Matrix.det_fin_two_of, hmn]⟩, rfl⟩
  have key : x * y * x⁻¹ * y * x = y * x * y⁻¹ * x * y ↔
      τ ^ 2 + (3 - m ^ 2 - n ^ 2) * (1 - τ) = 0 := by
    rw [Matrix.SpecialLinearGroup.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two,
      Fin.forall_fin_two]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hx, hy,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val]
    constructor
    · rintro ⟨⟨-, h⟩, -⟩
      linear_combination (m ^ 2 - 3 * m * n + n ^ 2 + 3 * τ - 3) * hmn - h
    · intro h
      refine ⟨⟨by ring, ?_⟩, ?_, by ring⟩
      · linear_combination (m ^ 2 - 3 * m * n + n ^ 2 + 3 * τ - 3) * hmn - h
      · linear_combination
          (-m ^ 2 * τ + 3 * m * n * τ - n ^ 2 * τ - 3 * τ ^ 2 + 3 * τ) * hmn + τ * h
  rw [← hx, ← hy]
  have hr : (Polynomial.X ^ 2 + Polynomial.C (3 - m ^ 2 - n ^ 2) * (1 - Polynomial.X)).IsRoot τ ↔
      τ ^ 2 + (3 - m ^ 2 - n ^ 2) * (1 - τ) = 0 := by
    simp [Polynomial.IsRoot]
  rw [hr, ← key]
  constructor
  · intro h
    obtain ⟨f, ⟨ha, hb⟩, -⟩ := existsUnique_hom h
    exact ⟨f, by rw [ha], by rw [hb]⟩
  · rintro ⟨f, ha, hb⟩
    have h := congrArg f relation
    simp only [map_mul, map_inv] at h
    rwa [show f a = x from Subtype.ext ha, show f b = y from Subtype.ext hb] at h

/-- For an element `t` of a commutative ring with `t² - t + 1 = 0` the group has a representation by
parabolic matrices. It takes the longitude to minus the elementary matrix with the entry `2 - 4 t`,
whose square is `-12`. -/
theorem exists_parabolic {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 - t + 1 = 0) :
    ∃ f : FigureEightGroup →* Matrix.SpecialLinearGroup (Fin 2) R,
      (f a).val = !![1, 1; 0, 1] ∧ (f b).val = !![1, 0; t, 1] ∧
        (f longitude).val = -!![1, 2 - 4 * t; 0, 1] ∧ (2 - 4 * t) ^ 2 = -12 := by
  obtain ⟨f, ha, hb⟩ := (isRoot_rileyPolynomial_iff (1 : Rˣ) t).1 (by
    rw [rileyPolynomial, Polynomial.IsRoot.def]
    simp
    linear_combination ht)
  simp only [inv_one, Units.val_one] at ha hb
  refine ⟨f, ha, hb, ?_, by linear_combination 16 * ht⟩
  simp only [longitude, map_mul, map_inv, pow_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ha, hb, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- For parabolic matrices the Riley polynomial is `τ² - τ + 1`. -/
theorem rileyPolynomial_one :
    rileyPolynomial (1 : ℤˣ) = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  rw [rileyPolynomial]
  norm_num
  ring

/-- The Riley polynomial does not change if `μ` is replaced by its inverse. -/
theorem rileyPolynomial_inv {R : Type*} [CommRing R] (μ : Rˣ) :
    rileyPolynomial μ⁻¹ = rileyPolynomial μ := by
  rw [rileyPolynomial, rileyPolynomial, inv_inv, sub_right_comm]

/-- The Riley polynomial takes the value `1` at `2 - μ² - μ⁻²`, so at its roots other than `0` the
commutator of the two matrices does not have trace `2`. -/
theorem eval_rileyPolynomial {R : Type*} [CommRing R] (μ : Rˣ) :
    (rileyPolynomial μ).eval (2 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2) = 1 := by
  simp [rileyPolynomial]
  ring

open Polynomial in
/-- The Riley polynomial is monic of degree two. -/
theorem monic_rileyPolynomial {R : Type*} [CommRing R] [Nontrivial R] (μ : Rˣ) :
    (rileyPolynomial μ).Monic ∧ (rileyPolynomial μ).natDegree = 2 := by
  have h : rileyPolynomial μ = X ^ 2 + (C (-(3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2)) * X +
      C (3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2)) := by
    rw [rileyPolynomial, C_neg]
    ring
  have hd : (C (-(3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2)) * X +
      C (3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2)).degree < ((2 : ℕ) : WithBot ℕ) :=
    degree_linear_le.trans_lt (by norm_num)
  refine ⟨h ▸ monic_X_pow_add hd, h ▸ ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

/-- The product of the polynomial with the factor `l - 1` of the abelian representations is an
A-polynomial of the figure-eight knot in the 3-sphere. -/
theorem isAPolynomial : Knot.IsAPolynomial Knot.figureEight.toSphere
    ((MvPolynomial.X 0 - 1) * aPolynomial) := by
  convert Knot.isAPolynomial_figureEight_toSphere using 2
  rw [aPolynomial]
  ring

/-- The factor `l - 1` of the abelian representations does not divide the polynomial. -/
theorem not_dvd_aPolynomial : ¬ (MvPolynomial.X 0 - 1) ∣ aPolynomial := by
  intro h
  have h1 := map_dvd (MvPolynomial.eval ![1, 1]) h
  norm_num [aPolynomial] at h1

/-- Without the factor `l - 1` the polynomial does not cut out all pairs of eigenvalues of the
knot. -/
theorem not_isAPolynomial : ¬ Knot.IsAPolynomial Knot.figureEight.toSphere aPolynomial := by
  intro h
  rcases isAPolynomial.eq_or_eq_neg h with h1 | h1 <;>
    have h2 := congrArg (MvPolynomial.eval ![3, 1]) h1 <;> norm_num [aPolynomial] at h2

/-- The point `(-1, 1)` of the complete hyperbolic structure is a zero of the A-polynomial. -/
theorem eval_aPolynomial : MvPolynomial.eval ![-1, 1] aPolynomial = 0 := by
  simp [aPolynomial]

/-- At a pair `(l, m)` with `l ≠ -m²` the A-polynomial is, up to a unit, the Riley polynomial at the
corner entry `τ` with `τ (l + m²) = (m² - 1) (1 - l)`. -/
theorem aeval_aPolynomial_eq_eval_rileyPolynomial {K : Type*} [Field K] (l : K) (m : Kˣ)
    (h : l + (m : K) ^ 2 ≠ 0) :
    MvPolynomial.aeval ![l, (m : K)] aPolynomial = (m : K) ^ 2 * (l + (m : K) ^ 2) ^ 2 *
      (rileyPolynomial m).eval (((m : K) ^ 2 - 1) * (1 - l) / (l + (m : K) ^ 2)) := by
  have hm : (m : K) ≠ 0 := m.ne_zero
  simp [aPolynomial, rileyPolynomial]
  field_simp
  ring

/-- On the line `l = 1` of the abelian representations the A-polynomial is a multiple of the
Alexander polynomial `t² - 3 t + 1` of the knot at `t = m²`. -/
theorem eval_one_aPolynomial (m : ℤ) : MvPolynomial.eval ![1, m] aPolynomial =
    -(((m ^ 2) ^ 2 - 3 * m ^ 2 + 1) * (m ^ 2 + 1) ^ 2) := by
  simp only [aPolynomial, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val]
  ring

/-- The A-polynomial in the symmetric form `2 - m⁴ - m⁻⁴ + m² + m⁻² + l + l⁻¹`, up to the factor
`l m⁴`. -/
theorem aeval_aPolynomial {R : Type*} [CommRing R] (l m : Rˣ) :
    MvPolynomial.aeval ![(l : R), (m : R)] aPolynomial =
      l * m ^ 4 * (2 - m ^ 4 - (m⁻¹ : Rˣ) ^ 4 + m ^ 2 + (m⁻¹ : Rˣ) ^ 2 + l + (l⁻¹ : Rˣ)) := by
  have hl := l.mul_inv
  have hm := m.mul_inv
  simp only [aPolynomial, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    MvPolynomial.aeval_X, Matrix.cons_val]
  linear_combination (l * ((m * (m⁻¹ : Rˣ)) ^ 3 + (m * (m⁻¹ : Rˣ)) ^ 2 + m * (m⁻¹ : Rˣ) + 1) -
    l * m ^ 2 * (m * (m⁻¹ : Rˣ) + 1)) * hm - m ^ 4 * hl

end Published2.FigureEightGroupSanity
