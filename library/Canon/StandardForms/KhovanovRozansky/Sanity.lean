/-
Tests for the shift `⟨1⟩` of complexes of factorizations.
-/
import Canon.StandardForms.KhovanovRozansky
import Canon.MatrixFactorization.ComplexCategory
import Canon.Lemmas.KhovanovRozansky.Moves.Shift
import Canon.Lemmas.MatrixFactorization.HmfHomology

/-!
# Tests for the parity shift on complexes of factorizations

The shift replaces every term and differential by its shift, commutes with the map from the
category `K_w` up to a natural isomorphism, gives the complex back when applied twice, and moves
the even line to the odd line, to which it is not isomorphic.
-/

namespace StandardForms.KhovanovRozansky.Sanity

open CategoryTheory MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The class of a complex of factorizations in the homotopy category of complexes. -/
noncomputable def classOfComplex (X : CochainComplex (GradedFactorization ι n w) ℤ) :
    _root_.HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ) :=
  (_root_.HomotopyCategory.quotient _ _).obj
    (((toHmfAll ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)

/-- Value. The terms of the shifted complex are the shifts of the terms, and its differentials
are the shifted differentials. -/
theorem parityShift_term (X : CochainComplex (GradedFactorization ι n w) ℤ) (i j : ℤ) :
    (((parityShift ι n w).obj (classOfComplex X)).as.X i).as = (X.X i).shift ∧
      ((parityShift ι n w).obj (classOfComplex X)).as.d i j =
        (toHmfAll ι n w).map ((MatrixFactorization.shiftFunctor ι n w).map (X.d i j)) :=
  ⟨rfl, rfl⟩

/-- Property. The basis and the degrees stay, the parities change and the differential of every
term changes its sign. -/
theorem parityShift_data (X : CochainComplex (GradedFactorization ι n w) ℤ) (i : ℤ) :
    (∀ g, (((parityShift ι n w).obj (classOfComplex X)).as.X i).as.parity g =
        (X.X i).parity g + 1) ∧
      (∀ g, (((parityShift ι n w).obj (classOfComplex X)).as.X i).as.deg g = (X.X i).deg g) ∧
      (((parityShift ι n w).obj (classOfComplex X)).as.X i).as.d = -(X.X i).d :=
  ⟨fun _ => rfl, fun _ => rfl, rfl⟩

/-- Link. If a complex of `K_w` has the factorizations of `X` for its terms, its shift in `K_w`
has the terms of the shift of the class of `X`. -/
theorem parityShift_eq_complexCategory (K : (complexCategory ι n w (fun _ => 2)).1)
    (X : CochainComplex (GradedFactorization ι n w) ℤ)
    (h : ∀ i, complexCategory.term K i = X.X i) (i : ℤ) :
    complexCategory.term ((complexCategory.parityShift ι n w (fun _ => 2)).obj K) i =
      (((parityShift ι n w).obj (classOfComplex X)).as.X i).as :=
  (rfl : _ = (complexCategory.term K i).shift).trans (congrArg GradedFactorization.shift (h i))

/-- Property. The shift carries the class of a chain map to the class of the shifted map. -/
theorem parityShift_map {X Y : CochainComplex (hmfAll ι n w) ℤ} (f : X ⟶ Y) :
    (parityShift ι n w).map ((_root_.HomotopyCategory.quotient _ _).map f) =
      (_root_.HomotopyCategory.quotient _ _).map
        (((hmfAllShift ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
  rfl

/-- Property. Applied twice the shift gives the complex back. -/
theorem nonempty_parityShift_parityShift (X : CochainComplex (GradedFactorization ι n w) ℤ) :
    Nonempty ((parityShift ι n w).obj ((parityShift ι n w).obj (classOfComplex X)) ≅
      classOfComplex X) :=
  _root_.KhovanovRozansky.complexEquiv_shiftIter_two X

/-- Link. On morphisms the shift of the library's `K_w` and this one are given by the same
linear map. -/
theorem shift_map_eq (M N : GradedFactorization ι n w) (f : M ⟶ N)
    (g : Weighted.of M ⟶ Weighted.of N) (h : g.1 = f.1) :
    ((Weighted.shift ι n w (fun _ => 2)).map g).1 =
        ((MatrixFactorization.shiftFunctor ι n w).map f).1 ∧
      (hmfAllShift ι n w).map ((toHmfAll ι n w).map f) =
        (toHmfAll ι n w).map ((MatrixFactorization.shiftFunctor ι n w).map f) :=
  ⟨h, rfl⟩

/-- For variables of degree `2`, the inclusion of `hmf_w` into the homotopy category of all graded
factorizations. -/
noncomputable def inclusion (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    hmf ι n w (fun _ => 2) ⥤ hmfAll ι n w :=
  ObjectProperty.ι _ ⋙ Weighted.toHmfAll ι n w

instance : (inclusion ι n w).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨g, rfl⟩ := ObjectProperty.homMk_surjective g
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective g
    exact (toHmfAll ι n w).map_add

/-- Link. The inclusion of `hmf_w` into all factorizations carries the shift of `hmf_w` to the
shift of all factorizations, naturally. -/
theorem nonempty_hmfShift_comp_inclusion_iso :
    Nonempty (hmfShift ι n w (fun _ => 2) ⋙ inclusion ι n w ≅
      inclusion ι n w ⋙ hmfAllShift ι n w) :=
  ⟨NatIso.ofComponents (fun X => Iso.refl _) fun {X Y} f => by
    obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective f.hom
    obtain rfl : ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map g) = f :=
      ObjectProperty.hom_ext _ hg
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Link. The map from `K_w` to the homotopy category of complexes over all factorizations,
induced term by term by the inclusion, carries the shift `⟨1⟩` of `K_w` to this one, naturally. -/
theorem nonempty_complexCategoryParityShift_comp_iso :
    Nonempty (complexCategory.parityShift ι n w (fun _ => 2) ⋙
        ObjectProperty.ι _ ⋙ (inclusion ι n w).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      ObjectProperty.ι _ ⋙ (inclusion ι n w).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        parityShift ι n w) := by
  obtain ⟨e⟩ := nonempty_hmfShift_comp_inclusion_iso (ι := ι) (n := n) (w := w)
  exact ⟨Functor.isoWhiskerLeft (ObjectProperty.ι _)
    (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (inclusion ι n w ⋙ hmfAllShift ι n w))
        (ComplexShape.up ℤ)).symm)⟩

/-- The line in parity `e`, degree `0` and cohomological degree `0`, in no variables. -/
noncomputable def line (n : ℕ) (e : ZMod 2) : CochainComplex (GradedFactorization Empty n 0) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (GradedFactorization.zeroDifferential Empty n Unit (fun _ => e) fun _ => 0)

/-- Example. The even line is moved to the odd line. -/
theorem nonempty_parityShift_line (n : ℕ) :
    Nonempty ((parityShift Empty n 0).obj (classOfComplex (line n 0)) ≅
      classOfComplex (line n 1)) := by
  have hp : ((fun _ : Unit => (0 : ZMod 2)) · + 1) = fun _ => (1 : ZMod 2) := by
    funext _; exact zero_add _
  let M := GradedFactorization.zeroDifferential Empty n Unit (fun _ => (0 : ZMod 2)) fun _ => 0
  let N := GradedFactorization.zeroDifferential Empty n Unit (fun _ => (1 : ZMod 2)) fun _ => 0
  let e : M.shift ≅ N :=
    { hom := ⟨LinearMap.id, by
        show IsGradedMap M.basis (fun g => M.parity g + 1) M.deg M.basis N.parity M.deg
          LinearMap.id 0 0
        rw [show (fun g => M.parity g + 1) = N.parity from hp]
        exact IsGradedMap.id, LinearMap.ext fun v =>
          (neg_zero : -(0 : M.carrier) = 0)⟩
      inv := ⟨LinearMap.id, by
        show IsGradedMap M.basis N.parity M.deg M.basis (fun g => M.parity g + 1) M.deg
          LinearMap.id 0 0
        rw [show (fun g => M.parity g + 1) = N.parity from hp]
        exact IsGradedMap.id, LinearMap.ext fun v =>
          (neg_zero : -(0 : M.carrier) = 0).symm⟩
      hom_inv_id := Subtype.ext (LinearMap.id_comp _)
      inv_hom_id := Subtype.ext (LinearMap.id_comp _) }
  exact ⟨(_root_.HomotopyCategory.quotient _ _).mapIso
    (((toHmfAll Empty n 0).mapHomologicalComplex _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
          (MatrixFactorization.shiftFunctor Empty n 0) (ComplexShape.up ℤ) 0).app M ≪≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e))⟩

/-- Value. The shifted even line has in cohomological degree `0` one basis element, of odd parity
and of degree `0`, and the basis of every other term is empty. -/
theorem parityShift_line_gen (n : ℕ) :
    let M := fun i => (((parityShift Empty n 0).obj (classOfComplex (line n 0))).as.X i).as
    (Nonempty (M 0).Gen ∧ ∀ g, (M 0).parity g = 1 ∧ (M 0).deg g = 0) ∧
      ∀ i ≠ 0, IsEmpty (M i).Gen := by
  refine ⟨⟨⟨()⟩, fun g => ⟨rfl, rfl⟩⟩, fun i hi => ⟨fun g => ?_⟩⟩
  let M := GradedFactorization.zeroDifferential Empty n Unit (fun _ => (0 : ZMod 2)) fun _ => 0
  have h : 𝟙 ((line n 0).X i) = 0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi).eq_of_src _ _
  exact ((line n 0).X i).basis.ne_zero g (LinearMap.congr_fun (congrArg Subtype.val h) _)

/-- Non-example. The lines of opposite parities are not isomorphic, so `⟨1⟩` is not the identity:
every map between them is zero and the identity of a line is not null-homotopic. -/
theorem not_nonempty_line_iso (n : ℕ) :
    ¬ Nonempty (classOfComplex (line n 0) ≅ classOfComplex (line n 1)) := by
  rintro ⟨e⟩
  let M := GradedFactorization.zeroDifferential Empty n Unit (fun _ => (0 : ZMod 2)) fun _ => 0
  let N := GradedFactorization.zeroDifferential Empty n Unit (fun _ => (1 : ZMod 2)) fun _ => 0
  have hMN : ∀ f : M ⟶ N, f = 0 := fun f => by
    refine Subtype.ext (M.basis.ext fun g => ?_)
    apply N.basis.repr.injective
    ext h
    simpa using congrArg (MvPolynomial.coeff _) ((f.2.1 g h).1 (by decide : (1 : ZMod 2) ≠ 0 + 0))
  have hz : ∀ (φ : (toHmfAll Empty n 0).obj M ⟶ (toHmfAll Empty n 0).obj N), φ = 0 := fun φ => by
    obtain ⟨f, rfl⟩ := (toHmfAll Empty n 0).map_surjective φ
    rw [hMN f, Functor.map_zero]
  obtain ⟨F, hF⟩ := (_root_.HomotopyCategory.quotient _ _).map_surjective e.hom
  have hF0 : F = 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi
      have a := (toHmfAll Empty n 0).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)
      have b := (toHmfAll Empty n 0).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N)
      exact ((Iso.inv_hom_id_assoc a.symm _).symm.trans (congrArg (a.hom ≫ ·)
        ((cancel_mono b.hom).1 (((Category.assoc _ _ _).trans (hz (a.inv ≫ F.f 0 ≫ b.hom))).trans
          Limits.zero_comp.symm)))).trans Limits.comp_zero
    · exact (Functor.map_isZero (toHmfAll Empty n 0)
        (HomologicalComplex.isZero_single_obj_X _ 0 M i hi)).eq_of_src _ _
  have hid : 𝟙 (classOfComplex (line n 0)) = 0 := by
    rw [← e.hom_inv_id, ← hF, hF0, Functor.map_zero]
    exact Limits.zero_comp
  obtain ⟨H⟩ : Nonempty (Homotopy (𝟙 (((toHmfAll Empty n 0).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (line n 0))) 0) :=
    ⟨_root_.HomotopyCategory.homotopyOfEq _ _ (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]; exact hid)⟩
  have hd : ∀ i j, (((toHmfAll Empty n 0).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (line n 0)).d i j = 0 := fun i j =>
    (congrArg (toHmfAll Empty n 0).map
      (HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) 0 M i j)).trans
      (Functor.map_zero _ _ _)
  have h0 := H.comm 0
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, HomologicalComplex.zero_f, add_zero] at h0
  rw [hd, hd, Limits.zero_comp, Limits.comp_zero, add_zero] at h0
  have hM : 𝟙 ((toHmfAll Empty n 0).obj M) = 0 := by
    have a := (toHmfAll Empty n 0).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)
    calc 𝟙 _ = a.inv ≫ a.hom := a.inv_hom_id.symm
      _ = a.inv ≫ 𝟙 _ ≫ a.hom := by rw [Category.id_comp]
      _ = a.inv ≫ 0 ≫ a.hom := congrArg (fun t => a.inv ≫ t ≫ a.hom) h0
      _ = 0 := by simp
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zero] at hM
  obtain ⟨h, -, hh⟩ := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 hM
  have h1 : (LinearMap.id : M.carrier →ₗ[MvPolynomial Empty ℚ] M.carrier) = 0 := by
    have e : M.d = 0 := rfl
    rw [e, LinearMap.comp_zero, LinearMap.zero_comp, add_zero] at hh
    simpa using hh
  exact M.basis.ne_zero () (LinearMap.congr_fun h1 (M.basis ()))

end StandardForms.KhovanovRozansky.Sanity
