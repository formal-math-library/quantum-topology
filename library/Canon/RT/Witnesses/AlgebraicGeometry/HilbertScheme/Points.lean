import Canon.AlgebraicGeometry.HilbertScheme.Points
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.Rat
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.GroupTheory.Perm.Sign

open CategoryTheory Limits

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.HilbertScheme.Points

open CategoryTheory.Triangulated

/-- Additive functors between `ℚ`-linear categories are `ℚ`-linear. -/
lemma map_qsmul {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
    [Linear ℚ 𝒞] [Linear ℚ 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive] {X Y : 𝒞} (a : ℚ) (f : X ⟶ Y) :
    F.map (a • f) = a • F.map f :=
  map_rat_smul F.mapAddHom a f

section Generic

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [Linear ℚ 𝒞] {X : 𝒞}

/-- An idempotent `e` of `X` such that `1, e` is a `ℚ`-basis of `End X`. -/
structure IsBasisIdempotent (e : End X) : Prop where
  idem : e * e = e
  span : ∀ f : End X, ∃ a b : ℚ, f = a • 1 + b • e
  indep : ∀ a b : ℚ, a • (1 : End X) + b • e = 0 → a = 0 ∧ b = 0

variable {e : End X}

/-- `±1 ↦ (1 - e) ± e`. -/
def signAction (he : e * e = e) : ℤˣ →* End X where
  toFun u := (1 - e) + ((u : ℤ) : ℚ) • e
  map_one' := by simp
  map_mul' u v := by
    have h2 : (1 - e + -e) * (1 - e + -e) = 1 := by
      calc (1 - e + -e) * (1 - e + -e) = 1 - 4 • e + 4 • (e * e) := by noncomm_ring
        _ = 1 := by rw [he]; abel
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, mul_neg, neg_neg, Units.val_one, Units.val_neg, Int.cast_one,
        Int.cast_neg, one_smul, neg_smul, sub_add_cancel, one_mul, h2]

/-- The transposition of `S₂ = Perm (Fin 2)`, the simple reflection of the Weyl group of `SL₂`. -/
abbrev s₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Every permutation of `Fin 2` is `1` or the transposition `s₂`. -/
lemma perm_two_cases (w : Equiv.Perm (Fin 2)) : w = 1 ∨ w = s₂ := by
  revert w; decide

/-- Every element of `ℚ[S₂]` is `a · 1 + b · s₂`. -/
lemma monoidAlgebra_eq (x : MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) :
    x = MonoidAlgebra.single 1 (x.coeff 1) + MonoidAlgebra.single s₂ (x.coeff s₂) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ s₂ := by decide
  ext w
  rcases perm_two_cases w with rfl | rfl <;>
    simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hs, hs.symm]

/-- `S₂` acts through the sign: `1 ↦ 1`, `s ↦ 1 - 2e`. -/
def s₂Action (he : e * e = e) : Equiv.Perm (Fin 2) →* End X :=
  (signAction he).comp Equiv.Perm.sign

/-- The extension of the `S₂`-action sends `a · 1 + b · s₂` to `(a + b) • 1 - 2b • e`. -/
lemma lift_s₂Action_single (he : e * e = e) (a b : ℚ) :
    MonoidAlgebra.lift ℚ (End X) _ (s₂Action he)
      (MonoidAlgebra.single 1 a + MonoidAlgebra.single s₂ b) = (a + b) • 1 + (-2 * b) • e := by
  have hs : Equiv.Perm.sign s₂ = -1 := Equiv.Perm.sign_swap (by decide)
  simp only [map_add, MonoidAlgebra.lift_single, map_one, s₂Action, MonoidHom.comp_apply, hs]
  simp only [signAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one]
  module

/-- If `1, e` is a basis of `End X`, the `S₂`-action `s ↦ 1 - 2e` extends to an algebra
isomorphism `ℚ[S₂] ≅ End X`. -/
theorem lift_s₂Action_bijective (h : IsBasisIdempotent e) :
    Function.Bijective (MonoidAlgebra.lift ℚ (End X) _ (s₂Action h.idem)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [monoidAlgebra_eq x, lift_s₂Action_single] at hx
    obtain ⟨h1, h2⟩ := h.indep _ _ hx
    have hb : x.coeff s₂ = 0 := by linarith
    have ha : x.coeff 1 = 0 := by linarith
    rw [monoidAlgebra_eq x, ha, hb]
    simp
  · intro f
    obtain ⟨a, b, rfl⟩ := h.span f
    refine ⟨MonoidAlgebra.single 1 (a + b / 2) + MonoidAlgebra.single s₂ (-(b / 2)), ?_⟩
    rw [lift_s₂Action_single]
    congr 2 <;> ring

end Generic

/-- `1, e` stays a basis after a fully faithful additive functor. -/
lemma IsBasisIdempotent.map {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞]
    [Preadditive 𝒟] [Linear ℚ 𝒞] [Linear ℚ 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.Full] [F.Faithful]
    {X : 𝒞} {e : End X} (h : IsBasisIdempotent e) :
    IsBasisIdempotent (X := F.obj X) (F.map e) where
  idem := by
    change F.map e ≫ F.map e = F.map e
    rw [← F.map_comp]
    exact congrArg F.map h.idem
  span f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨a, b, rfl⟩ := h.span g
    exact ⟨a, b, by
      change F.map (a • 𝟙 X + b • (@id (X ⟶ X) e)) =
        (a • 𝟙 (F.obj X) + b • F.map e : F.obj X ⟶ F.obj X)
      rw [F.map_add, map_qsmul, map_qsmul, F.map_id]
      rfl⟩
  indep a b hab := by
    refine h.indep a b (F.map_injective ?_)
    change F.map (a • 𝟙 X + b • (@id (X ⟶ X) e)) = F.map 0
    rw [F.map_add, map_qsmul, map_qsmul, F.map_id, F.map_zero]
    exact hab

/-- The homotopy category `K(Vect_ℚ)` of `ℤ`-indexed complexes of `ℚ`-vector spaces. -/
abbrev KQ := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

/-- The one-point formalism: the single space `pt`, `D(pt) = K(Vect_ℚ)`, all four functors
the identity. -/
def pointFormalism : FourFunctorFormalism (Discrete PUnit.{1}) (fun _ => KQ) where
  pushforward _ := 𝟭 KQ
  pushforwardProper _ := 𝟭 KQ
  pullback _ := 𝟭 KQ
  pullbackShriek _ := 𝟭 KQ
  adjPullback _ := Adjunction.id
  adjShriek _ := Adjunction.id
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := (Functor.leftUnitor _).symm
  forgetSupports _ := 𝟙 _

/-- `ℚ` placed in degree `n`, as an object of `K(Vect_ℚ)`. -/
abbrev sing (n : ℤ) : KQ :=
  (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj (ModuleCat.of ℚ ℚ))

/-- There are no non-zero maps `ℚ[-m] ⟶ ℚ[-n]` in `K(Vect_ℚ)` for `m ≠ n`. -/
lemma sing_hom_eq_zero {m n : ℤ} (h : m ≠ n) (f : sing m ⟶ sing n) : f = 0 := by
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have : g = 0 := HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _)
  rw [this, Functor.map_zero]

/-- Every endomorphism of `ℚ` placed in degree `n` is a scalar. -/
lemma sing_end (n : ℤ) (f : sing n ⟶ sing n) : ∃ a : ℚ, f = a • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  obtain ⟨u, rfl⟩ :=
    (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).map_surjective g
  refine ⟨u.hom 1, ?_⟩
  have hu : u = u.hom 1 • 𝟙 _ := ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
  conv_lhs => rw [hu]
  rw [map_qsmul, map_qsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- `ℚ` placed in degree `n` is not a zero object of `K(Vect_ℚ)`. -/
lemma sing_id_ne_zero (n : ℤ) : 𝟙 (sing n) ≠ 0 := by
  intro h
  have hz : IsZero (sing n) := (IsZero.iff_id_eq_zero _).mpr h
  have i : (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj
      (sing n) ≅ ModuleCat.of ℚ ℚ :=
    (HomotopyCategory.homologyFunctorFactors _ _ n).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ _ _
  have hz' : IsZero (ModuleCat.of ℚ ℚ) :=
    ((HomotopyCategory.homologyFunctor _ _ n).map_isZero hz).of_iso i.symm
  have := ModuleCat.subsingleton_of_isZero hz'
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- `H^*(ℙ¹; ℚ) = ℚ ⊕ ℚ[-2]` in `K(Vect_ℚ)`: the cohomology of the Springer fibre `ℙ¹` of `SL₂`
over `0`. -/
abbrev cohP1 : KQ := sing 0 ⊞ sing 2

/-- The projector of `H^*(ℙ¹)` onto `H²(ℙ¹)`. -/
abbrev e₂ : End cohP1 := biprod.snd ≫ biprod.inr

/-- The projector onto `H²(ℙ¹)` and `1` form a basis of `End(H^*(ℙ¹))`. -/
lemma isBasisIdempotent_e₂ : IsBasisIdempotent e₂ where
  idem := by simp [End.mul_def]
  span f := by
    obtain ⟨a, ha⟩ := sing_end 0 (biprod.inl ≫ f ≫ biprod.fst)
    obtain ⟨c, hc⟩ := sing_end 2 (biprod.inr ≫ f ≫ biprod.snd)
    have h1 := sing_hom_eq_zero (by decide) (biprod.inl ≫ f ≫ biprod.snd)
    have h2 := sing_hom_eq_zero (by decide) (biprod.inr ≫ f ≫ biprod.fst)
    refine ⟨a, c - a, ?_⟩
    change f = (a • 𝟙 cohP1 + (c - a) • (@id (cohP1 ⟶ cohP1) e₂) : cohP1 ⟶ cohP1)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [sub_smul, ha, hc, h1, h2]
  indep a b hab := by
    change (a • 𝟙 cohP1 + b • (@id (cohP1 ⟶ cohP1) e₂) : cohP1 ⟶ cohP1) = 0 at hab
    have h1 := congrArg (fun g => biprod.inl ≫ g ≫ biprod.fst) hab
    have h2 := congrArg (fun g => biprod.inr ≫ g ≫ biprod.snd) hab
    simp at h1 h2
    have ha : a = 0 := h1.resolve_right (sing_id_ne_zero 0)
    subst ha
    simp only [zero_smul, zero_add] at h2
    exact ⟨rfl, (smul_eq_zero.mp h2).resolve_right (sing_id_ne_zero 2)⟩

/-- The point `pt`, the only space of the one-point formalism. -/
abbrev pt : Discrete PUnit.{1} := ⟨PUnit.unit⟩

/-- `1, e₂[2]` is a basis of `End(H^*(ℙ¹)[2])`. -/
lemma isBasisIdempotent_shift_e₂ :
    IsBasisIdempotent (X := pointFormalism.springerSheaf cohP1 (𝟙 pt) 2)
      ((shiftFunctor KQ (2 : ℤ)).map e₂) :=
  isBasisIdempotent_e₂.map (shiftFunctor KQ (2 : ℤ))

/-- `Λ = H^*(ℙ¹; ℚ) = ℚ ⊕ ℚ[-2]` is chosen
(it is not the constant coefficient `ℚ`), `d = 2`, `W = S₂`, the reflection acting by `1` on
`H⁰` and by `-1` on `H²`; `ℚ[S₂] → End(Λ[2]) = ℚ × ℚ` is bijective. -/
def springerSL2AtOrigin :
    pointFormalism.SpringerCorrespondence cohP1 (𝟙 pt) 2 (Equiv.Perm (Fin 2)) where
  action := s₂Action isBasisIdempotent_shift_e₂.idem
  bijective_lift := lift_s₂Action_bijective isBasisIdempotent_shift_e₂

section PointHilbert

open _root_.AlgebraicGeometry

universe u

/-- The fold map `B ⨿ B ⟶ B`. -/
abbrev codiag (B : Scheme.{u}) : B ⨿ B ⟶ B := coprod.desc (𝟙 B) (𝟙 B)

lemma isClosedImmersion_inr (B : Scheme.{u}) : IsClosedImmersion (coprod.inr : B ⟶ B ⨿ B) := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [← (isCompl_range_inl_inr B B).compl_eq]
  exact (coprod.inl : B ⟶ B ⨿ B).isOpenEmbedding.isOpen_range.isClosed_compl

lemma bijective_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : Function.Bijective f :=
  ⟨f.isOpenEmbedding.injective, f.surjective⟩

lemma range_comp_of_isIso {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z) :
    Set.range (e ≫ f) = Set.range f := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (bijective_of_isIso e).2.range_eq,
    Set.image_univ]

lemma range_mk_arrow {Y Z : Scheme.{u}} (h : Y ⟶ Z) [Mono h] :
    Set.range (Subobject.mk h).arrow = Set.range h := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, range_comp_of_isIso]

/-- Two open immersions with the same range are the same subobject. -/
lemma mk_eq_mk_of_range {A C P : Scheme.{u}} (a : A ⟶ P) (b : C ⟶ P) [IsOpenImmersion a]
    [IsOpenImmersion b] (h : Set.range a = Set.range b) : Subobject.mk a = Subobject.mk b :=
  Subobject.mk_eq_mk_of_comm a b (IsOpenImmersion.isoOfRangeEq a b h)
    (IsOpenImmersion.isoOfRangeEq_hom_fac a b h)

lemma range_of_fac_isIso {A P S : Scheme.{u}} (a : A ⟶ P) (π : P ⟶ S) [IsIso π] :
    Set.range a = π ⁻¹' Set.range (a ≫ π) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (bijective_of_isIso π).1 hx⟩

variable {X B : Scheme.{u}} (p : X ⟶ B) [IsIso p]

/-- The universal family of the Hilbert scheme of points of `X ≅ B`: the second summand
`B ↪ (B ⨿ B) ×_B X`. -/
def pointFamilyι : B ⟶ pullback (codiag B) p :=
  pullback.lift coprod.inr (inv p) (by rw [IsIso.inv_hom_id]; exact coprod.inr_desc _ _)

@[reassoc (attr := simp)]
lemma pointFamilyι_fst : pointFamilyι p ≫ pullback.fst _ _ = coprod.inr :=
  pullback.lift_fst _ _ _

instance : Mono (pointFamilyι p) := mono_of_mono_fac (pointFamilyι_fst p)

lemma pointFamilyι_eq : pointFamilyι p = coprod.inr ≫ inv (pullback.fst (codiag B) p) := by
  rw [IsIso.eq_comp_inv, pointFamilyι_fst]

instance : IsOpenImmersion (pointFamilyι p) := by
  rw [pointFamilyι_eq]; infer_instance

lemma mk_arrow_fst : (Subobject.mk (pointFamilyι p)).arrow ≫ pullback.fst (codiag B) p =
    (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr := by
  simp [← Subobject.underlyingIso_hom_comp_eq_mk]

lemma inr_codiag (B : Scheme.{u}) : (coprod.inr : B ⟶ B ⨿ B) ≫ codiag B = 𝟙 B :=
  coprod.inr_desc _ _

lemma inl_codiag (B : Scheme.{u}) : (coprod.inl : B ⟶ B ⨿ B) ≫ codiag B = 𝟙 B :=
  coprod.inl_desc _ _

lemma eq_of_range_inl {T : Scheme.{u}} (v : T ⟶ B ⨿ B)
    (hv : Set.range v ⊆ Set.range (coprod.inl : B ⟶ B ⨿ B)) :
    v = (v ≫ codiag B) ≫ coprod.inl := by
  have h := IsOpenImmersion.lift_fac coprod.inl v hv
  calc v = IsOpenImmersion.lift coprod.inl v hv ≫ coprod.inl := h.symm
    _ = ((IsOpenImmersion.lift coprod.inl v hv ≫ coprod.inl) ≫ codiag B) ≫ coprod.inl := by
      rw [Category.assoc (IsOpenImmersion.lift _ _ _), inl_codiag, Category.comp_id]
    _ = (v ≫ codiag B) ≫ coprod.inl := by rw [h]

lemma eq_of_range_inr {T : Scheme.{u}} (v : T ⟶ B ⨿ B)
    (hv : Set.range v ⊆ Set.range (coprod.inr : B ⟶ B ⨿ B)) :
    v = (v ≫ codiag B) ≫ coprod.inr := by
  have h := IsOpenImmersion.lift_fac coprod.inr v hv
  calc v = IsOpenImmersion.lift coprod.inr v hv ≫ coprod.inr := h.symm
    _ = ((IsOpenImmersion.lift coprod.inr v hv ≫ coprod.inr) ≫ codiag B) ≫ coprod.inr := by
      rw [Category.assoc (IsOpenImmersion.lift _ _ _), inr_codiag, Category.comp_id]
    _ = (v ≫ codiag B) ≫ coprod.inr := by rw [h]

/-- The range of the pulled-back universal family along `f × 𝟙`: the preimage of the
second summand. -/
lemma range_pullback_family {S : Scheme.{u}} (s : S ⟶ B) (f : S ⟶ B ⨿ B) (h₁ h₂) :
    Set.range ((Subobject.pullback (pullback.map s p (codiag B) p f (𝟙 X) (𝟙 B) h₁ h₂)).obj
      (Subobject.mk (pointFamilyι p))).arrow =
      pullback.fst s p ⁻¹' (f ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B)) := by
  rw [Subobject.pullback_obj, range_mk_arrow, Scheme.Pullback.range_snd, range_mk_arrow,
    range_of_fac_isIso (pointFamilyι p) (pullback.fst (codiag B) p), pointFamilyι_fst]
  ext x
  simp only [Set.mem_preimage]
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]

lemma isFiniteSubschemeFamily_point :
    IsFiniteSubschemeFamily p (codiag B) (Subobject.mk (pointFamilyι p)) := by
  have : IsClosedImmersion (coprod.inr : B ⟶ B ⨿ B) := isClosedImmersion_inr B
  have ha : (Subobject.mk (pointFamilyι p)).arrow =
      (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr ≫
        inv (pullback.fst (codiag B) p) := by
    rw [← pointFamilyι_eq, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [IsFiniteSubschemeFamily, mk_arrow_fst, ha]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The classifying map `S ⟶ B ⨿ B` of a family of finite subschemes `Z ↪ S ×_B X ≅ S`:
`Z` is open and closed in `S`, mapped to the second summand, its complement to the first. -/
lemma existsUnique_point (S : Scheme.{u}) [IsAffine S] (s : S ⟶ B)
    (Z : Subobject (pullback s p)) (hZ : IsFiniteSubschemeFamily p s Z) :
    ∃! f : {f : S ⟶ B ⨿ B // f ≫ codiag B = s},
      (Subobject.pullback (pullback.map s p (codiag B) p f.1 (𝟙 X) (𝟙 B)
        (by simp only [Category.comp_id, f.2])
        (by simp only [Category.comp_id, Category.id_comp]))).obj
          (Subobject.mk (pointFamilyι p)) = Z := by
  obtain ⟨hci, -, hfl, hfp⟩ := hZ
  set g := Z.arrow ≫ pullback.fst s p with hg
  have : Mono g := mono_comp _ _
  have : IsOpenImmersion g := .of_flat_of_mono g
  have : IsClosedImmersion g := inferInstance
  have : IsOpenImmersion Z.arrow := by
    have : Z.arrow = g ≫ inv (pullback.fst s p) := by simp [hg]
    rw [this]; infer_instance
  let V : S.Opens := ⟨(Set.range g)ᶜ, g.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hVg : ∀ x, x ∈ V ↔ x ∉ Set.range g := fun x => Iff.rfl
  have hcompl : IsCompl V.ι.opensRange g.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h h' => (hVg x).mp h h'
    · rw [codisjoint_iff]
      ext x
      simp only [TopologicalSpace.Opens.coe_sup, Set.mem_union, SetLike.mem_coe,
        Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      by_cases h : x ∈ Set.range g
      · exact Or.inr h
      · exact Or.inl ((hVg x).mpr h)
  let hc := (nonempty_isColimit_binaryCofanMk_of_isCompl V.ι g hcompl).some
  let f : S ⟶ B ⨿ B := hc.desc (BinaryCofan.mk (V.ι ≫ s ≫ coprod.inl) (g ≫ s ≫ coprod.inr))
  have hfV : V.ι ≫ f = V.ι ≫ s ≫ coprod.inl := hc.fac _ ⟨WalkingPair.left⟩
  have hfg : g ≫ f = g ≫ s ≫ coprod.inr := hc.fac _ ⟨WalkingPair.right⟩
  have hfs : f ≫ codiag B = s := by
    refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · change V.ι ≫ f ≫ codiag B = V.ι ≫ s
      rw [← Category.assoc, hfV]
      simp [inl_codiag]
    · change g ≫ f ≫ codiag B = g ≫ s
      rw [← Category.assoc, hfg]
      simp [inr_codiag]
  have hrange : f ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) = Set.range g := by
    ext x
    simp only [Set.mem_preimage]
    by_cases hx : x ∈ Set.range g
    · obtain ⟨z, rfl⟩ := hx
      refine iff_of_true ⟨s (g z), ?_⟩ ⟨z, rfl⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfg]
    · refine iff_of_false ?_ hx
      rintro ⟨b, hb⟩
      have hxV : x ∈ V := (hVg x).mpr hx
      have : f x = (coprod.inl : B ⟶ B ⨿ B) (s x) := by
        calc f x = (V.ι ≫ f) ⟨x, hxV⟩ := rfl
          _ = (V.ι ≫ s ≫ coprod.inl) ⟨x, hxV⟩ := by rw [hfV]
          _ = (coprod.inl : B ⟶ B ⨿ B) (s x) := rfl
      exact inl_ne_inr B B _ _ (this.symm.trans hb.symm)
  have hZrange : Set.range Z.arrow = pullback.fst s p ⁻¹' Set.range g :=
    range_of_fac_isIso Z.arrow _
  have : IsOpenImmersion (Subobject.mk (pointFamilyι p)).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]; infer_instance
  have key : ∀ (f' : S ⟶ B ⨿ B) (h₁ h₂), (Subobject.pullback (pullback.map s p (codiag B) p f'
      (𝟙 X) (𝟙 B) h₁ h₂)).obj (Subobject.mk (pointFamilyι p)) = Z ↔
        f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) = Set.range g := by
    intro f' h₁ h₂
    have e := range_pullback_family p s f' h₁ h₂
    constructor
    · intro h
      rw [h, hZrange] at e
      exact (Set.preimage_injective.mpr (bijective_of_isIso (pullback.fst s p)).2 e).symm
    · intro h
      rw [Subobject.pullback_obj, range_mk_arrow] at e
      rw [← Subobject.mk_arrow Z, Subobject.pullback_obj]
      apply mk_eq_mk_of_range
      rw [e, hZrange, h]
  refine ⟨⟨f, hfs⟩, (key f _ _).mpr hrange, ?_⟩
  rintro ⟨f', hf'⟩ hpull
  have hr' := (key f' _ _).mp hpull
  apply Subtype.ext
  refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
  · change V.ι ≫ f' = V.ι ≫ f
    rw [hfV, eq_of_range_inl (V.ι ≫ f') ?_, Category.assoc, Category.assoc, reassoc_of% hf']
    rintro _ ⟨y, rfl⟩
    have hy : V.ι y ∉ Set.range g := y.2
    have hn : f' (V.ι y) ∉ Set.range (coprod.inr : B ⟶ B ⨿ B) := fun h =>
      hy (hr' ▸ (show V.ι y ∈ f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) from h))
    rw [← (isCompl_range_inl_inr B B).compl_eq, Set.mem_compl_iff, not_not] at hn
    rw [Scheme.Hom.comp_apply]
    exact hn
  · change g ≫ f' = g ≫ f
    rw [hfg, eq_of_range_inr (g ≫ f') ?_, Category.assoc, Category.assoc, reassoc_of% hf']
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have : g z ∈ f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) := hr' ▸ ⟨z, rfl⟩
    exact this

/-- The Hilbert scheme of points of a scheme `X ≅ B` over `B` (the Hilbert scheme of a point):
`Σ = B ⨿ B`, the first summand classifying the empty subscheme, the second the whole of `X`. -/
def pointHilb : HilbertSchemeOfPoints p where
  carrier := B ⨿ B
  toBase := codiag B
  family := Subobject.mk (pointFamilyι p)
  isFiniteSubschemeFamily_family := isFiniteSubschemeFamily_point p
  existsUnique_classifying := existsUnique_point p

/-- `Γ(Y)` is one-dimensional over a residue field `K = κ(z)` when `Y ≅ Spec K`. -/
lemma finrank_appTop_of_isIso {Z : Scheme.{u}} (z : Z) {Y : Scheme.{u}}
    (φ : Y ⟶ Spec (Z.residueField z)) [IsIso φ] :
    letI := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
    Module.finrank (Z.residueField z) Γ(Y, ⊤) = 1 := by
  let := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
  have : IsIso φ.appTop := inferInstanceAs (IsIso (φ.app ⊤))
  have hb : Function.Bijective (algebraMap (Z.residueField z) Γ(Y, ⊤)) :=
    (ConcreteCategory.bijective_of_isIso φ.appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (Z.residueField z)).inv)
  rw [← (AlgEquiv.ofBijective (Algebra.ofId (Z.residueField z) Γ(Y, ⊤))
    hb).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- `Γ(∅) = 0` has dimension `0` over a residue field. -/
lemma finrank_appTop_of_isEmpty {Z : Scheme.{u}} (z : Z) {Y : Scheme.{u}} [IsEmpty Y]
    (φ : Y ⟶ Spec (Z.residueField z)) :
    letI := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
    Module.finrank (Z.residueField z) Γ(Y, ⊤) = 0 := by
  let := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
  exact Module.finrank_zero_of_subsingleton

/-- The map `𝒟 → Σ` of the universal family of `pointHilb p`: the second summand. -/
lemma pointHilb_family_fst : (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p =
    (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr :=
  mk_arrow_fst p

lemma fiberLength_pointHilb_inr (b : B) :
    (pointHilb p).fiberLength ((coprod.inr : B ⟶ B ⨿ B) b) = 1 := by
  set q := (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p with hq
  have : IsOpenImmersion q := by
    rw [hq, pointHilb_family_fst]
    exact (inferInstance : IsOpenImmersion
      ((Subobject.underlyingIso (pointFamilyι p)).hom ≫ (coprod.inr : B ⟶ B ⨿ B)))
  have hr : Set.range q = Set.range (coprod.inr : B ⟶ B ⨿ B) := by
    rw [hq, pointHilb_family_fst]
    exact range_comp_of_isIso (Subobject.underlyingIso (pointFamilyι p)).hom
      (coprod.inr : B ⟶ B ⨿ B)
  obtain ⟨x, hx⟩ : (coprod.inr : B ⟶ B ⨿ B) b ∈ Set.range q := hr ▸ ⟨b, rfl⟩
  have : IsIso (q.fiberToSpecResidueField (q x)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstanceAs (IsOpenImmersion (pullback.snd _ _)),
      ⟨fun z => ⟨q.asFiber x, Subsingleton.elim _ _⟩⟩⟩
  rw [← hx]
  exact finrank_appTop_of_isIso _ (q.fiberToSpecResidueField (q x))

lemma fiberLength_pointHilb_of_not_mem (y : (pointHilb p).carrier)
    (hy : ∀ b, (coprod.inr : B ⟶ B ⨿ B) b ≠ y) : (pointHilb p).fiberLength y = 0 := by
  set q := (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p with hq
  have hr : Set.range q = Set.range (coprod.inr : B ⟶ B ⨿ B) := by
    rw [hq, pointHilb_family_fst]
    exact range_comp_of_isIso (Subobject.underlyingIso (pointFamilyι p)).hom
      (coprod.inr : B ⟶ B ⨿ B)
  have : IsEmpty (q.fiber y) := ⟨fun z => by
    obtain ⟨b, hb⟩ : y ∈ Set.range (coprod.inr : B ⟶ B ⨿ B) := hr ▸ ⟨q.fiberι y z, by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
      simp⟩
    exact hy b hb⟩
  exact finrank_appTop_of_isEmpty _ (q.fiberToSpecResidueField y)

/-- The length-one piece of the Hilbert scheme of points of `X ≅ B`: the second summand
`B ↪ B ⨿ B`, classifying the whole of `X`. -/
def pointPiece : (pointHilb p).LengthPiece 1 where
  carrier := B
  ι := coprod.inr
  isOpenImmersion := inferInstanceAs (IsOpenImmersion (coprod.inr : B ⟶ B ⨿ B))
  isClosedImmersion := isClosedImmersion_inr B
  range_eq := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact fiberLength_pointHilb_inr p b
    · intro h
      by_contra hy
      rw [Set.mem_ofPred_eq, fiberLength_pointHilb_of_not_mem p y
        (fun b hb => hy ⟨b, hb⟩)] at h
      exact zero_ne_one h

open scoped _root_.AlgebraicGeometry

/-- The Hilbert scheme of points of `𝔸⁰_ℚ = Spec ℚ` is `Spec ℚ ⨿ Spec ℚ`, with its
length-one piece the second summand; a genuine instance (`σ = Fin 2`, the source's `(ℂ²)^{[n]}`)
needs the existence of the Hilbert scheme of points of `𝔸²`. -/
def hilbertSchemeAffineZero : AffineSpace.HilbertScheme PEmpty.{1} ℚ 1 :=
  ⟨pointHilb _, pointPiece _⟩

/-- The length-one piece of the Hilbert scheme of points of `𝔸⁰_ℚ = Spec ℚ`. -/
def pointLengthPiece :
    (pointHilb (𝔸(PEmpty.{1}; Spec (.of ℚ)) ↘ Spec (.of ℚ))).LengthPiece 1 :=
  pointPiece _

end PointHilbert

end RT.Witnesses.AlgebraicGeometry.HilbertScheme.Points
