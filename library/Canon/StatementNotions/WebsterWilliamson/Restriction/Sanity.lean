import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Atlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenSections
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Restriction
import Canon.StatementNotions.WebsterWilliamson.WeilSystem.Sanity
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.DualNumber

/-!
# Tests of the restriction to an open substack

* The projective space is an open substack of the quotient of the affine space by the multiplicative
  group. The origin of the affine line is not open.
* The functions restrict to the functions, and the constant sheaves to the constant sheaves with the
  same action of the Frobenius automorphism.
* The sections of the restriction are the sections of the sheaf, with the same Frobenius
  isomorphism.
* The restriction is exact. It is left adjoint to the direct image and right adjoint to the
  extension by zero, and both extensions of a sheaf restrict to the sheaf.
* The restriction is an equivalence if the open substack is everything, and zero if it is empty.
* All this holds for `ℓ`-adic systems too. On the quotient of the affine space by the multiplicative
  group, there are `ℓ`-adic systems with support in the origin. They restrict to zero on the
  projective space, and the constant systems do not.
* The inverse image of a complex consists of the restrictions of its members. So its cohomology
  sheaves are the restrictions of those of the complex. It is left adjoint to the derived direct
  image and right adjoint to the extension by zero.
* Both are the inverse image under the inclusion of the open substack, one of the smooth maps.
-/

namespace WebsterWilliamson.Weil.Restriction.Sanity

open CategoryTheory Limits QuotientStack WeilSystem.Sanity Functor
open scoped LinearAlgebra.Projectivization

noncomputable section

section Systems

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D} (G : C ⥤ D)
  (α : G ⋙ Q ≅ P ⋙ G)

/-- An isomorphism of the projective systems that commutes with the Frobenius isomorphisms. -/
def mapSystemIso (V : ObjectProperty.FullSubcategory (fun V : Endofunctor.Algebra
      ((whiskeringRight ℕᵒᵖ C C).obj P) ↦ IsIso V.str))
    (W : ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra
      ((whiskeringRight ℕᵒᵖ D D).obj Q) ↦ IsIso V.str) (e : V.obj.a ⋙ G ≅ W.obj.a)
    (h : ∀ m, Q.map (e.hom.app m) ≫ W.obj.str.app m =
      α.hom.app (V.obj.a.obj m) ≫ G.map (V.obj.str.app m) ≫ e.hom.app m) :
    (mapSystem G α).obj V ≅ W :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk e (NatTrans.ext (funext fun m ↦
    (h m).trans (Category.assoc _ _ _).symm)))

end Systems

section Scaling

variable (k : Type) [Field k] (n : ℕ)

/-- The quotient of the affine space by the multiplicative group, which acts by multiples. -/
def scalingStack : QuotientStack k :=
  .mk { obj A := .of Aˣ, map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom) }
    { obj A := Fin n → A, map f := ↾fun x i ↦ f.hom (x i) }
    (fun A ↦ (inferInstance : MulAction (A : Type)ˣ (Fin n → A)))
    fun f _ _ ↦ funext fun _ ↦ map_mul f.hom _ _

/-- The complement of the origin: the points whose coordinates generate the unit ideal. -/
def scalingComplement : OpenPart (scalingStack k n) :=
  ⟨fun A _ _ ↦
    { carrier := {x : Fin n → A | Ideal.span (Set.range x) = ⊤}
      smul_mem' (u : Aˣ) (x : Fin n → A) h := by
        refine top_unique (h.ge.trans (Ideal.span_le.2 ?_))
        rintro _ ⟨i, rfl⟩
        exact (Ideal.unit_mul_mem_iff_mem _ u.isUnit).1 (Ideal.subset_span ⟨i, rfl⟩) },
    fun A _ _ (x : Fin n → A) ↦ ⟨Ideal.span (Set.range x), fun B _ _ f ↦ by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl⟩⟩

/-- The projective space is an open substack of the quotient of the affine space by the
multiplicative group: the orbits of its points with values in a field are the lines. -/
theorem nonempty_projectivization_equiv (K : Type) [Field K] [Algebra k K] :
    Nonempty (MulAction.orbitRel.Quotient ((openSubstack (scalingComplement k n)).Group K)
      ((openSubstack (scalingComplement k n)).Points K) ≃ ℙ K (Fin n → K)) := by
  have h (x : Fin n → K) : Ideal.span (Set.range x) = ⊤ ↔ x ≠ 0 := by
    have h' : Ideal.span (Set.range x) = ⊥ ↔ x = 0 := by
      rw [Ideal.span_eq_bot, Set.forall_mem_range, funext_iff]
      rfl
    rw [ne_eq, ← h']
    exact ⟨fun h ↦ h ▸ top_ne_bot, (eq_bot_or_eq_top _).resolve_left⟩
  exact ⟨Quotient.congr (.subtypeEquivRight h) fun _ _ ↦
    ⟨fun ⟨g, h⟩ ↦ ⟨g, congrArg Subtype.val h⟩, fun ⟨g, h⟩ ↦ ⟨g, Subtype.ext h⟩⟩⟩

/-- The origin of the affine line is not open. -/
theorem not_exists_openPart : ¬ ∃ U : OpenPart (scalingStack k 1),
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : Fin 1 → A), x ∈ U.1 A ↔ x = 0 := by
  rintro ⟨U, hU⟩
  let I : Ideal (DualNumber k) := Ideal.span {DualNumber.eps}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  let x (_ : Fin 1) : DualNumber k := DualNumber.eps
  have h := (hU _ x).1 (OpenPart.of_quotient ⟨2, hI⟩ ((hU _ _).2 (funext fun _ ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))))
  exact one_ne_zero congr(TrivSqZeroExt.snd ($h 0))

end Scaling

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (U : OpenPart S)

/-- The sections of the restriction are the sections of the sheaf, with the same isomorphism between
the sections on a scheme and those on its conjugate under the Frobenius automorphism. -/
theorem conjMap_restriction (V : WeilSystem S F R) (m : ℕᵒᵖ) (p : LisseEtale (openSubstack U) F) :
    conjMap ((restriction F U R).obj V) m p = conjMap V m ((openInclusion F U).obj p) := by
  ext s
  rfl

/-- The functions on a quotient stack restrict to the functions on the open substack. -/
theorem nonempty_functionSystem_iso : Nonempty
    ((restriction F U k).obj (functionSystem S F) ≅ functionSystem (openSubstack U) F) := by
  refine ⟨mapSystemIso (sheafRestriction F U k) (restrictionConj F U k _) (functionSystem S F)
    (functionSystem (openSubstack U) F) (NatIso.ofComponents fun _ ↦
      (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents fun p ↦
        Iso.refl (ModuleCat.of k p.unop.ring))) fun m ↦ ?_⟩
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ rfl))

variable (R) in
/-- The constant sheaves of modules restrict to the constant sheaves. -/
def constantSheafIso :
    constantSheaf S F R ⋙ sheafRestriction F U R ≅ constantSheaf (openSubstack U) F R :=
  NatIso.ofComponents fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦
      Iso.refl (ModuleCat.of R (LocallyConstant (PrimeSpectrum p.unop.ring) M)))

/-- A constant Weil sheaf restricts to the constant Weil sheaf with the same action of the Frobenius
automorphism. -/
theorem nonempty_constantSystem_iso {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) :
    Nonempty ((restriction F U R).obj (constantSystem S F θ) ≅
      constantSystem (openSubstack U) F θ) := by
  refine ⟨mapSystemIso (sheafRestriction F U R) (restrictionConj F U R _) (constantSystem S F θ)
    (constantSystem (openSubstack U) F θ) (isoWhiskerLeft M (constantSheafIso R U)) fun m ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext ?_))
  refine LinearMap.ext fun (s : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m)) ↦ ?_
  exact LocallyConstant.ext fun _ ↦ rfl

variable (F R) in
/-- The restriction is exact. -/
theorem exact_restriction :
    PreservesFiniteLimits (restriction F U R) ∧ PreservesFiniteColimits (restriction F U R) :=
  ⟨inferInstance, inferInstance⟩

variable (F R) in
/-- The direct image of a sheaf restricts to the sheaf. -/
theorem nonempty_rightAdjoint_comp_iso :
    Nonempty ((restriction F U R).rightAdjoint ⋙ restriction F U R ≅ 𝟭 _) :=
  ⟨asIso (Adjunction.ofIsLeftAdjoint (restriction F U R)).counit⟩

variable (F R) in
/-- The restriction is right adjoint to the extension by zero, and the extension of a sheaf by zero
restricts to the sheaf. -/
theorem nonempty_leftAdjoint_comp_iso :
    Nonempty ((restriction F U R).leftAdjoint ⋙ restriction F U R ≅ 𝟭 _) := by
  let t : Adjunction.Triple _ (restriction F U R) _ :=
    ⟨.ofIsRightAdjoint (restriction F U R), .ofIsLeftAdjoint (restriction F U R)⟩
  have : IsIso t.adj₂.counit := inferInstanceAs
    (IsIso (Adjunction.ofIsLeftAdjoint (restriction F U R)).counit)
  have := t.isIso_unit_iff_isIso_counit.2 this
  exact ⟨(asIso t.adj₁.unit).symm⟩

/-- The restriction is left adjoint to the direct image. For the open substack where a function is
invertible, the sections of a direct image on a scheme are the sections on its open part. -/
theorem nonempty_sections_rightAdjoint_iso (c : SemiInvariant S) (V : WeilSystem S F R)
    (p : LisseEtale S F) (m : ℕ) :
    Nonempty ((sections p m).obj ((restriction F c.openPart R).rightAdjoint.obj
      ((restriction F c.openPart R).obj V)) ≅ (sections (p.away c) m).obj V) :=
  nonempty_sections_directImage_iso c V p m

variable {U}

/-- The restriction is an equivalence, if the open substack is everything. -/
theorem isEquivalence_restriction (hU : ∀ p : LisseEtale S F, p.point ∈ U.1 p.ring) :
    (restriction F U R).IsEquivalence := by
  have : (restriction F U R).ReflectsIsomorphisms := ⟨fun {V W} f hf ↦ by
    refine isIso_of_isIso_app f fun m p ↦ ?_
    let q : LisseEtale (openSubstack U) F := ⟨⟨p.unop.ring, p.unop.structureMap,
      ⟨p.unop.point, hU p.unop⟩⟩, p.unop.finiteType, isSmooth_mk p.unop.isSmooth _⟩
    exact inferInstanceAs (IsIso ((sections q m.unop).map ((restriction F U R).map f)))⟩
  let adj := Adjunction.ofIsLeftAdjoint (restriction F U R)
  have (V : WeilSystem S F R) : IsIso (adj.unit.app V) :=
    have := isIso_of_comp_hom_eq_id _ (adj.left_triangle_components V)
    isIso_of_reflects_iso _ (restriction F U R)
  exact adj.toEquivalence.isEquivalence_functor

/-- All sheaves restrict to zero, if the open substack is empty. -/
theorem isZero_restriction_obj
    (hU : ∀ p : LisseEtale S F, p.point ∈ U.1 p.ring → Subsingleton p.ring) (V : WeilSystem S F R) :
    IsZero ((restriction F U R).obj V) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))))))
  have : Subsingleton p.unop.ring := hU ((openInclusion F U).obj p.unop) p.unop.point.2
  exact (Sheaf.isTerminalOfBotCover (((restriction F U R).obj V).obj.a.obj m) p.unop
    fun P ↦ isEmptyElim P).hom_ext _ _

end

end WebsterWilliamson.Weil.Restriction.Sanity

namespace WebsterWilliamson.Adic.Restriction.Sanity

open CategoryTheory Limits Opposite QuotientStack Weil WeilSystem.Sanity Weil.Restriction.Sanity

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U : OpenPart S}

/-- The sections of the restriction are the sections of the sheaf, with the same isomorphism between
the sections on a scheme and those on its conjugate under the Frobenius automorphism. -/
theorem conjMap_adicRestriction (V : ModuleSystem S F E) (m : ℕᵒᵖ)
    (p : LisseEtale (openSubstack U) F) :
    conjMap ((restriction F E U).obj V).obj m p = conjMap V.obj m ((openInclusion F U).obj p) := by
  ext s
  rfl

/-- Every smooth map of quotient stacks has an inverse image of `ℓ`-adic systems. The restriction is
the one for the inclusion of the open substack. -/
theorem restriction_eq_inverseImage : restriction F E U =
    FurtherNotions.WebsterWilliamson.adicInverseImage F U.isSmooth_inclusion E :=
  rfl

/-- The constant `ℓ`-adic system with the values `M`, on which the Frobenius automorphism acts by
`θ`. -/
def constant (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)} (θ : Aut M)
    (hM : ∀ m : ℕ, ℓ ^ m • 𝟙 (M.obj (op m)) = 0) : ModuleSystem S F E :=
  ⟨constantSystem S F θ, fun m ↦
    have : (constantSheaf S F (IntegerRing E)).Additive := { }
    (constantSheaf S F (IntegerRing E)).nsmul_id_obj_eq_zero (hM m)⟩

variable (U) in
/-- A constant sheaf restricts to the constant sheaf with the same action of the Frobenius
automorphism. -/
theorem nonempty_constant_iso {M : ℕᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)} (θ : Aut M)
    (hM : ∀ m : ℕ, ℓ ^ m • 𝟙 (M.obj (op m)) = 0) :
    Nonempty ((restriction F E U).obj (constant S F θ hM) ≅ constant (openSubstack U) F θ hM) := by
  obtain ⟨e⟩ := Weil.Restriction.Sanity.nonempty_constantSystem_iso (F := F) U θ
  exact ⟨ObjectProperty.isoMk _ e⟩

section Scaling

variable (k) (n : ℕ)

omit [Fintype k] in
/-- The affine space is an atlas of its quotient by the multiplicative group. -/
theorem isAtlas_X : IsAtlas (S := scalingStack k n) (A := MvPolynomial (Fin n) k)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) :=
  .of_existsUnique (fun B _ _ (y : Fin n → B) ↦ ⟨MvPolynomial.aeval y,
    funext fun i ↦ MvPolynomial.aeval_X _ _, fun f hf ↦ MvPolynomial.algHom_ext fun i ↦
      (congrFun hf i).trans (MvPolynomial.aeval_X _ _).symm⟩) fun B _ _ I hI (u : (B ⧸ I)ˣ) ↦ by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ I)
    have : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (hb ▸ u.isUnit)
    exact ⟨this.unit, Units.ext hb⟩

variable {n} in
/-- The coordinates of the affine space, as semi-invariant functions. -/
def coordinate (i : Fin n) : SemiInvariant (scalingStack k n) :=
  ⟨fun A _ _ (x : Fin n → A) ↦ x i, fun _ _ _ _ _ _ _ _ ↦ rfl,
    fun A _ _ (g : Aˣ) (_ : Fin n → A) ↦ associated_unit_mul_left _ _ g.isUnit⟩

variable {k n} {M : ℕᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)} (θ : Aut M)
  (hM : ∀ m : ℕ, ℓ ^ m • 𝟙 (M.obj (op m)) = 0)

theorem exists_ne_zero (h : ¬ IsZero M) : ∃ (m : ℕ) (x : M.obj (op m)), x ≠ 0 := by
  by_contra! h'
  exact h (Functor.isZero _ fun m ↦
    (ModuleCat.isZero_iff_subsingleton).2 (subsingleton_of_forall_eq 0 (h' m.unop)))

/-- On the quotient of the affine space by the multiplicative group, a constant sheaf has a quotient
with support in the origin. It is not zero, but it restricts to zero on the projective space. -/
theorem exists_isZero_restriction_obj (h : ¬ IsZero M) :
    ∃ (V : ModuleSystem (scalingStack k n) F E) (f : constant (scalingStack k n) F θ hM ⟶ V),
      Epi f ∧ ¬ IsZero V ∧ IsZero ((restriction F E (scalingComplement k n)).obj V) := by
  obtain ⟨m, x, hx⟩ := exists_ne_zero h
  let Z := Set.range (coordinate k (n := n))
  let T := toSystem (scalingStack k n) F (IntegerRing E)
  let L := Weil.restriction F (scalingComplement k n) (IntegerRing E)
  let r : locallyConstantSheaf (S := scalingStack k n) F M θ ∅ ⟶ locallyConstantSheaf F M θ Z :=
    (locallyConstantFunctor F M θ).map (homOfLE (Set.empty_subset Z))
  let g : constantSystem _ F θ ⟶ T.obj (locallyConstantSheaf F M θ Z) :=
    (toSystemConstantIso θ).inv ≫ T.map r
  have hg : g ≠ 0 := fun h ↦ by
    have h : r = 0 := T.map_injective (by
      rw [← cancel_epi (toSystemConstantIso θ).inv, Functor.map_zero, comp_zero]
      exact h)
    let p := (isAtlas_X k n).1.chart F m
    let e : p.ring →ₐ[F] F := Algebra.TensorProduct.lift (.id F F)
      (MvPolynomial.aeval fun _ ↦ 0) fun _ _ ↦ .all _ _
    let P : p.locus Z := ⟨⟨RingHom.ker e, RingHom.ker_isPrime _⟩, by
      rintro _ ⟨i, rfl⟩
      exact (Algebra.TensorProduct.lift_tmul ..).trans (by simp)⟩
    exact hx (congrArg (fun f : LocallyConstant (p.locus Z) (M.obj (op m)) ↦ f P)
      congr(($h).hom.app (op p) (LocallyConstant.const (p.locus ∅) x)))
  have hL : IsZero (L.obj (T.obj (locallyConstantSheaf F M θ Z))) := by
    refine ((openSheaves F _ _ ⋙ toSystem _ _ _).map_isZero ?_).of_iso
      ((restrictionIso F _ (scalingComplement k n)).symm.app _)
    refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LocallyConstant.ext fun Q ↦ ?_))))
    refine (Q.1.2.ne_top (top_unique (q.unop.property.ge.trans (Ideal.span_le.2 ?_)))).elim
    rintro _ ⟨i, rfl⟩
    exact Q.2 _ ⟨i, rfl⟩
  let V : ModuleSystem (scalingStack k n) F E := ⟨Abelian.image g, ObjectProperty.prop_of_epi _
    (Abelian.factorThruImage g) (constant (scalingStack k n) F θ hM).property⟩
  let f : constant (scalingStack k n) F θ hM ⟶ V :=
    ObjectProperty.homMk (Abelian.factorThruImage g)
  refine ⟨V, f, (ObjectProperty.ι _).epi_of_epi_map (inferInstanceAs
    (Epi (Abelian.factorThruImage g))), fun h ↦ hg ?_, ?_⟩
  · have h : Abelian.factorThruImage g = 0 := congr(($(h.eq_of_tgt f 0)).hom)
    rw [← Abelian.image.fac g, h, zero_comp]
  · have : IsZero (L.obj (Abelian.image g)) := hL.of_mono (L.map (Abelian.image.ι g))
    exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (this.eq_of_src _ _))

/-- The constant sheaves restrict to sheaves on the projective space that are not zero. -/
theorem not_isZero_restriction_constant [NeZero n] (h : ¬ IsZero M) : ¬ IsZero
    ((restriction F E (scalingComplement k n)).obj (constant (scalingStack k n) F θ hM)) := by
  obtain ⟨m, x, hx⟩ := exists_ne_zero h
  intro h
  let c := coordinate k (0 : Fin n)
  let p := (isAtlas_X k n).1.chart F m
  let e : p.ring →ₐ[F] F := Algebra.TensorProduct.lift (.id F F)
    (MvPolynomial.aeval fun _ ↦ 1) fun _ _ ↦ .all _ _
  have he : IsUnit (e (c.value p.point)) :=
    .of_mul_eq_one 1 ((mul_one _).trans ((Algebra.TensorProduct.lift_tmul ..).trans (by simp)))
  have : Nontrivial (Localization.Away (c.value p.point)) :=
    (IsLocalization.Away.lift (c.value p.point) (g := e.toRingHom) he).domain_nontrivial
  obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum (Localization.Away (c.value p.point))))
  let q : (Charts.openSubstack F (scalingComplement k n)).FullSubcategory := ⟨p.away c, by
    have h := Ideal.subset_span (Set.mem_range_self (f := (p.away c).point) (0 : Fin n))
    exact Ideal.eq_top_of_isUnit_mem _ h (p.openSubstack_away c)⟩
  have h₁ : IsZero ((Charts.restriction F (IntegerRing E) (scalingComplement k n)).obj
      (locallyConstantSheaf F M θ ∅)) := by
    let G := openSheaves F (IntegerRing E) (scalingComplement k n) ⋙ toSystem _ _ _
    have h₂ := (ObjectProperty.ι _).map_isZero h
    have h₃ : IsZero (G.obj _) := h₂.of_iso ((restrictionIso F _ (scalingComplement k n)).app _ ≪≫
      (Weil.restriction F _ _).mapIso (toSystemConstantIso θ))
    exact (IsZero.iff_id_eq_zero _).2 (G.map_injective (h₃.eq_of_src _ _))
  exact hx (congrArg (fun f : LocallyConstant ((p.away c).locus ∅) (M.obj (op m)) ↦
    f ⟨P, fun _ h ↦ h.elim⟩) congr(($(h₁.eq_of_src (𝟙 _) 0)).hom.app (op q)
      (LocallyConstant.const ((p.away c).locus ∅) x)))

end Scaling

variable (F E U) in
/-- The restriction is exact. -/
theorem exact_adicRestriction :
    PreservesFiniteLimits (restriction F E U) ∧ PreservesFiniteColimits (restriction F E U) :=
  ⟨inferInstance, inferInstance⟩

variable (F E U) in
/-- The restriction is left adjoint to the direct image, and the direct image of a sheaf restricts
to the sheaf. -/
theorem nonempty_adicRightAdjoint_comp_iso :
    Nonempty ((restriction F E U).rightAdjoint ⋙ restriction F E U ≅ 𝟭 _) :=
  ⟨asIso (Adjunction.ofIsLeftAdjoint (restriction F E U)).counit⟩

variable (F E U) in
/-- The restriction is right adjoint to the extension by zero, and the extension of a sheaf by zero
restricts to the sheaf. -/
theorem nonempty_adicLeftAdjoint_comp_iso :
    Nonempty ((restriction F E U).leftAdjoint ⋙ restriction F E U ≅ 𝟭 _) := by
  let t : Adjunction.Triple _ (restriction F E U) _ :=
    ⟨.ofIsRightAdjoint (restriction F E U), .ofIsLeftAdjoint (restriction F E U)⟩
  have : IsIso t.adj₂.counit := inferInstanceAs
    (IsIso (Adjunction.ofIsLeftAdjoint (restriction F E U)).counit)
  have := t.isIso_unit_iff_isIso_counit.2 this
  exact ⟨(asIso t.adj₁.unit).symm⟩

variable (E) in
/-- The restriction is an equivalence, if the open substack is everything. -/
theorem isEquivalence_adicRestriction (hU : ∀ p : LisseEtale S F, p.point ∈ U.1 p.ring) :
    (restriction F E U).IsEquivalence := by
  have := Weil.Restriction.Sanity.isEquivalence_restriction (R := IntegerRing E) hU
  let e := FurtherNotions.WebsterWilliamson.restrictionIso F E U
  have : (restriction F E U).Faithful := Functor.Faithful.of_comp_iso e.symm
  have : (restriction F E U).Full := Functor.Full.of_comp_faithful_iso e.symm
  have : (restriction F E U).EssSurj := ⟨fun V ↦ ⟨_,
    ⟨(asIso (Adjunction.ofIsLeftAdjoint (restriction F E U)).counit).app V⟩⟩⟩
  exact { }

/-- All sheaves restrict to zero, if the open substack is empty. -/
theorem isZero_adicRestriction_obj
    (hU : ∀ p : LisseEtale S F, p.point ∈ U.1 p.ring → Subsingleton p.ring)
    (V : ModuleSystem S F E) : IsZero ((restriction F E U).obj V) :=
  (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
    ((Weil.Restriction.Sanity.isZero_restriction_obj hU V.obj).eq_of_src _ _))

end

end WebsterWilliamson.Adic.Restriction.Sanity

namespace Supplements.WebsterWilliamson.Adic.InverseImage.Sanity

open CategoryTheory Limits DerivedCategory Opposite
open _root_.WebsterWilliamson Weil.Restriction.Sanity _root_.WebsterWilliamson.Adic
  _root_.WebsterWilliamson.Adic.Restriction.Sanity

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : QuotientStack.OpenPart S)

/-- The inverse image of a complex consists of the restrictions of its members. -/
theorem nonempty_mapDerivedPlus_iso :
    Nonempty (inverseImage F E U ≅ (restriction F E U).mapDerivedPlus) :=
  ⟨rightDerivedExactIso _⟩

/-- Every smooth map of quotient stacks has an inverse image of complexes. This is the one for the
inclusion of the open substack. -/
theorem nonempty_smoothInverseImage_iso : Nonempty (inverseImage F E U ≅
    (FurtherNotions.WebsterWilliamson.adicInverseImage F U.isSmooth_inclusion E).mapDerivedPlus) :=
  ⟨rightDerivedExactIso _⟩

/-- The cohomology sheaves of the inverse image are the restrictions of those of the complex. -/
theorem nonempty_homology_iso (n : ℤ) :
    Nonempty (inverseImage F E U ⋙ Plus.homologyFunctor _ n ≅
      Plus.homologyFunctor _ n ⋙ restriction F E U) :=
  ⟨Functor.isoWhiskerRight (rightDerivedExactIso _) _ ≪≫
    (restriction F E U).mapDerivedPlusHomologyIso n⟩

/-- The inverse image is left adjoint to the derived direct image. -/
theorem nonempty_directImage_adjunction : Nonempty (inverseImage F E U ⊣ directImage F E U) :=
  ⟨(Adjunction.ofIsLeftAdjoint (restriction F E U)).derivedPlus.ofNatIsoLeft
    (rightDerivedExactIso _).symm⟩

/-- The inverse image is right adjoint to the extension by zero. -/
theorem nonempty_extensionByZero_adjunction :
    Nonempty (extensionByZero F E U ⊣ inverseImage F E U) :=
  ⟨(Adjunction.ofIsRightAdjoint (restriction F E U)).derivedPlus⟩

/-- The inverse image of a sheaf is its restriction. -/
theorem nonempty_single_iso (V : ModuleSystem S F E) :
    Nonempty ((inverseImage F E U).obj ((Plus.singleFunctor _ 0).obj V) ≅
      (Plus.singleFunctor _ 0).obj ((restriction F E U).obj V)) :=
  ⟨(rightDerivedSingleIso (restriction F E U)).app V⟩

variable {F E U} in
theorem isZero_single_iff {V : ModuleSystem S F E} :
    IsZero ((inverseImage F E U).obj ((Plus.singleFunctor _ 0).obj V)) ↔
      IsZero ((restriction F E U).obj V) := by
  obtain ⟨e⟩ := nonempty_single_iso F E U V
  refine e.isZero_iff.trans ⟨fun h ↦ ?_, Functor.map_isZero _⟩
  have h' : IsZero ((singleFunctor _ 0).obj ((restriction F E U).obj V)) := Plus.ι.map_isZero h
  exact (IsZero.iff_id_eq_zero _).2 ((singleFunctor _ 0).map_injective (h'.eq_of_src _ _))

variable {n : ℕ} {M : ℕᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)} (θ : Aut M)
  (hM : ∀ m : ℕ, ℓ ^ m • 𝟙 (M.obj (op m)) = 0)

/-- On the quotient of the affine space by the multiplicative group, a constant sheaf has a quotient
that is not zero, but has the inverse image zero on the projective space. -/
theorem exists_isZero_inverseImage_obj (h : ¬ IsZero M) :
    ∃ (V : ModuleSystem (scalingStack k n) F E) (f : constant (scalingStack k n) F θ hM ⟶ V),
      Epi f ∧ ¬ IsZero V ∧ IsZero ((inverseImage F E (scalingComplement k n)).obj
        ((Plus.singleFunctor _ 0).obj V)) := by
  obtain ⟨V, f, hf, hV, h⟩ := exists_isZero_restriction_obj (k := k) (n := n) (F := F) θ hM h
  exact ⟨V, f, hf, hV, isZero_single_iff.2 h⟩

/-- The inverse images of the constant sheaves on the projective space are not zero. -/
theorem not_isZero_inverseImage_constant [NeZero n] (h : ¬ IsZero M) :
    ¬ IsZero ((inverseImage F E (scalingComplement k n)).obj
      ((Plus.singleFunctor _ 0).obj (constant (scalingStack k n) F θ hM))) :=
  isZero_single_iff.not.2 (not_isZero_restriction_constant θ hM h)

end

end Supplements.WebsterWilliamson.Adic.InverseImage.Sanity
