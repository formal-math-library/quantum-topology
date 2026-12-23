import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedProperties
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AlgebraicPoint
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantStalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RootConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ConstructibleMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PointSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkSystems
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Tests of constructible sheaves, Weil sheaves and equivariant complexes

* A projective system of sheaves is a constructible `ℓ`-adic sheaf if and only if it is compatible
  with inverse images and its restriction to the étale site of every scheme over the quotient stack
  is an `ℓ`-adic sheaf.
* On a variety, the restriction to the étale site is an equivalence between the constructible
  `ℓ`-adic sheaves and the `ℓ`-adic sheaves on this site.
* The constant sheaf with the values of a projective system of modules is a constructible `ℓ`-adic
  sheaf if and only if the modules are finite and each of them is the quotient of the next one by
  the power of `ℓ`. So the products `R/ℓ ^ m × … × R/ℓ` give no constructible sheaf. The constant
  `ℓ`-adic sheaves on closed substacks are constructible.
* The roots of unity of the orders `ℓ ^ m` are a constructible `ℓ`-adic sheaf. They are locally
  constant, but not constant if the base field does not contain them.
* The stalks of a constructible sheaf and its modules of sections are finite. So the Frobenius
  automorphism acts through finite groups on the sections of a constructible Weil sheaf, as for the
  sheaves over the finite field.
* On the point, a Weil sheaf is a constant sheaf with an automorphism of its values, and the maps of
  Weil sheaves are the maps of the values that commute with the automorphisms.
* The shifts of constructible Weil sheaves are equivariant complexes, and so are the bounded
  complexes whose cohomology sheaves are constructible. Up to projective systems that are zero in
  the sense of Artin and Rees, an equivariant complex is bounded and the stalks of its cohomology
  sheaves are systems of finite modules with finitely generated limits. So the locally constant
  functions with values in the ring of integers are no equivariant complex.
* The cohomology sheaves of the lattices are compatible with inverse images.
* A complex vanishes if and only if its cohomology is zero in the sense of Artin and Rees. The maps
  of projective systems whose kernels and cokernels are zero in this sense become isomorphisms.
* The constructible `ℓ`-adic sheaves have the same maps as projective systems and as complexes.
  There are no maps of negative degree between sheaves.
* The maps from a constant sheaf of rank one to a constructible `ℓ`-adic sheaf are the global
  sections over the algebraic closure on which the Frobenius automorphism acts by the same unit. On
  the point, the extensions are the coinvariants.
-/

namespace WebsterWilliamson.Weil.Sanity

open CategoryTheory Limits Opposite QuotientStack QuotientStack.LisseEtale

noncomputable section

section EtaleSite

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- A projective system of sheaves on a quotient stack is a constructible `ℓ`-adic sheaf if and only
if its members are compatible with inverse images and its restriction to the étale site of every
scheme over the quotient stack is an `ℓ`-adic sheaf: a system of constructible sheaves of abelian
groups, where `ℓ ^ m` kills the `m`-th one, which is the quotient by `ℓ ^ m` of the next one. -/
theorem isConstructible_iff_ellAdicSheaf [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)]
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} :
    IsConstructible ℓ K ↔
      (∀ (m : ℕ) {p q : LisseEtale S F} (f : p ⟶ q), IsInverseImage (K.obj (op m)) f) ∧
        ∀ p : LisseEtale S F, ∃ M : p.spectrum.EllAdicSheaf ℓ,
          Nonempty (Functor.ofOpSequence M.transition ≅ K ⋙ SmallSite.toEtale p R) :=
  SmallSite.isConstructible_iff

end EtaleSite

section Scheme

open AlgebraicGeometry

variable {k : Type} [Field k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Let `X` be a separated scheme of finite type over a field, regarded as its quotient by the
trivial group. The constructible `ℓ`-adic sheaves on `X` are the `ℓ`-adic sheaves on the étale site
of its base change: the restriction to this site is fully faithful, and they are its essential
image. -/
theorem full_faithful_essImage_etaleRestriction :
    let T := (IsConstructible (S := schemeStack X) (F := F) (R := ℤ_[ℓ]) ℓ).ι ⋙
      (Functor.whiskeringRight _ _ _).obj (SmallSite.etaleRestriction X F ℤ_[ℓ])
    T.Full ∧ T.Faithful ∧ ∀ H, T.essImage H ↔ ∃ M : (SmallSite.baseChange X F).EllAdicSheaf ℓ,
      Nonempty (Functor.ofOpSequence M.transition ≅ H) :=
  SmallSite.constructibleRestriction_full_faithful_essImage X F ℓ

end Scheme

section Constructible

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- The stalks of a constructible sheaf are finite. -/
theorem finite_stalk {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hK : IsConstructible ℓ K) (P : GeometricPoint S F) (m : ℕ) :
    Finite (P.toPoint.sheafFiber.obj (K.obj (op m)) : ModuleCat R) :=
  finite_sheafFiber_obj hK P m

omit [IsAlgClosure k F] in
/-- A constructible sheaf has only finitely many sections over a scheme of finite type. -/
theorem finite_sections {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hK : IsConstructible ℓ K) (p : LisseEtale S F) (m : ℕ) :
    Finite ((K.obj (op m)).obj.obj (op p)) :=
  finite_obj ((hK m).1 p)

/-- If the quotient stack has a point, then the constant sheaf with the values of a projective
system of modules is a constructible `ℓ`-adic sheaf if and only if the modules are finite and each
of them is the quotient of the next one by the power of `ℓ`. -/
theorem isConstructible_iff (P : GeometricPoint S F) {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} :
    IsConstructible ℓ (M ⋙ constantSheaf S F R) ↔ ∀ m : ℕ, Finite (M.obj (op m)) ∧
      Function.Surjective (M.map (homOfLE m.le_succ).op) ∧
        ∀ x, M.map (homOfLE m.le_succ).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x := by
  refine ⟨fun h m ↦ ?_, fun h ↦ isConstructible_comp_constantSheaf S F (fun m ↦ (h m).1)
    (fun m ↦ (h m).2.1) fun m ↦ (h m).2.2⟩
  let Φ : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _ := P.toPoint.sheafFiber
  let e (n : ℕ) : M.obj (op n) ≅ Φ.obj ((constantSheaf S F R).obj (M.obj (op n))) :=
    (constantStalk P.toPoint).app _
  have he (n : ℕ) (x : M.obj (op n)) : (e n).inv ((e n).hom x) = x := congr($((e n).hom_inv_id) x)
  have he' (n : ℕ) (x) : (e n).hom ((e n).inv x) = x := congr($((e n).inv_hom_id) x)
  have : Φ.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨w, ⟨hw⟩⟩ := (h m).2.2
  let T := ShortComplex.mk _ _ w
  have hT := (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.exact_of_g_is_cokernel T hw).map Φ)
  have : Epi T.g := epi_of_isColimit_cofork hw
  have hT' : Function.Surjective (Φ.map T.g) := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hf (x) : Φ.map T.f x = (ℓ : R) ^ m • x := by
    rw [Φ.map_nsmul, CategoryTheory.Functor.map_id, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rfl
  have hg (x : M.obj (op (m + 1))) :
      Φ.map T.g ((e _).hom x) = (e m).hom (M.map (homOfLE m.le_succ).op x) :=
    congr($((constantStalk P.toPoint).hom.naturality (M.map (homOfLE m.le_succ).op)) x).symm
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have : Finite (Φ.obj ((constantSheaf S F R).obj (M.obj (op m))) : ModuleCat R) :=
      finite_stalk h P m
    exact .of_injective (e m).hom fun x y h ↦ by rw [← he m x, h, he]
  · obtain ⟨y, hy⟩ := hT' ((e m).hom x)
    refine ⟨(e _).inv y, ?_⟩
    rw [← he m x, ← hy, ← he m (M.map _ _), ← hg, he']
  · obtain ⟨y, hy⟩ := hT ((e _).hom x) ((hg x).trans
      ((congrArg (e m).hom hx).trans (map_zero _)))
    exact ⟨(e _).inv y, ((e _).inv.hom.map_smul _ y).symm.trans
      ((congrArg (e _).inv ((hf y).symm.trans hy)).trans (he _ x))⟩
  · rintro ⟨y, rfl⟩
    rw [← he m (M.map _ _), ← hg, map_smul, ← hf]
    exact (congrArg (e m).inv congr($((T.map Φ).zero) ((e _).hom y))).trans (map_zero _)

open StatementNotions.WebsterWilliamson in
/-- The projective system of the products `R/ℓ ^ m × R/ℓ ^ (m - 1) × … × R/ℓ`. -/
def productSystem (ℓ : ℕ) (R : Type) [CommRing R] : ℕᵒᵖ ⥤ ModuleCat.{0} R where
  obj m := .of R (∀ j : ℕ, (adicQuotients ℓ R).obj (op (m.unop - j)))
  map f := ModuleCat.ofHom (LinearMap.pi fun j ↦ ((adicQuotients ℓ R).map
    (homOfLE (Nat.sub_le_sub_right (leOfHom f.unop) j)).op).hom ∘ₗ LinearMap.proj j)
  map_id m := by
    ext x j
    exact congr($((adicQuotients ℓ R).map_id _) (x j))
  map_comp f g := by
    ext x j
    exact congr($((adicQuotients ℓ R).map_comp
      (homOfLE (Nat.sub_le_sub_right (leOfHom f.unop) j)).op
      (homOfLE (Nat.sub_le_sub_right (leOfHom g.unop) j)).op) (x j))

/-- The products `R/ℓ ^ m × R/ℓ ^ (m - 1) × … × R/ℓ` give no constructible `ℓ`-adic sheaf, if `ℓ` is
no unit: the `m`-th one is not the quotient of the next one by `ℓ ^ m`. -/
theorem not_isConstructible_productSystem (P : GeometricPoint S F) (hℓ : ¬ IsUnit (ℓ : R)) :
    ¬ IsConstructible ℓ (productSystem ℓ R ⋙ constantSheaf S F R) := fun h ↦ by
  let I := Ideal.span {(ℓ : R)}
  let x : (productSystem ℓ R).obj (op (1 + 1)) :=
    Pi.single (M := fun j ↦ R ⧸ I ^ (1 + 1 - j)) 1 1
  have hx : (productSystem ℓ R).map (homOfLE (Nat.le_succ 1)).op x = 0 := funext fun j ↦ by
    obtain rfl | hj := eq_or_ne j 1
    · exact (Ideal.Quotient.subsingleton_iff.2 ((pow_zero I).trans Ideal.one_eq_top)).elim _ _
    · exact (congrArg _ (Pi.single_eq_of_ne hj _)).trans (map_zero _)
  obtain ⟨y, hy⟩ := (((isConstructible_iff P).1 h 1).2.2 x).1 hx
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I ^ 1) (y 1)
  have h₁ : Ideal.Quotient.mk (I ^ 1) ((ℓ : R) ^ 1 * r) = 1 :=
    (congrArg ((ℓ : R) ^ 1 • ·) hr).trans ((congrFun hy 1).trans (Pi.single_eq_same _ _))
  have h₂ : (ℓ : R) ^ 1 * r - 1 ∈ I ^ 1 := (Ideal.Quotient.eq).1 h₁
  rw [pow_one, pow_one, Ideal.mem_span_singleton, dvd_sub_right (dvd_mul_right _ r)] at h₂
  exact hℓ (isUnit_of_dvd_one h₂)

end Constructible

section Roots

variable {k : Type} [Field k]

/-- The roots of unity of the orders `ℓ ^ m` form a constructible `ℓ`-adic sheaf. -/
theorem isConstructible_rootSystem (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
    [Algebra.IsSeparable k F] (ℓ : ℕ) [NeZero ℓ] [NeZero (ℓ : k)] :
    IsConstructible ℓ (rootSystem S F ℓ) := fun m ↦ by
  have (m : ℕ) : NeZero ((ℓ ^ m : ℕ) : k) :=
    ⟨by simpa only [Nat.cast_pow] using pow_ne_zero m (NeZero.ne (ℓ : k))⟩
  refine ⟨fun p Z _ hZ ↦ ⟨Set.univ, isOpen_univ, by simpa using hZ.1,
    isLocallyConstantOn_rootSheaf (n := ℓ ^ m) _⟩,
    fun f ↦ isInverseImage_rootSheaf (n := ℓ ^ m) f, ?_⟩
  rw [rootSystem, Functor.ofOpSequence_map_homOfLE_succ]
  exact exists_isColimit_rootPower S F (pow_succ ℓ m)

/-- If a field has no primitive `n`-th root of unity, then the `n`-th roots of unity are no constant
sheaf over it. -/
theorem isEmpty_rootSheaf_iso {n : ℕ} [NeZero n] [NeZero (n : k)]
    (h : ∀ ζ : k, ¬ IsPrimitiveRoot ζ n) (M : ModuleCat.{0} ℤ) :
    IsEmpty (rootSheaf (basePoint k) k n ≅ (constantSheaf _ k ℤ).obj M) := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨q, f, z, hf, hf', h⟩ := exists_rootSheaf_map_ne h
  obtain ⟨Q, -⟩ := hf' (⊥ : PrimeSpectrum k)
  let s : LocallyConstant (PrimeSpectrum q.ring) M := i.hom.hom.app (op q) z
  obtain ⟨r, g, -, ⟨T, -⟩, hr⟩ := exists_isEtale_const s Q
  let c : LocallyConstant (PrimeSpectrum k) M := LocallyConstant.const _ (s Q)
  have h₁ : i.hom.hom.app (op r) ((rootSheaf _ k n).obj.map g.op z) =
      ((constantSheaf _ k ℤ).obj M).obj.map (g ≫ f).op c :=
    (NatTrans.naturality_apply i.hom.hom g.op z).trans (LocallyConstant.ext hr)
  exact h g T (i.inv.hom.app (op (base k k)) c)
    (congr(($(i.hom_inv_id)).hom.app (op r) ((rootSheaf _ k n).obj.map g.op z)).symm.trans
      ((congrArg (i.inv.hom.app (op r)) h₁).trans
        (NatTrans.naturality_apply i.inv.hom (g ≫ f).op c)))

/-- A constructible sheaf on the point need not be constant: over the rational numbers the third
roots of unity are not. -/
theorem exists_isEmpty_iso : ∃ K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology (basePoint ℚ) ℚ)
    (ModuleCat.{0} ℤ), IsConstructible 3 K ∧
      ∀ M, IsEmpty (K.obj (op 1) ≅ (constantSheaf _ ℚ ℤ).obj M) :=
  ⟨_, isConstructible_rootSystem _ ℚ 3, isEmpty_rootSheaf_iso (n := 3 ^ 1) fun _ h ↦
    absurd (h.eq_orderOf.trans_le LinearOrderedRing.orderOf_le_two) (by norm_num)⟩

end Roots

section Closed

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The constant `ℓ`-adic sheaves on closed substacks are constructible. -/
theorem isConstructible_levelSystem_constantSheaf (Z : Set (SemiInvariant S)) (b : ℤ) :
    IsConstructible ℓ (levelSystem (Charts.constantSheaf F ℓ Z b)) :=
  isConstructible_quotients ℓ _ Z

end Closed

section Frobenius

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- Over a scheme that is defined over the finite field, the Frobenius automorphism acts on the
sections of a constructible Weil sheaf through a finite group, as for the sheaves over the finite
field. -/
theorem exists_pow_eq_one {V : WeilSystem S F R} (hV : IsConstructible ℓ V.obj.a) (m : ℕ)
    {p : LisseEtale S F}
    (e : (conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj p ≅ p) :
    let θ : End ((V.obj.a.obj (op m)).obj.obj (op p)) :=
      (V.obj.a.obj (op m)).obj.map e.hom.op ≫ (V.obj.str.app (op m)).hom.app (op p)
    ∃ r ≠ 0, θ ^ r = 1 := by
  have : IsIso V.obj.str := V.property
  let M := (V.obj.a.obj (op m)).obj.obj (op p)
  have : Finite M := finite_sections hV p m
  have : Finite (Aut M) := .of_injective (fun e : Aut M ↦ (e.hom : M → M))
    fun _ _ h ↦ Iso.ext (ConcreteCategory.hom_ext _ _ (congrFun h))
  have : IsIso ((V.obj.str.app (op m)).hom.app (op p)) := inferInstance
  let θ : Aut M := asIso ((V.obj.a.obj (op m)).obj.map e.hom.op) ≪≫
    @asIso _ _ _ _ ((V.obj.str.app (op m)).hom.app (op p)) this
  obtain ⟨r, hr, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite θ)
  exact ⟨r, hr.ne', (map_pow (Aut.toEnd M) θ r).symm.trans (congrArg Iso.hom h)⟩

end Frobenius

section Point

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]

/-- On the point, a Weil sheaf is a constant sheaf with an automorphism of its values. -/
theorem exists_iso_constantSystem {R : Type} [CommRing R] {ℓ : ℕ} {V : WeilSystem (basePoint k) F R}
    (hV : IsConstructible ℓ V.obj.a) :
    ∃ (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M), Nonempty (V ≅ constantSystem _ F θ) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let K := V.obj.a
  let M : ℕᵒᵖ ⥤ ModuleCat.{0} R := K ⋙ (sheafSections _ _).obj (op (base k F))
  let e : K ≅ M ⋙ constantSheaf _ F _ :=
    NatIso.ofComponents (fun m ↦ asIso (toConstantSheaf (hV m.unop).2.1))
      fun {m n} f ↦ comp_toConstantSheaf (hV m.unop).2.1 (hV n.unop).2.1 (K.map f)
  let Φ := frobeniusPullback (basePoint k) F R
  let φ := Functor.isoWhiskerLeft M (conjConstantSheaf (S := basePoint k)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm)
  have : IsIso V.obj.str := V.property
  let ψ : M ⋙ constantSheaf _ F _ ≅ M ⋙ constantSheaf _ F _ :=
    φ.symm ≪≫ Φ.mapIso e.symm ≪≫ asIso V.obj.str ≪≫ e
  let h := (fullyFaithfulConstantSheaf (F := F) (R := R) fun q ↦
    ⟨toBase (k := k) q⟩).whiskeringRight ℕᵒᵖ
  let θ : Aut M := h.preimageIso ψ
  have hθ : Functor.whiskerRight θ.hom (constantSheaf _ F _) = ψ.hom := h.map_preimage ψ.hom
  refine ⟨M, θ, ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk e ?_)⟩⟩
  change Φ.map e.hom ≫ φ.hom ≫ Functor.whiskerRight θ.hom (constantSheaf _ F _) = _
  rw [hθ]
  exact (congrArg (Φ.map e.hom ≫ ·) (φ.hom_inv_id_assoc _)).trans
    ((Φ.mapIso e).hom_inv_id_assoc _)

/-- On the point, the maps of constant Weil sheaves are the maps of their values that commute with
the automorphisms. -/
theorem nonempty_hom_equiv {R : Type} [CommRing R] {M N : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)
    (η : Aut N) : Nonempty ((constantSystem (basePoint k) F θ ⟶ constantSystem _ F η) ≃
      {f : M ⟶ N // θ.hom ≫ f = f ≫ η.hom}) := by
  let h := (fullyFaithfulConstantSheaf (F := F) (R := R) fun q ↦
    ⟨toBase (k := k) q⟩).whiskeringRight ℕᵒᵖ
  let C := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (constantSheaf (basePoint k) F R)
  let Φ := frobeniusPullback (basePoint k) F R
  let φ : C ⋙ Φ ≅ C := (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso
    (conjConstantSheaf (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm)
  have key (f : M ⟶ N) : Φ.map (C.map f) ≫ (φ.app N).hom ≫ C.map η.hom =
      ((φ.app M).hom ≫ C.map θ.hom) ≫ C.map f ↔ θ.hom ≫ f = f ≫ η.hom := by
    have h₁ : Φ.map (C.map f) ≫ (φ.app N).hom = (φ.app M).hom ≫ C.map f := φ.hom.naturality f
    rw [reassoc_of% h₁, Category.assoc, cancel_epi, ← C.map_comp, ← C.map_comp]
    exact ⟨fun e ↦ (h.map_injective e).symm, fun e ↦ congrArg C.map e.symm⟩
  exact ⟨{
    toFun g := ⟨h.preimage g.hom.f, (key _).1 (by
      have h₂ : C.map (h.preimage g.hom.f) = g.hom.f := h.map_preimage _
      rw [h₂]
      exact g.hom.h)⟩
    invFun f := ⟨⟨C.map f.1, (key _).2 f.2⟩⟩
    left_inv g := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (h.map_preimage _))
    right_inv f := Subtype.ext (h.preimage_map f.1) }⟩

end Point

section Complexes

open DerivedCategory

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

variable (S F) in
/-- The complexes whose cohomology sheaves in large degrees are zero in the sense of Artin and
Rees. -/
def isBounded (R : Type) [CommRing R] [Algebra.IsAlgebraic k F] :
    ObjectProperty (Plus (WeilSystem S F R)) := fun K ↦
  ∃ n : ℤ, ∀ j > n, nullSystem S F R ((Plus.homologyFunctor _ j).obj K)

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

instance : (isBounded S F R).IsStableUnderRetracts where
  of_retract r := fun ⟨n, hn⟩ ↦
    ⟨n, fun j hj ↦ (nullSystem S F R).prop_of_retract (r.map _) (hn j hj)⟩

instance : (isBounded S F R).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, 0, fun j _ ↦
    (nullSystem S F R).prop_of_isZero ((Plus.homologyFunctor _ j).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun K ⟨n, hn⟩ ↦ ⟨n - a, fun j hj ↦ (nullSystem S F R).prop_of_iso
    (((Plus.homologyFunctor _ 0).shiftIso a j (a + j) rfl).app K).symm (hn (a + j) (by lia))⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨max a b + 1, fun j hj ↦
    have hT' := Plus.ι.map_distinguished T hT
    IsClosedUnderExact.prop_of_exact (HomologySequence.exact₁ _ hT' (j - 1) j)
      (HomologySequence.exact₂ _ hT' j) (HomologySequence.exact₃ _ hT' j (j + 1))
      (hb (j - 1) (by lia)) (ha j (by lia)) (hb j (by lia)) (ha (j + 1) (by lia))⟩

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  [S.IsAlgebraic]

/-- The cohomology sheaves of a lattice are compatible with inverse images. -/
theorem isInverseImage_homology {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : latticeComplex S F E K) (j : ℤ) (m : ℕ) {p q : LisseEtale S F} (f : p ⟶ q) :
    IsInverseImage (((Plus.homologyFunctor _ j).obj K).obj.a.obj (op m)) f :=
  prop_homologyFunctor_obj (P := (IsCartesian S F _).inverseImage (member (op m)))
    (fun _ hV _ _ f ↦ (hV m).2.1 f) hK j f

variable [NeZero (ℓ : k)]

/-- A property of the complexes of projective systems holds for the equivariant complexes, if it
holds for the Weil sheaves and for the complexes whose cohomology is zero in the sense of Artin and
Rees. -/
theorem prop_of_constructibleComplex {T : ObjectProperty (Plus (WeilSystem S F (IntegerRing E)))}
    [T.IsTriangulated] [T.IsStableUnderRetracts]
    (h₀ : cohomologyProperty (nullSystem S F (IntegerRing E)) ≤ T)
    (h₁ : ∀ V : WeilSystem S F (IntegerRing E), IsConstructible ℓ V.obj.a →
      T ((Plus.singleFunctor _ 0).obj V)) {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : constructibleComplex S F E ((AdicComplex.of S F _).obj K)) : T K :=
  prop_of_triangEnvelope_trW h₀ (fun _ ⟨V, hV, i⟩ ↦ ⟨_, h₁ V hV, i⟩) hK

/-- An equivariant complex is bounded: its cohomology sheaves in large degrees are zero in the sense
of Artin and Rees. -/
theorem isBounded_of_constructibleComplex {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : constructibleComplex S F E ((AdicComplex.of S F _).obj K)) :
    ∃ n : ℤ, ∀ j > n, nullSystem S F (IntegerRing E) ((Plus.homologyFunctor _ j).obj K) :=
  prop_of_constructibleComplex (T := isBounded S F _) (fun _ h ↦ ⟨0, fun j _ ↦ h j⟩)
    (fun _ _ ↦ ⟨0, fun j hj ↦ (nullSystem S F _).prop_of_isZero
      (Plus.isZero_homology_of_isLE _ 0 j hj)⟩) hK

/-- The stalks of the cohomology sheaves of an equivariant complex are finitely generated: the limit
of the stalks of the members is a finitely generated module, and the maps between the stalks of
members of some distance have finite images. -/
theorem finite_limit_of_constructibleComplex {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : constructibleComplex S F E ((AdicComplex.of S F _).obj K)) (P : GeometricPoint S F)
    (j : ℤ) :
    (∃ r : ℕ, ∀ m : ℕ, (Set.range (P.toPoint.sheafFiber.map
      (((Plus.homologyFunctor _ j).obj K).obj.a.map (homOfLE (m.le_add_right r)).op))).Finite) ∧
    Module.Finite (IntegerRing E) (limit (((Plus.homologyFunctor _ j).obj K).obj.a ⋙
      P.toPoint.sheafFiber) : ModuleCat (IntegerRing E)) := by
  let A := (hasFiniteLimit (R := IntegerRing E)).inverseImage (stalkSystem (S := S) P.toPoint)
  refine prop_of_constructibleComplex (T := cohomologyProperty A) (fun L hL i ↦ ?_)
    (fun V hV ↦ cohomologyProperty_singleFunctor ?_) hK j
  · obtain ⟨r, hr⟩ := hL i
    let Φ : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) ⥤ _ :=
      P.toPoint.sheafFiber
    have : Φ.Additive := Functor.additive_of_preserves_binary_products _
    exact hasFiniteLimit_of_map_eq_zero fun m ↦ (congrArg Φ.map (hr m)).trans (Φ.map_zero _ _)
  · have := isAdicComplete_integerRing E (IntegerRing E)
    have h := isNearlyAdic_of_isConstructible hV P
    exact ⟨⟨0, fun m ↦ @Set.finite_range _ _ _ (h.finite_obj (op (m + 0)))⟩, h.finite_limit⟩

/-- The shifts of constructible `ℓ`-adic Weil sheaves are equivariant complexes. -/
theorem constructibleComplex_of_isConstructible {V : WeilSystem S F (IntegerRing E)}
    (hV : IsConstructible ℓ V.obj.a) (a : ℤ) :
    constructibleComplex S F E (((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj V)⟦a⟧) :=
  ObjectProperty.le_shift _ a _ (ObjectProperty.le_triangEnvelope _ _
    (ObjectProperty.prop_map_obj _ _ hV))

open StatementNotions.WebsterWilliamson in
/-- The shifts of the constant `ℓ`-adic sheaves of rank one are equivariant complexes. -/
theorem constructibleComplex_shift (θ : Aut (adicQuotients ℓ (IntegerRing E))) (a : ℤ) :
    constructibleComplex S F E (((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj
      (constantSystem S F θ))⟦a⟧) :=
  constructibleComplex_of_isConstructible (isConstructible_comp_constantSheaf S F
    (finite_quotient_span_pow ℓ _) (fun m ↦ (surjective_quotients ℓ m.le_succ).1)
      fun m ↦ (surjective_quotients ℓ m.le_succ).2) a

/-- A bounded complex is an equivariant complex, if its cohomology sheaves are constructible up to
projective systems that are zero in the sense of Artin and Rees. -/
theorem constructibleComplex_of_isBounded {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : isBounded S F _ K) (h : ∀ j, ∃ V : WeilSystem S F (IntegerRing E),
      IsConstructible ℓ V.obj.a ∧ Nonempty ((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj V ≅
        (Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj ((Plus.homologyFunctor _ j).obj K))) :
    constructibleComplex S F E ((AdicComplex.of S F _).obj K) := by
  obtain ⟨n, hn⟩ := hK
  let T := (constructibleComplex S F E).inverseImage (AdicComplex.of S F _)
  refine prop_of_homology (T := T)
    (fun L hL ↦ (constructibleComplex S F E).prop_of_isZero ((isZero_obj_iff _).2 hL)) hn fun j ↦ ?_
  obtain ⟨V, hV, ⟨i⟩⟩ := h j
  exact (constructibleComplex S F E).prop_of_iso i
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV))

/-- The locally constant functions with values in the ring of integers are no equivariant
complex. -/
theorem not_constructibleComplex_constantSystem (P : GeometricPoint S F) :
    ¬ constructibleComplex S F E ((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj
      (constantSystem S F (Iso.refl ((Functor.const ℕᵒᵖ).obj (.of _ (IntegerRing E)))))) :=
  fun h ↦ by
  let V : WeilSystem S F (IntegerRing E) :=
    constantSystem S F (Iso.refl ((Functor.const ℕᵒᵖ).obj (.of _ (IntegerRing E))))
  let M : ℕᵒᵖ ⥤ ModuleCat (IntegerRing E) := (Functor.const _).obj (.of _ (IntegerRing E))
  let e : M ≅ (stalkSystem P.toPoint).obj V := Functor.isoWhiskerLeft M (constantStalk P.toPoint)
  obtain ⟨r, hr⟩ := hasFiniteImages.prop_of_iso (e ≪≫ (stalkSystem P.toPoint).mapIso
    ((singleFunctorCompHomologyFunctorIso _ 0).app V).symm).symm
      (finite_limit_of_constructibleComplex h P 0).1
  have : Infinite (IntegerRing E) := .of_injective _ Nat.cast_injective
  exact Set.infinite_univ (α := IntegerRing E) (Set.range_id ▸ hr 0)

/-- With zero maps between its members, the same system is an equivariant complex, as it is zero in
the sense of Artin and Rees. -/
theorem constructibleComplex_zero_maps : constructibleComplex S F E
    ((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _).obj (constantSystem S F (Iso.refl
      (Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of _ (IntegerRing E)) fun _ ↦ 0)))) := by
  refine (constructibleComplex S F E).prop_of_isZero ((isZero_obj_iff (AdicComplex.of S F _)).2
    (cohomologyProperty_singleFunctor (P := nullSystem S F _) ⟨1, fun m ↦ ?_⟩))
  exact (congrArg (constantSheaf S F _).map (Functor.ofOpSequence_map_homOfLE_succ _ m)).trans
    (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
      LocallyConstant.ext fun _ ↦ rfl))))

end Complexes

end

section Maps

open DerivedCategory

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A complex vanishes if and only if its cohomology is zero in the sense of Artin and Rees: in
every degree the transition maps between members of some distance `r` are zero. -/
theorem isZero_iff (K : Plus (WeilSystem S F R)) :
    IsZero ((AdicComplex.of S F R).obj K) ↔ ∀ j : ℤ, ∃ r : ℕ, ∀ m : ℕ,
      ((Plus.homologyFunctor _ j).obj K).obj.a.map (homOfLE (m.le_add_right r)).op = 0 :=
  isZero_obj_iff (P := cohomologyProperty (nullSystem S F R)) (AdicComplex.of S F R)

variable {V W : WeilSystem S F R}

/-- A map of projective systems becomes an isomorphism, if its kernel and cokernel are zero in the
sense of Artin and Rees. -/
theorem isIso_map {f : V ⟶ W} (h : nullSystem S F R (kernel f))
    (h' : nullSystem S F R (cokernel f)) :
    IsIso ((AdicComplex.of S F R).map ((Plus.singleFunctor _ 0).map f)) :=
  isIso_map_of_prop _ h h'

/-- The constructible `ℓ`-adic sheaves have the same maps as projective systems and as
complexes. -/
theorem bijective_map {ℓ : ℕ} (hV : IsConstructible ℓ V.obj.a) (hW : IsConstructible ℓ W.obj.a) :
    Function.Bijective ((Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F R).map : (V ⟶ W) → _) :=
  bijective_map_of_isConstructible hV hW

/-- There are no maps of negative degree between sheaves. -/
theorem eq_zero_of_neg {j : ℤ} (hj : j < 0)
    (f : (AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj V) ⟶
      (AdicComplex.of S F R).obj (((Plus.singleFunctor _ 0).obj W)⟦j⟧)) : f = 0 :=
  WebsterWilliamson.eq_zero_of_neg hj f

end

variable [IsAlgClosure k F]

section

variable {R : Type} [CommRing R] (V : WeilSystem S F R)

/-- In degree zero, the cohomology of a sheaf is the module of its global sections. -/
theorem exists_pushforward_equiv : ∃ e : (adicPushforward S F R 0).obj
      ((AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj V)) ≃ₗ[R] (pushforward S F R).obj V,
    ∀ u x, e (frobeniusSub _ u x) = ((pushforward S F R).obj V).ρ (.ofAdd 1) (e x) - u • e x := by
  have := preservesFiniteLimits_pushforward_systems S F R
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  obtain ⟨i⟩ :=
    (pushforward S F R).nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso V
  let f := Representation.equivOfIso
    ((adicPushforwardIso S F R 0).app ((Plus.singleFunctor _ 0).obj V) ≪≫ i)
  exact ⟨f.toLinearEquiv, fun u x ↦ (map_sub f.toLinearEquiv _ _).trans
    (congrArg₂ (· - ·) congr($(f.isIntertwining' (.ofAdd 1)) x) (map_smul f.toLinearEquiv u x))⟩

/-- A sheaf has no cohomology in negative degrees. -/
theorem subsingleton_of_neg {j : ℤ} (hj : j < 0) : Subsingleton ((adicPushforward S F R j).obj
    ((AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj V))) := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  have := (pushforward S F R).isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj V hj
  exact (Rep.isZero_iff _ _ _).1 (this.of_iso ((adicPushforwardIso S F R j).app _))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (u : (IntegerRing E)ˣ)

theorem constructibleComplex_singleFunctor [S.IsAlgebraic] {V : WeilSystem S F (IntegerRing E)}
    (hV : IsConstructible ℓ V.obj.a) :
    constructibleComplex S F E ((AdicComplex.of S F _).obj ((Plus.singleFunctor _ 0).obj V)) :=
  ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV)

/-- The maps from a constant sheaf of rank one to a constructible `ℓ`-adic sheaf are the global
sections over the algebraic closure on which the geometric Frobenius automorphism acts by the same
unit. -/
theorem exists_injective [S.IsAlgebraic] {V : WeilSystem S F (IntegerRing E)}
    (hV : IsConstructible ℓ V.obj.a) :
    ∃ ε : (adicRankOne S F E u ⟶ (AdicComplex.of S F _).obj ((Plus.singleFunctor _ 0).obj V))
        →ₗ[IntegerRing E] (pushforward S F _).obj V, Function.Injective ε ∧
      ∀ x, x ∈ Set.range ε ↔
        ((pushforward S F _).obj V).ρ (.ofAdd 1) x = (u : IntegerRing E) • x :=
  (exists_injective_of_exact (exists_exact_adicPushforward u
    (constructibleComplex_singleFunctor hV) (neg_add_cancel 1))
      (subsingleton_of_neg V neg_one_lt_zero)
        ⟨Linear.homCongr _ (.refl _) ((shiftFunctorZero _ ℤ).symm.app _)⟩
          ((exists_pushforward_equiv V).imp fun _ h ↦ h _)).imp
            fun _ h ↦ ⟨h.1, fun x ↦ (h.2 x).trans sub_eq_zero⟩

/-- On the point, the extensions of a constant sheaf of rank one by a constructible `ℓ`-adic sheaf
are the quotient of its sections by the image of the difference of the geometric Frobenius
automorphism and the unit. -/
theorem nonempty_extensions_equiv {V : WeilSystem (basePoint k) F (IntegerRing E)}
    (hV : IsConstructible ℓ V.obj.a) :
    Nonempty ((adicRankOne _ F E u ⟶
        ((AdicComplex.of _ F _).obj ((Plus.singleFunctor _ 0).obj V))⟦(1 : ℤ)⟧) ≃ₗ[IntegerRing E]
      _ ⧸ LinearMap.range
        (((pushforward _ F _).obj V).ρ (.ofAdd 1) - (u : IntegerRing E) • 1)) := by
  let θ : Module.End (IntegerRing E) ((pushforward _ F (IntegerRing E)).obj V) :=
    ((pushforward _ F _).obj V).ρ (.ofAdd 1) - (u : IntegerRing E) • 1
  obtain ⟨δ, hδ, h⟩ := exists_surjective_of_exact (θ := θ) (exists_exact_adicPushforward u
    (constructibleComplex_singleFunctor hV) (zero_add 1))
      (subsingleton_adicPushforward_one fun m ↦
        epi_of_isColimit_cofork (hV m).2.2.choose_spec.some)
          ((exists_pushforward_equiv V).imp fun _ h ↦ h _)
  exact ⟨(δ.quotKerEquivOfSurjective hδ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ (Submodule.ext h)⟩

end Maps

end WebsterWilliamson.Weil.Sanity
