import Canon.RepresentationTheory.GeometricLanglands.Relative.MomentMap
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Polynomial.RationalRoot

open CategoryTheory MonoidalCategory AlgebraicGeometry Polynomial

namespace MomentMapSanity

/-- The factorization `M → c*_M → c*` recovers the invariant moment map `μ_G : M → c*`. -/
theorem fromSource_comp_toBase {A B K : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] :
    affineSteinFactorization.fromSource A K B ≫ affineSteinFactorization.toBase A K =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  refine (Spec.map_comp
    (CommRingCat.ofHom (algebraMap A (affineSteinFactorization.ring A K)))
    (CommRingCat.ofHom (affineSteinFactorization.ringHom A K B).toRingHom)).symm.trans ?_
  congr 1
  ext a
  exact (affineSteinFactorization.ringHom A K B).commutes a

/-- `i` lies in `F[c*_M]` for `ℤ → ℂ`: the integral closure adds `i`, which is not in the image
of `ℤ`. -/
theorem I_mem_ring : Complex.I ∈ affineSteinFactorization.ring ℤ ℂ :=
  ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp [Complex.I_sq]⟩

/-- `1/2` does not lie in `F[c*_M]` for `ℤ → ℚ`: `c*_M` is not `Spec F(M)`. -/
theorem half_not_mem_ring : (1 / 2 : ℚ) ∉ affineSteinFactorization.ring ℤ ℚ := by
  intro h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ (1 / 2 : ℚ) from h)
  have hy' : (y : ℚ) = 1 / 2 := by simpa using hy
  have h2 : ((2 * y : ℤ) : ℚ) = 1 := by push_cast; rw [hy']; norm_num
  have h3 : 2 * y = 1 := by exact_mod_cast h2
  omega

/-- `F[c*_M] → F[M] → F(M)` is the inclusion of `F[c*_M]` in `F(M)`. -/
theorem algebraMap_ringHom {A K B : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] (r : affineSteinFactorization.ring A K) :
    algebraMap B K (affineSteinFactorization.ringHom A K B r) = r := by
  exact congrArg Subtype.val ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom A B K)
    (IsFractionRing.injective B K)).apply_symm_apply _)

/-- The comorphism `F[c*_M] → F[M]` is injective. -/
theorem ringHom_injective {A K B : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] :
    Function.Injective (affineSteinFactorization.ringHom A K B) := fun r s h => by
  apply Subtype.ext
  rw [← algebraMap_ringHom (B := B) r, ← algebraMap_ringHom (B := B) s, h]

/-- An element of `F[M]` integral over `F[c*_M]` lies in the image of `F[c*_M]`. -/
theorem mem_range_ringHom {A K B : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] {b : B}
    (hb : (affineSteinFactorization.ringHom A K B).toRingHom.IsIntegralElem b) :
    b ∈ (affineSteinFactorization.ringHom A K B).toRingHom.range := by
  have hK : IsIntegral (affineSteinFactorization.ring A K) (algebraMap B K b) := by
    have h := hb.map (algebraMap B K)
    rwa [show (algebraMap B K).comp (affineSteinFactorization.ringHom A K B).toRingHom =
      algebraMap (affineSteinFactorization.ring A K) K from
        RingHom.ext fun r => algebraMap_ringHom r] at h
  have hA : IsIntegral A (algebraMap B K b) := isIntegral_trans _ hK
  refine ⟨⟨_, hA⟩, IsFractionRing.injective B K ?_⟩
  exact algebraMap_ringHom (B := B) ⟨_, hA⟩

/-- The map `c*_M → c*` is integral. -/
theorem isIntegralHom_toBase (A K : Type) [CommRing A] [Field K] [Algebra A K] :
    IsIntegralHom (affineSteinFactorization.toBase A K) := by
  exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)

/-- For `M = Spec B` normal with function field `K`, `c*_M` is Mathlib's relative normalization
of `c*` in `M` along `μ_G = Spec(A → B)`: `c*_M ≅ μ_G.normalization`, carrying `μ̃_G` to
`toNormalization` and `c*_M → c*` to `fromNormalization`. -/
theorem exists_iso_normalization (A K B : Type) [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] :
    ∃ e : affineSteinFactorization A K ≅
        (Spec.map (CommRingCat.ofHom (algebraMap A B))).normalization,
      affineSteinFactorization.fromSource A K B ≫ e.hom =
          (Spec.map (CommRingCat.ofHom (algebraMap A B))).toNormalization ∧
        e.hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap A B))).fromNormalization =
          affineSteinFactorization.toBase A K := by
  set μ := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have fac : μ = affineSteinFactorization.fromSource A K B ≫
      affineSteinFactorization.toBase A K :=
    fromSource_comp_toBase.symm
  have := isIntegralHom_toBase A K
  set d := μ.normalizationDesc _ _ fac
  have h1 : μ.toNormalization ≫ d = affineSteinFactorization.fromSource A K B :=
    μ.toNormalization_normalizationDesc _ _ fac
  have h2 : d ≫ affineSteinFactorization.toBase A K = μ.fromNormalization :=
    μ.normalizationDesc_comp _ _ fac
  have : IsAffine μ.normalization := isAffine_of_isAffineHom μ.fromNormalization
  have : IsAffine (affineSteinFactorization A K) := by
    unfold affineSteinFactorization; infer_instance
  have hσ : d.appTop ≫ μ.toNormalization.appTop =
      (affineSteinFactorization.fromSource A K B).appTop := by
    rw [← h1, Scheme.Hom.comp_appTop]
  have hψ : Function.Injective μ.toNormalization.appTop := by
    have := congr($(μ.ker_toNormalization).ideal ⟨⊤, isAffineOpen_top _⟩)
    rw [Scheme.Hom.ker_apply] at this
    exact (RingHom.injective_iff_ker_eq_bot _).mpr this
  have nat : (affineSteinFactorization.fromSource A K B).appTop ≫
      (Scheme.ΓSpecIso (.of B)).hom =
        (Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).hom ≫
          CommRingCat.ofHom (affineSteinFactorization.ringHom A K B).toRingHom :=
    Scheme.ΓSpecIso_naturality _
  have hσinj : Function.Injective (affineSteinFactorization.fromSource A K B).appTop := by
    have h : Function.Injective ((affineSteinFactorization.fromSource A K B).appTop ≫
        (Scheme.ΓSpecIso (.of B)).hom) := by
      rw [nat]
      change Function.Injective (⇑(affineSteinFactorization.ringHom A K B) ∘
        ⇑(Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).hom)
      exact (ringHom_injective (B := B)).comp
        (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
    exact Function.Injective.of_comp (f := (Scheme.ΓSpecIso (.of B)).hom) h
  have hφ : IsIso d.appTop := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy => hσinj ?_, fun n => ?_⟩
    · rw [← hσ, CommRingCat.comp_apply, CommRingCat.comp_apply, hxy]
    have hn : d.appTop.hom.IsIntegralElem n :=
      IsIntegralHom.isIntegral_app d ⊤ (isAffineOpen_top _) n
    have ht := hn.map μ.toNormalization.appTop.hom
    have hb := ht.map (Scheme.ΓSpecIso (.of B)).hom.hom
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hσ, nat] at hb
    change ((affineSteinFactorization.ringHom A K B).toRingHom.comp
      (Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).hom.hom).IsIntegralElem _ at hb
    obtain ⟨r, hr⟩ := mem_range_ringHom (hb.of_comp)
    have e : d.appTop ≫ μ.toNormalization.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom =
        (Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).hom ≫
          CommRingCat.ofHom (affineSteinFactorization.ringHom A K B).toRingHom := by
      rw [reassoc_of% hσ, nat]
    refine ⟨(Scheme.ΓSpecIso _).inv r, hψ ?_⟩
    apply (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective
    refine (ConcreteCategory.congr_hom e _).trans ?_
    change affineSteinFactorization.ringHom A K B
      ((Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).hom
        ((Scheme.ΓSpecIso (.of (affineSteinFactorization.ring A K))).inv r)) = _
    rw [Iso.inv_hom_id_apply]
    exact hr
  have : IsIso d := by
    rw [← MorphismProperty.isomorphisms.iff,
      (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (arrowIsoSpecΓOfIsAffine d)]
    exact (MorphismProperty.isomorphisms.iff _).mpr inferInstance
  refine ⟨(asIso d).symm, ?_, ?_⟩ <;> dsimp only [Iso.symm_hom, asIso_inv]
  · rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [IsIso.inv_comp_eq, h2]

/-- Degenerate case: when `μ_G` is already integral (`B` integral over `A`), `c*_M = M`, i.e.
`μ̃_G : M → c*_M` is an isomorphism. -/
theorem isIso_fromSource_of_isIntegral (A K B : Type) [CommRing A] [Field K] [Algebra A K]
    [CommRing B] [IsIntegrallyClosed B] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower A B K] [Algebra.IsIntegral A B] :
    IsIso (affineSteinFactorization.fromSource A K B) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨e, h, -⟩ := exists_iso_normalization A K B
  have h' : affineSteinFactorization.fromSource A K B =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).toNormalization ≫ e.inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h']
  infer_instance

/-- The toy formalism of supports on `Type`: `D(X) = Set X`, `f^! = f⁻¹`, `f_* = f ''`,
`ω_X = X`. -/
def supportFormalism : ShearedIndCohFormalism.{0} Type where
  D X := Set X
  upperShriek f := Monotone.functor (Set.monotone_preimage (f := f))
  pushStar f := Monotone.functor (f := Set.image f) fun _ _ h => Set.image_mono h
  dualizing _ := Set.univ
  upperShriekId _ := NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => rfl
  upperShriekComp _ _ := NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => rfl
  pushStarId _ := NatIso.ofComponents (fun s => eqToIso (Set.image_id s)) fun _ => rfl
  pushStarComp f g :=
    NatIso.ofComponents (fun s => eqToIso (Set.image_comp (⇑g) (⇑f) s)) fun _ => rfl
  upperShriekDualizing _ := eqToIso (by ext; simp)

/-- In the support formalism, `Ψ(m, n) = m n` and `q(m, n) = m` on `ℕ × ℕ` with `exp = {1}`
give `L_{X̌,Ψ} = q(Ψ⁻¹{1}) = {1}`. -/
theorem twistedLSheaf_support :
    supportFormalism.twistedLSheaf (TypeCat.ofHom fun p : ℕ × ℕ => p.1 * p.2)
      (TypeCat.ofHom fun p : ℕ × ℕ => p.1) ({1} : Set ℕ)
      (CategoryTheory.Equivalence.refl : Set ℕ ≌ Set ℕ) = {1} := by
  change (fun p : ℕ × ℕ => p.1) '' ((fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {1}) = {1}
  ext m
  simp
  exact eq_comm

/-- The shift of `Discrete ℤ` by translation, `⟨a⟩⟦n⟧ = ⟨a + n⟩`. -/
@[instance_reducible]
noncomputable def degreeShift : HasShift (Discrete ℤ) ℤ :=
  hasShiftMk _ _
    { F := fun n => Discrete.functor fun a => Discrete.mk (a + n)
      zero := Discrete.natIso fun _ => eqToIso (by simp)
      add := fun _ _ => Discrete.natIso fun _ => eqToIso (by simp [add_assoc])
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

/-- The toy formalism of degrees: `D(X) = Discrete ℤ`, `f^! = f_* = 𝟭`, `ω_X = ⟨0⟩`. -/
def degreeFormalism : ShearedIndCohFormalism.{0} (Discrete PUnit.{1}) where
  D _ := Discrete ℤ
  upperShriek _ := 𝟭 _
  pushStar _ := 𝟭 _
  dualizing _ := ⟨0⟩
  upperShriekId _ := Iso.refl _
  upperShriekComp _ _ := Iso.refl _
  pushStarId _ := Iso.refl _
  pushStarComp _ _ := Iso.refl _
  upperShriekDualizing _ := Iso.refl _

/-- In the degree formalism, `L^norm = (ε^∨ ⊗ L)⟨-β⟩` with `L` of degree `d` and `ε^∨` of degree
`e` has degree `e + d - β`: the twist is by `ε^∨` and the shift is by `-β`. -/
theorem normalizedTwistedLSheaf_degree (d e β : ℤ) :
    degreeFormalism.normalizedTwistedLSheaf (A := ⟨⟨⟩⟩) (X := ⟨⟨⟩⟩) (G := ⟨⟨⟩⟩) (𝟙 _) (𝟙 _)
      (⟨d⟩ : Discrete ℤ) (CategoryTheory.Equivalence.refl : Discrete ℤ ≌ Discrete ℤ)
      degreeShift (⟨e⟩ : Discrete ℤ) β =
        ⟨e + d - β⟩ := by
  refine Discrete.ext ?_
  change e + d + -β = e + d - β
  omega

universe u

section ChangeOfRings

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]

/-- `Hom_R(R, -) ≅ 𝟭` for `f = id`, by uniqueness of the right adjoint of restriction. -/
noncomputable def coextendScalarsId' (f : R₁ →+* R₁) (hf : f = RingHom.id R₁) :
    ModuleCat.coextendScalars.{u} f ≅ 𝟭 (ModuleCat.{u} R₁) :=
  (ModuleCat.restrictCoextendScalarsAdj.{u} f).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (ModuleCat.restrictScalarsId'.{u} f hf).symm)

/-- `Hom_{R₁}(R₃, -) ≅ Hom_{R₂}(R₃, Hom_{R₁}(R₂, -))` for `gf = g ∘ f`, by uniqueness of the
right adjoint of restriction. -/
noncomputable def coextendScalarsComp' (f : R₁ →+* R₂) (g : R₂ →+* R₃) (gf : R₁ →+* R₃)
    (hgf : gf = g.comp f) :
    ModuleCat.coextendScalars.{u} gf ≅
      ModuleCat.coextendScalars.{u} f ⋙ ModuleCat.coextendScalars.{u} g :=
  (ModuleCat.restrictCoextendScalarsAdj.{u} gf).rightAdjointUniq
    (((ModuleCat.restrictCoextendScalarsAdj.{u} g).comp
      (ModuleCat.restrictCoextendScalarsAdj.{u} f)).ofNatIsoLeft
        (ModuleCat.restrictScalarsComp'.{u} f g gf hgf).symm)

end ChangeOfRings

section AsSmall

variable {𝒜 ℬ 𝒞 : Type (u + 1)} [Category.{u} 𝒜] [Category.{u} ℬ] [Category.{u} 𝒞]

/-- A functor transported to the `AsSmall` categories. -/
abbrev smallFunctor (F : 𝒜 ⥤ ℬ) : AsSmall.{u + 1} 𝒜 ⥤ AsSmall.{u + 1} ℬ :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

/-- A natural isomorphism transported to the `AsSmall` categories. -/
def smallIso {F G : 𝒜 ⥤ ℬ} (e : F ≅ G) : smallFunctor F ≅ smallFunctor G :=
  Functor.isoWhiskerLeft AsSmall.down (Functor.isoWhiskerRight e AsSmall.up)

/-- The identity functor, transported. -/
def smallId : smallFunctor (𝟭 𝒜) ≅ 𝟭 (AsSmall.{u + 1} 𝒜) :=
  Iso.refl _

/-- Composition of functors, transported. -/
def smallComp (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) :
    smallFunctor (F ⋙ G) ≅ smallFunctor F ⋙ smallFunctor G :=
  Iso.refl _

end AsSmall

variable (k : Type u) [Field k]

/-- The category of finite `k`-schemes `Spec A`, `A` a finite-dimensional commutative
`k`-algebra: the opposite of the category of such algebras. -/
abbrev FiniteScheme : Type (u + 1) :=
  (ObjectProperty.FullSubcategory fun A : CommAlgCat.{u} k => Module.Finite k A)ᵒᵖ

variable {k}

/-- The comorphism `f^♯ : B → A` of `f : Spec A → Spec B`. -/
abbrev comorphism {X Y : FiniteScheme k} (f : X ⟶ Y) : Y.unop.obj →+* X.unop.obj :=
  f.unop.hom.hom.toRingHom

variable (k)

/-- Coherent duality for finite morphisms on finite `k`-schemes: `D(Spec A) = Mod_A` (made
small by `AsSmall`), `f_*` restriction of scalars along `f^♯ : B → A`, `f^! = Hom_B(A, -)` its
right adjoint, `ω_{Spec A} = Hom_k(A, k)`, and `f^! ω_{Spec B} ≅ ω_{Spec A}` by adjunction. -/
noncomputable def finiteCoherentDuality : ShearedIndCohFormalism.{u + 1} (FiniteScheme k) where
  D X := AsSmall.{u + 1} (ModuleCat.{u} X.unop.obj)
  upperShriek f := smallFunctor (ModuleCat.coextendScalars.{u} (comorphism f))
  pushStar f := smallFunctor (ModuleCat.restrictScalars.{u} (comorphism f))
  dualizing X := AsSmall.up.obj
    ((ModuleCat.coextendScalars.{u} (algebraMap k X.unop.obj)).obj (ModuleCat.of k k))
  upperShriekId _ := smallIso (coextendScalarsId' _ rfl) ≪≫ smallId
  upperShriekComp f g :=
    smallIso (coextendScalarsComp' (comorphism g) (comorphism f) _ rfl) ≪≫ smallComp _ _
  pushStarId _ := smallIso (ModuleCat.restrictScalarsId'.{u} _ rfl) ≪≫ smallId
  pushStarComp f g :=
    smallIso (ModuleCat.restrictScalarsComp'.{u} (comorphism g) (comorphism f) _ rfl) ≪≫
      smallComp _ _
  upperShriekDualizing {X Y} f := AsSmall.up.mapIso
    ((coextendScalarsComp' (algebraMap k Y.unop.obj) (comorphism f) (algebraMap k X.unop.obj)
      (RingHom.ext fun a => (f.unop.hom.hom.commutes a).symm)).app (ModuleCat.of k k)).symm

/-- Coherent duality for finite morphisms on finite `ℚ`-schemes (Grothendieck duality for
finite morphisms: `f^! = Hom_B(A, -)`, `f_*` restriction of scalars, `ω = Hom_ℚ(A, ℚ)`).
Original citation: Hartshorne, Algebraic Geometry; Hartshorne, Residues and Duality.
See more: Stacks Project, Tag 0AWZ. -/
noncomputable def finiteCoherentDualityRat : ShearedIndCohFormalism.{1} (FiniteScheme ℚ) :=
  finiteCoherentDuality ℚ

end MomentMapSanity
