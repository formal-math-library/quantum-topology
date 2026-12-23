import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Koszul
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits LaurentPolynomial

namespace KoszulSanity

/-- The one-object preadditive category whose endomorphism ring is `R`. -/
def OneObj (_R : Type) : Type := PUnit

instance (R : Type) [CommRing R] : Category (OneObj R) where
  Hom _ _ := R
  id _ := (1 : R)
  comp f g := (f * g : R)
  id_comp := fun {_ _} (f : R) => one_mul f
  comp_id := fun {_ _} (f : R) => mul_one f
  assoc := fun {_ _ _ _} (f g h : R) => mul_assoc f g h

instance (R : Type) [CommRing R] : Preadditive (OneObj R) where
  homGroup _ _ := inferInstanceAs (AddCommGroup R)
  add_comp := fun _ _ _ (f f' g : R) => add_mul f f' g
  comp_add := fun _ _ _ (f g g' : R) => mul_add f g g'

/-- A morphism of `OneObj R` as an element of `R`. -/
def OneObj.val {R : Type} [CommRing R] {X Y : OneObj R} (f : X ⟶ Y) : R := f

/-- The trivial twist on `OneObj ℚ` (every `{n}` is the identity). -/
def trivialTwist : ShiftMkCore (OneObj ℚ) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _

/-- `ℚ ⊆ ℚ[T, T⁻¹]` as a functor between the one-object categories. -/
noncomputable def laurentFunctor : OneObj ℚ ⥤ OneObj ℚ[T;T⁻¹] where
  obj _ := PUnit.unit
  map f := (C (OneObj.val f) : ℚ[T;T⁻¹])
  map_id _ := map_one (C : ℚ →+* ℚ[T;T⁻¹])
  map_comp f g := map_mul (C : ℚ →+* ℚ[T;T⁻¹]) (OneObj.val f) (OneObj.val g)

instance : laurentFunctor.Additive where
  map_add {_ _ f g} := map_add (C : ℚ →+* ℚ[T;T⁻¹]) (OneObj.val f) (OneObj.val g)

/-- `ζ_n`, multiplication by `Tⁿ`. -/
noncomputable def laurentζ (n : ℤ) :
    trivialTwist.F n ⋙ laurentFunctor ≅ laurentFunctor :=
  NatIso.ofComponents
    (fun _ => ⟨(T n : ℚ[T;T⁻¹]), (T (-n) : ℚ[T;T⁻¹]),
      show (T n : ℚ[T;T⁻¹]) * T (-n) = (1 : ℚ[T;T⁻¹]) by rw [← T_add, add_neg_cancel, T_zero],
      show (T (-n) : ℚ[T;T⁻¹]) * T n = (1 : ℚ[T;T⁻¹]) by rw [← T_add, neg_add_cancel, T_zero]⟩)
    (fun {_ _} f => show C (OneObj.val f) * T n = (T n : ℚ[T;T⁻¹]) * C (OneObj.val f) from
      mul_comm _ _)

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive C]
  [Preadditive D] {τ : ShiftMkCore C ℤ}

/-- Forgetting the grading, `ℚ ⊆ ℚ[T, T⁻¹]` with `ζ_n = Tⁿ`, is a degrading functor:
`⊕_n ℚ → ℚ[T, T⁻¹]`, `(c_n) ↦ Σ c_n Tⁿ`, is bijective. -/
theorem laurent_degrading :
    ∃ d : DegradingFunctor (OneObj ℚ) (OneObj ℚ[T;T⁻¹]) trivialTwist,
      d.functor = laurentFunctor :=
  ⟨{ functor := laurentFunctor
     commShiftIso := laurentζ
     commShiftIso_zero := fun _ => show (T 0 : ℚ[T;T⁻¹]) = C 1 by rw [T_zero, map_one]
     commShiftIso_add := fun a b _ =>
       show (T (a + b) : ℚ[T;T⁻¹]) = C 1 * (T b * T a) by rw [map_one, one_mul, T_add, mul_comm]
     bijective := fun X Y => by
       let e : (DirectSum ℤ fun n => X ⟶ (trivialTwist.F n).obj Y) ≃+
           (laurentFunctor.obj X ⟶ laurentFunctor.obj Y) :=
         (finsuppAddEquivDFinsupp (ι := ℤ) (M := ℚ)).symm.trans
           (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := ℤ)).symm
       have key : laurentFunctor.degradingMap trivialTwist laurentζ X Y = e.toAddMonoidHom := by
         refine DirectSum.addHom_ext fun n c => ?_
         rw [Functor.degradingMap, DirectSum.toAddMonoid_of]
         change C (OneObj.val c) * T n =
           AddMonoidAlgebra.ofCoeff (DFinsupp.toFinsupp (DFinsupp.single n (OneObj.val c)))
         rw [DFinsupp.toFinsupp_single, AddMonoidAlgebra.ofCoeff_single, single_eq_C_mul_T]
       rw [key]
       exact e.bijective }, rfl⟩

/-- Characterisation: a degrading functor is faithful (the degree-`0` part of the bijection). -/
theorem DegradingFunctor.map_injective (d : DegradingFunctor C D τ) {X Y : C} {f g : X ⟶ Y}
    (h : d.functor.map f = d.functor.map g) : f = g := by
  have key : ∀ u : X ⟶ Y, d.functor.degradingMap τ d.commShiftIso X Y (DirectSum.of
      (fun n : ℤ => X ⟶ (τ.F n).obj Y) 0 (u ≫ τ.zero.inv.app Y)) = d.functor.map u := by
    intro u
    simp only [Functor.degradingMap, DirectSum.toAddMonoid_of]
    change d.functor.map (u ≫ τ.zero.inv.app Y) ≫ (d.commShiftIso 0).hom.app Y = _
    rw [d.commShiftIso_zero, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg d.functor.map (Category.comp_id u)
  have hxy := DirectSum.of_injective (β := fun n : ℤ => X ⟶ (τ.F n).obj Y) 0
    ((d.bijective X Y).1 ((key f).trans (h.trans (key g).symm)))
  simpa only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id] using
    congrArg (· ≫ τ.zero.hom.app Y) hxy

/-- Non-instance: if `X ≠ 0` and `X ≅ X{1}`, no degrading functor is full (`f : X ⟶ X{1}` and
a degree-`0` preimage of `F f ≫ ζ_1` would be two elements of `⊕_n Hom(X, X{n})` with one image). -/
theorem DegradingFunctor.not_full_of_iso_shift (d : DegradingFunctor C D τ) (X : C)
    (e : X ≅ (τ.F 1).obj X) (hX : 𝟙 X ≠ 0) : ¬ d.functor.Full := by
  intro hF
  obtain ⟨h, hh⟩ := d.functor.map_surjective (X := X) (Y := (τ.F 0).obj X)
    (d.functor.map e.hom ≫ (d.commShiftIso 1).hom.app X ≫ (d.commShiftIso 0).inv.app X)
  have hval : d.functor.degradingMap τ d.commShiftIso X X
        (DirectSum.of (fun n : ℤ => X ⟶ (τ.F n).obj X) 0 h) =
      d.functor.degradingMap τ d.commShiftIso X X
        (DirectSum.of (fun n : ℤ => X ⟶ (τ.F n).obj X) 1 e.hom) := by
    simp only [Functor.degradingMap, DirectSum.toAddMonoid_of]
    change d.functor.map h ≫ (d.commShiftIso 0).hom.app X =
      d.functor.map e.hom ≫ (d.commShiftIso 1).hom.app X
    rw [hh]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h1 := congrArg (fun x : DirectSum ℤ (fun n => X ⟶ (τ.F n).obj X) => x 1)
    ((d.bijective X X).1 hval)
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ one_ne_zero] at h1
  exact hX (by rw [← e.hom_inv_id, ← h1, Limits.zero_comp])

/-- Characterisation: if `Hom(X, Y{n}) = 0` for every `n`, then `Hom(F X, F Y) = 0`
(surjectivity of the degrading map). -/
theorem DegradingFunctor.subsingleton_hom (d : DegradingFunctor C D τ) (X Y : C)
    (h : ∀ n : ℤ, Subsingleton (X ⟶ (τ.F n).obj Y)) :
    Subsingleton (d.functor.obj X ⟶ d.functor.obj Y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := (d.bijective X Y).2 a
  obtain ⟨y, rfl⟩ := (d.bijective X Y).2 b
  rw [DFinsupp.ext fun i => (h i).elim (x i) (y i)]

section Triangulated

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Characterisation: a triangulated degrading functor sends distinguished triangles to
distinguished triangles. -/
theorem TriangulatedDegradingFunctor.map_distinguished (d : TriangulatedDegradingFunctor C D τ)
    (T : Pretriangulated.Triangle C) (hT : T ∈ distTriang C) :
    d.functor.mapTriangle.obj T ∈ distTriang D :=
  d.functor.map_distinguished T hT

/-- Characterisation: for a triangulated degrading functor and every `m`,
`⊕_n Hom(X, (Y[m]){n}) → Hom(F X, (F Y)[m])`, `f ↦ F f ≫ ζ_n ≫ (F Y[m] ≅ (F Y)[m])`, is
bijective. -/
theorem TriangulatedDegradingFunctor.bijective_shift (d : TriangulatedDegradingFunctor C D τ)
    (X Y : C) (m : ℤ) :
    Function.Bijective
      fun f : DirectSum ℤ (fun n => X ⟶ (τ.F n).obj ((shiftFunctor C m).obj Y)) =>
      d.functor.degradingMap τ d.commShiftIso X ((shiftFunctor C m).obj Y) f ≫
        (d.functor.commShiftIso m).hom.app Y := by
  refine Function.Bijective.comp (g := fun a => a ≫ (d.functor.commShiftIso m).hom.app Y)
    ⟨fun a b h => (cancel_mono _).1 h, fun b => ⟨b ≫ (d.functor.commShiftIso m).inv.app Y, ?_⟩⟩
    (d.bijective X _)
  simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Characterisation: the degrading map of a triangulated degrading functor intertwines the
cohomological shift `[m]`: for `f : X ⟶ Y{n}`, the image of `f[m]` (read in `Hom(X[m], (Y[m]){n})`
through `{n}[m] ≅ [m]{n}`) is the image of `f` shifted by `[m]` and conjugated by
`F(−[m]) ≅ (F −)[m]`. This is the compatibility of each `ζ_n` with `[1]`. -/
theorem TriangulatedDegradingFunctor.degradingMap_shift (d : TriangulatedDegradingFunctor C D τ)
    (X Y : C) (n m : ℤ) (f : X ⟶ (τ.F n).obj Y) :
    d.functor.degradingMap τ d.commShiftIso ((shiftFunctor C m).obj X)
        ((shiftFunctor C m).obj Y)
        (DirectSum.of (fun k : ℤ => (shiftFunctor C m).obj X ⟶
            (τ.F k).obj ((shiftFunctor C m).obj Y)) n
          ((shiftFunctor C m).map f ≫
            (Functor.commShiftIso (τ.F n) (self := d.twistCommShift n) m).inv.app Y)) =
      (d.functor.commShiftIso m).hom.app X ≫
        (shiftFunctor D m).map (d.functor.degradingMap τ d.commShiftIso X Y
          (DirectSum.of (fun k : ℤ => X ⟶ (τ.F k).obj Y) n f)) ≫
        (d.functor.commShiftIso m).inv.app Y := by
  let := d.twistCommShift n
  have := d.commShiftIso_commShift n
  simp only [Functor.degradingMap, DirectSum.toAddMonoid_of]
  change d.functor.map ((shiftFunctor C m).map f ≫ ((τ.F n).commShiftIso m).inv.app Y) ≫
      (d.commShiftIso n).hom.app ((shiftFunctor C m).obj Y) =
    (d.functor.commShiftIso m).hom.app X ≫
      (shiftFunctor D m).map (d.functor.map f ≫ (d.commShiftIso n).hom.app Y) ≫
      (d.functor.commShiftIso m).inv.app Y
  rw [NatTrans.app_shift (d.commShiftIso n).hom m Y, Functor.commShiftIso_comp_hom_app]
  simp only [Functor.comp_obj, Functor.map_comp, Category.assoc,
    ← Functor.map_comp_assoc d.functor, Iso.inv_hom_id_app, Category.comp_id,
    Functor.commShiftIso_hom_naturality_assoc]

/-- The zero objects of `D`, as a property of objects. -/
def zeroObjects (D : Type u₂) [Category.{v₂} D] : ObjectProperty D := fun Y => IsZero Y

instance : (zeroObjects D).IsClosedUnderIsomorphisms where
  of_iso e h := IsZero.of_iso h e.symm

open ZeroObject in
instance : (zeroObjects D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, isZero_zero D⟩
  isStableUnderShiftBy n := { le_shift _ h := (shiftFunctor D n).map_isZero h }
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

/-- Characterisation (generation, AR4 §1.2 (i)): if every object of `C` is zero, then so is every
object of `D`. The essential image of `F` then consists of zero objects, and the zero objects form
an isomorphism-closed triangulated subcategory of `D`; by the field `generates` it is all of `D`. -/
theorem TriangulatedDegradingFunctor.isZero_of_forall_isZero
    (d : TriangulatedDegradingFunctor C D τ) (hC : ∀ X : C, IsZero X) (Y : D) : IsZero Y := by
  have h := d.generates (zeroObjects D) fun _ ⟨X, ⟨e⟩⟩ =>
    IsZero.of_iso (d.functor.map_isZero (hC X)) e.symm
  exact eq_top_iff.1 h Y trivial

end Triangulated

end KoszulSanity

noncomputable section

namespace KoszulSanity.GrVectModel

open CategoryTheory Limits DirectSum ZeroObject

/-- `ℤ`-graded `ℚ`-vector spaces, as functors out of the discrete category `ℤ`. -/
abbrev GrAll := Discrete ℤ ⥤ ModuleCat.{0} ℚ

/-- Finite support: only finitely many graded components are non-zero. -/
def finSupp : ObjectProperty GrAll := fun X => {i : ℤ | ¬ IsZero (X.obj ⟨i⟩)}.Finite

/-- Finitely supported `ℤ`-graded `ℚ`-vector spaces. -/
abbrev GrVect := finSupp.FullSubcategory

lemma finSupp_of_isLimit {J : Type} [SmallCategory J] {K : J ⥤ GrAll} {c : Cone K}
    (hc : IsLimit c) (s : Set ℤ) (hs : s.Finite)
    (hK : ∀ j, ∀ i ∉ s, IsZero ((K.obj j).obj ⟨i⟩)) : finSupp c.pt := by
  refine hs.subset fun i hi => ?_
  by_contra h
  refine hi ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (isLimitOfPreserves ((evaluation _ _).obj ⟨i⟩) hc).hom_ext fun j =>
    (hK j i h).eq_of_tgt _ _

lemma finSupp_of_isColimit {J : Type} [SmallCategory J] {K : J ⥤ GrAll} {c : Cocone K}
    (hc : IsColimit c) (s : Set ℤ) (hs : s.Finite)
    (hK : ∀ j, ∀ i ∉ s, IsZero ((K.obj j).obj ⟨i⟩)) : finSupp c.pt := by
  refine hs.subset fun i hi => ?_
  by_contra h
  refine hi ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (isColimitOfPreserves ((evaluation _ _).obj ⟨i⟩) hc).hom_ext fun j =>
    (hK j i h).eq_of_src _ _

lemma isZero_of_not_mem {X : GrAll} {i : ℤ} (hX : finSupp X) (h : i ∉ hX.toFinset) :
    IsZero (X.obj ⟨i⟩) := by
  by_contra h'
  exact h (hX.mem_toFinset.2 h')

instance : finSupp.ContainsZero where
  exists_zero := ⟨0, isZero_zero _, Set.finite_empty.subset fun _ hi =>
    hi (((isZero_zero GrAll).obj _))⟩

instance : finSupp.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    refine finSupp_of_isLimit hk _ (hX.union hY) fun j i hi => ?_
    rcases j with _ | _
    · exact not_not.1 fun h => hi (Or.inl h)
    · exact not_not.1 fun h => hi (Or.inr h)

instance : finSupp.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    refine finSupp_of_isColimit hk _ (hX.union hY) fun j i hi => ?_
    rcases j with _ | _
    · exact not_not.1 fun h => hi (Or.inl h)
    · exact not_not.1 fun h => hi (Or.inr h)

instance : finSupp.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro _ ⟨p⟩
    have := Fintype.ofFinite J
    refine finSupp_of_isLimit p.isLimit _ (Set.finite_iUnion fun j => p.prop_diag_obj j)
      fun j i hi => not_not.1 fun h => hi (Set.mem_iUnion.2 ⟨j, h⟩)⟩

example : Abelian GrVect := inferInstance

/-- The translation `i ↦ i + n` of `Discrete ℤ`. -/
def transl (n : ℤ) : Discrete ℤ ⥤ Discrete ℤ := Discrete.functor fun i => ⟨i + n⟩

lemma finSupp_transl (n : ℤ) {X : GrAll} (hX : finSupp X) : finSupp (transl n ⋙ X) :=
  hX.preimage (f := fun i : ℤ => i + n) (add_left_injective n).injOn

/-- The twist `⟨n⟩`: `(X⟨n⟩)ᵢ = X_{i+n}`. -/
def shiftF (n : ℤ) : GrVect ⥤ GrVect :=
  finSupp.lift (finSupp.ι ⋙ (Functor.whiskeringLeft _ _ _).obj (transl n)) fun X =>
    finSupp_transl n X.2

/-- The identification `X_a ≅ X_b` for `a = b`. -/
def reindexIso (X : GrVect) {a b : ℤ} (h : a = b) : X.obj.obj ⟨a⟩ ≅ X.obj.obj ⟨b⟩ :=
  eqToIso (congrArg (fun a => X.obj.obj ⟨a⟩) h)

@[reassoc]
lemma app_reindex {X Y : GrVect} (f : X ⟶ Y) {a b : ℤ} (h : a = b) :
    f.hom.app ⟨a⟩ ≫ (reindexIso Y h).hom = (reindexIso X h).hom ≫ f.hom.app ⟨b⟩ := by
  subst h
  simp [reindexIso]

@[simp]
lemma shiftF_map_hom_app (n : ℤ) {X Y : GrVect} (f : X ⟶ Y) (i : Discrete ℤ) :
    ((shiftF n).map f).hom.app i = f.hom.app ⟨i.as + n⟩ := rfl

@[simp]
lemma natIso_hom_app' {F G : GrAll} (f : ∀ i : Discrete ℤ, F.obj i ≅ G.obj i)
    (i : Discrete ℤ) : (Discrete.natIso f).hom.app i = (f i).hom := rfl

@[simp]
lemma natIso_inv_app' {F G : GrAll} (f : ∀ i : Discrete ℤ, F.obj i ≅ G.obj i)
    (i : Discrete ℤ) : (Discrete.natIso f).inv.app i = (f i).inv := rfl

lemma eqToHom_hom_app {X Y : GrVect} (h : X = Y) (i : Discrete ℤ) :
    (eqToHom h).hom.app i = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- `⟨0⟩ ≅ 𝟭`. -/
def shiftZero : shiftF 0 ≅ 𝟭 GrVect :=
  NatIso.ofComponents (fun X => finSupp.isoMk (Discrete.natIso fun i =>
    reindexIso X (add_zero i.as))) fun f =>
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => app_reindex f (add_zero _)))

/-- `⟨a + b⟩ ≅ ⟨a⟩ ⋙ ⟨b⟩`. -/
def shiftAdd (a b : ℤ) : shiftF (a + b) ≅ shiftF a ⋙ shiftF b :=
  NatIso.ofComponents (fun X => finSupp.isoMk (Discrete.natIso fun i =>
    reindexIso X (show i.as + (a + b) = i.as + b + a by ring))) fun f =>
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i =>
        app_reindex f (show i.as + (a + b) = i.as + b + a by ring)))

@[simp]
lemma shiftZero_hom_app (X : GrVect) (i : Discrete ℤ) :
    (shiftZero.hom.app X).hom.app i = (reindexIso X (add_zero i.as)).hom := rfl

@[simp]
lemma shiftZero_inv_app (X : GrVect) (i : Discrete ℤ) :
    (shiftZero.inv.app X).hom.app i = (reindexIso X (add_zero i.as)).inv := rfl

@[simp]
lemma shiftAdd_hom_app (a b : ℤ) (X : GrVect) (i : Discrete ℤ) :
    ((shiftAdd a b).hom.app X).hom.app i =
      (reindexIso X (show i.as + (a + b) = i.as + b + a by ring)).hom := rfl

/-- The regrading twist on finitely supported graded vector spaces (an explicit datum, not an
instance of `HasShift GrVect ℤ`). -/
def shiftCore : ShiftMkCore GrVect ℤ where
  F := shiftF
  zero := shiftZero
  add := shiftAdd
  assoc_hom_app := by
    intros
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i => ?_))
    simp only [shiftAdd_hom_app, shiftF_map_hom_app, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, reindexIso, eqToIso.hom, eqToHom_hom_app]
    erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
  zero_add_hom_app := by
    intros
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i => ?_))
    simp [reindexIso]
    erw [eqToHom_trans]
    rfl
  add_zero_hom_app := by
    intros
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i => ?_))
    simp [reindexIso]
    erw [eqToHom_trans]
    rfl

/-- The total space `X ↦ ⊕ᵢ Xᵢ` (forgetting the grading). -/
def totalFunctor : GrVect ⥤ ModuleCat.{0} ℚ where
  obj X := ModuleCat.of ℚ (⨁ i : ℤ, X.obj.obj ⟨i⟩)
  map f := ModuleCat.ofHom (DirectSum.lmap fun i => (f.hom.app ⟨i⟩).hom)
  map_id X := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    simp
  map_comp f g := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    simp

@[simp]
lemma totalFunctor_map_of {X Y : GrVect} (f : X ⟶ Y) (i : ℤ) (x : X.obj.obj ⟨i⟩) :
    (totalFunctor.map f).hom (of (fun k : ℤ => X.obj.obj ⟨k⟩) i x) =
      of (fun k : ℤ => Y.obj.obj ⟨k⟩) i ((f.hom.app ⟨i⟩).hom x) :=
  DirectSum.lmap_of (fun i => (f.hom.app ⟨i⟩).hom) i x

instance : totalFunctor.Additive where
  map_add {X Y f g} := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    change (totalFunctor.map (f + g)).hom (of (fun k : ℤ => X.obj.obj ⟨k⟩) i x) =
      (totalFunctor.map f).hom (of _ i x) + (totalFunctor.map g).hom (of _ i x)
    rw [totalFunctor_map_of, totalFunctor_map_of, totalFunctor_map_of]
    exact map_add (of (fun k : ℤ => Y.obj.obj ⟨k⟩) i) _ _

/-- `ζ_n : ⊕ᵢ X_{i+n} ≅ ⊕ᵢ Xᵢ`, `x ∈ X_{i+n}` in degree `i` ↦ `x` in degree `i + n`. -/
def zetaApp (n : ℤ) (X : GrVect) : totalFunctor.obj ((shiftF n).obj X) ≅ totalFunctor.obj X :=
  (LinearEquiv.toModuleIso (DirectSum.lequivCongrLeft ℚ (Equiv.addRight n).symm :
    (⨁ i : ℤ, X.obj.obj ⟨i⟩) ≃ₗ[ℚ] ⨁ k : ℤ, X.obj.obj ⟨k + n⟩)).symm

lemma zetaApp_of (n : ℤ) (X : GrVect) (i : ℤ) (x : X.obj.obj ⟨i + n⟩) :
    (zetaApp n X).hom.hom (of (fun k : ℤ => X.obj.obj ⟨k + n⟩) i x) =
      of (fun k : ℤ => X.obj.obj ⟨k⟩) (i + n) x := by
  apply (DirectSum.lequivCongrLeft ℚ (Equiv.addRight n).symm :
    (⨁ i : ℤ, X.obj.obj ⟨i⟩) ≃ₗ[ℚ] ⨁ k : ℤ, X.obj.obj ⟨k + n⟩).injective
  ext k
  erw [LinearEquiv.apply_symm_apply]
  rw [DirectSum.lequivCongrLeft_apply]
  change (of (fun k : ℤ => X.obj.obj ⟨k + n⟩) i x) k =
    (of (fun k : ℤ => X.obj.obj ⟨k⟩) (i + n) x) (k + n)
  by_cases h : k = i
  · subst h
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ (by omega)]

lemma of_reindex (X : GrVect) {a b : ℤ} (h : a = b) (x : X.obj.obj ⟨a⟩) :
    of (fun k : ℤ => X.obj.obj ⟨k⟩) a x =
      of (fun k : ℤ => X.obj.obj ⟨k⟩) b ((reindexIso X h).hom.hom x) := by
  subst h
  simp [reindexIso]

/-- `ζ_n : F ∘ ⟨n⟩ ≅ F`, natural in `X`. -/
def zeta (n : ℤ) : shiftCore.F n ⋙ totalFunctor ≅ totalFunctor :=
  NatIso.ofComponents (zetaApp n) fun {X Y} f => by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    exact ((congrArg (zetaApp n Y).hom.hom (totalFunctor_map_of ((shiftF n).map f) i x)).trans
      (zetaApp_of n Y i _)).trans ((congrArg (totalFunctor.map f).hom
        (zetaApp_of n X i x)).trans (totalFunctor_map_of f (i + n) x)).symm

lemma zeta_hom_app_of (n : ℤ) (X : GrVect) (i : ℤ) (x : X.obj.obj ⟨i + n⟩) :
    ((zeta n).hom.app X).hom (of (fun k : ℤ => X.obj.obj ⟨k + n⟩) i x) =
      of (fun k : ℤ => X.obj.obj ⟨k⟩) (i + n) x :=
  zetaApp_of n X i x

lemma degradingMap_of (X Y : GrVect) (n : ℤ) (f : X ⟶ (shiftCore.F n).obj Y) (i : ℤ)
    (x : X.obj.obj ⟨i⟩) :
    (totalFunctor.degradingMap shiftCore zeta X Y
        (of (fun m : ℤ => X ⟶ (shiftCore.F m).obj Y) n f)).hom
        (of (fun k : ℤ => X.obj.obj ⟨k⟩) i x) =
      of (fun k : ℤ => Y.obj.obj ⟨k⟩) (i + n) ((f.hom.app ⟨i⟩).hom x) := by
  rw [Functor.degradingMap, DirectSum.toAddMonoid_of]
  exact (congrArg ((zeta n).hom.app Y).hom (totalFunctor_map_of f i x)).trans
    (zeta_hom_app_of n Y i _)

lemma degradingMap_apply (X Y : GrVect) (g : ⨁ m : ℤ, (X ⟶ (shiftCore.F m).obj Y))
    (i n : ℤ) (x : X.obj.obj ⟨i⟩) :
    component ℚ ℤ (fun k : ℤ => Y.obj.obj ⟨k⟩) (i + n)
        ((totalFunctor.degradingMap shiftCore zeta X Y g).hom
          (of (fun k : ℤ => X.obj.obj ⟨k⟩) i x)) =
      ((g n).hom.app ⟨i⟩).hom x := by
  induction g using DirectSum.induction_on with
  | zero => exact map_zero _
  | of m f =>
    rw [degradingMap_of]
    by_cases h : m = n
    · subst h
      rw [DirectSum.of_eq_same]
      exact DirectSum.of_eq_same (β := fun k : ℤ => Y.obj.obj ⟨k⟩) (i + m) _
    · refine (DirectSum.of_eq_of_ne (β := fun k : ℤ => Y.obj.obj ⟨k⟩) (i + m) (i + n) _
        (by omega)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      rfl
  | add g₁ g₂ h₁ h₂ =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans ?_)
    · rw [map_add]
      exact map_add (component ℚ ℤ (fun k : ℤ => Y.obj.obj ⟨k⟩) (i + n)) _ _
    · rfl

/-- The homogeneous part of degree `n` of `φ : ⊕ᵢ Xᵢ ⟶ ⊕ⱼ Yⱼ`. -/
def homogPart {X Y : GrVect} (φ : totalFunctor.obj X ⟶ totalFunctor.obj Y) (n : ℤ) :
    X ⟶ (shiftCore.F n).obj Y :=
  ObjectProperty.homMk (Discrete.natTrans fun i => ModuleCat.ofHom
    ((DirectSum.component ℚ ℤ (fun k : ℤ => Y.obj.obj ⟨k⟩) (i.as + n)) ∘ₗ φ.hom ∘ₗ
      DirectSum.lof ℚ ℤ (fun k : ℤ => X.obj.obj ⟨k⟩) i.as))

lemma totalDegrading_bijective (X Y : GrVect) :
    Function.Bijective (totalFunctor.degradingMap shiftCore zeta X Y) := by
  refine ⟨fun g g' hgg => ?_, fun φ => ?_⟩
  · refine DFinsupp.ext fun n => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    exact (degradingMap_apply X Y g i.as n x).symm.trans
      ((congrArg (fun ψ : totalFunctor.obj X ⟶ totalFunctor.obj Y =>
        component ℚ ℤ (fun k : ℤ => Y.obj.obj ⟨k⟩) (i.as + n)
          (ψ.hom (of (fun k : ℤ => X.obj.obj ⟨k⟩) i.as x))) hgg).trans
        (degradingMap_apply X Y g' i.as n x))
  · let S : Finset ℤ := (Y.2.toFinset ×ˢ X.2.toFinset).image fun p => p.1 - p.2
    refine ⟨DFinsupp.mk S fun n => homogPart φ n.1, ?_⟩
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    refine DirectSum.ext_component ℚ fun j => ?_
    obtain ⟨n, rfl⟩ : ∃ n, j = i + n := ⟨j - i, by ring⟩
    refine (degradingMap_apply X Y _ i n x).trans ?_
    rw [DFinsupp.mk_apply]
    split_ifs with hn
    · rfl
    · by_cases hi : i ∈ X.2.toFinset
      · have hin : i + n ∉ Y.2.toFinset := fun h =>
          hn (Finset.mem_image.2 ⟨(i + n, i), Finset.mem_product.2 ⟨h, hi⟩, by ring⟩)
        exact (ModuleCat.subsingleton_of_isZero (isZero_of_not_mem Y.2 hin)).elim _ _
      · obtain rfl : x = 0 :=
          (ModuleCat.subsingleton_of_isZero (isZero_of_not_mem X.2 hi)).elim _ _
        simp only [map_zero]
        exact (map_zero (component ℚ ℤ (fun k : ℤ => Y.obj.obj ⟨k⟩) (i + n))).symm

/-- Standard example: the total space `X ↦ ⊕ᵢ Xᵢ` of finitely supported `ℤ`-graded
`ℚ`-vector spaces, with `ζ_n : ⊕ᵢ X_{i+n} ≅ ⊕ᵢ Xᵢ`, is a degrading functor for the regrading
twist. -/
def totalDegrading : DegradingFunctor GrVect (ModuleCat.{0} ℚ) shiftCore where
  functor := totalFunctor
  commShiftIso := zeta
  commShiftIso_zero X := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    exact (zeta_hom_app_of 0 X i x).trans ((of_reindex X (add_zero i) x).trans
      (totalFunctor_map_of (shiftZero.hom.app X) i x).symm)
  commShiftIso_add a b X := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    have h := (congrArg (fun v => ((zeta a).hom.app X).hom
        (((zeta b).hom.app ((shiftF a).obj X)).hom v))
        (totalFunctor_map_of ((shiftAdd a b).hom.app X) i x)).trans
      ((congrArg ((zeta a).hom.app X).hom (zeta_hom_app_of b ((shiftF a).obj X) i _)).trans
        (zeta_hom_app_of a X (i + b) _))
    exact (zeta_hom_app_of (a + b) X i x).trans
      ((of_reindex X (show i + (a + b) = i + b + a by ring) x).trans h.symm)
  bijective := totalDegrading_bijective

lemma totalFunctor_map_exact (S : ShortComplex GrVect) (hS : S.Exact) :
    (S.map totalFunctor).Exact := by
  have : PreservesFiniteLimits finSupp.ι :=
    ((Functor.preservesFiniteLimits_tfae finSupp.ι).out 2 3).1 finSupp.preservesKernels_ι
  have : PreservesFiniteColimits finSupp.ι :=
    ((Functor.preservesFiniteColimits_tfae finSupp.ι).out 2 3).1 finSupp.preservesCokernels_ι
  have hi : ∀ i : ℤ, (S.map (finSupp.ι ⋙ (evaluation _ _).obj ⟨i⟩)).Exact := fun i => by
    have : PreservesFiniteLimits ((evaluation (Discrete ℤ) (ModuleCat.{0} ℚ)).obj ⟨i⟩) :=
      inferInstance
    have : PreservesFiniteColimits ((evaluation (Discrete ℤ) (ModuleCat.{0} ℚ)).obj ⟨i⟩) :=
      inferInstance
    have : PreservesFiniteLimits (finSupp.ι ⋙ (evaluation _ (ModuleCat.{0} ℚ)).obj ⟨i⟩) :=
      comp_preservesFiniteLimits _ _
    have : PreservesFiniteColimits (finSupp.ι ⋙ (evaluation _ (ModuleCat.{0} ℚ)).obj ⟨i⟩) :=
      comp_preservesFiniteColimits _ _
    exact hS.map _
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  classical
  let x : ⨁ i : ℤ, S.X₂.obj.obj ⟨i⟩ := x₂
  let σ : ∀ i : ℤ, S.X₂.obj.obj ⟨i⟩ → S.X₁.obj.obj ⟨i⟩ := fun i a =>
    if h : a ≠ 0 ∧ ∃ y, (S.f.hom.app ⟨i⟩).hom y = a then h.2.choose else 0
  refine ⟨(DFinsupp.mapRange σ (fun i => by simp [σ]) x : ⨁ i : ℤ, S.X₁.obj.obj ⟨i⟩), ?_⟩
  refine DirectSum.ext_component ℚ fun i => ?_
  change (S.f.hom.app ⟨i⟩).hom (σ i (x i)) = x i
  by_cases h0 : x i = 0
  · rw [h0]
    simp [σ]
  · have hg : (S.g.hom.app ⟨i⟩).hom (x i) = 0 :=
      (congrArg (component ℚ ℤ (fun k : ℤ => S.X₃.obj.obj ⟨k⟩) i) hx₂).trans (map_zero _)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hi i) (x i) hg
    have h : x i ≠ 0 ∧ ∃ y, (S.f.hom.app ⟨i⟩).hom y = x i := ⟨h0, y, hy⟩
    simp only [σ, dif_pos h]
    exact h.2.choose_spec

end KoszulSanity.GrVectModel

end

noncomputable section

namespace KoszulSanity.TriModel

open CategoryTheory Limits ZeroObject KoszulSanity.GrVectModel

section Helpers

variable {V W E : Type*} [Category V] [Category W] [Category E] [Preadditive V] [Preadditive W]
  [Preadditive E]

local notation "q" => HomotopyCategory.quotient _ (ComplexShape.up ℤ)

/-- A natural isomorphism of additive functors induces one on homotopy categories. -/
def hIso {F G : V ⥤ W} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ≅ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Quotient.natIsoLift _ (NatIso.ofComponents
    (fun K => (HomotopyCategory.quotient W _).mapIso
      ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K)) fun {K L} f => by
        change (HomotopyCategory.quotient W _).map _ ≫ (HomotopyCategory.quotient W _).map _ =
          (HomotopyCategory.quotient W _).map _ ≫ (HomotopyCategory.quotient W _).map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((NatIso.mapHomologicalComplex e _).hom.naturality f))

@[simp]
lemma hIso_hom_app {F G : V ⥤ W} [F.Additive] [G.Additive] (e : F ≅ G)
    (X : HomotopyCategory V (ComplexShape.up ℤ)) :
    (hIso e).hom.app X = (HomotopyCategory.quotient W _).map
        ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app X.as) := rfl

@[simp]
lemma hIso_inv_app {F G : V ⥤ W} [F.Additive] [G.Additive] (e : F ≅ G)
    (X : HomotopyCategory V (ComplexShape.up ℤ)) :
    (hIso e).inv.app X = (HomotopyCategory.quotient W _).map
        ((NatTrans.mapHomologicalComplex e.inv (ComplexShape.up ℤ)).app X.as) := rfl

/-- `(F ⋙ G)` on homotopy categories is the composite. -/
def hComp (F : V ⥤ W) (G : W ⥤ E) [F.Additive] [G.Additive] :
    (F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Quotient.natIsoLift _ (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma hComp_hom_app (F : V ⥤ W) (G : W ⥤ E) [F.Additive] [G.Additive]
    (X : HomotopyCategory V (ComplexShape.up ℤ)) :
    (hComp F G).hom.app X = 𝟙 _ := rfl

/-- The identity functor on homotopy categories. -/
def hId : (𝟭 V).mapHomotopyCategory (ComplexShape.up ℤ) ≅ 𝟭 _ :=
  Quotient.natIsoLift _ (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma hId_hom_app (X : HomotopyCategory V (ComplexShape.up ℤ)) :
    (hId (V := V)).hom.app X = 𝟙 _ := rfl

@[simp]
lemma hId_inv_app (X : HomotopyCategory V (ComplexShape.up ℤ)) :
    (hId (V := V)).inv.app X = 𝟙 _ := rfl

/-- Compatibility with `[1]` of a natural transformation between functors out of a
homotopy category may be checked after precomposition with the quotient functor. -/
lemma commShift_of_whiskerLeft {F₁ F₂ : HomotopyCategory V (ComplexShape.up ℤ) ⥤ E}
    [HasZeroObject V] [HasBinaryBiproducts V] [HasShift E ℤ] [F₁.CommShift ℤ]
    [F₂.CommShift ℤ]
    (α : F₁ ⟶ F₂)
    [NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient V _) α) ℤ] :
    NatTrans.CommShift α ℤ where
  shift_comm a := by
    ext X
    obtain ⟨K, rfl⟩ := X.quotient_obj_surjective
    have h := NatTrans.shift_app_comm (Functor.whiskerLeft (HomotopyCategory.quotient V _) α) a K
    have hn := α.naturality (((HomotopyCategory.quotient V _).commShiftIso a).hom.app K)
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app,
      Category.assoc] at h
    rw [← reassoc_of% hn] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact (cancel_epi _).1 h

omit [Preadditive V] [Preadditive W] [Preadditive E] in
/-- Compatibility with `[1]` of a natural transformation may be checked after
whiskering with a faithful functor commuting with `[1]`. -/
lemma commShift_of_whiskerRight [HasShift V ℤ] [HasShift W ℤ] [HasShift E ℤ] {F₁ F₂ : V ⥤ W}
    [F₁.CommShift ℤ] [F₂.CommShift ℤ] (G : W ⥤ E) [G.Faithful] [G.CommShift ℤ] (α : F₁ ⟶ F₂)
    [NatTrans.CommShift (Functor.whiskerRight α G) ℤ] : NatTrans.CommShift α ℤ where
  shift_comm a := by
    ext X
    apply G.map_injective
    have h := NatTrans.shift_app_comm (Functor.whiskerRight α G) a X
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app,
      Category.assoc] at h
    rw [← Functor.commShiftIso_hom_naturality] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp]
    exact (cancel_mono _).1 (by simpa only [Category.assoc] using h)

end Helpers

/-- The homotopy category of cochain complexes of finitely supported graded vector spaces. -/
abbrev KG := HomotopyCategory GrVect (ComplexShape.up ℤ)

/-- The homotopy category of cochain complexes of `ℚ`-vector spaces. -/
abbrev KQ := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

instance (n : ℤ) : (shiftF n).Additive where
  map_add := rfl

/-- Bounded complexes: only finitely many non-zero terms. -/
def bdd : ObjectProperty KG := fun X =>
  ∃ a b : ℤ, ∀ k, (k < a ∨ b < k) → IsZero (X.as.X k)

instance : bdd.ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0,
    Functor.map_isZero _ (isZero_zero _),
    ⟨0, 0, fun k _ => Functor.map_isZero (HomologicalComplex.eval _ _ k) (isZero_zero _)⟩⟩

instance : bdd.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK := by
        obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        obtain ⟨a, b, h⟩ := hK
        exact ⟨a - n, b - n, fun k hk => h (k + n) (by omega)⟩ }

instance : bdd.IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨a₁, b₁, h₁⟩ := h₁
    obtain ⟨a₂, b₂, h₂⟩ := h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, ?_, ⟨Pretriangulated.Triangle.π₃.mapIso
      (Pretriangulated.isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    · refine ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun k hk => ?_⟩
      exact (CochainComplex.mappingCone.isZero_X_iff f k).2
        ⟨h₁ _ (by omega), h₂ _ (by omega)⟩
    · exact (Category.comp_id _).trans (hf.symm.trans (Category.id_comp _).symm)

instance : bdd.IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- The twist `{n}` on `K(GrVect)`: regrade every term. -/
abbrev ShK (n : ℤ) : KG ⥤ KG := (shiftF n).mapHomotopyCategory (ComplexShape.up ℤ)

/-- The twist of `K(GrVect)` as a `ShiftMkCore` (not the cohomological shift). -/
def twistK : ShiftMkCore KG ℤ where
  F := ShK
  zero := hIso shiftZero ≪≫ hId
  add a b := hIso (shiftAdd a b) ≪≫ hComp _ _
  assoc_hom_app a b c X := by
    have h : ((shiftF (a + b + c)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as =
        ((shiftF (a + (b + c))).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as := by
      rw [add_assoc]
    have e : ∀ p, (eqToHom p : (ShK (a + b + c)).obj X ⟶ (ShK (a + (b + c))).obj X) =
        (HomotopyCategory.quotient _ _).map (eqToHom h)  := fun _ => by
      rw [eqToHom_map]
      rfl
    rw [e]
    simp only [Iso.trans_hom, NatTrans.comp_app, hIso_hom_app, hComp_hom_app,
]
    erw [Category.comp_id, Functor.mapHomotopyCategory_map, Category.comp_id]
    refine ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
      (Eq.trans ?_ (((HomotopyCategory.quotient _ _).map_comp _ _).trans
        (congrArg _ ((HomotopyCategory.quotient _ _).map_comp _ _))).symm)
    congr 1
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    repeat erw [HomologicalComplex.comp_f]
    repeat erw [HomologicalComplex.id_f]
    erw [Category.comp_id, Category.comp_id, HomologicalComplex.eqToHom_f]
    exact shiftCore.assoc_hom_app a b c (X.as.X k)
  zero_add_hom_app n X := by
    have h : ((shiftF (0 + n)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as =
        ((shiftF n).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as := by
      rw [zero_add]
    have e : ∀ p, (eqToHom p : (ShK (0 + n)).obj X ⟶ (ShK n).obj X) =
        (HomotopyCategory.quotient _ _).map (eqToHom h) := fun _ => by
      rw [eqToHom_map]
      rfl
    rw [e]
    simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, hIso_hom_app, hComp_hom_app,
      hIso_inv_app, hId_inv_app]
    erw [Category.comp_id, Category.id_comp, Functor.mapHomotopyCategory_map]
    refine Eq.trans ?_ ((HomotopyCategory.quotient _ _).map_comp _ _)
    congr 1
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    repeat erw [HomologicalComplex.comp_f]
    erw [HomologicalComplex.eqToHom_f]
    exact shiftCore.zero_add_hom_app n (X.as.X k)
  add_zero_hom_app n X := by
    have h : ((shiftF (n + 0)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as =
        ((shiftF n).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.as := by
      rw [add_zero]
    have e : ∀ p, (eqToHom p : (ShK (n + 0)).obj X ⟶ (ShK n).obj X) =
        (HomotopyCategory.quotient _ _).map (eqToHom h) := fun _ => by
      rw [eqToHom_map]
      rfl
    rw [e]
    simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, hIso_hom_app, hComp_hom_app,
      hIso_inv_app, hId_inv_app]
    erw [Category.comp_id, Category.id_comp]
    refine Eq.trans ?_ ((HomotopyCategory.quotient _ _).map_comp _ _)
    congr 1
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    repeat erw [HomologicalComplex.comp_f]
    erw [HomologicalComplex.eqToHom_f]
    exact shiftCore.add_zero_hom_app n (X.as.X k)

/-- The total space of a complex of graded vector spaces, on homotopy categories. -/
abbrev TK : KG ⥤ KQ := totalFunctor.mapHomotopyCategory (ComplexShape.up ℤ)

/-- `ζ_n` degreewise, on cochain complexes. -/
def zetaChain (n : ℤ) :
    (shiftF n).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      totalFunctor.mapHomologicalComplex (ComplexShape.up ℤ) ≅
    totalFunctor.mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
    (fun k => (zeta n).app (K.X k)) (fun i j _ => ((zeta n).hom.naturality (K.d i j)).symm))
    (fun φ => HomologicalComplex.hom_ext _ _ fun k => (zeta n).hom.naturality (φ.f k))

@[simp]
lemma zetaChain_hom_app_f (n : ℤ) (K : CochainComplex GrVect ℤ) (k : ℤ) :
    ((zetaChain n).hom.app K).f k = (zeta n).hom.app (K.X k) := rfl

instance (n : ℤ) : NatTrans.CommShift (zetaChain n).hom ℤ where
  shift_comm a := by
    refine NatTrans.ext (funext fun K => HomologicalComplex.hom_ext _ _ fun k => ?_)
    simp [Functor.commShiftIso_comp_hom_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- `ζ_n : F ∘ {n} ≅ F` on `K(GrVect)`. -/
def zetaK (n : ℤ) : ShK n ⋙ TK ≅ TK :=
  Quotient.natIsoLift _ (NatIso.ofComponents
    (fun K => (HomotopyCategory.quotient _ _).mapIso ((zetaChain n).app K)) fun {K L} f => by
      change (HomotopyCategory.quotient _ _).map _ ≫ (HomotopyCategory.quotient _ _).map _ =
        (HomotopyCategory.quotient _ _).map _ ≫ (HomotopyCategory.quotient _ _).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ ((zetaChain n).hom.naturality f))

@[simp]
lemma zetaK_hom_app (n : ℤ) (X : KG) :
    (zetaK n).hom.app X = (HomotopyCategory.quotient _ _).map ((zetaChain n).hom.app X.as) :=
  rfl

lemma whiskerLeft_zetaK (n : ℤ) :
    Functor.whiskerLeft (HomotopyCategory.quotient _ _) (zetaK n).hom =
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((shiftF n).mapHomotopyCategoryFactors _).hom TK ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (totalFunctor.mapHomotopyCategoryFactors _).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (zetaChain n).hom (HomotopyCategory.quotient _ _) ≫
      (totalFunctor.mapHomotopyCategoryFactors _).inv := by
  ext K
  simp [Functor.mapHomotopyCategoryFactors]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

instance (n : ℤ) : NatTrans.CommShift (zetaK n).hom ℤ := by
  have : NatTrans.CommShift
      (Functor.whiskerLeft (HomotopyCategory.quotient GrVect _) (zetaK n).hom) ℤ := by
    rw [whiskerLeft_zetaK]
    infer_instance
  exact commShift_of_whiskerLeft _

/-- A twist preserved by a property of objects restricts to the full subcategory. -/
def transferCore {D : Type*} [Category D] (P : ObjectProperty D) (s : ShiftMkCore D ℤ)
    (h : ∀ n X, P X → P ((s.F n).obj X)) : ShiftMkCore P.FullSubcategory ℤ where
  F n := P.lift (P.ι ⋙ s.F n) fun X => h n _ X.2
  zero := NatIso.ofComponents (fun X => P.isoMk (s.zero.app X.obj)) fun f =>
    P.hom_ext (by simpa using s.zero.hom.naturality f.hom)
  add a b := NatIso.ofComponents (fun X => P.isoMk ((s.add a b).app X.obj)) fun f =>
    P.hom_ext (by simpa using (s.add a b).hom.naturality f.hom)
  assoc_hom_app a b c X := by
    have e : ∀ {Y Z : P.FullSubcategory} (p : Y = Z), (eqToHom p).hom = eqToHom (by rw [p]) := by
      rintro _ _ rfl
      rfl
    exact P.hom_ext ((s.assoc_hom_app a b c X.obj).trans
      (by simp only [ObjectProperty.FullSubcategory.comp_hom, e]; rfl))
  zero_add_hom_app n X := by
    have e : ∀ {Y Z : P.FullSubcategory} (p : Y = Z), (eqToHom p).hom = eqToHom (by rw [p]) := by
      rintro _ _ rfl
      rfl
    exact P.hom_ext ((s.zero_add_hom_app n X.obj).trans
      (by simp only [ObjectProperty.FullSubcategory.comp_hom, e]; rfl))
  add_zero_hom_app n X := by
    have e : ∀ {Y Z : P.FullSubcategory} (p : Y = Z), (eqToHom p).hom = eqToHom (by rw [p]) := by
      rintro _ _ rfl
      rfl
    exact P.hom_ext ((s.add_zero_hom_app n X.obj).trans
      (by simp only [ObjectProperty.FullSubcategory.comp_hom, e]; rfl))

lemma bdd_shK (n : ℤ) (X : KG) (h : bdd X) : bdd ((ShK n).obj X) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun k hk => (shiftF n).map_isZero (h k hk)⟩

/-- The homotopy category of bounded complexes of finitely supported graded `ℚ`-vector spaces
(a triangulated subcategory of `K(GrVect)`). -/
abbrev CB := bdd.FullSubcategory

/-- The twist `{n}` of `C`: regrade every term, `(X{n})ᵏᵢ = Xᵏ_{i+n}`. -/
def twist : ShiftMkCore CB ℤ := transferCore bdd twistK bdd_shK

/-- The total space `X ↦ ⊕ᵢ Xᵢ` degreewise, into the unbounded `K(ℚ)` (the functor `F`
of the model is its corestriction `FB` to `K^b(ℚ)`). -/
abbrev FC : CB ⥤ KQ := bdd.ι ⋙ TK

instance (n : ℤ) : (twist.F n).CommShift ℤ :=
  inferInstanceAs ((bdd.lift (bdd.ι ⋙ ShK n) fun X => bdd_shK n _ X.2).CommShift ℤ)

/-- `{n}` on `C` lifts `{n}` on `K(GrVect)`. -/
def liftIsoC (n : ℤ) : twist.F n ⋙ bdd.ι ≅ bdd.ι ⋙ ShK n :=
  bdd.liftCompιIso (bdd.ι ⋙ ShK n) fun X => bdd_shK n _ X.2

@[simp]
lemma liftIsoC_hom_app (n : ℤ) (X : CB) : (liftIsoC n).hom.app X = 𝟙 _ := rfl

instance (n : ℤ) : NatTrans.CommShift (liftIsoC n).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (bdd.liftCompιIso (bdd.ι ⋙ ShK n) fun X => bdd_shK n _ X.2).hom ℤ)

/-- `ζ_n : F ∘ {n} ≅ F` on `C`. -/
def zetaC (n : ℤ) : twist.F n ⋙ FC ≅ FC :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (liftIsoC n) TK ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft bdd.ι (zetaK n)

instance (n : ℤ) : NatTrans.CommShift (zetaC n).hom ℤ := by
  simp only [zetaC, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

lemma zetaC_hom_app (n : ℤ) (X : CB) :
    (zetaC n).hom.app X = (HomotopyCategory.quotient _ _).map ((zetaChain n).hom.app X.obj.as) := by
  simp [zetaC]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

def degEquiv (X Y : GrVect) :
    (DirectSum ℤ fun n => X ⟶ (shiftCore.F n).obj Y) ≃+
      (totalFunctor.obj X ⟶ totalFunctor.obj Y) :=
  AddEquiv.ofBijective (totalFunctor.degradingMap shiftCore zeta X Y)
    (totalDegrading_bijective X Y)

lemma degEquiv_of (X Y : GrVect) (n : ℤ) (f : X ⟶ (shiftCore.F n).obj Y) :
    degEquiv X Y (DirectSum.of (fun m => X ⟶ (shiftCore.F m).obj Y) n f) =
      totalFunctor.map f ≫ (zeta n).hom.app Y := by
  change totalFunctor.degradingMap shiftCore zeta X Y
    (DirectSum.of (fun m => X ⟶ (shiftCore.F m).obj Y) n f) = _
  rw [Functor.degradingMap, DirectSum.toAddMonoid_of]
  rfl

/-- The homogeneous part of degree `n` of `φ : ⊕ᵢ Xᵢ ⟶ ⊕ⱼ Yⱼ`. -/
def hp {X Y : GrVect} (φ : totalFunctor.obj X ⟶ totalFunctor.obj Y) (n : ℤ) :
    X ⟶ (shiftCore.F n).obj Y :=
  (degEquiv X Y).symm φ n

lemma hp_add {X Y : GrVect} (φ ψ : totalFunctor.obj X ⟶ totalFunctor.obj Y) (n : ℤ) :
    hp (φ + ψ) n = hp φ n + hp ψ n := by
  simp only [hp, map_add]
  rfl

lemma hp_zero {X Y : GrVect} (n : ℤ) :
    hp (0 : totalFunctor.obj X ⟶ totalFunctor.obj Y) n = 0 := by
  simp only [hp, map_zero]
  rfl

lemma degEquiv_comp_left {X' X Y : GrVect} (a : X' ⟶ X)
    (g : DirectSum ℤ fun n => X ⟶ (shiftCore.F n).obj Y) :
    degEquiv X' Y (DFinsupp.mapRange (fun _ f => a ≫ f) (fun _ => Limits.comp_zero) g) =
      totalFunctor.map a ≫ degEquiv X Y g := by
  induction g using DirectSum.induction_on with
  | zero => rw [DFinsupp.mapRange_zero, map_zero, map_zero, Limits.comp_zero]
  | of n f =>
    refine (congrArg (degEquiv X' Y) DFinsupp.mapRange_single).trans ?_
    refine (degEquiv_of X' Y n (a ≫ f)).trans ?_
    rw [degEquiv_of, Functor.map_comp, Category.assoc]
  | add g₁ g₂ h₁ h₂ =>
    rw [DFinsupp.mapRange_add _ _ (fun _ _ _ => Preadditive.comp_add _ _ _ _ _ _), map_add,
      map_add, h₁, h₂, Preadditive.comp_add]

lemma degEquiv_comp_right {X Y Y' : GrVect} (b : Y ⟶ Y')
    (g : DirectSum ℤ fun n => X ⟶ (shiftCore.F n).obj Y) :
    degEquiv X Y' (DFinsupp.mapRange (fun n f => f ≫ (shiftCore.F n).map b)
        (fun _ => Limits.zero_comp) g) = degEquiv X Y g ≫ totalFunctor.map b := by
  induction g using DirectSum.induction_on with
  | zero => rw [DFinsupp.mapRange_zero, map_zero, map_zero, Limits.zero_comp]
  | of n f =>
    refine (congrArg (degEquiv X Y') DFinsupp.mapRange_single).trans ?_
    refine (degEquiv_of X Y' n (f ≫ (shiftCore.F n).map b)).trans ?_
    rw [degEquiv_of, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ ((zeta n).hom.naturality b)
  | add g₁ g₂ h₁ h₂ =>
    rw [DFinsupp.mapRange_add _ _ (fun _ _ _ => Preadditive.add_comp _ _ _ _ _ _), map_add,
      map_add, h₁, h₂, Preadditive.add_comp]

lemma hp_comp_left {X' X Y : GrVect} (a : X' ⟶ X) (φ : totalFunctor.obj X ⟶ totalFunctor.obj Y)
    (n : ℤ) : hp (totalFunctor.map a ≫ φ) n = a ≫ hp φ n := by
  have h := degEquiv_comp_left a ((degEquiv X Y).symm φ)
  rw [AddEquiv.apply_symm_apply] at h
  unfold hp
  rw [← h, AddEquiv.symm_apply_apply]
  rfl

lemma hp_comp_right {X Y Y' : GrVect} (φ : totalFunctor.obj X ⟶ totalFunctor.obj Y)
    (b : Y ⟶ Y') (n : ℤ) :
    hp (φ ≫ totalFunctor.map b) n = hp φ n ≫ (shiftCore.F n).map b := by
  have h := degEquiv_comp_right b ((degEquiv X Y).symm φ)
  rw [AddEquiv.apply_symm_apply] at h
  unfold hp
  rw [← h, AddEquiv.symm_apply_apply]
  rfl

lemma sum_of_apply {β : ℤ → Type*} [∀ n, AddCommGroup (β n)] (y : ∀ n, β n)
    (S : Finset ℤ)
    (m : ℤ) : (∑ n ∈ S, DirectSum.of β n (y n)) m = if m ∈ S then y m else 0 := by
  classical
  rw [DFinsupp.finsetSum_apply]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · exact DirectSum.of_eq_same _ _
    · exact fun n _ hn => DirectSum.of_eq_of_ne _ _ _ hn.symm
    · exact fun h => (h hm).elim
  · refine Finset.sum_eq_zero fun n hn => DirectSum.of_eq_of_ne _ _ _ ?_
    rintro rfl
    exact hm hn

lemma sum_of_eq {β : ℤ → Type*} [∀ n, AddCommGroup (β n)] (x : DirectSum ℤ β)
    (S : Finset ℤ)
    (hS : ∀ n, x n ≠ 0 → n ∈ S) : ∑ n ∈ S, DirectSum.of β n (x n) = x := by
  classical
  refine DFinsupp.ext fun m => ?_
  rw [sum_of_apply]
  split_ifs with hm
  · rfl
  · exact (not_not.1 fun h => hm (hS m h)).symm

/-- The homogeneous part of degree `n` of a chain map `⊕ᵢ Kᵢ ⟶ ⊕ⱼ Lⱼ`. -/
def hpC {K L : CochainComplex GrVect ℤ}
    (φ : (totalFunctor.mapHomologicalComplex _).obj K ⟶
      (totalFunctor.mapHomologicalComplex _).obj L) (n : ℤ) :
    K ⟶ ((shiftF n).mapHomologicalComplex _).obj L where
  f k := hp (φ.f k) n
  comm' i j _ := by
    have h := φ.comm i j
    change φ.f i ≫ totalFunctor.map (L.d i j) = totalFunctor.map (K.d i j) ≫ φ.f j at h
    exact (hp_comp_right (φ.f i) (L.d i j) n).symm.trans
      ((congrArg (fun ψ => hp ψ n) h).trans (hp_comp_left (K.d i j) (φ.f j) n))

lemma chain_sum_f {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} {ι : Type} (S : Finset ι)
    (c : ι → (K ⟶ L)) (k : ℤ) : (∑ n ∈ S, c n).f k = ∑ n ∈ S, (c n).f k :=
  (HomologicalComplex.eval _ (ComplexShape.up ℤ) k).map_sum c S

lemma degradingMap_of_C (X Y : CB) (n : ℤ) (f : X ⟶ (twist.F n).obj Y) :
    FC.degradingMap twist zetaC X Y (DirectSum.of _ n f) = FC.map f ≫ (zetaC n).hom.app Y :=
  DirectSum.toAddMonoid_of _ _ _

/-- A morphism `X ⟶ Y{n}` of `C` from a chain map. -/
def homC {X Y : CB} {n : ℤ} (c : X.obj.as ⟶ ((shiftF n).mapHomologicalComplex _).obj Y.obj.as) :
    X ⟶ (twist.F n).obj Y :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map c)

lemma degradingMap_homC (X Y : CB) (n : ℤ)
    (c : X.obj.as ⟶ ((shiftF n).mapHomologicalComplex _).obj Y.obj.as) :
    FC.degradingMap twist zetaC X Y (DirectSum.of _ n (homC c)) =
      (HomotopyCategory.quotient _ _).map
        ((totalFunctor.mapHomologicalComplex _).map c ≫ (zetaChain n).hom.app Y.obj.as) := by
  rw [degradingMap_of_C, zetaC_hom_app, Functor.map_comp]
  rfl

lemma hp_degEquiv {X Y : GrVect} (x : DirectSum ℤ fun n => X ⟶ (shiftCore.F n).obj Y)
    (n : ℤ) : hp (degEquiv X Y x) n = x n := by
  simp only [hp, AddEquiv.symm_apply_apply]

/-- The homogeneous parts of a null-homotopy are null-homotopies. -/
def hpHomotopy {K L : CochainComplex GrVect ℤ}
    {φ : (totalFunctor.mapHomologicalComplex _).obj K ⟶
      (totalFunctor.mapHomologicalComplex _).obj L}
    (h : Homotopy φ 0) (n : ℤ) : Homotopy (hpC φ n) 0 where
  hom i j := hp (h.hom i j) n
  zero i j hij := by rw [h.zero i j hij]; exact hp_zero n
  comm i := by
    have e := h.comm i
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, HomologicalComplex.zero_f,
      add_zero] at e ⊢
    change hp (φ.f i) n = _
    refine (congrArg (fun ψ : totalFunctor.obj (K.X i) ⟶ totalFunctor.obj (L.X i) => hp ψ n)
      e).trans ((hp_add _ _ n).trans ?_)
    exact congrArg₂ (· + ·) (hp_comp_left (K.d _ _) _ n) (hp_comp_right _ (L.d _ _) n)

lemma sumChain_f {K L : CochainComplex GrVect ℤ} (S : Finset ℤ)
    (c : ∀ n, K ⟶ ((shiftF n).mapHomologicalComplex _).obj L) (k : ℤ) :
    (∑ n ∈ S, (totalFunctor.mapHomologicalComplex _).map (c n) ≫
      (zetaChain n).hom.app L).f k =
      degEquiv (K.X k) (L.X k)
        (∑ n ∈ S, DirectSum.of (fun m => K.X k ⟶ (shiftCore.F m).obj (L.X k)) n
          ((c n).f k : K.X k ⟶ (shiftCore.F n).obj (L.X k))) := by
  rw [chain_sum_f, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact (degEquiv_of _ _ n _).symm

lemma hpC_sum {K L : CochainComplex GrVect ℤ} (S : Finset ℤ)
    (c : ∀ n, K ⟶ ((shiftF n).mapHomologicalComplex _).obj L) (m : ℤ) :
    hpC (∑ n ∈ S, (totalFunctor.mapHomologicalComplex _).map (c n) ≫
      (zetaChain n).hom.app L) m = if m ∈ S then c m else 0 := by
  refine HomologicalComplex.hom_ext _ _ fun k => ?_
  refine (congrArg (fun ψ : totalFunctor.obj (K.X k) ⟶ totalFunctor.obj (L.X k) => hp ψ m)
    (sumChain_f S c k)).trans ?_
  rw [hp_degEquiv]
  refine (sum_of_apply (β := fun m => K.X k ⟶ (shiftCore.F m).obj (L.X k))
    (fun n => ((c n).f k : K.X k ⟶ (shiftCore.F n).obj (L.X k))) S m).trans ?_
  by_cases hm : m ∈ S <;> simp only [hm, if_true, if_false, HomologicalComplex.zero_f] <;> rfl

lemma degradingMap_sum (X Y : CB) (S : Finset ℤ)
    (c : ∀ n, X.obj.as ⟶ ((shiftF n).mapHomologicalComplex _).obj Y.obj.as) :
    FC.degradingMap twist zetaC X Y (∑ n ∈ S, DirectSum.of _ n (homC (c n))) =
      (HomotopyCategory.quotient _ _).map (∑ n ∈ S,
        (totalFunctor.mapHomologicalComplex _).map (c n) ≫ (zetaChain n).hom.app Y.obj.as) := by
  rw [map_sum, Functor.map_sum]
  exact Finset.sum_congr rfl fun n _ => degradingMap_homC X Y n (c n)

lemma triDegrading_bijective (X Y : CB) :
    Function.Bijective (FC.degradingMap twist zetaC X Y) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun g hg => ?_, fun ψ => ?_⟩
  · have hc : ∀ n, ∃ c : X.obj.as ⟶ ((shiftF n).mapHomologicalComplex _).obj Y.obj.as,
        homC c = g n := fun n => by
      obtain ⟨c, hc⟩ := (HomotopyCategory.quotient _ _).map_surjective (g n).hom
      exact ⟨c, ObjectProperty.hom_ext _ hc⟩
    choose c hc using hc
    have hgs : g = ∑ n ∈ g.support, DirectSum.of _ n (homC (c n)) := by
      exact (sum_of_eq g g.support fun n hn => DFinsupp.mem_support_iff.2 hn).symm.trans
        (Finset.sum_congr rfl fun n _ => by rw [hc n])
    rw [hgs, degradingMap_sum] at hg
    obtain ⟨h⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).1 hg
    refine DFinsupp.ext fun m => ?_
    by_cases hm : m ∈ g.support
    · have h' := hpHomotopy h m
      rw [hpC_sum, if_pos hm] at h'
      rw [← hc m]
      refine ObjectProperty.hom_ext _ ?_
      exact (HomotopyCategory.eq_of_homotopy _ _ h').trans (Functor.map_zero _ _ _)
    · exact DFinsupp.notMem_support_iff.1 hm
  · obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective ψ
    obtain ⟨a, b, hab⟩ := X.2
    let S : Finset ℤ := (Finset.Icc a b).biUnion fun k =>
      ((degEquiv (X.obj.as.X k) (Y.obj.as.X k)).symm (φ.f k)).support
    refine ⟨∑ n ∈ S, DirectSum.of _ n (homC (hpC φ n)), ?_⟩
    rw [degradingMap_sum]
    congr 1
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    refine (sumChain_f (K := X.obj.as) (L := Y.obj.as) S (fun n => hpC φ n) k).trans ?_
    conv_rhs => rw [← AddEquiv.apply_symm_apply (degEquiv (X.obj.as.X k) (Y.obj.as.X k)) (φ.f k)]
    congr 1
    refine sum_of_eq _ S fun n hn => ?_
    by_cases hk : k ∈ Finset.Icc a b
    · exact Finset.mem_biUnion.2 ⟨k, hk, DFinsupp.mem_support_iff.2 hn⟩
    · exfalso
      refine hn ((hab k ?_).eq_of_src _ _)
      rw [Finset.mem_Icc] at hk
      omega

lemma zetaC_zero (X : CB) : (zetaC 0).hom.app X = FC.map (twist.zero.hom.app X) := by
  rw [zetaC_hom_app]
  change _ = TK.map ((hIso shiftZero ≪≫ hId).hom.app X.obj)
  simp only [Iso.trans_hom, NatTrans.comp_app, hIso_hom_app, hId_hom_app]
  erw [Category.comp_id, Functor.mapHomotopyCategory_map]
  congr 1
  refine HomologicalComplex.hom_ext _ _ fun k => ?_
  exact totalDegrading.commShiftIso_zero (X.obj.as.X k)

lemma zetaC_add (a b : ℤ) (X : CB) :
    (zetaC (a + b)).hom.app X = FC.map ((twist.add a b).hom.app X) ≫
      (zetaC b).hom.app ((twist.F a).obj X) ≫ (zetaC a).hom.app X := by
  rw [zetaC_hom_app, zetaC_hom_app, zetaC_hom_app]
  change _ = TK.map ((hIso (shiftAdd a b) ≪≫ hComp _ _).hom.app X.obj) ≫ _ ≫ _
  simp only [Iso.trans_hom, NatTrans.comp_app, hIso_hom_app, hComp_hom_app]
  erw [Category.comp_id, Functor.mapHomotopyCategory_map]
  refine Eq.trans ?_ (((HomotopyCategory.quotient _ _).map_comp _ _).trans
    (congrArg _ ((HomotopyCategory.quotient _ _).map_comp _ _))).symm
  congr 1
  refine HomologicalComplex.hom_ext _ _ fun k => ?_
  repeat erw [HomologicalComplex.comp_f]
  exact totalDegrading.commShiftIso_add a b (X.obj.as.X k)

/-- Bounded complexes of `ℚ`-vector spaces: only finitely many non-zero terms. -/
def bddQ : ObjectProperty KQ := fun X =>
  ∃ a b : ℤ, ∀ k, (k < a ∨ b < k) → IsZero (X.as.X k)

instance : bddQ.ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0,
    Functor.map_isZero _ (isZero_zero _),
    ⟨0, 0, fun k _ => Functor.map_isZero (HomologicalComplex.eval _ _ k) (isZero_zero _)⟩⟩

instance : bddQ.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK := by
        obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        obtain ⟨a, b, h⟩ := hK
        exact ⟨a - n, b - n, fun k hk => h (k + n) (by omega)⟩ }

instance : bddQ.IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨a₁, b₁, h₁⟩ := h₁
    obtain ⟨a₂, b₂, h₂⟩ := h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ :=
      (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, ?_, ⟨Pretriangulated.Triangle.π₃.mapIso
      (Pretriangulated.isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    · refine ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun k hk => ?_⟩
      exact (CochainComplex.mappingCone.isZero_X_iff f k).2
        ⟨h₁ _ (by omega), h₂ _ (by omega)⟩
    · exact (Category.comp_id _).trans (hf.symm.trans (Category.id_comp _).symm)

instance : bddQ.IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

/-- The bounded homotopy category `K^b(ℚ)`: the full subcategory of `K(ℚ)` on bounded complexes
(a triangulated subcategory). -/
abbrev KbQ := bddQ.FullSubcategory

lemma bddQ_FC (X : CB) : bddQ (FC.obj X) := by
  obtain ⟨a, b, h⟩ := X.2
  exact ⟨a, b, fun k hk => totalFunctor.map_isZero (h k hk)⟩

/-- The functor `F : C ⥤ K^b(ℚ)`: the total space `X ↦ ⊕ᵢ Xᵢ` degreewise. -/
abbrev FB : CB ⥤ KbQ := bddQ.lift FC bddQ_FC

/-- `ζ_n : F ∘ {n} ≅ F` into `K^b(ℚ)`. -/
def zetaB (n : ℤ) : twist.F n ⋙ FB ≅ FB :=
  NatIso.ofComponents (fun X => bddQ.isoMk ((zetaC n).app X)) fun f =>
    ObjectProperty.hom_ext _ ((zetaC n).hom.naturality f)

lemma whiskerRight_zetaB (n : ℤ) :
    Functor.whiskerRight (zetaB n).hom bddQ.ι =
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (twist.F n) (bddQ.liftCompιIso FC bddQ_FC).hom ≫
      (zetaC n).hom ≫ (bddQ.liftCompιIso FC bddQ_FC).inv := by
  ext X
  simp [zetaB, ObjectProperty.liftCompιIso]

instance (n : ℤ) : NatTrans.CommShift (zetaB n).hom ℤ := by
  have : NatTrans.CommShift (Functor.whiskerRight (zetaB n).hom bddQ.ι) ℤ := by
    rw [whiskerRight_zetaB]
    infer_instance
  exact commShift_of_whiskerRight bddQ.ι _

lemma ι_degradingMap (X Y : CB) (g : DirectSum ℤ fun n => X ⟶ (twist.F n).obj Y) :
    bddQ.ι.map (FB.degradingMap twist zetaB X Y g) = FC.degradingMap twist zetaC X Y g := by
  induction g using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, Functor.map_zero]
  | of n f =>
    rw [Functor.degradingMap, Functor.degradingMap, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of]
    rfl
  | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, Functor.map_add, h₁, h₂]

lemma triB_bijective (X Y : CB) : Function.Bijective (FB.degradingMap twist zetaB X Y) := by
  have key : (bddQ.ι.map : (FB.obj X ⟶ FB.obj Y) → _) ∘ FB.degradingMap twist zetaB X Y =
      FC.degradingMap twist zetaC X Y := funext (ι_degradingMap X Y)
  refine ((bddQ.fullyFaithfulι.map_bijective _ _).of_comp_iff' _).1 ?_
  rw [key]
  exact triDegrading_bijective X Y

/-- The part of `V` in grading degree `i` of `V` placed in degree `0`: all of `V` for
`i = 0`, and `0` otherwise. -/
def sub0 (V : ModuleCat.{0} ℚ) (i : ℤ) : Submodule ℚ V := if i = 0 then ⊤ else ⊥

lemma sub0_map {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) (i : ℤ) :
    ∀ x ∈ sub0 V i, f.hom x ∈ sub0 W i := by
  intro x hx
  unfold sub0 at hx ⊢
  split_ifs at hx ⊢
  · exact Submodule.mem_top
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

lemma mem_sub0_zero (V : ModuleCat.{0} ℚ) (v : V) : v ∈ sub0 V 0 := by
  simp [sub0]

/-- `V` placed in grading degree `0`, as a graded vector space. -/
def deg0All : ModuleCat.{0} ℚ ⥤ GrAll where
  obj V := Discrete.functor fun i => ModuleCat.of ℚ (sub0 V i)
  map f := Discrete.natTrans fun i => ModuleCat.ofHom (f.hom.restrict (sub0_map f i.as))
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- `V` placed in grading degree `0`, a finitely supported graded vector space. -/
def deg0 : ModuleCat.{0} ℚ ⥤ GrVect :=
  finSupp.lift deg0All fun V => (Set.finite_singleton (0 : ℤ)).subset fun i hi => by
    by_contra h
    refine hi ?_
    change IsZero (ModuleCat.of ℚ (sub0 V i))
    rw [sub0, if_neg (Set.mem_singleton_iff.not.1 h)]
    exact ModuleCat.isZero_of_subsingleton _

instance : deg0.Additive where
  map_add := by
    intros
    ext
    rfl

lemma lof_sub0 (V : ModuleCat.{0} ℚ) (i : ℤ) (x : V) (hx : x ∈ sub0 V i) :
    DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) i ⟨x, hx⟩ =
      DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) 0 ⟨x, mem_sub0_zero V x⟩ := by
  by_cases hi : i = 0
  · subst hi
    rfl
  · have hx0 : x = 0 := by
      unfold sub0 at hx
      rw [if_neg hi, Submodule.mem_bot] at hx
      exact hx
    subst hx0
    exact (map_zero _).trans (map_zero _).symm

/-- The total space of `V` placed in grading degree `0` is `V`. -/
def deg0Total (V : ModuleCat.{0} ℚ) : totalFunctor.obj (deg0.obj V) ≅ V where
  hom := ModuleCat.ofHom (DirectSum.toModule ℚ ℤ V fun i => (sub0 V i).subtype)
  inv := ModuleCat.ofHom (DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) 0 ∘ₗ
    LinearMap.codRestrict (sub0 V 0) LinearMap.id (mem_sub0_zero V))
  hom_inv_id := by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    obtain ⟨x, hx⟩ := x
    change DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) 0 ⟨DirectSum.toModule ℚ ℤ V
      (fun i => (sub0 V i).subtype) (DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) i ⟨x, hx⟩), _⟩ =
        DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) i ⟨x, hx⟩
    rw [lof_sub0 V i x hx]
    congr 1
    exact Subtype.ext (DirectSum.toModule_lof ℚ 0 _)
  inv_hom_id := by
    ext v
    change DirectSum.toModule ℚ ℤ V (fun i => (sub0 V i).subtype)
      (DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) 0 ⟨v, mem_sub0_zero V v⟩) = v
    exact DirectSum.toModule_lof ℚ 0 _

/-- `deg0Total` is natural. -/
def deg0TotalIso : deg0 ⋙ totalFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents deg0Total fun {V W} f => by
    ext : 1
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    simp only [deg0Total, totalFunctor, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
      Functor.id_map, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, DirectSum.lmap_lof]
    change DirectSum.toModule ℚ ℤ W (fun i => (sub0 W i).subtype)
        (DirectSum.lof ℚ ℤ (fun i => ↥(sub0 W i)) i (f.hom.restrict (sub0_map f i) x)) =
      f.hom (DirectSum.toModule ℚ ℤ V (fun i => (sub0 V i).subtype)
        (DirectSum.lof ℚ ℤ (fun i => ↥(sub0 V i)) i x))
    rw [DirectSum.toModule_lof]
    exact (congrArg f.hom (DirectSum.toModule_lof (R := ℚ) (M := fun i => ↥(sub0 V i)) (N := V)
      (φ := fun i => (sub0 V i).subtype) (i := i) (x := x))).symm

/-- `F : C ⥤ K^b(ℚ)` is essentially surjective: a bounded complex of `ℚ`-vector spaces is the
total space of the same complex with every term placed in grading degree `0`. -/
lemma FB_essImage (Y : KbQ) : FB.essImage Y := by
  let L := Y.obj.as
  let K := (deg0.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  have hK : bdd ((HomotopyCategory.quotient _ _).obj K) := by
    obtain ⟨a, b, h⟩ := Y.2
    exact ⟨a, b, fun k hk => deg0.map_isZero (h k hk)⟩
  let e : (totalFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L :=
    HomologicalComplex.Hom.isoOfComponents (fun k => deg0TotalIso.app (L.X k))
      fun i j _ => (deg0TotalIso.hom.naturality (L.d i j)).symm
  exact ⟨⟨(HomotopyCategory.quotient _ _).obj K, hK⟩,
    ⟨bddQ.isoMk ((HomotopyCategory.quotient _ _).mapIso e)⟩⟩

/-- Standard example: bounded complexes of finitely supported `ℤ`-graded `ℚ`-vector spaces up to
homotopy, with the regrading twist, and the total space into `K^b(ℚ)`: `F` is triangulated,
commutes with `[1]`, `⊕_n Hom(X, Y{n}) ≅ Hom(F X, F Y)`, and `F` is essentially surjective, so its
image generates `K^b(ℚ)`. -/
def triDegrading : TriangulatedDegradingFunctor CB KbQ twist where
  functor := FB
  commShiftIso := zetaB
  commShiftIso_zero X := ObjectProperty.hom_ext _ (zetaC_zero X)
  commShiftIso_add a b X := ObjectProperty.hom_ext _ (zetaC_add a b X)
  bijective := triB_bijective
  commShiftIso_commShift _ := inferInstance
  generates _ _ _ h := eq_top_iff.2 fun Y _ => h _ (FB_essImage Y)

end KoszulSanity.TriModel

end

namespace KoszulSanity

open TriModel in
/-- Bounded complexes of finitely supported `ℤ`-graded `ℚ`-vector spaces up to homotopy,
with the regrading twist and the degreewise total space into `K^b(ℚ)`, form a triangulated
degrading functor (the standard model; the AR4 functor is the same structure for `{1} = ⟨1⟩[1]`).
-/
theorem triModel_triangulatedDegrading :
    ∃ d : TriangulatedDegradingFunctor CB KbQ twist, d.functor = FB :=
  ⟨triDegrading, rfl⟩

end KoszulSanity

namespace KoszulSanity

section Grading

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D] {τ : ShiftMkCore C ℤ}

/-- Characterisation: the functor of a graded version preserves monomorphisms (left exactness). -/
theorem GradedVersion.map_mono (G : GradedVersion.{w} C D τ) {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (G.functor.map f) :=
  inferInstance

/-- Characterisation: the functor of a graded version preserves epimorphisms (right exactness). -/
theorem GradedVersion.map_epi (G : GradedVersion.{w} C D τ) {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (G.functor.map f) :=
  inferInstance

/-- Degenerate case: the functor of a graded version is faithful (the summand `n = 0`). -/
theorem GradedVersion.faithful (G : GradedVersion.{w} C D τ) : G.functor.Faithful :=
  ⟨fun h => DegradingFunctor.map_injective G.toDegradingFunctor h⟩

/-- Degenerate case (non-instance): if `X ≠ 0` and `X ≅ X{1}`, the functor of a graded version
is not full. -/
theorem GradedVersion.not_full_of_iso_shift (G : GradedVersion.{w} C D τ) (X : C)
    (e : X ≅ (τ.F 1).obj X) (hX : 𝟙 X ≠ 0) : ¬ G.functor.Full :=
  DegradingFunctor.not_full_of_iso_shift G.toDegradingFunctor X e hX

/-- Non-instance (AR4 Def. 11.5, simples in the image): if every object of `C` is zero, then
`D` has no simple object. A simple `S` would be `F X` for a zero `X`, hence zero. -/
theorem GradedVersion.not_simple_of_forall_isZero (G : GradedVersion.{w} C D τ)
    (hC : ∀ X : C, IsZero X) (S : D) : ¬ Simple S := fun hS => by
  obtain ⟨X, ⟨e⟩⟩ := G.essImage_simple S hS
  exact Simple.not_isZero S (IsZero.of_iso (G.functor.map_isZero (hC X)) e.symm)

/-- Characterisation (AR4 Def. 11.5, the `Ext` clause): if `Ext^k(X, Y{n}) = 0` for every `n`,
then `Ext^k(F X, F Y) = 0` (surjectivity of `⊕_n Ext^k(X, Y{n}) → Ext^k(F X, F Y)`). -/
theorem GradedVersion.subsingleton_ext (G : GradedVersion.{w} C D τ) (X Y : C) (k : ℕ)
    (h : ∀ n : ℤ, Subsingleton (Abelian.Ext.{w} X ((τ.F n).obj Y) k)) :
    Subsingleton (Abelian.Ext.{w} (G.functor.obj X) (G.functor.obj Y) k) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := (G.mapExt_bijective X Y k).2 a
  obtain ⟨y, rfl⟩ := (G.mapExt_bijective X Y k).2 b
  rw [DFinsupp.ext fun i => (h i).elim (x i) (y i)]

/-- For an exact degrading functor, the `Ext` map of AR4 Def. 11.5 in degree `0` is the
degrading map on `Hom`, read through `Ext^0 ≅ Hom`; so it is bijective. -/
theorem DegradingFunctor.mapExt_zero_bijective (d : DegradingFunctor C D τ)
    [PreservesFiniteLimits d.functor] [PreservesFiniteColimits d.functor] (X Y : C) :
    Function.Bijective
      (DirectSum.toAddMonoid fun n : ℤ =>
        ((Abelian.Ext.mk₀ ((d.commShiftIso n).hom.app Y)).postcomp (d.functor.obj X)
          (add_zero 0)).comp (d.functor.mapExtAddHom X ((τ.F n).obj Y) 0)) := by
  let E : (DirectSum ℤ fun n => X ⟶ (τ.F n).obj Y) ≃+
      DirectSum ℤ fun n => Abelian.Ext.{w} X ((τ.F n).obj Y) 0 :=
    DFinsupp.mapRange.addEquiv fun _ => Abelian.Ext.addEquiv₀.symm
  have key : (DirectSum.toAddMonoid fun n : ℤ =>
        ((Abelian.Ext.mk₀ ((d.commShiftIso n).hom.app Y)).postcomp (d.functor.obj X)
          (add_zero 0)).comp (d.functor.mapExtAddHom X ((τ.F n).obj Y) 0)).comp
        E.toAddMonoidHom =
      (Abelian.Ext.addEquiv₀.symm.toAddMonoidHom).comp
        (d.functor.degradingMap τ d.commShiftIso X Y) := by
    refine DirectSum.addHom_ext fun n f => ?_
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [show E (DirectSum.of _ n f) = DirectSum.of _ n (Abelian.Ext.mk₀ f) from
      DFinsupp.mapRange_single (hf := fun _ => map_zero _), DirectSum.toAddMonoid_of,
      Functor.degradingMap, DirectSum.toAddMonoid_of]
    change ((Abelian.Ext.mk₀ f).mapExactFunctor d.functor).comp
        (Abelian.Ext.mk₀ ((d.commShiftIso n).hom.app Y)) (zero_add 0) =
      Abelian.Ext.mk₀ (d.functor.map f ≫ (d.commShiftIso n).hom.app Y)
    rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
  have hfun : ⇑(DirectSum.toAddMonoid fun n : ℤ =>
        ((Abelian.Ext.mk₀ ((d.commShiftIso n).hom.app Y)).postcomp (d.functor.obj X)
          (add_zero 0)).comp (d.functor.mapExtAddHom X ((τ.F n).obj Y) 0)) =
      (Abelian.Ext.addEquiv₀.symm ∘ d.functor.degradingMap τ d.commShiftIso X Y) ∘ E.symm := by
    funext x
    have := congrArg (fun φ => φ (E.symm x)) key
    simpa using this
  rw [hfun]
  exact (Abelian.Ext.addEquiv₀.symm.bijective.comp (d.bijective X Y)).comp E.symm.bijective

end Grading

end KoszulSanity

noncomputable section

namespace KoszulSanity.GrVectModel

open CategoryTheory Limits

/-- Every `ℚ`-vector space is a projective object (it is free). -/
instance projective_moduleCat (V : ModuleCat.{0} ℚ) : Projective V :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ V)

/-- Every finitely supported graded `ℚ`-vector space is a projective object (lift
degreewise; an epimorphism of graded spaces is an epimorphism in every degree). -/
instance projective_grVect (X : GrVect) : Projective X where
  factors {E Y} f e _ := by
    have : PreservesFiniteColimits finSupp.ι :=
      ((Functor.preservesFiniteColimits_tfae finSupp.ι).out 2 3).1 finSupp.preservesCokernels_ι
    have he : Epi (finSupp.ι.map e) := inferInstance
    have hi : ∀ i, Epi (e.hom.app i) := (NatTrans.epi_iff_epi_app' (η := finSupp.ι.map e)).1 he
    refine ⟨ObjectProperty.homMk (Discrete.natTrans fun i =>
      Projective.factorThru (f.hom.app i) (e.hom.app i)), ?_⟩
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun i => ?_))
    exact Projective.factorThru_comp _ _

/-- `GrVect` has enough projectives (every object is projective). -/
instance : EnoughProjectives GrVect where
  presentation X := ⟨⟨X, 𝟙 X⟩⟩

/-- The `Ext` groups of `GrVect`, in `Type` (from enough projectives). -/
instance : HasExt.{0} GrVect := hasExt_of_enoughProjectives.{0} GrVect

/-- Every `ℚ`-vector space `V` is the total space of `V` placed in degree `0`. -/
lemma totalFunctor_essImage (V : ModuleCat.{0} ℚ) : totalFunctor.essImage V :=
  ⟨TriModel.deg0.obj V, ⟨TriModel.deg0TotalIso.app V⟩⟩

/-- The `Ext` clause for the total space: `k = 0` is the degrading bijection on `Hom`;
for `k ≥ 1` both sides vanish (every object of `GrVect` and of `ModuleCat ℚ` is projective). -/
lemma totalDegrading_mapExt_bijective [PreservesFiniteLimits totalFunctor]
    [PreservesFiniteColimits totalFunctor] (X Y : GrVect) (k : ℕ) :
    Function.Bijective
      (DirectSum.toAddMonoid fun n : ℤ =>
        ((Abelian.Ext.mk₀ ((totalDegrading.commShiftIso n).hom.app Y)).postcomp
          (totalFunctor.obj X) (add_zero k)).comp
          (totalFunctor.mapExtAddHom X ((shiftCore.F n).obj Y) k)) := by
  cases k with
  | zero =>
    have : PreservesFiniteLimits totalDegrading.functor := ‹PreservesFiniteLimits totalFunctor›
    have : PreservesFiniteColimits totalDegrading.functor := ‹PreservesFiniteColimits totalFunctor›
    exact DegradingFunctor.mapExt_zero_bijective totalDegrading X Y
  | succ k =>
    have (n : ℤ) := Abelian.Ext.subsingleton_of_projective.{0} X ((shiftCore.F n).obj Y) k
    have : Subsingleton (DirectSum ℤ fun n => Abelian.Ext.{0} X ((shiftCore.F n).obj Y) (k + 1)) :=
      ⟨fun a b => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y =>
      ⟨0, @Subsingleton.elim _ (Abelian.Ext.subsingleton_of_projective.{0} _ _ k) _ _⟩⟩

/-- Standard example (AR4 Def. 11.5's own): finitely supported `ℤ`-graded `ℚ`-vector spaces are a
grading on `ℚ`-vector spaces: the total space `X ↦ ⊕ᵢ Xᵢ` with `ζ_n : ⊕ᵢ X_{i+n} ≅ ⊕ᵢ Xᵢ` is an
exact degrading functor whose essential image is everything (`V` is the total space of `V` in
degree `0`), and `⊕_n Ext^k(X, Y⟨n⟩) → Ext^k(⊕ᵢ Xᵢ, ⊕ⱼ Yⱼ)` is bijective (`k = 0`: the degrading
bijection; `k ≥ 1`: both sides vanish, every object being projective). -/
def gradedVectVersion : GradedVersion.{0} GrVect (ModuleCat.{0} ℚ) shiftCore :=
  have h : PreservesFiniteLimits totalFunctor ∧ PreservesFiniteColimits totalFunctor :=
    ((Functor.exact_tfae totalFunctor).out 1 3).1 totalFunctor_map_exact
  have := h.1
  have := h.2
  { totalDegrading with
    preservesFiniteLimits := h.1
    preservesFiniteColimits := h.2
    essImage_simple := fun S _ => totalFunctor_essImage S
    mapExt_bijective := totalDegrading_mapExt_bijective }

end KoszulSanity.GrVectModel

end

namespace KoszulSanity

open GrVectModel in
/-- Test (AR4 Def. 11.5's catalogued example): finitely supported `ℤ`-graded `ℚ`-vector spaces
are a grading on `ℚ`-vector spaces: the total space `X ↦ ⊕ᵢ Xᵢ`, with the regrading twist and
`ζ_n : ⊕ᵢ X_{i+n} ≅ ⊕ᵢ Xᵢ`, is an exact degrading functor, essentially surjective, and bijective on
`⊕_n Ext^k(X, Y⟨n⟩) → Ext^k(⊕ᵢ Xᵢ, ⊕ⱼ Yⱼ)` for every `k`. -/
theorem gradedVect_gradedVersion :
    ∃ G : GradedVersion.{0} GrVect (ModuleCat.{0} ℚ) shiftCore, G.functor = totalFunctor :=
  ⟨gradedVectVersion, rfl⟩

end KoszulSanity

