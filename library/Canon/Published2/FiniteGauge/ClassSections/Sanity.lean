/-
Tests for the invariant sections of a hermitian line bundle over a groupoid as sections over the set
of the isomorphism classes.
-/
import Canon.FiniteGauge.SectionSpace
import Canon.Lemmas.FiniteGauge.SectionSpace
import Canon.Published2.FiniteGauge.ClassSections
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `Published2.FiniteGauge.classSectionEquiv`

* The fibre over the class of an object `Q` is the space of the vectors of `F Q` that the
  automorphisms of `Q` fix; for a line it has dimension one if they all act as the identity and zero
  otherwise.  It is zero for the complex line on which the group of order two acts by the sign.
* The formulas of the equivalence and of its inverse; its values are invariant sections.
* In finite gauge theory the equivalence carries the inner product of the sections over the classes,
  with the mass `1 / #Aut Q` of a class, to the inner product of the quantum Hilbert space.
* In the untwisted theory the sections over the classes are the functions on the set of the classes,
  and the equivalence composes them with the map that sends a bundle to its class.
-/

namespace Published2.FiniteGauge.ClassSectionsSanity

universe u v w

open CategoryTheory
open _root_.FiniteGauge

section General

variable {C : Type u} [Category.{v} C] (F : C ⥤ HermitianSpace.{w})

/-- An element of the fibre over the class of `Q` is determined by its value at `Q`. -/
theorem eq_of_apply_eq {Q : C} {s s' : classFibre F ⟦Q⟧} (h : s.1 ⟨Q, rfl⟩ = s'.1 ⟨Q, rfl⟩) :
    s = s' := by
  refine Subtype.ext (funext fun Q' => ?_)
  obtain ⟨e⟩ : IsIsomorphic Q Q'.obj := Quotient.exact Q'.property.symm
  have H (t : classFibre F ⟦Q⟧) : F.map e.hom (t.1 ⟨Q, rfl⟩) = t.1 Q' :=
    t.2 (j := ⟨Q, rfl⟩) (j' := Q') (ObjectProperty.homMk e.hom)
  rw [← H s, ← H s', h]

/-- The values at `Q` of the elements of the fibre over the class of `Q` are the vectors of `F Q`
that all automorphisms of `Q` fix. -/
theorem exists_apply_eq_iff [IsGroupoid C] {Q : C} (x : F.obj Q) :
    (∃ s : classFibre F ⟦Q⟧, s.1 ⟨Q, rfl⟩ = x) ↔ ∀ a : Q ⟶ Q, F.map a x = x := by
  constructor
  · rintro ⟨s, rfl⟩ a
    exact s.2 (j := ⟨Q, rfl⟩) (j' := ⟨Q, rfl⟩) (ObjectProperty.homMk a)
  · intro h
    have e (Q' : ObjectProperty.FullSubcategory fun Q' : C =>
        (⟦Q'⟧ : Quotient (isIsomorphicSetoid C)) = ⟦Q⟧) : Nonempty (Q ⟶ Q'.obj) := by
      obtain ⟨e⟩ : IsIsomorphic Q Q'.obj := Quotient.exact Q'.property.symm
      exact ⟨e.hom⟩
    have comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (y : F.obj A) :
        F.map (f ≫ g) y = F.map g (F.map f y) := by
      rw [F.map_comp]
      rfl
    have H {Q' : C} (f g : Q ⟶ Q') : F.map f x = F.map g x := by
      conv_rhs => rw [← h (f ≫ inv g)]
      rw [← comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact ⟨⟨fun Q' => F.map (e Q').some x, fun ψ => (comp _ _ x).symm.trans (H _ _)⟩, h _⟩

/-- The line bundle on the classes is possibly degenerate.  For a hermitian line bundle, if all
automorphisms of `Q` act on the line of `Q` as the identity, the fibre over the class of `Q` has
dimension one. -/
theorem finrank_classFibre_eq_one [IsGroupoid C] {Q : C} (hQ : Module.finrank ℂ (F.obj Q) = 1)
    (h : ∀ a : Q ⟶ Q, F.map a = 𝟙 (F.obj Q)) : Module.finrank ℂ (classFibre F ⟦Q⟧) = 1 := by
  let ev : classFibre F ⟦Q⟧ →ₗ[ℂ] F.obj Q :=
    { toFun := fun s => s.1 ⟨Q, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← hQ]
  refine (LinearEquiv.ofBijective ev ⟨fun _ _ e => eq_of_apply_eq F e, fun x => ?_⟩).finrank_eq
  exact (exists_apply_eq_iff F x).2 fun a => by
    rw [h a]
    rfl

/-- If some automorphism of `Q` acts on the line of `Q` otherwise than as the identity, the fibre
over the class of `Q` is zero. -/
theorem subsingleton_classFibre [IsGroupoid C] {Q : C} (hQ : Module.finrank ℂ (F.obj Q) = 1)
    {a : Q ⟶ Q} (ha : F.map a ≠ 𝟙 (F.obj Q)) : Subsingleton (classFibre F ⟦Q⟧) := by
  have h0 (s : classFibre F ⟦Q⟧) : s.1 ⟨Q, rfl⟩ = 0 := by
    by_contra hs
    refine ha (LinearIsometryEquiv.ext fun y => ?_)
    obtain ⟨b, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (s.1 ⟨Q, rfl⟩) hs).1 hQ y
    change ConcreteCategory.hom (F.map a) (b • s.1 ⟨Q, rfl⟩) = b • s.1 ⟨Q, rfl⟩
    rw [map_smul]
    exact congrArg _ ((exists_apply_eq_iff F _).1 ⟨s, rfl⟩ a)
  exact ⟨fun s s' => eq_of_apply_eq F ((h0 s).trans (h0 s').symm)⟩

/-- The complex line on which the group of order two acts by the sign, as a hermitian line bundle
over the groupoid with one object and this group of automorphisms. -/
noncomputable def signLine : SingleObj ℤˣ ⥤ HermitianSpace.{0} where
  obj _ := ⟨ℂ⟩
  map {_ _} u := (⟨LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℂ).toMonoidHom u), fun z => by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp [LinearEquiv.smulOfUnit, Units.smul_def]⟩ :
      ℂ ≃ₗᵢ[ℂ] ℂ)
  map_id _ := LinearIsometryEquiv.ext fun z => by
    change (((1 : ℤˣ) : ℤ) : ℂ) * z = z
    simp
  map_comp {_ _ _} (f g : ℤˣ) := LinearIsometryEquiv.ext fun z => by
    change (((g * f : ℤˣ) : ℤ) : ℂ) * z = (g : ℤ) * ((f : ℤ) * z)
    simp [mul_assoc]

/-- Example. The group of order two acts by the sign on the complex line.  The fibre over the only
class is zero. -/
theorem subsingleton_classFibre_signLine (Q : SingleObj ℤˣ) :
    Subsingleton (classFibre signLine ⟦Q⟧) :=
  subsingleton_classFibre signLine (Module.finrank_self ℂ) (a := (-1 : ℤˣ)) fun h => by
    have h1 : (((-1 : ℤˣ) : ℤ) : ℂ) * 1 = 1 := congrArg (fun f : ℂ ≃ₗᵢ[ℂ] ℂ => f 1) h
    norm_num at h1

/-- The value of the invariant section of a family `s` at the object `Q` is the value at `Q` of the
element of the family at the class of `Q`. -/
theorem classSectionEquiv_apply [IsGroupoid C] (s : ∀ q, classFibre F q) (Q : C)
    {q : Quotient (isIsomorphicSetoid C)} (h : ⟦Q⟧ = q) :
    (classSectionEquiv F s).1 Q = (s q).1 ⟨Q, h⟩ :=
  classFibre_apply_eq F s Q h

/-- For a hermitian line bundle over a groupoid the families of elements of the fibres give the
invariant sections, each exactly once. -/
theorem isInvariantSection_iff [IsGroupoid C] [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)]
    (t : ∀ c : C, F.obj c) : IsInvariantSection F t ↔ ∃! s, (classSectionEquiv F s).1 = t := by
  constructor
  · intro h
    refine ⟨(classSectionEquiv F).symm ⟨t, h⟩, ?_, fun s hs => ?_⟩
    · exact congrArg Subtype.val ((classSectionEquiv F).apply_symm_apply ⟨t, h⟩)
    · exact (classSectionEquiv F).injective
        ((Subtype.ext hs).trans ((classSectionEquiv F).apply_symm_apply ⟨t, h⟩).symm)
  · rintro ⟨s, rfl, -⟩
    exact (classSectionEquiv F s).2

end General

section Gauge

open BordismB

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)

/-- In finite gauge theory with group `Γ` twisted by a cocycle `α`, the families of elements of the
fibres over the classes of the bundles on `Y` are the vectors of the quantum Hilbert space of `Y`,
and the inner product of two vectors is the sum over the classes of the inner products of the values
at any bundle `r q` of the class `q`, with the mass `1 / #Aut (r q)`. -/
theorem inner_classSectionEquiv {α : (Fin (d + 1) → Γ) → Circle}
    (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    (s s' : ∀ q, classFibre (bundleLineFunctor α hα Y) q)
    (r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) →
      PrincipalBundleB Γ Y.carrier) (hr : ∀ q, ⟦r q⟧ = q) :
    inner ℂ (show quantumHilbertSpace α hα Y from classSectionEquiv _ s)
        (show quantumHilbertSpace α hα Y from classSectionEquiv _ s') =
      ∑ᶠ q, (Nat.card (Aut (r q)) : ℂ)⁻¹ *
        inner ℂ ((s q).1 ⟨r q, hr q⟩) ((s' q).1 ⟨r q, hr q⟩) := by
  refine (invariantSectionSpace.inner_eq_finsum_of_forall_mk_eq _ _ r hr).trans
    (finsum_congr fun q => ?_)
  rw [← classSectionEquiv_apply _ s (r q) (hr q), ← classSectionEquiv_apply _ s' (r q) (hr q)]

omit [Finite Γ] in
/-- In the untwisted theory, where the line of every bundle is `ℂ` and the morphisms act as the
identity, the sections over the classes are the functions on the set of the classes. -/
theorem existsUnique_classSection_const
    (φ : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ) :
    ∃! s : ∀ q, classFibre ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0})) q, ∀ q Q, (s q).1 Q = φ q :=
  ⟨fun q => ⟨fun _ => φ q, fun _ => rfl⟩, fun _ _ => rfl, fun _ hs =>
    funext fun q => Subtype.ext (funext fun Q => hs q Q)⟩

omit [Finite Γ] in
/-- In the untwisted theory the invariant section of a function `φ` on the set of the classes is the
function of the bundles with the value `φ [Q]` at `Q`. -/
theorem classSectionEquiv_const_apply
    (φ : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ)
    (s : ∀ q, classFibre ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj
      (⟨ℂ⟩ : HermitianSpace.{0})) q) (hs : ∀ q Q, (s q).1 Q = φ q)
    (Q : PrincipalBundleB Γ Y.carrier) : (classSectionEquiv _ s).1 Q = φ ⟦Q⟧ :=
  hs _ _

end Gauge

end Published2.FiniteGauge.ClassSectionsSanity
