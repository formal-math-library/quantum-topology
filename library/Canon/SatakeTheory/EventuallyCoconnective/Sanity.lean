import Canon.InfinityCat.DerivedCategory.Sanity
import Canon.InfinityCat.TStructure.Sanity
import Canon.SatakeTheory.EventuallyCoconnective
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Tests of eventually coconnective objects

For every t-structure the eventually coconnective objects are the union of its degree classes, hence
those that receive only zero maps from all objects of high degree; they contain the coconnective
objects and are stable under all shifts. A t-structure on the homotopy category in the sense of
Mathlib gives Mathlib's objects that are bounded below. In the derived infinity-category they are
the complexes whose homology vanishes above some degree: a complex of rational vector spaces with
homology in all degrees up to five is one, and a complex with homology in all degrees from five on is
none.
-/

noncomputable section

namespace SatakeTheory.EventuallyCoconnectiveTests

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
  InfinityCat.TStructureSanity InfinityCat.DerivedCategorySanity

universe w v u

section General

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q) {x y : C _⦋0⦌}
include h

/-- The eventually coconnective objects of a t-structure are the objects of degree at most `n` for
some integer `n`. -/
theorem isEventuallyCoconnective_iff :
    IsEventuallyCoconnective P x ↔ ∃ n : ℤ, x ∈ coconnectiveUpTo C Q n := by
  rw [IsEventuallyCoconnective, rightOrthogonal_eq h]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n.toNat,
    (antitone_connectiveFrom_monotone_coconnectiveUpTo h).2 n.self_le_toNat hn⟩⟩

/-- A coconnective object is eventually coconnective. -/
theorem isEventuallyCoconnective_of_mem (hx : x ∈ Q) : IsEventuallyCoconnective P x :=
  (isEventuallyCoconnective_iff h).2 ⟨0, (coconnectiveUpTo_zero h).symm ▸ hx⟩

/-- An object is eventually coconnective exactly when from some degree on all maps from objects of at
least that degree to it are zero. -/
theorem isEventuallyCoconnective_iff_subsingleton : IsEventuallyCoconnective P x ↔
    ∃ n : ℤ, ∀ y ∈ connectiveFrom C P n, Subsingleton (hoObj y ⟶ hoObj x) :=
  (isEventuallyCoconnective_iff h).trans
    ⟨fun ⟨n, hn⟩ => ⟨n + 1, (mem_coconnectiveUpTo_iff h n x).1 hn⟩, fun ⟨n, hn⟩ => ⟨n - 1,
      (mem_coconnectiveUpTo_iff h (n - 1) x).2 (by rwa [sub_add_cancel])⟩⟩

/-- A shift of an object, in either direction, is eventually coconnective exactly when the object
is. -/
theorem isEventuallyCoconnective_congr_isShift {n : ℤ} (hxy : IsShift C n x y) :
    IsEventuallyCoconnective P x ↔ IsEventuallyCoconnective P y := by
  have key : ∀ {m : ℤ} {a b : C _⦋0⦌}, IsShift C m a b → IsEventuallyCoconnective P a →
      IsEventuallyCoconnective P b := fun {m a b} hab ha => by
    obtain ⟨i, v, hv, hva⟩ := (isEventuallyCoconnective_iff h).1 ha
    exact (isEventuallyCoconnective_iff h).2
      ⟨i + m, v, hv, TStructureSanity.isShift_add h.isStableCategory hva hab⟩
  refine ⟨key hxy, key (m := -n) ?_⟩
  match n, hxy with
  | .ofNat 0, ⟨e⟩ => exact ⟨e.symm⟩
  | .ofNat (m + 1), hxy => exact hxy
  | .negSucc m, hxy => exact hxy

end General

/-! ### Comparison with Mathlib -/

open InfinityFoundations Pretriangulated in
/-- For a t-structure on the triangulated homotopy category, in the sense of Mathlib, the eventually
coconnective objects are those that are bounded below. -/
theorem isEventuallyCoconnective_iff_plus {C : SSet.{u}} (hC : IsStableCategory C)
    [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (t : Triangulated.TStructure (hoFunctor.obj C))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
      IsCofiberTriangle φ T) (x : C _⦋0⦌) :
    IsEventuallyCoconnective {x | t.le 0 (hoObj x)} x ↔ t.plus (hoObj x) := by
  have key := isTStructure_of_triangulated hC φ t hdist
  rw [isEventuallyCoconnective_iff (key 0).1]
  constructor
  · rintro ⟨n, hn⟩
    rw [← neg_neg n, (key (-n)).2.2.2] at hn
    exact ⟨-n, ⟨hn⟩⟩
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [(key n).2.2.2]
    exact hn.1

/-! ### The derived category -/

section Derived

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- In the derived infinity-category the eventually coconnective objects are the complexes whose
homology vanishes above some degree. -/
theorem isEventuallyCoconnective_derived_iff [IsGrothendieckAbelian.{w} A] (x : (derivedInfinityCategory A) _⦋0⦌) :
    IsEventuallyCoconnective (derivedGE A 0) x ↔
      ∃ n : ℤ, ∀ i, n < i → IsZero ((derivedUnderlying A x).homology i) := by
  rw [isEventuallyCoconnective_iff (isTStructure_derived.{w} A)]
  simp only [coconnectiveUpTo_derived]
  rfl

variable {A}

/-- The complex with given terms and zero differential. -/
def zeroDifferential (V : ℤ → A) : ChainComplex A ℤ where
  X := V
  d _ _ := 0

/-- The homology of a complex with zero differential vanishes exactly where its terms do. -/
theorem isZero_homology_zeroDifferential_iff (V : ℤ → A) (i : ℤ) :
    IsZero ((zeroDifferential V).homology i) ↔ IsZero (V i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  refine ⟨fun h => ?_, fun h => ShortComplex.exact_of_isZero_X₂ _ h⟩
  have hf := (ShortComplex.exact_iff_epi ((zeroDifferential V).sc i) rfl).1 h
  exact @IsZero.of_epi_eq_zero _ _ _ _ _ ((zeroDifferential V).sc i).f hf rfl

open Classical in
/-- For each set `S` of degrees some complex of rational vector spaces has homology exactly in the
degrees of `S`; it is eventually coconnective exactly when `S` is bounded above. -/
theorem exists_isEventuallyCoconnective_iff_bddAbove (S : Set ℤ) :
    ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℚ)) _⦋0⦌,
      (∀ i, IsZero ((derivedUnderlying _ x).homology i) ↔ i ∉ S) ∧
        (IsEventuallyCoconnective (derivedGE (ModuleCat.{0} ℚ) 0) x ↔ BddAbove S) := by
  let V : ℤ → ModuleCat.{0} ℚ := fun i =>
    if i ∈ S then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit
  have hV : ∀ i, IsZero (V i) ↔ i ∉ S := fun i => by
    rw [ModuleCat.isZero_iff_subsingleton]
    by_cases hi : i ∈ S
    · simp only [V, if_pos hi, hi, not_true, iff_false]
      exact not_subsingleton ℚ
    · simp only [V, if_neg hi, hi, not_false_iff, iff_true]
      exact inferInstanceAs (Subsingleton PUnit)
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{0} (ModuleCat.{0} ℚ)
  obtain ⟨x, hx⟩ := ((derivedUnderlying_bijective (ModuleCat.{0} ℚ)).2 _).2
    (R.obj (zeroDifferential V)).property
  have hS : ∀ i, IsZero ((derivedUnderlying _ x).homology i) ↔ i ∉ S := fun i => by
    have := (hη (zeroDifferential V)).2
    rw [hx, ← hV, ← isZero_homology_zeroDifferential_iff]
    exact (isoOfQuasiIsoAt (η.app (zeroDifferential V)) i).symm.isZero_iff
  refine ⟨x, hS, (isEventuallyCoconnective_derived_iff.{0} _ x).trans ?_⟩
  simp only [hS]
  exact exists_congr fun n => ⟨fun h i hi => not_lt.1 fun hn => h i hn hi,
    fun h i hi hiS => absurd (h hiS) (not_le.2 hi)⟩

/-- Some complex of rational vector spaces with homology in degree one and in all negative degrees is
eventually coconnective, but not coconnective. -/
theorem exists_isEventuallyCoconnective_notMem :
    ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℚ)) _⦋0⦌,
      IsEventuallyCoconnective (derivedGE (ModuleCat.{0} ℚ) 0) x ∧
        x ∉ derivedLE (ModuleCat.{0} ℚ) 0 ∧ ∀ n, x ∉ derivedGE (ModuleCat.{0} ℚ) n := by
  obtain ⟨x, hS, hx⟩ := exists_isEventuallyCoconnective_iff_bddAbove (Set.Iic 1)
  exact ⟨x, hx.2 bddAbove_Iic, fun h => (hS 1).1 (h 1 one_pos) Set.self_mem_Iic, fun n h =>
    (hS (min (n - 1) 1)).1 (h _ ((min_le_left _ _).trans_lt (sub_one_lt n)))
      (Set.mem_Iic.2 (min_le_right _ _))⟩

/-- Some connective complex of rational vector spaces is not eventually coconnective. -/
theorem exists_mem_not_isEventuallyCoconnective :
    ∃ x ∈ derivedGE (ModuleCat.{0} ℚ) 0,
      ¬ IsEventuallyCoconnective (derivedGE (ModuleCat.{0} ℚ) 0) x := by
  obtain ⟨x, hS, hx⟩ := exists_isEventuallyCoconnective_iff_bddAbove (Set.Ici 0)
  exact ⟨x, fun i hi => (hS i).2 (not_le.2 hi), fun h => not_bddAbove_Ici _ (hx.1 h)⟩

end Derived

end SatakeTheory.EventuallyCoconnectiveTests

end
