/-
Tests for `Canon.Published2.SpanierWhitehead`.
-/
import Canon.Lemmas.Topology.FormalSuspension
import Canon.Published2.SpanierWhitehead

/-!
# Tests for the shift of the Spanier–Whitehead category

The shifts are equivalences of categories.  The shift of a pointed map corresponds to its
suspension, under the isomorphisms `(Σ^k X, n) ≅ (X, n + k)`.
-/

namespace Published2.SpanierWhitehead.Sanity

universe u

open CategoryTheory Topology FormalSuspension

variable {E F : FormalSuspension.{u}}

/-- The shift of `(S⁰, n)` by `m` is `(S⁰, n + m)`, for the sphere `S⁰` with two points. -/
theorem shift_obj_sphere (m n : ℤ) :
    (shift m).obj ⟨PointedTopCat.of Bool true, n⟩ = ⟨PointedTopCat.of Bool true, n + m⟩ :=
  rfl

/-- The shift keeps the pointed map that represents a stable map. -/
theorem shift_map_of (m : ℤ) (p q : ℕ) (h : E.degree - p = F.degree - q)
    (h' : E.degree + m - p = F.degree + m - q)
    (f : (PointedTopCat.iteratedSuspension p).obj E.space ⟶
      (PointedTopCat.iteratedSuspension q).obj F.space) :
    (shift m).map (StableMap.of p q h f) =
      StableMap.of (E := E.suspend m) (F := F.suspend m) p q h' f :=
  rfl

/-- The shift is a bijection on stable maps. -/
theorem shift_map_bijective (m : ℤ) :
    Function.Bijective ((shift m).map : (E ⟶ F) → (E.suspend m ⟶ F.suspend m)) := by
  let back : (E.suspend m ⟶ F.suspend m) → (E ⟶ F) := Quot.map
    (fun f => ⟨⟨f.1.1, by
      have := f.1.2
      change E.degree + m - _ = F.degree + m - _ at this
      omega⟩, f.2⟩) (by
      rintro f _ (⟨g, hg, rfl⟩ | rfl)
      exacts [.inl ⟨g, hg, rfl⟩, .inr rfl])
  exact ⟨Function.LeftInverse.injective (g := back) (Quot.ind fun _ => rfl),
    Function.RightInverse.surjective (g := back) (Quot.ind fun _ => rfl)⟩

/-- The shift is an equivalence of categories. -/
theorem isEquivalence_shift (m : ℤ) : (shift.{u} m).IsEquivalence where
  faithful := ⟨fun h => (shift_map_bijective m).1 h⟩
  full := ⟨fun f => (shift_map_bijective m).2 f⟩
  essSurj := ⟨fun E => ⟨E.suspend (-m), ⟨eqToIso <| by
    change (E.suspend (-m)).suspend m = E
    rw [FormalSuspension.suspend_suspend, neg_add_cancel, FormalSuspension.suspend_zero]⟩⟩⟩

/-- The two shifts agree on finite spectra. -/
theorem finiteShift_comp_ι (m : ℤ) :
    finiteShift.{u} m ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ shift m :=
  rfl

/-- The shift of the finite spectrum `(S⁰, n)` by `m` is `(S⁰, n + m)`. -/
theorem finiteShift_obj_sphere (m n : ℤ) (E : FiniteSpectrum.{0})
    (hE : E.obj = ⟨PointedTopCat.of Bool true, n⟩) :
    ((finiteShift m).obj E).obj = ⟨PointedTopCat.of Bool true, n + m⟩ :=
  congrArg (shift m).obj hE

/-- The shift of the finite spectra is an equivalence of categories as well. -/
theorem isEquivalence_finiteShift (m : ℤ) : (finiteShift.{u} m).IsEquivalence := by
  have := isEquivalence_shift.{u} m
  have h₁ : (finiteShift.{u} m ⋙ ObjectProperty.ι _).Faithful :=
    Functor.Faithful.comp (ObjectProperty.ι _) (shift m)
  have h₂ : (finiteShift.{u} m ⋙ ObjectProperty.ι _).Full :=
    Functor.Full.comp (ObjectProperty.ι _) (shift m)
  refine
    { faithful := Functor.Faithful.of_comp _ (ObjectProperty.ι _)
      full := Functor.Full.of_comp_faithful _ (ObjectProperty.ι _)
      essSurj := ⟨fun E => ?_⟩ }
  exact ⟨⟨E.obj.suspend (-m), E.property⟩, ⟨ObjectProperty.isoMk _ (eqToIso <| by
    change (E.obj.suspend (-m)).suspend m = E.obj
    rw [FormalSuspension.suspend_suspend, neg_add_cancel, FormalSuspension.suspend_zero])⟩⟩

/-- The stable map `(X, n) ⟶ (Y, n)` of a pointed map. -/
def ofMap {X Y : PointedTopCat.{u}} (n : ℤ) (f : X ⟶ Y) :
    (⟨X, n⟩ : FormalSuspension.{u}) ⟶ ⟨Y, n⟩ :=
  StableMap.of 0 0 rfl f

/-- The suspensions of a pointed map represent the same stable map. -/
theorem of_iteratedSuspension_map {X Y : PointedTopCat.{u}} (n : ℤ) (f : X ⟶ Y) (k : ℕ) :
    StableMap.of (E := ⟨X, n⟩) (F := ⟨Y, n⟩) k k rfl ((PointedTopCat.iteratedSuspension k).map f) =
      ofMap n f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (StableMap.mk_susp (E := ⟨X, n⟩) (F := ⟨Y, n⟩) ⟨⟨(k, k), rfl⟩, _⟩).trans ih

/-- **Naturality.**  The isomorphisms `(Σ^k X, n) ≅ (X, n + k)` carry the suspension of a pointed
map to its shift. -/
theorem iteratedSuspensionIso_naturality {X Y : PointedTopCat.{u}} (f : X ⟶ Y) (k : ℕ) (n : ℤ) :
    ofMap n ((PointedTopCat.iteratedSuspension k).map f) ≫ (iteratedSuspensionIso Y k n).hom =
      (iteratedSuspensionIso X k n).hom ≫ (shift k).map (ofMap n f) := by
  rw [← of_iteratedSuspension_map n f k]
  refine (StableMap.comp_of_of ..).trans (Eq.trans ?_ (StableMap.comp_of_of ..).symm)
  exact congrArg (StableMap.of (E := ⟨_, n⟩) (F := ⟨Y, n + k⟩) 0 k (by simp))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Published2.SpanierWhitehead.Sanity
