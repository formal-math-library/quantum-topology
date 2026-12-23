/-
Isotopy classes of simple closed curves and their intersection numbers.
-/
import Canon.Surface.Curve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection

/-!
# Isotopy classes of simple closed curves

Two simple closed curves of a space are in the same class when an isotopy of the space with
compact support carries the one onto the other.  On a closed surface this is the isotopy of
curves of the classical theory.  The geometric intersection number depends only on the classes,
and homeomorphisms act on classes.

## Main definitions

* `Surface.CurveClass X`: the isotopy classes of simple closed curves in `X`.
* `Surface.CurveClass.intersection a b`: the geometric intersection number `i(a, b)`.
* `Surface.CurveClass.map h`: the class of the image of a curve under the homeomorphism `h`.
-/

namespace Surface

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (X) in
/-- Isotopy with compact support, as an equivalence relation on the simple closed curves of
`X`. -/
@[instance_reducible]
def curveSetoid : Setoid {C : Set X // IsSimpleClosedCurve C} where
  r C D := IsotopicWithCompactSupport C.1 D.1
  iseqv := ⟨fun C => .refl C.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Equivalent pairs of curves have the same intersection number. -/
theorem geometricIntersection_eq_of_rel {C D C' D' : {C : Set X // IsSimpleClosedCurve C}}
    (h : (curveSetoid X).r C C') (h' : (curveSetoid X).r D D') :
    geometricIntersection C.1 D.1 = geometricIntersection C'.1 D'.1 :=
  (geometricIntersection_congr_left h _).trans (geometricIntersection_congr_right _ h')

/-- Homeomorphisms carry equivalent curves to equivalent curves. -/
theorem curveSetoid_image (h : X ≃ₜ Y) {C D : {C : Set X // IsSimpleClosedCurve C}}
    (hCD : (curveSetoid X).r C D) :
    (curveSetoid Y).r ⟨h '' C.1, C.2.image h.isEmbedding⟩ ⟨h '' D.1, D.2.image h.isEmbedding⟩ :=
  IsotopicWithCompactSupport.image hCD h

variable (X) in
/-- The set of *isotopy classes of simple closed curves* of a space `X`: simple closed curves,
two of them being identified when an isotopy of `X` with compact support carries the one onto
the other.

See more: standard textbooks
Convention: curves are unoriented subsets and isotopy is ambient, with compact support; inessential curves have classes too, and are excluded where it matters. -/
def CurveClass : Type _ :=
  Quotient (curveSetoid X)

namespace CurveClass

/-- The class of a simple closed curve. -/
def mk (C : Set X) (hC : IsSimpleClosedCurve C) : CurveClass X :=
  Quotient.mk (curveSetoid X) ⟨C, hC⟩

/-- Every class is the class of a curve. -/
theorem exists_mk (a : CurveClass X) : ∃ C hC, mk C hC = a :=
  Quotient.inductionOn a fun C => ⟨C.1, C.2, rfl⟩

/-- Two curves have the same class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {C D : Set X} {hC : IsSimpleClosedCurve C} {hD : IsSimpleClosedCurve D} :
    mk C hC = mk D hD ↔ IsotopicWithCompactSupport C D :=
  @Quotient.eq _ (curveSetoid X) ⟨C, hC⟩ ⟨D, hD⟩

/-- The *geometric intersection number* `i(a, b)` of two isotopy classes of simple closed
curves: the least number of common points of a curve in the one class and a curve in the other.

See more: standard textbooks
Convention: the classes are those of single curves, a system of several curves having `Surface.geometricIntersection` of its union; the value lies in `ℕ∞`; it is `⊤` when no two representatives meet in finitely many points. -/
noncomputable def intersection (a b : CurveClass X) : ℕ∞ :=
  Quotient.liftOn₂ a b (fun C D => geometricIntersection C.1 D.1)
    fun _ _ _ _ => geometricIntersection_eq_of_rel

@[simp]
theorem intersection_mk {C D : Set X} {hC : IsSimpleClosedCurve C} {hD : IsSimpleClosedCurve D} :
    intersection (mk C hC) (mk D hD) = geometricIntersection C D :=
  rfl

/-- The class of the image of a curve under a homeomorphism. -/
def map (h : X ≃ₜ Y) : CurveClass X → CurveClass Y :=
  Quotient.map' (fun C => ⟨h '' C.1, C.2.image h.isEmbedding⟩) fun _ _ => curveSetoid_image h

@[simp]
theorem map_mk (h : X ≃ₜ Y) {C : Set X} {hC : IsSimpleClosedCurve C} :
    map h (mk C hC) = mk (h '' C) (hC.image h.isEmbedding) :=
  rfl

theorem map_refl (a : CurveClass X) : map (Homeomorph.refl X) a = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  simp

theorem map_trans (h : X ≃ₜ Y) (k : Y ≃ₜ Z) (a : CurveClass X) :
    map (h.trans k) a = map k (map h a) := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  simp only [map_mk, Set.image_image]
  rfl

theorem map_injective (h : X ≃ₜ Y) : Function.Injective (map h) :=
  Function.LeftInverse.injective (g := map h.symm) fun a => by
    rw [← map_trans, h.self_trans_symm, map_refl]

end CurveClass

end Surface
