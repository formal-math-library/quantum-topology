/-
The class of 3-cells of the part: cells whose lifts have adjoints.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Closure
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopLiftsGamma

/-!
# The 3-cells with adjointable lifts

The 3-cells of `A⟨1⟩` whose lifts to spaces of arrows between arrows have adjoints form
components, compose in every direction and are tested at the Segal maps.

* `BraidedDualizability.RigidField.topSet`: the class.
* `BraidedDualizability.RigidField.topSet_congr`, `topSet_comp`, `topSet_segal`: its laws.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.RigidField

open FramedPart

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)

/-- The index `(1, 1, 1, 0)` is the shape of 3-cells. -/
theorem threeShape_eq : threeShape = globularShape 4 3 :=
  funext fun i => by fin_cases i <;> rfl

/-- The 3-cells of `A⟨1⟩` with adjointable lifts. -/
def topSet : Set (((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌) :=
  {w | HasAdjointLiftAt (A.obj (1 : ℕ)) (globularShape 4 3) w}

variable {A}

theorem mem_topSet {w : ((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌} :
    w ∈ topSet A ↔ HasAdjointLiftAt (A.obj (1 : ℕ)) (globularShape 4 3) w :=
  Iff.rfl

/-- Membership read at an index equal to the shape of 3-cells. -/
theorem hasAdjointLiftAt_iff_mem_topSet {σ : Fin 4 → SimplexCategory}
    (x : ((A.obj (1 : ℕ)).obj (op σ)) _⦋0⦌) :
    HasAdjointLiftAt (A.obj (1 : ℕ)) σ x ↔
      ∀ h : globularShape 4 3 = σ, ((A.obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) x ∈ topSet A := by
  constructor
  · rintro hx rfl
    simpa [mem_topSet] using hx
  · intro hx e
    have := hx (threeShape_eq.symm.trans e) threeShape_eq
    rw [map_map_point, eqToHom_trans] at this
    exact this

/-- The class is made of components. -/
theorem topSet_congr (w w' : ((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌)
    (h : SSet.π₀.mk w = SSet.π₀.mk w') (hw : w ∈ topSet A) : w' ∈ topSet A :=
  hasAdjointLiftAt_congr h hw

/-- The class is closed under composition in every direction. -/
theorem topSet_comp (hA : IsSymmetricMonoidalComplete A) (i : Fin 4)
    (hi : globularShape 4 3 i = ⦋1⦌)
    (w : ((A.obj (1 : ℕ)).obj (op ((sliceFunctor i (globularShape 4 3)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((A.obj (1 : ℕ)).obj
        (op ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌))) _⦋0⦌ := fun j =>
      ((A.obj (1 : ℕ)).map ((sliceFunctor i (globularShape 4 3)).map
        (SimplexCategory.δ j)).op).app (op ⦋0⦌) w
    let inT : ((A.obj (1 : ℕ)).obj (op ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌))) _⦋0⦌ →
        Prop := fun x => ∀ h : globularShape 4 3 = (sliceFunctor i (globularShape 4 3)).obj ⦋1⦌,
      ((A.obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) x ∈ topSet A
    inT (face 2) → inT (face 0) → inT (face 1) := fun h₂ h₀ =>
  (hasAdjointLiftAt_iff_mem_topSet _).1 (hasAdjointLiftAt_comp (hA.2 _) i _ hi w
    ((hasAdjointLiftAt_iff_mem_topSet _).2 h₂) ((hasAdjointLiftAt_iff_mem_topSet _).2 h₀))

/-- The class is tested at the Segal maps. -/
theorem topSet_segal (hA : IsSymmetricMonoidalComplete A) (m : ℕ)
    (w : ((A.obj m).obj (op (globularShape 4 3))) _⦋0⦌)
    (h : ∀ β, ((A.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ topSet A)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    ((A.map φ).app _).app (op ⦋0⦌) w ∈ topSet A :=
  hasAdjointLiftAt_gamma hA h φ

end BraidedDualizability.RigidField
