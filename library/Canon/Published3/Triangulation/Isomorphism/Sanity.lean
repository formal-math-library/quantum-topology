/-
Tests of `Published3.TriangulationIso`: isomorphism is an equivalence relation and agrees with the
isomorphism of gluings of tetrahedra; the permutations of the vertices are automorphisms of the
double of a tetrahedron, and the double is not isomorphic to the triangulation in which one side is
glued after a rotation.
-/
import Canon.Published3.Triangulation.Isomorphism
import Canon.Lemmas.Links3.Triangulation.Double
import Canon.Topology.PiecewiseLinear.Pachner

namespace Published3.TriangulationIsoSanity

open Published2.FacePairing TuraevViro

variable {M M' M'' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} {T'' : GluedTetrahedra M''}

/-- The identity is an isomorphism. -/
def refl (T : GluedTetrahedra M) : TriangulationIso T T where
  tet := Equiv.refl _
  vertex _ := 1
  ideal_iff _ _ := Iff.rfl
  facePairing_eq _ := rfl
  gluingMap_eq _ := by simp

/-- The composition of two isomorphisms is an isomorphism. -/
def trans (φ : TriangulationIso T T') (ψ : TriangulationIso T' T'') : TriangulationIso T T'' where
  tet := φ.tet.trans ψ.tet
  vertex t := ψ.vertex (φ.tet t) * φ.vertex t
  ideal_iff t a := (ψ.ideal_iff _ _).trans (φ.ideal_iff t a)
  facePairing_eq s := by
    simpa [φ.facePairing_eq s] using ψ.facePairing_eq (φ.tet s.1, φ.vertex s.1 s.2)
  gluingMap_eq s := by
    simpa [φ.facePairing_eq s, φ.gluingMap_eq s, mul_assoc] using
      ψ.gluingMap_eq (φ.tet s.1, φ.vertex s.1 s.2)

/-- The inverse of an isomorphism is an isomorphism. -/
def symm (φ : TriangulationIso T T') : TriangulationIso T' T where
  tet := φ.tet.symm
  vertex t := (φ.vertex (φ.tet.symm t))⁻¹
  ideal_iff t a := by
    rw [← φ.ideal_iff]
    simp
  facePairing_eq := by
    rintro ⟨t, a⟩
    obtain ⟨t, rfl⟩ := φ.tet.surjective t
    obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
    simp [φ.facePairing_eq (t, a)]
  gluingMap_eq := by
    rintro ⟨t, a⟩
    obtain ⟨t, rfl⟩ := φ.tet.surjective t
    obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
    simp [φ.facePairing_eq (t, a), φ.gluingMap_eq (t, a), mul_assoc]

/-- **Characterisation.**  If no vertices are ideal, two triangulations are isomorphic if and only
if their face pairings, which are gluings of tetrahedra, are. -/
theorem nonempty_iff_isIso (hT : ∀ t a, ¬ T.ideal t a) (hT' : ∀ t a, ¬ T'.ideal t a) :
    Nonempty (TriangulationIso T T') ↔ (facePairing T).IsIso (facePairing T') :=
  ⟨fun ⟨φ⟩ => ⟨φ.tet, φ.vertex, fun s => ⟨φ.facePairing_eq s, φ.gluingMap_eq s⟩⟩,
    fun ⟨e, π, h⟩ => ⟨⟨e, π, fun t a => iff_of_false (hT' _ _) (hT _ _), fun s => (h s).1,
      fun s => (h s).2⟩⟩⟩

/-- An isomorphism carries an ideal triangulation to an ideal triangulation. -/
theorem forall_ideal (φ : TriangulationIso T T') (h : ∀ t a, T.ideal t a) (t : T'.Tet)
    (a : Fin 4) : T'.ideal t a := by
  obtain ⟨t, rfl⟩ := φ.tet.surjective t
  obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
  exact (φ.ideal_iff t a).2 (h t a)

/-- Non-example.  The ideal triangulation made of two tetrahedra glued along corresponding sides is
not isomorphic to the one in which no vertex is ideal. -/
theorem isEmpty_double_ideal :
    IsEmpty (TriangulationIso (doubleTriangulation (fun _ => 1) Equiv.Perm.one_apply True)
      (doubleTriangulation (fun _ => 1) Equiv.Perm.one_apply False)) :=
  ⟨fun φ => forall_ideal φ (fun _ _ => trivial) true 0⟩

/-- Example.  A permutation of the vertices, the same for both tetrahedra, is an automorphism of the
double of a tetrahedron. -/
theorem exists_double_automorphism (σ : Equiv.Perm (Fin 4)) (I : Prop) :
    ∃ φ : TriangulationIso (doubleTriangulation (fun _ => 1) Equiv.Perm.one_apply I)
      (doubleTriangulation (fun _ => 1) Equiv.Perm.one_apply I),
      ∀ t, φ.tet t = t ∧ φ.vertex t = σ :=
  ⟨{  tet := Equiv.refl _
      vertex := fun _ => σ
      ideal_iff := fun _ _ => Iff.rfl
      facePairing_eq := fun _ => rfl
      gluingMap_eq := fun s => by
        rw [gluingMap_double, gluingMap_double]
        simp }, fun _ => ⟨rfl, rfl⟩⟩

/-- Non-example.  The double of a tetrahedron is not isomorphic to the triangulation in which one
side of the first tetrahedron is glued to the second after a rotation. -/
theorem isEmpty_double_rotation (I : Prop) :
    IsEmpty (TriangulationIso (doubleTriangulation (fun _ => 1) Equiv.Perm.one_apply I)
      (doubleTriangulation (fun f => if f = 0 then sideRotation else 1) (by decide) I)) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨a, ha⟩ := (φ.vertex false).surjective 0
  obtain ⟨b, hb⟩ := (φ.vertex false).surjective 1
  have h := (φ.gluingMap_eq (false, a)).trans (φ.gluingMap_eq (false, b)).symm
  rw [gluingMap_double, gluingMap_double, ha, hb] at h
  have key : ∀ t : Bool, (if t then (if (0 : Fin 4) = 0 then sideRotation else 1)⁻¹ else
      if (0 : Fin 4) = 0 then sideRotation else 1) ≠ if t then (if (1 : Fin 4) = 0 then
      sideRotation else 1)⁻¹ else if (1 : Fin 4) = 0 then sideRotation else 1 := by
    decide
  exact key _ h

end Published3.TriangulationIsoSanity
