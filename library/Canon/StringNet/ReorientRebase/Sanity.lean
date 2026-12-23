import Canon.StringNet.ReorientRebase
import Canon.Lemmas.StringNet.ReorientRebase
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.PointedSkelRebase
import Canon.Lemmas.StringNet.PointedSkelAnnulus

/-!
# Tests for the change of orientation and of first sides of string nets

For every linear pivotal category the changes form a groupoid: the change between equal data is
the identity, changes compose, the inverse is the change back; and they commute with small loops
around the vertices.

In the pointed category `TensorCat.PointedSkel k A` of a group, with pivotal isomorphisms of
scalar `1`, a graph keeps the label of the leg at every dart and its product of scalars. With
the pivotal structure of a character `χ` the pivotal isomorphisms are seen: on the sphere with
two vertices and two edges, turning round the edge `1` multiplies by the value of `χ` at its
label, and turning a vertex past one leg multiplies by the inverse of the value at that leg.
For a character with a value other than `1` this is not the identification that keeps the
scalars.
-/

namespace StringNet

namespace ReorientRebaseSanity

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous

universe w v u t

/-! ### Any category -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' o'' : Orientation M)
  {base base' base'' : F → D}

/-- With equal data the change is the identity. -/
theorem reorientRebase_refl (x : space k C M o base) :
    reorientRebase k o o (fun _ => rfl) x = x :=
  reorientRebase_self k o _ x

/-- Two changes compose to the change from the first data to the last. -/
theorem reorientRebase_trans (h : ∀ f, M.face (base f) = M.face (base' f))
    (h' : ∀ f, M.face (base' f) = M.face (base'' f)) (x : space k C M o base) :
    reorientRebase k o' o'' h' (reorientRebase k o o' h x) =
      reorientRebase k o o'' (fun f => (h f).trans (h' f)) x :=
  reorientRebase_reorientRebase k o o' o'' h h' x

/-- The inverse of a change is the change back. -/
theorem reorientRebase_symm (h : ∀ f, M.face (base f) = M.face (base' f))
    (x : space k C M o' base') :
    (reorientRebase k o o' h).symm x = reorientRebase k o' o (fun f => (h f).symm) x :=
  reorientRebase_symm_apply k o o' h x

/-- A small loop around a vertex stays a small loop around it. -/
theorem loops_reorientRebase (h : ∀ f, M.face (base f) = M.face (base' f)) (a : V → C)
    (x : space k C M o base) :
    loops k M o' base' a (reorientRebase k o o' h x) =
      reorientRebase k o o' h (loops k M o base a x) := by
  rw [reorientRebase, LinearEquiv.trans_apply, LinearEquiv.trans_apply, reorient_loops,
    rebase_loops]

end General

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Fintype D] [Fintype F] {M : CombinatorialMapB D V E F}
  {o o' : Orientation M} {base base' : F → D}

/-- With pivotal isomorphisms of scalar `1` the class of a labelling goes to the class with the
same product of scalars in which the edge at a positive dart of the new orientation has the
label of the old leg across that dart. -/
theorem pointedCoeff_reorientRebase
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : ∀ f, M.face (base f) = M.face (base' f)) (hbase' : ∀ f, M.face (base' f) = f)
    (X : E → PointedSkel k A) (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M o' base' hbase' (reorientRebase k o o' h (mk k M o base X ψ)) =
      Finsupp.single (fun e => (leg M o X (posDart M o' e)).as) (∏ f, (ψ f).1) := by
  rw [pointedCoeff_reorientRebase_mk hp h hbase']
  congr 1
  funext e
  obtain ⟨x, rfl⟩ := M.edge_surjective e
  rw [← leg_reverseColour_as (o₁ := o') X (posDart M o' (M.edge x))]
  cases hx : o'.1 x
  · rw [posDart_edge_of_neg M o' hx, leg, o'.2, hx, M.edge_flip_eq]
    rfl
  · rw [posDart_edge_of_pos M o' hx, leg, hx]
    rfl

end Pointed

/-! ### The sphere with two vertices and two edges -/

section Bigon

variable {k : Type w} [Field k] {A : Type u} [Group A] (χ : A →* kˣ)

/-- The orientation of the two edges between two vertices of the sphere with positive darts
`0` and `3`. -/
def chainOrientation : Orientation bigonSphere :=
  ⟨![true, false, false, true], by decide⟩

/-- First sides of the two faces with the dart `3` first in the face of the dart `0`. -/
def turnedBase : Fin 2 → Fin 4 :=
  ![3, 2]

/-- The sides `turnedBase` are sides of their faces. -/
theorem turnedBase_face : ∀ f, bigonSphere.face (turnedBase f) = f := by decide

/-- The two choices of first sides name sides of the same faces. -/
theorem face_bigonCutBase_eq (f : Fin 2) :
    bigonSphere.face (bigonCutBase f) = bigonSphere.face (turnedBase f) :=
  (bigonCutBase_face f).trans (turnedBase_face f).symm

/-- Turning round the edge `1` gives it the inverse label and multiplies by the scalar of the
pivotal isomorphism of its colour, which is inserted at one of its two ends. -/
theorem pointedCoeff_reorientRebase_reverseEdge (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f : Fin 2, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere bigonSphereOrientation bigonCutBase X f) :
    letI : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
    pointedCoeff k bigonSphere chainOrientation bigonCutBase bigonCutBase_face
        (reorientRebase k bigonSphereOrientation chainOrientation (fun _ => rfl)
          (mk k bigonSphere bigonSphereOrientation bigonCutBase X ψ)) =
      Finsupp.single ![(X 0).as, (X 1).as⁻¹] (χ (X 1).as * ((ψ 0).1 * (ψ 1).1)) := by
  let : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
  rw [reorientRebase, LinearEquiv.trans_apply, reorient_mk, rebase_self, pointedCoeff_mk,
    Fin.prod_univ_two]
  have a0 : agree bigonSphere bigonSphereOrientation chainOrientation 0 = true :=
    (beq_eq_agree bigonSphere bigonSphereOrientation chainOrientation 0).symm
  have a1 : agree bigonSphere bigonSphereOrientation chainOrientation 1 = false :=
    (beq_eq_agree bigonSphere bigonSphereOrientation chainOrientation 1).symm
  have hkey : ∀ (b b' t : Bool) (ht : (b == b') = t) (Z : PointedSkel k A),
      (reverseLeg b b' t ht Z).hom.1 = if b = true ∧ b' = false then (χ Z.as : k) else 1 := by
    intro b b' t ht Z
    subst ht
    cases b <;> cases b' <;> rfl
  congr 1
  · funext e
    fin_cases e
    · change (cond (agree bigonSphere bigonSphereOrientation chainOrientation 0) (X 0)
        ((X 0)ᘁ : PointedSkel k A)).as = _
      rw [a0]
      rfl
    · change (cond (agree bigonSphere bigonSphereOrientation chainOrientation 1) (X 1)
        ((X 1)ᘁ : PointedSkel k A)).as = _
      rw [a1]
      rfl
  · have e1 : bigonSphere.edge 1 = 1 := by decide
    rw [PointedSkel.comp_val, PointedSkel.comp_val, listMap_val, listMap_val, walk_bigonCutBase,
      walk_bigonCutBase]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, reverseLegIso, hkey]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), e1]
    ring

/-- Turning the vertex in the face of the dart `0` past the leg across `0` multiplies by the
inverse of the scalar of the pivotal isomorphism of that leg. -/
theorem pointedCoeff_reorientRebase_turn (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f : Fin 2, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere bigonSphereOrientation bigonCutBase X f) :
    letI : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
    pointedCoeff k bigonSphere bigonSphereOrientation turnedBase turnedBase_face
        (reorientRebase k bigonSphereOrientation bigonSphereOrientation face_bigonCutBase_eq
          (mk k bigonSphere bigonSphereOrientation bigonCutBase X ψ)) =
      Finsupp.single ![(X 0).as, (X 1).as]
        (((χ (X 0).as)⁻¹ : kˣ) * ((ψ 0).1 * (ψ 1).1)) := by
  let : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
  rw [reorientRebase, LinearEquiv.trans_apply, reorient_self, rebase_mk, pointedCoeff_mk,
    Fin.prod_univ_two]
  have hi : ∀ f : Fin 2, walkIndex bigonSphere (bigonCutBase f) (turnedBase f) = ![1, 0] f := by
    intro f
    classical
    rw [walkIndex, walk_bigonCutBase]
    fin_cases f <;> simp [turnedBase]
  have h0 := turnList_val_eq (leg bigonSphere bigonSphereOrientation X) _ _
    (walk_eq_append (face_bigonCutBase_eq 0)) (walk_eq_append' (face_bigonCutBase_eq 0)) (ψ 0)
  have h1 := turnList_val_eq (leg bigonSphere bigonSphereOrientation X) _ _
    (walk_eq_append (face_bigonCutBase_eq 1)) (walk_eq_append' (face_bigonCutBase_eq 1)) (ψ 1)
  congr 1
  · funext e
    fin_cases e <;> rfl
  · rw [show ∀ f, turnWalk bigonSphere (leg bigonSphere bigonSphereOrientation X)
        (face_bigonCutBase_eq f) (ψ f) = turnList _ _ _ (walk_eq_append (face_bigonCutBase_eq f))
        (walk_eq_append' (face_bigonCutBase_eq f)) (ψ f) from fun f => rfl]
    rw [h0, show (turnWalk bigonSphere (leg bigonSphere bigonSphereOrientation X)
        (face_bigonCutBase_eq 1) (ψ 1)).1 = _ from h1, hi 0, hi 1]
    rw [show ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).inv.1 = (((χ Z.as)⁻¹ : kˣ) : k)
      from fun _ => rfl, show ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).inv.1 =
        (((χ Z.as)⁻¹ : kˣ) : k) from fun _ => rfl, listObj_as, listObj_as]
    simp [bigonCutBase]
    rw [show (leg bigonSphere bigonSphereOrientation X 0).as = (X 0).as from rfl]
    ring

/-- For a character with a value other than `1` the change of orientation is not the map that
keeps the scalars: the loop labelled `g` around the annulus is multiplied by `χ g`. -/
theorem pointedCoeff_reorientRebase_annulus (g : A) :
    letI : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
    pointedCoeff k bigonSphere chainOrientation bigonCutBase bigonCutBase_face
        (reorientRebase k bigonSphereOrientation chainOrientation (fun _ => rfl)
          (mk k bigonSphere bigonSphereOrientation bigonCutBase
            (fun _ => (⟨g⟩ : PointedSkel k A)) (unitVertex _ _ _ _))) =
      Finsupp.single ![g, g⁻¹] (χ g : k) := by
  let : PivotalCategoryB (PointedSkel k A) := PointedSkel.charPivotal χ
  rw [pointedCoeff_reorientRebase_reverseEdge χ]
  rw [unitVertex_val (by rw [boundaryWord_bigonCut_as]; simp),
    unitVertex_val (by rw [boundaryWord_bigonCut_as]; simp), one_mul, mul_one]

/-- In the rational pointed category of `ℚˣ`, with the identity character, turning round one edge
turns the loop labelled `-1` into the negative of the loop written anew. -/
theorem pointedCoeff_reorientRebase_neg :
    letI : PivotalCategoryB (PointedSkel ℚ ℚˣ) := PointedSkel.charPivotal (MonoidHom.id ℚˣ)
    pointedCoeff ℚ bigonSphere chainOrientation bigonCutBase bigonCutBase_face
        (reorientRebase ℚ bigonSphereOrientation chainOrientation (fun _ => rfl)
          (mk ℚ bigonSphere bigonSphereOrientation bigonCutBase
            (fun _ => (⟨-1⟩ : PointedSkel ℚ ℚˣ)) (unitVertex _ _ _ _))) =
      Finsupp.single ![-1, -1] (-1) := by
  rw [pointedCoeff_reorientRebase_annulus (MonoidHom.id ℚˣ) (-1)]
  simp

end Bigon

end ReorientRebaseSanity

end StringNet
