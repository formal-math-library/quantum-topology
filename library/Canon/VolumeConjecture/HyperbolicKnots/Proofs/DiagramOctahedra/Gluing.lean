import Canon.Bridge.Proofs.Knot.Menasco.DehnWirtinger
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# The octahedra of a diagram

At every crossing of a diagram of a knot stands an octahedron whose axis runs from the overcrossing
to the undercrossing strand.  The other four vertices are one point above and one point below the
diagram, moved by the group.  Each of the four corners of the crossing gives a tetrahedron, and the
faces of these tetrahedra are glued in pairs by the group.

## Main definitions and results

* `KashaevVolumeConjecture.DiagramOctahedra.vertices`: the tetrahedron at a corner.
* `KashaevVolumeConjecture.DiagramOctahedra.facePair`: the faces that are glued.
* `KashaevVolumeConjecture.DiagramOctahedra.IsStrandPoint`: points of the strands.
* `KashaevVolumeConjecture.DiagramOctahedra.IsStrandPoint.glue_smul`: the group glues the faces.
-/

noncomputable section

open Diagram Knot

namespace KashaevVolumeConjecture.DiagramOctahedra

variable {P : PD} {d₀ : P.Dart} {G X : Type*} [Group G] [MulAction G X]

/-- The dart of the overcrossing strand at a corner. -/
def overDart (d : P.Dart) : P.Dart := bif P.isOver d then d else P.rotPerm.symm d

/-- The dart of the undercrossing strand at a corner. -/
def underDart (d : P.Dart) : P.Dart := bif P.isOver d then P.rotPerm.symm d else d

/-- The vertices of the tetrahedron at the corner `d`: a point above the diagram, a point below it
reached through the region of the corner, and the points of the two strands. -/
def vertices (φ : DehnGroup P d₀ →* G) (f : P.Dart → X) (a b : X) (d : P.Dart) : Fin 4 → X :=
  ![a, φ (DehnGroup.of P d₀ d) • b, f (overDart d), f (underDart d)]

/-- The sign of the tetrahedron at a corner. -/
def sign (d : P.Dart) : ℤ := bif P.isOver d then 1 else -1

/-- The orientation of the tetrahedron at a corner, as a unit. -/
def cornerSign (d : P.Dart) : ℤˣ := bif P.isOver d then 1 else -1

theorem coe_cornerSign (d : P.Dart) : (cornerSign d : ℤ) = sign d := by
  cases h : P.isOver d <;> simp [cornerSign, sign, h]

/-- The face that contains the point of the dart `d` at the corner `d`. -/
def front (d : P.Dart) : P.Dart × Fin 4 := (d, bif P.isOver d then 3 else 2)

/-- The face that contains the point of the dart before `d` at the corner `d`. -/
def back (d : P.Dart) : P.Dart × Fin 4 := (d, bif P.isOver d then 2 else 3)

/-- The face glued to a face of a tetrahedron: the faces at the axis are glued along the regions,
the others at their crossing. -/
def facePair : P.Dart × Fin 4 → P.Dart × Fin 4
  | (d, 0) => (bif P.isOver d then P.rot d else P.rotPerm.symm d, 0)
  | (d, 1) => (bif P.isOver d then P.rotPerm.symm d else P.rot d, 1)
  | (d, 2) => bif P.isOver d then front (P.nextCorner.symm d) else back (P.nextCorner d)
  | (d, 3) => bif P.isOver d then back (P.nextCorner d) else front (P.nextCorner.symm d)

theorem isOver_rotPerm_symm (d : P.Dart) : P.isOver (P.rotPerm.symm d) = !P.isOver d :=
  P.isOver_sub_one d.1 d.2

theorem rot_rotPerm_symm (d : P.Dart) : P.rot (P.rotPerm.symm d) = d := P.rotPerm.apply_symm_apply d

theorem rotPerm_symm_rot (d : P.Dart) : P.rotPerm.symm (P.rot d) = d := P.rotPerm.symm_apply_apply d

theorem facePair_front (d : P.Dart) : facePair (front d) = back (P.nextCorner d) := by
  cases h : P.isOver d <;> simp [front, facePair, h]

theorem facePair_back (d : P.Dart) : facePair (back d) = front (P.nextCorner.symm d) := by
  cases h : P.isOver d <;> simp [back, facePair, h]

theorem facePair_involutive : Function.Involutive (facePair (P := P)) := by
  rintro ⟨d, i⟩
  cases h : P.isOver d <;> fin_cases i
  · simp [facePair, h, isOver_rotPerm_symm, rot_rotPerm_symm]
  · simp [facePair, h, PD.isOver_rot_eq_not, rotPerm_symm_rot]
  · rw [show ((d, ⟨2, _⟩) : P.Dart × Fin 4) = front d by simp [front, h], facePair_front,
      facePair_back, Equiv.symm_apply_apply]
  · rw [show ((d, ⟨3, _⟩) : P.Dart × Fin 4) = back d by simp [back, h], facePair_back,
      facePair_front, Equiv.apply_symm_apply]
  · simp [facePair, h, PD.isOver_rot_eq_not, rotPerm_symm_rot]
  · simp [facePair, h, isOver_rotPerm_symm, rot_rotPerm_symm]
  · rw [show ((d, ⟨2, _⟩) : P.Dart × Fin 4) = back d by simp [back, h], facePair_back,
      facePair_front, Equiv.apply_symm_apply]
  · rw [show ((d, ⟨3, _⟩) : P.Dart × Fin 4) = front d by simp [front, h], facePair_front,
      facePair_back, Equiv.symm_apply_apply]

theorem sign_front (d : P.Dart) : sign (front d).1 * (-1) ^ ((front d).2 : ℕ) = -1 := by
  cases h : P.isOver d <;> simp [front, sign, h]

theorem sign_back (d : P.Dart) : sign (back d).1 * (-1) ^ ((back d).2 : ℕ) = 1 := by
  cases h : P.isOver d <;> simp [back, sign, h]

/-- Every face is a face at the front or at the back of its corner, or one of the other two. -/
theorem face_cases (F : P.Dart × Fin 4) :
    (∃ d, F = front d) ∨ (∃ d, F = back d) ∨ F.2 = 0 ∨ F.2 = 1 := by
  obtain ⟨d, i⟩ := F
  cases h : P.isOver d <;> fin_cases i
  · simp
  · simp
  · exact .inl ⟨d, by simp [front, h]⟩
  · exact .inr (.inl ⟨d, by simp [back, h]⟩)
  · simp
  · simp
  · exact .inr (.inl ⟨d, by simp [back, h]⟩)
  · exact .inl ⟨d, by simp [front, h]⟩

theorem sign_facePair (F : P.Dart × Fin 4) :
    sign (facePair F).1 * (-1) ^ ((facePair F).2 : ℕ) = -(sign F.1 * (-1) ^ (F.2 : ℕ)) := by
  rcases face_cases F with ⟨d, rfl⟩ | ⟨d, rfl⟩ | h | h
  · rw [facePair_front, sign_back, sign_front, neg_neg]
  · rw [facePair_back, sign_back, sign_front]
  all_goals
    obtain ⟨d, i⟩ := F
    obtain rfl : i = _ := h
    cases h : P.isOver d <;> simp [facePair, sign, h, PD.isOver_rot_eq_not, isOver_rotPerm_symm]

/-- The element that glues a face to its partner: the identity, but for the faces below the axes. -/
def glue (φ : DehnGroup P d₀ →* G) (F : P.Dart × Fin 4) : G :=
  if F.2 = 0 then φ (DehnGroup.of P d₀ (facePair F).1) * (φ (DehnGroup.of P d₀ F.1))⁻¹ else 1

/-- Below the axis of a crossing the meridian of the overcrossing strand glues. -/
theorem glue_zero (φ : DehnGroup P d₀ →* G) {d : P.Dart} (hd : P.isOver d = true) :
    glue φ (d, 0) = (φ (DehnGroup.meridian P d₀ d))⁻¹ := by
  simp [glue, facePair, hd, DehnGroup.meridian]

/-- The meridians of the two ends of an undercrossing strand. -/
theorem meridian_opp {d : P.Dart} (hd : P.isOver d = false) :
    DehnGroup.meridian P d₀ (P.rot d) * DehnGroup.meridian P d₀ (P.opp d) *
      (DehnGroup.meridian P d₀ (P.rot d))⁻¹ = (DehnGroup.meridian P d₀ d)⁻¹ := by
  have h := DehnGroup.of_crossing P d₀ (d := P.rot d) (by rw [PD.isOver_rot_eq_not, hd]; rfl)
  simp only [DehnGroup.meridian, P.rot_rot, P.opp_opp] at h
  have key : ∀ a b c e : DehnGroup P d₀, b * c⁻¹ * (e * a⁻¹) = 1 →
      b * c⁻¹ * (c * e⁻¹) * (b * c⁻¹)⁻¹ = (a * b⁻¹)⁻¹ := fun a b c e h => by
    rw [← mul_assoc, mul_inv_eq_one] at h
    subst h
    group
  simpa only [DehnGroup.meridian, P.rot_rot] using key _ _ _ _ h

section Points

variable {φ : DehnGroup P d₀ →* G} {f : P.Dart → X}

section

variable (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d)

include hf

/-- The meridian of a dart fixes its point. -/
theorem smul_eq (d : P.Dart) : φ (DehnGroup.meridian P d₀ d) • f d = f d := (hf d _).2 rfl

/-- The two ends of an arc have one point. -/
theorem point_edge (d : P.Dart) : f (P.edge d) = f d := by
  rw [← hf, eq_comm, ← inv_smul_eq_iff, ← map_inv, ← DehnGroup.meridian_edge]
  exact smul_eq hf _

/-- The two ends of an overcrossing strand have one point. -/
theorem point_opp {d : P.Dart} (hd : P.isOver d = true) : f (P.opp d) = f d := by
  rw [← hf, eq_comm, ← inv_smul_eq_iff, ← map_inv,
    inv_eq_of_mul_eq_one_right (DehnGroup.of_crossing P d₀ hd), P.rot_rot]
  exact smul_eq hf _

/-- The points of the two ends of an undercrossing strand differ by the meridian of the strand
above. -/
theorem point_opp_under {d : P.Dart} (hd : P.isOver d = false) :
    f (P.opp d) = (φ (DehnGroup.meridian P d₀ (P.rot d)))⁻¹ • f d := by
  rw [eq_inv_smul_iff, ← hf, eq_comm, ← inv_smul_eq_iff, ← map_inv, ← meridian_opp hd, map_mul,
    map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, smul_eq hf]

end

variable (φ f) in
/-- Points of the half-edges that the meridians carry to each other along the strands. -/
structure IsStrandPoint : Prop where
  smul_eq (d) : φ (DehnGroup.meridian P d₀ d) • f d = f d
  edge (d) : f (P.edge d) = f d
  opp {d} (hd : P.isOver d = true) : f (P.opp d) = f d
  opp_under {d} (hd : P.isOver d = false) :
    f (P.opp d) = (φ (DehnGroup.meridian P d₀ (P.rot d)))⁻¹ • f d

/-- The fixed points of the meridians are points of the strands. -/
theorem isStrandPoint (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d) :
    IsStrandPoint φ f :=
  ⟨smul_eq hf, point_edge hf, point_opp hf, point_opp_under hf⟩

namespace IsStrandPoint

variable (h : IsStrandPoint φ f)

include h

/-- The glued faces at an axis run along the same region. -/
theorem vertices_front (a b : X) (d : P.Dart) :
    (fun j => vertices φ f a b (front d).1 ((front d).2.succAbove j)) =
      fun j => vertices φ f a b (back (P.nextCorner d)).1
        ((back (P.nextCorner d)).2.succAbove j) := by
  have h1 : (fun j => vertices φ f a b (front d).1 ((front d).2.succAbove j)) =
      ![a, φ (DehnGroup.of P d₀ d) • b, f d] := by
    funext j
    cases hd : P.isOver d <;> fin_cases j <;>
      simp [front, vertices, overDart, underDart, hd, Fin.succAbove]
  have h2 : ∀ d, (fun j => vertices φ f a b (back d).1 ((back d).2.succAbove j)) =
      ![a, φ (DehnGroup.of P d₀ d) • b, f (P.rotPerm.symm d)] := fun d => by
    funext j
    cases hd : P.isOver d <;> fin_cases j <;>
      simp [back, vertices, overDart, underDart, hd, Fin.succAbove]
  rw [h1, h2, DehnGroup.of_nextCorner]
  have h3 : P.rotPerm.symm (P.nextCorner d) = P.edge d := P.rotPerm.symm_apply_apply _
  rw [h3, h.edge]

/-- **The faces of the tetrahedra are glued by the group.** -/
theorem glue_smul (a b : X) (F : P.Dart × Fin 4) (j : Fin 3) :
    glue φ F • vertices φ f a b F.1 (F.2.succAbove j) =
      vertices φ f a b (facePair F).1 ((facePair F).2.succAbove j) := by
  rcases face_cases F with ⟨d, rfl⟩ | ⟨d, rfl⟩ | hF | hF
  · rw [glue, if_neg (by cases hd : P.isOver d <;> simp [front, hd]), one_smul, facePair_front]
    exact congrFun (h.vertices_front a b d) j
  · rw [glue, if_neg (by cases hd : P.isOver d <;> simp [back, hd]), one_smul, facePair_back]
    simpa using (congrFun (h.vertices_front a b (P.nextCorner.symm d)) j).symm
  · obtain ⟨d, i⟩ := F
    obtain rfl : i = 0 := hF
    have key : ∀ d, P.isOver d = true → ∀ j : Fin 3,
        (φ (DehnGroup.meridian P d₀ d))⁻¹ • vertices φ f a b d (Fin.succAbove 0 j) =
          vertices φ f a b (P.rot d) (Fin.succAbove 0 j) := fun d hd j => by
      have h1 := h.opp_under (d := P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl)
      rw [← P.rot_rot, rot_rotPerm_symm] at h1
      fin_cases j
      · simp [vertices, DehnGroup.meridian, mul_smul]
      · simp [vertices, overDart, hd, PD.isOver_rot_eq_not, rotPerm_symm_rot, inv_smul_eq_iff,
          h.smul_eq]
      · simp [vertices, underDart, hd, PD.isOver_rot_eq_not, h1]
    cases hd : P.isOver d
    · have h1 := key (P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl) j
      rw [rot_rotPerm_symm, inv_smul_eq_iff] at h1
      simpa [facePair, glue, hd, DehnGroup.meridian, rot_rotPerm_symm] using h1.symm
    · rw [glue_zero φ hd]
      simpa [facePair, hd] using key d hd j
  · obtain ⟨d, i⟩ := F
    obtain rfl : i = 1 := hF
    have key : ∀ d, P.isOver d = false → ∀ j : Fin 3,
        vertices φ f a b d (Fin.succAbove 1 j) =
          vertices φ f a b (P.rot d) (Fin.succAbove 1 j) := fun d hd j => by
      have h1 := h.opp (d := P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl)
      rw [← P.rot_rot, rot_rotPerm_symm] at h1
      fin_cases j
      · simp [vertices, Fin.succAbove]
      · simp [vertices, overDart, hd, PD.isOver_rot_eq_not, Fin.succAbove, h1]
      · simp [vertices, underDart, hd, PD.isOver_rot_eq_not, rotPerm_symm_rot, Fin.succAbove]
    rw [glue, if_neg one_ne_zero, one_smul]
    cases hd : P.isOver d
    · simpa [facePair, hd] using key d hd j
    · have h1 := key (P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl) j
      rw [rot_rotPerm_symm] at h1
      simpa [facePair, hd] using h1.symm

end IsStrandPoint

end Points

end KashaevVolumeConjecture.DiagramOctahedra

end
