import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.FlagSign

/-!
# The flags at a crossing

A crossing is a triangle with one of its sides. At it meet four quarters: those of the two
tetrahedra at the triangle, each with the two orders of the ends of the side. The flag listing the
ends in the cyclic order of the triangle has sign opposite to the induced sign of the tetrahedron.

## Main definitions

* `crossingFlag p ε`: the flag at the crossing `p` in the tetrahedron inducing `ε`;
* `flipFlag F`: the flag with the first two vertices exchanged.

## Main results

* `flagSign_crossingFlag`: its sign;
* `exists_crossingFlag`: every flag is one of them or flipped.
-/

noncomputable section

open Set Function

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The rotation of the first three places that puts `m` last. -/
def turnPlaces : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, 1]

theorem turnPlaces_castSucc (m k : Fin 3) :
    turnPlaces m k.castSucc = (m + 1 + k).castSucc := by
  revert m k; decide

theorem turnPlaces_three (m : Fin 3) : turnPlaces m 3 = 3 := by revert m; decide

theorem sign_turnPlaces (m : Fin 3) : Equiv.Perm.sign (turnPlaces m) = 1 := by revert m; decide

/-- The flag at a crossing in the tetrahedron inducing `ε`: the ends of the side in cyclic order,
the third vertex of the triangle, and the vertex off the triangle. -/
def crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) : Flag T :=
  ((coface T p.1 ε).1, renumber 3 (coface T p.1 ε).2 * turnPlaces p.2)

/-- The flag with its first two vertices exchanged. -/
def flipFlag (F : Flag T) : Flag T := permute F (Equiv.swap 0 1)

theorem crossingFlag_snd_three (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    (crossingFlag p ε).2 3 = (coface T p.1 ε).2 := by
  simp [crossingFlag, turnPlaces_three, renumber_self]

theorem face_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    (crossingFlag p ε).1.face ((crossingFlag p ε).2 3) = p.1 := by
  rw [crossingFlag_snd_three]
  exact coface_face T _ _

theorem inducedSign_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    T.inducedSign ((crossingFlag p ε).1, (crossingFlag p ε).2 3) = ε := by
  rw [crossingFlag_snd_three]
  exact inducedSign_coface T _ _

theorem flagSign_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    flagSign (crossingFlag p ε) = -ε := by
  show T.sign _ * Equiv.Perm.sign (renumber 3 _ * turnPlaces p.2) = -ε
  rw [map_mul, sign_renumber, sign_turnPlaces, mul_one, pow_add,
    show ((-1 : ℤˣ) ^ ((3 : Fin 4) : ℕ)) = -1 by decide, neg_one_mul, mul_neg]
  exact congrArg Neg.neg (inducedSign_coface T p.1 ε)

/-- The first three vertices follow the triangle cyclically from the head of the side. -/
theorem vertexAt_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) (k : Fin 3) :
    vertexAt (crossingFlag p ε) k.castSucc = p.1.1 (p.2 + 1 + k) := by
  show (coface T p.1 ε).1.1 (renumber 3 _ (turnPlaces p.2 k.castSucc)) = _
  rw [turnPlaces_castSucc, ← Fin.succAbove_last_apply, show Fin.last 3 = (3 : Fin 4) from rfl,
    renumber_succAbove]
  exact congrFun (congrArg Subtype.val (coface_face T p.1 ε)) _

theorem vertexAt_crossingFlag_zero (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    vertexAt (crossingFlag p ε) 0 = p.1.1 (p.2 + 1) := by
  simpa using vertexAt_crossingFlag p ε 0

theorem vertexAt_crossingFlag_one (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    vertexAt (crossingFlag p ε) 1 = p.1.1 (p.2 + 2) := by
  simpa [add_assoc] using vertexAt_crossingFlag p ε 1

theorem vertexAt_crossingFlag_two (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    vertexAt (crossingFlag p ε) 2 = p.1.1 p.2 := by
  simpa [add_assoc] using vertexAt_crossingFlag p ε 2

theorem across_crossingFlag (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    across (crossingFlag p ε) = crossingFlag p (-ε) := by
  have h : acrossCoface (crossingFlag p ε) = coface T p.1 (-ε) := by
    rw [acrossCoface, face_crossingFlag, inducedSign_crossingFlag]
  refine Prod.ext (congrArg Prod.fst h :) (Equiv.ext fun k => ?_)
  show renumber _ _ (renumber 3 _ (turnPlaces p.2 k)) = renumber 3 _ (turnPlaces p.2 k)
  rw [crossingFlag_snd_three, h]
  simp [renumber]

/-- The ends of the side of a crossing. -/
theorem vertices_triangleSide (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    (triangleSide p).vertices =
      {vertexAt (crossingFlag p ε) 0, vertexAt (crossingFlag p ε) 1} := by
  rw [vertexAt_crossingFlag_zero, vertexAt_crossingFlag_one]
  obtain ⟨s, m⟩ := p
  rw [triangleSide_eq_face]
  fin_cases m <;> ext w <;>
    simp [Simplex.vertices, Simplex.face, Fin.exists_fin_two, eq_comm, or_comm] <;> rfl

/-- Every flag is that of a crossing, or one flipped. -/
theorem exists_crossingFlag (F : Flag T) :
    ∃ p ε, F = crossingFlag p ε ∨ F = flipFlag (crossingFlag p ε) := by
  set s := F.1.face (F.2 3) with hs
  set ε := T.inducedSign (F.1, F.2 3) with hε
  have hc : coface T s ε = (F.1, F.2 3) := (eq_coface T hs.symm hε.symm).symm
  set r := (renumber 3 (F.2 3))⁻¹ * F.2 with hr
  have hr3 : r 3 = 3 := by
    rw [hr, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, renumber_self]
  have hkey : ∀ q : Equiv.Perm (Fin 4), q 3 = 3 → ∃ m : Fin 3,
      q = turnPlaces m ∨ q = turnPlaces m * Equiv.swap 0 1 := by decide
  obtain ⟨m, hm⟩ := hkey r hr3
  refine ⟨(s, m), ε, ?_⟩
  have hF : F.2 = renumber 3 (F.2 3) * r := by rw [hr, mul_inv_cancel_left]
  rcases hm with hm | hm
  · left
    refine Prod.ext (congrArg Prod.fst hc).symm ?_
    show F.2 = renumber 3 (coface T s ε).2 * turnPlaces m
    rw [hc, ← hm]
    exact hF
  · right
    refine Prod.ext (congrArg Prod.fst hc).symm ?_
    show F.2 = renumber 3 (coface T s ε).2 * turnPlaces m * Equiv.swap 0 1
    rw [hc, mul_assoc, ← hm]
    exact hF

/-- A crossing and a tetrahedron at it are told by the triangle and the third vertex. -/
theorem eq_of_crossingFlag {p p' : T.Simplex 2 × Fin 3} {ε ε' : ℤˣ}
    (h : (crossingFlag p ε).1 = (crossingFlag p' ε').1)
    (h2 : vertexAt (crossingFlag p ε) 2 = vertexAt (crossingFlag p' ε') 2)
    (h3 : vertexAt (crossingFlag p ε) 3 = vertexAt (crossingFlag p' ε') 3) :
    p = p' ∧ ε = ε' := by
  have hi : (crossingFlag p ε).2 3 = (crossingFlag p' ε').2 3 := by
    unfold vertexAt at h3
    rw [h] at h3
    exact (crossingFlag p' ε').1.injective h3
  have hs : p.1 = p'.1 := by rw [← face_crossingFlag p ε, ← face_crossingFlag p' ε', h, hi]
  refine ⟨Prod.ext hs ?_, by
    rw [← inducedSign_crossingFlag p ε, ← inducedSign_crossingFlag p' ε', h, hi]⟩
  rw [vertexAt_crossingFlag_two, vertexAt_crossingFlag_two, hs] at h2
  exact p'.1.injective h2

end Canon.Kuperberg.TriangulationDiagram

end
