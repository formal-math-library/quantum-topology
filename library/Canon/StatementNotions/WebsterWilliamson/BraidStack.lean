import Canon.Soergel.Bimodule
import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The quotient stack of a closed braid

The closure of a braid word has a crossing for every letter. Put marked points on the other strands
beside each crossing, and one on every strand where the braid is closed. So the diagram has
vertices at `w.length + 1` levels, and between two levels there is one edge on every strand. The
space of the diagram is the product of the groups of the vertices: `GL₂` for a crossing and `GL₁`
for a marked point. Together the vertices at one level give a group of block diagonal matrices. The
group of the diagram is the product of a copy of `GL₁` for every edge, and acts at both ends of the
edges.

## Main definitions

* `WebsterWilliamson.blockSubgroup`: the invertible block diagonal matrices.
* `WebsterWilliamson.braidStack`: the quotient stack of the closure of a braid word.
* `WebsterWilliamson.braidStack.entry`: the entry below the diagonal of the matrix of a crossing.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ}

/-- The invertible block diagonal matrices, for a partition `b` of the indices. -/
def blockSubgroup (b : Fin n → Fin n) (A : Type*) [CommRing A] : Subgroup (GL (Fin n) A) where
  carrier := {g | ∀ p q, b p ≠ b q → g.1 p q = 0}
  mul_mem' {g h} hg hh p q hpq := by
    refine (mul_apply ..).trans (Finset.sum_eq_zero fun r _ ↦ ?_)
    by_cases hr : b p = b r
    · rw [hh r q (hr ▸ hpq), mul_zero]
    · rw [hg p r hr, zero_mul]
  one_mem' p q hpq := one_apply_ne fun h ↦ hpq (congrArg b h)
  inv_mem' {g} hg p q hpq := by
    have := g.invertible
    rw [coe_units_inv]
    obtain h | h := hpq.lt_or_gt
    · exact blockTriangular_inv_of_blockTriangular (b := OrderDual.toDual ∘ b)
        (fun p q h ↦ hg p q (ne_of_lt h)) h
    · exact blockTriangular_inv_of_blockTriangular (fun p q h ↦ hg p q (ne_of_gt h)) h

namespace blockSubgroup

variable (b : Fin n → Fin n) {A B : Type*} [CommRing A] [CommRing B]

/-- The map of block diagonal matrices that a map of rings induces. -/
def map (f : A →+* B) : blockSubgroup b A →* blockSubgroup b B :=
  ((GeneralLinearGroup.map f).comp (blockSubgroup b A).subtype).codRestrict _ fun g p q h ↦
    (congrArg f (g.2 p q h)).trans (map_zero f)

/-- The invertible diagonal matrices. -/
def diagonal : (Fin n → Aˣ) →* blockSubgroup b A :=
  ((Units.map (diagonalRingHom (Fin n) A).toMonoidHom).comp
    (MulEquiv.toMonoidHom MulEquiv.piUnits.symm)).codRestrict _ fun _ _ _ h ↦
      diagonal_apply_ne _ fun h' ↦ h (congrArg b h')

theorem map_diagonal (f : A →+* B) (t : Fin n → Aˣ) :
    map b f (diagonal b t) = diagonal b fun q ↦ Units.map f.toMonoidHom (t q) :=
  Subtype.ext (Units.ext (diagonal_map (map_zero f)))

theorem diagonal_mul_mul_apply (t u : Fin n → Aˣ) (g : blockSubgroup b A) (p q : Fin n) :
    (diagonal b t * g * (diagonal b u)⁻¹).1.1 p q = t p * g.1.1 p q * ((u q)⁻¹ : Aˣ) :=
  (mul_diagonal ..).trans (congrArg (· * _) (diagonal_mul ..))

end blockSubgroup

/-- The partition of the strands at a crossing: its two strands are one block. -/
def letterBlocks (i : Fin (n - 1)) (p : Fin n) : Fin n :=
  if p = Soergel.hi n i then Soergel.lo n i else p

variable (w : List (Fin (n - 1) × Bool))

/-- The partition of the strands by the vertices at a level of a closed braid. At the last level,
where the braid is closed, all vertices are marked points. -/
def levelBlocks (a : Fin (w.length + 1)) : Fin n → Fin n :=
  Fin.lastCases id (fun a ↦ letterBlocks (w.get a).1) a

/-- The points of the product of the groups of the vertices. -/
abbrev LevelMatrices (A : Type*) [CommRing A] : Type _ :=
  ∀ a : Fin (w.length + 1), blockSubgroup (levelBlocks w a) A

open blockSubgroup in
/-- An edge acts from the left on the vertex where it ends and from the right on the vertex where it
starts. -/
abbrev levelAction (A : Type*) [CommRing A] :
    MulAction (Fin (w.length + 1) × Fin n → Aˣ) (LevelMatrices w A) where
  smul t g a := diagonal _ (fun q ↦ t (a, q)) * g a * (diagonal _ fun q ↦ t (a + 1, q))⁻¹
  one_smul g := by
    funext a
    change diagonal _ (1 : Fin n → Aˣ) * _ * (diagonal _ (1 : Fin n → Aˣ))⁻¹ = _
    rw [map_one, inv_one, one_mul, mul_one]
  mul_smul t u g := by
    funext a
    change diagonal _ ((fun q ↦ t (a, q)) * fun q ↦ u (a, q)) * g a *
      (diagonal _ ((fun q ↦ t (a + 1, q)) * fun q ↦ u (a + 1, q)))⁻¹ = _
    rw [map_mul, map_mul, _root_.mul_inv_rev, ← mul_assoc, mul_assoc _ _ (g a),
      mul_assoc _ (_ * g a)]
    rfl

variable (k : Type) [CommRing k]

/-- The points of a split torus. -/
def splitTorus (κ : Type) : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of (κ → Aˣ)
  map f := GrpCat.ofHom (MonoidHom.pi fun j ↦
    (Units.map f.hom.toRingHom.toMonoidHom).comp (Pi.evalMonoidHom _ j))

/-- The quotient stack of the closure of a braid word: the product of the groups of the vertices,
modulo the product of the groups of the edges.

See more: webster-williamson-geometric-construction-colored p.8
Convention: the diagram has marked points on the strands beside each crossing and where the braid is closed, and all strands have the colour one. -/
def braidStack : QuotientStack k :=
  QuotientStack.mk (splitTorus k (Fin (w.length + 1) × Fin n))
    { obj A := LevelMatrices w A
      map f := ↾fun g a ↦ blockSubgroup.map _ f.hom.toRingHom (g a) }
    (fun A ↦ levelAction w A)
    (fun {A B} f t x ↦ funext fun a ↦ by
      let u : Fin (w.length + 1) × Fin n → Aˣ := t
      let y : LevelMatrices w A := x
      let φ := blockSubgroup.map (levelBlocks w a) f.hom.toRingHom
      change φ (blockSubgroup.diagonal _ (fun q ↦ u (a, q)) * y a *
        (blockSubgroup.diagonal _ fun q ↦ u (a + 1, q))⁻¹) = _
      rw [map_mul, map_mul, map_inv, blockSubgroup.map_diagonal, blockSubgroup.map_diagonal]
      rfl)

variable {w k}

namespace braidStack

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (a : Fin w.length)

/-- The entry below the diagonal of the matrix of a crossing. -/
def entry (x : (braidStack w k).Points A) : A :=
  ((x : LevelMatrices w A) a.castSucc).1.1 (Soergel.hi n (w.get a).1) (Soergel.lo n (w.get a).1)

theorem entry_mapPoint (f : A →ₐ[k] B) (x : (braidStack w k).Points A) :
    entry a (QuotientStack.mapPoint f x) = f (entry a x) := rfl

/-- The factor by which an element of the group multiplies the entry of a crossing. -/
def entryUnit (t : (braidStack w k).Group A) : Aˣ :=
  let t : Fin (w.length + 1) × Fin n → Aˣ := t
  t (a.castSucc, Soergel.hi n (w.get a).1) * (t (a.succ, Soergel.lo n (w.get a).1))⁻¹

theorem entry_smul (t : (braidStack w k).Group A) (x : (braidStack w k).Points A) :
    entry a (t • x) = entryUnit a t * entry a x := by
  refine (blockSubgroup.diagonal_mul_mul_apply ..).trans ?_
  rw [Fin.coeSucc_eq_succ]
  exact mul_right_comm _ _ _

end braidStack

end WebsterWilliamson
