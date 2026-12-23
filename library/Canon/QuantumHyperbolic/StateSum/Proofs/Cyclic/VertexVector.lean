/-
Decorations of a complex with a vertex split along a part of its star.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.Split

/-!
# Decorations after a split of a vertex

A decoration of a complex gives one of the complex with a vertex `v` split along a part of its
star, with a given vector at the new vertex `w`: the copies of the edges carry the old values and
the edge `vw` the value one. The edges that stay at `v` keep their squared brackets and the
copies at `w` have those of the decoration with the vector at `v` replaced by that of `w`.

## Main definitions

* `SpineCalculus.TetComplex.Decoration.setPoint`: the vector at a vertex replaced.
* `SpineCalculus.TetComplex.Decoration.cornerValue`: the value between two corners.
* `SpineCalculus.TetComplex.Decoration.split`: the decoration after a split.

## Main results

* `SpineCalculus.TetComplex.Decoration.sqBracket_split`: its squared brackets.
* `SpineCalculus.TetComplex.Decoration.isFull_split`: it is full for vectors in general position.
-/

noncomputable section

open QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex.Decoration

open Dilogarithm

variable {K : TetComplex} (D : K.Decoration) (v : K.Vertex) (y : Fin 2 → ℂ)

/-- The decoration with the vector at `v` replaced by `y`. -/
def setPoint : K.Decoration :=
  { D with point := Function.update D.point v y }

/-- The value from a corner of a tetrahedron to another, one from a corner to itself. -/
def cornerValue (t : K.Tet) (a b : Fin 4) : PSL2 :=
  if a = b then 1 else D.value (K.edge t a b) (K.vertex t a)

/-- Values between corners multiply. -/
theorem cornerValue_mul (t : K.Tet) (a b c : Fin 4) :
    D.cornerValue t a c = D.cornerValue t a b * D.cornerValue t b c := by
  unfold cornerValue
  by_cases hab : a = b
  · subst hab; simp
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl, if_neg hab, if_neg hbc, K.edge_symm t a b,
      D.value_inv _ _ _ (K.ends_edge t a b hab), mul_inv_cancel]
  rw [if_neg hac, if_neg hab, if_neg hbc, D.value_mul t a b c hab hbc hac]

variable {v} {X : Finset K.Tet} (hX : K.IsSplitSet v X) (eS : K.Edge)

/-- The value of an edge after a split, seen from an end. -/
def splitValue : K.SplitEdge → Option K.Vertex → PSL2
  | .inl (e, _), z => D.value e (z.getD v)
  | .inr _, _ => 1

/-- The value between two corners of a tetrahedron after a split is the old one between the
corners that they come from. -/
theorem splitValue_splitEdge (t : K.SplitTet v X) {a b : Fin 4} (hab : a ≠ b) :
    D.splitValue (v := v) (splitEdge t a b) (splitVertex t a) =
      match t with
      | .inl t => D.cornerValue t a b
      | .inr p => D.cornerValue p.1.1 (if a = p.1.2.1 then p.1.2.2 else a)
          (if b = p.1.2.1 then p.1.2.2 else b) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · simp only [splitEdge, splitVertex, splitValue, cornerValue, if_neg hab]
    congr 1
    split_ifs with h <;> simp [h]
  · have hi' : K.vertex u i = v := hi
    simp only [splitEdge, splitVertex, cornerValue]
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = i
      · subst hb; simp [splitValue, hij]
      · simp [splitValue, hb, hab.symm, Ne.symm hb, hi']
    by_cases hb : b = j
    · subst hb
      by_cases ha' : a = i
      · subst ha'; simp [splitValue, hij]
      · simp [splitValue, ha, ha', K.edge_symm u a i]
    · simp [splitValue, ha, hb, hab]

/-- The decoration after a split, with the vector `y` at the new vertex. -/
def split : (splitData hX eS).complex.Decoration where
  value x z := D.splitValue (v := v) x.1 z
  value_inv x z z' h := by
    obtain ⟨⟨e, m⟩ | u, hx⟩ := x
    · have hget : ∀ q : K.Vertex,
          (if m = true ∧ q = v then none else some q : Option K.Vertex).getD v = q := fun q => by
        split_ifs with h' <;> simp [h']
      have he : K.ends e = s(z.getD v, z'.getD v) := by
        have h' := congrArg (Sym2.map fun q : Option K.Vertex => q.getD v) h
        simp only [splitData, splitEnds, Sym2.map_map, Function.comp_def, hget] at h'
        exact (Sym2.map_id'.symm ▸ h' :)
      exact D.value_inv e _ _ he
    · simp [splitValue]
  value_mul t a b c hab hbc hac := by
    simp only [dif_neg hab, dif_neg hbc, dif_neg hac, D.splitValue_splitEdge t hab,
      D.splitValue_splitEdge t hbc, D.splitValue_splitEdge t hac]
    rcases t with t | p <;> exact D.cornerValue_mul _ _ _ _
  point z := z.elim y D.point

/-- The squared brackets after a split. -/
theorem sqBracket_split (x : (splitData hX eS).complex.Edge) :
    (D.split y hX eS).sqBracket x =
      Sum.elim (fun p : K.Edge × Bool =>
        if p.2 = true then (D.setPoint v y).sqBracket p.1 else D.sqBracket p.1)
        (fun _ => det2 (D.point v) y ^ 2) x.1 := by
  obtain ⟨⟨e, m⟩ | u, hx⟩ := x
  · obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    have h := K.ends_edge t a b hab
    have hends : (splitData hX eS).complex.ends ⟨.inl (K.edge t a b, m), hx⟩ =
        s(if m = true ∧ K.vertex t a = v then none else some (K.vertex t a),
          if m = true ∧ K.vertex t b = v then none else some (K.vertex t b)) := by
      simp [splitData, splitEnds, h]
    rw [(D.split y hX eS).sqBracket_eq hends]
    simp only [split, splitValue, Sum.elim_inl]
    rw [(D.setPoint v y).sqBracket_eq h, D.sqBracket_eq h]
    simp only [setPoint, Function.update_apply]
    by_cases hm : m = true <;> by_cases ha : K.vertex t a = v <;>
      by_cases hb : K.vertex t b = v <;> simp [hm, ha, hb]
  · have hends : (splitData hX eS).complex.ends ⟨.inr u, hx⟩ = s(some v, none) := rfl
    rw [(D.split y hX eS).sqBracket_eq hends]
    obtain ⟨ε, hε, h⟩ := moveVec_one y
    have hdet := det2_smul_smul 1 ε (D.point v) y
    rw [one_smul, one_mul] at hdet
    simp [split, splitValue, h, hdet, mul_pow, hε]

/-- The decoration after a split is full when both decorations are and the two vectors are
independent. -/
theorem isFull_split (hD : D.IsFull) (hD' : (D.setPoint v y).IsFull)
    (h : det2 (D.point v) y ≠ 0) : (D.split y hX eS).IsFull := fun x => by
  rw [D.sqBracket_split y hX eS]
  obtain ⟨⟨e, m⟩ | u, hx⟩ := x
  · cases m
    · simpa using hD e
    · simpa using hD' e
  · simpa using h

end SpineCalculus.TetComplex.Decoration

end
