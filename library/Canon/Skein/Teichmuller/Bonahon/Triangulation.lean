import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Stated.MarkedSurface
import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm


open CombinatorialTriangulation (triangleEdge)

noncomputable section

open Set unitInterval

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) {X : Type*} [TopologicalSpace X]

/-- A realisation of a combinatorial triangulation in a space `X`: a quotient map to `X` from the
disjoint union of one triangle for each face, which identifies two points exactly when the gluing
of the paired sides, each reversing the other, does.

See more: standard notion (the geometric realisation of a two-dimensional Δ-complex: the quotient of a disjoint union of triangles by the identifications of their sides)
Convention: any space and any pairing of sides; the triangulations of closed surfaces with three distinct edges at each face are `ClosedSurfaceTriangulation`. -/
structure Realization (X : Type*) [TopologicalSpace X] where
  toFun : C((Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)), X)
  isQuotientMap : Topology.IsQuotientMap toFun
  apply_eq_iff : ∀ x y, toFun x = toFun y ↔ Relation.EqvGen (fun x y => ∃ f g i j t,
    (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2 = triangleEdge i t ∧
      y.1 = g ∧ y.2 = triangleEdge j (σ t)) x y

def subdivideSide (T : Δ.Face) : {f // f ≠ T} ⊕ Fin 3 → Fin 3 → Δ.Edge ⊕ Fin 3 :=
  Sum.elim (fun f i => .inl (Δ.side f i)) fun k i =>
    if i = 0 then .inl (Δ.side T k) else .inr (k - i)

def subdivide (T : Δ.Face) : CombinatorialTriangulation where
  Edge := Δ.Edge ⊕ Fin 3
  Face := {f // f ≠ T} ⊕ Fin 3
  fintypeFace := Fintype.ofFinite _
  side := Δ.subdivideSide T
  card_side e := by
    classical
    rcases e with a | j
    · refine (Nat.card_congr (α := {p : _ × Fin 3 // Δ.subdivideSide T p.1 p.2 = .inl a})
        (β := {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = a})
        ⟨fun p => ⟨Sum.elim (fun f => (f.1, p.1.2)) (fun k => (T, k)) p.1.1, ?_⟩, fun p =>
          if h : p.1.1 = T then ⟨(.inr p.1.2, 0), by
            simp only [subdivideSide, Sum.elim_inr, if_pos, ← p.2, h]⟩
          else ⟨(.inl ⟨p.1.1, h⟩, p.1.2), by simp only [subdivideSide, Sum.elim_inl, ← p.2]⟩,
          fun p => ?_, fun p => ?_⟩).symm ▸ Δ.card_side a
      · obtain ⟨⟨f | k, i⟩, h⟩ := p <;> simp only [subdivideSide, Sum.elim_inl, Sum.elim_inr] at h
        · exact Sum.inl_injective h
        · split_ifs at h
          exact Sum.inl_injective h
      · obtain ⟨⟨f | k, i⟩, h⟩ := p <;> simp only [subdivideSide, Sum.elim_inl, Sum.elim_inr] at h
        · exact dif_neg f.2
        · split_ifs at h with hi
          subst hi
          exact dif_pos rfl
      · obtain ⟨⟨f, i⟩, h⟩ := p
        by_cases hf : f = T
        · subst hf
          simp only [dite_true, Sum.elim_inr]
        · simp only [hf, dite_false, Sum.elim_inl]
    · rw [show Nat.card {p : ({f // f ≠ T} ⊕ Fin 3) × Fin 3 // Δ.subdivideSide T p.1 p.2 = .inr j}
          = 2 from Nat.card_eq_two_iff.2 ⟨⟨(.inr (j + 1), 1), by
            simp only [subdivideSide, Sum.elim_inr, if_neg (by decide : (1 : Fin 3) ≠ 0),
              add_sub_cancel_right]⟩,
          ⟨(.inr (j + 2), 2), by
            simp only [subdivideSide, Sum.elim_inr, if_neg (by decide : (2 : Fin 3) ≠ 0),
              add_sub_cancel_right]⟩,
          fun h => absurd (congrArg (fun p => p.1.2) h : (1 : Fin 3) = 2) (by decide),
          eq_univ_of_forall fun ⟨⟨f, i⟩, h⟩ => ?_⟩]
      · decide
      rcases f with f | k <;>
        simp only [subdivideSide, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at h
      split_ifs at h with hi
      simp only [Sum.inr.injEq] at h
      subst h
      rcases (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) i hi with rfl | rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_add_cancel, true_or]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_add_cancel, or_true]

def Realization.IsSubdivision {Δ : CombinatorialTriangulation} {T : Δ.Face} (R : Δ.Realization X)
    (R' : (Δ.subdivide T).Realization X) : Prop :=
  (∀ f x, R'.toFun ⟨.inl f, x⟩ = R.toFun ⟨f.1, x⟩) ∧
    (⋃ k, range (fun x => R'.toFun ⟨.inr k, x⟩) = range fun x => R.toFun ⟨T, x⟩) ∧
      ∀ (k : Fin 3) (t : I), R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = R.toFun ⟨T, triangleEdge k t⟩

def cornerVertex : Sym2 (Fin 3) → Fin 3 :=
  Sym2.lift ⟨fun i j => 2 - (i + j), fun i j => by simp only [add_comm]⟩

abbrev EdgeWeights : Type := Δ.Edge → ℤ








def thurstonForm (α β : Δ.Corner → ℤ) : ℚ :=
  (1 / 2 : ℚ) * ∑ p : Δ.Face × Fin 3, ((α (Δ.sideCorner p.1 p.2 false) *
    β (Δ.sideCorner p.1 p.2 true) - α (Δ.sideCorner p.1 p.2 true) *
      β (Δ.sideCorner p.1 p.2 false) : ℤ) : ℚ)

def CornerAdj (c c' : Δ.Corner) : Prop :=
  ∃ f g i j, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ c = Δ.sideCorner f i false ∧
    c' = Δ.sideCorner g j true

abbrev Puncture : Type := Quot Δ.CornerAdj

open Classical in
def punctureWeight (v : Δ.Puncture) (c : Δ.Corner) : ℤ := if Quot.mk _ c = v then 1 else 0

namespace IdealRealization

variable {Δ} (R : Δ.IdealRealization X)

def dualVertices : Set X := R.toFun '' {x | x.2.1.1 = fun _ => 1 / 3}

def dualGraph : Set X := R.toFun '' {x | ∃ i : Fin 3, x.2.1.1 ∈
  segment ℝ (fun _ => 1 / 3) ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1))}

def trainTrackBranch (c : Δ.Corner) : Set X :=
  R.toFun '' {x | x.1 = c.1 ∧ x.2.1 ∈ idealTriangleCornerArc (cornerVertex c.2.1 + 1)}

def trainTrack : Set X := ⋃ c, R.trainTrackBranch c

def trainTrackSwitch (e : Δ.Edge) : X :=
  let p : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := (Nat.card_pos_iff.1 (by
    rcases List.mem_pair.1 (Δ.card_side e) with h | h <;> omega)).1.some
  R.toFun ⟨p.1.1, triangleEdge p.1.2 ⟨1 / 2, by norm_num, by norm_num⟩, fun j => by
    generalize p.1.2 = i
    simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply] <;> split_ifs <;> norm_num⟩

end IdealRealization

end CombinatorialTriangulation

structure ClosedSurfaceTriangulation (X : Type*) [TopologicalSpace X] where
  comb : CombinatorialTriangulation
  realization : comb.Realization X
  isInteriorEdge : ∀ e, comb.IsInteriorEdge e
  side_injective : ∀ f, Function.Injective (comb.side f)

namespace ClosedSurfaceTriangulation

variable {X : Type*} [TopologicalSpace X] (L : ClosedSurfaceTriangulation X)

def vertexSet : Set X := L.realization.toFun '' {x | ∃ k, x.2.1 k = 1}

def puncturedSurface : Set X := L.vertexSetᶜ

def star (v : X) : Set X :=
  ⋃ (f) (_ : v ∈ range fun x => L.realization.toFun ⟨f, x⟩),
    range fun x => L.realization.toFun ⟨f, x⟩

def IsCombinatorial : Prop :=
  let ends (f : L.comb.Face) (i : Fin 3) : Sym2 X :=
    s(L.realization.toFun ⟨f, triangleEdge i 0⟩, L.realization.toFun ⟨f, triangleEdge i 1⟩)
  (∀ f i, ¬(ends f i).IsDiag) ∧ ∀ f i g j, ends f i = ends g j → L.comb.side f i = L.comb.side g j

end ClosedSurfaceTriangulation
