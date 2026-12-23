/-
Tests for the matching equations of a gluing of tetrahedra.
-/
import Canon.Lemmas.Links3.NormalSurface.FundamentalSphere
import Canon.NormalSurfaces.Counting
import Canon.Published3.NormalSurface.MatchingEquations
import Canon.Published3.NormalSurface.PieceCoordinates.Sanity
import Canon.Published3.NormalSurface.VertexLinkCoordinates.Sanity

/-!
# Tests for the matching equations

The solutions of the matching equations are the coordinates with equally many arcs around each
corner on the two sides of every face.  The coordinates of surfaces solve them, in particular those
of the vertex links.  Without octagons they are the matching equations of normal surfaces, and the
solutions with one octagon are the coordinates of almost normal surfaces.
-/

namespace Published3.NormalSurfaceSanity

open Finset Matrix _root_.Published3.NormalSurface

variable {τ : Type*} [DecidableEq τ] {g : TetrahedralGluing τ}

/-- The coordinates solve the equations when the arcs on the two sides of each face are equally
many. -/
theorem matchingEquations_mulVec_eq_zero_iff [Fintype τ] {x : τ × Fin 10 → ℕ} :
    matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 ↔ ∀ f b, b ≠ f.2 →
      arcCount x f.1 f.2 b = arcCount x (g.partner f).1 (g.partner f).2 (g.vertexMap f b) :=
  solves_iff

/-- The coordinates of a surface solve the matching equations. -/
theorem matchingEquations_mulVec_eq_zero {τ : Type} [DecidableEq τ] [Fintype τ]
    {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) : matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 :=
  matchingEquations_mulVec_eq_zero_iff.mpr fun f _ hb => arcCount_partner g h f.1 hb

/-- The coordinates of the vertex links solve the matching equations. -/
theorem matchingEquations_mulVec_vertexLinkCoordinates [Fintype τ] (v : g.space) :
    matchingEquations g *ᵥ (fun k => (vertexLinkCoordinates g v k : ℤ)) = 0 := by
  classical
  have h : ∀ t {a b}, b ≠ a →
      arcCount (vertexLinkCoordinates g v) t a b = if g.vertex t b = v then 1 else 0 := by
    intro t a b hab
    have hb : Fin.castAdd 6 b ∈ arcTypes a b := by revert a b; decide
    rw [← vertexLinkCoordinates_triangle, arcCount, sum_eq_single_of_mem _ hb]
    intro k hk hkb
    obtain ⟨j, rfl⟩ : ∃ j : Fin 6, k = Fin.natAdd 4 j := by revert a b k; decide +kernel
    exact vertexLinkCoordinates_natAdd t j
  refine matchingEquations_mulVec_eq_zero_iff.mpr fun f b hb => ?_
  have hf : g.vertex f.1 b = g.vertex (g.partner f).1 (g.vertexMap f b) :=
    Quot.sound ⟨f.2, Pi.single_eq_of_ne hb.symm 1, rfl, fun c => by
      simp [Pi.single_apply, (g.vertexMap f).injective.eq_iff]⟩
  rw [h _ hb, h, hf]
  rw [← g.vertexMap_self f]
  exact (g.vertexMap f).injective.ne hb

/-- Without octagons the equations are the matching equations of triangles and squares. -/
theorem satisfiesMatching_iff {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 7 → ℕ} :
    NormalSurfaces.SatisfiesMatching g.toPartialGluing x ↔
      matchingEquations g *ᵥ (fun k =>
        ((Fin.append (m := 7) (fun j => x (k.1, j)) (0 : Fin 3 → ℕ) k.2 : ℕ) : ℤ)) = 0 := by
  have h : ∀ t {a b}, b ≠ a → arcCount (fun k => Fin.append (m := 7) (fun j => x (k.1, j))
      (0 : Fin 3 → ℕ) k.2) t a b = NormalSurfaces.arcsAt x t a b := by
    intro t a b hab
    have h1 : ∀ j : Fin 7, Fin.castAdd 3 j ∈ arcTypes a b ↔ j = b.castLE (by norm_num) ∨
        4 ≤ j.val ∧ (a ∈ NormalSurfaces.discSide j ↔ b ∈ NormalSurfaces.discSide j) := by
      revert a b; decide +kernel
    have h2 : ∀ j : Fin 7, (if Fin.castAdd 3 j ∈ arcTypes a b then x (t, j) else 0) =
        (if j = b.castLE (by norm_num) then x (t, j) else 0) +
          if 4 ≤ j.val ∧ (a ∈ NormalSurfaces.discSide j ↔ b ∈ NormalSurfaces.discSide j) then
            x (t, j) else 0 := by
      intro j
      rw [if_congr (h1 j) rfl rfl]
      by_cases hj : j = b.castLE (by norm_num)
      · simp [hj]
      · simp [hj]
    have h3 := Fin.sum_univ_add (a := 7) (b := 3) fun k => if k ∈ arcTypes a b then
      Fin.append (m := 7) (fun j => x (t, j)) (0 : Fin 3 → ℕ) k else 0
    simp only [Fin.append_left, Fin.append_right, h2, sum_add_distrib, Pi.zero_apply, ite_self,
      sum_const_zero, add_zero, sum_ite_eq', mem_univ, if_true] at h3
    rw [NormalSurfaces.arcsAt, sum_filter, ← h3, sum_ite_mem, univ_inter]
    rfl
  rw [matchingEquations_mulVec_eq_zero_iff (x := fun k => Fin.append (m := 7) (fun j => x (k.1, j))
    (0 : Fin 3 → ℕ) k.2)]
  refine ⟨fun hx f b hb => ?_, fun hx t a u σ hu b hb => ?_⟩
  · rw [h _ hb, h]
    · exact hx f.1 f.2 _ _ rfl b hb
    · rw [← g.vertexMap_self f]
      exact (g.vertexMap f).injective.ne hb
  · cases hu
    rw [← h _ hb, ← h]
    · exact hx (t, a) b hb
    · rw [← g.vertexMap_self (t, a)]
      exact (g.vertexMap (t, a)).injective.ne hb

/-- One square in the lens space is a surface: it fits together with itself. -/
theorem matchingEquations_mulVec_square :
    matchingEquations turnedTetrahedron *ᵥ Pi.single ((), 5) 1 = 0 := by
  decide +kernel

/-- One triangle at a corner of the 3-sphere is no surface: at the glued corner a triangle is
missing. -/
theorem matchingEquations_mulVec_triangle :
    matchingEquations foldedSphere *ᵥ Pi.single ((), 0) 1 ≠ 0 := by
  decide +kernel

/-- An octagon in the lens space whose sides do not fit together. -/
theorem matchingEquations_mulVec_octagon :
    matchingEquations turnedTetrahedron *ᵥ Pi.single ((), 7) 1 ≠ 0 := by
  decide +kernel

/-- The octagonal solutions are the coordinates of the almost normal surfaces with an octagon. -/
theorem exists_isOctagonalAlmostNormalSurface_iff {τ : Type} [DecidableEq τ] [Fintype τ]
    {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} :
    (∃ S, g.HasPieceCoordinates S x ∧ g.IsOctagonalAlmostNormalSurface S) ↔
      matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 ∧ IsOctagonal x :=
  ⟨fun ⟨_, hS, h⟩ => ⟨matchingEquations_mulVec_eq_zero hS,
    (FundamentalSphere.isOctagonal_iff hS).2 h⟩, fun h => FundamentalSphere.exists_surface h.1 h.2⟩

end Published3.NormalSurfaceSanity
