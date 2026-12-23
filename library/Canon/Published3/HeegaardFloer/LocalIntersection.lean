/-
The local intersection number of the two tori of a Heegaard diagram.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# The local intersection number of the two tori of a Heegaard diagram

The tori `T_α` and `T_β` of a Heegaard diagram cross transversally in the symmetric product of its
surface.  With orientations of the circles, their common points have signs.

## Main definitions

* `Published3.localIntersectionNumber D x`: the local intersection number of the tori at `x`.

## Main results

* `Published3.localIntersectionNumber_eq`: it is the sign of the permutation that matches the
  circles at `x` times the product of the signs of their crossings.
-/

open Set FloerAnalysis HeegaardFloer SymmetricProductSpace

namespace Published3

/-- The *local intersection number* `ε(x) = ±1` of the tori `T_α` and `T_β` at the generator `x`,
every circle being oriented by its parametrisation: the determinant of the matrix whose entry at
`i` and `j` is the sign of the crossing of the circles `α_i` and `β_j` at a point of `x`, or zero
when they do not cross there.  Every row and every column has one non-zero entry, so this is the
sign of a permutation times a product of signs (`Published3.localIntersectionNumber_eq`).

See more: ozsvath-szabo-knot-floer-four-ball-genus p.11 ; ozsvath-szabo-holomorphic-disks-three p.24
Convention: the symmetric product has the orientation in which the real parts of its coordinates come before the imaginary parts, which differs from the complex one by `(-1) ^ (d (d - 1) / 2)`. -/
noncomputable def localIntersectionNumber (D : PointedDiagram) (x : D.Generator) : ℤ :=
  Matrix.det fun i j : Fin D.d =>
    ∑ᶠ p ∈ {p : Circle × Circle | D.lower i p.1 = D.upper j p.2 ∧ D.lower i p.1 ∈ points x.1},
      crossingSign (D.lower i) (D.upper j) p.1 p.2

/-- The local intersection number at the generator whose points are the crossings of the circles
`α_i` and `β_(σ i)` at the parameters `s i` and `t i` is the sign of `σ` times the product of the
signs of these crossings. -/
theorem localIntersectionNumber_eq {D : PointedDiagram} {x : D.Generator}
    {σ : Equiv.Perm (Fin D.d)} {s t : Fin D.d → Circle}
    (h : ∀ i, D.lower i (s i) = D.upper (σ i) (t i))
    (hx : SymmetricProductSpace.mk (fun i => D.lower i (s i)) = x.1) :
    localIntersectionNumber D x =
      (Equiv.Perm.sign σ : ℤ) * ∏ i, crossingSign (D.lower i) (D.upper (σ i)) (s i) (t i) := by
  set c : Fin D.d → ℤ := fun i => crossingSign (D.lower i) (D.upper (σ i)) (s i) (t i) with hc
  have hl (i) := (D.lower_isSmoothEmbedding i).isEmbedding.injective
  have hu (i) := (D.upper_isSmoothEmbedding i).isEmbedding.injective
  have key : (fun i j : Fin D.d =>
      ∑ᶠ p ∈ {p : Circle × Circle | D.lower i p.1 = D.upper j p.2 ∧ D.lower i p.1 ∈ points x.1},
        crossingSign (D.lower i) (D.upper j) p.1 p.2) =
      (Matrix.diagonal c).submatrix id σ.symm := by
    funext i j
    have hset : {p : Circle × Circle | D.lower i p.1 = D.upper j p.2 ∧ D.lower i p.1 ∈ points x.1} =
        {p | p = (s i, t i) ∧ σ i = j} := by
      ext ⟨a, b⟩
      simp only [mem_ofPred_eq, ← hx, mem_points_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, k, hk⟩
        obtain rfl : k = i := by
          by_contra hki
          exact disjoint_left.1 (D.lower_disjoint hki) ⟨_, hk⟩ ⟨_, rfl⟩
        obtain rfl := hl k hk
        have h2 : σ k = j := by
          by_contra hkj
          exact disjoint_left.1 (D.upper_disjoint hkj) ⟨_, (h k).symm⟩ ⟨_, h1.symm⟩
        subst h2
        exact ⟨⟨rfl, hu _ (h1.symm.trans (h k))⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨h i, i, rfl⟩
    rw [hset]
    by_cases hij : σ i = j
    · subst hij
      simp [hc]
    · refine Eq.trans ?_ (Matrix.diagonal_apply_ne c fun h : i = σ.symm j =>
        hij (by rw [h, Equiv.apply_symm_apply])).symm
      simp [hij]
  rw [localIntersectionNumber, key, Matrix.det_permute', Matrix.det_diagonal, Equiv.Perm.sign_symm,
    Int.cast_id]

end Published3
