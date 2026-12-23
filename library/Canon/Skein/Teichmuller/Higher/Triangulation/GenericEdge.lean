/-
Generic edges of an ideal triangulation.
-/
import Canon.Skein.Teichmuller.Higher.Coordinates

/-!
# Generic edges

An inner edge `E` of an ideal triangulation of a marked surface is the diagonal of a quadrilateral
`Q_E` made of the two triangles along it.  A local system with flags at the marked points restricts
to `Q_E`, and there it is given by the four flags at the corners, carried into one fibre.  The edge
is generic when these four flags are arbitrary in general, both for the decorated local systems of
`SL_m` and for the framed ones of `PGL_m`.  This depends on the triangulation near `E`: when two
sides of `Q_E` are glued on the surface, the flags at their ends are related.

## Main definitions

* `AdditionalLemmas.IsGenericEdge Γ m K h`: the edge dual to the half-edge `h` of `Γ` is generic.
-/

open Matrix HigherTeichmuller TrivalentRibbonGraph

noncomputable section

namespace AdditionalLemmas

/-- The set `S` of quadruples of flags is *dense* in the Zariski topology.  Each flag is that of a
matrix in `M`: a polynomial in the entries of four such matrices that is zero whenever their four
flags are in `S` is zero at all quadruples of matrices in `M`. -/
def IsGenericEdge.IsDense {K : Type*} [Field K] {m : ℕ} {M F : Type*}
    (entries : M → Matrix (Fin m) (Fin m) K) (flag : M → F) (S : Set (Fin 4 → F)) : Prop :=
  ∀ f : MvPolynomial (Fin 4 × Fin m × Fin m) K,
    (∀ g : Fin 4 → M, flag ∘ g ∈ S → f.eval (fun p => entries (g p.1) p.2.1 p.2.2) = 0) →
      ∀ g : Fin 4 → M, f.eval (fun p => entries (g p.1) p.2.1 p.2.2) = 0

/-- The central element `s_G = (-1)^(m-1)` of `SL_m(K)`. -/
def IsGenericEdge.twist (m : ℕ) (K : Type*) [Field K] :
    Subgroup.center (SpecialLinearGroup (Fin m) K) :=
  ⟨⟨(-1) ^ (m - 1), by
    rw [det_pow, det_neg, det_one, mul_one, Fintype.card_fin, ← pow_mul]
    exact (Nat.even_mul_pred_self m).neg_one_pow⟩,
    Subgroup.mem_center_iff.2 fun _ => Subtype.ext ((Commute.neg_one_right _).pow_right _)⟩

/-- The inner edge `E` dual to the half-edge `h` of `Γ` is **generic**: it lies between two
different triangles, so that it is the diagonal of a quadrilateral `Q_E`, and both restrictions
`A_{SL_m,Ŝ} → A_{SL_m,Q_E}` and `X_{PGL_m,Ŝ} → X_{PGL_m,Q_E}` are surjective at the generic point.
A point of the first space is a twisted local system with an affine flag at each marked point, one
of the second a local system with a flag at each marked point; the restriction takes the four flags
at the corners of `Q_E`, and it is surjective at the generic point when its values are dense.

See more: fock-goncharov-moduli-local-systems p.162
Convention: the spaces are met through their points over `K`, which give the source's notion when `K` is algebraically closed; surjective at the generic point is read as dominant, that is, with dense image; the triangulated surface is given by its dual ribbon graph. -/
def IsGenericEdge (Γ : TrivalentRibbonGraph) (m : ℕ) (K : Type*) [Field K]
    (h : Γ.Vertex × Fin 3) : Prop :=
  (Γ.pair h).1 ≠ h.1 ∧
    IsGenericEdge.IsDense (fun g : SpecialLinearGroup (Fin m) K => (g : Matrix (Fin m) (Fin m) K))
      (fun g => (g : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K))
      (Set.range fun L : Γ.FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) (unipotentUpper m K)
        (IsGenericEdge.twist m K) => L.quadFlags h) ∧
    IsGenericEdge.IsDense (fun g : GeneralLinearGroup (Fin m) K => (g : Matrix (Fin m) (Fin m) K))
      (fun g => (ProjGenLinGroup.mk g :
        ProjGenLinGroup (Fin m) K ⧸ (borelUpper m K).map ProjGenLinGroup.mk))
      (Set.range fun L : Γ.FlaggedLocalSystem (ProjGenLinGroup (Fin m) K)
        ((borelUpper m K).map ProjGenLinGroup.mk) 1 => L.quadFlags h)

end AdditionalLemmas
