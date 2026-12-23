/-
Developments filled with the same data are isomorphic.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Shape
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Pairing

/-!
# Developments with the same filling data

Two orderings of four points that both span positive tetrahedra differ by an even permutation.
So if the lifted tetrahedra of two developments fill the same cells with solid tetrahedra and
bridges on the same vertex sets, and the solid tetrahedra are positive and are moved to solid
ones by the group, then the isomorphism of the fillings is equivariant and even.

## Main results

* `SpineCalculus.sign_eq_one_of_isPositiveTetrahedron`
* `SpineCalculus.exists_isLiftIso_of_isFilledBy`
-/

noncomputable section

open Finset Function Equiv Complex TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open SpineCalculus.PolygonFlips
open scoped Manifold OnePoint

namespace SpineCalculus

/-- Four points span a positive tetrahedron when the determinant of their null rows is positive. -/
theorem isPositiveTetrahedron_iff_pointsDet_pos {p : Fin 4 → OnePoint ℂ} :
    IsPositiveTetrahedron p ↔ 0 < pointsDet p := by
  rw [pointsDet_eq_prod_mul_det, IsPositiveTetrahedron, mul_pos_iff_of_pos_left]
  exact Finset.prod_pos fun i _ => normSq_homogeneousCoord_pos (p i)

/-- **Two positive orderings of four points differ by an even permutation.** -/
theorem sign_eq_one_of_isPositiveTetrahedron {p : Fin 4 → OnePoint ℂ} {σ : Perm (Fin 4)}
    (h : IsPositiveTetrahedron p) (h' : IsPositiveTetrahedron (p ∘ σ)) : Perm.sign σ = 1 := by
  rw [isPositiveTetrahedron_iff_pointsDet_pos] at h h'
  refine (Int.units_eq_one_or (Perm.sign σ)).resolve_right fun hs => ?_
  rw [pointsDet_comp, hs] at h'
  exact absurd h' (not_lt.2 (by simpa using h.le))

/-- **Fillings with the same data are isomorphic**, equivariantly and evenly. It is enough that the
solid tetrahedra are positive and that the group moves solid tetrahedra to solid ones; the bridges
need not be compared beyond their vertex sets. -/
theorem exists_isLiftIso_of_isFilledBy {M : Type*} [TopologicalSpace M] {G P κ : Type*} [Group G]
    [MulAction G P] [DecidableEq P] {T T' : GluedTetrahedra M} {D : Development T G P}
    {D' : Development T' G P} {K : CellShape P κ} {solid : Finset P → Set (G × T.Tet)}
    {list : κ → List (G × T.Tet)} {solid' : Finset P → Set (G × T'.Tet)}
    {list' : κ → List (G × T'.Tet)} (hor : T.IsOrientedIdeal) (hor' : T'.IsOrientedIdeal)
    (hK : IsShape K) (h : IsFilledBy K D.liftVert D.liftNb solid list)
    (h' : IsFilledBy K D'.liftVert D'.liftNb solid' list')
    (hsolid : ∀ Q, tetVerts D.liftVert '' solid Q = tetVerts D'.liftVert '' solid' Q)
    (hsame : ∀ i, (list i).map (tetVerts D.liftVert) = (list' i).map (tetVerts D'.liftVert))
    (hmove : ∀ (γ : G) Q, ∀ L ∈ solid Q, (γ * L.1, L.2) ∈ solid (Q.image (γ • ·)))
    (hmove' : ∀ (γ : G) Q, ∀ L ∈ solid' Q, (γ * L.1, L.2) ∈ solid' (Q.image (γ • ·)))
    (f : P → OnePoint ℂ)
    (hpos : ∀ Q, ∀ L ∈ solid Q, IsPositiveTetrahedron (f ∘ D.liftVert L))
    (hpos' : ∀ Q, ∀ L ∈ solid' Q, IsPositiveTetrahedron (f ∘ D'.liftVert L)) :
    ∃ Φ : G × T.Tet ≃ G × T'.Tet, Development.IsLiftIso D D' Φ ∧
      (∀ (γ : G) L, Φ (γ * L.1, L.2) = (γ * (Φ L).1, (Φ L).2)) ∧
        ∀ L, Development.IsEvenAt D D' Φ L := by
  obtain ⟨Φ, hverts, hnb, hrel⟩ := h.exists_equiv hK h' hsolid hsame
  have hinj : ∀ t, Injective (D.vertex t) := fun t a b e =>
    h.pairing.injective (1, t) (by simpa [Development.liftVert] using e)
  have hinj' : ∀ t, Injective (D'.vertex t) := fun t a b e =>
    h'.pairing.injective (1, t) (by simpa [Development.liftVert] using e)
  have hiso : Development.IsLiftIso D D' Φ := ⟨hinj, hinj', hverts, hnb⟩
  have hmem : ∀ Q, ∀ L ∈ solid Q, Φ L ∈ solid' Q := fun Q L hL => by
    obtain ⟨R, hR, hR', -⟩ | ⟨i, hi⟩ := (hrel L (Φ L)).2 rfl
    · exact h.solid_unique R Q L hR hL ▸ hR'
    · exact absurd hL (h.list_not_solid i L (List.of_mem_zip hi).1 Q)
  refine ⟨Φ, hiso, fun γ L => ?_, fun L => ?_⟩
  · refine h.forall_of_nb (Q := fun L => Φ (γ * L.1, L.2) = (γ * (Φ L).1, (Φ L).2))
      (fun s hs => hiso.map_mul_nb γ s hs) (fun Q L hL => ?_) L
    refine (hrel _ _).1 (.inl ⟨_, hmove γ Q L hL, hmove' γ Q _ (hmem Q L hL), ?_⟩)
    have e : univ.image (D'.liftVert (Φ L)) = univ.image (D.liftVert L) := hverts L
    simp only [tetVerts, funext (D.liftVert_mul γ L), funext (D'.liftVert_mul γ (Φ L))]
    have eq1 : ∀ v : Fin 4 → P, univ.image (fun a => γ • v a) = (univ.image v).image (γ • ·) :=
      fun v => (image_image (f := v) (g := (γ • ·))).symm
    rw [eq1, eq1, e]
  · refine h.forall_of_nb (Q := fun L => Development.IsEvenAt D D' Φ L)
      (fun s hs => hiso.isEvenAt_nb hor hor' s hs) (fun Q L hL => ?_) L
    intro σ hσ
    refine sign_eq_one_of_isPositiveTetrahedron (hpos' Q _ (hmem Q L hL)) ?_
    have e : (f ∘ D'.liftVert (Φ L)) ∘ σ = f ∘ D.liftVert L := funext fun a => congrArg f (hσ a)
    rw [e]
    exact hpos Q L hL

end SpineCalculus

end
