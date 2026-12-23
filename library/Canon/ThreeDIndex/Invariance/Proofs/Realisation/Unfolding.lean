/-
The lifts of a triangulation unfolded along a layout.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Reading

/-!
# Unfoldings along a layout

An unfolding of an equivariant layout of the cells describes the lifts of a triangulation as the
translates of glued representatives of the tetrahedra of the layout, with their sites as ideal
vertices and glued as they are.  Then the lifts correspond to the tetrahedra of the layout and
gluing to mates.

## Main definitions

* `SpineCalculus.Realisation.IsUnfolding`: unfoldings along a layout.
* `SpineCalculus.Realisation.IsUnfolding.node`, `num`, `triangle`: the tetrahedron, the sites and
  the triangles of a lift.

## Main results

* `SpineCalculus.Realisation.IsUnfolding.mate_nextSide`: glued lifts are mates.
* `SpineCalculus.Realisation.IsUnfolding.isReading`: an unfolding reads the lifts.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus.Realisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {L : Layout (CuspSite hS g)}

/-- The lifts of the triangulation are the translates of the representatives, with their sites as
ideal vertices and glued as they are. -/
structure IsUnfolding (Q : L.OrbitData (cuspSiteAction (hΓ := hS) hk h))
    (e : S.Γ × Q.Tet → T.Lift S) (v : T.Lift S → Fin 4 → OnePoint ℂ) : Prop where
  bijective : Bijective e
  smul : ∀ (γ δ : S.Γ) t, e (γ * δ, t) = SpineCalculus.Lift.smul γ (e (δ, t))
  hasIdealVertices : ∀ x : T.Lift S, x.HasIdealVertices (v x)
  vertex : ∀ γ t c, v (e (γ, t)) c = cuspPoint hS g (γ • Q.vertex t c)
  glued : ∀ (γ : S.Γ) f,
    (e (γ, (Q.side (f, false)).1)).IsGlued (Q.side (f, false)).2
        (e (γ * Q.deck f, (Q.side (f, true)).1)) ∧
      (T.neighbourSide (e (γ, (Q.side (f, false)).1)).tet (Q.side (f, false)).2).2 =
        (Q.side (f, true)).2

namespace IsUnfolding

variable {Q : L.OrbitData (cuspSiteAction (hΓ := hS) hk h)} {e : S.Γ × Q.Tet → T.Lift S}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} (H : IsUnfolding Q e v)
  (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)
  (hE : L.IsEquivariant (cuspSiteAction (hΓ := hS) hk h))

/-- The element and the representative of a lift. -/
def address (x : T.Lift S) : S.Γ × Q.Tet :=
  (Equiv.ofBijective e H.bijective).symm x

/-- The tetrahedron of the layout of a lift. -/
def node (x : T.Lift S) : Node (CuspSite hS g) :=
  moveNode (H.address x).1 (Q.node (H.address x).2)

/-- The numbered sites of a lift. -/
def num (x : T.Lift S) : Fin 4 → CuspSite hS g := fun c =>
  (H.address x).1 • Q.vertex (H.address x).2 c

/-- The triangle of a side of a lift. -/
def triangle (p : T.Lift S × Fin 4) : Finset (CuspSite hS g) :=
  (Finset.univ.erase p.2).image (H.num p.1)

/-- The address of a translate. -/
theorem address_apply (p : S.Γ × Q.Tet) : H.address (e p) = p :=
  (Equiv.ofBijective e H.bijective).symm_apply_apply p

/-- The tetrahedron of a translate. -/
theorem node_apply (γ : S.Γ) (t : Q.Tet) : H.node (e (γ, t)) = moveNode γ (Q.node t) := by
  rw [node, address_apply]

/-- The sites of a translate. -/
theorem num_apply (γ : S.Γ) (t : Q.Tet) : H.num (e (γ, t)) = fun c => γ • Q.vertex t c := by
  funext c
  rw [num, address_apply]

/-- The ideal vertices are the points of the sites. -/
theorem v_eq (x : T.Lift S) : v x = fun c => cuspPoint hS g (H.num x c) := by
  obtain ⟨⟨γ, t⟩, rfl⟩ := H.bijective.surjective x
  funext c
  rw [H.vertex, H.num_apply]

/-- Each tetrahedron of the layout is that of a lift. -/
theorem exists_node_eq {u : Node (CuspSite hS g)} (hu : L.IsTet (cuspSites (hΓ := hS) hk h) u) :
    ∃ x, H.node x = u := by
  obtain ⟨p, hp, -⟩ := Q.existsUnique_moveNode u hu
  exact ⟨e p, (H.node_apply p.1 p.2).trans hp⟩

include H hE

/-- The lifts are tetrahedra of the layout. -/
theorem isTet_node (x : T.Lift S) : L.IsTet (cuspSites (hΓ := hS) hk h) (H.node x) :=
  (hE.isTet (Q.isTet _) _).1

/-- The sites of a lift number its tetrahedron. -/
theorem isNumbering_num (x : T.Lift S) :
    IsNumbering (cuspSites (hΓ := hS) hk h) L (H.node x) (H.num x) :=
  (Q.isNumbering _).smul hE (Q.isTet _) _

/-- Different lifts are different tetrahedra. -/
theorem node_injective : Injective H.node := by
  intro x y he
  obtain ⟨⟨γ, t⟩, rfl⟩ := H.bijective.surjective x
  obtain ⟨⟨δ, u⟩, rfl⟩ := H.bijective.surjective y
  rw [H.node_apply, H.node_apply] at he
  exact congrArg e ((Q.existsUnique_moveNode _ (hE.isTet (Q.isTet t) γ).1).unique
    (y₁ := (γ, t)) (y₂ := (δ, u)) rfl he.symm)

/-- The ideal vertices are the points of the vertices of the tetrahedron. -/
theorem range_v (x : T.Lift S) :
    range (v x) = cuspPoint hS g '' (L.verts (H.node x) : Set (CuspSite hS g)) := by
  rw [H.v_eq, ← (H.isNumbering_num hE x).image_eq, Finset.coe_image, Finset.coe_univ,
    image_univ]
  exact range_comp (cuspPoint hS g) (H.num x)

variable [T2Space M] [CompactSpace M]

include hL

/-- **Glued lifts are mates**, along one triangle. -/
theorem mate_nextSide (p : T.Lift S × Fin 4) :
    L.Mate (cuspSites (hΓ := hS) hk h) (H.node p.1) (H.node (nextSide p).1) (H.triangle p) ∧
      H.triangle (nextSide p) = H.triangle p := by
  suffices hfwd : ∀ (γ : S.Γ) f,
      nextSide (e (γ, (Q.side (f, false)).1), (Q.side (f, false)).2) =
        (e (γ * Q.deck f, (Q.side (f, true)).1), (Q.side (f, true)).2) ∧
      L.Mate (cuspSites (hΓ := hS) hk h) (H.node (e (γ, (Q.side (f, false)).1)))
        (H.node (e (γ * Q.deck f, (Q.side (f, true)).1)))
        (H.triangle (e (γ, (Q.side (f, false)).1), (Q.side (f, false)).2)) ∧
      H.triangle (e (γ * Q.deck f, (Q.side (f, true)).1), (Q.side (f, true)).2) =
        H.triangle (e (γ, (Q.side (f, false)).1), (Q.side (f, false)).2) by
    obtain ⟨x, c⟩ := p
    obtain ⟨⟨γ, t⟩, rfl⟩ := H.bijective.surjective x
    obtain ⟨⟨f, d⟩, hf⟩ := Q.side.surjective (t, c)
    obtain ⟨rfl, rfl⟩ : (Q.side (f, d)).1 = t ∧ (Q.side (f, d)).2 = c := Prod.ext_iff.1 hf
    cases d with
    | false =>
      obtain ⟨h1, h2, h3⟩ := hfwd γ f
      rw [h1]
      exact ⟨h2, h3⟩
    | true =>
      obtain ⟨h1, h2, h3⟩ := hfwd (γ * (Q.deck f)⁻¹) f
      rw [inv_mul_cancel_right] at h1 h2 h3
      rw [← h1, nextSide_involutive, h1]
      exact ⟨h3 ▸ h2.symm, h3.symm⟩
  intro γ f
  have htri : ∀ δ t c, H.triangle (e (δ, t), c) =
      ((Finset.univ.erase c).image (Q.vertex t)).image (δ • ·) := fun δ t c => by
    rw [triangle, H.num_apply, Finset.image_image]
    rfl
  refine ⟨nextSide_eq (H.glued γ f).1 (H.glued γ f).2, ?_, ?_⟩
  · rw [H.node_apply, H.node_apply, htri, moveNode_mul]
    exact hE.mate hL (Q.mate f) γ
  · have herase : Finset.univ.erase (Q.side (f, true)).2 =
        (Finset.univ.erase (Q.side (f, false)).2).image (Q.perm f) := by
      rw [Finset.image_erase (Q.perm f).injective, Finset.image_univ_equiv, Q.perm_apex]
    rw [htri, htri, herase, Finset.image_image, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun c hc => ?_
    simp only [comp_apply, mul_smul]
    rw [Q.vertex_glue f c (Finset.ne_of_mem_erase hc)]

/-- **An unfolding reads the lifts** as the tetrahedra of the layout. -/
theorem isReading : IsReading h hk L v H.node where
  hasIdealVertices := H.hasIdealVertices
  bijOn := ⟨fun x _ => H.isTet_node hE x, (H.node_injective hE).injOn, fun _ hu =>
    (H.exists_node_eq hu).imp fun _ hx => ⟨mem_univ _, hx⟩⟩
  range_v := H.range_v hE
  isPositive x A s hx := by
    have hn := H.isNumbering_num hE x
    rw [hx] at hn
    rw [H.v_eq]
    exact (isPositiveTetrahedron_iff_coneDet_pos (fun _ => (vec_cuspSite_mem _).1)
      (fun _ => (vec_cuspSite_mem _).2.1) fun _ => (vec_cuspSite_mem _).2.2).2 hn.2
  mate p t ht := by
    have hp : sideVertices v p = cuspPoint hS g '' (H.triangle p : Set (CuspSite hS g)) := by
      rw [sideVertices, triangle, H.v_eq, Finset.coe_image, image_image, Finset.coe_erase,
        Finset.coe_univ]
      congr 1
      ext c
      simp
    rw [Finset.coe_injective ((cuspPoint_injective (hΓ := hS) h).image_injective (ht.trans hp))]
    exact (H.mate_nextSide hL hE p).1

end IsUnfolding

end SpineCalculus.Realisation

end
