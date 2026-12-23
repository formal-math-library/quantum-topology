/-
An unfolding is a model of its layout.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Linked
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Realise
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameLayout
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.MapVertex

/-!
# Unfoldings as models

A triangulation unfolded along a layout is developed on the sites by the numbered representatives
of the layout, as a model of the system of its tetrahedra.  At the points at infinity this is the
development of chosen lifts up to the base lifts, so linking of models gives linking of
realisations.

## Main definitions

* `SpineCalculus.siteShift`: the cusp shift read at the sites.
* `SpineCalculus.Realisation.IsUnfolding.tetEquiv`, `development`: the representatives as the
  tetrahedra, and the development.

## Main results

* `SpineCalculus.Realisation.IsUnfolding.isNodeModel_development`
* `SpineCalculus.Realisation.IsUnfolding.holonomy_cuspDevelopment`
* `SpineCalculus.Realisation.IsUnfolding.isIndexLinked_iff`
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling SpineCalculus.Realisation
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} (hS : S.IsOriented) {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b)

/-- The cusp shift read at the sites. -/
def siteShift : Shift S.Γ (CuspSite hS g) (Fin k → ℂ) :=
  letI := cuspAction hS
  (cuspShift hS h).comap (cuspOf (hΓ := hS) h) (cuspOf_smul hS h)

omit [T2Space M] [CompactSpace M] in
include h in
/-- Only the identity fixes two sites. -/
theorem eq_one_of_smul_site_eq (hk : 0 < k) {γ : S.Γ} {p q : CuspSite hS g} (hpq : p ≠ q)
    (hp : γ • p = p) (hq : γ • q = q) : γ = 1 := by
  refine (cuspSiteAction hk h).eq_one_of_smul_eq (A := {p, q}) ?_ ?_
  · rw [Finset.card_pair hpq]
    exact one_lt_two
  · rw [Finset.smul_finset_insert, Finset.smul_finset_singleton, hp, hq]

namespace Realisation.IsUnfolding

variable {hS h} {hk : 0 < k} {L : Layout (CuspSite hS g)}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {T : GluedTetrahedra M}
  {Q : L.OrbitData (cuspSiteAction (hΓ := hS) hk h)} {e : S.Γ × Q.Tet → T.Lift S}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} (H : IsUnfolding Q e v)

include H in
omit [T2Space M] [CompactSpace M] in
/-- A translate has the tetrahedron of its representative. -/
theorem tet_apply (γ : S.Γ) (q : Q.Tet) : (e (γ, q)).tet = (e (1, q)).tet := by
  conv_lhs => rw [← mul_one γ, H.smul]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The address of a translate. -/
theorem address_smul (γ : S.Γ) (x : T.Lift S) :
    H.address (SpineCalculus.Lift.smul γ x) = (γ * (H.address x).1, (H.address x).2) := by
  obtain ⟨⟨δ, q⟩, rfl⟩ := H.bijective.surjective x
  rw [← H.smul, H.address_apply, H.address_apply]

/-- The representatives of the layout as the tetrahedra of the triangulation. -/
def tetEquiv : T.Tet ≃ Q.Tet where
  toFun t := (H.address (SpineCalculus.Lift.base t)).2
  invFun q := (e (1, q)).tet
  left_inv t := by
    set p := H.address (SpineCalculus.Lift.base t)
    calc (e (1, p.2)).tet = (e p).tet := (H.tet_apply p.1 p.2).symm
      _ = (SpineCalculus.Lift.base (S := S) t).tet := congrArg GluedTetrahedra.Lift.tet
          ((Equiv.ofBijective e H.bijective).apply_symm_apply _)
      _ = t := SpineCalculus.Lift.base_tet t
  right_inv q := by
    obtain ⟨γ, hγ, -⟩ := SpineCalculus.Lift.exists_eq_smul_base (e (1, q))
    conv_rhs => rw [show q = (H.address (e (1, q))).2 by rw [H.address_apply]]
    conv_rhs => rw [← hγ, H.address_smul]

/-- The representative of a lift is that of its tetrahedron. -/
theorem address_snd (x : T.Lift S) : (H.address x).2 = H.tetEquiv x.tet := by
  obtain ⟨γ, hγ, -⟩ := SpineCalculus.Lift.exists_eq_smul_base x
  conv_lhs => rw [← hγ, H.address_smul]
  rfl

/-- A lift from its element and its tetrahedron. -/
theorem apply_address (x : T.Lift S) : e ((H.address x).1, H.tetEquiv x.tet) = x := by
  rw [← H.address_snd]
  exact (Equiv.ofBijective e H.bijective).apply_symm_apply x

/-- The tetrahedron of the lift of a representative. -/
theorem tet_apply_tetEquiv (γ : S.Γ) (t : T.Tet) : (e (γ, H.tetEquiv t)).tet = t :=
  (H.tet_apply γ _).trans (H.tetEquiv.symm_apply_apply t)

/-- The element of the lift across a side of a representative. -/
def sideDeck (t : T.Tet) (b : Fin 4) : S.Γ :=
  (H.address (neighbourLift (e (1, H.tetEquiv t)) b)).1

/-- Translated representatives are glued by the elements of the sides. -/
theorem isGlued_sideDeck (γ : S.Γ) (t : T.Tet) (b : Fin 4) :
    (e (γ, H.tetEquiv t)).IsGlued b
      (e (γ * H.sideDeck t b, H.tetEquiv (T.neighbourSide t b).1)) := by
  have hg := isGlued_neighbourLift (e (1, H.tetEquiv t)) b
  have e1 : e (H.sideDeck t b, H.tetEquiv (T.neighbourSide t b).1) =
      neighbourLift (e (1, H.tetEquiv t)) b := by
    rw [← H.tet_apply_tetEquiv 1 t, ← hg.1, H.tet_apply_tetEquiv 1 t]
    exact H.apply_address _
  rw [show e (γ, H.tetEquiv t) = SpineCalculus.Lift.smul γ (e (1, H.tetEquiv t)) by
    rw [← H.smul, mul_one], H.smul, e1]
  exact SpineCalculus.Lift.isGlued_smul hg γ

/-- **The development of an unfolding on the sites**, by the numbered representatives. -/
def development : Development T S.Γ (CuspSite hS g) where
  vertex t := Q.vertex (H.tetEquiv t)
  deck := H.sideDeck
  deck_neighbour t b := by
    have hg := SpineCalculus.Lift.isGlued_smul
      (SpineCalculus.Lift.isGlued_symm (H.isGlued_sideDeck 1 t b)) (H.sideDeck t b)⁻¹
    rw [← H.smul, ← H.smul, one_mul, mul_one, inv_mul_cancel, H.tet_apply_tetEquiv] at hg
    conv_lhs => rw [sideDeck, ← eq_neighbourLift hg, H.address_apply]
  vertex_neighbour t b i hi := by
    have hv := vert_eq_of_isGlued H.hasIdealVertices (H.isGlued_sideDeck 1 t b) hi
    rw [H.tet_apply_tetEquiv, one_mul, H.vertex, H.vertex, one_smul] at hv
    exact cuspPoint_injective (hΓ := hS) h hv

/-- **An unfolding is a model of the system of the layout.** -/
theorem isNodeModel_development (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)
    (hE : L.IsEquivariant (cuspSiteAction (hΓ := hS) hk h)) :
    CellFlips.IsNodeModel H.development (fun t => Q.node (H.tetEquiv t))
      (L.IsTet (cuspSites (hΓ := hS) hk h)) L.verts (L.Mate (cuspSites (hΓ := hS) hk h)) where
  injective t := (Q.isNumbering _).injective hL (Q.isTet _)
  ok_node t := Q.isTet _
  verts t := (Q.isNumbering _).image_eq.symm
  existsUnique u hu := by
    obtain ⟨p, hp, huniq⟩ := Q.existsUnique_moveNode u hu
    refine ⟨(p.1, H.tetEquiv.symm p.2), by simpa using hp, fun z hz => ?_⟩
    have := huniq (z.1, H.tetEquiv z.2) hz
    rw [← this]
    simp
  mate t c := by
    have hg := H.isGlued_sideDeck 1 t c
    have hm := (H.mate_nextSide hL hE (e (1, H.tetEquiv t), c)).1
    rw [show (nextSide (e (1, H.tetEquiv t), c)).1 = _ from (eq_neighbourLift hg).symm,
      H.node_apply, H.node_apply, moveNode_one, one_mul, IsUnfolding.triangle,
      H.num_apply] at hm
    simp only [one_smul] at hm
    exact hm

/-- At the simplices of cells the development is positive. -/
theorem coneDet_development {t : T.Tet} {A s : Finset (CuspSite hS g)}
    (ht : Q.node (H.tetEquiv t) = Sum.inl (A, s)) :
    0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ H.development.vertex t) := by
  have := Q.isNumbering (H.tetEquiv t)
  rw [ht] at this
  exact this.2

/-- **At the points at infinity the development is that of chosen lifts**, up to the base
lifts. -/
theorem cuspDevelopment_eq (hp : ∀ x c, IsParabolicFixedPoint S.Γ (v x c)) :
    letI := cuspAction hS
    SpineCalculus.Lift.cuspDevelopment hS v H.hasIdealVertices hp =
      (H.development.mapVertex (cuspOf (hΓ := hS) h) (cuspOf_smul hS h)).gauge
        fun t => (H.address (SpineCalculus.Lift.base t)).1 := by
  let _ := cuspAction hS
  set κ := fun t => (H.address (SpineCalculus.Lift.base (S := S) t)).1
  have hbase : ∀ t, e (κ t, H.tetEquiv t) = SpineCalculus.Lift.base t := fun t => by
    have := H.apply_address (SpineCalculus.Lift.base t)
    rwa [SpineCalculus.Lift.base_tet] at this
  have hvert : (SpineCalculus.Lift.cuspDevelopment hS v H.hasIdealVertices hp).vertex =
      fun t c => κ t • cuspOf (hΓ := hS) h (Q.vertex (H.tetEquiv t) c) := funext₂ fun t c => by
    rw [← cuspOf_smul hS h]
    refine Subtype.ext ?_
    show v (SpineCalculus.Lift.base t) c = cuspPoint hS g _
    rw [← hbase t, H.vertex]
  have hdeck : (SpineCalculus.Lift.cuspDevelopment hS v H.hasIdealVertices hp).deck =
      fun t c => κ t * H.sideDeck t c * (κ (T.neighbourSide t c).1)⁻¹ := funext₂ fun t c => by
    refine SpineCalculus.Lift.deck_eq_of_isGlued
      (SpineCalculus.Lift.exists_deck t c).choose_spec ?_
    rw [← hbase t, ← hbase (T.neighbourSide t c).1, ← H.smul, inv_mul_cancel_right]
    exact H.isGlued_sideDeck _ t c
  revert hvert hdeck
  generalize SpineCalculus.Lift.cuspDevelopment hS v H.hasIdealVertices hp = D₀
  intro hvert hdeck
  obtain ⟨vertex, deck, _, _⟩ := D₀
  simp only at hvert hdeck
  subst hvert hdeck
  rfl

/-- **The holonomy of the development of chosen lifts is that of the model.** -/
theorem holonomy_cuspDevelopment (hp : ∀ x c, IsParabolicFixedPoint S.Γ (v x c)) :
    letI := cuspAction hS
    (SpineCalculus.Lift.cuspDevelopment hS v H.hasIdealVertices hp).holonomy (cuspShift hS h) =
      H.development.holonomy (siteShift hS h) := by
  let _ := cuspAction hS
  refine AddMonoidHom.ext fun φ => ?_
  rw [H.cuspDevelopment_eq hp, Development.holonomy_gauge, Development.holonomy_mapVertex]
  rfl

/-- The holonomy of an unfolding of a realisation is faithful. -/
theorem isFaithful_development {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hT : IsRealised h hk R T v) : H.development.IsFaithful (siteShift hS h) := by
  let _ := cuspAction hS
  exact ((isLiftDevelopment_cuspDevelopment hS v H.hasIdealVertices
    hT.isParabolicFixedPoint).isFaithful hS h hM hT.isOrientedIdeal).congr
    (H.holonomy_cuspDevelopment hT.isParabolicFixedPoint)

variable {L₁ : Layout (CuspSite hS g)} {R₁ : Space → Finset (Fin 4 → CuspSite hS g)}
  {T₁ : GluedTetrahedra M} {Q₁ : L₁.OrbitData (cuspSiteAction (hΓ := hS) hk h)}
  {e₁ : S.Γ × Q₁.Tet → T₁.Lift S} {v₁ : T₁.Lift S → Fin 4 → OnePoint ℂ}

/-- **Realisations are linked exactly when their models are.** -/
theorem isIndexLinked_iff (H₁ : IsUnfolding Q₁ e₁ v₁) (hT : IsRealised h hk R T v)
    (hT₁ : IsRealised h hk R₁ T₁ v₁) :
    (letI := cuspAction hS; IsIndexLinked (cuspShift hS h) hT.development hT₁.development) ↔
      IsIndexLinked (siteShift hS h) H.development H₁.development := by
  let _ := cuspAction hS
  have e0 := H.holonomy_cuspDevelopment hT.isParabolicFixedPoint
  have e1 := H₁.holonomy_cuspDevelopment hT₁.isParabolicFixedPoint
  exact ⟨fun h' => h'.congr e0 e1, fun h' => h'.congr e0.symm e1.symm⟩

end Realisation.IsUnfolding

end SpineCalculus

end
