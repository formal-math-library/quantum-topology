/-
Developed triangulations modelled on one system are linked.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Models

/-!
# Matching models of one system

Two models of one system differ by a renumbering when their numberings agree in orientation on
some nodes from which all nodes are reached through mates, as the gluings of both are odd.  Then
one is 1-efficient when the other is, and they are linked.

## Main results

* `SpineCalculus.MoveTransport.Renumbering.isOneEfficient`: renumbering keeps 1-efficiency.
* `SpineCalculus.IsIndexLinked.of_gauge`: linking does not depend on the base lifts.
* `SpineCalculus.CellFlips.isOneEfficient_and_isIndexLinked_of_isNodeModel`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open SpineCalculus.PolygonFlips
open scoped Manifold Classical

namespace SpineCalculus

namespace MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- **Renumbering keeps 1-efficiency.** -/
theorem Renumbering.isOneEfficient (R : Renumbering T T') (hT : T.IsTorusCusped)
    (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient) : T'.IsOneEfficient := by
  refine hT'.isOneEfficient_iff.2 ?_
  rintro ⟨k, Q, ω, hω, hle, ⟨t₀, ht₀⟩, hsum⟩
  refine hT.isOneEfficient_iff.1 hE ?_
  let p : T.Tet → Fin 3 ≃ Fin 3 := fun t => Equiv.ofBijective _ (relabelType_bijective (R.num t))
  have e : ∀ t j, ThreeDIndex.edgeSum T.incidence (k ∘ R.edgeEquiv) t j =
      ThreeDIndex.edgeSum T'.incidence k (R.tet t) (p t j) := fun t j => by
    simp only [ThreeDIndex.edgeSum]
    rw [← R.edgeEquiv.sum_comp (fun x => k x * T'.incidence x (R.tet t) (p t j))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [comp_apply, GluedTetrahedra.incidence, p, Equiv.ofBijective_apply, R.edgeCount_eq]
  refine ⟨k ∘ R.edgeEquiv, fun t => (p t).symm (Q (R.tet t)), fun t => ω (R.tet t),
    fun t j hj => ?_, fun t => ?_, ⟨R.tet.symm t₀, ?_⟩, ?_⟩
  · rw [e]
    exact hω _ _ fun h => hj (((p t).symm_apply_apply j).symm.trans (congrArg (p t).symm h))
  · rw [e, Equiv.apply_symm_apply]
    exact hle _
  · simp only [e, Equiv.apply_symm_apply]
    exact ht₀
  · simp only [comp_apply]
    rw [R.edgeEquiv.sum_comp k, R.tet.sum_comp ω]
    exact hsum

end MoveTransport

variable {M : Type*} [TopologicalSpace M] {G P A : Type*} [Group G] [MulAction G P]
  [AddCommGroup A] {T T' : GluedTetrahedra M} {D : Development T G P} {D' : Development T' G P}
  {ξ : Shift G P A}

/-- The holonomy of changed base lifts. -/
theorem Development.holonomy_gauge_eq (k : T.Tet → G) :
    (D.gauge k).holonomy ξ = D.holonomy ξ :=
  AddMonoidHom.ext (D.holonomy_gauge ξ k)

/-- Faithfulness does not depend on the base lifts. -/
theorem Development.IsFaithful.gauge (h : D.IsFaithful ξ) (k : T.Tet → G) :
    (D.gauge k).IsFaithful ξ := fun φ => by
  rw [Development.holonomy_gauge_eq]
  exact h φ

/-- **Linking does not depend on the base lifts.** -/
theorem IsIndexLinked.of_gauge {k : T.Tet → G} (h : IsIndexLinked ξ (D.gauge k) D') :
    IsIndexLinked ξ D D' := by
  unfold IsIndexLinked at h ⊢
  rwa [Development.holonomy_gauge_eq] at h

namespace CellFlips

variable {ι : Type*} [DecidableEq ι] {H : Type*} [Group H] [MulAction H ι]
  {U U' : GluedTetrahedra M} {E : Development U H ι} {E' : Development U' H ι}
  {node : U.Tet → Node ι} {node' : U'.Tet → Node ι} {ok : Node ι → Prop}
  {vs : Node ι → Finset ι} {R : Node ι → Node ι → Finset ι → Prop}

/-- **Models of one system differ by a renumbering** when they agree in orientation at nodes
reached from every node. -/
theorem exists_renumbering_of_isNodeModel (hR : IsNodeSystem H ok vs R)
    (hD : IsNodeModel E node ok vs R) (hD' : IsNodeModel E' node' ok vs R)
    (hor : U.IsOrientedIdeal) (hor' : U'.IsOrientedIdeal) (Pos : Node ι → Prop)
    (hPos : ∀ (g : H) u, Pos (moveNode g u) → Pos u) (pos : (Fin 4 → ι) → Prop)
    (hsign : ∀ v (σ : Perm (Fin 4)), pos v → pos (v ∘ σ) → Perm.sign σ = 1)
    (hsmul : ∀ (g : H) v, pos v → pos fun a => g • v a)
    (hp : ∀ t, Pos (node t) → pos (E.vertex t)) (hp' : ∀ t, Pos (node' t) → pos (E'.vertex t))
    (hreach : ∀ u, ok u → ∃ w, Pos w ∧ Relation.ReflTransGen
      (fun a b => ∃ t, t ⊆ vs a ∧ t.card = 3 ∧ R a b t) u w) :
    ∃ (R' : MoveTransport.Renumbering U U') (k : U.Tet → H),
      MoveTransport.AgreesRenumbering R' E E' k := by
  obtain ⟨Φ, hiso, hequiv, hnode⟩ := exists_isLiftIso_of_isNodeModel hR hD hD'
  refine hiso.exists_renumbering hequiv fun z => ?_
  obtain ⟨w, hw, hchain⟩ := hreach _ (hD.node_spec hR z).1
  suffices key : ∀ u, Relation.ReflTransGen (fun a b => ∃ t, t ⊆ vs a ∧ t.card = 3 ∧ R a b t) u w →
      ∀ z : H × U.Tet, moveNode z.1 (node z.2) = u → Development.IsEvenAt E E' Φ z from
    key _ hchain z rfl
  intro u hu
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro z hz σ hσ
    have h1 : pos (E.liftVert z) := hsmul z.1 _ (hp _ (hPos z.1 _ (hz.symm ▸ hw)))
    have h2 : pos (E'.liftVert (Φ z)) :=
      hsmul (Φ z).1 _ (hp' _ (hPos (Φ z).1 _ (by rw [hnode, hz]; exact hw)))
    refine hsign _ σ h2 ?_
    rwa [show E'.liftVert (Φ z) ∘ σ = E.liftVert z from funext hσ]
  | @head a b hab _ ih =>
    intro z hz
    obtain ⟨t, ht, h3, hR'⟩ := hab
    obtain ⟨hok, hverts⟩ := hD.node_spec hR z
    rw [hz] at hok hverts
    have hinj : Injective (E.liftVert z) := E.injective_liftVert hD.injective z
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 fun h : tetVerts E.liftVert z ⊆ t => by
      have := Finset.card_le_card h
      rw [tetVerts, Finset.card_image_of_injective _ hinj, h3, Finset.card_univ,
        Fintype.card_fin] at this
      omega
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    have hside : sideVerts E.liftVert (z, c) = t := by
      refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hverts ▸ ht hy)
        exact Finset.mem_image_of_mem _
          (Finset.mem_erase.2 ⟨fun e => hxt (by obtain rfl := e; exact hy), Finset.mem_univ _⟩)
      · rw [sideVerts, Finset.card_image_of_injective _ hinj,
          Finset.card_erase_of_mem (Finset.mem_univ c), h3]
        rfl
    have hm := hR.rel_move z.1 _ _ _ (hD.mate z.2 c)
    rw [Finset.image_image, hz, ← moveNode_mul] at hm
    have hb := hR.unique _ _ _ _ hok ht h3 (show R a _ t by rw [← hside]; exact hm) hR'
    have := hiso.isEvenAt_nb hor hor' (E.liftNb (z, c)) (ih (E.liftNb (z, c)).1 hb)
    rwa [(E.isPairing_lift hD.injective).nb_nb] at this

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ}
  [IsAddTorsionFree A]

/-- **Models of one system are 1-efficient together and linked.** -/
theorem isOneEfficient_and_isIndexLinked_of_isNodeModel {ζ : Shift H ι A}
    (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hfree : ∀ (g : H) (p q : ι), p ≠ q → g • p = p → g • q = q → g = 1)
    (hR : IsNodeSystem H ok vs R)
    (hD : IsNodeModel E node ok vs R) (hD' : IsNodeModel E' node' ok vs R)
    (hor : U.IsOrientedIdeal) (hor' : U'.IsOrientedIdeal) (hE' : U'.IsOneEfficient)
    (Pos : Node ι → Prop) (hPos : ∀ (g : H) u, Pos (moveNode g u) → Pos u)
    (pos : (Fin 4 → ι) → Prop)
    (hsign : ∀ v (σ : Perm (Fin 4)), pos v → pos (v ∘ σ) → Perm.sign σ = 1)
    (hsmul : ∀ (g : H) v, pos v → pos fun a => g • v a)
    (hp : ∀ t, Pos (node t) → pos (E.vertex t)) (hp' : ∀ t, Pos (node' t) → pos (E'.vertex t))
    (hreach : ∀ u, ok u → ∃ w, Pos w ∧ Relation.ReflTransGen
      (fun a b => ∃ t, t ⊆ vs a ∧ t.card = 3 ∧ R a b t) u w) :
    U.IsOneEfficient ∧ (E.IsFaithful ζ → IsIndexLinked ζ E E') := by
  obtain ⟨R', k, hagree⟩ := exists_renumbering_of_isNodeModel hR hD hD' hor hor' Pos hPos pos
    hsign hsmul hp hp' hreach
  have hT := hor.isTorusCusped hM
  have hT' := hor'.isTorusCusped hM
  have hE := R'.symm.isOneEfficient hT' hT hE'
  exact ⟨hE, fun hf => MoveTransport.isIndexLinked_relabelling hM hfree hT hT' hE hE'
    hD'.injective hagree hf⟩

end CellFlips

end SpineCalculus

end
