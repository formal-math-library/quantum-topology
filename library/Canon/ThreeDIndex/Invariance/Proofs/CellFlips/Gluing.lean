/-
The gluings of a triangulation modelled on a system of tetrahedra.
-/
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Models
import Canon.ThreeDIndex.Invariance.Proofs.MoveCriteria

/-!
# The gluings of a modelled triangulation

In a development modelled on a system of tetrahedra a mate of a node at the triangle of a side
gives the neighbour, the deck transformation and the gluing permutation there, and nodes connected
by mates around a pair of sites have their corners at these sites in one vertex of the cusp
triangulation.

## Main results

* `SpineCalculus.CellFlips.IsNodeModel.eq_neighbour`: a mate is the neighbour.
* `SpineCalculus.CellFlips.IsNodeModel.vertexAt_eq`: corners around two sites are one.
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι : Type*} [DecidableEq ι]

/-- Two injective numberings of four points differ by a permutation. -/
theorem exists_perm_eq {v w : Fin 4 → ι} (hw : Injective w)
    (h : Finset.univ.image w ⊆ Finset.univ.image v) : ∃ π : Perm (Fin 4), ∀ o, v (π o) = w o := by
  have hc : ∀ o, ∃ c, v c = w o := fun o => by
    simpa using h (Finset.mem_image_of_mem w (Finset.mem_univ o))
  choose f hf using hc
  have hinj : Injective f := fun a b e => hw (by rw [← hf a, ← hf b, e])
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, hf⟩

/-- Two numberings with one triangle differ by a permutation that takes apex to apex. -/
theorem exists_perm_side {v w : Fin 4 → ι} (hv : Injective v) (hw : Injective w) {a b : Fin 4}
    (h : (Finset.univ.erase a).image w = (Finset.univ.erase b).image v) :
    ∃ π : Perm (Fin 4), π a = b ∧ ∀ o, o ≠ a → v (π o) = w o := by
  have hne : ∀ o, o ≠ a → w o ≠ v b := fun o ho e => by
    obtain ⟨c, hc, e'⟩ := Finset.mem_image.1
      (h ▸ Finset.mem_image_of_mem w (Finset.mem_erase.2 ⟨ho, Finset.mem_univ o⟩))
    exact Finset.ne_of_mem_erase hc (hv (e'.trans e))
  have hinj : Injective (update w a (v b)) := fun o o' e => by
    by_cases ho : o = a <;> by_cases ho' : o' = a
    · rw [ho, ho']
    · rw [ho, update_self, update_of_ne ho'] at e
      exact absurd e.symm (hne o' ho')
    · rw [ho', update_self, update_of_ne ho] at e
      exact absurd e (hne o ho)
    · rw [update_of_ne ho, update_of_ne ho'] at e
      exact hw e
  obtain ⟨π, hπ⟩ := exists_perm_eq (v := v) hinj fun x hx => by
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hx
    rcases eq_or_ne o a with rfl | ho
    · simp
    · rw [update_of_ne ho]
      exact Finset.image_subset_image (Finset.erase_subset _ _)
        (h ▸ Finset.mem_image_of_mem w (Finset.mem_erase.2 ⟨ho, Finset.mem_univ o⟩))
  exact ⟨π, hv ((hπ a).trans (update_self ..)),
    fun o ho => (hπ o).trans (update_of_ne ho _ _)⟩

/-- The other places go to the other places. -/
theorem erase_apply (π : Perm (Fin 4)) (a : Fin 4) :
    Finset.univ.erase (π a) = (Finset.univ.erase a).image π := by
  rw [Finset.image_erase π.injective, Finset.image_univ_equiv]

/-- A triangle of four numbered points is one of their sides. -/
theorem exists_side_image {v : Fin 4 → ι} (hv : Injective v) {t : Finset ι}
    (hts : t ⊆ Finset.univ.image v) (ht : t.card = 3) :
    ∃ b, (Finset.univ.erase b).image v = t := by
  have e : (Finset.univ.filter fun c => v c ∈ t).image v = t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨c, hc, e⟩ => e ▸ hc, fun hx => ?_⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hts hx)
    exact ⟨c, hx, rfl⟩
  have h3 : ∀ s : Finset (Fin 4), s.card = 3 → ∃ b, Finset.univ.erase b = s := by decide
  obtain ⟨b, hb⟩ := h3 (Finset.univ.filter fun c => v c ∈ t)
    (by rwa [← Finset.card_image_of_injective _ hv, e])
  exact ⟨b, by rw [hb, e]⟩

variable {G : Type*} [Group G] [MulAction G ι] {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {D : Development T G ι} {node : T.Tet → Node ι}
  {ok : Node ι → Prop} {vs : Node ι → Finset ι} {R : Node ι → Node ι → Finset ι → Prop}
  (hR : IsNodeSystem G ok vs R) (hM : IsNodeModel D node ok vs R)

include hR hM

/-- Equal moved nodes come from one tetrahedron and one element. -/
theorem IsNodeModel.eq_of_move_eq {γ γ' : G} {t t' : T.Tet}
    (e : moveNode γ (node t) = moveNode γ' (node t')) : γ = γ' ∧ t = t' :=
  Prod.ext_iff.1 ((hM.existsUnique _ (hM.node_spec hR (γ, t)).1).unique
    (y₁ := (γ, t)) (y₂ := (γ', t')) rfl e.symm)

/-- **A mate is the neighbour.** A mate at the triangle of a side, with the vertices at the named
places, gives the neighbouring side, the deck transformation and the gluing permutation. -/
theorem IsNodeModel.eq_neighbour {t t' : T.Tet} {γ : G} {x y : Perm (Fin 4)} {a : Fin 4}
    (hv : ∀ o, o ≠ a → γ • D.vertex t' (y o) = D.vertex t (x o))
    (hm : R (node t) (moveNode γ (node t'))
      ((Finset.univ.erase (x a)).image (D.vertex t))) :
    T.neighbourSide t (x a) = (t', y a) ∧ D.deck t (x a) = γ ∧
      T.gluingPerm t (x a) = y * x⁻¹ := by
  obtain ⟨hγ, ht⟩ := hM.eq_of_move_eq hR (hR.unique _ _ _ _ (hM.ok_node t)
    (hM.verts t ▸ Finset.image_subset_image (Finset.erase_subset _ _))
    (by simp [Finset.card_image_of_injective _ (hM.injective t)]) hm (hM.mate t (x a)))
  have hside : y a = (T.neighbourSide t (x a)).2 := by
    by_contra hne
    obtain ⟨v, hv'⟩ := (T.gluingPerm t (x a)).surjective (y a)
    have hva : v ≠ x a := fun e => hne (by rw [← hv', e, T.gluingPerm_apply_self])
    obtain ⟨o, rfl⟩ := x.surjective v
    have ho : o ≠ a := fun e => hva (e ▸ rfl)
    refine ho (y.injective (hM.injective t' (MulAction.injective γ ?_)))
    show γ • D.vertex t' (y o) = γ • D.vertex t' (y a)
    rw [hv o ho, ← hv', hγ, ht, D.vertex_neighbour _ _ _ hva]
  have hn : T.neighbourSide t (x a) = (t', y a) := Prod.ext ht.symm hside.symm
  refine ⟨hn, hγ.symm, D.gluingPerm_eq _ ?_ (hM.injective _) fun v hva => ?_⟩
  · rw [hn, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
  · obtain ⟨o, rfl⟩ := x.surjective v
    rw [← hγ, hn, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    exact hv o fun e => hva (e ▸ rfl)

/-- The neighbour of a side is a mate at its triangle. -/
theorem IsNodeModel.move_eq_of_rel {t : T.Tet} {b : Fin 4} {u : Node ι}
    (h : R (node t) u ((Finset.univ.erase b).image (D.vertex t))) :
    u = moveNode (D.deck t b) (node (T.neighbourSide t b).1) :=
  hR.unique _ _ _ _ (hM.ok_node t)
    (hM.verts t ▸ Finset.image_subset_image (Finset.erase_subset _ _))
    (by simp [Finset.card_image_of_injective _ (hM.injective t)]) h (hM.mate t b)

/-- A node with a triangle is a moved tetrahedron with vertices at the named places. -/
theorem IsNodeModel.exists_move_eq {u : Node ι} (hu : ok u) {w : Fin 4 → ι} (hw : Injective w)
    {a : Fin 4} (h : (Finset.univ.erase a).image w ⊆ vs u) :
    ∃ (γ : G) (t : T.Tet) (π : Perm (Fin 4)), moveNode γ (node t) = u ∧
      ∀ o, o ≠ a → γ • D.vertex t (π o) = w o := by
  obtain ⟨⟨γ, t⟩, rfl, -⟩ := hM.existsUnique u hu
  have hv : Injective fun i => γ • D.vertex t i := (MulAction.injective γ).comp (hM.injective t)
  rw [(hM.node_spec hR (γ, t)).2] at h
  obtain ⟨b, hb⟩ := exists_side_image hv h (by simp [Finset.card_image_of_injective _ hw])
  obtain ⟨π, -, hπ⟩ := exists_perm_side hv hw hb.symm
  exact ⟨γ, t, π, rfl, hπ⟩

/-- **Corners around two sites are one**: nodes connected by mates at triangles with two sites
have one vertex of the cusp triangulation there. -/
theorem IsNodeModel.vertexAt_eq
    (hsymm : ∀ u v t, R u v t → R v u t) (hspec : ∀ u v t, R u v t → t ⊆ vs u ∧ t.card = 3)
    {σ : Finset ι} {u u' : Node ι}
    (hc : Relation.EqvGen (fun v v' => ∃ t, σ ⊆ t ∧ R v v' t) u u') {z z' : G × T.Tet}
    (hz : moveNode z.1 (node z.2) = u) (hz' : moveNode z'.1 (node z'.2) = u') {a c a' c' : Fin 4}
    (hac : a ≠ c) (hac' : a' ≠ c') (ha : z.1 • D.vertex z.2 a ∈ σ) (hc' : z.1 • D.vertex z.2 c ∈ σ)
    (ea : z'.1 • D.vertex z'.2 a' = z.1 • D.vertex z.2 a)
    (ec : z'.1 • D.vertex z'.2 c' = z.1 • D.vertex z.2 c) :
    T.vertexAt ⟨(z.2, a, c), hac⟩ = T.vertexAt ⟨(z'.2, a', c'), hac'⟩ := by
  set x := z.1 • D.vertex z.2 a
  set y := z.1 • D.vertex z.2 c
  set w := T.vertexAt ⟨(z.2, a, c), hac⟩
  -- the vertex at a node
  let Q : Node ι → Prop := fun u => ∃ (z : G × T.Tet) (a c : Fin 4) (hne : a ≠ c),
    moveNode z.1 (node z.2) = u ∧ z.1 • D.vertex z.2 a = x ∧ z.1 • D.vertex z.2 c = y ∧
      T.vertexAt ⟨(z.2, a, c), hne⟩ = w
  have step : ∀ v v' t, σ ⊆ t → R v v' t → Q v → Q v' := by
    rintro v v' t hσt hr ⟨⟨γ, s⟩, a, c, hne, rfl, hxa, hyc, hw⟩
    obtain ⟨hts, h3⟩ := hspec _ _ _ hr
    have hinv : ∀ p : ι, p ∈ t → γ⁻¹ • p ∈ t.image (γ⁻¹ • ·) := fun p =>
      Finset.mem_image_of_mem _
    obtain ⟨b, hb⟩ := exists_side_image (hM.injective s) (t := t.image (γ⁻¹ • ·))
      (fun p hp => by
        obtain ⟨p, hpt, rfl⟩ := Finset.mem_image.1 hp
        have := hts hpt
        rw [(hM.node_spec hR (γ, s)).2] at this
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
        simp [Development.liftVert])
      (by rwa [Finset.card_image_of_injective _ (MulAction.injective _)])
    have hr' := hR.rel_move γ⁻¹ _ _ _ hr
    rw [← moveNode_mul, inv_mul_cancel, moveNode_one, ← hb] at hr'
    have hv' := congrArg (moveNode γ) (hM.move_eq_of_rel hR hr')
    rw [← moveNode_mul, mul_inv_cancel, moveNode_one, ← moveNode_mul] at hv'
    have hside : ∀ i, γ • D.vertex s i ∈ σ → i ≠ b := fun i hi e => by
      have := hinv _ (hσt hi)
      rw [inv_smul_smul, ← hb, e] at this
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.1 this
      exact Finset.ne_of_mem_erase hj (hM.injective s ej)
    have hab := hside a (hxa.symm ▸ ha)
    have hcb := hside c (hyc.symm ▸ hc')
    refine ⟨(γ * D.deck s b, (T.neighbourSide s b).1), T.gluingPerm s b a, T.gluingPerm s b c,
      (T.gluingPerm s b).injective.ne hne, hv'.symm, ?_, ?_, ?_⟩
    · simp only [mul_smul, D.vertex_neighbour s b a hab, hxa]
    · simp only [mul_smul, D.vertex_neighbour s b c hcb, hyc]
    · rw [← T.vertexAt_gluingPerm s b a c hab hcb hne, hw]
  have hiff : Q u ↔ Q u' := by
    clear hz hz'
    induction hc with
    | rel v v' h =>
      obtain ⟨t, hσt, hr⟩ := h
      exact ⟨step v v' t hσt hr, step v' v t hσt (hsymm _ _ _ hr)⟩
    | refl v => rfl
    | symm v v' _ ih => exact ih.symm
    | trans v v' v'' _ _ ih ih' => exact ih.trans ih'
  obtain ⟨⟨γ, s⟩, a₁, c₁, hne, e, hxa, hyc, hw⟩ := hiff.1 ⟨z, a, c, hac, hz, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hM.eq_of_move_eq hR (e.trans hz'.symm)
  obtain rfl : a₁ = a' := hM.injective _ (MulAction.injective _ (hxa.trans ea.symm))
  obtain rfl : c₁ = c' := hM.injective _ (MulAction.injective _ (hyc.trans ec.symm))
  exact hw.symm

end SpineCalculus.CellFlips

end
