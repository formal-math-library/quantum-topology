/-
Bipyramids in developments.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Substitute

/-!
# Two adjacent nodes as a bipyramid

In a development modelled on a system, two mates that are no translates of each other come from
two different tetrahedra, and after a change of base lifts these are next to each other.  They are
then the bipyramid of a 2–3 move with the vertices of the two nodes as its five points.

## Main results

* `SpineCalculus.CellFlips.exists_gauged_bipyramid`: the bipyramid of a side with trivial deck.
* `SpineCalculus.CellFlips.IsNodeModel.exists_gauged_bipyramid`: the bipyramid of two mates.
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]
  {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {D : Development T G ι}

/-- **A side to another tetrahedron with trivial deck is the triangle of a bipyramid.** -/
theorem exists_gauged_bipyramid (hor : T.IsOrientedIdeal) {t : T.Tet} {a : Fin 4}
    (hne : (T.neighbourSide t a).1 ≠ t) (hdeck : D.deck t a = 1) (hinj : Injective (D.vertex t))
    (hapex : D.vertex (T.neighbourSide t a).1 (T.neighbourSide t a).2 ∉
      Finset.univ.image (D.vertex t)) :
    ∃ B : Bipyramid T, B.IsGauged D ∧ B.tet 0 = t ∧ B.tet 1 = (T.neighbourSide t a).1 ∧
      Injective (B.point D) ∧ B.point D 0 = D.vertex t a ∧
      B.point D 4 = D.vertex (T.neighbourSide t a).1 (T.neighbourSide t a).2 ∧
      ({B.point D 1, B.point D 2, B.point D 3} : Finset ι) =
        (Finset.univ.erase a).image (D.vertex t) := by
  have hord : ∀ a : Fin 4, ∃ π : Perm (Fin 4), π a = 0 ∧ Perm.sign π = 1 := by decide +kernel
  obtain ⟨π, hπa, hπ⟩ := hord a
  set g := T.gluingPerm t a with hg
  set ρ : Perm (Fin 4) := Equiv.addRight (-1) with hρ
  have hρsign : Perm.sign ρ = -1 := by rw [hρ]; decide +kernel
  let B : Bipyramid T :=
    { tet := ![t, (T.neighbourSide t a).1]
      tet_injective := fun i j h => by
        fin_cases i <;> fin_cases j <;> simp_all [hne.symm]
      order := ![π, ρ * π * g⁻¹]
      sign_order := fun j => by
        fin_cases j
        · exact hπ
        · simp [hρsign, hπ, hg, hor.sign_gluingPerm]
      glue := fun b hb => by
        have h0 : ∀ i : Fin 4, ((missedOld 0).succAbove i = 0) → i = 0 := by decide
        obtain rfl : b = a := π.injective ((h0 _ hb).trans hπa.symm)
        refine ⟨rfl, fun v hv => ?_⟩
        have h1 : ∀ i : Fin 4, i ≠ 0 →
            (missedOld 1).succAbove (Equiv.addRight (-1) i) = (missedOld 0).succAbove i := by
          decide +kernel
        simpa [hρ, hg, Perm.mul_apply] using h1 (π v) fun e => hv (π.injective (e.trans hπa.symm)) }
  have hva : B.vertex 0 0 = a := by
    show π.symm _ = a
    rw [Equiv.symm_apply_eq, hπa]
    decide
  have hv4 : B.vertex 1 4 = (T.neighbourSide t a).2 := by
    have e := B.neighbourSide_inner
    rw [hva] at e
    exact (congrArg Prod.snd e).symm
  have hgauge : B.IsGauged D := by
    show D.deck t (B.vertex 0 0) = 1
    rw [hva, hdeck]
  have hp : ∀ i : Fin 5, i ≠ 4 → B.point D i = D.vertex t (B.vertex 0 i) := fun i hi => if_neg hi
  have h04 : B.point D 0 = D.vertex t a := by rw [hp 0 (by decide), hva]
  have h4 : B.point D 4 = D.vertex (T.neighbourSide t a).1 (T.neighbourSide t a).2 := by
    show D.vertex (T.neighbourSide t a).1 (B.vertex 1 4) = _
    rw [hv4]
  refine ⟨B, hgauge, rfl, rfl, ?_, h04, h4, ?_⟩
  · intro i j e
    by_cases hi : i = 4 <;> by_cases hj : j = 4
    · exact hi.trans hj.symm
    · rw [hi, h4, hp j hj] at e
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (e ▸ hapex)
    · rw [hj, h4, hp i hi] at e
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (e ▸ hapex)
    · rw [hp i hi, hp j hj] at e
      have := congrArg (B.label 0) (hinj e)
      rwa [B.label_vertex hi, B.label_vertex hj] at this
  · have h : ∀ π : Perm (Fin 4), ∀ a, π a = 0 →
        Finset.univ.erase a = {π.symm 1, π.symm 2, π.symm 3} := by decide +kernel
    rw [h π a hπa, hp 1 (by decide), hp 2 (by decide), hp 3 (by decide)]
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl

variable {ok : Node ι → Prop} {vs : Node ι → Finset ι} {R : Node ι → Node ι → Finset ι → Prop}
  {node : T.Tet → Node ι}

/-- A change of base lifts moves the nodes along. -/
theorem IsNodeModel.gauge (hR : IsNodeSystem G ok vs R) (hM : IsNodeModel D node ok vs R)
    (k : T.Tet → G) : IsNodeModel (D.gauge k) (fun t => moveNode (k t) (node t)) ok vs R where
  injective t := (MulAction.injective (k t)).comp (hM.injective t)
  ok_node t := (hR.ok_move _ _ (hM.ok_node t)).1
  verts t := by
    rw [(hR.ok_move _ _ (hM.ok_node t)).2, hM.verts, Finset.image_image]
    rfl
  existsUnique u hu := by
    obtain ⟨z, hz, huniq⟩ := hM.existsUnique u hu
    refine ⟨(z.1 * (k z.2)⁻¹, z.2), ?_, fun y hy => ?_⟩
    · show moveNode (_ * _) (moveNode _ _) = u
      rw [← moveNode_mul, inv_mul_cancel_right]
      exact hz
    · have := huniq (y.1 * k y.2, y.2) (show moveNode (_ * _) _ = u by rw [moveNode_mul]; exact hy)
      rw [← this, mul_inv_cancel_right]
  mate t b := by
    show R (moveNode (k t) (node t))
      (moveNode (k t * D.deck t b * (k (T.neighbourSide t b).1)⁻¹) (moveNode _ (node _))) _
    rw [← moveNode_mul, inv_mul_cancel_right, moveNode_mul]
    have h := hR.rel_move (k t) _ _ _ (hM.mate t b)
    rw [Finset.image_image] at h
    exact h

/-- **Two mates that are no translates of each other form a bipyramid.** -/
theorem IsNodeModel.exists_gauged_bipyramid (hR : IsNodeSystem G ok vs R)
    (hM : IsNodeModel D node ok vs R) (hor : T.IsOrientedIdeal) {u : Fin 2 → Node ι}
    {p : Fin 2 → ι} {c : Finset ι} (hu : ∀ j, ok (u j)) (hvs : ∀ j, vs (u j) = insert (p j) c)
    (hc : c.card = 3) (hp : p 0 ≠ p 1) (hpc : ∀ j, p j ∉ c) (hmate : R (u 0) (u 1) c)
    (hne : ∀ g : G, moveNode g (u 0) ≠ u 1) :
    ∃ (k : T.Tet → G) (B : Bipyramid T),
      IsNodeModel (D.gauge k) (fun t => moveNode (k t) (node t)) ok vs R ∧
      B.IsGauged (D.gauge k) ∧
      (∀ j, moveNode (k (B.tet j)) (node (B.tet j)) = u j) ∧ Injective (B.point (D.gauge k)) ∧
      p = ![B.point (D.gauge k) 0, B.point (D.gauge k) 4] ∧
      c = {B.point (D.gauge k) 1, B.point (D.gauge k) 2, B.point (D.gauge k) 3} := by
  obtain ⟨⟨g₀, t₀⟩, h₀, -⟩ := hM.existsUnique _ (hu 0)
  obtain ⟨⟨g₁, t₁⟩, h₁, -⟩ := hM.existsUnique _ (hu 1)
  simp only at h₀ h₁
  have ht : t₁ ≠ t₀ := by
    rintro rfl
    refine hne (g₁ * g₀⁻¹) ?_
    rw [← h₀, ← moveNode_mul, inv_mul_cancel_right, h₁]
  set k : T.Tet → G := update (update (fun _ => 1) t₀ g₀) t₁ g₁
  have k0 : k t₀ = g₀ := by simp [k, ht.symm]
  have k1 : k t₁ = g₁ := by simp [k]
  set node' := fun t => moveNode (k t) (node t)
  have hM' : IsNodeModel (D.gauge k) node' ok vs R := hM.gauge hR k
  set D' := D.gauge k
  have n0 : node' t₀ = u 0 := by simp [node', k0, h₀]
  have n1 : node' t₁ = u 1 := by simp [node', k1, h₁]
  -- the side of the first at the triangle
  have himg : Finset.univ.image (D'.vertex t₀) = insert (p 0) c := by rw [← hM'.verts, n0, hvs]
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1
    (himg.symm ▸ Finset.mem_insert_self (p 0) c : p 0 ∈ Finset.univ.image (D'.vertex t₀))
  have htri : (Finset.univ.erase a).image (D'.vertex t₀) = c := by
    rw [Finset.image_erase (hM'.injective t₀), himg, ha, Finset.erase_insert (hpc 0)]
  -- its mate is the second
  have hm := hM'.mate t₀ a
  rw [htri, n0] at hm
  have hsub : c ⊆ vs (u 0) := by rw [hvs]; exact Finset.subset_insert _ _
  have hsnd := hR.unique _ _ _ _ (hu 0) hsub hc hm hmate
  have huq := (hM'.existsUnique _ (hu 1)).unique
    (y₁ := (D'.deck t₀ a, (T.neighbourSide t₀ a).1)) (y₂ := (1, t₁)) hsnd
    (by rw [moveNode_one]; exact n1)
  obtain ⟨hdeck, hnb⟩ := Prod.ext_iff.1 huq
  simp only at hdeck hnb
  have hapex' : D'.vertex (T.neighbourSide t₀ a).1 (T.neighbourSide t₀ a).2 ∈
      Finset.univ.image (D'.vertex t₁) := hnb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hnotc : D'.vertex (T.neighbourSide t₀ a).1 (T.neighbourSide t₀ a).2 ∉ c := by
    rw [← htri]
    intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_image.1 h
    have := D'.vertex_neighbour t₀ a v (Finset.ne_of_mem_erase hv)
    rw [hdeck, one_smul, he] at this
    exact Finset.ne_of_mem_erase hv ((T.gluingPerm t₀ a).injective
      ((hM'.injective _ this).trans (T.gluingPerm_apply_self t₀ a).symm))
  have hp1 : D'.vertex (T.neighbourSide t₀ a).1 (T.neighbourSide t₀ a).2 = p 1 := by
    rw [← hM'.verts, n1, hvs, Finset.mem_insert] at hapex'
    exact hapex'.resolve_right hnotc
  have hapex : D'.vertex (T.neighbourSide t₀ a).1 (T.neighbourSide t₀ a).2 ∉
      Finset.univ.image (D'.vertex t₀) := by
    rw [himg, hp1, Finset.mem_insert, not_or]
    exact ⟨hp.symm, hpc 1⟩
  obtain ⟨B, hB, e0, e1, hinj, q0, q4, q⟩ := CellFlips.exists_gauged_bipyramid hor (hnb ▸ ht)
    hdeck (hM'.injective t₀) hapex
  refine ⟨k, B, hM', hB, fun j => ?_, hinj, ?_, by rw [q, htri]⟩
  · fin_cases j
    · exact e0.symm ▸ n0
    · exact (e1.trans hnb).symm ▸ n1
  · ext j
    fin_cases j
    · exact (q0.trans ha).symm
    · exact (q4.trans hp1).symm

end SpineCalculus.CellFlips

end
