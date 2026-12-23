/-
A back and forth as a 0–2 move.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Gluing
import Canon.ThreeDIndex.Invariance.Proofs.Filling.BackForth
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Global
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Criteria
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Split

/-!
# A back and forth as a 0–2 move

A triangulation modelled on a layout with a flip and its inverse inserted on the translates of one
two-dimensional cell differs from one modelled on the layout by a 0–2 move: the two triangles of
the flip are cut open and the two new tetrahedra fill the cavity. The developments agree across
the move.

## Main results

* `SpineCalculus.CellFlips.exists_zeroTwoMove_of_isBackForth`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open Hyperbolic Hyperbolic.SiteCells
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]

/-- The triangles before a flip span the quadrilateral, and so do those after it. -/
theorem biUnion_pairs (q : Fin 4 → ι) :
    (oldPair q).biUnion id = quadSet q ∧ (newPair q).biUnion id = quadSet q := by
  constructor <;> ext a <;> simp [oldPair, newPair, quadSet_eq, or_comm, or_left_comm]

/-- The triangles of a flip as faces of the quadrilateral named diagonal first. -/
theorem pairs_eq_faces (q : Fin 4 → ι) :
    Finset.univ.image (q ∘ ![0, 2, 1, 3]) = quadSet q ∧
      oldPair q = {(Finset.univ.erase (cavityApex 0)).image (q ∘ ![0, 2, 1, 3]),
        (Finset.univ.erase (cavityApex 1)).image (q ∘ ![0, 2, 1, 3])} ∧
      ∀ o : Fin 4, o = 0 ∨ o = 1 →
        (Finset.univ.erase o).image (q ∘ ![0, 2, 1, 3]) ∈ newPair q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.image_image, show Finset.univ.image (![0, 2, 1, 3] : Fin 4 → Fin 4) =
      Finset.univ from by decide]
    rfl
  · simp only [show Finset.univ.erase (cavityApex 0) = ({0, 2, 1} : Finset (Fin 4)) by decide,
      show Finset.univ.erase (cavityApex 1) = ({0, 1, 3} : Finset (Fin 4)) by decide,
      Finset.image_insert, Finset.image_singleton, oldPair, comp_apply, Matrix.cons_val]
  · rintro o (rfl | rfl)
    · simp [newPair, show Finset.univ.erase (0 : Fin 4) = {2, 1, 3} by decide, Finset.image_insert]
    · simp [newPair, show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide, Finset.image_insert]

/-- The old triangles of moved vertices are the moved ones. -/
theorem oldPair_smul (g : G) (q : Fin 4 → ι) :
    oldPair (fun i => g • q i) = (oldPair q).image (Finset.image (g • ·)) := by
  simp [oldPair, Finset.image_insert]

/-- The orbit of a set is closed under the group. -/
theorem mem_orbit_image_iff (F₀ : Finset ι) (g : G) (F : Finset ι) :
    (∃ γ : G, F₀.image (γ • ·) = F.image (g • ·)) ↔ ∃ γ : G, F₀.image (γ • ·) = F := by
  refine ⟨fun ⟨γ, e⟩ => ⟨g⁻¹ * γ, ?_⟩, fun ⟨γ, e⟩ => ⟨g * γ, ?_⟩⟩
  · rw [← Finset.image_injective (MulAction.injective g) |>.eq_iff, ← e, Finset.image_image]
    simp [comp_def, mul_smul]
  · rw [← e, Finset.image_image]
    simp [comp_def, mul_smul]

/-- The renumbering of the old tetrahedra commutes with the group. -/
theorem shiftNode_moveNode {Φ : Finset ι → Prop} (hΦ : ∀ (g : G) F, Φ (F.image (g • ·)) ↔ Φ F)
    (p : ℕ) (g : G) (u : Node ι) :
    shiftNode Φ p (moveNode g u) = moveNode g (shiftNode Φ p u) := by
  rcases u with x | ⟨F, j⟩ <;> simp [shiftNode, moveNode, shiftIndex, hΦ]

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {S : Sites ι} {ρ : S.Action G} {L L' : Layout ι} {F₀ : Finset ι}
  {p : ℕ} {D : Development T G ι} {node : T.Tet → Node ι} {D' : Development T' G ι}
  {node' : T'.Tet → Node ι}
  (hB : IsBackForth S L L' (fun F => ∃ γ : G, F₀.image (γ • ·) = F) p)
  (hL : IsLayout S L) (hL' : IsLayout S L') (hE : L.IsEquivariant ρ)
  (hE' : L'.IsEquivariant ρ) (hF₀ : IsTwoCell S F₀)
  (hM : IsNodeModel D node (L.IsTet S) L.verts (L.Mate S))
  (hM' : IsNodeModel D' node' (L'.IsTet S) L'.verts (L'.Mate S))
  (f : T.Tet → T'.Tet) (pillow : Fin 2 → T'.Tet)
  (hnode : ∀ t, node' (f t) = shiftNode (fun F => ∃ γ : G, F₀.image (γ • ·) = F) p (node t))
  (hvert : ∀ t, D'.vertex (f t) = D.vertex t)
  (hpillow : ∀ i : Fin 2, node' (pillow i) = Sum.inr (F₀, p + i.1))

include hB hF₀ hpillow hL hL' hE hE' hM hM' hnode

omit hF₀ in
/-- The old tetrahedra are kept, and the two new ones are all the others. -/
theorem exists_keep : Injective pillow ∧
    ∃ keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow}, ∀ t, (keep t).1 = f t := by
  have hΦ := mem_orbit_image_iff (G := G) F₀
  have hR' := isNodeSystem_layout hL' hE'
  have hne : ∀ t i, f t ≠ pillow i := fun t i e =>
    shiftNode_ne (Φ := fun F => ∃ γ : G, F₀.image (γ • ·) = F) ⟨1, by simp⟩
      (Nat.le_add_right p i.1) (by omega) (node t)
      ((hnode t).symm.trans ((congrArg node' e).trans (hpillow i)))
  have hinj : Injective f := fun t t' e =>
    (hM.eq_of_move_eq (isNodeSystem_layout hL hE) (γ := (1 : G)) (γ' := 1)
      (congrArg (moveNode 1) (shiftNode_injective ((hnode t).symm.trans
        ((congrArg node' e).trans (hnode t')))))).2
  refine ⟨fun i j e => ?_, Equiv.ofBijective (fun t => ⟨f t, fun ⟨i, hi⟩ => hne t i hi.symm⟩)
    ⟨fun t t' e => hinj (congrArg Subtype.val e), fun ⟨t', ht'⟩ => ?_⟩, fun t => rfl⟩
  · have := (hpillow i).symm.trans ((congrArg node' e).trans (hpillow j))
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
    omega
  rcases hB.exists_shift_eq (hM'.ok_node t') with ⟨u, hu, e⟩ | ⟨F, -, ⟨γ, rfl⟩, i, e⟩
  · obtain ⟨⟨γ, t⟩, hz, -⟩ := hM.existsUnique u hu
    refine ⟨t, Subtype.ext (hM'.eq_of_move_eq hR' (γ := γ) (γ' := 1) ?_).2⟩
    rw [hnode, ← shiftNode_moveNode hΦ, hz, e, moveNode_one]
  · refine absurd ⟨i, (hM'.eq_of_move_eq hR' (γ := γ) (γ' := 1) ?_).2⟩ ht'
    rw [hpillow, e, moveNode_one]
    rfl

variable {w : Fin 4 → ι} {a : Fin 4} {γ : G} {t : T.Tet} {π : Perm (Fin 4)}
  (hold : (Finset.univ.erase a).image w ∈ oldPair (L'.flip F₀ p))
  (hcar : L.IsCarrier F₀ p ((Finset.univ.erase a).image w) (moveNode γ (node t)))
  (hom : ∀ o, o ≠ a → γ • D.vertex t (π o) = w o)

include hom in
omit hB hL hL' hE hE' hF₀ hM hM' hnode hpillow in
/-- The moved side is the face. -/
theorem image_side_eq :
    ((Finset.univ.erase (π a)).image (D.vertex t)).image (γ • ·) =
      (Finset.univ.erase a).image w := by
  rw [erase_apply, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun o ho => hom o (Finset.ne_of_mem_erase ho)

include hold hcar

omit hE hE' hL' hM hM' in
/-- The first new tetrahedron is the mate of the carrier of a face. -/
theorem mate_pillow_zero : L'.Mate S (moveNode γ (node' (f t))) (node' (pillow 0))
    ((Finset.univ.erase a).image w) := by
  obtain ⟨-, h2, h3⟩ := hB.mate_first hF₀ ⟨1, by simp⟩ hL hold hcar
  rw [hnode, ← shiftNode_moveNode (mem_orbit_image_iff F₀), h2, hpillow]
  exact h3

include hvert hom

omit hE hM in
/-- **The first new tetrahedron is glued to the sides chosen on the faces.** -/
theorem eq_neighbour_first {lab : Perm (Fin 4)} (hlab : ∀ o, D'.vertex (pillow 0) (lab o) = w o) :
    T'.neighbourSide (f t) (π a) = (pillow 0, lab a) ∧ D'.deck (f t) (π a) = γ⁻¹ ∧
      T'.gluingPerm (f t) (π a) = lab * π⁻¹ := by
  have hR' := isNodeSystem_layout hL' hE'
  refine hM'.eq_neighbour hR' (fun o ho => ?_) ?_
  · rw [hlab, hvert, ← hom o ho, inv_smul_smul]
  · have h := hR'.rel_move γ⁻¹ _ _ _
      (mate_pillow_zero hB hL hF₀ f pillow hnode hpillow hold hcar)
    rw [← moveNode_mul, inv_mul_cancel, moveNode_one, ← image_side_eq hom, Finset.image_image] at h
    simpa [comp_def, hvert] using h

/-- **The second new tetrahedron is glued to the other sides of the faces.** -/
theorem eq_neighbour_second {lab : Perm (Fin 4)} (hlab : ∀ o, D'.vertex (pillow 1) (lab o) = w o) :
    T'.neighbourSide (f (T.neighbourSide t (π a)).1) (T.neighbourSide t (π a)).2 =
        (pillow 1, lab a) ∧
      D'.deck (f (T.neighbourSide t (π a)).1) (T.neighbourSide t (π a)).2 =
        (D.deck t (π a))⁻¹ * γ⁻¹ ∧
      T'.gluingPerm (f (T.neighbourSide t (π a)).1) (T.neighbourSide t (π a)).2 =
        lab * (T.gluingPerm t (π a) * π)⁻¹ := by
  have hR := isNodeSystem_layout hL hE
  have hR' := isNodeSystem_layout hL' hE'
  have hp1 : node' (pillow 1) = Sum.inr (F₀, p + 1) := hpillow 1
  obtain ⟨u, -, hm, hm'⟩ := hB.exists_mate_second hF₀ ⟨1, by simp⟩ hL hL' hold hcar
  set δ := D.deck t (π a)
  set nb := T.neighbourSide t (π a)
  set x := T.gluingPerm t (π a) * π
  have hx : x a = nb.2 := T.gluingPerm_apply_self _ _
  have hvx : ∀ o, o ≠ a → δ • D.vertex nb.1 (x o) = D.vertex t (π o) :=
    fun o ho => D.vertex_neighbour _ _ _ fun e => ho (π.injective e)
  have hu : moveNode γ⁻¹ u = moveNode δ (node nb.1) := by
    refine hM.move_eq_of_rel hR ?_
    have h := hR.rel_move γ⁻¹ _ _ _ hm
    rw [← moveNode_mul, inv_mul_cancel, moveNode_one, ← image_side_eq hom, Finset.image_image] at h
    simpa [comp_def] using h
  rw [← hx]
  refine hM'.eq_neighbour hR' (fun o ho => ?_) ?_
  · rw [hlab, hvert, mul_smul, ← hom o ho, inv_smul_smul, ← hvx o ho, inv_smul_smul]
  · have h := hR'.rel_move (δ⁻¹ * γ⁻¹) _ _ _ hm'.symm
    rw [← shiftNode_moveNode (mem_orbit_image_iff F₀), moveNode_mul δ⁻¹ γ⁻¹ u, hu, ← moveNode_mul,
      inv_mul_cancel, moveNode_one, ← hnode, ← hp1] at h
    convert h using 2
    rw [Finset.image_image, erase_apply, Finset.image_image, hvert]
    refine Finset.image_congr fun o ho => ?_
    simp only [comp_apply, mul_smul]
    rw [← hom o (Finset.ne_of_mem_erase ho), inv_smul_smul, ← hvx o (Finset.ne_of_mem_erase ho),
      inv_smul_smul]

omit hE hM' hvert hom in
/-- A carrier on a translate of the cell is the translate of the carrier. -/
theorem eq_of_isCarrier (g : G) {z : G × T.Tet}
    (hz : L.IsCarrier (F₀.image (g • ·)) p (((Finset.univ.erase a).image w).image (g • ·))
      (moveNode z.1 (node z.2))) (hR : IsNodeSystem G (L.IsTet S) L.verts (L.Mate S)) :
    z = (g * γ, t) := by
  have hΦ := mem_orbit_image_iff (G := G) F₀
  have hF := isTwoCell_image ρ hF₀ g
  set tri := ((Finset.univ.erase a).image w).image (g • ·) with htri
  have hflip := (hE'.twoCell g F₀ hF₀).2.2.2.1 p
  have ho : tri ∈ oldPair (L'.flip (F₀.image (g • ·)) p) := by
    rw [funext hflip, oldPair_smul]
    exact Finset.mem_image_of_mem _ hold
  obtain ⟨-, e1, m1⟩ := hB.mate_first hF ⟨g, rfl⟩ hL ho hz
  have m0 := hE'.mate hL' (mate_pillow_zero hB hL hF₀ f pillow hnode hpillow hold hcar) g
  rw [hpillow, hnode, ← shiftNode_moveNode hΦ, ← shiftNode_moveNode hΦ, ← moveNode_mul] at m0
  have hp : p < L'.len (F₀.image (g • ·)) := by
    have := hB.le_len _ hF ⟨g, rfl⟩
    rw [hB.len_on _ hF ⟨g, rfl⟩]
    omega
  have hts : tri ⊆ L'.verts (Sum.inr (F₀.image (g • ·), p)) := by
    show tri ⊆ quadSet (L'.flip (F₀.image (g • ·)) p)
    rw [← (biUnion_pairs _).1]
    exact Finset.subset_biUnion_of_mem id ho
  have h3 : tri.card = 3 := by
    have hq : ∀ i j, i ≠ j → (fun k => g • L'.flip F₀ p k) i ≠ (fun k => g • L'.flip F₀ p k) j :=
      fun i j hij e => hij ((hL'.isFlip F₀ hF₀ p ((hE'.twoCell g F₀ hF₀).2.2.1 ▸ hp)).injective
        (MulAction.injective g e))
    rw [funext hflip] at ho
    simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with e | e <;> rw [e] <;>
      exact Finset.card_eq_three.2 ⟨_, _, _, hq _ _ (by decide), hq _ _ (by decide),
        hq _ _ (by decide), rfl⟩
  have e := (hL'.existsUnique_mate (u := Sum.inr (F₀.image (g • ·), p)) ⟨hF, hp⟩ hts h3).unique
    m1.symm (by simpa [moveNode] using m0.symm)
  rw [← e1] at e
  exact Prod.ext_iff.2 (hM.eq_of_move_eq hR (shiftNode_injective e))

omit hE hM' hvert in
/-- A tetrahedron carrying a translate of a face is at the chosen side. -/
theorem side_eq_of_isCarrier {z : G × T.Tet} {b : Fin 4} (g : G)
    (hR : IsNodeSystem G (L.IsTet S) L.verts (L.Mate S))
    (hb : ((Finset.univ.erase b).image (D.vertex z.2)).image (z.1 • ·) =
      ((Finset.univ.erase a).image w).image (g • ·))
    (hz : L.IsCarrier (F₀.image (g • ·)) p (((Finset.univ.erase a).image w).image (g • ·))
      (moveNode z.1 (node z.2))) : (z.2, b) = (t, π a) := by
  obtain rfl := eq_of_isCarrier hB hL hL' hE' hF₀ hM f pillow hnode hpillow hold hcar g hz hR
  rw [← image_side_eq hom, Finset.image_image (f := (γ • ·))] at hb
  simp only [comp_def, ← mul_smul] at hb
  have := Finset.image_injective (hM.injective t)
    (Finset.image_injective (MulAction.injective _) hb)
  refine Prod.ext rfl (by_contra fun hne => ?_)
  have hmem : b ∈ Finset.univ.erase b :=
    this ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_univ b⟩
  exact Finset.ne_of_mem_erase hmem rfl

omit hold hcar hom in
/-- **Sides away from the two faces are glued as before.** -/
theorem eq_neighbour_others {os : Fin 2 → T.Tet × Fin 4} {s : T.Tet} {b : Fin 4}
    (hsb : ∀ i, (s, b) ≠ os i ∧ (s, b) ≠ T.neighbourSide (os i).1 (os i).2)
    (hfaces : oldPair (L'.flip F₀ p) = {(Finset.univ.erase (cavityApex 0)).image w,
      (Finset.univ.erase (cavityApex 1)).image w})
    {c : Fin 2 → G} {om : Fin 2 → Perm (Fin 4)}
    (hos : ∀ i, os i = ((os i).1, om i (cavityApex i)))
    (hcar : ∀ i, L.IsCarrier F₀ p ((Finset.univ.erase (cavityApex i)).image w)
      (moveNode (c i) (node (os i).1)))
    (hom : ∀ i o, o ≠ cavityApex i → c i • D.vertex (os i).1 (om i o) = w o) :
    T'.neighbourSide (f s) b = (f (T.neighbourSide s b).1, (T.neighbourSide s b).2) ∧
      D'.deck (f s) b = D.deck s b ∧ T'.gluingPerm (f s) b = T.gluingPerm s b := by
  have hR := isNodeSystem_layout hL hE
  have hR' := isNodeSystem_layout hL' hE'
  have hΦ := mem_orbit_image_iff (G := G) F₀
  have hold : ∀ i, (Finset.univ.erase (cavityApex i)).image w ∈ oldPair (L'.flip F₀ p) :=
    fun i => by
      rw [hfaces]
      fin_cases i <;> simp
  have hcut : ∀ F, IsTwoCell S F → (∃ g : G, F₀.image (g • ·) = F) →
      (Finset.univ.erase b).image (D.vertex s) ∈ oldPair (L'.flip F p) →
      ¬ L.IsCarrier F p ((Finset.univ.erase b).image (D.vertex s)) (node s) ∧
        ¬ L.IsCarrier F p ((Finset.univ.erase b).image (D.vertex s))
          (moveNode (D.deck s b) (node (T.neighbourSide s b).1)) := by
    rintro F - ⟨g, rfl⟩ ht
    rw [funext ((hE'.twoCell g F₀ hF₀).2.2.2.1 p), oldPair_smul, hfaces] at ht
    obtain ⟨i, hi⟩ : ∃ i, (Finset.univ.erase b).image (D.vertex s) =
        ((Finset.univ.erase (cavityApex i)).image w).image (g • ·) := by
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at ht
      exact ht.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
    have key := fun (z : G × T.Tet) b' => side_eq_of_isCarrier (z := z) (b := b') hB hL hL' hE' hF₀
      hM f pillow hnode hpillow (hold i) (hcar i) (hom i) g hR
    constructor <;> intro hc
    · refine (hsb i).1 ((hos i).symm ▸ key (1, s) b (by simpa using hi) ?_)
      rw [← hi, moveNode_one]
      exact hc
    · refine (hsb i).2 ((T.neighbourSide_neighbourSide s b).symm.trans ?_)
      have e := key (D.deck s b, (T.neighbourSide s b).1) (T.neighbourSide s b).2 ?_ (hi ▸ hc)
      · rw [hos i, ← e]
      · rw [← hi, ← T.gluingPerm_apply_self s b, erase_apply, Finset.image_image,
          Finset.image_image]
        exact Finset.image_congr fun v hv => D.vertex_neighbour s b v (Finset.ne_of_mem_erase hv)
  have hm := hB.mate_shift hL hL' (hM.mate s b) hcut
  rw [shiftNode_moveNode hΦ, ← hnode, ← hnode] at hm
  have := hM'.eq_neighbour hR' (t := f s) (t' := f (T.neighbourSide s b).1) (γ := D.deck s b)
    (x := 1) (y := T.gluingPerm s b) (a := b)
    (fun o ho => by rw [hvert, hvert, D.vertex_neighbour s b o ho]; rfl)
    (by rw [hvert]; exact hm)
  simpa [T.gluingPerm_apply_self] using this

omit hold hcar hom in
/-- **A back and forth is a 0–2 move**, across which the developments agree. -/
theorem exists_zeroTwoMove_of_isBackForth (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) :
    ∃ m : ZeroTwoMove T T', MoveTransport.AgreesZeroTwo m D D' := by
  have hΦ₀ : ∃ γ : G, F₀.image (γ • ·) = F₀ := ⟨1, by simp⟩
  have hR := isNodeSystem_layout hL hE
  have hR' := isNodeSystem_layout hL' hE'
  have hp : p ≤ L.len F₀ := hB.le_len F₀ hF₀ hΦ₀
  set q := L'.flip F₀ p with hqdef
  set pp : Fin 4 → ι := q ∘ ![0, 2, 1, 3] with hppdef
  have hpp : Injective pp :=
    (hL'.isFlip F₀ hF₀ p (by rw [hB.len_on F₀ hF₀ hΦ₀]; omega)).injective.comp (by decide)
  obtain ⟨hquad, hfaces, hnew⟩ := pairs_eq_faces q
  obtain ⟨hpinj, keep, hkeep⟩ := exists_keep hB hL hL' hE hE' hM hM' f pillow hnode hpillow
  obtain rfl : f = fun t => (keep t).1 := funext fun t => (hkeep t).symm
  have htri : ∀ i, (Finset.univ.erase (cavityApex i)).image pp ∈ oldPair q := fun i => by
    rw [hfaces]
    fin_cases i <;> simp [hppdef]
  have hstage : ∀ i, (Finset.univ.erase (cavityApex i)).image pp ∈ L.stage F₀ p := fun i =>
    ((hB.mem_inserted hF₀ hΦ₀ hL').1.1 (htri i)).1
  -- the new tetrahedra have the vertices of the quadrilateral
  have hlabel : ∀ i, ∃ π : Perm (Fin 4), ∀ o, D'.vertex (pillow i) (π o) = pp o := fun i => by
    refine exists_perm_eq hpp ?_
    rw [← hM'.verts, hpillow, hppdef, hquad]
    show quadSet q ⊆ quadSet (L'.flip F₀ (p + i.1))
    fin_cases i
    · exact subset_rfl
    · show quadSet q ⊆ quadSet (L'.flip F₀ (p + 1))
      rw [← (biUnion_pairs (L'.flip F₀ (p + 1))).2, hB.newPair_back F₀ hF₀ hΦ₀,
        (biUnion_pairs q).1]
  choose label hlab using hlabel
  -- the sides of the faces on the carriers
  have hside : ∀ i, ∃ (γ : G) (t : T.Tet) (π : Perm (Fin 4)),
      L.IsCarrier F₀ p ((Finset.univ.erase (cavityApex i)).image pp) (moveNode γ (node t)) ∧
        ∀ o, o ≠ cavityApex i → γ • D.vertex t (π o) = pp o := fun i => by
    obtain ⟨u, hu, -⟩ := hL.carrier_spec hF₀ hp (hstage i)
    obtain ⟨hu', hts⟩ := hL.carrier_isTet hF₀ hp hu
    obtain ⟨γ, t, π, rfl, hπ⟩ := hM.exists_move_eq hR hu' hpp hts
    exact ⟨γ, t, π, hu, hπ⟩
  choose γ t om hcar hom using hside
  set os : Fin 2 → T.Tet × Fin 4 := fun i => (t i, om i (cavityApex i))
  have first := fun i => eq_neighbour_first hB hL hL' hE' hF₀ hM' (fun t => (keep t).1) pillow
    hnode hvert hpillow (htri i) (hcar i) (hom i) (hlab 0)
  have second := fun i => eq_neighbour_second hB hL hL' hE hE' hF₀ hM hM' (fun t => (keep t).1)
    pillow hnode hvert hpillow (htri i) (hcar i) (hom i) (hlab 1)
  have others := fun s b (hsb : ∀ i, (s, b) ≠ os i ∧
      (s, b) ≠ T.neighbourSide (os i).1 (os i).2) =>
    eq_neighbour_others hB hL hL' hE hE' hF₀ hM hM' (fun t => (keep t).1) pillow hnode hvert
      hpillow hsb hfaces (fun i => rfl) hcar hom
  -- the inner faces
  have inner : ∀ o : Fin 4, o = 0 ∨ o = 1 →
      T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
        D'.deck (pillow 0) (label 0 o) = 1 ∧
        T'.gluingPerm (pillow 0) (label 0 o) = label 1 * (label 0)⁻¹ := fun o ho => by
    refine hM'.eq_neighbour hR' (fun v _ => by rw [one_smul, hlab, hlab]) ?_
    rw [moveNode_one, show node' (pillow 0) = Sum.inr (F₀, p) from hpillow 0,
      show node' (pillow 1) = Sum.inr (F₀, p + 1) from hpillow 1, erase_apply, Finset.image_image,
      show D'.vertex (pillow 0) ∘ label 0 = pp from funext (hlab 0)]
    exact hB.mate_middle hF₀ hΦ₀ (hnew o ho)
  -- the common edge
  have hends : T.vertexAt ⟨(t 0, om 0 0, om 0 1), (om 0).injective.ne (by decide)⟩ =
      T.vertexAt ⟨(t 1, om 1 0, om 1 1), (om 1).injective.ne (by decide)⟩ := by
    obtain ⟨κ, ε, hslim⟩ := exists_isSlim (hE := hE) (hL := hL)
    have hσ : ∀ i, ({pp 0, pp 1} : Finset ι) ⊆ (Finset.univ.erase (cavityApex i)).image pp :=
      fun i => by
        have : ∀ i : Fin 2, ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ.erase (cavityApex i) := by
          decide
        simpa [Finset.image_insert] using Finset.image_subset_image (f := pp) (this i)
    have hc := hslim.conn_of_isCarrier hF₀ hp (hstage 0) (hstage 1) (hcar 0) (hcar 1) (hσ 0) (hσ 1)
      (by rw [Finset.card_pair (hpp.ne (by decide))])
    have e : ∀ i, γ i • D.vertex (t i) (om i 0) = pp 0 ∧ γ i • D.vertex (t i) (om i 1) = pp 1 :=
      fun i => ⟨hom i 0 (by fin_cases i <;> decide), hom i 1 (by fin_cases i <;> decide)⟩
    exact hM.vertexAt_eq hR (fun _ _ _ h => h.symm)
      (fun u v t h => by
        rcases h with h | h <;> obtain ⟨-, h2, h3, h4⟩ := hL.glued_spec h
        exacts [⟨h2, h4⟩, ⟨h3, h4⟩]) hc
      (z := (γ 0, t 0)) (z' := (γ 1, t 1)) rfl rfl _ _
      (by simp [(e 0).1]) (by simp [(e 0).2]) ((e 1).1.trans (e 0).1.symm)
      ((e 1).2.trans (e 0).2.symm)
  have faces_ne : os 1 ≠ os 0 ∧ os 1 ≠ T.neighbourSide (os 0).1 (os 0).2 := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (first 1).1.symm.trans
        ((congrArg (fun z => T'.neighbourSide (keep z.1).1 z.2) e).trans (first 0).1)
      simp [(label 0).injective.eq_iff, cavityApex] at this
    · have := (first 1).1.symm.trans
        ((congrArg (fun z => T'.neighbourSide (keep z.1).1 z.2) e).trans (second 0).1)
      simp [hpinj.eq_iff] at this
  have split := MoveTransport.edge_pillow_ne hT hT' hpinj keep (outerSide := os) (fun i => rfl)
    (fun o ho => ⟨(inner o ho).1, (inner o ho).2.2⟩)
    (fun i => ⟨(first i).1, (first i).2.2⟩)
    (fun i => ⟨(second i).1, (second i).2.2.trans (by rw [mul_inv_rev, ← mul_assoc])⟩)
    (fun s b hsb => ⟨(others s b hsb).1, (others s b hsb).2.2⟩)
  exact ⟨_, MoveTransport.agreesZeroTwo_zeroTwoMove D D' hT.1.1 hT'.1.1 pillow hpinj keep label os
    om (fun i => rfl) faces_ne hends split pp (fun i => (γ i)⁻¹) hM'.injective hvert hlab
    (fun i o ho => by rw [← hom i o ho, inv_smul_smul])
    (fun o ho => ⟨(inner o ho).1, (inner o ho).2.1⟩) (fun i => ⟨(first i).1, (first i).2.1⟩)
    (fun i => ⟨(second i).1, (second i).2.1⟩)
    fun s b hsb => ⟨(others s b hsb).1, (others s b hsb).2.1⟩⟩

end SpineCalculus.CellFlips

end
