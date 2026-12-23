/-
Tests for the bistellar moves of oriented simplicial complexes of dimension three.
-/
import Canon.Lemmas.Links.SimplicialComplex.OrientedFlip
import Canon.Lemmas.SimplicialComplex.Relabel
import Canon.Published.SimplicialComplex.OrientedBistellarMove

/-!
# Tests for the bistellar moves of oriented complexes

A bistellar move of an oriented complex determines the orientation of the new complex, and there is
always one.  On a singular 3-manifold it is enough that the tetrahedra outside the ball keep their
orientation.  The moves can be undone, and the two balls are oriented as complementary parts of the
boundary of the 4-simplex, with opposite signs.  A tetrahedron of the boundary of the 4-simplex is
subdivided as an example.
-/

namespace Published.SimplicialComplex

namespace OrientedBistellarMoveSanity

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V}
  {P Q Q' : Set (Fin 4 → V)}

/-- Property. A bistellar move can be undone, and then the first orientation comes back. -/
theorem symm (h : IsOrientedBistellarMove K P L Q) : IsOrientedBistellarMove L Q K P := by
  refine ⟨?_, h.isOrientation_right, h.isOrientation_left,
    fun v hL hK => (h.mem_iff_of_common v hK hL).symm,
    fun v w i hv hw hi => (h.mem_iff_of_exchange w v i hw hv fun j hj => (hi j hj).symm).symm⟩
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h.isBistellarMove
  have h' := isBistellarMoveOfDim_flip hf.symm (by omega)
  rwa [hf.flip_flip] at h'

/-- Property. The orientation of the new complex is determined. -/
theorem eq_of_move (h : IsOrientedBistellarMove K P L Q) (h' : IsOrientedBistellarMove K P L Q') :
    Q = Q' := by
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h.isBistellarMove
  refine h.isOrientation_right.eq_of_subset h'.isOrientation_right fun w hw => ?_
  obtain ⟨hinj, hL⟩ := h.isOrientation_right.1 w hw
  by_cases hK : Finset.univ.image w ∈ K.faces
  · exact (h'.mem_iff_of_common w hK hL).1 ((h.mem_iff_of_common w hK hL).2 hw)
  · obtain ⟨v, i, hv, hi⟩ := exists_exchange hf hc hinj hL hK
    exact (h'.mem_iff_of_exchange v w i hv ⟨hL, hK⟩ hi).1
      ((h.mem_iff_of_exchange v w i hv ⟨hL, hK⟩ hi).2 hw)

/-- The orientation that a flip on five vertices carries over. -/
theorem move_flip {s t : Finset V} (hP : K.IsOrientation P) (hf : K.Flippable s t)
    (hc : s.card + t.card = 5) :
    IsOrientedBistellarMove K P (K.flip s t) (flipOrientation P s t) :=
  ⟨isBistellarMoveOfDim_flip hf hc, hP, hP.flip hf hc, mem_flipOrientation_iff_of_common hP hf hc,
    mem_flipOrientation_iff_of_exchange hP hf hc⟩

/-- Property. Every bistellar move of an oriented complex carries the orientation over. -/
theorem exists_move (hP : K.IsOrientation P) (h : K.IsBistellarMoveOfDim 3 L) :
    ∃ Q, IsOrientedBistellarMove K P L Q := by
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h
  exact ⟨_, move_flip hP hf hc⟩

/-- Property. A bistellar move changes the complex. -/
theorem ne_of_move (h : IsOrientedBistellarMove K P L Q) : K ≠ L := by
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h.isBistellarMove
  exact fun h' => (h' ▸ hf.mem : s ∈ K.flip s t).1 subset_rfl

/-- Value. The complex without simplices has no bistellar move of dimension three. -/
theorem not_move_bot : ¬ IsOrientedBistellarMove (⊥ : PreAbstractSimplicialComplex ℕ) ∅ ⊥ ∅ :=
  fun h => ne_of_move h rfl

/-- Link. On a singular 3-manifold, where a triangle has a tetrahedron on either side, a bistellar
move of oriented complexes is one for which the tetrahedra outside the ball keep their
orientation. -/
theorem iff_of_isSingularManifold (hK : K.IsSingularManifold) :
    IsOrientedBistellarMove K P L Q ↔ K.IsBistellarMoveOfDim 3 L ∧ K.IsOrientation P ∧
      L.IsOrientation Q ∧ ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces →
        Finset.univ.image v ∈ L.faces → (v ∈ P ↔ v ∈ Q) := by
  refine ⟨fun h => ⟨h.isBistellarMove, h.isOrientation_left, h.isOrientation_right,
    h.mem_iff_of_common⟩, fun ⟨hm, hP, hQ, hv⟩ => ?_⟩
  obtain ⟨Q', h'⟩ := exists_move hP hm
  suffices Q = Q' by rwa [this]
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable hm
  refine hQ.eq_of_subset h'.isOrientation_right fun w hw => ?_
  obtain ⟨hinj, hL⟩ := hQ.1 w hw
  by_cases hwK : Finset.univ.image w ∈ K.faces
  · exact (h'.mem_iff_of_common w hwK hL).1 ((hv w hwK hL).2 hw)
  -- the triangle that the new tetrahedron shares with an old one
  have h4 := card_image_of_injective_ordering hinj
  obtain ⟨x, hx, him⟩ := hf.exists_eq_erase_of_mem_flip hc hL hwK h4
  obtain ⟨y, hy⟩ := hf.nonempty
  have hyw : y ∈ Finset.univ.image w := him ▸ Finset.mem_erase.2
    ⟨(hf.ne_of_mem hx hy).symm, Finset.mem_union_right _ hy⟩
  have hxw : x ∉ Finset.univ.image w := fun h => (Finset.mem_erase.1 (him ▸ h)).1 rfl
  have hins : insert x ((Finset.univ.image w).erase y) = (s ∪ t).erase y := by
    rw [him]
    exact insert_erase_erase (Finset.mem_union_left _ hx) (hf.ne_of_mem hx hy)
  have hxK : insert x ((Finset.univ.image w).erase y) ∈ K.faces := hins ▸ hf.erase_mem hy
  have h3 : ((Finset.univ.image w).erase y).card = 3 := by
    rw [Finset.card_erase_of_mem hyw, h4]
  -- the tetrahedron on its other side lies outside the ball
  obtain ⟨a, b, hab, hlink⟩ := hK.exists_two_tetrahedra ((K.isRelLowerSet_faces hxK).2
    (Finset.subset_insert _ _) (Finset.card_pos.1 (by omega))) h3
  obtain ⟨c, hcx, hcw, hcK⟩ : ∃ c, c ≠ x ∧ c ∉ (Finset.univ.image w).erase y ∧
      insert c ((Finset.univ.image w).erase y) ∈ K.faces := by
    rcases (hlink x).1 ⟨fun h => hxw (Finset.mem_of_mem_erase h), hxK⟩ with rfl | rfl
    · exact ⟨b, hab.symm, (hlink b).2 (Or.inr rfl)⟩
    · exact ⟨a, hab, (hlink a).2 (Or.inl rfl)⟩
  have hcy : c ≠ y := by
    rintro rfl
    exact hwK (Finset.insert_erase hyw ▸ hcK)
  have hcw' : c ∉ Finset.univ.image w := fun h => hcw (Finset.mem_erase.2 ⟨hcy, h⟩)
  have him' : Finset.univ.image (Equiv.swap y c ∘ w) = insert c ((Finset.univ.image w).erase y) :=
    image_swap_comp hyw hcw'
  have hcL : Finset.univ.image (Equiv.swap y c ∘ w) ∈ (K.flip s t).faces := by
    refine ⟨fun h => ?_, Or.inl (him' ▸ hcK)⟩
    rcases Finset.mem_insert.1 (him' ▸ h hx) with h | h
    · exact hcx h.symm
    · exact hxw (Finset.mem_of_mem_erase h)
  have e1 := hQ.swap_comp_mem_iff_of_notMem hinj hL hyw hcw' hcL
  have e2 := h'.isOrientation_right.swap_comp_mem_iff_of_notMem hinj hL hyw hcw' hcL
  have e3 := hv _ (him' ▸ hcK) hcL
  have e4 := h'.mem_iff_of_common _ (him' ▸ hcK) hcL
  exact by_contra fun hn => e1.1 (e3.1 (e4.2 (e2.2 hn))) hw

/-- Property. The two balls are oriented as complementary parts of the boundary of the 4-simplex,
with opposite signs: for some order `u 0, …, u 4` of its vertices and a sign `ε`, the tetrahedron
without `u i` is positively ordered for `(-1) ^ i = ε` when it is a removed one, and for
`(-1) ^ i = -ε` when it is a new one. -/
theorem exists_sign (h : IsOrientedBistellarMove K P L Q) :
    ∃ u : Fin 5 → V, Function.Injective u ∧ ∃ ε : ℤˣ, ∀ i : Fin 5,
      (Finset.univ.image (u ∘ i.succAbove) ∈ K.faces \ L.faces ∧
        (u ∘ i.succAbove ∈ P ↔ (-1 : ℤˣ) ^ (i : ℕ) = ε)) ∨
      (Finset.univ.image (u ∘ i.succAbove) ∈ L.faces \ K.faces ∧
        (u ∘ i.succAbove ∈ Q ↔ (-1 : ℤˣ) ^ (i : ℕ) = -ε)) := by
  obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h.isBistellarMove
  obtain rfl := eq_of_move h (move_flip h.isOrientation_left hf hc)
  have h5 : (s ∪ t).card = 5 := by rw [Finset.card_union_of_disjoint hf.disjoint, hc]
  let e := ((s ∪ t).equivFinOfCardEq h5).symm
  let u : Fin 5 → V := fun i => e i
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have him : Finset.univ.image u = s ∪ t := by
    ext x
    rw [mem_image_univ_iff]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [u]⟩⟩
  obtain ⟨ε, h1, h2⟩ := h.isOrientation_left.exists_sign_flip hf hc hu him
  refine ⟨u, hu, ε, fun i => ?_⟩
  rw [image_comp_succAbove hu, him]
  rcases Finset.mem_union.1 (e i).2 with hi | hi
  · exact Or.inr ⟨⟨hf.erase_mem_flip hi, hf.erase_notMem hi⟩, h2 i hi⟩
  · exact Or.inl ⟨⟨hf.erase_mem hi, fun h' => h'.1 fun z hz => Finset.mem_erase.2
      ⟨hf.ne_of_mem hz hi, Finset.mem_union_left _ hz⟩⟩, h1 i hi⟩

/-- Example. The boundary of the 4-simplex with the vertices `0, …, 4` is a singular 3-manifold with
its standard orientation.  The tetrahedron `0123` is subdivided at the new vertex `5`, and the new
tetrahedron `5123` is ordered like the old one `0123`. -/
theorem exists_subdivision :
    ((skeleton (Fin 5) 3).map Fin.castSucc).IsSingularManifold ∧ ∃ Q : Set (Fin 4 → Fin 6),
      IsOrientedBistellarMove ((skeleton (Fin 5) 3).map Fin.castSucc)
        ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4)
        (((skeleton (Fin 5) 3).map Fin.castSucc).bistellarFlip {0, 1, 2, 3} {5}) Q ∧
      ![5, 1, 2, 3] ∈ Q ∧ ![1, 5, 2, 3] ∉ Q := by
  have hinj := Fin.castSucc_injective 5
  refine ⟨(isSingularManifold_skeleton (Fintype.card_fin 5)).map_of_injOn hinj.injOn, ?_⟩
  have hP := isOrientation_skeleton.map hinj
  have hm := move_flip hP flippable_boundary rfl
  rw [flip_eq_bistellarFlip] at hm
  have hv : (![0, 1, 2, 3] : Fin 4 → Fin 6) ∈
      (fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4 :=
    ⟨![0, 1, 2, 3], ⟨(finRotate 5)⁻¹, by decide, by decide⟩, by decide⟩
  have hL : Finset.univ.image (![5, 1, 2, 3] : Fin 4 → Fin 6) ∈
      (((skeleton (Fin 5) 3).map Fin.castSucc).bistellarFlip {0, 1, 2, 3} {5}).faces :=
    Or.inr (by decide)
  have hw := (hm.mem_iff_of_exchange ![0, 1, 2, 3] ![5, 1, 2, 3] 0
    ⟨(hP.1 _ hv).2, fun h => h.elim (fun h => h.2 (by decide)) fun h => h.2.2 (by decide)⟩
    ⟨hL, fun h => (mem_faces_map_castSucc_skeleton.1 h).2.2 (by decide)⟩ (by decide)).1 hv
  refine ⟨_, hm, hw, fun h => ?_⟩
  refine (hm.isOrientation_right.comp_swap_mem_iff (by decide) hL (i := 0) (j := 1)
    (by decide)).1 ?_ hw
  convert h using 1
  decide

/-- Value. The first complex must be oriented by the given set: an ordering with a repeated vertex
is not allowed in it. -/
theorem injective_of_subdivision (P Q : Set (Fin 4 → Fin 6))
    (h : IsOrientedBistellarMove ((skeleton (Fin 5) 3).map Fin.castSucc) P
      (((skeleton (Fin 5) 3).map Fin.castSucc).bistellarFlip {0, 1, 2, 3} {5}) Q) :
    ∀ v ∈ P, Function.Injective v :=
  fun v hv => (h.isOrientation_left.1 v hv).1

end OrientedBistellarMoveSanity

end Published.SimplicialComplex
