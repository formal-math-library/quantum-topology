/-
Tests for the isomorphisms of spaces of chord diagrams given by bijections of the circles.
-/
import Canon.Published2.ChordCircles.Relabel

/-!
# Tests for `relabel` and `relabelReduced`

The value on a Gauss code, which determines the isomorphisms; identities and composites; the number
of chords, the projection to unframed chord diagrams and connected sums; and examples: exchanging
two circles, and the direction in which a cyclic renumbering of three circles moves a chord.
-/

namespace Published2.ChordCircles.RelabelTests

open ChordDiagram

variable {k l m : ℕ} (R : Type*) [CommRing R]

/-! ### Values on diagrams -/

/-- The class of the diagram with Gauss code `w` goes to the class of the diagram whose circle
`e c` carries the word of the circle `c` in `w`. -/
theorem relabel_of_mk (e : Fin k ≃ Fin l) {w : Fin k → List ℕ} {v : Fin l → List ℕ}
    (hw : IsCode w) (hv : IsCode v) (h : ∀ c, v (e c) = w c) :
    relabel R e (Space.of R (OnCircles.mk w hw)) = Space.of R (OnCircles.mk v hv) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  obtain rfl : v = fun c => w (e.symm c) := funext fun c => by rw [← h, Equiv.apply_symm_apply]
  exact Space.reindex_of_mk R e hw

/-- The class of the unframed diagram with Gauss code `w` goes to the class of the diagram whose
circle `e c` carries the word of the circle `c` in `w`. -/
theorem relabelReduced_of_mk (e : Fin k ≃ Fin l) {w : Fin k → List ℕ} {v : Fin l → List ℕ}
    (hw : IsCode w) (hv : IsCode v) (h : ∀ c, v (e c) = w c) :
    relabelReduced R e (ReducedSpace.of R (OnCircles.mk w hw))
      = ReducedSpace.of R (OnCircles.mk v hv) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  obtain rfl : v = fun c => w (e.symm c) := funext fun c => by rw [← h, Equiv.apply_symm_apply]
  exact ReducedSpace.reindex_of_mk R e hw

/-- A linear map with these values on the classes of diagrams is the isomorphism. -/
theorem eq_relabel (e : Fin k ≃ Fin l) (φ : Space R k →ₗ[R] Space R l)
    (h : ∀ (w : Fin k → List ℕ) (v : Fin l → List ℕ) (hw : IsCode w) (hv : IsCode v),
      (∀ c, v (e c) = w c) →
        φ (Space.of R (OnCircles.mk w hw)) = Space.of R (OnCircles.mk v hv)) :
    φ = relabel R e := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hc : ∀ c, w (e.symm (e c)) = w c := fun c => by rw [Equiv.symm_apply_apply]
  rw [h w _ hw (hw.reindex e) hc, LinearEquiv.coe_coe, relabel_of_mk R e hw (hw.reindex e) hc]

/-- A bijection of the circles with themselves renumbers the circles. -/
theorem relabel_perm (σ : Equiv.Perm (Fin k)) : relabel R σ = Space.reindex R σ := rfl

/-- A bijection of the circles with themselves renumbers the circles of unframed diagrams. -/
theorem relabelReduced_perm (σ : Equiv.Perm (Fin k)) :
    relabelReduced R σ = ReducedSpace.reindex R σ := rfl

/-! ### Functoriality -/

/-- The identity of the circles gives the identity. -/
theorem relabel_refl (x : Space R k) : relabel R (Equiv.refl (Fin k)) x = x := by
  rw [relabel_perm]
  exact LinearEquiv.congr_fun (Space.reindex_one R) x

/-- A composite of bijections gives the composite of the isomorphisms. -/
theorem relabel_trans (e : Fin k ≃ Fin l) (f : Fin l ≃ Fin m) (x : Space R k) :
    relabel R (e.trans f) x = relabel R f (relabel R e x) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  obtain rfl : k = m := Fin.equiv_iff_eq.mp ⟨f⟩
  exact Space.reindex_mul_apply R f e x

/-- The inverse bijection gives the inverse isomorphism. -/
theorem relabel_symm (e : Fin k ≃ Fin l) : (relabel R e).symm = relabel R e.symm := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  exact Space.reindex_symm R e

/-- The identity of the circles gives the identity of the unframed diagrams. -/
theorem relabelReduced_refl (x : ReducedSpace R k) :
    relabelReduced R (Equiv.refl (Fin k)) x = x := by
  rw [relabelReduced_perm]
  exact LinearEquiv.congr_fun (ReducedSpace.reindex_one R) x

/-- A composite of bijections gives the composite of the isomorphisms of unframed diagrams. -/
theorem relabelReduced_trans (e : Fin k ≃ Fin l) (f : Fin l ≃ Fin m) (x : ReducedSpace R k) :
    relabelReduced R (e.trans f) x = relabelReduced R f (relabelReduced R e x) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  obtain rfl : k = m := Fin.equiv_iff_eq.mp ⟨f⟩
  exact ReducedSpace.reindex_mul_apply R f e x

/-! ### The structure of the spaces -/

/-- The isomorphisms are compatible with the projection to unframed chord diagrams. -/
theorem toReduced_relabel (e : Fin k ≃ Fin l) (x : Space R k) :
    Space.toReduced R l (relabel R e x) = relabelReduced R e (Space.toReduced R k x) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  exact Space.toReduced_reindex R e x

/-- The number of chords is kept: the part of each degree goes onto the part of this degree. -/
theorem map_degree_relabel (e : Fin k ≃ Fin l) (n : ℕ) :
    (Space.degree R k n).map (relabel R e).toLinearMap = Space.degree R l n := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  exact Space.map_degree_reindex R e n

/-- The number of chords of unframed diagrams is kept. -/
theorem map_degree_relabelReduced (e : Fin k ≃ Fin l) (n : ℕ) :
    (ReducedSpace.degree R k n).map (relabelReduced R e).toLinearMap
      = ReducedSpace.degree R l n := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  exact ReducedSpace.map_degree_reindex R e n

/-- A diagram joined to the circle `c` by connected sum is joined to the circle `e c` afterwards. -/
theorem relabel_connectedSum (e : Fin k ≃ Fin l) (c : Fin k) (a : Space R 1) (x : Space R k) :
    relabel R e (Space.connectedSum c a x) = Space.connectedSum (e c) a (relabel R e x) := by
  obtain rfl : k = l := Fin.equiv_iff_eq.mp ⟨e⟩
  have h1 : ∀ A : OnCircles 1,
      (relabel R e).toLinearMap.comp (Space.connectedSum c (Space.of R A))
        = (Space.connectedSum (e c) (Space.of R A)).comp (relabel R e).toLinearMap := by
    intro A
    refine Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hv : ∀ c', (fun c => w (e.symm c)) (e c') = w c' := fun c' => by
      simp only [Equiv.symm_apply_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      relabel_of_mk R e hw (hw.reindex e) hv, Space.connectedSum_of_mk_eq_of,
      Space.connectedSum_of_mk_eq_of]
    refine relabel_of_mk R e _ _ fun c' => ?_
    unfold sumWords spliceWords prependAt
    by_cases h : c' = c
    · subst h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (e.injective h')]
      simp
  have h2 : (relabel R e).toLinearMap.comp ((Space.connectedSum c).flip x)
      = (Space.connectedSum (e c)).flip (relabel R e x) :=
    Space.hom_ext fun A => LinearMap.congr_fun (h1 A) x
  exact LinearMap.congr_fun h2 a

/-! ### Examples -/

/-- Exchanging two circles moves a chord on the first circle to the second. -/
theorem relabel_swap (h : IsCode ![[0, 0], []]) (h' : IsCode ![[], [0, 0]]) :
    relabel R (Equiv.swap (0 : Fin 2) 1) (Space.of R (OnCircles.mk ![[0, 0], []] h))
      = Space.of R (OnCircles.mk ![[], [0, 0]] h') :=
  Space.reindex_swap_of R h h'

/-- Exchanging two circles is not the identity. -/
theorem relabel_swap_ne [Nontrivial R] (h : IsCode ![[0, 0], []]) :
    relabel R (Equiv.swap (0 : Fin 2) 1) (Space.of R (OnCircles.mk ![[0, 0], []] h))
      ≠ Space.of R (OnCircles.mk ![[0, 0], []] h) :=
  Space.reindex_swap_ne R h

/-- Exchanging two of three circles is not the identity of the unframed diagrams. -/
theorem relabelReduced_swap_ne [Nontrivial R] (h : IsCode ![[0, 1], [0], [1]]) :
    relabelReduced R (Equiv.swap (0 : Fin 3) 1)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h))
      ≠ ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h) :=
  ReducedSpace.reindex_swap_ne R h

/-- The cyclic renumbering `0 ↦ 1 ↦ 2 ↦ 0` of three circles moves a chord on the circle `0` to the
circle `1`. -/
theorem relabel_finRotate (h : IsCode ![[0, 0], [], []]) (h' : IsCode ![[], [0, 0], []]) :
    relabel ℤ (finRotate 3) (Space.of ℤ (OnCircles.mk ![[0, 0], [], []] h))
      = Space.of ℤ (OnCircles.mk ![[], [0, 0], []] h') :=
  relabel_of_mk ℤ _ h h' fun c => by fin_cases c <;> rfl

/-- The cyclic renumbering `0 ↦ 1 ↦ 2 ↦ 0` of three circles moves two parallel chords between the
circles `2` and `0` to the circles `0` and `1`. -/
theorem relabelReduced_finRotate (h : IsCode ![[0, 1], [], [0, 1]])
    (h' : IsCode ![[0, 1], [0, 1], []]) :
    relabelReduced ℤ (finRotate 3) (ReducedSpace.of ℤ (OnCircles.mk ![[0, 1], [], [0, 1]] h))
      = ReducedSpace.of ℤ (OnCircles.mk ![[0, 1], [0, 1], []] h') :=
  relabelReduced_of_mk ℤ _ h h' fun c => by fin_cases c <;> rfl

/-- The inverse renumbering moves these chords elsewhere, to the circles `1` and `2`. -/
theorem relabelReduced_finRotate_symm_ne (h : IsCode ![[0, 1], [], [0, 1]])
    (h' : IsCode ![[0, 1], [0, 1], []]) :
    relabelReduced ℤ (finRotate 3).symm
        (ReducedSpace.of ℤ (OnCircles.mk ![[0, 1], [], [0, 1]] h))
      ≠ ReducedSpace.of ℤ (OnCircles.mk ![[0, 1], [0, 1], []] h') := by
  rw [relabelReduced_of_mk ℤ (finRotate 3).symm h
    (by decide : IsCode ![[], [0, 1], [0, 1]]) fun c => by fin_cases c <;> rfl]
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet ℤ (k := 3)
    fun f => if f 0 = 2 then 1 else 0
  intro he
  have h1 := congrArg ε he
  rw [hε, hε, if_pos (by decide : ∀ c : Fin 3, (![[], [0, 1], [0, 1]] c).Nodup),
    if_pos (by decide : ∀ c : Fin 3, (![[0, 1], [0, 1], []] c).Nodup)] at h1
  simp at h1

end Published2.ChordCircles.RelabelTests
