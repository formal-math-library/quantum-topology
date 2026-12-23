import Canon.Other.Proofs.Lemmas.DiagramAlgebra.MatchingWeight
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Slide
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalOffsets
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals

/-!
# A cap carried round a petal

The nested matching of a row of petals, with two neighbours of one bundle joined by a cap, is
the nested matching with two strands fewer at that petal and a cup at the mirrored neighbours of
the other bundle.

## Main results

* `Canon.PlanarMatching.cupAt_comp_petalNest_reflect`
-/

noncomputable section

open Function Sum
open Canon.StrandShift (rowOffset rowOffset_succ val_petalPlace_eq)

namespace Canon.PlanarMatching

variable {g : ℕ}

/-- The petals before a petal end before it. -/
theorem rowOffset_add_le (a : Fin g → ℕ) {j i : Fin g} (h : j < i) :
    rowOffset a j + 2 * a j ≤ rowOffset a i := by
  rw [← rowOffset_succ a j.isLt]
  exact Finset.sum_le_sum_of_subset fun m hm => by
    simp at hm ⊢
    omega

variable {a : Fin g → ℕ} {i : Fin g} {s : Bool} {c k m : ℕ} {p : Fin (m + 2 + 1)} {q : Fin (m + 1)}

/-- The number in its old bundle of a point left after removing two neighbours on each side. -/
def slidNumber (i : Fin g) (s : Bool) (c k : ℕ) (j : Fin g) (t : Bool) (v : ℕ) :
    ℕ :=
  if j = i then (if v < (if t = s then k else c - k) then v else v + 2) else v

variable (ha : a i = c + 2) (hk : k ≤ c) (hn : petalSize a = m + 2 + 2)
  (hm : petalSize (update a i c) = m)
  (hp : (p : ℕ) = rowOffset a i + (if s then c + 2 else 0) + k)
  (hq : (q : ℕ) = rowOffset a i + (if s then 0 else c) + (c - k))

include ha

omit hk in
theorem slidNumber_lt (j : Fin g) (t : Bool) (v : Fin (update a i c j)) :
    slidNumber i s c k j t v < a j := by
  obtain ⟨v, hv⟩ := v
  simp only [slidNumber]
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self] at hv
    split_ifs <;> omega
  · rw [update_of_ne hj] at hv
    rwa [if_neg hj]

/-- The point of the old row of a point of the new one. -/
def slidPlace (s : Bool) (k : ℕ) (j : Fin g) (t : Bool) (v : Fin (update a i c j)) :
    Fin (petalSize a) :=
  petalPlace a j t ⟨slidNumber i s c k j t v, slidNumber_lt ha j t v⟩

include hk in
/-- The mirrored point of an old point is the old point of the mirrored one. -/
theorem rowMap_petalNest_slidPlace (j : Fin g) (t : Bool) (v : Fin (update a i c j)) :
    rowMap (petalNest a) (slidPlace ha s k j t v) = slidPlace ha s k j (!t) v.rev := by
  rw [slidPlace, rowMap_petalNest, slidPlace]
  congr 1
  refine Fin.ext ?_
  obtain ⟨v, hv⟩ := v
  simp only [slidNumber, Fin.val_rev]
  rcases eq_or_ne j i with rfl | hj
  · simp only [update_self] at hv ⊢
    cases s <;> cases t <;> simp [ha] <;> split_ifs <;> omega
  · simp only [update_of_ne hj, if_neg hj] at hv ⊢

include hk hn hp hq in
/-- Removing the two pairs of neighbours leaves the points of the new row in their order. -/
theorem skip_skip_petalPlace (j : Fin g) (t : Bool) (v : Fin (update a i c j)) :
    skipEquiv p (inr (skipEquiv q (inr (Fin.cast hm (petalPlace (update a i c) j t v))))) =
      Fin.cast hn (slidPlace ha s k j t v) := by
  refine Fin.ext ?_
  obtain ⟨v, hv⟩ := v
  simp only [skipEquiv_inr, Fin.val_cast, slidPlace, val_petalPlace_eq, slidNumber, hp, hq]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [StrandShift.rowOffset_update_of_le a i c hj.le, update_of_ne hj.ne, if_neg hj.ne]
    rw [update_of_ne hj.ne] at hv
    have := rowOffset_add_le a hj
    cases t <;> cases s <;> simp <;> split_ifs <;> omega
  · rw [StrandShift.rowOffset_update_of_le a _ c le_rfl, update_self, if_pos rfl]
    rw [update_self] at hv
    cases t <;> cases s <;> simp [ha] <;> split_ifs <;> omega
  · have h := StrandShift.rowOffset_update_of_lt a i c (n := j) hj
    rw [update_of_ne hj.ne', if_neg hj.ne']
    rw [update_of_ne hj.ne'] at hv
    have := rowOffset_add_le a hj
    cases t <;> cases s <;> simp <;> split_ifs <;> omega

include hk hn hm hp hq in
/-- **The cap carried round a petal.** -/
theorem cupAt_comp_petalNest_reflect :
    (cupAt p).comp ((petalNest a).cast rfl hn).reflect =
        (((petalNest (update a i c)).cast rfl hm).comp (cupAt q)).reflect ∧
      loopCount (cupAt p) ((petalNest a).cast rfl hn).reflect = 0 := by
  set E := (petalNest a).cast rfl hn with hE
  set B := ((petalNest (update a i c)).cast rfl hm).comp (cupAt q) with hB
  have hnest : ∀ r, E.reflect.partner (inl (Fin.cast hn r)) =
      inl (Fin.cast hn (rowMap (petalNest a) r)) := fun r => by
    rw [reflect_partner, Sum.swap_inl, show inr (Fin.cast hn r) =
      Sum.map (Fin.cast (rfl : 0 = 0)) (Fin.cast hn) (inr r : Fin 0 ⊕ _) from rfl, hE, cast_partner,
      partner_inr_eq]
    rfl
  have hv : ∀ e : Fin 2, k + (e : ℕ) < a i := fun e => by omega
  have hpL : ∀ e : Fin 2, skipEquiv p (inl e) = Fin.cast hn (petalPlace a i s ⟨k + e, hv e⟩) :=
    fun e => Fin.ext (by
      simp [val_petalPlace_eq, hp, ha]
      cases s <;> simp <;> omega)
  have hqR : ∀ e : Fin 2, skipEquiv p (inr (skipEquiv q (inl e))) =
      Fin.cast hn (petalPlace a i (!s) ⟨c - k + e, by omega⟩) := fun e => Fin.ext (by
      simp [val_petalPlace_eq, hp, hq, ha]
      cases s <;> simp <;> split_ifs <;> omega)
  have hpair : ∀ e : Fin 2, E.reflect.partner (inl (skipEquiv p (inl e))) =
      insertCapEquiv p (inr (inl (skipEquiv q (inl e.rev)))) := fun e => by
    rw [hpL, hnest, rowMap_petalNest]
    refine congrArg inl (Eq.trans ?_ (hqR e.rev).symm)
    congr 2
    refine Fin.ext ?_
    simp [Fin.val_rev, ha]
    omega
  have hi : E.reflect.partner (inl (skipEquiv p (inl 0))) ≠ inl (skipEquiv p (inl 1)) := by
    rw [hpair]
    intro h
    exact Sum.inr_ne_inl ((skipEquiv p).injective (inl_injective h))
  obtain ⟨hl, u, w, -, hu, hw, huw, hrest⟩ := exists_arcs_cupAt_comp p E.reflect hi
  refine ⟨PlanarMatching.ext (funext fun x => ?_), hl⟩
  rw [hpair] at hu hw
  obtain rfl : u = inl (skipEquiv q (inl (Fin.rev 0))) :=
    inr_injective ((insertCapEquiv p).injective hu.symm)
  obtain rfl : w = inl (skipEquiv q (inl (Fin.rev 1))) :=
    inr_injective ((insertCapEquiv p).injective hw.symm)
  have hBp : ∀ e : Fin 2, B.reflect.partner (inl (skipEquiv q (inl e))) =
      inl (skipEquiv q (inl e.rev)) := fun e => by
    rw [reflect_partner, Sum.swap_inl, hB, comp_cupAt_partner_pair]
    rfl
  rcases x with x | x
  swap
  · exact x.elim0
  obtain ⟨z, rfl⟩ := (skipEquiv q).surjective x
  rcases z with e | r
  · rw [hBp]
    fin_cases e
    · have := congrArg ((cupAt p).comp E.reflect).partner huw
      rw [partner_partner] at this
      exact this.symm
    · exact huw
  obtain ⟨r, rfl⟩ : ∃ r', Fin.cast hm r' = r := ⟨Fin.cast hm.symm r, by simp⟩
  obtain ⟨j, t, v, rfl⟩ := exists_petalPlace (update a i c) r
  set y := skipEquiv q (inr (Fin.cast hm (petalPlace (update a i c) j t v))) with hy
  have hne : ∀ e : Fin 2, (inl y : Fin (m + 2) ⊕ Fin 0) ≠ inl (skipEquiv q (inl e)) := fun e h =>
    Sum.inr_ne_inl ((skipEquiv q).injective (inl_injective h))
  have h := hrest (inl y) (hne _) (hne _)
  rw [show insertCapEquiv p (inr (inl y : Fin (m + 2) ⊕ Fin 0)) = inl
      (skipEquiv p (inr y)) from rfl,
    hy, skip_skip_petalPlace ha hk hn hm hp hq, hnest, rowMap_petalNest_slidPlace ha hk,
    ← skip_skip_petalPlace ha hk hn hm hp hq] at h
  have h' : ((cupAt p).comp E.reflect).partner (inl y) =
      inl (skipEquiv q (inr (Fin.cast hm (petalPlace (update a i c) j (!t) v.rev)))) :=
    inr_injective ((insertCapEquiv p).injective h.symm)
  refine h'.trans ?_
  have hb := comp_cupAt_partner_map ((petalNest (update a i c)).cast rfl hm) q
    (inr (Fin.cast hm (petalPlace (update a i c) j t v)))
  rw [reflect_partner, Sum.swap_inl, hB, hy]
  rw [Sum.map_inr] at hb
  rw [hb, show (inr (Fin.cast hm (petalPlace (update a i c) j t v)) : Fin 0 ⊕ Fin m) =
    Sum.map (Fin.cast (rfl : 0 = 0)) (Fin.cast hm)
        (inr (petalPlace (update a i c) j t v) : Fin 0 ⊕ _)
    from rfl, cast_partner, partner_inr_eq, rowMap_petalNest]
  rfl

end Canon.PlanarMatching

end
