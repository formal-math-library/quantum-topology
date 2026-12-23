import Canon.Topology.Knot.Braid.Group

namespace Equiv.Perm

variable {m : ℕ} (τ : Equiv.Perm (Fin m))

def length : ℕ :=
  (Finset.univ.filter fun x : Fin m × Fin m => x.1 < x.2 ∧ τ x.2 < τ x.1).card

end Equiv.Perm

namespace BraidGroup

def toPerm (m : ℕ) :
    BraidGroup m →* Equiv.Perm (Fin m) :=
  PresentedGroup.toGroup
    (f := fun i : Fin (m - 1) =>
      Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩) <| by
    -- Disjoint transpositions: conjugating one by the other changes nothing.
    have far : ∀ u v x y : Fin m, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
        Equiv.swap u v * Equiv.swap x y = Equiv.swap x y * Equiv.swap u v := by
      intro u v x y hxu hxv hyu hyv
      calc
        Equiv.swap u v * Equiv.swap x y
            = Equiv.swap (Equiv.swap u v x) (Equiv.swap u v y) * Equiv.swap u v := by
              rw [Equiv.mul_swap_eq_swap_mul]
        _ = Equiv.swap x y * Equiv.swap u v := by
              rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
    -- Transpositions with one common point: their product conjugates the first to the second.
    have touching : ∀ u v x y : Fin m, v = x → u ≠ v → u ≠ y → v ≠ y →
        Equiv.swap u v * (Equiv.swap x y * Equiv.swap u v)
          = Equiv.swap x y * (Equiv.swap u v * Equiv.swap x y) := by
      rintro u v _ y rfl huv huy hvy
      have atU : (Equiv.swap u v * Equiv.swap v y) u = v := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huy, Equiv.swap_apply_left]
      have atV : (Equiv.swap u v * Equiv.swap v y) v = y := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm]
      calc
        Equiv.swap u v * (Equiv.swap v y * Equiv.swap u v)
            = (Equiv.swap u v * Equiv.swap v y) * Equiv.swap u v := (mul_assoc _ _ _).symm
        _ = Equiv.swap ((Equiv.swap u v * Equiv.swap v y) u)
              ((Equiv.swap u v * Equiv.swap v y) v) * (Equiv.swap u v * Equiv.swap v y) := by
              rw [Equiv.mul_swap_eq_swap_mul]
        _ = Equiv.swap v y * (Equiv.swap u v * Equiv.swap v y) := by rw [atU, atV]
    -- The alternating words that occur in the relations.
    have pair : ∀ x y : Fin (m - 1), CoxeterSystem.alternatingWord x y 2 = [x, y] := by
      intro x y
      simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
        List.nil_append, List.cons_append]
    have triple : ∀ x y : Fin (m - 1), CoxeterSystem.alternatingWord x y 3 = [y, x, y] := by
      intro x y
      simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
        List.nil_append, List.cons_append]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    simp only [CoxeterMatrix.braidRelation, Function.uncurry_apply_pair, Function.comp_def,
      map_mul, map_inv, map_list_prod, mul_inv_eq_one,
      List.map_map, FreeGroup.lift_apply_of]
    unfold CoxeterSystem.braidWord
    rcases eq_or_ne p q with rfl | hne
    · rfl
    have apart : p.val ≠ q.val := fun h => hne (Fin.ext h)
    have flip := (CoxeterMatrix.A (m - 1)).symmetric q p
    by_cases near : q.val + 1 = p.val ∨ p.val + 1 = q.val
    · have entry : CoxeterMatrix.A (m - 1) p q = 3 := by
        show (if p = q then 1 else _) = 3
        rw [if_neg hne, if_pos near]
      have entry' : CoxeterMatrix.A (m - 1) q p = 3 := flip.trans entry
      simp only [entry, entry', triple, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rcases near with h | h
      · refine touching _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [Ne, Fin.ext_iff] <;> omega
      · refine (touching _ _ _ _ ?_ ?_ ?_ ?_).symm <;> simp only [Ne, Fin.ext_iff] <;> omega
    · have entry : CoxeterMatrix.A (m - 1) p q = 2 := by
        show (if p = q then 1 else _) = 2
        rw [if_neg hne, if_neg near]
      have entry' : CoxeterMatrix.A (m - 1) q p = 2 := flip.trans entry
      simp only [entry, entry', pair, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      refine far _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [Ne, Fin.ext_iff] <;> omega

variable {n : ℕ} (τ : Equiv.Perm (Fin n))

def sigmaOfNat (i : ℕ) : BraidGroup n :=
  if hi : i < n - 1 then sigma ⟨i, hi⟩ else 1

def permWord : List ℕ :=
  (List.finRange n).flatMap fun y : Fin n =>
    (List.range (Finset.univ.filter fun x : Fin n => x < y ∧ τ y < τ x).card).map
      fun d : ℕ => y.val - 1 - d

def permBraid : BraidGroup n :=
  ((permWord τ).map sigmaOfNat).prod

def negPermBraid : BraidGroup n :=
  ((permWord τ).map fun i : ℕ => (sigmaOfNat i)⁻¹).prod

def transpositionBraid (x y : Fin n) : BraidGroup n :=
  permBraid (Equiv.swap x y)

def pureGenerator (y : Fin n) (x : Fin y) :
    BraidGroup n :=
  let g : BraidGroup n :=
    ((List.range (y.val - 1 - x.val)).map fun d : ℕ => sigmaOfNat (y.val - 1 - d)).prod
  g * sigmaOfNat x.val ^ 2 * g⁻¹

structure CombedBraid (k : ℕ) where
  perm : Equiv.Perm (Fin k)
  factor (y : Fin k) : FreeGroup (Fin y)

def CombedBraid.toBraid (β : CombedBraid n) :
    BraidGroup n :=
  ((List.finRange n).map fun y : Fin n => FreeGroup.lift (pureGenerator y) (β.factor y)).prod *
    permBraid β.perm

end BraidGroup
