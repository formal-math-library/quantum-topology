/-
Braid identities decided by Artin's action.
-/
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Dehornoy.SignFunction

/-!
# Identities in a chain of five

Five elements of a group, each braiding with the next and commuting with the others, satisfy
every identity of the braid group on six strands, and those are decided by Artin's action on the
free group.

The action is computed on reduced words: a braid letter replaces each letter by a short word, and
each letter of that word cancels at once with what follows it. The functions are written with
recursors, so that the kernel evaluates them in few steps.

## Main results

* `Surface.Wajnryb.IsBraidFive`: the relations of five consecutive elements of a chain.
* `Surface.Wajnryb.braid_eq_of_reducedAction`: equal actions give equal braids.
-/

open Braid

namespace Surface.Wajnryb

/-- The conditions on five consecutive elements of a chain. -/
def IsBraidFive {G : Type*} [Group G] (a : Fin 5 → G) : Prop :=
  (∀ i j : Fin 5, i.val + 2 ≤ j.val → a i * a j = a j * a i) ∧
    ∀ i j : Fin 5, i.val + 1 = j.val → a i * a j * a i = a j * a i * a j

/-- A letter put before a word; the two cancel if the word begins with the inverse letter. -/
def consReduced (x : ℕ × Bool) (L : List (ℕ × Bool)) : List (ℕ × Bool) :=
  L.rec [x] fun y M _ => bif Nat.beq x.1 y.1 && (x.2 ^^ y.2) then M else x :: y :: M

/-- Putting a letter before a word with cancellation multiplies by the letter. -/
theorem mk_consReduced (x : ℕ × Bool) (L : List (ℕ × Bool)) :
    FreeGroup.mk (consReduced x L) = FreeGroup.mk [x] * FreeGroup.mk L := by
  obtain ⟨i, a⟩ := x
  rcases L with _ | ⟨⟨j, b⟩, L⟩
  · exact (mul_one _).symm
  · show FreeGroup.mk (bif Nat.beq i j && (a ^^ b) then L else (i, a) :: (j, b) :: L) = _
    cases h : Nat.beq i j && (a ^^ b)
    · rfl
    · obtain ⟨hi, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain rfl := Nat.eq_of_beq_eq_true hi
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact (Quot.sound (FreeGroup.Red.Step.not (L₁ := []))).symm

/-- A braid letter applied to a word, with cancellation after every letter. -/
def reducedStep (l : ℕ × Bool) (L : List (ℕ × Bool)) : List (ℕ × Bool) :=
  L.rec [] fun x _ M => (artinLetterWord l x).rec M fun y _ N => consReduced y N

/-- The word computed for a braid letter represents the image in Artin's action. -/
theorem mk_reducedStep (l : ℕ × Bool) (L : List (ℕ × Bool)) :
    FreeGroup.mk (reducedStep l L) = artinLetter l (FreeGroup.mk L) := by
  have h (K M : List (ℕ × Bool)) :
      FreeGroup.mk (K.rec M fun y _ N => consReduced y N) = FreeGroup.mk K * FreeGroup.mk M := by
    induction K with
    | nil => exact (one_mul _).symm
    | cons y K ih =>
      exact (mk_consReduced _ _).trans ((congrArg _ ih).trans (mul_assoc _ _ _).symm)
  induction L with
  | nil => exact (map_one _).symm
  | cons x L ih =>
    refine (h _ _).trans ?_
    rw [mk_artinLetterWord]
    exact (congrArg _ ih).trans (map_mul (artinLetter l) _ _).symm

/-- Artin's automorphism, computed on reduced words. -/
def reducedAut (i : ℕ) : MulAut (FreeGroup ℕ) where
  toFun := Quot.lift (fun L => FreeGroup.mk (reducedStep (i, true) L)) fun L M h => by
    rw [mk_reducedStep, mk_reducedStep]
    exact congrArg _ (Quot.sound h)
  invFun := Quot.lift (fun L => FreeGroup.mk (reducedStep (i, false) L)) fun L M h => by
    rw [mk_reducedStep, mk_reducedStep]
    exact congrArg _ (Quot.sound h)
  left_inv := by
    rintro ⟨L⟩
    exact (mk_reducedStep _ _).trans ((congrArg _ (mk_reducedStep _ _)).trans
      (MulAut.inv_apply_self _ (artinAut i) _))
  right_inv := by
    rintro ⟨L⟩
    exact (mk_reducedStep _ _).trans ((congrArg _ (mk_reducedStep _ _)).trans
      (MulAut.apply_inv_self _ (artinAut i) _))
  map_mul' := by
    rintro ⟨L⟩ ⟨M⟩
    exact (mk_reducedStep (i, true) (L ++ M)).trans
      ((map_mul (artinAut i) (FreeGroup.mk L) (FreeGroup.mk M)).trans
        (congrArg₂ (· * ·) (mk_reducedStep (i, true) L) (mk_reducedStep (i, true) M)).symm)

/-- The computed automorphism is Artin's. -/
theorem reducedAut_eq (i : ℕ) : reducedAut i = artinAut i :=
  MulEquiv.ext fun x => Quot.inductionOn x (mk_reducedStep (i, true))

/-- Artin's action, computed on reduced words. -/
def reducedAction (n : ℕ) : BraidGroup n →* MulAut (FreeGroup ℕ) :=
  BraidGroup.lift (fun i => reducedAut i.val)
    (fun _ _ h => by simpa only [reducedAut_eq] using artinAut_comm h)
    (fun i _ h => by simpa only [reducedAut_eq] using h ▸ artinAut_braid i.val)

/-- The computed action is Artin's action. -/
theorem reducedAction_eq (n : ℕ) : reducedAction n = BraidGroup.artinAction n :=
  PresentedGroup.ext fun i => by
    show reducedAction n (BraidGroup.σ i) = BraidGroup.artinAction n (BraidGroup.σ i)
    rw [reducedAction, BraidGroup.lift_σ, reducedAut_eq, BraidGroup.artinAction_σ]

/-- Two braids with the same action on the first `n` letters are equal. -/
theorem braid_eq_of_reducedAction {n : ℕ} {b c : BraidGroup n}
    (h : ∀ k : Fin n, reducedAction n b (FreeGroup.of k.val) =
      reducedAction n c (FreeGroup.of k.val)) : b = c := by
  rw [reducedAction_eq] at h
  refine BraidGroup.artinAction_injective n (MulEquiv.toMonoidHom_injective
    (FreeGroup.ext_hom _ _ fun k => ?_))
  rcases lt_or_ge k n with hk | hk
  · exact h ⟨k, hk⟩
  · exact (artinAction_of_ge b hk).trans (artinAction_of_ge c hk).symm

end Surface.Wajnryb
