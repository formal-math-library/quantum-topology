/-
Numbered words as elements and endomorphisms of surface groups.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.BoundedSearch
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Canon.Surface.ConjugacyProblem.Proofs.SurfaceWordProblem

/-!
# Values of numbered words

The program of the conjugacy problem sees words in numbered generators only.  Here is what they
mean in the surface group of genus `G`: the value of a word, of a list of `2 G` words as an
endomorphism, and the link with `NormalSurfaces.Conjugacy.HasLengthLE`.

## Main results

* `NormalSurfaces.Conjugacy.hasLengthLE_iff`: short elements are values of listed words.
* `NormalSurfaces.Conjugacy.exists_represents`: images that respect the relator give a
  homomorphism.
* `NormalSurfaces.Conjugacy.surfaceVal_substWord`: substitution is application.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open Canon.SurfaceWord (orientableWord)
open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- The element of the surface group of a numbered word; numbers from `2 G` on count nothing. -/
noncomputable def surfaceVal (G : ℕ) (w : GenWord) : SurfaceGroup G :=
  toSurfaceGroup G (wordVal [surfaceRelator G] w)

/-- The signed numbers of the generators of genus `G`. -/
def alphabet (G : ℕ) : List (ℕ × Bool) :=
  (List.range (2 * G)).flatMap fun k => [(k, true), (k, false)]

/-- A word with the listed images put in for the generators. -/
def substWord (h : List GenWord) (w : GenWord) : GenWord :=
  w.flatMap fun p => bif p.2 then h.getD p.1 [] else invRev (h.getD p.1 [])

/-- The endomorphism has the listed images of the generators. -/
def Represents (h : List GenWord) (F : SurfaceGroup G →* SurfaceGroup G) : Prop :=
  ∀ x : Fin G × Fin 2, F (PresentedGroup.of x) = surfaceVal G (h.getD (letterIndex x) [])

/-- The value of the empty word. -/
@[simp] theorem surfaceVal_nil : surfaceVal G [] = 1 := by
  simp [surfaceVal, wordVal, ← FreeGroup.one_eq_mk]

/-- The value of a product of words. -/
@[simp] theorem surfaceVal_append (u v : GenWord) :
    surfaceVal G (u ++ v) = surfaceVal G u * surfaceVal G v := by
  simp [surfaceVal, wordVal, ← FreeGroup.mul_mk]

/-- The value of an inverse word. -/
@[simp] theorem surfaceVal_invRev (u : GenWord) :
    surfaceVal G (invRev u) = (surfaceVal G u)⁻¹ := by
  simp [surfaceVal, wordVal, ← FreeGroup.inv_mk]

/-- A numbered surface word has the value of the word. -/
theorem surfaceVal_genWord (w : List ((Fin G × Fin 2) × Bool)) :
    surfaceVal G (genWord w) = PresentedGroup.mk {orientableWord G} (FreeGroup.mk w) := by
  rw [surfaceVal, ← toWordGroup_mk, toSurfaceGroup_toWordGroup]

/-- The value of a generator. -/
theorem surfaceVal_single (x : Fin G × Fin 2) :
    surfaceVal G [(letterIndex x, true)] = PresentedGroup.of x :=
  surfaceVal_genWord [(x, true)]

/-- A number below `2 G` is that of a generator. -/
theorem exists_letterIndex_eq {k : ℕ} (hk : k < 2 * G) :
    ∃ x : Fin G × Fin 2, letterIndex x = k :=
  ⟨(⟨k / 2, by omega⟩, ⟨k % 2, k.mod_lt two_pos⟩), Nat.div_add_mod k 2⟩

/-- Numbers which are no generators count nothing. -/
theorem surfaceVal_filter (w : GenWord) :
    surfaceVal G (w.filter fun p => decide (p.1 < 2 * G)) = surfaceVal G w := by
  induction w with
  | nil => rfl
  | cons p t ih =>
    rw [← List.singleton_append, List.filter_append, surfaceVal_append, surfaceVal_append, ih]
    congr 1
    rcases lt_or_ge p.1 (2 * G) with h | h
    · simp [h]
    · have hk : surfaceVal G [(p.1, true)] = 1 := by
        show toSurfaceGroup G (PresentedGroup.of p.1) = 1
        rw [toSurfaceGroup, PresentedGroup.toGroup.of, dif_neg (by omega)]
      obtain ⟨k, _ | _⟩ := p
      · rw [show [(k, false)] = invRev [(k, true)] from rfl, surfaceVal_invRev, hk]
        simp [invRev, Nat.not_lt.2 h]
      · simp [hk, Nat.not_lt.2 h]

/-- The alphabet has the numbers of the generators, with both signs. -/
theorem mem_alphabet {p : ℕ × Bool} : p ∈ alphabet G ↔ p.1 < 2 * G := by
  obtain ⟨k, _ | _⟩ := p <;> simp [alphabet]

/-- Short elements are the values of the listed words. -/
theorem hasLengthLE_iff {x : SurfaceGroup G} {N : ℕ} :
    HasLengthLE x N ↔ ∃ u ∈ wordsUpTo (alphabet G) N, surfaceVal G u = x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨genWord w, mem_wordsUpTo.2 ⟨by simpa [genWord] using hw, fun p hp => ?_⟩,
      surfaceVal_genWord w⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact mem_alphabet.2 (letterIndex_lt q.1)
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hlen, hmem⟩ := mem_wordsUpTo.1 hu
    obtain ⟨w, rfl⟩ := exists_genWord_eq fun p hp => mem_alphabet.1 (hmem p hp)
    exact ⟨w, by simpa [genWord] using hlen, (surfaceVal_genWord w).symm⟩

/-- A value is no longer than its word. -/
theorem hasLengthLE_surfaceVal (u : GenWord) : HasLengthLE (surfaceVal G u) u.length := by
  rw [← surfaceVal_filter]
  exact hasLengthLE_iff.2 ⟨_, mem_wordsUpTo.2 ⟨List.length_filter_le _ _,
    fun p hp => mem_alphabet.2 (of_decide_eq_true (List.mem_filter.1 hp).2)⟩, rfl⟩

/-- Substitution is application. -/
theorem surfaceVal_substWord {h : List GenWord} {F : SurfaceGroup G →* SurfaceGroup G}
    (hF : Represents h F) (w : GenWord) (hw : ∀ p ∈ w, p.1 < 2 * G) :
    surfaceVal G (substWord h w) = F (surfaceVal G w) := by
  induction w with
  | nil => simp [substWord]
  | cons p t ih =>
    obtain ⟨x, hx⟩ := exists_letterIndex_eq (hw p List.mem_cons_self)
    rw [show substWord h (p :: t) = (bif p.2 then h.getD p.1 [] else invRev (h.getD p.1 [])) ++
      substWord h t from List.flatMap_cons, ← List.singleton_append, surfaceVal_append,
      surfaceVal_append, map_mul, ih fun q hq => hw q (List.mem_cons_of_mem _ hq)]
    congr 1
    obtain ⟨k, _ | _⟩ := p <;> simp only at hx <;> subst hx
    · rw [show [(letterIndex x, false)] = invRev [(letterIndex x, true)] from rfl,
        surfaceVal_invRev, surfaceVal_single, map_inv, hF x]
      simp
    · rw [surfaceVal_single, hF x]
      simp

/-- Two endomorphisms with the same listed images are equal. -/
theorem Represents.unique {h : List GenWord} {F F' : SurfaceGroup G →* SurfaceGroup G}
    (hF : Represents h F) (hF' : Represents h F') : F = F' :=
  PresentedGroup.ext fun x => (hF x).trans (hF' x).symm

/-- Images which respect the relator give an endomorphism. -/
theorem exists_represents {h : List GenWord}
    (hrel : surfaceVal G (substWord h (surfaceRelator G)) = 1) :
    ∃ F : SurfaceGroup G →* SurfaceGroup G, Represents h F := by
  let f : Fin G × Fin 2 → SurfaceGroup G := fun x => surfaceVal G (h.getD (letterIndex x) [])
  have key : ∀ w : List ((Fin G × Fin 2) × Bool),
      FreeGroup.lift f (FreeGroup.mk w) = surfaceVal G (substWord h (genWord w)) := by
    intro w
    induction w with
    | nil => simp [substWord, genWord, ← FreeGroup.one_eq_mk]
    | cons p t ih =>
      rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
        (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, ih]
      obtain ⟨x, _ | _⟩ := p <;> simp [FreeGroup.lift_mk, substWord, genWord, f]
  have hr : FreeGroup.lift f (orientableWord G) = 1 := by
    obtain ⟨w, hw⟩ := exists_genWord_eq (G := G) (u := surfaceRelator G) fun p hp => by
      simp only [surfaceRelator, List.mem_flatMap, List.mem_range] at hp
      obtain ⟨i, hi, hp⟩ := hp
      fin_cases hp <;> simp <;> omega
    have hinj : Function.Injective (letterIndex (G := G)) := fun x y e => by
      rw [letterIndex, letterIndex] at e
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hmk : FreeGroup.mk w = orientableWord G := by
      refine FreeGroup.map_injective hinj ?_
      rw [← mk_surfaceRelator, ← hw, FreeGroup.map.mk]
      rfl
    exact ((congrArg (FreeGroup.lift f) hmk.symm).trans (key w)).trans (by rw [hw, hrel])
  exact ⟨PresentedGroup.toGroup (f := f) fun r hr' => Set.mem_singleton_iff.1 hr' ▸ hr,
    fun x => PresentedGroup.toGroup.of _⟩

/-- An automorphism is represented by the words of its small images. -/
theorem exists_represents_of_forall_hasLengthLE {N : ℕ} (F : SurfaceGroup G →* SurfaceGroup G)
    (hF : ∀ x, HasLengthLE (F (PresentedGroup.of x)) N) :
    ∃ h ∈ listsOfLength (wordsUpTo (alphabet G) N) (2 * G), Represents h F := by
  choose u hu hval using fun x => hasLengthLE_iff.1 (hF x)
  refine ⟨(List.range (2 * G)).map fun k => if hk : k < 2 * G then
      u (⟨k / 2, by omega⟩, ⟨k % 2, k.mod_lt two_pos⟩) else [],
    mem_listsOfLength.2 ⟨by simp, fun w hw => ?_⟩, fun x => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    rw [dif_pos (List.mem_range.1 hk)]
    exact hu _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (letterIndex_lt x),
      Option.map_some, Option.getD_some, dif_pos (letterIndex_lt x), hval]
    congr 2
    have := x.2.isLt
    ext <;> simp [letterIndex] <;> omega

end NormalSurfaces.Conjugacy
