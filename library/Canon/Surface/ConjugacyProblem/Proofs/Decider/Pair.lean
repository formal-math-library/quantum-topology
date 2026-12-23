/-
The decider for two automorphisms and an unordered family of unoriented classes.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct
import Canon.Surface.ConjugacyProblem.Proofs.Model.Classes

/-!
# Deciding conjugacy of two automorphisms with a family of classes

The words of an automorphism do not show how long those of its inverse are: they are searched.
The classes of the second state are every choice of classes of the family and their inverses, so
that the family is matched up to order and direction.

## Main results

* `NormalSurfaces.Conjugacy.exists_partrec_conjugate_pair`: the decider, from the geometry.

This file contains lemmas and auxiliary definitions only.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {A : ℕ → GenWord → Bool}

/-- The words with the numbers that name no generator left out. -/
def shortLetters (G : ℕ) (l : List GenWord) : List GenWord :=
  l.map fun w => w.filter fun p => decide (p.1 < 2 * G)

/-- The lengths of the words, added. -/
def lengthSum (l : List GenWord) : ℕ :=
  (l.map List.length).sum

/-- Whether a tuple of short words inverts the images. -/
def hasShortInverse (A : ℕ → GenWord → Bool) (G : ℕ) (h : List GenWord) (N : ℕ) : Bool :=
  (imageLists G N).any fun h' => undoes A G h h'

/-- The choices of a word or its inverse for every class. -/
def classTargets (c : List GenWord) : List (List GenWord) :=
  listsOfLength (c ++ c.map invRev) c.length

/-- The entries of the filtered list are filtered entries. -/
theorem getD_shortLetters (l : List GenWord) (k : ℕ) :
    (shortLetters G l).getD k [] = (l.getD k []).filter fun p => decide (p.1 < 2 * G) := by
  rw [shortLetters, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp

/-- Leaving out the numbers that name no generator keeps the values. -/
theorem surfaceVal_getD_shortLetters (l : List GenWord) (k : ℕ) :
    surfaceVal G ((shortLetters G l).getD k []) = surfaceVal G (l.getD k []) := by
  rw [getD_shortLetters, surfaceVal_filter]

/-- The filtered words use generator numbers only. -/
theorem lt_of_mem_shortLetters {l : List GenWord} {w : GenWord} (hw : w ∈ shortLetters G l)
    {p : ℕ × Bool} (hp : p ∈ w) : p.1 < 2 * G := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
  exact of_decide_eq_true (List.mem_filter.1 hp).2

/-- Every word is at most as long as the sum. -/
theorem length_le_lengthSum {l : List GenWord} {w : GenWord} (hw : w ∈ l) :
    w.length ≤ lengthSum l :=
  List.le_sum_of_mem (List.mem_map_of_mem hw)

/-- The value of every entry is short within the sum. -/
theorem hasLengthLE_getD (l : List GenWord) (k : ℕ) :
    HasLengthLE (surfaceVal G (l.getD k [])) (lengthSum l) := by
  refine (hasLengthLE_surfaceVal _).mono ?_
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact length_le_lengthSum (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ hk]
    simp

/-- An automorphism given by its images has a short inverse, for some bound. -/
theorem exists_hasShortInverse (hA : IsWordTest A) {h : List GenWord}
    {φ : MulAut (SurfaceGroup G)} (hφ : Represents h φ.toMonoidHom) :
    ∃ N, hasShortInverse A G h N = true := by
  choose n hn using fun x : Fin G × Fin 2 => exists_hasLengthLE (φ.symm (PresentedGroup.of x))
  obtain ⟨h', hh', hF'⟩ := exists_represents_of_forall_hasLengthLE φ.symm.toMonoidHom
    fun x => (hn x).mono (Finset.le_sup (f := n) (Finset.mem_univ x))
  refine ⟨Finset.univ.sup n, List.any_eq_true.2 ⟨h', hh', ?_⟩⟩
  simp only [undoes, List.all_eq_true, List.mem_range, sameVal_iff hA, genLetter]
  intro k hk
  obtain ⟨x, rfl⟩ := exists_letterIndex_eq hk
  rw [surfaceVal_substWord_getD hφ hF' x fun p => lt_of_mem_getD_imageLists hh', surfaceVal_single]
  simp

/-- The bound found by the search and the lengths of the images bound the automorphism. -/
theorem isSmallAut_of_hasShortInverse (hA : IsWordTest A) {h : List GenWord}
    {φ : MulAut (SurfaceGroup G)} (hφ : Represents h φ.toMonoidHom) {N M : ℕ}
    (hN : hasShortInverse A G h N = true) (hNM : N ≤ M) (hM : lengthSum h ≤ M) :
    IsSmallAut M φ := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [show φ (PresentedGroup.of x) = surfaceVal G (h.getD (letterIndex x) []) from hφ x]
    exact (hasLengthLE_getD h _).mono hM
  obtain ⟨h', hh', hu⟩ := List.any_eq_true.1 hN
  simp only [undoes, List.all_eq_true, List.mem_range, sameVal_iff hA, genLetter] at hu
  have hx := hu _ (letterIndex_lt x)
  rw [surfaceVal_substWord hφ _ fun p => lt_of_mem_getD_imageLists hh', surfaceVal_single] at hx
  rw [← hx, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  obtain ⟨hlen, hmem⟩ := mem_listsOfLength.1 hh'
  have hlt : letterIndex x < h'.length := hlen.symm ▸ letterIndex_lt x
  rw [List.getD_eq_getElem _ _ hlt]
  exact (hasLengthLE_surfaceVal _).mono
    ((mem_wordsUpTo.1 (hmem _ (List.getElem_mem hlt))).1.trans hNM)

/-- Dropping the numbers that name no generator is computable. -/
theorem computable_shortLetters {α : Type} [Primcodable α] {g : α → ℕ} {l : α → List GenWord}
    (hg : Computable g) (hl : Computable l) : Computable fun a => shortLetters (g a) (l a) :=
  computable_map hl (computable_filter Computable.snd (Primrec.nat_lt.decide.to_comp.comp
    (Computable.fst.comp Computable.snd) (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hg.comp (Computable.fst.comp Computable.fst)))).to₂).to₂

/-- The sum of the lengths is computable. -/
theorem computable_lengthSum : Computable lengthSum :=
  ((Primrec.list_foldl (Primrec.list_map Primrec.id (Primrec.list_length.comp Primrec.snd).to₂)
    (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
    simp [lengthSum, List.sum_eq_foldl]).to_comp

/-- The search for a short inverse is computable. -/
theorem computable_hasShortInverse {α : Type} [Primcodable α] {g : α → ℕ}
    {l : α → List GenWord} (hA : Computable₂ A) (hg : Computable g) (hl : Computable l) :
    Computable₂ fun a n => hasShortInverse A (g a) (l a) n :=
  (computable_any (computable_imageLists (hg.comp Computable.fst) Computable.snd)
    (computable_undoes hA (hg.comp (Computable.fst.comp Computable.fst))
      (hl.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂).to₂

/-- A target lists at every place a class of the family or its inverse. -/
theorem exists_index_of_mem_classTargets {cs T : List GenWord} (hT : T ∈ classTargets cs) {j : ℕ}
    (hj : j < cs.length) : ∃ i, i < cs.length ∧
      (surfaceVal G (T.getD j []) = surfaceVal G (cs.getD i []) ∨
        surfaceVal G (T.getD j []) = (surfaceVal G (cs.getD i []))⁻¹) := by
  obtain ⟨hTl, hTm⟩ := mem_listsOfLength.1 hT
  have hj' : j < T.length := hTl.symm ▸ hj
  rw [List.getD_eq_getElem _ _ hj']
  rcases List.mem_append.1 (hTm _ (List.getElem_mem hj')) with hw | hw
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hw
    exact ⟨i, hi, .inl (by rw [List.getD_eq_getElem _ _ hi, he])⟩
  · obtain ⟨v, hv, hve⟩ := List.mem_map.1 hw
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, .inr (by rw [List.getD_eq_getElem _ _ hi, he, ← hve, surfaceVal_invRev])⟩

/-- A class that is one of the family up to direction is that of a word of the family or of the
inverse of one. -/
theorem exists_isConj_of_index {cs : List GenWord} {x : SurfaceGroup G} {i : ℕ}
    (hi : i < cs.length) (z : SurfaceGroup G)
    (h : x = z * surfaceVal G (cs.getD i []) * z⁻¹ ∨
      x = z * (surfaceVal G (cs.getD i []))⁻¹ * z⁻¹) :
    ∃ w ∈ cs ++ cs.map invRev, IsConj x (surfaceVal G w) := by
  rw [List.getD_eq_getElem _ _ hi] at h
  rcases h with h | h
  · exact ⟨_, List.mem_append_left _ (List.getElem_mem hi),
      isConj_iff.2 ⟨z⁻¹, by rw [h]; group⟩⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hi)),
      isConj_iff.2 ⟨z⁻¹, by rw [surfaceVal_invRev, h]; group⟩⟩

/-- The unbounded search for the bound of a short inverse halts. -/
theorem exists_mem_rfind_hasShortInverse (hA : IsWordTest A) {h : List GenWord}
    {φ : MulAut (SurfaceGroup G)} (hφ : Represents h φ.toMonoidHom) :
    ∃ n, n ∈ Nat.rfind (fun n => Part.some (hasShortInverse A G h n)) ∧
      hasShortInverse A G h n = true := by
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.1 (Nat.rfind_dom.2 (show ∃ n,
      true ∈ (fun n => Part.some (hasShortInverse A G h n)) n ∧
        ∀ {m}, m < n → (Part.some (hasShortInverse A G h m)).Dom from
    (exists_hasShortInverse hA hφ).imp fun n hn => ⟨by simp [hn], fun _ => trivial⟩))
  exact ⟨n, hn, by simpa using (Nat.mem_rfind.1 hn).1⟩

/-- The bound of the search of a pair, from the bounds of the inverses found. -/
def pairBound (p : (ℕ × List GenWord × List GenWord × List GenWord) × ℕ × ℕ) : ℕ :=
  p.2.1 + p.2.2 + lengthSum (shortLetters p.1.1 p.1.2.1) +
    lengthSum (shortLetters p.1.1 p.1.2.2.1) + lengthSum (shortLetters p.1.1 p.1.2.2.2) + 1

/-- Whether the search finds a target of the classes for the pair. -/
def pairAnswer (S : ℕ × ℕ × ClassState × ClassState → Bool)
    (p : (ℕ × List GenWord × List GenWord × List GenWord) × ℕ × ℕ) : Bool :=
  (classTargets (shortLetters p.1.1 p.1.2.2.2)).any fun T => S (p.1.1, pairBound p,
    ([shortLetters p.1.1 p.1.2.1], shortLetters p.1.1 p.1.2.2.2),
    ([shortLetters p.1.1 p.1.2.2.1], T))

/-- The answer of the search for a pair is computable. -/
theorem computable_pairAnswer {S : ℕ × ℕ × ClassState × ClassState → Bool} (hS : Computable S) :
    Computable (pairAnswer S) := by
  have hfst := Computable.fst (α := ℕ × List GenWord × List GenWord × List GenWord) (β := ℕ × ℕ)
  have hG := Computable.fst.comp hfst
  have h1 := computable_shortLetters hG (Computable.fst.comp (Computable.snd.comp hfst))
  have h2 := computable_shortLetters hG
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hfst)))
  have h3 := computable_shortLetters hG
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hfst)))
  have hb : Computable pairBound := Computable.succ.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (computable_lengthSum.comp h1)) (computable_lengthSum.comp h2))
    (computable_lengthSum.comp h3))
  have hT : Computable fun p : (ℕ × List GenWord × List GenWord × List GenWord) × ℕ × ℕ =>
      classTargets (shortLetters p.1.1 p.1.2.2.2) :=
    computable_listsOfLength (Computable.list_append.comp h3
      (computable_map h3 (primrec_invRev.to_comp.comp Computable.snd).to₂))
      (Computable.list_length.comp h3)
  exact computable_any hT (hS.comp ((hG.comp Computable.fst).pair
    ((hb.comp Computable.fst).pair (((Computable.list_cons.comp (h1.comp Computable.fst)
      (Computable.const [])).pair (h3.comp Computable.fst)).pair
      ((Computable.list_cons.comp (h2.comp Computable.fst) (Computable.const [])).pair
        Computable.snd))))).to₂

/-- **The decider of two automorphisms with a family of classes, from the geometry.**  It halts on
the words of two automorphisms and of classes forming an invariant multicurve of the first, and
answers whether an automorphism carries the outer class of the one to the other and the family to
itself, up to order and direction. -/
theorem exists_partrec_conjugate_pair {Φ β : ℕ → ℕ → ℕ} (hΦ : Computable₂ Φ) (hβ : Computable₂ β)
    (hconnect : ConnectBound Φ) (hbound : ConjugatorBound β) :
    ∃ P : ℕ × List GenWord × List GenWord × List GenWord →. Bool, Partrec P ∧
      ∀ G, 2 ≤ G → ∀ (φ ψ : MulAut (SurfaceGroup G)) (h h' c : List GenWord)
        (C : Fin c.length → SurfaceGroup G),
        (∀ j : Fin c.length, C j = surfaceVal G (c.getD j [])) → IsInvariantMulticurve ![φ] C →
        Represents h φ.toMonoidHom → Represents h' ψ.toMonoidHom →
        ∃ b, b ∈ P (G, h, h', c) ∧ (b = true ↔ ∃ θ : MulAut (SurfaceGroup G),
          SameOuter (θ * φ * θ⁻¹) ψ ∧
          ∀ j, ∃ j' z, θ (C j) = z * C j' * z⁻¹ ∨ θ (C j) = z * (C j')⁻¹ * z⁻¹) := by
  obtain ⟨A, hA, hAspec⟩ := exists_computable_isOne
  obtain ⟨S, hS, hSspec⟩ := exists_computable_conjugate hΦ hβ hconnect hbound
  refine ⟨fun q => (Nat.rfind fun n => Part.some
      (hasShortInverse A q.1 (shortLetters q.1 q.2.1) n)).bind fun n =>
    (Nat.rfind fun m => Part.some (hasShortInverse A q.1 (shortLetters q.1 q.2.2.1) m)).map
      fun m => pairAnswer S (q, n, m), ?_, ?_⟩
  · have hinv : ∀ {α : Type} [Primcodable α] {g : α → ℕ} {l : α → List GenWord}, Computable g →
        Computable l →
        Computable₂ fun a n => hasShortInverse A (g a) (shortLetters (g a) (l a)) n :=
      fun hg hl => computable_hasShortInverse hA hg (computable_shortLetters hg hl)
    have hans := computable_pairAnswer hS
    refine (Partrec.rfind (hinv Computable.fst
      (Computable.fst.comp Computable.snd)).partrec₂).bind (Partrec.map (Partrec.rfind
      ((hinv Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd))).comp
        (Computable.fst.comp Computable.fst) Computable.snd).to₂.partrec₂)
      (hans.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂).to₂
  intro G hG φ ψ h h' c C hC hinv hh hh'
  have hrep : ∀ {l : List GenWord} {η : MulAut (SurfaceGroup G)},
      Represents l η.toMonoidHom → Represents (shortLetters G l) η.toMonoidHom :=
    fun hl x => (hl x).trans (surfaceVal_getD_shortLetters _ _).symm
  obtain ⟨n, hn, hn'⟩ := exists_mem_rfind_hasShortInverse hAspec (hrep hh)
  obtain ⟨m, hm, hm'⟩ := exists_mem_rfind_hasShortInverse hAspec (hrep hh')
  refine ⟨pairAnswer S ((G, h, h', c), n, m),
    Part.mem_bind_iff.2 ⟨n, hn, (Part.mem_map_iff _).2 ⟨m, hm, rfl⟩⟩, ?_⟩
  set cs := shortLetters G c
  have hlen : cs.length = c.length := List.length_map _
  have hval : ∀ j : Fin c.length, surfaceVal G (cs.getD j []) = C j := fun j =>
    (surfaceVal_getD_shortLetters _ _).trans (hC j).symm
  set N := pairBound ((G, h, h', c), n, m) with hN
  have hNb : n + m + lengthSum (shortLetters G h) + lengthSum (shortLetters G h') + lengthSum cs
      + 1 = N := rfl
  have hs : IsStateOf N ([shortLetters G h], cs) ![φ] C :=
    ⟨rfl, hlen, Fin.forall_fin_one.2 ⟨hrep hh, isSmallAut_of_hasShortInverse hAspec (hrep hh) hn'
      (by omega) (by omega)⟩, fun j => ⟨hval j, hval j ▸
        (hasLengthLE_getD cs j).mono (by omega)⟩⟩
  have hls : HasShortLetters G (([shortLetters G h], cs) : ClassState) :=
    ⟨fun F hF w hw p hp => lt_of_mem_shortLetters
      ((List.mem_singleton.1 hF : F = shortLetters G h) ▸ hw) hp,
      fun w hw p hp => lt_of_mem_shortLetters hw hp⟩
  have htarget : ∀ T ∈ classTargets cs, ∀ j : Fin c.length, ∃ j' : Fin c.length,
      surfaceVal G (T.getD j []) = C j' ∨ surfaceVal G (T.getD j []) = (C j')⁻¹ := fun T hT j => by
    obtain ⟨i, hi, he⟩ :=
      exists_index_of_mem_classTargets hT (hlen.symm ▸ j.2 : (j : ℕ) < cs.length)
    exact ⟨⟨i, hlen ▸ hi⟩, by rw [← hval ⟨i, hlen ▸ hi⟩]; exact he⟩
  have ht : ∀ T ∈ classTargets cs, IsStateOf N ([shortLetters G h'], T) ![ψ]
      fun j : Fin c.length => surfaceVal G (T.getD j []) := by
    intro T hT
    refine ⟨rfl, (mem_listsOfLength.1 hT).1.trans hlen, Fin.forall_fin_one.2 ⟨hrep hh',
      isSmallAut_of_hasShortInverse hAspec (hrep hh') hm' (by omega) (by omega)⟩,
      fun j => ⟨rfl, ?_⟩⟩
    show HasLengthLE (surfaceVal G (T.getD (j : ℕ) [])) N
    obtain ⟨i, he | he⟩ := htarget T hT j
    · rw [he, ← hval]
      exact (hasLengthLE_getD cs i).mono (by omega)
    · rw [he, ← hval]
      exact ((hasLengthLE_getD cs i).mono (by omega)).inv
  have hiff := fun T hT => hSspec G hG N 1 c.length ![φ] ![ψ] C
    (fun j => surfaceVal G (T.getD (j : ℕ) [])) _ ([shortLetters G h'], T) (by omega) hinv hs
    (ht T hT) hls
  simp only [pairAnswer, List.any_eq_true]
  constructor
  · rintro ⟨T, hT, hb⟩
    obtain ⟨θ, hθ, hθC⟩ := (hiff T hT).1 hb
    refine ⟨θ, hθ 0, fun j => ?_⟩
    obtain ⟨z, hz⟩ := isConj_iff.1 (hθC j)
    simp only at hz
    obtain ⟨i, he | he⟩ := htarget T hT j <;> refine ⟨i, z⁻¹, ?_⟩
    · exact .inl (by rw [← he, ← hz]; group)
    · exact .inr (by rw [← he, ← hz]; group)
  · rintro ⟨θ, hθ, hθC⟩
    choose i z hz using hθC
    have hsign : ∀ j, ∃ w ∈ cs ++ cs.map invRev, IsConj (θ (C j)) (surfaceVal G w) := fun j =>
      exists_isConj_of_index (hlen.symm ▸ (i j).2 : (i j : ℕ) < cs.length) (z j)
        (by rw [hval]; exact hz j)
    choose w hw hwc using hsign
    have hT : List.ofFn w ∈ classTargets cs := mem_listsOfLength.2
      ⟨List.length_ofFn.trans hlen.symm, List.forall_mem_ofFn_iff.2 hw⟩
    refine ⟨_, hT, (hiff _ hT).2 ⟨θ, Fin.forall_fin_one.2 hθ, fun j => ?_⟩⟩
    show IsConj (θ (C j)) (surfaceVal G ((List.ofFn w).getD (j : ℕ) []))
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn]
    exact hwc j

end NormalSurfaces.Conjugacy
