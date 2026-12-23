/-
The search answers whether tuples of outer classes with marked classes are conjugate.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Outer
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Search

/-!
# Correctness of the search

An edge of the search is an automorphism, so whatever the search reaches is conjugate.  Conversely
a chain of short steps through short conjugates, as the connectivity theorem provides, is found,
once the conjugators of the tests are bounded.

## Main definitions

* `NormalSurfaces.Conjugacy.IsStateOf`: the words of a tuple of automorphisms and of elements.
* `NormalSurfaces.Conjugacy.IsConjugateBy`: an automorphism carries the one tuple of outer classes
  and conjugacy classes to the other.
* `NormalSurfaces.Conjugacy.ConnectBound`, `ConjugatorBound`: what the geometry has to prove.

## Main results

* `NormalSurfaces.Conjugacy.exists_computable_conjugate`: the decider, from the word problem, the
  chains and the bounds on conjugators.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {A : ℕ → GenWord → Bool}

/-- The computed test decides the word problem of every genus. -/
def IsWordTest (A : ℕ → GenWord → Bool) : Prop :=
  ∀ G (w : List ((Fin G × Fin 2) × Bool)),
    A G (genWord w) = true ↔
      PresentedGroup.mk {Canon.SurfaceWord.orientableWord G} (FreeGroup.mk w) = 1

/-- The words are those of the automorphisms `φ` and of the elements `C`, all of length at most
`N`. -/
def IsStateOf {r k : ℕ} (N : ℕ) (s : ClassState) (φ : Fin r → MulAut (SurfaceGroup G))
    (C : Fin k → SurfaceGroup G) : Prop :=
  s.1.length = r ∧ s.2.length = k ∧
    (∀ i : Fin r, Represents (s.1.getD i []) (φ i).toMonoidHom ∧ IsSmallAut N (φ i)) ∧
    ∀ j : Fin k, surfaceVal G (s.2.getD j []) = C j ∧ HasLengthLE (C j) N

/-- The automorphism `θ` carries the outer classes of `φ` to those of `ψ` and the conjugacy
classes of `C` to those of `D`. -/
def IsConjugateBy {r k : ℕ} (θ : MulAut (SurfaceGroup G)) (φ ψ : Fin r → MulAut (SurfaceGroup G))
    (C D : Fin k → SurfaceGroup G) : Prop :=
  (∀ i, SameOuter (θ * φ i * θ⁻¹) (ψ i)) ∧ ∀ j, IsConj (θ (C j)) (D j)

/-- A chain of short steps through short conjugates joins the identity to the outer class of
`θ`. -/
def HasShortChain {r k : ℕ} (L : ℕ) (θ : MulAut (SurfaceGroup G))
    (φ : Fin r → MulAut (SurfaceGroup G)) (C : Fin k → SurfaceGroup G) : Prop :=
  ∃ n, ∃ η : Fin (n + 1) → MulAut (SurfaceGroup G), η 0 = 1 ∧ SameOuter (η (Fin.last n)) θ ∧
    (∀ m : Fin n, IsSmallOuter L (η m.succ * (η m.castSucc)⁻¹)) ∧
    ∀ m, (∀ i, IsSmallOuter L (η m * φ i * (η m)⁻¹)) ∧ ∀ j, IsSmallClass L (η m (C j))

/-- `Φ` bounds the chains of the connectivity theorem, for tuples no longer than the bound. -/
def ConnectBound (Φ : ℕ → ℕ → ℕ) : Prop :=
  ∀ G, 2 ≤ G → ∀ N r k (φ : Fin r → MulAut (SurfaceGroup G)) (C : Fin k → SurfaceGroup G) θ,
    r ≤ N → IsInvariantMulticurve φ C → (∀ i, IsSmallOuter N (φ i)) → (∀ j, IsSmallClass N (C j)) →
    (∀ i, IsSmallOuter N (θ * φ i * θ⁻¹)) → (∀ j, IsSmallClass N (θ (C j))) →
    HasShortChain (Φ G N) θ φ C

/-- `β` bounds conjugators: those which move all generators boundedly, and some conjugator of two
conjugate short elements. -/
def ConjugatorBound (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ G, 2 ≤ G → ∀ M,
    (∀ z : SurfaceGroup G, (∀ x, HasLengthLE (z * PresentedGroup.of x * z⁻¹) M) →
      HasLengthLE z (β G M)) ∧
    ∀ c d : SurfaceGroup G, HasLengthLE c M → HasLengthLE d M → IsConj c d →
      ∃ z, HasLengthLE z (β G M) ∧ z * c * z⁻¹ = d

/-! ### The tests -/

/-- The test of values decides equality of values. -/
theorem sameVal_iff (hA : IsWordTest A) (u v : GenWord) :
    sameVal A G u v = true ↔ surfaceVal G u = surfaceVal G v := by
  obtain ⟨w, hw⟩ := exists_genWord_eq (G := G)
    (u := (u ++ invRev v).filter fun p => decide (p.1 < 2 * G))
    fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
  rw [sameVal, ← hw, hA, ← surfaceVal_genWord, hw, surfaceVal_filter, surfaceVal_append,
    surfaceVal_invRev, mul_inv_eq_one]

/-- Images respect the relator exactly when they give an endomorphism. -/
theorem respects_iff (hA : IsWordTest A) {h : List GenWord} :
    respects A G h = true ↔ ∃ F : SurfaceGroup G →* SurfaceGroup G, Represents h F := by
  rw [respects, sameVal_iff hA, surfaceVal_nil]
  refine ⟨exists_represents, fun ⟨F, hF⟩ => ?_⟩
  rw [surfaceVal_substWord hF]
  · have : wordVal [surfaceRelator G] (surfaceRelator G) = 1 :=
      PresentedGroup.one_of_mem (List.mem_map.2 ⟨_, List.mem_singleton_self _, rfl⟩)
    rw [surfaceVal, this, map_one, map_one]
  · intro p hp
    simp only [surfaceRelator, List.mem_flatMap, List.mem_range] at hp
    obtain ⟨i, hi, hp⟩ := hp
    fin_cases hp <;> simp <;> omega

/-- The test of conjugation finds a bounded conjugator exactly when there is one. -/
theorem conjugateBy_iff (hA : IsWordTest A) {B : ℕ} {us vs : List GenWord}
    (hlen : us.length = vs.length) :
    conjugateBy A G B us vs = true ↔ ∃ z, HasLengthLE z B ∧
      ∀ k < us.length, z * surfaceVal G (us.getD k []) * z⁻¹ = surfaceVal G (vs.getD k []) := by
  simp only [conjugateBy, hlen, decide_true, Bool.true_and, List.any_eq_true, List.all_eq_true,
    List.mem_range, sameVal_iff hA, surfaceVal_append, surfaceVal_invRev, hasLengthLE_iff]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨_, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ⟨w, hw, h⟩⟩

/-- Listed short images are words in the generators. -/
theorem lt_of_mem_getD_imageLists {L k : ℕ} {h : List GenWord} (hh : h ∈ imageLists G L)
    {p : ℕ × Bool} (hp : p ∈ h.getD k []) : p.1 < 2 * G := by
  obtain ⟨hlen, hmem⟩ := mem_listsOfLength.1 hh
  rcases lt_or_ge k h.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk] at hp
    exact mem_alphabet.1 ((mem_wordsUpTo.1 (hmem _ (List.getElem_mem hk))).2 p hp)
  · rw [List.getD_eq_default _ _ hk] at hp
    exact absurd hp List.not_mem_nil

/-- Substituting after substituting is composition. -/
theorem surfaceVal_substWord_getD {h h' : List GenWord} {F F' : SurfaceGroup G →* SurfaceGroup G}
    (hF : Represents h F) (hF' : Represents h' F') (x : Fin G × Fin 2)
    (hlt : ∀ p ∈ h'.getD (letterIndex x) [], p.1 < 2 * G) :
    surfaceVal G (substWord h (h'.getD (letterIndex x) [])) = F (F' (PresentedGroup.of x)) := by
  rw [surfaceVal_substWord hF _ hlt, ← hF' x]

/-- A pair that passes the test is an automorphism and its inverse. -/
theorem exists_aut_of_mem_shortAuts (hA : IsWordTest A) {L : ℕ} {h : List GenWord}
    (hh : h ∈ shortAuts A G L) :
    h ∈ imageLists G L ∧ ∃ η : MulAut (SurfaceGroup G), Represents h η.toMonoidHom := by
  obtain ⟨hmem, hh'⟩ := List.mem_filter.1 hh
  obtain ⟨h', hmem', hp⟩ := List.any_eq_true.1 hh'
  simp only [isInversePair, Bool.and_eq_true, respects_iff hA, undoes, List.all_eq_true,
    List.mem_range, sameVal_iff hA, genLetter] at hp
  obtain ⟨⟨⟨⟨F, hF⟩, F', hF'⟩, h1⟩, h2⟩ := hp
  refine ⟨hmem, MonoidHom.toMulEquiv F F' ?_ ?_, hF⟩
  · refine PresentedGroup.ext fun x => ?_
    rw [MonoidHom.comp_apply, ← surfaceVal_substWord_getD hF' hF x
      fun p => lt_of_mem_getD_imageLists hmem, h2 _ (letterIndex_lt x), surfaceVal_single,
      MonoidHom.id_apply]
  · refine PresentedGroup.ext fun x => ?_
    rw [MonoidHom.comp_apply, ← surfaceVal_substWord_getD hF hF' x
      fun p => lt_of_mem_getD_imageLists hmem', h1 _ (letterIndex_lt x), surfaceVal_single,
      MonoidHom.id_apply]

/-- Small automorphisms are among the listed ones. -/
theorem exists_mem_shortAuts (hA : IsWordTest A) {L : ℕ} {η : MulAut (SurfaceGroup G)}
    (hη : IsSmallAut L η) : ∃ h ∈ shortAuts A G L, Represents h η.toMonoidHom := by
  obtain ⟨h, hh, hF⟩ := exists_represents_of_forall_hasLengthLE η.toMonoidHom fun x => (hη x).1
  obtain ⟨h', hh', hF'⟩ :=
    exists_represents_of_forall_hasLengthLE η.symm.toMonoidHom fun x => (hη x).2
  refine ⟨h, List.mem_filter.2 ⟨hh, List.any_eq_true.2 ⟨h', hh', ?_⟩⟩, hF⟩
  simp only [isInversePair, Bool.and_eq_true, respects_iff hA, undoes, List.all_eq_true,
    List.mem_range, sameVal_iff hA, genLetter]
  refine ⟨⟨⟨⟨_, hF⟩, _, hF'⟩, fun k hk => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_letterIndex_eq hk
    rw [surfaceVal_substWord_getD hF hF' x fun p => lt_of_mem_getD_imageLists hh',
      surfaceVal_single]
    simp
  · obtain ⟨x, rfl⟩ := exists_letterIndex_eq hk
    rw [surfaceVal_substWord_getD hF' hF x fun p => lt_of_mem_getD_imageLists hh,
      surfaceVal_single]
    simp

/-- The words of the state are in the generators. -/
def HasShortLetters (G : ℕ) (s : ClassState) : Prop :=
  (∀ F ∈ s.1, ∀ w ∈ F, ∀ p ∈ w, p.1 < 2 * G) ∧ ∀ w ∈ s.2, ∀ p ∈ w, p.1 < 2 * G

/-- The letters of a member of a list of words. -/
theorem lt_of_mem_getD {l : List GenWord} (h : ∀ w ∈ l, ∀ p ∈ w, p.1 < 2 * G) {k : ℕ}
    {p : ℕ × Bool} (hp : p ∈ l.getD k []) : p.1 < 2 * G := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk] at hp
    exact h _ (List.getElem_mem hk) p hp
  · rw [List.getD_eq_default _ _ hk] at hp
    exact absurd hp List.not_mem_nil

/-- The letters of an image of a member of a list of tuples. -/
theorem lt_of_mem_getD_getD {l : List (List GenWord)} (h : ∀ F ∈ l, ∀ w ∈ F, ∀ p ∈ w, p.1 < 2 * G)
    {i k : ℕ} {p : ℕ × Bool} (hp : p ∈ (l.getD i []).getD k []) : p.1 < 2 * G := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi] at hp
    exact lt_of_mem_getD (h _ (List.getElem_mem hi)) hp
  · rw [List.getD_eq_default _ _ hi, List.getD_nil] at hp
    exact absurd hp List.not_mem_nil

/-! ### Soundness -/

/-- An automorphism carries the endomorphisms of the one state to those of the other up to inner
ones and the classes of its words to those of the other. -/
def Transports (G : ℕ) (θ : MulAut (SurfaceGroup G)) (s t : ClassState) : Prop :=
  s.1.length = t.1.length ∧ s.2.length = t.2.length ∧
    (∀ i < s.1.length, ∃ (F F' : SurfaceGroup G →* SurfaceGroup G) (z : SurfaceGroup G),
      Represents (s.1.getD i []) F ∧ Represents (t.1.getD i []) F' ∧
        ∀ x, F' (θ x) = z * θ (F x) * z⁻¹) ∧
    ∀ j < s.2.length,
      IsConj (θ (surfaceVal G (s.2.getD j []))) (surfaceVal G (t.2.getD j []))

/-- Transports compose. -/
theorem Transports.trans {θ θ' : MulAut (SurfaceGroup G)} {s t u : ClassState}
    (h : Transports G θ s t) (h' : Transports G θ' t u) : Transports G (θ' * θ) s u := by
  obtain ⟨h₁, h₂, hF, hC⟩ := h
  obtain ⟨h₁', h₂', hF', hC'⟩ := h'
  refine ⟨h₁.trans h₁', h₂.trans h₂', fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨F, F₁, z, hs, ht, heq⟩ := hF i hi
    obtain ⟨F₁', F₂, z', ht', hu, heq'⟩ := hF' i (h₁ ▸ hi)
    obtain rfl := ht.unique ht'
    refine ⟨F, F₂, z' * θ' z, hs, hu, fun x => ?_⟩
    simp only [MulAut.mul_apply, heq', heq, map_mul, map_inv]
    group
  · exact (MonoidHom.map_isConj θ'.toMonoidHom (hC j hj)).trans (hC' j (h₂ ▸ hj))

/-- An edge is an automorphism carrying the one state to the other. -/
theorem exists_transports_of_stateEdge (hA : IsWordTest A) {L B : ℕ} {s t : ClassState}
    (hs : HasShortLetters G s) (he : stateEdge A G L B s t = true) :
    ∃ θ, Transports G θ s t := by
  obtain ⟨h, hmem, hc⟩ := List.any_eq_true.1 he
  obtain ⟨himg, η, hη⟩ := exists_aut_of_mem_shortAuts hA hmem
  simp only [carriesState, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, carriesEnd, respects_iff hA] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, hends⟩, hclasses⟩ := hc
  refine ⟨η, h₁, h₂, fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨⟨⟨F, hF⟩, F', hF'⟩, hconj⟩ := hends i hi
    obtain ⟨z, -, hz⟩ := (conjugateBy_iff hA (by simp)).1 hconj
    refine ⟨F, F', z, hF, hF', DFunLike.congr_fun (PresentedGroup.ext fun x => ?_ :
      F'.comp η.toMonoidHom = ((MulAut.conj z).toMonoidHom.comp η.toMonoidHom).comp F)⟩
    have hx := hz (letterIndex x) (by simpa using letterIndex_lt x)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (letterIndex_lt x), Option.map_some, Option.getD_some] at hx
    simp only [← List.getD_eq_getElem?_getD] at hx
    rw [surfaceVal_substWord_getD hη hF x fun p hp => lt_of_mem_getD_getD hs.1 hp,
      surfaceVal_substWord_getD hF' hη x fun p hp => lt_of_mem_getD_imageLists himg hp] at hx
    simpa using hx.symm
  · obtain ⟨z, -, hz⟩ := (conjugateBy_iff hA (by simp)).1 (hclasses j hj)
    refine isConj_iff.2 ⟨z, ?_⟩
    have := hz 0 (by simp)
    simp only [List.getD_cons_zero] at this
    rwa [surfaceVal_substWord hη _ fun p hp => lt_of_mem_getD hs.2 hp] at this

/-- Short states are words in the generators, if the start is. -/
theorem hasShortLetters_of_mem {L : ℕ} {s u : ClassState} (hs : HasShortLetters G s)
    (hu : u ∈ shortStates G L s) : HasShortLetters G u := by
  rcases List.mem_cons.1 hu with rfl | hu
  · exact hs
  obtain ⟨F, hF, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hu
  refine ⟨fun H hH w hw p hp => ?_, fun w hw p hp => ?_⟩
  · have h1 := (mem_listsOfLength.1 ((mem_listsOfLength.1 hF).2 H hH)).2 w hw
    exact mem_alphabet.1 ((mem_wordsUpTo.1 h1).2 p hp)
  · exact mem_alphabet.1 ((mem_wordsUpTo.1 ((mem_listsOfLength.1 hC).2 w hw)).2 p hp)

/-- **Soundness of the search.** -/
theorem exists_isConjugateBy_of_searchConjugate (hA : IsWordTest A) {r k L B N : ℕ}
    {s t : ClassState} {φ ψ : Fin r → MulAut (SurfaceGroup G)} {C D : Fin k → SurfaceGroup G}
    (hs : IsStateOf N s φ C) (ht : IsStateOf N t ψ D) (hls : HasShortLetters G s)
    (h : searchConjugate A G L B s t = true) : ∃ θ, IsConjugateBy θ φ ψ C D := by
  obtain ⟨u, hu, hut⟩ := List.any_eq_true.1 h
  have hreach := (mem_reached_iff (List.mem_cons_self (a := s) (l := _))).1 hu
  obtain ⟨huV, hθ₁⟩ : u ∈ shortStates G L s ∧
      (u = s ∨ ∃ θ, Transports G θ s u) := by
    clear hu hut
    induction hreach with
    | refl => exact ⟨List.mem_cons_self, .inl rfl⟩
    | @tail v w hsv hvw ih =>
      obtain ⟨θ', hθ'⟩ := exists_transports_of_stateEdge hA
        (hasShortLetters_of_mem hls ih.1) hvw.2
      refine ⟨hvw.1, .inr ?_⟩
      rcases ih.2 with rfl | ⟨θ, hθ⟩
      · exact ⟨θ', hθ'⟩
      · exact ⟨θ' * θ, hθ.trans hθ'⟩
  obtain ⟨θ₂, hθ₂⟩ := exists_transports_of_stateEdge hA (hasShortLetters_of_mem hls huV) hut
  obtain ⟨θ, hθ⟩ : ∃ θ, Transports G θ s t := by
    rcases hθ₁ with rfl | ⟨θ₁, hθ₁⟩
    · exact ⟨θ₂, hθ₂⟩
    · exact ⟨θ₂ * θ₁, hθ₁.trans hθ₂⟩
  obtain ⟨hr, hk, hφ, hC⟩ := hs
  obtain ⟨-, -, hψ, hD⟩ := ht
  refine ⟨θ, fun i => ?_, fun j => ?_⟩
  · obtain ⟨F, F', z, hF, hF', heq⟩ := hθ.2.2.1 i (hr ▸ i.isLt)
    obtain rfl := hF.unique (hφ i).1
    obtain rfl := hF'.unique (hψ i).1
    refine ⟨z, MulEquiv.ext fun x => ?_⟩
    have := heq (θ⁻¹ x)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.apply_inv_self] at this
    simp [this]
  · have := hθ.2.2.2 j (hk ▸ j.isLt)
    rwa [(hC j).1, (hD j).1] at this

/-! ### Completeness -/

/-- A short automorphism carrying one short state to another, up to inner automorphisms, is an
edge. -/
theorem stateEdge_of_sameOuter (hA : IsWordTest A) {r k L B M N : ℕ} {s t : ClassState}
    {φ ψ : Fin r → MulAut (SurfaceGroup G)} {C D : Fin k → SurfaceGroup G}
    {η : MulAut (SurfaceGroup G)} (hη : IsSmallAut L η) (hs : IsStateOf M s φ C)
    (ht : IsStateOf N t ψ D) (hls : HasShortLetters G s)
    (hφ : ∀ i, SameOuter (η * φ i) (ψ i * η)) (hC : ∀ j, IsConj (η (C j)) (D j))
    (houter : ∀ z : SurfaceGroup G,
      (∀ x, HasLengthLE (z * PresentedGroup.of x * z⁻¹) (L * M * (N * L))) → HasLengthLE z B)
    (hclass : ∀ c d : SurfaceGroup G, HasLengthLE c (max (M * L) N) →
      HasLengthLE d (max (M * L) N) → IsConj c d → ∃ z, HasLengthLE z B ∧ z * c * z⁻¹ = d) :
    stateEdge A G L B s t = true := by
  obtain ⟨h, hh, hF⟩ := exists_mem_shortAuts hA hη
  have himg := (exists_aut_of_mem_shortAuts hA hh).1
  obtain ⟨hr, hk, hφs, hCs⟩ := hs
  obtain ⟨hr', hk', hψt, hDt⟩ := ht
  refine List.any_eq_true.2 ⟨h, hh, ?_⟩
  simp only [carriesState, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, carriesEnd, respects_iff hA]
  refine ⟨⟨⟨hr.trans hr'.symm, hk.trans hk'.symm⟩, fun i hi => ?_⟩, fun j hj => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin r, (i' : ℕ) = i := ⟨⟨i, hr ▸ hi⟩, rfl⟩
    refine ⟨⟨⟨_, (hφs i).1⟩, _, (hψt i).1⟩, (conjugateBy_iff hA (by simp)).2 ?_⟩
    obtain ⟨z, hz⟩ := hφ i
    refine ⟨z, houter z fun x =>
      (hη.mul (hφs i).2).conjugator ((hψt i).2.mul hη) hz x, fun m hm => ?_⟩
    obtain ⟨x, rfl⟩ := exists_letterIndex_eq (G := G) (k := m) (by simpa using hm)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (letterIndex_lt x), Option.map_some, Option.getD_some]
    simp only [← List.getD_eq_getElem?_getD]
    rw [surfaceVal_substWord_getD hF (hφs i).1 x fun p hp => lt_of_mem_getD_getD hls.1 hp,
      surfaceVal_substWord_getD (hψt i).1 hF x fun p hp => lt_of_mem_getD_imageLists himg hp]
    have := DFunLike.congr_fun hz (PresentedGroup.of x)
    simpa using this.symm
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin k, (j' : ℕ) = j := ⟨⟨j, hk ▸ hj⟩, rfl⟩
    obtain ⟨z, hzB, hz⟩ := hclass _ _ ((hη.apply (hCs j).2).mono (le_max_left _ _))
      ((hDt j).2.mono (le_max_right _ _)) (hC j)
    refine (conjugateBy_iff hA (by simp)).2 ⟨z, hzB, fun m hm => ?_⟩
    obtain rfl : m = 0 := by simpa using hm
    simp only [List.getD_cons_zero]
    rw [surfaceVal_substWord hF _ fun p hp => lt_of_mem_getD hls.2 hp, (hCs j).1, (hDt j).1]
    exact hz

/-- Small automorphisms and short elements have short states. -/
theorem exists_mem_shortStates {r k L : ℕ} {s : ClassState}
    (φ : Fin r → MulAut (SurfaceGroup G)) (C : Fin k → SurfaceGroup G)
    (hr : s.1.length = r) (hk : s.2.length = k) (hφ : ∀ i, IsSmallAut L (φ i))
    (hC : ∀ j, HasLengthLE (C j) L) :
    ∃ u ∈ shortStates G L s, IsStateOf L u φ C := by
  choose F hF hFrep using fun i =>
    exists_represents_of_forall_hasLengthLE (φ i).toMonoidHom fun x => (hφ i x).1
  choose w hw hwval using fun j => hasLengthLE_iff.1 (hC j)
  refine ⟨(List.ofFn F, List.ofFn w), List.mem_cons.2 (.inr ?_),
    by simp, by simp, fun i => ⟨?_, hφ i⟩, fun j => ⟨?_, hC j⟩⟩
  · refine List.mem_flatMap.2 ⟨List.ofFn F, mem_listsOfLength.2 ⟨by simp [hr], ?_⟩,
      List.mem_map.2 ⟨List.ofFn w, mem_listsOfLength.2 ⟨by simp [hk], ?_⟩, rfl⟩⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hF i
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact hw j
  · simpa [List.getD_eq_getElem?_getD] using hFrep i
  · simpa [List.getD_eq_getElem?_getD] using hwval j

/-- The conjugators of the tests are bounded by `B` for states of length `L`. -/
def BoundsTests (G L B : ℕ) : Prop :=
  (∀ z : SurfaceGroup G, (∀ x, HasLengthLE (z * PresentedGroup.of x * z⁻¹) (L * L * (L * L))) →
    HasLengthLE z B) ∧
  ∀ c d : SurfaceGroup G, HasLengthLE c (max (L * L) L) → HasLengthLE d (max (L * L) L) →
    IsConj c d → ∃ z, HasLengthLE z B ∧ z * c * z⁻¹ = d

/-- **Completeness of the search.** -/
theorem searchConjugate_of_hasShortChain (hA : IsWordTest A) {r k L B N : ℕ} (hL : 1 ≤ L)
    (hNL : N ≤ L) (hB : BoundsTests G L B) {s t : ClassState}
    {φ ψ : Fin r → MulAut (SurfaceGroup G)} {C D : Fin k → SurfaceGroup G}
    (hs : IsStateOf N s φ C) (ht : IsStateOf N t ψ D) (hls : HasShortLetters G s)
    {θ : MulAut (SurfaceGroup G)}
    (hθ : IsConjugateBy θ φ ψ C D) (hchain : HasShortChain L θ φ C) :
    searchConjugate A G L B s t = true := by
  obtain ⟨n, η, h0, hlast, hstep, hsmall⟩ := hchain
  have hsL : IsStateOf L s φ C := ⟨hs.1, hs.2.1, fun i => ⟨(hs.2.2.1 i).1,
    (hs.2.2.1 i).2.mono hNL⟩, fun j => ⟨(hs.2.2.2 j).1, (hs.2.2.2 j).2.mono hNL⟩⟩
  -- a short state at each time of the chain
  have hstate : ∀ m, ∃ u ∈ shortStates G L s, ∃ ρ c, IsStateOf (r := r) (k := k) L u ρ c ∧
      (m = 0 → u = s) ∧ (∀ i, SameOuter (η m * φ i * (η m)⁻¹) (ρ i)) ∧
      ∀ j, IsConj (η m (C j)) (c j) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      exact ⟨s, List.mem_cons_self, φ, C, hsL, fun _ => rfl,
        fun i => by simpa [h0] using SameOuter.refl (φ i), fun j => by rw [h0]; exact IsConj.refl _⟩
    choose a ha using fun i => (hsmall m).1 i
    choose b hb using fun j => (hsmall m).2 j
    obtain ⟨u, hu, hu'⟩ := exists_mem_shortStates _ _ hs.1 hs.2.1 ha hb
    exact ⟨u, hu, _, _, hu', fun h => absurd h hm, fun i => sameOuter_conj_mul _ _,
      fun j => isConj_iff.2 ⟨b j, rfl⟩⟩
  choose u hu ρ c hstateOf hu0 hρ hc using hstate
  have hletters : ∀ m, HasShortLetters G (u m) := fun m => hasShortLetters_of_mem hls (hu m)
  have hreach : ∀ m, u m ∈ reached (shortStates G L s) (stateEdge A G L B) s := by
    intro m
    refine (mem_reached_iff (s := s) List.mem_cons_self).2 ?_
    induction m using Fin.induction with
    | zero => rw [hu0 0 rfl]
    | succ m ih =>
      refine ih.tail ⟨hu _, ?_⟩
      obtain ⟨y, hy⟩ := hstep m
      have hstep' : SameOuter (η m.succ * (η m.castSucc)⁻¹)
          (MulAut.conj y * (η m.succ * (η m.castSucc)⁻¹)) := sameOuter_conj_mul _ _
      refine stateEdge_of_sameOuter hA hy (hstateOf _) (hstateOf _) (hletters _)
        (fun i => ?_) (fun j => ?_) hB.1 hB.2
      · have e : η m.succ * (η m.castSucc)⁻¹ * (η m.castSucc * φ i * (η m.castSucc)⁻¹) =
            η m.succ * φ i * (η m.succ)⁻¹ * (η m.succ * (η m.castSucc)⁻¹) := by group
        have h₁ := hstep'.mul (hρ m.castSucc i)
        have h₂ := (hρ m.succ i).mul hstep'
        rw [← e] at h₂
        exact h₁.symm.trans h₂
      · refine (hstep'.isConj_apply _).symm.trans ((MonoidHom.map_isConj
          (η m.succ * (η m.castSucc)⁻¹).toMonoidHom (hc m.castSucc j).symm).trans ?_)
        simpa using hc m.succ j
  refine List.any_eq_true.2 ⟨_, hreach (Fin.last n), ?_⟩
  refine stateEdge_of_sameOuter hA (η := 1) (N := L) (ψ := ψ) (D := D) ?_ (hstateOf _)
    ⟨ht.1, ht.2.1, fun i => ⟨(ht.2.2.1 i).1, (ht.2.2.1 i).2.mono hNL⟩,
      fun j => ⟨(ht.2.2.2 j).1, (ht.2.2.2 j).2.mono hNL⟩⟩ (hletters _) (fun i => ?_)
    (fun j => ?_) hB.1 hB.2
  · exact fun x => ⟨(hasLengthLE_of x).mono hL, (hasLengthLE_of x).mono hL⟩
  · rw [one_mul, mul_one]
    have hinv : SameOuter (η (Fin.last n))⁻¹ θ⁻¹ := by
      obtain ⟨z, hz⟩ := hlast
      refine ⟨(η (Fin.last n))⁻¹ z⁻¹, ?_⟩
      rw [hz, mul_inv_rev, ← mul_conj_eq, map_inv]
    exact (hρ _ i).symm.trans (((hlast.mul (SameOuter.refl (φ i))).mul hinv).trans (hθ.1 i))
  · simpa using (hc _ j).symm.trans ((hlast.isConj_apply _).trans (hθ.2 j))

/-- **The decider of conjugacy, from the geometry.**  With bounds on chains and on conjugators one
computable function answers whether tuples of outer classes, each with conjugacy classes forming
an invariant multicurve, are conjugate. -/
theorem exists_computable_conjugate {Φ β : ℕ → ℕ → ℕ} (hΦ : Computable₂ Φ) (hβ : Computable₂ β)
    (hconnect : ConnectBound Φ) (hbound : ConjugatorBound β) :
    ∃ S : ℕ × ℕ × ClassState × ClassState → Bool, Computable S ∧
      ∀ G, 2 ≤ G → ∀ N r k (φ ψ : Fin r → MulAut (SurfaceGroup G))
        (C D : Fin k → SurfaceGroup G) (s t : ClassState),
        r ≤ N → IsInvariantMulticurve φ C → IsStateOf N s φ C → IsStateOf N t ψ D →
        HasShortLetters G s →
        (S (G, N, s, t) = true ↔ ∃ θ, IsConjugateBy θ φ ψ C D) := by
  obtain ⟨A, hA, hAspec⟩ := exists_computable_isOne
  let L : ℕ × ℕ → ℕ := fun q => Φ q.1 q.2 + q.2 + 1
  let B : ℕ × ℕ → ℕ := fun q =>
    β q.1 (L q * L q * (L q * L q)) + β q.1 (max (L q * L q) (L q))
  have hL : Computable L :=
    Computable.succ.comp (Primrec.nat_add.to_comp.comp hΦ Computable.snd)
  have hLL : Computable fun q => L q * L q := Primrec.nat_mul.to_comp.comp hL hL
  have hB : Computable B := Primrec.nat_add.to_comp.comp
    (hβ.comp Computable.fst (Primrec.nat_mul.to_comp.comp hLL hLL))
    (hβ.comp Computable.fst (Primrec.nat_max.to_comp.comp hLL hL))
  refine ⟨fun p => searchConjugate A p.1 (L (p.1, p.2.1)) (B (p.1, p.2.1)) p.2.2.1 p.2.2.2,
    computable_searchConjugate hA Computable.fst
      (hL.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (hB.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    fun G hG N r k φ ψ C D s t hr hC hs ht hls => ⟨fun h =>
      exists_isConjugateBy_of_searchConjugate hAspec hs ht hls h, fun ⟨θ, hθ⟩ => ?_⟩⟩
  have hL₁ : 1 ≤ L (G, N) := Nat.le_add_left 1 _
  have hLN : N ≤ L (G, N) := (Nat.le_add_left N (Φ G N)).trans (Nat.le_add_right _ 1)
  have hLΦ : Φ G N ≤ L (G, N) := (Nat.le_add_right _ N).trans (Nat.le_add_right _ 1)
  refine searchConjugate_of_hasShortChain hAspec hL₁ hLN ⟨fun z hz =>
    ((hbound G hG _).1 z hz).mono (Nat.le_add_right _ _), fun c d hc hd h => ?_⟩
    hs ht hls hθ ?_
  · obtain ⟨z, hz, e⟩ := (hbound G hG _).2 c d hc hd h
    exact ⟨z, hz.mono (Nat.le_add_left _ _), e⟩
  obtain ⟨n, η, h0, hlast, hstep, hsmall⟩ := hconnect G hG N r k φ C θ hr hC
    (fun i => ⟨1, by simpa using (hs.2.2.1 i).2⟩) (fun j => ⟨1, by simpa using (hs.2.2.2 j).2⟩)
    (fun i => by
      obtain ⟨z, hz⟩ := hθ.1 i
      exact ⟨z, hz ▸ (ht.2.2.1 i).2⟩)
    fun j => by
      obtain ⟨z, hz⟩ := isConj_iff.1 (hθ.2 j)
      exact ⟨z, hz.symm ▸ (ht.2.2.2 j).2⟩
  exact ⟨n, η, h0, hlast, fun m => (hstep m).imp fun _ h => h.mono hLΦ,
    fun m => ⟨fun i => ((hsmall m).1 i).imp fun _ h => h.mono hLΦ,
      fun j => ((hsmall m).2 j).imp fun _ h => h.mono hLΦ⟩⟩

end NormalSurfaces.Conjugacy
