/-
The flips of two layouts around a pentagon.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.Lemmas.SpineCalculus.PolygonFlips.Sequences

/-!
# The flips around a pentagon

When the lists of triangulations of a 2-cell in two layouts differ by a pentagon, the flips at
the pentagon are known up to the symmetry of a flip: with five points `a b c d e` they lay the
quadrilaterals `abcd`, `abde` in the one layout and `acde`, `abce`, `cdeb` in the other, and the
flips before and after have the same vertices in both.

## Main definitions

* `SpineCalculus.Filling.Layout.IsFlipAs`: a flip of a layout with its vertices up to symmetry.
* `SpineCalculus.Filling.Layout.IsPentagonStep`: two layouts around a pentagon.

## Main results

* `SpineCalculus.Filling.IsLayout.exists_isPentagonStep`: the flips around a pentagon.
-/

noncomputable section

open Hyperbolic.SiteCells SpineCalculus.PolygonFlips
open scoped Classical

namespace SpineCalculus.Filling

variable {ι : Type*}

/-- The flip `i` of a layout on `F` takes the triangles `a b c`, `a c d` to `a b d`, `b c d`. -/
structure Layout.IsFlipAs (L : Layout ι) (F : Finset ι) (i : ℕ) (a b c d : ι) : Prop where
  /-- The flip is one of the layout. -/
  lt : i < L.len F
  /-- The vertices of the flip. -/
  quad : quadSet (L.flip F i) = {a, b, c, d}
  /-- The triangles before the flip. -/
  old : oldPair (L.flip F i) = {{a, b, c}, {a, c, d}}
  /-- The triangles after the flip. -/
  new : newPair (L.flip F i) = {{a, b, d}, {b, c, d}}

/-- The flips of `L` and `L'` on `F` differ from the `j`th one on by the pentagon `a b c d e`,
whose triangles are joined by those of `X` at the start. -/
structure Layout.IsPentagonStep (L L' : Layout ι) (F : Finset ι) (j : ℕ) (a b c d e : ι)
    (X : Finset (Finset ι)) : Prop where
  /-- The five points are different. -/
  nodup : [a, b, c, d, e].Nodup
  /-- The five points are points of the 2-cell. -/
  subset : {a, b, c, d, e} ⊆ F
  /-- The other triangles at the start. -/
  disjoint : Disjoint X
    (fan a b c d e ∪ fan d e a b c ∪ fan b c d e a ∪ fan c d e a b ∪ fan e a b c d)
  /-- The triangulation at the start. -/
  stage_eq : L.stage F j = fan a b c d e ∪ X
  /-- The second layout has one flip more. -/
  len_eq : L'.len F = L.len F + 1
  /-- The first flip of two. -/
  fst : L.IsFlipAs F j a b c d
  /-- The second flip of two. -/
  snd : L.IsFlipAs F (j + 1) a b d e
  /-- The first flip of three. -/
  fst' : L'.IsFlipAs F j a c d e
  /-- The second flip of three. -/
  snd' : L'.IsFlipAs F (j + 1) a b c e
  /-- The third flip of three. -/
  trd' : L'.IsFlipAs F (j + 2) c d e b
  /-- The triangulations up to the start agree. -/
  stage_below : ∀ i ≤ j, L'.stage F i = L.stage F i
  /-- The triangulations from the end on agree. -/
  stage_above : ∀ i, j + 2 ≤ i → i ≤ L.len F → L'.stage F (i + 1) = L.stage F i
  /-- The flips before the pentagon have the same vertices. -/
  quadSet_below : ∀ i < j, quadSet (L'.flip F i) = quadSet (L.flip F i)
  /-- The flips after the pentagon have the same vertices. -/
  quadSet_above : ∀ i, j + 2 ≤ i → i < L.len F →
    quadSet (L'.flip F (i + 1)) = quadSet (L.flip F i)

/-- The triangles that leave around a pentagon, and those that come. -/
theorem fan_sdiff {a b c d e : ι} (hn : [a, b, c, d, e].Nodup) :
    (fan a b c d e \ fan d e a b c = {{a, b, c}, {a, c, d}} ∧
      fan d e a b c \ fan a b c d e = {{a, b, d}, {b, c, d}}) ∧
    (fan d e a b c \ fan b c d e a = {{a, b, d}, {a, d, e}} ∧
      fan b c d e a \ fan d e a b c = {{a, b, e}, {b, d, e}}) ∧
    (fan a b c d e \ fan c d e a b = {{a, c, d}, {a, d, e}} ∧
      fan c d e a b \ fan a b c d e = {{a, c, e}, {c, d, e}}) ∧
    (fan c d e a b \ fan e a b c d = {{a, b, c}, {a, c, e}} ∧
      fan e a b c d \ fan c d e a b = {{a, b, e}, {b, c, e}}) ∧
    (fan e a b c d \ fan b c d e a = {{c, d, e}, {c, e, b}} ∧
      fan b c d e a \ fan e a b c d = {{c, d, b}, {d, e, b}}) := by
  have hf := injective_fivePoints hn
  let f := Finset.image (Finset.image ![a, b, c, d, e])
  have key : ∀ {A A' Q : Finset (Finset (Fin 5))}, A \ A' = Q → f A \ f A' = f Q := fun h => by
    subst h
    exact (Finset.image_sdiff _ _ (Finset.image_injective hf)).symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [f, fan] using key (A := fan 0 1 2 3 4) (A' := fan 3 4 0 1 2)
      (Q := {{0, 1, 2}, {0, 2, 3}}) (by decide)
  · simpa [f, fan] using key (A := fan 3 4 0 1 2) (A' := fan 0 1 2 3 4)
      (Q := {{0, 1, 3}, {1, 2, 3}}) (by decide)
  · simpa [f, fan] using key (A := fan 3 4 0 1 2) (A' := fan 1 2 3 4 0)
      (Q := {{0, 1, 3}, {0, 3, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 1 2 3 4 0) (A' := fan 3 4 0 1 2)
      (Q := {{0, 1, 4}, {1, 3, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 0 1 2 3 4) (A' := fan 2 3 4 0 1)
      (Q := {{0, 2, 3}, {0, 3, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 2 3 4 0 1) (A' := fan 0 1 2 3 4)
      (Q := {{0, 2, 4}, {2, 3, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 2 3 4 0 1) (A' := fan 4 0 1 2 3)
      (Q := {{0, 1, 2}, {0, 2, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 4 0 1 2 3) (A' := fan 2 3 4 0 1)
      (Q := {{0, 1, 4}, {1, 2, 4}}) (by decide)
  · simpa [f, fan] using key (A := fan 4 0 1 2 3) (A' := fan 1 2 3 4 0)
      (Q := {{2, 3, 4}, {2, 4, 1}}) (by decide)
  · simpa [f, fan] using key (A := fan 1 2 3 4 0) (A' := fan 4 0 1 2 3)
      (Q := {{2, 3, 1}, {3, 4, 1}}) (by decide)

variable {S : Sites ι} {L L' : Layout ι} {F : Finset ι}

/-- The triangulation at a place of the list is the stage of that number. -/
theorem Layout.stage_eq_of_getElem? {i : ℕ} {A : Finset (Finset ι)}
    (h : (L.stageList F)[i]? = some A) : i ≤ L.len F ∧ L.stage F i = A := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨by simpa [Layout.stageList] using hi, by simp [Layout.stageList]⟩

/-- The two sets of triangles that a flip exchanges, read off the triangulations. -/
theorem IsLayout.isFlipAs_of_stage (hL : IsLayout S L) (hF : IsTwoCell S F) {i : ℕ}
    (hi : i < L.len F) {a b c d : ι} {P P' Z : Finset (Finset ι)} (hP : L.stage F i = P ∪ Z)
    (hP' : L.stage F (i + 1) = P' ∪ Z) (hd : Disjoint Z P) (hd' : Disjoint Z P')
    (ho : P \ P' = {{a, b, c}, {a, c, d}}) (hn : P' \ P = {{a, b, d}, {b, c, d}}) :
    L.IsFlipAs F i a b c d := by
  have hf := hL.isFlip F hF i hi
  have hout : ∀ t ∈ newPair (L.flip F i), t ∉ L.stage F i := fun t ht =>
    hf.notMem_of_mem_newPair ((hL.isFlipSequence hF).det_ne i hi)
      (hL.isTriangulation F hF i hi.le) ht
  have hnew : L.stage F (i + 1) \ L.stage F i = newPair (L.flip F i) := by
    ext t
    rw [hf.eq_union]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ht, hn⟩ => ht.resolve_left fun h => hn h.1, fun ht => ⟨.inr ht, hout t ht⟩⟩
  have hold : L.stage F i \ L.stage F (i + 1) = oldPair (L.flip F i) := by
    ext t
    rw [hf.eq_union]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ht, hn⟩ => by_contra fun ho => hn (.inl ⟨ht, ho⟩), fun ho =>
      ⟨hf.old_subset ho, fun h => h.elim (fun h => h.2 ho) fun h =>
        hout t h (hf.old_subset ho)⟩⟩
  have e : ∀ {A A' : Finset (Finset ι)}, Disjoint Z A → (A ∪ Z) \ (A' ∪ Z) = A \ A' := by
    intro A A' hA
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have : t ∈ A → t ∉ Z := fun h h' => Finset.disjoint_left.1 hA h' h
    tauto
  rw [hP, hP'] at hold hnew
  rw [e hd, ho] at hold
  rw [e hd', hn] at hnew
  refine ⟨hi, ?_, hold.symm, hnew.symm⟩
  rw [← hf.biUnion_sdiff, hP, hP', e hd, ho]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id, exists_eq_or_imp,
    exists_eq_left]
  tauto

/-- **The flips around a pentagon**: layouts whose lists of triangulations of a 2-cell differ by
the two ways around a pentagon lay two and three flips there and the same ones elsewhere. -/
theorem IsLayout.exists_isPentagonStep (hL : IsLayout S L) (hL' : IsLayout S L')
    (hF : IsTwoCell S F) {A B C D E : Finset (Finset ι)} (hp : IsPentagon A B C D E)
    {l r : List (Finset (Finset ι))} (he : L.stageList F = l ++ A :: B :: C :: r)
    (he' : L'.stageList F = l ++ A :: D :: E :: C :: r) :
    ∃ a b c d e X, L.IsPentagonStep L' F l.length a b c d e X := by
  obtain ⟨a, b, c, d, e, X, hn, hX, rfl, rfl, rfl, rfl, rfl⟩ := hp
  refine ⟨a, b, c, d, e, X, ?_⟩
  obtain ⟨⟨o₁, n₁⟩, ⟨o₂, n₂⟩, ⟨o₃, n₃⟩, ⟨o₄, n₄⟩, o₅, n₅⟩ := fan_sdiff hn
  have hX' := hX
  simp only [Finset.disjoint_union_right] at hX'
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hX'
  have hlen : L.len F + 1 = l.length + (r.length + 3) := by
    simpa [Layout.stageList] using congrArg List.length he
  have hlen' : L'.len F + 1 = l.length + (r.length + 4) := by
    simpa [Layout.stageList] using congrArg List.length he'
  obtain ⟨-, sA⟩ := Layout.stage_eq_of_getElem? (L := L) (F := F) (i := l.length)
    (A := fan a b c d e ∪ X) (by simp [he])
  obtain ⟨-, sB⟩ := Layout.stage_eq_of_getElem? (L := L) (F := F) (i := l.length + 1)
    (A := fan d e a b c ∪ X) (by simp [he])
  obtain ⟨-, sC⟩ := Layout.stage_eq_of_getElem? (L := L) (F := F) (i := l.length + 1 + 1)
    (A := fan b c d e a ∪ X) (by simp [he, add_assoc])
  obtain ⟨-, sA'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := l.length)
    (A := fan a b c d e ∪ X) (by simp [he'])
  obtain ⟨-, sD'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := l.length + 1)
    (A := fan c d e a b ∪ X) (by simp [he'])
  obtain ⟨-, sE'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := l.length + 1 + 1)
    (A := fan e a b c d ∪ X) (by simp [he', add_assoc])
  obtain ⟨-, sC'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := l.length + 1 + 1 + 1)
    (A := fan b c d e a ∪ X) (by simp [he', add_assoc])
  have hbelow : ∀ i ≤ l.length, L'.stage F i = L.stage F i := fun i hi => by
    rcases hi.lt_or_eq with hi' | rfl
    · obtain ⟨-, s⟩ := Layout.stage_eq_of_getElem? (L := L) (F := F) (i := i) (A := l[i])
        (by simp [he, List.getElem?_append_left hi'])
      obtain ⟨-, s'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := i) (A := l[i])
        (by simp [he', List.getElem?_append_left hi'])
      rw [s, s']
    · rw [sA, sA']
  have habove : ∀ i, l.length + 2 ≤ i → i ≤ L.len F → L'.stage F (i + 1) = L.stage F i :=
    fun i h2 hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hn' : n < ((fan b c d e a ∪ X) :: r).length := by simp; omega
      have q : (l ++ [fan a b c d e ∪ X, fan d e a b c ∪ X]).length = l.length + 2 := by simp
      have q' : (l ++ [fan a b c d e ∪ X, fan c d e a b ∪ X, fan e a b c d ∪ X]).length =
          l.length + 3 := by simp
      obtain ⟨-, s⟩ := Layout.stage_eq_of_getElem? (L := L) (F := F) (i := l.length + 2 + n)
        (A := ((fan b c d e a ∪ X) :: r)[n]) (by
          rw [he, show l ++ _ :: _ :: _ :: r = (l ++ [fan a b c d e ∪ X, fan d e a b c ∪ X]) ++
            ((fan b c d e a ∪ X) :: r) by simp, List.getElem?_append_right (by omega), q]
          simp)
      obtain ⟨-, s'⟩ := Layout.stage_eq_of_getElem? (L := L') (F := F) (i := l.length + 3 + n)
        (A := ((fan b c d e a ∪ X) :: r)[n]) (by
          rw [he', show l ++ _ :: _ :: _ :: _ :: r =
            (l ++ [fan a b c d e ∪ X, fan c d e a b ∪ X, fan e a b c d ∪ X]) ++
              ((fan b c d e a ∪ X) :: r) by simp, List.getElem?_append_right (by omega), q']
          simp)
      rw [show l.length + 2 + n + 1 = l.length + 3 + n by omega, s, s']
  refine
    { nodup := hn
      subset := fun x hx => ?_
      disjoint := hX
      stage_eq := sA
      len_eq := by omega
      fst := hL.isFlipAs_of_stage hF (by omega) sA sB hA hB o₁ n₁
      snd := hL.isFlipAs_of_stage hF (by omega) sB sC hB hC o₂ (n₂.trans ?_)
      fst' := hL'.isFlipAs_of_stage hF (by omega) sA' sD' hA hD o₃ n₃
      snd' := hL'.isFlipAs_of_stage hF (by omega) sD' sE' hD hE o₄ n₄
      trd' := hL'.isFlipAs_of_stage hF (by omega) sE' sC' hE hC o₅ (n₅.trans ?_)
      stage_below := hbelow
      stage_above := habove
      quadSet_below := fun i hi => ?_
      quadSet_above := fun i h2 hi => ?_ }
  · have ht := (hL.isTriangulation F hF l.length (by omega)).subset
    rw [sA] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ht {x, b, c} (by simp [fan]) (by simp)
    · exact ht {a, x, c} (by simp [fan]) (by simp)
    · exact ht {a, b, x} (by simp [fan]) (by simp)
    · exact ht {a, c, x} (by simp [fan]) (by simp)
    · exact ht {a, d, x} (by simp [fan]) (by simp)
  · rfl
  · rfl
  · rw [← (hL'.isFlip F hF i (by omega)).biUnion_sdiff,
      ← (hL.isFlip F hF i (by omega)).biUnion_sdiff, hbelow i hi.le, hbelow (i + 1) hi]
  · rw [← (hL'.isFlip F hF (i + 1) (by omega)).biUnion_sdiff,
      ← (hL.isFlip F hF i hi).biUnion_sdiff, habove i h2 hi.le,
      habove (i + 1) (by omega) hi]

end SpineCalculus.Filling

end
