import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic

/-!
# Replacing the first tetrahedra of a table

A block rule replaces the first `oldSize` tetrahedra by `newSize` others: it says to which old
face each outer face of a new tetrahedron corresponds, and conversely, and how the new ones are
glued to one another. A pair of maps inverse to one another that restrict to these correspondences
on the outer faces gives homeomorphic glued spaces.

## Main definitions

* `Canon.GluedTetrahedra.Block`, `Canon.GluedTetrahedra.Block.rebuild`.

## Main results

* `Canon.GluedTetrahedra.Block.nonempty_homeomorph`
-/

noncomputable section

open Set

namespace Canon.GluedTetrahedra

/-- A rule that replaces the first tetrahedra of a table. -/
structure Block where
  /-- The number of tetrahedra replaced. -/
  oldSize : ℕ
  /-- The number of tetrahedra replacing them. -/
  newSize : ℕ
  /-- The old face of an outer new one, with the map of corners. -/
  pull : ℕ → Fin 4 → Option (ℕ × (Fin 4 → Fin 4))
  /-- The new face of an outer old one, with the map of corners. -/
  back : ℕ → Fin 4 → Option (ℕ × (Fin 4 → Fin 4))
  /-- The entries of the inner faces of the new tetrahedra. -/
  inner : ℕ → Fin 4 → ℕ
  /-- The ideal corners of the new tetrahedra. -/
  ideal : Table → ℕ → ℕ

namespace Block

variable (K : Block) (A : Table)

/-- `pull` on all tetrahedra: those after the block only move along. -/
def pullFace (n : ℕ) (b : Fin 4) : Option (ℕ × (Fin 4 → Fin 4)) :=
  if n < K.newSize then K.pull n b else some (n - K.newSize + K.oldSize, id)

/-- `back` on all tetrahedra. -/
def backFace (s : ℕ) (c : Fin 4) : Option (ℕ × (Fin 4 → Fin 4)) :=
  if s < K.oldSize then K.back s c else some (s - K.oldSize + K.newSize, id)

/-- The entry of the new face that corresponds to the old face `p b` of `s`. -/
def remap (s : ℕ) (p : Fin 4 → Fin 4) (b : Fin 4) : ℕ :=
  let r := (K.backFace (target A s (p b)) (across A s (p b) (p b))).getD (0, id)
  entry r.1 (r.2 ∘ across A s (p b) ∘ p)

/-- The entry of a face after the replacement. -/
def newEntry (n : ℕ) (b : Fin 4) : ℕ :=
  match K.pullFace n b with
  | none => K.inner n b
  | some (s, p) => K.remap A s p b

/-- The entry of a face after the block, computed from the old entry. -/
def shiftEntry (z : ℕ) (b : Fin 4) : ℕ :=
  let u := z / 256
  let f := permOf (z % 256)
  let r := (K.backFace u (f b)).getD (0, id)
  entry r.1 (r.2 ∘ f)

/-- The table after the replacement. -/
def rebuild : Table :=
  (List.range K.newSize).map (fun n => Cell.mk' (K.newEntry A n) (K.ideal A n)) ++
    (A.drop K.oldSize).map fun X => Cell.mk' (fun b => K.shiftEntry (X.face b) b) X.ideal

/-- The two correspondences of faces are inverse to one another. -/
def IsBlock : Prop :=
  (∀ n < K.newSize, ∀ b s p, K.pull n b = some (s, p) → s < K.oldSize ∧
    ∃ r, K.back s (p b) = some (n, r) ∧ r ∘ p = id ∧ p ∘ r = id) ∧
  ∀ s < K.oldSize, ∀ c n r, K.back s c = some (n, r) → n < K.newSize ∧
    ∃ p, K.pull n (r c) = some (s, p) ∧ p ∘ r = id ∧ r ∘ p = id

/-- No face outside the block is glued to an inner face of it. -/
def IsClean : Prop :=
  K.oldSize ≤ A.length ∧ ∀ s < A.length, ∀ c, (K.backFace s c).isSome →
    (K.backFace (target A s c) (across A s c c)).isSome

variable {K A}

theorem length_rebuild :
    (K.rebuild A).length = A.length - K.oldSize + K.newSize := by
  simp [rebuild, Nat.add_comm]

/-- The entries of the new table. -/
theorem face_rebuild {n : ℕ} (hn : n < (K.rebuild A).length) (b : Fin 4) :
    ((K.rebuild A).getD n default).face b = K.newEntry A n b := by
  simp only [rebuild, List.length_append, List.length_map, List.length_range, List.length_drop]
    at hn
  simp only [rebuild, List.getD_eq_getElem?_getD]
  by_cases h : n < K.newSize
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_drop,
      List.getElem?_eq_getElem (show K.oldSize + (n - K.newSize) < A.length by omega)]
    simp only [Option.map_some, Option.getD_some, Cell.face_mk', newEntry, pullFace, if_neg h,
      shiftEntry, remap, Function.comp_id, id_eq, target, across,
      List.getD_eq_getElem?_getD, Nat.add_comm (n - K.newSize) K.oldSize,
      List.getElem?_eq_getElem (show K.oldSize + (n - K.newSize) < A.length by omega)]

/-- The ideal corners of the new tetrahedra. -/
theorem isIdeal_rebuild {n : ℕ} (hn : n < (K.rebuild A).length) (b : Fin 4) :
    isIdeal (K.rebuild A) n b = if n < K.newSize then (K.ideal A n).testBit b
      else isIdeal A (n - K.newSize + K.oldSize) b := by
  simp only [rebuild, List.length_append, List.length_map, List.length_range, List.length_drop]
    at hn
  simp only [rebuild, isIdeal, List.getD_eq_getElem?_getD]
  by_cases h : n < K.newSize
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_drop, if_neg h, Nat.add_comm (n - K.newSize) K.oldSize,
      List.getElem?_eq_getElem (show K.oldSize + (n - K.newSize) < A.length by omega)]
    simp

theorem IsBlock.backFace_spec (hK : K.IsBlock) {s n : ℕ} {c : Fin 4} {r : Fin 4 → Fin 4}
    (h : K.backFace s c = some (n, r)) :
    ∃ p, K.pullFace n (r c) = some (s, p) ∧ p ∘ r = id ∧ r ∘ p = id := by
  by_cases hs : s < K.oldSize
  · rw [backFace, if_pos hs] at h
    obtain ⟨hn, p, hp⟩ := hK.2 s hs c n r h
    exact ⟨p, by rw [pullFace, if_pos hn]; exact hp.1, hp.2⟩
  · rw [backFace, if_neg hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨id, ?_, rfl, rfl⟩
    rw [pullFace, if_neg (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem IsBlock.pullFace_spec (hK : K.IsBlock) {n s : ℕ} {b : Fin 4} {p : Fin 4 → Fin 4}
    (h : K.pullFace n b = some (s, p)) :
    ∃ r, K.backFace s (p b) = some (n, r) ∧ r ∘ p = id ∧ p ∘ r = id := by
  by_cases hn : n < K.newSize
  · rw [pullFace, if_pos hn] at h
    obtain ⟨hs, r, hr⟩ := hK.1 n hn b s p h
    exact ⟨r, by rw [backFace, if_pos hs]; exact hr.1, hr.2⟩
  · rw [pullFace, if_neg hn, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨id, ?_, rfl, rfl⟩
    rw [backFace, if_neg (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    omega

/-- The maps of a replacement: they fix the tetrahedra after the block, follow the correspondences
on outer faces, are compatible on inner ones, are continuous, inverse to one another and respect
ideal corners. -/
structure Maps (K : Block) (A : Table) (F : Point (K.rebuild A) → Closed A)
    (G : Point A → Closed (K.rebuild A)) : Prop where
  toOld_shift : ∀ q : Point (K.rebuild A), K.newSize ≤ (q.1 : ℕ) → ∃ q' : Point A,
    (q'.1 : ℕ) = q.1 - K.newSize + K.oldSize ∧ q'.2 = q.2 ∧ F q = Quot.mk _ q'
  toNew_shift : ∀ q : Point A, K.oldSize ≤ (q.1 : ℕ) → ∃ q' : Point (K.rebuild A),
    (q'.1 : ℕ) = q.1 - K.oldSize + K.newSize ∧ q'.2 = q.2 ∧ G q = Quot.mk _ q'
  toOld_outer : ∀ n b s p, n < K.newSize → K.pull n b = some (s, p) → IsFaceMap F n b s p
  toNew_outer : ∀ s c n r, s < K.oldSize → K.back s c = some (n, r) → IsFaceMap G s c n r
  toOld_inner : ∀ q q' : Point (K.rebuild A), ∀ b, (q.1 : ℕ) < K.newSize →
    K.pull q.1 b = none → q.2.1 b = 0 → (q'.1 : ℕ) = K.inner q.1 b / 256 →
    (∀ c, q'.2.1 (permOf (K.inner q.1 b % 256) c) = q.2.1 c) → F q = F q'
  toNew_inner : ∀ q q' : Point A, ∀ c, (q.1 : ℕ) < K.oldSize → K.back q.1 c = none →
    q.2.1 c = 0 → (q'.1 : ℕ) = target A q.1 c →
    (∀ d, q'.2.1 (across A q.1 c d) = q.2.1 d) → G q = G q'
  continuous_toOld : Continuous F
  continuous_toNew : Continuous G
  toOld_toNew : ∀ q, (q.1 : ℕ) < K.oldSize → ∃ q', G q = Quot.mk _ q' ∧ F q' = Quot.mk _ q
  toNew_toOld : ∀ q, (q.1 : ℕ) < K.newSize → ∃ q', F q = Quot.mk _ q' ∧ G q' = Quot.mk _ q
  toOld_ideal : ∀ (n : Fin (K.rebuild A).length) (a : Fin 4), (n : ℕ) < K.newSize →
    (K.ideal A n).testBit a → F (n, corner a) ∈ idealSet A
  toNew_ideal : ∀ (s : Fin A.length) (a : Fin 4), (s : ℕ) < K.oldSize → isIdeal A s a →
    G (s, corner a) ∈ idealSet (K.rebuild A)

variable {F : Point (K.rebuild A) → Closed A} {G : Point A → Closed (K.rebuild A)}

theorem Maps.isFaceMap_toOld (h : K.Maps A F G) {n : ℕ} {b : Fin 4} {s : ℕ} {p : Fin 4 → Fin 4}
    (hp : K.pullFace n b = some (s, p)) : IsFaceMap F n b s p := by
  by_cases hn : n < K.newSize
  · rw [pullFace, if_pos hn] at hp
    exact h.toOld_outer n b s p hn hp
  · rw [pullFace, if_neg hn, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    intro q hq _
    obtain ⟨q', h1, h2, h3⟩ := h.toOld_shift q (by omega)
    exact ⟨q', by rw [h1, hq], fun c => by rw [h2]; rfl, h3⟩

theorem Maps.isFaceMap_toNew (h : K.Maps A F G) {s : ℕ} {c : Fin 4} {n : ℕ} {r : Fin 4 → Fin 4}
    (hr : K.backFace s c = some (n, r)) : IsFaceMap G s c n r := by
  by_cases hs : s < K.oldSize
  · rw [backFace, if_pos hs] at hr
    exact h.toNew_outer s c n r hs hr
  · rw [backFace, if_neg hs, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    intro q hq _
    obtain ⟨q', h1, h2, h3⟩ := h.toNew_shift q (by omega)
    exact ⟨q', by rw [h1, hq], fun d => by rw [h2]; rfl, h3⟩

/-- The new map respects the new gluings. -/
theorem Maps.respects_toOld (h : K.Maps A F G) (hK : K.IsBlock) (hA : K.IsClean A) :
    Respects F := by
  refine respects_of_faces fun n b ht => ?_
  have hf := face_rebuild n.isLt b
  rw [newEntry] at hf
  split at hf
  · next hp =>
    have hn : (n : ℕ) < K.newSize := by
      by_contra hn
      rw [pullFace, if_neg hn] at hp
      cases hp
    rw [pullFace, if_pos hn] at hp
    exact .inl fun q q' hq hb hq' hw => h.toOld_inner q q' b (hq ▸ hn) (hq ▸ hp) hb
      (by rw [hq', target, hf, hq]) fun c => by rw [hq, ← hw c, across, hf]
  · next s p hp =>
    obtain ⟨r, hr, hrp, hpr⟩ := hK.pullFace_spec hp
    by_cases hs : s < A.length
    · obtain ⟨⟨n', r'⟩, hback⟩ := Option.isSome_iff_exists.1 (hA.2 s hs (p b) (by simp [hr]))
      obtain ⟨p', hp', hpr', -⟩ := hK.backFace_spec hback
      have he : ((K.rebuild A).getD n default).face b =
          entry n' (r' ∘ across A s (p b) ∘ p) := by
        rw [hf, remap, hback]; rfl
      refine .inr ⟨s, p, r' (across A s (p b) (p b)), p', h.isFaceMap_toOld hp,
        fun c => ⟨r c, congrFun hpr c⟩, ?_, ?_, fun c => ?_⟩
      · rw [across_eq _ he]; rfl
      · rw [target_eq _ he]
        exact h.isFaceMap_toOld hp'
      · rw [across_eq _ he]
        exact congrFun hpr' _
    · refine .inl fun q q' hq hb _ _ => absurd ?_ hs
      obtain ⟨q₁, e, -⟩ := h.isFaceMap_toOld hp q (by rw [hq]) hb
      exact e ▸ q₁.1.isLt

/-- The old map respects the old gluings. -/
theorem Maps.respects_toNew (h : K.Maps A F G) (hK : K.IsBlock) (hA : K.IsClean A) :
    Respects G := by
  refine respects_of_faces fun s c ht => ?_
  rcases hb : K.backFace s c with _ | ⟨n, r⟩
  · have hs : (s : ℕ) < K.oldSize := by
      by_contra hs
      rw [backFace, if_neg hs] at hb
      cases hb
    rw [backFace, if_pos hs] at hb
    exact .inl fun q q' hq hc hq' hw => h.toNew_inner q q' c (hq ▸ hs) (hq ▸ hb) hc
      (by rw [hq', hq]) fun d => by rw [hq]; exact hw d
  · obtain ⟨p, hp, hpr, hrp⟩ := hK.backFace_spec hb
    obtain ⟨⟨n', r'⟩, hback⟩ := Option.isSome_iff_exists.1 (hA.2 s s.isLt c (by simp [hb]))
    have hpc : p (r c) = c := congrFun hpr c
    by_cases hn : n < (K.rebuild A).length
    · have he : ((K.rebuild A).getD n default).face (r c) =
          entry n' (r' ∘ across A s c ∘ p) := by
        rw [face_rebuild hn, newEntry, hp]
        simp [remap, hpc, hback]
      refine .inr ⟨n, r, across A s c c, r', h.isFaceMap_toNew hb,
        fun b => ⟨p b, congrFun hrp b⟩, rfl, ?_, fun d => ?_⟩
      · rw [target_eq _ he]
        exact h.isFaceMap_toNew hback
      · rw [across_eq _ he]
        simp [show p (r d) = d from congrFun hpr d]
    · refine .inl fun q q' hq hc _ _ => absurd ?_ hn
      obtain ⟨q₁, e, -⟩ := h.isFaceMap_toNew hb q (by rw [hq]) hc
      exact e ▸ q₁.1.isLt

/-- A replacement with such maps gives homeomorphic glued spaces. -/
theorem nonempty_homeomorph (h : K.Maps A F G) (hK : K.IsBlock) (hA : K.IsClean A) :
    Nonempty (Space A ≃ₜ Space (K.rebuild A)) := by
  refine nonempty_homeomorph_of_maps G F (h.respects_toNew hK hA) (h.respects_toOld hK hA)
    h.continuous_toNew h.continuous_toOld (fun q => ?_) (fun q => ?_) (fun s a hs => ?_)
    fun n a hn => ?_
  · by_cases hq : (q.1 : ℕ) < K.newSize
    · obtain ⟨q', e, e'⟩ := h.toNew_toOld q hq
      rw [e]; exact e'
    · obtain ⟨q', h1, h2, h3⟩ := h.toOld_shift q (by omega)
      obtain ⟨q'', k1, k2, k3⟩ := h.toNew_shift q' (by omega)
      rw [h3]
      refine k3.trans (congrArg (Quot.mk _) (Point.ext' ?_ fun b => by rw [k2, h2]))
      omega
  · by_cases hq : (q.1 : ℕ) < K.oldSize
    · obtain ⟨q', e, e'⟩ := h.toOld_toNew q hq
      rw [e]; exact e'
    · obtain ⟨q', h1, h2, h3⟩ := h.toNew_shift q (by omega)
      obtain ⟨q'', k1, k2, k3⟩ := h.toOld_shift q' (by omega)
      rw [h3]
      refine k3.trans (congrArg (Quot.mk _) (Point.ext' ?_ fun b => by rw [k2, h2]))
      omega
  · by_cases hq : (s : ℕ) < K.oldSize
    · exact h.toNew_ideal s a hq hs
    · obtain ⟨⟨n, w⟩, h1, h2, h3⟩ := h.toNew_shift (s, corner a) (Nat.le_of_not_lt hq)
      simp only at h1 h2
      subst h2
      refine ⟨n, a, ?_, h3⟩
      rwa [isIdeal_rebuild n.isLt, if_neg (by omega),
        show (n : ℕ) - K.newSize + K.oldSize = s by omega]
  · rw [isIdeal_rebuild n.isLt] at hn
    by_cases hq : (n : ℕ) < K.newSize
    · exact h.toOld_ideal n a hq (by simpa [hq] using hn)
    · rw [if_neg hq] at hn
      obtain ⟨⟨s, w⟩, h1, h2, h3⟩ := h.toOld_shift (n, corner a) (Nat.le_of_not_lt hq)
      simp only at h1 h2
      subst h2
      exact ⟨s, a, by rwa [h1], h3⟩

end Block

end Canon.GluedTetrahedra

end
