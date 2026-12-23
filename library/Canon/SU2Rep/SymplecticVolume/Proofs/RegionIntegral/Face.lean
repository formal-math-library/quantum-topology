/-
Faces of a cut surface and their relations in a group.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Group

/-!
# Faces of a cut surface

Cutting a surface along curves leaves faces, each with handles and with sides along the edges, the
curves.  For an edge `e` the letter `c e` is the loop along it seen from its end `false`, and
`u e` leads from there to its end `true`, so the value of a side at the end `true` is
`u e * (c e) ^ (±1) * (u e)⁻¹`.  The relation of a face is the product of the commutators of its
handles and of the values of its sides.

## Main definitions

* `ConjectureProofs.SymplecticVolume.Face`: a face.
* `ConjectureProofs.SymplecticVolume.faceVal`: the product of its relation.
* `ConjectureProofs.SymplecticVolume.gauge`: conjugation of the letters seen from one face.
* `ConjectureProofs.SymplecticVolume.IsWellFormed`: each end of each edge lies on one side.
* `ConjectureProofs.SymplecticVolume.IsTree`: every face but the last joins a later one.
* `ConjectureProofs.SymplecticVolume.IsAdmissible`: a function of the letters of the faces which
  the conjugations leave alone.
-/

namespace ConjectureProofs.SymplecticVolume

/-- A face: the pairs of letters of its handles and its sides, each an edge, one of its two ends
and a direction. -/
structure Face (α κ : Type*) where
  /-- The handles. -/
  handles : List (α × α)
  /-- The sides. -/
  sides : List (κ × Bool × Bool)

variable {α κ M N : Type*} [Group M] [Group N]

/-- The commutator of a pair of letters. -/
def handleVal (x : α → M) (p : α × α) : M := x p.1 * x p.2 * (x p.1)⁻¹ * (x p.2)⁻¹

/-- The product of the commutators of pairs of letters. -/
def handlesVal (x : α → M) (H : List (α × α)) : M := (H.map (handleVal x)).prod

variable (c u : κ → α)

/-- The conjugator of an end of an edge. -/
def endVal (x : α → M) (e : κ) (b : Bool) : M := bif b then x (u e) else 1

/-- The value of a side. -/
def sideVal (x : α → M) (s : κ × Bool × Bool) : M :=
  endVal u x s.1 s.2.1 * (bif s.2.2 then x (c s.1) else (x (c s.1))⁻¹) * (endVal u x s.1 s.2.1)⁻¹

/-- The product of the values of sides. -/
def sidesVal (x : α → M) (L : List (κ × Bool × Bool)) : M := (L.map (sideVal c u x)).prod

/-- The product of the relation of a face. -/
def faceVal (x : α → M) (F : Face α κ) : M := handlesVal x F.handles * sidesVal c u x F.sides

namespace Face

variable (F : Face α κ)

/-- The letters of the handles. -/
def handleLetters : List α := F.handles.flatMap fun p => [p.1, p.2]

/-- The ends of edges on the face. -/
def ends : List (κ × Bool) := F.sides.map fun s => (s.1, s.2.1)

/-- The face seen from the other side. -/
def flip : Face α κ :=
  ⟨F.handles.reverse.map Prod.swap, F.sides.reverse.map fun s => (s.1, s.2.1, !s.2.2)⟩

theorem mem_ends {e : κ} {b : Bool} :
    (e, b) ∈ F.ends ↔ ∃ d, (e, b, d) ∈ F.sides := by
  constructor
  · intro h
    obtain ⟨⟨e', b', d⟩, hs, h⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨d, hs⟩
  · rintro ⟨d, hd⟩
    exact List.mem_map.2 ⟨_, hd, rfl⟩

/-- The letters of the handles of the face seen from the other side are the same. -/
theorem handleLetters_flip : F.flip.handleLetters.Perm F.handleLetters := by
  refine ((F.handles.reverse_perm.map Prod.swap).flatMap_right _).trans ?_
  simp only [handleLetters, List.flatMap_map]
  exact List.Perm.flatMap_left _ fun p _ => List.Perm.swap _ _ _

/-- The ends on the face seen from the other side are the same. -/
theorem ends_flip : F.flip.ends.Perm F.ends := by
  rw [ends, flip, List.map_map, List.map_reverse]
  exact List.reverse_perm _

end Face

section Values

variable {c u} {x y : α → M}

/-- The handles only see their letters. -/
theorem handlesVal_congr {H : List (α × α)} (h : ∀ p ∈ H, x p.1 = y p.1 ∧ x p.2 = y p.2) :
    handlesVal x H = handlesVal y H :=
  congrArg List.prod (List.map_congr_left fun p hp => by
    simp only [handleVal, (h p hp).1, (h p hp).2])

/-- A side only sees the letters of its edge. -/
theorem sideVal_congr {s : κ × Bool × Bool} (hc : x (c s.1) = y (c s.1))
    (hu : x (u s.1) = y (u s.1)) : sideVal c u x s = sideVal c u y s := by
  simp only [sideVal, endVal, hc, hu]

/-- Sides only see the letters of their edges. -/
theorem sidesVal_congr {L : List (κ × Bool × Bool)}
    (h : ∀ s ∈ L, x (c s.1) = y (c s.1) ∧ x (u s.1) = y (u s.1)) :
    sidesVal c u x L = sidesVal c u y L :=
  congrArg List.prod (List.map_congr_left fun s hs => sideVal_congr (h s hs).1 (h s hs).2)

variable (c u x)

/-- The product over a concatenation of sides. -/
@[simp] theorem sidesVal_append (L L' : List (κ × Bool × Bool)) :
    sidesVal c u x (L ++ L') = sidesVal c u x L * sidesVal c u x L' := by
  simp [sidesVal]

/-- The product over sides with a first one. -/
@[simp] theorem sidesVal_cons (s : κ × Bool × Bool) (L : List (κ × Bool × Bool)) :
    sidesVal c u x (s :: L) = sideVal c u x s * sidesVal c u x L := by
  simp [sidesVal]

/-- The product over no sides. -/
@[simp] theorem sidesVal_nil : sidesVal c u x [] = 1 := rfl

/-- The product over a concatenation of handles. -/
@[simp] theorem handlesVal_append (H H' : List (α × α)) :
    handlesVal x (H ++ H') = handlesVal x H * handlesVal x H' := by
  simp [handlesVal]

/-- The handles of the conjugated letters. -/
theorem handlesVal_conj (k : M) (H : List (α × α)) :
    handlesVal (fun a => k * x a * k⁻¹) H = k * handlesVal x H * k⁻¹ := by
  induction H with
  | nil => simp [handlesVal]
  | cons p H ih =>
    simp only [handlesVal, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    simp [handleVal, mul_assoc]

/-- Homomorphisms commute with the handles. -/
theorem map_handlesVal (f : M →* N) (H : List (α × α)) :
    f (handlesVal x H) = handlesVal (fun a => f (x a)) H := by
  rw [handlesVal, handlesVal, map_list_prod, List.map_map]
  congr 2
  funext p
  simp [handleVal]

/-- Homomorphisms commute with the sides. -/
theorem map_sidesVal (f : M →* N) (L : List (κ × Bool × Bool)) :
    f (sidesVal c u x L) = sidesVal c u (fun a => f (x a)) L := by
  rw [sidesVal, sidesVal, map_list_prod, List.map_map]
  congr 2
  funext s
  obtain ⟨e, b, d⟩ := s
  cases b <;> cases d <;> simp [sideVal, endVal]

/-- The relation seen from the other side is conjugate to the inverse of the relation. -/
theorem faceVal_flip (F : Face α κ) :
    faceVal c u x F.flip =
      (handlesVal x F.handles)⁻¹ * (faceVal c u x F)⁻¹ * handlesVal x F.handles := by
  have h1 : handlesVal x (F.handles.reverse.map Prod.swap) = (handlesVal x F.handles)⁻¹ := by
    rw [handlesVal, handlesVal, List.prod_inv_reverse, List.map_map, List.map_map,
      List.map_reverse]
    congr 2
    exact List.map_congr_left fun p _ => by simp [handleVal, mul_assoc]
  have h2 : sidesVal c u x (F.sides.reverse.map fun s => (s.1, s.2.1, !s.2.2)) =
      (sidesVal c u x F.sides)⁻¹ := by
    rw [sidesVal, sidesVal, List.prod_inv_reverse, List.map_map, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left fun s _ => by
      obtain ⟨e, b, d⟩ := s
      cases d <;> simp [sideVal, mul_assoc]
  rw [faceVal, Face.flip, h1, h2, faceVal]
  group

end Values

/-- The letters on the left of which a face is. -/
def LeftLetter (F : Face α κ) (a : α) : Prop :=
  a ∈ F.handleLetters ∨ (∃ e, (e, false) ∈ F.ends ∧ a = c e) ∨ ∃ e, (e, true) ∈ F.ends ∧ a = u e

/-- The letters on the right of which a face is. -/
def RightLetter (F : Face α κ) (a : α) : Prop :=
  a ∈ F.handleLetters ∨ ∃ e, (e, false) ∈ F.ends ∧ (a = c e ∨ a = u e)

open Classical in
/-- The left factor of the conjugation of the letters seen from a face. -/
noncomputable def gaugeLeft (F : Face α κ) (k : M) (a : α) : M :=
  if LeftLetter c u F a then k else 1

open Classical in
/-- The right factor of the conjugation of the letters seen from a face. -/
noncomputable def gaugeRight (F : Face α κ) (k : M) (a : α) : M :=
  if RightLetter c u F a then k⁻¹ else 1

/-- Conjugation by `k` of the letters seen from a face. -/
noncomputable def gauge (F : Face α κ) (k : M) (x : α → M) (a : α) : M :=
  gaugeLeft c u F k a * x a * gaugeRight c u F k a

/-- The letters of a list of faces. -/
def Letter (Fs : List (Face α κ)) (a : α) : Prop :=
  a ∈ Fs.flatMap Face.handleLetters ∨ ∃ e b, (e, b) ∈ Fs.flatMap Face.ends ∧ (a = c e ∨ a = u e)

/-- Every letter and every end of an edge of the faces occurs once, and an edge has both ends. -/
structure IsWellFormed (Fs : List (Face α κ)) : Prop where
  /-- The letters of the handles are distinct. -/
  nodup_handles : (Fs.flatMap Face.handleLetters).Nodup
  /-- The ends are distinct. -/
  nodup_ends : (Fs.flatMap Face.ends).Nodup
  /-- An edge has both ends. -/
  both_ends : ∀ e b, (e, b) ∈ Fs.flatMap Face.ends → (e, !b) ∈ Fs.flatMap Face.ends
  /-- The letters of the edges are not those of the handles. -/
  edge_notMem : ∀ e b, (e, b) ∈ Fs.flatMap Face.ends →
    c e ∉ Fs.flatMap Face.handleLetters ∧ u e ∉ Fs.flatMap Face.handleLetters

/-- Every face but the last has an edge with trivial connecting letter to a later face. -/
def IsTree (val : α → M) : List (Face α κ) → Prop
  | [] => True
  | V :: rest => (rest = [] ∨ ∃ e b, val (u e) = 1 ∧ (e, b) ∈ V.ends ∧
      (e, !b) ∈ rest.flatMap Face.ends) ∧ IsTree val rest

/-- A function of the letters of the faces, unchanged by the conjugations seen from them. -/
structure IsAdmissible {X : Type*} (Fs : List (Face α κ)) (G : (α → M) → X) : Prop where
  /-- It only sees the letters. -/
  congr : ∀ x y, (∀ a, Letter c u Fs a → x a = y a) → G x = G y
  /-- It is unchanged by the conjugations. -/
  gauge : ∀ F ∈ Fs, ∀ k x, G (gauge c u F k x) = G x

section Lemmas

variable {c u}

/-- Lists of faces which differ in the order of the letters have the same properties. -/
theorem IsWellFormed.of_perm {Fs Fs' : List (Face α κ)} (h : IsWellFormed c u Fs)
    (hh : (Fs'.flatMap Face.handleLetters).Perm (Fs.flatMap Face.handleLetters))
    (he : (Fs'.flatMap Face.ends).Perm (Fs.flatMap Face.ends)) : IsWellFormed c u Fs' where
  nodup_handles := hh.nodup_iff.2 h.nodup_handles
  nodup_ends := he.nodup_iff.2 h.nodup_ends
  both_ends e b he' := he.mem_iff.2 (h.both_ends e b (he.mem_iff.1 he'))
  edge_notMem e b he' := by
    simp only [hh.mem_iff]
    exact h.edge_notMem e b (he.mem_iff.1 he')

variable {Fs : List (Face α κ)} {F F' : Face α κ}

/-- The ends of a face of a list are ends of the list. -/
theorem mem_flatMap_ends (hF : F ∈ Fs) {p : κ × Bool} (hp : p ∈ F.ends) :
    p ∈ Fs.flatMap Face.ends :=
  List.mem_flatMap.2 ⟨F, hF, hp⟩

/-- Two faces with a common end of an edge are equal. -/
theorem IsWellFormed.eq_of_mem_ends (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    {p : κ × Bool} (hp : p ∈ F.ends) (hp' : p ∈ F'.ends) : F = F' := by
  obtain ⟨-, hpw⟩ := List.nodup_flatMap.1 h.nodup_ends
  refine by_contra fun hne => ?_
  have : Std.Symm (Function.onFun List.Disjoint (Face.ends (α := α) (κ := κ))) :=
    ⟨fun _ _ hd _ h₁ h₂ => hd h₂ h₁⟩
  exact (hpw.forall hF hF' hne) hp hp'

/-- Two faces with a common letter of a handle are equal. -/
theorem IsWellFormed.eq_of_mem_handleLetters (h : IsWellFormed c u Fs) (hF : F ∈ Fs)
    (hF' : F' ∈ Fs) {a : α} (ha : a ∈ F.handleLetters) (ha' : a ∈ F'.handleLetters) : F = F' := by
  obtain ⟨-, hpw⟩ := List.nodup_flatMap.1 h.nodup_handles
  refine by_contra fun hne => ?_
  have : Std.Symm (Function.onFun List.Disjoint (Face.handleLetters (α := α) (κ := κ))) :=
    ⟨fun _ _ hd _ h₁ h₂ => hd h₂ h₁⟩
  exact (hpw.forall hF hF' hne) ha ha'

variable (hinj : Function.Injective (Sum.elim c u))

include hinj in
/-- The letter of the loop of an edge determines the edge. -/
theorem c_inj {e e' : κ} : c e = c e' ↔ e = e' :=
  ⟨fun h => Sum.inl_injective (hinj (show Sum.elim c u (.inl e) = Sum.elim c u (.inl e') from h)),
    congrArg c⟩

include hinj in
/-- The connecting letter of an edge determines the edge. -/
theorem u_inj {e e' : κ} : u e = u e' ↔ e = e' :=
  ⟨fun h => Sum.inr_injective (hinj (show Sum.elim c u (.inr e) = Sum.elim c u (.inr e') from h)),
    congrArg u⟩

include hinj in
/-- The two letters of edges differ. -/
theorem c_ne_u (e e' : κ) : c e ≠ u e' := fun h =>
  Sum.inl_ne_inr (hinj (show Sum.elim c u (.inl e) = Sum.elim c u (.inr e') from h))

include hinj in
/-- The letters on the left of a face among the letters of an edge. -/
theorem IsWellFormed.leftLetter_iff (h : IsWellFormed c u Fs) (hF : F ∈ Fs) {e : κ} {b : Bool}
    (he : (e, b) ∈ Fs.flatMap Face.ends) :
    (LeftLetter c u F (c e) ↔ (e, false) ∈ F.ends) ∧
      (LeftLetter c u F (u e) ↔ (e, true) ∈ F.ends) := by
  have hh : ∀ a ∈ F.handleLetters, a ≠ c e ∧ a ≠ u e := fun a ha =>
    ⟨fun h' => (h.edge_notMem e b he).1 (h' ▸ List.mem_flatMap.2 ⟨F, hF, ha⟩),
      fun h' => (h.edge_notMem e b he).2 (h' ▸ List.mem_flatMap.2 ⟨F, hF, ha⟩)⟩
  refine ⟨⟨?_, fun h' => .inr (.inl ⟨e, h', rfl⟩)⟩, ⟨?_, fun h' => .inr (.inr ⟨e, h', rfl⟩)⟩⟩
  · rintro (h' | ⟨e', he', h'⟩ | ⟨e', -, h'⟩)
    · exact absurd rfl (hh _ h').1
    · rwa [(c_inj hinj).1 h']
    · exact absurd h' (c_ne_u hinj _ _)
  · rintro (h' | ⟨e', -, h'⟩ | ⟨e', he', h'⟩)
    · exact absurd rfl (hh _ h').2
    · exact absurd h'.symm (c_ne_u hinj _ _)
    · rwa [(u_inj hinj).1 h']

include hinj in
/-- The letters on the right of a face among the letters of an edge. -/
theorem IsWellFormed.rightLetter_iff (h : IsWellFormed c u Fs) (hF : F ∈ Fs) {e : κ} {b : Bool}
    (he : (e, b) ∈ Fs.flatMap Face.ends) :
    (RightLetter c u F (c e) ↔ (e, false) ∈ F.ends) ∧
      (RightLetter c u F (u e) ↔ (e, false) ∈ F.ends) := by
  have hh : ∀ a ∈ F.handleLetters, a ≠ c e ∧ a ≠ u e := fun a ha =>
    ⟨fun h' => (h.edge_notMem e b he).1 (h' ▸ List.mem_flatMap.2 ⟨F, hF, ha⟩),
      fun h' => (h.edge_notMem e b he).2 (h' ▸ List.mem_flatMap.2 ⟨F, hF, ha⟩)⟩
  refine ⟨⟨?_, fun h' => .inr ⟨e, h', .inl rfl⟩⟩, ⟨?_, fun h' => .inr ⟨e, h', .inr rfl⟩⟩⟩
  · rintro (h' | ⟨e', he', h' | h'⟩)
    · exact absurd rfl (hh _ h').1
    · rwa [(c_inj hinj).1 h']
    · exact absurd h' (c_ne_u hinj _ _)
  · rintro (h' | ⟨e', he', h' | h'⟩)
    · exact absurd rfl (hh _ h').2
    · exact absurd h'.symm (c_ne_u hinj _ _)
    · rwa [(u_inj hinj).1 h']

open Classical in
/-- Conjugation seen from a face conjugates the letters of its handles and keeps those of the
others. -/
theorem IsWellFormed.gauge_apply_handle (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    (k : M) (x : α → M) {a : α} (ha : a ∈ F'.handleLetters) :
    gauge c u F k x a = (if F' = F then k else 1) * x a * (if F' = F then k else 1)⁻¹ := by
  have hl : LeftLetter c u F a ↔ F' = F := by
    refine ⟨?_, fun e => .inl (e ▸ ha)⟩
    rintro (h' | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact (h.eq_of_mem_handleLetters hF' hF ha h')
    · exact absurd (List.mem_flatMap.2 ⟨F', hF', ha⟩)
        (h.edge_notMem e _ (mem_flatMap_ends hF he)).1
    · exact absurd (List.mem_flatMap.2 ⟨F', hF', ha⟩)
        (h.edge_notMem e _ (mem_flatMap_ends hF he)).2
  have hr : RightLetter c u F a ↔ F' = F := by
    refine ⟨?_, fun e => .inl (e ▸ ha)⟩
    rintro (h' | ⟨e, he, rfl | rfl⟩)
    · exact (h.eq_of_mem_handleLetters hF' hF ha h')
    · exact absurd (List.mem_flatMap.2 ⟨F', hF', ha⟩)
        (h.edge_notMem e _ (mem_flatMap_ends hF he)).1
    · exact absurd (List.mem_flatMap.2 ⟨F', hF', ha⟩)
        (h.edge_notMem e _ (mem_flatMap_ends hF he)).2
  by_cases hE : F' = F <;> simp [gauge, gaugeLeft, gaugeRight, hl, hr, hE]

open Classical in
/-- Conjugation seen from a face conjugates the product of its handles. -/
theorem IsWellFormed.handlesVal_gauge (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    (k : M) (x : α → M) {H : List (α × α)} (hH : ∀ p ∈ H, p ∈ F'.handles) :
    handlesVal (gauge c u F k x) H =
      (if F' = F then k else 1) * handlesVal x H * (if F' = F then k else 1)⁻¹ := by
  rw [← handlesVal_conj]
  exact handlesVal_congr fun p hp =>
    ⟨h.gauge_apply_handle hF hF' k x (List.mem_flatMap.2 ⟨p, hH p hp, by simp⟩),
      h.gauge_apply_handle hF hF' k x (List.mem_flatMap.2 ⟨p, hH p hp, by simp⟩)⟩

include hinj in
open Classical in
/-- Conjugation seen from a face conjugates the values of its sides and keeps those of the
others. -/
theorem IsWellFormed.sideVal_gauge (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    (k : M) (x : α → M) {s : κ × Bool × Bool} (hs : s ∈ F'.sides) :
    sideVal c u (gauge c u F k x) s =
      (if F' = F then k else 1) * sideVal c u x s * (if F' = F then k else 1)⁻¹ := by
  obtain ⟨e, b, d⟩ := s
  have hmem : (e, b) ∈ F'.ends := (Face.mem_ends _).2 ⟨d, hs⟩
  obtain ⟨hlc, hlu⟩ := h.leftLetter_iff hinj hF (mem_flatMap_ends hF' hmem)
  obtain ⟨hrc, hru⟩ := h.rightLetter_iff hinj hF (mem_flatMap_ends hF' hmem)
  have hiff : (e, b) ∈ F.ends ↔ F' = F :=
    ⟨fun h' => h.eq_of_mem_ends hF' hF hmem h', fun h' => h' ▸ hmem⟩
  rcases b with _ | _
  · by_cases hE : F' = F
    · have hm := hiff.2 hE
      cases d <;>
        simp only [sideVal, endVal, gauge, gaugeLeft, gaugeRight, hlc, hrc, hm, hE,
          if_true, cond_false, cond_true, one_mul, inv_one, mul_one, mul_inv_rev, inv_inv,
          mul_assoc]
    · have hm := mt hiff.1 hE
      cases d <;> simp [sideVal, endVal, gauge, gaugeLeft, gaugeRight, hlc, hrc, hm, hE]
  · by_cases hE : F' = F
    · have hm := hiff.2 hE
      by_cases hf : (e, false) ∈ F.ends <;> cases d <;>
        simp [sideVal, endVal, gauge, gaugeLeft, gaugeRight, hlc, hrc, hlu, hru, hm, hf, hE,
          mul_assoc]
    · have hm := mt hiff.1 hE
      by_cases hf : (e, false) ∈ F.ends <;> cases d <;>
        simp [sideVal, endVal, gauge, gaugeLeft, gaugeRight, hlc, hrc, hlu, hru, hm, hf, hE,
          mul_assoc]

include hinj in
open Classical in
/-- Conjugation seen from a face conjugates products of its sides and keeps those of the others. -/
theorem IsWellFormed.sidesVal_gauge (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    (k : M) (x : α → M) {L : List (κ × Bool × Bool)} (hL : ∀ s ∈ L, s ∈ F'.sides) :
    sidesVal c u (gauge c u F k x) L =
      (if F' = F then k else 1) * sidesVal c u x L * (if F' = F then k else 1)⁻¹ := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [sidesVal_cons, sidesVal_cons, h.sideVal_gauge hinj hF hF' k x (hL s List.mem_cons_self),
      ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
    generalize (if F' = F then k else 1) = q
    simp [mul_assoc]

include hinj in
open Classical in
/-- **Conjugation seen from a face** conjugates its relation and keeps those of the others. -/
theorem IsWellFormed.faceVal_gauge (h : IsWellFormed c u Fs) (hF : F ∈ Fs) (hF' : F' ∈ Fs)
    (k : M) (x : α → M) :
    faceVal c u (gauge c u F k x) F' =
      if F' = F then k * faceVal c u x F' * k⁻¹ else faceVal c u x F' := by
  rw [faceVal, h.handlesVal_gauge hF hF' k x fun p hp => hp,
    h.sidesVal_gauge hinj hF hF' k x fun s hs => hs, faceVal]
  split_ifs <;> simp [mul_assoc]

omit [Group N] in
/-- A tree remains one when the trivial connecting letters stay trivial. -/
theorem IsTree.mono {val val' : α → M} : ∀ {L : List (Face α κ)}, IsTree u val L →
    (∀ f b, (f, b) ∈ L.flatMap Face.ends → val (u f) = 1 → val' (u f) = 1) → IsTree u val' L
  | [], _, _ => trivial
  | V :: L, ⟨h, ht⟩, hval => by
    refine ⟨h.imp_right fun ⟨e, b, hv, hb, hb'⟩ => ⟨e, b, hval e b (by simp [hb]) hv, hb, hb'⟩,
      IsTree.mono ht fun f b hf => hval f b ?_⟩
    simp only [List.flatMap_cons, List.mem_append]
    exact .inr hf

/-- A tree remains one when a face is replaced by one with the ends of the other edges. -/
theorem IsTree.replace {val val' : α → M} {e₀ : κ} {b₀ : Bool} {W W' : Face α κ}
    (hW : ∀ f ∈ W.ends, f.1 ≠ e₀ → f ∈ W'.ends) :
    ∀ {pre post : List (Face α κ)}, IsTree u val (pre ++ W :: post) →
      (e₀, b₀) ∉ (pre ++ W :: post).flatMap Face.ends →
      (∀ f b, (f, b) ∈ (pre ++ W :: post).flatMap Face.ends → val (u f) = 1 → val' (u f) = 1) →
      IsTree u val' (pre ++ W' :: post)
  | [], post, ⟨h, ht⟩, hnot, hval => by
    simp only [List.nil_append, List.flatMap_cons, List.mem_append] at hnot hval
    refine ⟨h.imp_right fun ⟨e, b, hv, hb, hb'⟩ => ⟨e, b, hval e b (.inl hb) hv,
      hW _ hb fun he => hnot ?_, hb'⟩, ht.mono fun f b hf => hval f b (.inr hf)⟩
    subst he
    rcases b₀ <;> cases b <;> first | exact .inl hb | exact .inr hb'
  | V :: pre, post, ⟨h, ht⟩, hnot, hval => by
    simp only [List.cons_append, List.flatMap_cons, List.mem_append] at hnot hval
    refine ⟨?_, IsTree.replace hW ht (fun h' => hnot (.inr h')) fun f b hf => hval f b (.inr hf)⟩
    rcases h with h | ⟨e, b, hv, hb, hb'⟩
    · exact absurd (congrArg List.length h) (by simp)
    refine .inr ⟨e, b, hval e b (.inl hb) hv, hb, ?_⟩
    simp only [List.append_eq, List.flatMap_append, List.flatMap_cons, List.mem_append]
      at hb' hnot ⊢
    refine hb'.imp_right (Or.imp_left fun h' => hW _ h' fun he => hnot ?_)
    subst he
    rcases b₀ <;> cases b <;> first | exact .inl hb | exact .inr hb'

end Lemmas

end ConjectureProofs.SymplecticVolume
