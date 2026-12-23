import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Unions of faces with a marked part

A family of subdiagrams indexed by a meet semilattice of faces, which meet inside the face at the
meet, and a marked subdiagram: if in each face the marked part is local, then so is the marked
part in its union with any finite set of faces.  With the whole as the top face this extends maps
from the proper faces and the marked part to the whole.

## Main definitions

* `TangleGeneral.Local.Sub.inter`, `Sub.unionFaces`: common parts and finite unions of faces.

## Main results

* `TangleGeneral.Local.Sub.isLocal_ι_unionFaces`: unions of faces through a common face are
  local in a diagram which is one of the faces.
* `TangleGeneral.Local.Sub.isLocal_union_unionFaces`: the union with finitely many faces in a
  face.
-/

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Local.Sub

variable {N : ℕ} {F : Diagram N}

/-- The common part of two subdiagrams. -/
def inter (s t : Sub F) : Sub F :=
  ofMem (fun z ↦ s.Mem z ∧ t.Mem z) (fun f _ h ↦ ⟨s.mem_map f h.1, t.mem_map f h.2⟩)
    fun a _ _ h ↦ ⟨s.mem_app a h.1, t.mem_app a h.2⟩

/-- The common part lies in the first subdiagram. -/
theorem inter_le_left (s t : Sub F) : inter s t ≤ s :=
  fun _ _ _ h ↦ h.1

/-- The common part lies in the second subdiagram. -/
theorem inter_le_right (s t : Sub F) : inter s t ≤ t :=
  fun _ _ _ h ↦ h.2

/-- If the common part of two subdiagrams is local in the second, the first is local in their
union. -/
theorem isLocal_union_of_inter {s t : Sub F} (h : IsLocal (homOfLE (inter_le_right s t))) :
    IsLocal (homOfLE (le_union_left s t)) := by
  refine isLocal_of_attach t.ι (le_union_left s t) (fun z ↦ Or.inr z.2)
    (fun z hz ↦ hz.imp id fun hz ↦ ⟨⟨z, hz⟩, rfl⟩) (fun _ _ _ _ e ↦ Subtype.ext e) ?_
  have : IsIso (lift (homOfLE (inter_le_right s t)) (preimage t.ι s) fun z ↦ z.2.1) :=
    isIso_lift _ _ _ (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
      fun z hz ↦ ⟨⟨z.1, hz, z.2⟩, rfl⟩
  exact (isLocal_of_isIso
    (lift (homOfLE (inter_le_right s t)) (preimage t.ι s) fun z ↦ z.2.1)).of_comp_left h

variable {ι : Type*} (G : ι → Sub F)

/-- The union of the faces in a finite set. -/
def unionFaces (S : Finset ι) : Sub F :=
  iUnion fun c : S ↦ G c

variable {G}

/-- Membership in a finite union of faces. -/
theorem mem_unionFaces {S : Finset ι} {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} {z : (F.obj K).obj l} :
    (unionFaces G S).Mem z ↔ ∃ c ∈ S, (G c).Mem z :=
  ⟨fun ⟨⟨c, hc⟩, h⟩ ↦ ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ ↦ ⟨⟨c, hc⟩, h⟩⟩

/-- Where faces meet inside the face at their meet and the marked part, a smaller face `b` meets
the union of the marked part of `a` with some faces in the union of the marked part of `b` with
their meets with `b`. -/
theorem union_inter_image_inf [SemilatticeInf ι] [DecidableEq ι] (P : Sub F) (hG : Monotone G)
    (hinter : ∀ a b, inter (G a) (G b) ≤ union (G (a ⊓ b)) P) {a b : ι} (hba : b ≤ a)
    (R : Finset ι) :
    union (inter P (G b)) (unionFaces G (R.image (· ⊓ b))) =
      inter (union (inter P (G a)) (unionFaces G R)) (G b) := by
  refine ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with hz | hz
    · exact ⟨Or.inl ⟨hz.1, hG hba _ hz.2⟩, hz.2⟩
    · obtain ⟨c, hc, hz⟩ := mem_unionFaces.1 hz
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨Or.inr (mem_unionFaces.2 ⟨c', hc', hG inf_le_left _ hz⟩),
        hG inf_le_right _ hz⟩
  · obtain ⟨hP | hz', hzb⟩ := hz
    · exact Or.inl ⟨hP.1, hzb⟩
    · obtain ⟨c, hc, hzc⟩ := mem_unionFaces.1 hz'
      rcases hinter c b _ ⟨hzc, hzb⟩ with h | h
      · exact Or.inr (mem_unionFaces.2 ⟨_, Finset.mem_image_of_mem _ hc, h⟩)
      · exact Or.inl ⟨h, hzb⟩

/-- One face added to the union of the others gives the union of all. -/
theorem union_erase_union [DecidableEq ι] (V : Sub F) {S : Finset ι} {b : ι} (hb : b ∈ S) :
    union (union V (unionFaces G (S.erase b))) (G b) = union V (unionFaces G S) := by
  refine ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with (hz | hz) | hz
    · exact Or.inl hz
    · obtain ⟨c, hc, hz⟩ := mem_unionFaces.1 hz
      exact Or.inr (mem_unionFaces.2 ⟨c, Finset.mem_of_mem_erase hc, hz⟩)
    · exact Or.inr (mem_unionFaces.2 ⟨b, hb, hz⟩)
  · rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · obtain ⟨c, hc, hz⟩ := mem_unionFaces.1 hz
      obtain rfl | hcb := eq_or_ne c b
      · exact Or.inr hz
      · exact Or.inl (Or.inr (mem_unionFaces.2 ⟨c, Finset.mem_erase.2 ⟨hcb, hc⟩, hz⟩))

/-- In a face where the marked part is local, it is local in its union with finitely many smaller
faces, when the marked part is local in every face and faces meet inside the face at their meet
and the marked part. -/
theorem isLocal_union_unionFaces [SemilatticeInf ι] (P : Sub F) (hG : Monotone G)
    (hinter : ∀ a b, inter (G a) (G b) ≤ union (G (a ⊓ b)) P)
    (h : ∀ a, IsLocal (homOfLE (inter_le_right P (G a)))) (a : ι) (S : Finset ι)
    (hS : ∀ c ∈ S, c ≤ a) :
    IsLocal (homOfLE (le_union_left (inter P (G a)) (unionFaces G S))) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.card ≤ n := ⟨_, le_rfl⟩
  induction n generalizing a S with
  | zero =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    have e : inter P (G a) = union (inter P (G a)) (unionFaces G ∅) :=
      le_antisymm (le_union_left _ _) fun _ _ z hz ↦ hz.resolve_right
        fun h ↦ by simpa using mem_unionFaces.1 h
    have : IsIso (homOfLE (le_union_left (inter P (G a)) (unionFaces G ∅))) :=
      ⟨homOfLE e.ge, rfl, rfl⟩
    exact isLocal_of_isIso _
  | succ n ih =>
    obtain rfl | ⟨b, hb⟩ := S.eq_empty_or_nonempty
    · exact ih a ∅ hS (by simp)
    · have hba : b ≤ a := hS b hb
      set U := union (inter P (G a)) (unionFaces G (S.erase b)) with hU
      have hold : IsLocal (homOfLE (show inter P (G a) ≤ U from le_union_left _ _)) :=
        ih a _ (fun c hc ↦ hS c (Finset.mem_of_mem_erase hc))
          (Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hb).trans_le hn))
      set T := (S.erase b).image (· ⊓ b) with hT
      have hcard : T.card ≤ n :=
        Finset.card_image_le.trans
          (Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hb).trans_le hn))
      have hTb : ∀ c ∈ T, c ≤ b := fun c hc ↦ by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hc
        exact inf_le_right
      have e : union (inter P (G b)) (unionFaces G T) = inter U (G b) :=
        union_inter_image_inf P hG hinter hba (S.erase b)
      have : IsIso (homOfLE e.le) := ⟨homOfLE e.ge, rfl, rfl⟩
      have hb' : IsLocal (homOfLE (inter_le_right U (G b))) :=
        ((ih b T hTb hcard).comp (isLocal_of_isIso (homOfLE e.le))).of_comp_left
          (show IsLocal ((homOfLE (le_union_left (inter P (G b)) (unionFaces G T)) ≫ homOfLE e.le) ≫
            homOfLE (inter_le_right U (G b))) from h b)
      have hSb : union U (G b) = union (inter P (G a)) (unionFaces G S) :=
        union_erase_union (inter P (G a)) hb
      have hnew := hold.comp (isLocal_union_of_inter hb')
      have : IsIso (homOfLE hSb.le) := ⟨homOfLE hSb.ge, rfl, rfl⟩
      have hlast := hnew.comp (isLocal_of_isIso (homOfLE hSb.le))
      rwa [homOfLE_comp, homOfLE_comp] at hlast

/-- When every face contains the face `a₀` locally, faces meet in faces and one face is the whole
diagram, the union of `a₀` with finitely many faces is local in the diagram. -/
theorem isLocal_ι_unionFaces [SemilatticeInf ι] (hG : Monotone G)
    (hinter : ∀ a b, inter (G a) (G b) ≤ G (a ⊓ b)) (a₀ : ι) (hle : ∀ a, a₀ ≤ a)
    (h : ∀ a, IsLocal (homOfLE (hG (hle a)))) (top : ι) (htop : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (z : (F.obj K).obj l), (G top).Mem z) (S : Finset ι)
    (hS : ∀ c ∈ S, c ≤ top) : IsLocal (union (G a₀) (unionFaces G S)).ι := by
  have h' : ∀ a, IsLocal (homOfLE (inter_le_right (G a₀) (G a))) := fun a ↦ by
    have : IsIso (homOfLE (inter_le_left (G a₀) (G a))) :=
      ⟨homOfLE fun _ _ z hz ↦ ⟨hz, hG (hle a) z hz⟩, rfl, rfl⟩
    have hb := (isLocal_of_isIso (homOfLE (inter_le_left (G a₀) (G a)))).comp (h a)
    rwa [homOfLE_comp] at hb
  have hall := isLocal_union_unionFaces (G a₀) hG
    (fun a b _ _ z hz ↦ Or.inl (hinter a b z hz)) h' top S hS
  have : IsIso (G top).ι := ⟨lift (𝟙 _) (G top) fun z ↦ htop z, rfl, rfl⟩
  have hall' : IsLocal (union (inter (G a₀) (G top)) (unionFaces G S)).ι := by
    have hι := (h' top).comp (isLocal_of_isIso (G top).ι)
    rw [homOfLE_ι (inter_le_right (G a₀) (G top))] at hι
    refine hall.of_comp_left ?_
    rw [homOfLE_ι (le_union_left (inter (G a₀) (G top)) (unionFaces G S))]
    exact hι
  have e : union (inter (G a₀) (G top)) (unionFaces G S) = union (G a₀) (unionFaces G S) :=
    ext fun z ↦ ⟨fun hz ↦ hz.imp (fun hz ↦ hz.1) id, fun hz ↦ hz.imp (fun hz ↦ ⟨hz, htop z⟩) id⟩
  exact e ▸ hall'

end TangleGeneral.Local.Sub
