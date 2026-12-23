/-
Cuts of a surface group and their reduction.
-/
import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Face
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Cuts of a surface group

A cut of a group consists of faces with values of their letters, which satisfy the relations of the
faces and generate the group, with the count of a surface of genus `g`.  Two faces joined by an
edge with trivial connecting letter merge to one, and an edge from a face to itself becomes a
handle.

## Main statements

* `ConjectureProofs.SymplecticVolume.IsCut.contract`: merging.
* `ConjectureProofs.SymplecticVolume.IsCut.loop`: making a handle.
* `ConjectureProofs.SymplecticVolume.IsCut.opposite`: an edge from a face to itself runs through
  it in opposite directions, in a group with standard generators of the genus.
-/

namespace ConjectureProofs.SymplecticVolume

variable {α κ M Γ : Type*} [Group M] [Group Γ] (c u : κ → α)

/-- Values of the letters of faces which cut a surface group of genus `g`. -/
structure IsCut (val : α → Γ) (g : ℕ) (Fs : List (Face α κ)) : Prop where
  /-- The letters and ends occur once. -/
  wellFormed : IsWellFormed c u Fs
  /-- There is a face. -/
  ne_nil : Fs ≠ []
  /-- The faces form a tree. -/
  tree : IsTree u val Fs
  /-- The relations hold. -/
  faceVal_eq_one : ∀ F ∈ Fs, faceVal c u val F = 1
  /-- The values generate the group. -/
  closure_eq_top : Subgroup.closure (val '' {a | Letter c u Fs a}) = ⊤
  /-- The genus is `g`. -/
  count : 2 * g + 2 * Fs.length =
    (Fs.flatMap Face.handleLetters).length + (Fs.flatMap Face.ends).length + 2

/-- The merge of two faces along a common edge. -/
def mergedFace (V W : Face α κ) (A B C D : List (κ × Bool × Bool)) : Face α κ :=
  ⟨W.handles ++ V.handles, C ++ B ++ (A ++ D)⟩

/-- Conjugation of the letters of the handles of a face by a function of the letters. -/
noncomputable def conjHandles (V : Face α κ) (K : (α → M) → M) (x : α → M) (a : α) : M :=
  open Classical in if a ∈ V.handleLetters then K x * x a * (K x)⁻¹ else x a

/-- The face with a handle for its first edge. -/
def loopFace (F : Face α κ) (e : κ) (B C : List (κ × Bool × Bool)) : Face α κ :=
  ⟨F.handles ++ [(c e, u e)], B ++ C⟩

/-- The values of the letters after making a handle. -/
noncomputable def loopVal (s : κ × Bool × Bool) (B : List (κ × Bool × Bool)) (x : α → M) :
    α → M :=
  open Classical in
  Function.update (Function.update x (c s.1) (sideVal c u x s)) (u s.1)
    (sidesVal c u x B * endVal u x s.1 (!s.2.1) * (endVal u x s.1 s.2.1)⁻¹)

variable {c u}

/-- A conjugation fixes the other letters. -/
theorem conjHandles_of_notMem {V : Face α κ} {K : (α → M) → M} {x : α → M} {a : α}
    (ha : a ∉ V.handleLetters) : conjHandles V K x a = x a := by
  simp [conjHandles, ha]

/-- A conjugation of the letters of handles conjugates their product. -/
theorem handlesVal_conjHandles (V : Face α κ) (K : (α → M) → M) (x : α → M) :
    handlesVal (conjHandles V K x) V.handles = K x * handlesVal x V.handles * (K x)⁻¹ := by
  rw [← handlesVal_conj]
  exact handlesVal_congr fun p hp => by
    have h : ∀ a ∈ [p.1, p.2], a ∈ V.handleLetters := fun a ha => List.mem_flatMap.2 ⟨p, hp, ha⟩
    simp [conjHandles, h]

variable {Fs : List (Face α κ)} {val : α → Γ} {g : ℕ}

/-- A letter of a handle or of a side of a face is a letter. -/
theorem letter_of_mem {F : Face α κ} (hF : F ∈ Fs) :
    (∀ a ∈ F.handleLetters, Letter c u Fs a) ∧
      ∀ s ∈ F.sides, Letter c u Fs (c s.1) ∧ Letter c u Fs (u s.1) := by
  refine ⟨fun a ha => .inl (List.mem_flatMap.2 ⟨F, hF, ha⟩), fun ⟨e, b, d⟩ hs => ?_⟩
  have he := mem_flatMap_ends hF ((F.mem_ends).2 ⟨d, hs⟩)
  exact ⟨.inr ⟨e, b, he, .inl rfl⟩, .inr ⟨e, b, he, .inr rfl⟩⟩

/-- The values of sides lie in a subgroup with those of their letters. -/
theorem sidesVal_mem {S : Subgroup M} {x : α → M} {L : List (κ × Bool × Bool)}
    (h : ∀ s ∈ L, x (c s.1) ∈ S ∧ x (u s.1) ∈ S) : sidesVal c u x L ∈ S := by
  refine list_prod_mem fun y hy => ?_
  obtain ⟨⟨e, b, d⟩, hs, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hc, hu⟩ := h _ hs
  cases b <;> cases d <;>
    simp only [sideVal, endVal, cond_true, cond_false, inv_one, one_mul, mul_one]
  exacts [inv_mem hc, hc, mul_mem (mul_mem hu (inv_mem hc)) (inv_mem hu),
    mul_mem (mul_mem hu hc) (inv_mem hu)]

/-- The products of handles lie in a subgroup with those of their letters. -/
theorem handlesVal_mem {S : Subgroup M} {x : α → M} {H : List (α × α)}
    (h : ∀ p ∈ H, x p.1 ∈ S ∧ x p.2 ∈ S) : handlesVal x H ∈ S := by
  refine list_prod_mem fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  obtain ⟨h1, h2⟩ := h _ hp
  exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)

/-- A cut with one face seen from the other side is one. -/
theorem IsCut.flip_head {V : Face α κ} {rest : List (Face α κ)}
    (h : IsCut c u val g (V :: rest)) : IsCut c u val g (V.flip :: rest) where
  wellFormed := h.wellFormed.of_perm
    (by simp only [List.flatMap_cons]; exact V.handleLetters_flip.append_right _)
    (by simp only [List.flatMap_cons]; exact V.ends_flip.append_right _)
  ne_nil := List.cons_ne_nil _ _
  tree := ⟨h.tree.1.imp_right fun ⟨e, b, hv, hb, hb'⟩ =>
    ⟨e, b, hv, V.ends_flip.mem_iff.2 hb, hb'⟩, h.tree.2⟩
  faceVal_eq_one := by
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · rw [faceVal_flip, h.faceVal_eq_one V (List.mem_cons_self ..)]
      simp
    · exact h.faceVal_eq_one F (List.mem_cons_of_mem _ hF)
  closure_eq_top := by
    refine Eq.trans (congrArg (fun s => Subgroup.closure (val '' s)) (Set.ext fun a => ?_))
      h.closure_eq_top
    simp only [Letter, Set.mem_ofPred_eq, List.flatMap_cons, List.mem_append,
      V.handleLetters_flip.mem_iff, V.ends_flip.mem_iff]
  count := by
    have h1 := h.count
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at h1 ⊢
    rw [V.handleLetters_flip.length_eq, V.ends_flip.length_eq]
    exact h1

section Contract

variable {V W : Face α κ} {pre post : List (Face α κ)} {e : κ} {b d : Bool}
  {A B C D : List (κ × Bool × Bool)}

omit [Group Γ] in
/-- Merging keeps the other ends. -/
theorem ends_contract (hV : V.sides = A ++ (e, b, d) :: B)
    (hW : W.sides = C ++ (e, !b, !d) :: D) :
    ((V :: (pre ++ W :: post)).flatMap Face.ends).Perm
      ((e, b) :: (e, !b) :: (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends) := by
  classical
  refine List.perm_iff_count.2 fun p => ?_
  simp only [List.flatMap_cons, List.flatMap_append, List.count_append, List.count_cons,
    Face.ends, mergedFace, hV, hW, List.map_append, List.map_cons]
  ring

omit [Group Γ] in
/-- Merging keeps the letters of the handles. -/
theorem handleLetters_contract :
    ((V :: (pre ++ W :: post)).flatMap Face.handleLetters).Perm
      ((pre ++ mergedFace V W A B C D :: post).flatMap Face.handleLetters) := by
  classical
  refine List.perm_iff_count.2 fun p => ?_
  simp only [List.flatMap_cons, List.flatMap_append, List.count_append, Face.handleLetters,
    mergedFace]
  ring

omit [Group Γ] in
/-- The merged list is well formed. -/
theorem IsWellFormed.contract (hV : V.sides = A ++ (e, b, d) :: B)
    (hW : W.sides = C ++ (e, !b, !d) :: D) (h : IsWellFormed c u (V :: (pre ++ W :: post))) :
    IsWellFormed c u (pre ++ mergedFace V W A B C D :: post) := by
  have he := ends_contract (pre := pre) (post := post) hV hW
  have hh := handleLetters_contract (V := V) (W := W) (pre := pre) (post := post) (A := A)
    (B := B) (C := C) (D := D)
  have hnd := he.nodup_iff.1 h.nodup_ends
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨hh.nodup_iff.1 h.nodup_handles, hnd.2.2, fun f b' hf => ?_, fun f b' hf => ?_⟩
  · have h1 := he.mem_iff.1
      (h.both_ends f b' (he.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))))
    simp only [List.mem_cons, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | h1
    · obtain rfl : b' = !b := by rw [← hb, Bool.not_not]
      exact absurd hf hnd.2.1
    · obtain rfl : b' = b := by simpa using hb
      exact absurd hf hnd.1.2
    · exact h1
  · simp only [← hh.mem_iff]
    exact h.edge_notMem f b' (he.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))

/-- **Merging two faces along an edge of the tree.** -/
theorem IsCut.contract (hV : V.sides = A ++ (e, b, d) :: B)
    (hW : W.sides = C ++ (e, !b, !d) :: D) (hu : val (u e) = 1)
    (h : IsCut c u val g (V :: (pre ++ W :: post))) :
    IsCut c u (conjHandles V (fun x => sidesVal c u x (C ++ B)) val) g
      (pre ++ mergedFace V W A B C D :: post) := by
  classical
  have he := ends_contract (pre := pre) (post := post) hV hW
  have hh := handleLetters_contract (V := V) (W := W) (pre := pre) (post := post) (A := A)
    (B := B) (C := C) (D := D)
  have hwf := h.wellFormed.contract hV hW
  have hnd := he.nodup_iff.1 h.wellFormed.nodup_ends
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  set K : Γ := sidesVal c u val (C ++ B) with hK
  set val' := conjHandles V (fun x => sidesVal c u x (C ++ B)) val with hval'
  -- the letters of edges and of the other handles keep their values
  have hedge : ∀ f b', (f, b') ∈ (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends →
      val' (c f) = val (c f) ∧ val' (u f) = val (u f) := fun f b' hf => by
    have := h.wellFormed.edge_notMem f b'
      (he.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))
    simp only [List.flatMap_cons, List.mem_append, not_or] at this
    exact ⟨conjHandles_of_notMem this.1.1, conjHandles_of_notMem this.2.1⟩
  have hother : ∀ F ∈ pre ++ W :: post, ∀ a ∈ F.handleLetters, val' a = val a := fun F hF a ha =>
    conjHandles_of_notMem fun haV => by
      have := h.wellFormed.nodup_handles
      rw [List.flatMap_cons, List.nodup_append] at this
      exact this.2.2 a haV a (List.mem_flatMap.2 ⟨F, hF, ha⟩) rfl
  have hsides : ∀ L : List (κ × Bool × Bool),
      (∀ s ∈ L, (s.1, s.2.1) ∈ (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends) →
      sidesVal c u val' L = sidesVal c u val L :=
    fun L hL => sidesVal_congr fun s hs => hedge s.1 s.2.1 (hL s hs)
  have hmem : ∀ s ∈ (mergedFace V W A B C D).sides,
      (s.1, s.2.1) ∈ (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends := fun s hs =>
    List.mem_flatMap.2 ⟨mergedFace V W A B C D, by simp, (Face.mem_ends _).2 ⟨_, hs⟩⟩
  have hkeep : ∀ F ∈ pre ++ post, faceVal c u val' F = 1 := fun F hF => by
    have hF1 : F ∈ pre ++ W :: post := by
      rcases List.mem_append.1 hF with h' | h'
      exacts [List.mem_append_left _ h', List.mem_append_right _ (List.mem_cons_of_mem _ h')]
    have hF2 : F ∈ pre ++ mergedFace V W A B C D :: post := by
      rcases List.mem_append.1 hF with h' | h'
      exacts [List.mem_append_left _ h', List.mem_append_right _ (List.mem_cons_of_mem _ h')]
    rw [faceVal, hsides F.sides fun s hs => mem_flatMap_ends hF2 ((Face.mem_ends _).2 ⟨_, hs⟩),
      handlesVal_congr (y := val) fun p hp =>
        ⟨hother F hF1 _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
          hother F hF1 _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩]
    exact h.faceVal_eq_one F (List.mem_cons_of_mem _ hF1)
  refine ⟨hwf, by simp, ?_, ?_, ?_, ?_⟩
  · refine h.tree.2.replace (e₀ := e) (b₀ := b) ?_ ?_ ?_
    · rintro ⟨f, b'⟩ hf hne
      obtain ⟨d', hd'⟩ := (Face.mem_ends _).1 hf
      rw [hW] at hd'
      refine (Face.mem_ends _).2 ⟨d', ?_⟩
      simp only [mergedFace, List.mem_append, List.mem_cons, Prod.mk.injEq] at hd' ⊢
      rcases hd' with hd' | ⟨rfl, -⟩ | hd'
      exacts [.inl (.inl hd'), absurd rfl hne, .inr (.inr hd')]
    · have := h.wellFormed.nodup_ends
      rw [List.flatMap_cons, List.nodup_append] at this
      exact fun h' => this.2.2 (e, b) ((Face.mem_ends _).2 ⟨d, by simp [hV]⟩) _ h' rfl
    · intro f b' hf hv
      have hne := h.wellFormed.edge_notMem f b'
        (by rw [List.flatMap_cons]; exact List.mem_append_right _ hf)
      simp only [List.flatMap_cons, List.mem_append, not_or] at hne
      rw [hval', conjHandles_of_notMem hne.2.1]
      exact hv
  · intro F hF
    rcases List.mem_append.1 hF with hF' | hF'
    swap
    rcases List.mem_cons.1 hF' with rfl | hF''
    · -- the merged face
      have hVr := h.faceVal_eq_one V (by simp)
      have hWr := h.faceVal_eq_one W (by simp)
      have hHW : handlesVal val' W.handles = handlesVal val W.handles :=
        handlesVal_congr fun p hp =>
          ⟨hother W (by simp) _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
            hother W (by simp) _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩
      rw [faceVal, mergedFace, handlesVal_append, hHW, hval', handlesVal_conjHandles, ← hval',
        hsides (C ++ B ++ (A ++ D)) hmem]
      simp only [faceVal, hV, hW, sidesVal_append, sidesVal_cons, sideVal] at hVr hWr ⊢
      have hb : endVal u val e b = 1 ∧ endVal u val e (!b) = 1 := by
        cases b <;> simp [endVal, hu]
      rw [hb.1] at hVr
      rw [hb.2] at hWr
      simp only [one_mul, inv_one, mul_one] at hVr hWr
      have hz : ∀ z : Γ, (bif !d then z else z⁻¹) = (bif d then z else z⁻¹)⁻¹ := fun z => by
        cases d <;> simp
      rw [hz] at hWr
      generalize (bif d then val (c e) else (val (c e))⁻¹) = z at hVr hWr
      generalize handlesVal val V.handles = HV at hVr ⊢
      generalize handlesVal val W.handles = HW at hWr ⊢
      generalize sidesVal c u val A = a' at hVr ⊢
      generalize sidesVal c u val B = b' at hVr ⊢
      generalize sidesVal c u val C = c' at hWr ⊢
      generalize sidesVal c u val D = d' at hWr ⊢
      have hz' : z⁻¹ = b' * HV * a' := by
        rw [inv_eq_iff_mul_eq_one]
        calc z * (b' * HV * a') = (HV * a')⁻¹ * (HV * (a' * (z * b'))) * (HV * a') := by group
          _ = 1 := by rw [hVr]; group
      rw [hz'] at hWr
      simpa [mul_assoc] using hWr
    · exact hkeep F (List.mem_append_right _ hF'')
    · exact hkeep F (List.mem_append_left _ hF')
  · set S := Subgroup.closure
      (val' '' {a | Letter c u (pre ++ mergedFace V W A B C D :: post) a}) with hS
    have hl : ∀ a, Letter c u (pre ++ mergedFace V W A B C D :: post) a → val' a ∈ S := fun a ha =>
      Subgroup.subset_closure ⟨a, ha, rfl⟩
    have hKS : K ∈ S := by
      rw [hK, ← hsides _ fun s hs => hmem s (by simp [mergedFace] at hs ⊢; tauto)]
      exact sidesVal_mem fun s hs => by
        have := (letter_of_mem (c := c) (u := u) (F := mergedFace V W A B C D)
          (Fs := pre ++ mergedFace V W A B C D :: post) (by simp)).2 s
            (by simp [mergedFace] at hs ⊢; tauto)
        exact ⟨hl _ this.1, hl _ this.2⟩
    have hhand : ∀ a ∈ (V :: (pre ++ W :: post)).flatMap Face.handleLetters, val a ∈ S := by
      intro a ha
      have ha' := hl a (.inl (hh.mem_iff.1 ha))
      by_cases haV : a ∈ V.handleLetters
      · rw [hval', conjHandles, if_pos haV, ← hK] at ha'
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hKS) ha') hKS
      · rwa [hval', conjHandles_of_notMem haV] at ha'
    have hce : val (c e) ∈ S := by
      have hVr := h.faceVal_eq_one V (by simp)
      simp only [faceVal, hV, sidesVal_append, sidesVal_cons, sideVal] at hVr
      have hb : endVal u val e b = 1 := by cases b <;> simp [endVal, hu]
      simp only [hb, one_mul, inv_one, mul_one] at hVr
      have hAB : ∀ L, (∀ s ∈ L, s ∈ (mergedFace V W A B C D).sides) → sidesVal c u val L ∈ S :=
        fun L hL => by
          rw [← hsides _ fun s hs => hmem s (hL s hs)]
          exact sidesVal_mem fun s hs => by
            have := (letter_of_mem (c := c) (u := u) (F := mergedFace V W A B C D)
              (Fs := pre ++ mergedFace V W A B C D :: post) (by simp)).2 s (hL s hs)
            exact ⟨hl _ this.1, hl _ this.2⟩
      have hA := hAB A fun s hs => by simp [mergedFace, hs]
      have hB := hAB B fun s hs => by simp [mergedFace, hs]
      have hHV : handlesVal val V.handles ∈ S := handlesVal_mem fun p hp =>
        ⟨hhand _ (List.mem_flatMap.2 ⟨V, by simp, List.mem_flatMap.2 ⟨p, hp, by simp⟩⟩),
          hhand _ (List.mem_flatMap.2 ⟨V, by simp, List.mem_flatMap.2 ⟨p, hp, by simp⟩⟩)⟩
      have hz : (bif d then val (c e) else (val (c e))⁻¹) ∈ S := by
        generalize (bif d then val (c e) else (val (c e))⁻¹) = z at hVr
        generalize handlesVal val V.handles = HV at hVr hHV
        generalize sidesVal c u val A = a' at hVr hA
        generalize sidesVal c u val B = b' at hVr hB
        have : z = (HV * a')⁻¹ * (HV * (a' * (z * b'))) * b'⁻¹ := by group
        rw [this, hVr, mul_one]
        exact mul_mem (inv_mem (mul_mem hHV hA)) (inv_mem hB)
      cases d
      · simpa using inv_mem hz
      · exact hz
    refine top_le_iff.1 (h.closure_eq_top ▸ (Subgroup.closure_le _).2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with ha | ⟨f, b', hf, ha⟩
    · exact hhand a ha
    · have hf' := he.mem_iff.1 hf
      simp only [List.mem_cons, Prod.mk.injEq] at hf'
      by_cases hfe : f = e
      · subst hfe
        rcases ha with rfl | rfl
        exacts [hce, hu ▸ one_mem S]
      · replace hf' := (hf'.resolve_left (by simp [hfe])).resolve_left (by simp [hfe])
        rcases ha with rfl | rfl
        · exact (hedge f b' hf').1 ▸ hl _ (.inr ⟨f, b', hf', .inl rfl⟩)
        · exact (hedge f b' hf').2 ▸ hl _ (.inr ⟨f, b', hf', .inr rfl⟩)
  · have h1 := h.count
    rw [hh.length_eq, he.length_eq] at h1
    simp only [List.length_cons, List.length_append] at h1 ⊢
    omega

end Contract

section Loop

variable (hinj : Function.Injective (Sum.elim c u))
variable {F : Face α κ} {e : κ} {b d : Bool} {B C : List (κ × Bool × Bool)}

include hinj in
/-- **An edge from a face to itself becomes a handle.** -/
theorem IsCut.loop (hF : F.sides = (e, b, d) :: (B ++ (e, !b, !d) :: C))
    (h : IsCut c u val g [F]) :
    IsCut c u (loopVal c u (e, b, d) B val) g [loopFace c u F e B C] := by
  classical
  set val' := loopVal c u (e, b, d) B val with hval'
  have hce : c e ≠ u e := c_ne_u hinj e e
  have hends : F.ends.Perm ((e, b) :: (e, !b) :: (loopFace c u F e B C).ends) := by
    refine List.perm_iff_count.2 fun p => ?_
    simp only [Face.ends, loopFace, hF, List.map_append, List.map_cons, List.count_append,
      List.count_cons]
    ring
  have hfl : [F].flatMap Face.ends = F.ends := by simp
  have hfh : [F].flatMap Face.handleLetters = F.handleLetters := by simp
  have hnd := hends.nodup_iff.1 (hfl ▸ h.wellFormed.nodup_ends)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hne : ∀ f b', (f, b') ∈ (loopFace c u F e B C).ends → f ≠ e := by
    rintro f b' hf rfl
    cases b <;> cases b' <;> simp_all
  have hhl : (loopFace c u F e B C).handleLetters = F.handleLetters ++ [c e, u e] := by
    simp [Face.handleLetters, loopFace]
  have hmeme : (e, b) ∈ [F].flatMap Face.ends := by
    rw [hfl, hends.mem_iff]
    simp
  obtain ⟨hc0, hu0⟩ := h.wellFormed.edge_notMem e b hmeme
  rw [hfh] at hc0 hu0
  have hkeep : ∀ a, a ≠ c e → a ≠ u e → val' a = val a := fun a h1 h2 => by
    simp [hval', loopVal, h1, h2]
  have hkeepH : ∀ a ∈ F.handleLetters, val' a = val a := fun a ha =>
    hkeep a (fun h' => hc0 (h' ▸ ha)) fun h' => hu0 (h' ▸ ha)
  have hkeepS : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ (loopFace c u F e B C).sides) →
      sidesVal c u val' L = sidesVal c u val L := fun L hL =>
    sidesVal_congr fun s hs => by
      have hs' := hne s.1 s.2.1 ((Face.mem_ends _).2 ⟨_, hL s hs⟩)
      exact ⟨hkeep _ (fun h' => hs' ((c_inj hinj).1 h')) (c_ne_u hinj _ _),
        hkeep _ (c_ne_u hinj _ _).symm fun h' => hs' ((u_inj hinj).1 h')⟩
  have hvc : val' (c e) = sideVal c u val (e, b, d) := by simp [hval', loopVal, hce]
  have hvu : val' (u e) =
      sidesVal c u val B * endVal u val e (!b) * (endVal u val e b)⁻¹ := by
    simp [hval', loopVal]
  refine ⟨⟨?_, by simpa using hnd.2.2, ?_, ?_⟩, by simp, ⟨.inl rfl, trivial⟩, ?_, ?_, ?_⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hhl]
    refine List.nodup_append.2 ⟨hfh ▸ h.wellFormed.nodup_handles, by simp [hce], ?_⟩
    intro a ha a' ha' he'
    subst he'
    rcases List.mem_pair.1 ha' with rfl | rfl
    exacts [hc0 ha, hu0 ha]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    intro f b' hf
    have h1 := hends.mem_iff.1 (hfl ▸ h.wellFormed.both_ends f b'
      (hfl ▸ hends.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))))
    simp only [List.mem_cons, Prod.mk.injEq] at h1
    exact (h1.resolve_left fun h' => hne f b' hf h'.1).resolve_left fun h' => hne f b' hf h'.1
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hhl]
    intro f b' hf
    obtain ⟨h1, h2⟩ := h.wellFormed.edge_notMem f b'
      (hfl ▸ hends.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))
    rw [hfh] at h1 h2
    have hf' := hne f b' hf
    simp only [List.mem_append, List.mem_pair, not_or]
    exact ⟨⟨h1, fun h' => hf' ((c_inj hinj).1 h'), c_ne_u hinj _ _⟩,
      ⟨h2, (c_ne_u hinj _ _).symm, fun h' => hf' ((u_inj hinj).1 h')⟩⟩
  · intro F' hF'
    obtain rfl := List.mem_singleton.1 hF'
    have hr := h.faceVal_eq_one F (by simp)
    have hH : handlesVal val' F.handles = handlesVal val F.handles := handlesVal_congr fun p hp =>
      ⟨hkeepH _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
        hkeepH _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩
    have hz : ∀ z : Γ, (bif !d then z else z⁻¹) = (bif d then z else z⁻¹)⁻¹ := fun z => by
      cases d <;> simp
    rw [faceVal, loopFace, handlesVal_append, hH,
      hkeepS (B ++ C) fun s hs => hs, sidesVal_append]
    simp only [faceVal, hF, sidesVal_cons, sidesVal_append, sideVal, hz] at hr
    simp only [handlesVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      handleVal, hvc, hvu, sideVal]
    rw [← hr]
    simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
    rfl
  · set S := Subgroup.closure (val' '' {a | Letter c u [loopFace c u F e B C] a}) with hS
    have hl : ∀ a, Letter c u [loopFace c u F e B C] a → val' a ∈ S := fun a ha =>
      Subgroup.subset_closure ⟨a, ha, rfl⟩
    have hB : sidesVal c u val B ∈ S := by
      rw [← hkeepS B fun s hs => by simp [loopFace, hs]]
      exact sidesVal_mem fun s hs => by
        have := (letter_of_mem (c := c) (u := u) (F := loopFace c u F e B C)
          (Fs := [loopFace c u F e B C]) (by simp)).2 s (by simp [loopFace, hs])
        exact ⟨hl _ this.1, hl _ this.2⟩
    have hXe : sideVal c u val (e, b, d) ∈ S := hvc ▸ hl _ (.inl (by simp [hhl]))
    have hYe : sidesVal c u val B * endVal u val e (!b) * (endVal u val e b)⁻¹ ∈ S :=
      hvu ▸ hl _ (.inl (by simp [hhl]))
    have hu' : val (u e) ∈ S := by
      have := mul_mem (inv_mem hB) hYe
      cases b
      · simpa [endVal, mul_assoc] using this
      · simpa [endVal, mul_assoc] using inv_mem this
    have hc' : val (c e) ∈ S := by
      have h0 : endVal u val e b ∈ S := by
        cases b
        exacts [one_mem S, hu']
      have := mul_mem (mul_mem (inv_mem h0) hXe) h0
      simp only [sideVal, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
      cases d
      · simpa using inv_mem this
      · exact this
    refine top_le_iff.1 (h.closure_eq_top ▸ (Subgroup.closure_le _).2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with ha | ⟨f, b', hf, ha⟩
    · rw [hfh] at ha
      exact hkeepH a ha ▸ hl a (.inl (by simp [hhl, ha]))
    · by_cases hfe : f = e
      · subst hfe
        rcases ha with rfl | rfl
        exacts [hc', hu']
      · have hf' := hends.mem_iff.1 (hfl ▸ hf)
        simp only [List.mem_cons, Prod.mk.injEq] at hf'
        replace hf' := (hf'.resolve_left (by simp [hfe])).resolve_left (by simp [hfe])
        rcases ha with rfl | rfl
        · exact (hkeep _ (fun h' => hfe ((c_inj hinj).1 h')) (c_ne_u hinj _ _)) ▸
            hl _ (.inr ⟨f, b', by simpa using hf', .inl rfl⟩)
        · exact (hkeep _ (c_ne_u hinj _ _).symm fun h' => hfe ((u_inj hinj).1 h')) ▸
            hl _ (.inr ⟨f, b', by simpa using hf', .inr rfl⟩)
  · have h1 := h.count
    have h2 := hends.length_eq
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil, hhl, List.length_append] at h1 h2 ⊢
    omega

open Classical in
/-- **An edge from a face to itself runs through it in opposite directions.** -/
theorem IsCut.opposite {a' b' : Fin g → Γ} (hab : SU2Rep.IsStandardGenerators a' b') {d' : Bool}
    (hF : F.sides = (e, b, d) :: (B ++ (e, !b, d') :: C)) (h : IsCut c u val g [F]) :
    d' = !d := by
  by_contra hd
  obtain rfl : d' = d := by cases d <;> cases d' <;> simp_all
  -- a homomorphism onto a space of dimension `2 g`
  let z : Fin g ⊕ Fin g → Multiplicative (Fin g ⊕ Fin g → ℚ) :=
    fun i => Multiplicative.ofAdd (Pi.single i 1)
  obtain ⟨φ, hφ⟩ := hab.exists_hom z (by
    rw [SU2Rep.map_commutatorProd]
    simp only [SU2Rep.commutatorProd]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy) |>.imp fun i hi =>
      And.intro trivial hi.symm
    simp)
  let w : α → Fin g ⊕ Fin g → ℚ := fun a => Multiplicative.toAdd (φ (val a))
  -- the edges and the letters other than the loop along the first edge
  let E : Finset κ := (F.ends.map Prod.fst).toFinset
  let T : Finset (Fin g ⊕ Fin g → ℚ) := F.handleLetters.toFinset.image w ∪
    ((E.erase e).image fun f => w (c f)) ∪ E.image fun f => w (u f)
  have hfl : [F].flatMap Face.ends = F.ends := by simp
  have hnd : F.ends.Nodup := hfl ▸ h.wellFormed.nodup_ends
  have hE : ∀ {f b}, (f, b) ∈ F.ends → f ∈ E := fun hf =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨_, hf, rfl⟩)
  have heE : e ∈ E := hE ((Face.mem_ends _).2 (⟨d', by simp [hF]⟩ : ∃ d, (e, b, d) ∈ F.sides))
  have hcard : T.card < 2 * g := by
    have hprod : E ×ˢ (Finset.univ : Finset Bool) = F.ends.toFinset := by
      ext ⟨f, b''⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true, List.mem_toFinset]
      refine ⟨fun hf => ?_, hE⟩
      obtain ⟨⟨f', c'⟩, hf', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      have := hfl ▸ h.wellFormed.both_ends f' c' (hfl ▸ hf')
      rcases Bool.eq_or_eq_not b'' c' with rfl | rfl
      exacts [hf', this]
    have h1 : E.card * 2 = F.ends.length := by
      rw [← List.toFinset_card_of_nodup hnd, ← hprod, Finset.card_product]
      simp
    have h2 : T.card ≤ F.handleLetters.length + (E.card - 1) + E.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans (List.toFinset_card_le _))
          (Finset.card_image_le.trans_eq (Finset.card_erase_of_mem heE)))) Finset.card_image_le)
    have h3 := h.count
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil] at h3
    have := Finset.card_pos.2 ⟨e, heE⟩
    omega
  -- the relation puts the last loop in their span
  set S := Submodule.span ℚ (T : Set (Fin g ⊕ Fin g → ℚ)) with hS
  have hmemS : ∀ f ∈ E, f ≠ e → w (c f) ∈ S := fun f hf hfe => Submodule.subset_span (by
    simp only [T, Finset.coe_union, Set.mem_union, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_erase]
    exact .inl (.inr ⟨f, ⟨hfe, hf⟩, rfl⟩))
  have hside : ∀ s : κ × Bool × Bool, Multiplicative.toAdd (φ (sideVal c u val s)) =
      (bif s.2.2 then (1 : ℚ) else -1) • w (c s.1) := by
    rintro ⟨f, b'', d''⟩
    cases d'' <;> cases b'' <;> simp [sideVal, endVal, w]
  have hsum : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s.1 ∈ E ∧ s.1 ≠ e) →
      Multiplicative.toAdd (φ (sidesVal c u val L)) ∈ S := by
    intro L hL
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [sidesVal_cons, map_mul, toAdd_mul, hside]
      exact S.add_mem (S.smul_mem _ (hmemS _ (hL s (by simp)).1 (hL s (by simp)).2))
        (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))
  have hhand : Multiplicative.toAdd (φ (handlesVal val F.handles)) = 0 := by
    rw [map_handlesVal, handlesVal]
    rw [show (List.map (handleVal fun a => φ (val a)) F.handles).prod = 1 from
      List.prod_eq_one fun y hy => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
        simp [handleVal], toAdd_one]
  have hce : w (c e) ∈ S := by
    have hr := congrArg (fun y => Multiplicative.toAdd (φ y)) (h.faceVal_eq_one F (by simp))
    simp only [faceVal, hF, sidesVal_cons, sidesVal_append, map_mul, toAdd_mul, map_one,
      toAdd_one, hhand, hside, zero_add] at hr
    have hBC : ∀ s ∈ B ++ C, s.1 ∈ E ∧ s.1 ≠ e := by
      intro s hs
      have hs' : (s.1, s.2.1) ∈ F.ends := (Face.mem_ends _).2 ⟨s.2.2, by
        rw [hF]
        simp at hs ⊢
        tauto⟩
      refine ⟨hE hs', fun hse => ?_⟩
      have hnd' := hnd
      simp only [Face.ends, hF, List.map_cons, List.map_append, List.nodup_cons,
        List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq, List.nodup_append] at hnd'
      obtain ⟨s1, s2, s3⟩ := s
      obtain rfl : s1 = e := hse
      rcases Bool.eq_or_eq_not s2 b with rfl | rfl <;> simp at hs <;> rcases hs with hs | hs
      · exact hnd'.1 (.inl ⟨_, hs, rfl, rfl⟩)
      · exact hnd'.1 (.inr (.inr ⟨_, hs, rfl, rfl⟩))
      · exact hnd'.2.2.2 _ ⟨_, hs, rfl⟩ _ (.inl rfl) rfl
      · exact hnd'.2.2.1.1 ⟨_, hs, rfl, rfl⟩
    have h2 : (2 * (bif d' then (1 : ℚ) else -1)) • w (c e) ∈ S := by
      have := S.neg_mem (S.add_mem (hsum B fun s hs => hBC s (by simp [hs]))
        (hsum C fun s hs => hBC s (by simp [hs])))
      refine (congrArg (· ∈ S) ?_).mp this
      rw [two_mul, add_smul]
      linear_combination (norm := module) -hr
    have := S.smul_mem (2 * (bif d' then (1 : ℚ) else -1))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ (by cases d' <;> norm_num), one_smul] at this
  -- so they span everything
  have hall : ∀ y, Multiplicative.toAdd (φ y) ∈ S := by
    intro y
    induction (h.closure_eq_top ▸ Subgroup.mem_top y :
      y ∈ Subgroup.closure (val '' {a | Letter c u [F] a})) using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show w a ∈ S
      rcases ha with ha | ⟨f, b'', hf, rfl | rfl⟩
      · exact Submodule.subset_span (by simp [T]; exact .inl ⟨a, by simpa using ha, rfl⟩)
      · by_cases hfe : f = e
        · exact hfe ▸ hce
        · exact hmemS f (hE (hfl ▸ hf)) hfe
      · exact Submodule.subset_span (by simp [T]; exact .inr (.inr ⟨f, hE (hfl ▸ hf), rfl⟩))
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, toAdd_mul]; exact S.add_mem hx hy
    | inv x _ hx => rw [map_inv, toAdd_inv]; exact S.neg_mem hx
  have htop : S = ⊤ := by
    refine top_le_iff.1 ((Pi.basisFun ℚ (Fin g ⊕ Fin g)).span_eq ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have := hall (Sum.elim a' b' i)
    have hi := hφ (FreeGroup.of i)
    simp only [FreeGroup.lift_apply_of] at hi
    rw [hi] at this
    simpa [z] using this
  have := finrank_span_finset_le_card (R := ℚ) T
  rw [Set.finrank, ← hS, htop, finrank_top, Module.finrank_fintype_fun_eq_card] at this
  simp at this
  omega

end Loop

end ConjectureProofs.SymplecticVolume
