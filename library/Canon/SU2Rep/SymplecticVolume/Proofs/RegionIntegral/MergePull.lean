/-
The functions of the letters after the contraction of an edge.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Contract

/-!
# Functions of the letters after a contraction

An admissible function of the letters of faces, read through the substitution of a contraction, is
an admissible function of the letters of the contracted faces, with the same values at the cuts.

## Main statements

* `ConjectureProofs.SymplecticVolume.mergePull_val`: the values at the cuts.
* `ConjectureProofs.SymplecticVolume.IsAdmissible.comp_mergePull`: admissibility.
-/

open Function

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {α κ G Γ : Type*} [Group G] [Group Γ] {c u : κ → α} {V W : Face α κ}
  {A B C D : List (κ × Bool × Bool)} {e : κ} {b d : Bool} {pre post : List (Face α κ)}
  (hinj : Injective (Sum.elim c u)) (hV : V.sides = A ++ (e, b, d) :: B)
  (hW : W.sides = C ++ (e, !b, !d) :: D)
  (hwf : IsWellFormed c u (V :: (pre ++ W :: post)))

include hinj hV hW hwf in
omit [Group Γ] in
/-- The loop along the edge in terms of the letters after the contraction. -/
theorem mergePull_one_apply_c (x : α → G) :
    (bif d then mergePull c u V A B C e d 1 x (c e) else (mergePull c u V A B C e d 1 x (c e))⁻¹) =
      (sidesVal c u x B *
        ((sidesVal c u x (C ++ B))⁻¹ * handlesVal x V.handles * sidesVal c u x (C ++ B)) *
          sidesVal c u x A)⁻¹ := by
  classical
  have hside : ∀ s ∈ C ++ B ++ (A ++ D),
      s.1 ≠ e ∧ (c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) :=
    fun s hs => side_merged (pre := pre) (post := post) hV hW hwf hs
  have he := edge_notMem_handleLetters hV hwf (F := V) List.mem_cons_self
  have hL : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ C ++ B ++ (A ++ D)) →
      sidesVal c u (update x (c e) 1) L = sidesVal c u x L ∧
      sidesVal c u (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) (update x (c e) 1)) L =
        sidesVal c u x L := fun L hL => by
    have h1 := (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) x (1 : G)).1
    exact ⟨h1, by rw [sidesVal_conjHandles (fun s hs => (hside s (hL s hs)).2), h1]⟩
  rw [mergePull_apply_c hinj, mul_one, mergeFactor, handlesVal_conjHandles, inv_inv,
    handlesVal_update he.1, (hL A fun s hs => by simp [hs]).2, (hL B fun s hs => by simp [hs]).2,
    (hL (C ++ B) fun s hs => List.mem_append_left _ hs).1]

omit [Group G] [Group Γ] in
include hV hW in
/-- A letter before the contraction is a letter after it or one of the two of the edge. -/
theorem letter_contract {a : α} (ha : Letter c u (V :: (pre ++ W :: post)) a) (hc : a ≠ c e)
    (hu : a ≠ u e) : Letter c u (pre ++ mergedFace V W A B C D :: post) a := by
  rcases ha with ha | ⟨f, b', hf, ha⟩
  · exact .inl (handleLetters_contract.mem_iff.1 ha)
  · have hf' := (ends_contract (pre := pre) (post := post) hV hW).mem_iff.1 hf
    have hfe : f ≠ e := by
      rintro rfl
      rcases ha with rfl | rfl
      exacts [hc rfl, hu rfl]
    simp only [List.mem_cons, Prod.mk.injEq] at hf'
    exact .inr ⟨f, b', (hf'.resolve_left (by simp [hfe])).resolve_left (by simp [hfe]), ha⟩

include hinj hV hW hwf in
omit [Group Γ] in
/-- The letters before the contraction only see the letters after it. -/
theorem mergePull_congr {x y : α → G}
    (h : ∀ a, Letter c u (pre ++ mergedFace V W A B C D :: post) a → x a = y a) {a : α}
    (ha : Letter c u (V :: (pre ++ W :: post)) a) :
    mergePull c u V A B C e d 1 x a = mergePull c u V A B C e d 1 y a := by
  have hmem : mergedFace V W A B C D ∈ pre ++ mergedFace V W A B C D :: post := by simp
  have hs : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ (mergedFace V W A B C D).sides) →
      sidesVal c u x L = sidesVal c u y L := fun L hL => sidesVal_congr fun s hs' =>
    ⟨h _ ((letter_of_mem hmem).2 s (hL s hs')).1, h _ ((letter_of_mem hmem).2 s (hL s hs')).2⟩
  have hK := hs (C ++ B) fun s hs' => List.mem_append_left _ hs'
  by_cases hu : a = u e
  · subst hu
    simp [mergePull]
  by_cases hc : a = c e
  · subst hc
    have hH : handlesVal x V.handles = handlesVal y V.handles := handlesVal_congr fun p hp =>
      ⟨h _ ((letter_of_mem hmem).1 _ (List.mem_flatMap.2 ⟨p, List.mem_append_right _ hp, by simp⟩)),
        h _ ((letter_of_mem hmem).1 _
          (List.mem_flatMap.2 ⟨p, List.mem_append_right _ hp, by simp⟩))⟩
    have h1 := mergePull_one_apply_c hinj hV hW hwf x
    rw [hK, hH, hs A fun s hs' => by simp [mergedFace, hs'],
      hs B fun s hs' => by simp [mergedFace, hs'],
      ← mergePull_one_apply_c hinj hV hW hwf y] at h1
    cases d <;> simpa using h1
  rw [mergePull_apply hinj hV hW hwf hc hu, mergePull_apply hinj hV hW hwf hc hu]
  simp only [conjHandles, hK, h a (letter_contract hV hW ha hc hu)]

include hinj in
omit [Group G] in
/-- **The values of the letters before the contraction** come back from those after it. -/
theorem mergePull_val {val : α → Γ} {g : ℕ} (hV : V.sides = A ++ (e, b, d) :: B)
    (hW : W.sides = C ++ (e, !b, !d) :: D) (hu : val (u e) = 1)
    (h : IsCut c u val g (V :: (pre ++ W :: post))) (a : α) :
    mergePull c u V A B C e d 1
      (conjHandles V (fun x => sidesVal c u x (C ++ B)) val) a = val a := by
  classical
  have hwf := h.wellFormed
  set K : (α → Γ) → Γ := fun x => sidesVal c u x (C ++ B) with hK
  have hside : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ C ++ B ++ (A ++ D)) →
      sidesVal c u (conjHandles V K val) L = sidesVal c u val L := fun L hL =>
    sidesVal_conjHandles (fun s hs =>
      (side_merged (pre := pre) (post := post) hV hW hwf (hL s hs)).2) val
  have hKK : sidesVal c u (conjHandles V K val) (C ++ B) = K val :=
    hside _ fun s hs => List.mem_append_left _ hs
  by_cases hau : a = u e
  · subst hau
    rw [mergePull_apply_u, hu]
  by_cases hac : a = c e
  · subst hac
    have h1 := mergePull_one_apply_c hinj hV hW hwf (conjHandles V K val)
    rw [hKK, handlesVal_conjHandles, hside A fun s hs => by simp [hs],
      hside B fun s hs => by simp [hs]] at h1
    have hr := h.faceVal_eq_one V List.mem_cons_self
    simp only [faceVal, hV, sidesVal_append, sidesVal_cons, sideVal] at hr
    have hb : endVal u val e b = 1 := by cases b <;> simp [endVal, hu]
    simp only [hb, one_mul, inv_one, mul_one] at hr
    have h2 : (bif d then val (c e) else (val (c e))⁻¹) =
        (sidesVal c u val B * handlesVal val V.handles * sidesVal c u val A)⁻¹ := by
      generalize (bif d then val (c e) else (val (c e))⁻¹) = z at hr ⊢
      generalize handlesVal val V.handles = h' at hr ⊢
      generalize sidesVal c u val A = a' at hr ⊢
      generalize sidesVal c u val B = b' at hr ⊢
      have : z = (h' * a')⁻¹ * (h' * (a' * (z * b'))) * b'⁻¹ := by group
      rw [this, hr]
      group
    have h3 : ∀ w v : Γ, (bif d then w else w⁻¹) = (bif d then v else v⁻¹) → w = v := fun w v => by
      cases d <;> simp
    refine h3 _ _ (h1.trans ?_)
    rw [h2]
    simp only [hK]
    group
  rw [mergePull_apply hinj hV hW hwf hac hau, conjHandles]
  split_ifs with ha
  · rw [hKK, conjHandles, if_pos ha]
    group
  · exact conjHandles_of_notMem ha

include hinj hV hW hwf in
omit [Group Γ] in
open Classical in
/-- The conjugation after the contraction at a letter of a handle. -/
theorem mergePull_gauge_handle {F : Face α κ}
    (hF : F ∈ pre ++ mergedFace V W A B C D :: post) (k : G)
    (x : α → G) {a : α} (hc : a ≠ c e) (hu : a ≠ u e)
    (ha : a ∈ (V :: (pre ++ W :: post)).flatMap Face.handleLetters) :
    mergePull c u V A B C e d 1 (gauge c u F k x) a =
      if F = mergedFace V W A B C D then
        gauge c u V k (gauge c u W k (mergePull c u V A B C e d 1 x)) a
      else gauge c u F k (mergePull c u V A B C e d 1 x) a := by
  set M := mergedFace V W A B C D with hM
  have hwf1 := hwf.contract hV hW
  have hMmem : M ∈ pre ++ M :: post := by simp
  have hWL : W ∈ V :: (pre ++ W :: post) := by simp
  have hVL : V ∈ V :: (pre ++ W :: post) := List.mem_cons_self
  have hFL : F ≠ M → F ∈ V :: (pre ++ W :: post) := fun hne => by
    simp only [List.mem_append, List.mem_cons] at hF ⊢
    rcases hF with h | h | h
    exacts [.inr (.inl h), absurd h hne, .inr (.inr (.inr h))]
  have hbV : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
  have hWV : W ≠ V := fun h => by
    have := hwf.nodup_ends
    rw [List.flatMap_cons, List.nodup_append] at this
    exact this.2.2 (e, b) hbV (e, b) (List.mem_flatMap.2 ⟨W, by simp, h ▸ hbV⟩) rfl
  have hFe : F ≠ M → ∀ b', (e, b') ∉ F.ends := fun hne b' h' => by
    refine ne_of_mem_contract (D := D) hV hW hwf (b' := b') ?_ rfl
    exact mem_flatMap_ends hF h'
  set q : G := if F = M then k else 1 with hq
  have hq' : (if M = F then k else 1) = q := by
    simp only [hq, eq_comm (a := M)]
  have hsides : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ M.sides) →
      sidesVal c u (gauge c u F k x) L = q * sidesVal c u x L * q⁻¹ := fun L hL => by
    rw [hwf1.sidesVal_gauge hinj hF hMmem k x hL, hq']
  have hK := hsides (C ++ B) fun s hs => List.mem_append_left _ hs
  have hpull : ∀ y : α → G, mergePull c u V A B C e d 1 y a =
      conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) y a := fun y =>
    mergePull_apply hinj hV hW hwf hc hu 1 y
  obtain ⟨F₀, hF₀, ha₀⟩ := List.mem_flatMap.1 ha
  by_cases haV : a ∈ V.handleLetters
  · have haM : a ∈ M.handleLetters := by
      simp only [hM, mergedFace, Face.handleLetters, List.flatMap_append]
      exact List.mem_append_right _ haV
    have hgx := hwf1.gauge_apply_handle hF hMmem k x haM
    rw [hq'] at hgx
    have hy : mergePull c u V A B C e d 1 (gauge c u F k x) a =
        q * mergePull c u V A B C e d 1 x a * q⁻¹ := by
      rw [hpull, hpull]
      simp only [conjHandles, if_pos haV, hK, hgx, inv_inv]
      group
    rw [hy]
    simp only [hq]
    split_ifs with hFM
    · rw [hwf.gauge_apply_handle hVL hVL k _ haV, hwf.gauge_apply_handle hWL hVL k _ haV,
        if_pos rfl, if_neg (Ne.symm hWV)]
      group
    · rw [hwf.gauge_apply_handle (hFL hFM) hVL k _ haV]
      have : V ≠ F := fun h => hFe hFM b (h ▸ hbV)
      rw [if_neg this]
  · rw [hpull, conjHandles_of_notMem haV]
    have hgauge : ∀ (F' : Face α κ) (y : α → G), gauge c u F' k y a =
        gaugeLeft c u F' k a * y a * gaugeRight c u F' k a := fun _ _ => rfl
    split_ifs with hFM
    · rw [hgauge V, hgauge W, hpull, conjHandles_of_notMem haV, hgauge F]
      have hV0 : ¬LeftLetter c u V a ∧ ¬RightLetter c u V a := by
        constructor
        · rintro (h | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
          · exact haV h
          · exact (hwf.edge_notMem f _ (mem_flatMap_ends hVL hf)).1 ha
          · exact (hwf.edge_notMem f _ (mem_flatMap_ends hVL hf)).2 ha
        · rintro (h | ⟨f, hf, rfl | rfl⟩)
          · exact haV h
          · exact (hwf.edge_notMem f _ (mem_flatMap_ends hVL hf)).1 ha
          · exact (hwf.edge_notMem f _ (mem_flatMap_ends hVL hf)).2 ha
      have haM : a ∈ M.handleLetters ↔ a ∈ W.handleLetters := by
        simp only [hM, mergedFace, Face.handleLetters, List.flatMap_append, List.mem_append]
        exact or_iff_left haV
      have ha1 := handleLetters_contract (A := A) (B := B) (C := C) (D := D) |>.mem_iff.1 ha
      have hiff : (LeftLetter c u M a ↔ LeftLetter c u W a) ∧
          (RightLetter c u M a ↔ RightLetter c u W a) := by
        have hM' : ∀ f b', (f, b') ∈ M.ends → a ≠ c f ∧ a ≠ u f := fun f b' hf =>
          ⟨fun h => (hwf1.edge_notMem f _ (mem_flatMap_ends hMmem hf)).1 (h ▸ ha1),
            fun h => (hwf1.edge_notMem f _ (mem_flatMap_ends hMmem hf)).2 (h ▸ ha1)⟩
        have hW' : ∀ f b', (f, b') ∈ W.ends → a ≠ c f ∧ a ≠ u f := fun f b' hf =>
          ⟨fun h => (hwf.edge_notMem f _ (mem_flatMap_ends hWL hf)).1 (h ▸ ha),
            fun h => (hwf.edge_notMem f _ (mem_flatMap_ends hWL hf)).2 (h ▸ ha)⟩
        constructor <;> constructor
        · rintro (h | ⟨f, hf, h⟩ | ⟨f, hf, h⟩)
          exacts [.inl (haM.1 h), absurd h (hM' f _ hf).1, absurd h (hM' f _ hf).2]
        · rintro (h | ⟨f, hf, h⟩ | ⟨f, hf, h⟩)
          exacts [.inl (haM.2 h), absurd h (hW' f _ hf).1, absurd h (hW' f _ hf).2]
        · rintro (h | ⟨f, hf, h | h⟩)
          exacts [.inl (haM.1 h), absurd h (hM' f _ hf).1, absurd h (hM' f _ hf).2]
        · rintro (h | ⟨f, hf, h | h⟩)
          exacts [.inl (haM.2 h), absurd h (hW' f _ hf).1, absurd h (hW' f _ hf).2]
      simp only [gaugeLeft, gaugeRight, hV0.1, hV0.2, hFM, hiff.1, hiff.2, if_false, one_mul,
        mul_one]
    · rw [hgauge F (mergePull c u V A B C e d 1 x), hgauge F x, hpull, conjHandles_of_notMem haV]

include hinj hV hW hwf in
omit [Group Γ] in
open Classical in
/-- The conjugation after the contraction at a letter of another edge. -/
theorem mergePull_gauge_side {F : Face α κ} (hF : F ∈ pre ++ mergedFace V W A B C D :: post) (k : G)
    (x : α → G) {a : α} (hc : a ≠ c e) (hu : a ≠ u e) {f : κ} {b' : Bool}
    (hf : (f, b') ∈ (V :: (pre ++ W :: post)).flatMap Face.ends) (ha : a = c f ∨ a = u f) :
    mergePull c u V A B C e d 1 (gauge c u F k x) a =
      if F = mergedFace V W A B C D then
        gauge c u V k (gauge c u W k (mergePull c u V A B C e d 1 x)) a
      else gauge c u F k (mergePull c u V A B C e d 1 x) a := by
  set M := mergedFace V W A B C D with hM
  have hwf1 := hwf.contract hV hW
  have hMmem : M ∈ pre ++ M :: post := by simp
  have hWL : W ∈ V :: (pre ++ W :: post) := by simp
  have hVL : V ∈ V :: (pre ++ W :: post) := List.mem_cons_self
  have hbV : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
  have hWV : W ≠ V := fun h => by
    have := hwf.nodup_ends
    rw [List.flatMap_cons, List.nodup_append] at this
    exact this.2.2 (e, b) hbV (e, b) (List.mem_flatMap.2 ⟨W, by simp, h ▸ hbV⟩) rfl
  have hpull : ∀ y : α → G, mergePull c u V A B C e d 1 y a =
      conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) y a := fun y =>
    mergePull_apply hinj hV hW hwf hc hu 1 y
  have hfe : f ≠ e := by
    rintro rfl
    rcases ha with rfl | rfl
    exacts [hc rfl, hu rfl]
  have hnot := hwf.edge_notMem f b' hf
  simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
  have haV : a ∉ V.handleLetters := by
    rcases ha with rfl | rfl
    exacts [hnot.1.1, hnot.2.1]
  have hf1 : (f, b') ∈ (pre ++ M :: post).flatMap Face.ends := by
    have h' := (ends_contract (pre := pre) (post := post) hV hW).mem_iff.1 hf
    simp only [List.mem_cons, Prod.mk.injEq] at h'
    exact (h'.resolve_left (by simp [hfe])).resolve_left (by simp [hfe])
  rw [hpull, conjHandles_of_notMem haV]
  have hends : ∀ b'', (f, b'') ∈ M.ends ↔ (f, b'') ∈ V.ends ∨ (f, b'') ∈ W.ends := fun b'' => by
    simp only [hM, Face.ends, mergedFace, hV, hW, List.map_append, List.map_cons,
      List.mem_append, List.mem_cons, Prod.mk.injEq, hfe, false_and, false_or]
    tauto
  have hexcl : ∀ b'', (f, b'') ∈ V.ends → (f, b'') ∉ W.ends := fun b'' h1 h2 =>
    hWV (hwf.eq_of_mem_ends hWL hVL h2 h1)
  have hl := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
    hwf.leftLetter_iff hinj h hf
  have hr := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
    hwf.rightLetter_iff hinj h hf
  have hlM := hwf1.leftLetter_iff hinj hMmem hf1
  have hrM := hwf1.rightLetter_iff hinj hMmem hf1
  have hmul : ∀ (P Q : Prop) (w : G), ¬(P ∧ Q) →
      (if P ∨ Q then w else 1) = (if P then w else 1) * (if Q then w else 1) ∧
        (if P ∨ Q then w else 1) = (if Q then w else 1) * (if P then w else 1) :=
      fun P Q w hPQ => by
    by_cases hP : P <;> by_cases hQ : Q
    · exact absurd ⟨hP, hQ⟩ hPQ
    all_goals simp [hP, hQ]
  split_ifs with hFM
  · subst hFM
    have key : ∀ (y : G) (p₁ q₁ p₂ q₂ : Prop), ¬(p₁ ∧ q₁) → ¬(p₂ ∧ q₂) →
        (if p₁ ∨ q₁ then k else 1) * y * (if p₂ ∨ q₂ then k⁻¹ else 1) =
          (if p₁ then k else 1) * ((if q₁ then k else 1) * y * (if q₂ then k⁻¹ else 1)) *
            (if p₂ then k⁻¹ else 1) := fun y p₁ q₁ p₂ q₂ h₁ h₂ => by
      rw [(hmul p₁ q₁ k h₁).1, (hmul p₂ q₂ k⁻¹ h₂).2]
      simp only [mul_assoc]
    simp only [gauge, hpull, conjHandles_of_notMem haV, gaugeLeft, gaugeRight]
    rcases ha with rfl | rfl
    · simp only [hlM.1, hrM.1, (hl V hVL).1, (hr V hVL).1, (hl W hWL).1, (hr W hWL).1, hends]
      convert key _ _ _ _ _ (fun h => hexcl false h.1 h.2) fun h => hexcl false h.1 h.2
    · simp only [hlM.2, hrM.2, (hl V hVL).2, (hr V hVL).2, (hl W hWL).2, (hr W hWL).2, hends]
      convert key _ _ _ _ _ (fun h => hexcl true h.1 h.2) fun h => hexcl false h.1 h.2
  · simp only [gauge, hpull, conjHandles_of_notMem haV]

include hinj hV hW hwf in
omit [Group Γ] in
open Classical in
/-- A conjugation after the contraction seen from one of the other faces or from the merged one. -/
theorem mergePull_gauge {F : Face α κ} (hF : F ∈ pre ++ mergedFace V W A B C D :: post) (k : G)
    (x : α → G) {a : α} (ha : Letter c u (V :: (pre ++ W :: post)) a) :
    mergePull c u V A B C e d 1 (gauge c u F k x) a =
      if F = mergedFace V W A B C D then
        gauge c u V k (gauge c u W k (mergePull c u V A B C e d 1 x)) a
      else gauge c u F k (mergePull c u V A B C e d 1 x) a := by
  set M := mergedFace V W A B C D with hM
  have hwf1 := hwf.contract hV hW
  have hMmem : M ∈ pre ++ M :: post := by simp
  have hWL : W ∈ V :: (pre ++ W :: post) := by simp
  have hVL : V ∈ V :: (pre ++ W :: post) := List.mem_cons_self
  have hFL : F ≠ M → F ∈ V :: (pre ++ W :: post) := fun hne => by
    simp only [List.mem_append, List.mem_cons] at hF ⊢
    rcases hF with h | h | h
    exacts [.inr (.inl h), absurd h hne, .inr (.inr (.inr h))]
  have hbV : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
  have hbW : (e, !b) ∈ W.ends := (Face.mem_ends _).2 ⟨!d, by simp [hW]⟩
  have hWV : W ≠ V := fun h => by
    have := hwf.nodup_ends
    rw [List.flatMap_cons, List.nodup_append] at this
    exact this.2.2 (e, b) hbV (e, b) (List.mem_flatMap.2 ⟨W, by simp, h ▸ hbV⟩) rfl
  have hFe : F ≠ M → ∀ b', (e, b') ∉ F.ends := fun hne b' h' => by
    refine ne_of_mem_contract (D := D) hV hW hwf (b' := b') ?_ rfl
    exact mem_flatMap_ends hF h'
  set q : G := if F = M then k else 1 with hq
  have hq' : (if M = F then k else 1) = q := by
    simp only [hq, eq_comm (a := M)]
  have hsides : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ M.sides) →
      sidesVal c u (gauge c u F k x) L = q * sidesVal c u x L * q⁻¹ := fun L hL => by
    rw [hwf1.sidesVal_gauge hinj hF hMmem k x hL, hq']
  have hK := hsides (C ++ B) fun s hs => List.mem_append_left _ hs
  have hH : handlesVal (gauge c u F k x) V.handles = q * handlesVal x V.handles * q⁻¹ := by
    rw [hwf1.handlesVal_gauge hF hMmem k x fun p hp => List.mem_append_right _ hp, hq']
  by_cases hu : a = u e
  · subst hu
    rw [mergePull_apply_u]
    have hl := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
      hwf.leftLetter_iff hinj h (mem_flatMap_ends hVL hbV)
    have hr := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
      hwf.rightLetter_iff hinj h (mem_flatMap_ends hVL hbV)
    split_ifs with hFM
    · have hWb : (e, b) ∉ W.ends := fun h' => hWV (hwf.eq_of_mem_ends hWL hVL h' hbV)
      have hVb : (e, !b) ∉ V.ends := fun h' => hWV (hwf.eq_of_mem_ends hWL hVL hbW h')
      cases b <;>
        simp [gauge, gaugeLeft, gaugeRight, mergePull_apply_u, (hl V hVL).2, (hr V hVL).2,
          (hl W hWL).2, (hr W hWL).2, hbV, hWb] <;>
        simp_all
    · have hne := hFe hFM
      simp [gauge, gaugeLeft, gaugeRight, mergePull_apply_u, (hl F (hFL hFM)).2,
        (hr F (hFL hFM)).2, hne]
  by_cases hc : a = c e
  · subst hc
    have h3 : ∀ w v : G, (bif d then w else w⁻¹) = (bif d then v else v⁻¹) → w = v := fun w v => by
      cases d <;> simp
    have hmain : mergePull c u V A B C e d 1 (gauge c u F k x) (c e) =
        q * mergePull c u V A B C e d 1 x (c e) * q⁻¹ := by
      refine h3 _ _ ?_
      have h1 := mergePull_one_apply_c hinj hV hW hwf (gauge c u F k x)
      rw [hK, hH, hsides A fun s hs => by simp [hM, mergedFace, hs],
        hsides B fun s hs => by simp [hM, mergedFace, hs]] at h1
      have h2 : ∀ w : G, (bif d then q * w * q⁻¹ else (q * w * q⁻¹)⁻¹) =
          q * (bif d then w else w⁻¹) * q⁻¹ := fun w => by
        cases d <;> simp [mul_assoc]
      rw [h1, h2, mergePull_one_apply_c hinj hV hW hwf x]
      group
    rw [hmain]
    have hl := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
      hwf.leftLetter_iff hinj h (mem_flatMap_ends hVL hbV)
    have hr := fun (F' : Face α κ) (h : F' ∈ V :: (pre ++ W :: post)) =>
      hwf.rightLetter_iff hinj h (mem_flatMap_ends hVL hbV)
    simp only [hq]
    split_ifs with hFM
    · have hWb : (e, b) ∉ W.ends := fun h' => hWV (hwf.eq_of_mem_ends hWL hVL h' hbV)
      have hVb : (e, !b) ∉ V.ends := fun h' => hWV (hwf.eq_of_mem_ends hWL hVL hbW h')
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hbW hWb hVb <;>
        simp [gauge, gaugeLeft, gaugeRight, (hl V hVL).1, (hr V hVL).1, (hl W hWL).1,
          (hr W hWL).1, hbV, hbW, hWb, hVb]
    · simp [gauge, gaugeLeft, gaugeRight, (hl F (hFL hFM)).1, (hr F (hFL hFM)).1, hFe hFM]
  rcases ha with ha | ⟨f, b', hf, ha⟩
  · exact mergePull_gauge_handle hinj hV hW hwf hF k x hc hu ha
  · exact mergePull_gauge_side hinj hV hW hwf hF k x hc hu hf ha

include hinj hV hW hwf in
omit [Group Γ] in
/-- **An admissible function read after the contraction is admissible.** -/
theorem IsAdmissible.comp_mergePull {X : Type*} {φ : (α → G) → X}
    (hφ : IsAdmissible c u (V :: (pre ++ W :: post)) φ) :
    IsAdmissible c u (pre ++ mergedFace V W A B C D :: post)
      fun x => φ (mergePull c u V A B C e d 1 x) where
  congr x y h := hφ.congr _ _ fun a ha => mergePull_congr hinj hV hW hwf h ha
  gauge F hF k x := by
    by_cases hFM : F = mergedFace V W A B C D
    · rw [hφ.congr _ _ fun a ha => (mergePull_gauge hinj hV hW hwf hF k x ha).trans (if_pos hFM),
        hφ.gauge V List.mem_cons_self, hφ.gauge W (by simp)]
    · rw [hφ.congr _ _ fun a ha => (mergePull_gauge hinj hV hW hwf hF k x ha).trans (if_neg hFM),
        hφ.gauge F ?_]
      simp only [List.mem_append, List.mem_cons] at hF ⊢
      rcases hF with h | h | h
      exacts [.inr (.inl h), absurd h hFM, .inr (.inr (.inr h))]

end ConjectureProofs.SymplecticVolume
