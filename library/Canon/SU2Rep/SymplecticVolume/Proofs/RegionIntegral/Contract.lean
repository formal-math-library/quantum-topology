/-
Contraction of an edge in an average over the letters of faces.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.ApproxUnit
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Cut

/-!
# Contraction of an edge in a weighted average

An average over uniform letters, weighted by central functions of the relations of the faces, does
not see the connecting letter of an edge between two faces, which may be taken `1`.  A substitution
which preserves the law then turns the loop along the edge into the argument of the weight of the
first face, so that the two weights merge to their convolution, up to the variation of the function
averaged near the identity.

## Main definitions and statements

* `ConjectureProofs.SymplecticVolume.mergePull`: the letters before the contraction, from those
  after it and the value of the first relation.
* `ConjectureProofs.SymplecticVolume.integral_eq_integral_update_one`: the connecting letter.
* `ConjectureProofs.SymplecticVolume.abs_integral_merge_le`: the contraction.
-/

open MeasureTheory Function

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {α κ G H : Type*} [Group G] [Group H] (c u : κ → α) (V : Face α κ)
  (A B C : List (κ × Bool × Bool)) (e : κ) (d : Bool)

/-- What stands beside the edge `e` in the relation of the face `V`, read cyclically. -/
def mergeFactor (x : α → G) : G :=
  sidesVal c u x B * handlesVal x V.handles * sidesVal c u x A

/-- The substitution which makes the loop along `e` the value of the relation of `V`. -/
def mergeSubst (x : α → G) : α → G :=
  open Classical in
  update (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) x) (c e)
    (bif d then
      (mergeFactor c u V A B (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) x))⁻¹ * x (c e)
    else (x (c e))⁻¹ *
      mergeFactor c u V A B (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) x))

/-- The letters before the contraction of `e`, from those after it and the value `z` of the
relation of `V`. -/
def mergePull (z : G) (x : α → G) : α → G :=
  open Classical in update (mergeSubst c u V A B C e d (update x (c e) z)) (u e) 1

variable {c u V A B C e d}

/-- A list without the edge `e` does not see its letters. -/
theorem sidesVal_update (hinj : Injective (Sum.elim c u)) [DecidableEq α]
    {L : List (κ × Bool × Bool)} (hL : ∀ s ∈ L, s.1 ≠ e) (x : α → G) (z : G) :
    sidesVal c u (update x (c e) z) L = sidesVal c u x L ∧
      sidesVal c u (update x (u e) z) L = sidesVal c u x L := by
  refine ⟨sidesVal_congr fun s hs => ?_, sidesVal_congr fun s hs => ?_⟩
  · exact ⟨update_of_ne (fun h => hL s hs ((c_inj hinj).1 h)) _ _,
      update_of_ne (c_ne_u hinj _ _).symm _ _⟩
  · exact ⟨update_of_ne (c_ne_u hinj _ _) _ _,
      update_of_ne (fun h => hL s hs ((u_inj hinj).1 h)) _ _⟩

/-- Handles do not see other letters. -/
theorem handlesVal_update [DecidableEq α] {F : Face α κ} {a : α} (ha : a ∉ F.handleLetters)
    (x : α → G) (z : G) : handlesVal (update x a z) F.handles = handlesVal x F.handles :=
  handlesVal_congr fun p hp =>
    ⟨update_of_ne (fun h : p.1 = a => ha (h ▸ List.mem_flatMap.2 ⟨p, hp, by simp⟩)) _ _,
      update_of_ne (fun h : p.2 = a => ha (h ▸ List.mem_flatMap.2 ⟨p, hp, by simp⟩)) _ _⟩

/-- Sides do not see conjugations of letters of handles other than theirs. -/
theorem sidesVal_conjHandles {K : (α → G) → G} {L : List (κ × Bool × Bool)}
    (hL : ∀ s ∈ L, c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) (x : α → G) :
    sidesVal c u (conjHandles V K x) L = sidesVal c u x L :=
  sidesVal_congr fun s hs =>
    ⟨conjHandles_of_notMem (hL s hs).1, conjHandles_of_notMem (hL s hs).2⟩

section Setting

variable {W : Face α κ} {pre post : List (Face α κ)} {b : Bool} {D : List (κ × Bool × Bool)}
  (hinj : Injective (Sum.elim c u)) (hV : V.sides = A ++ (e, b, d) :: B)
  (hW : W.sides = C ++ (e, !b, !d) :: D)
  (hwf : IsWellFormed c u (V :: (pre ++ W :: post)))

include hV hW hwf in
/-- The contracted faces have no end of the edge. -/
theorem ne_of_mem_contract {f : κ} {b' : Bool}
    (hf : (f, b') ∈ (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends) : f ≠ e := by
  rintro rfl
  have hnd := (ends_contract (pre := pre) (post := post) hV hW).nodup_iff.1 hwf.nodup_ends
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  cases b <;> cases b'
  exacts [hnd.1.2 hf, hnd.2.1 hf, hnd.2.1 hf, hnd.1.2 hf]

include hV hW hwf in
/-- The sides of the merged face are along other edges, whose letters are not letters of handles. -/
theorem side_merged {s : κ × Bool × Bool} (hs : s ∈ C ++ B ++ (A ++ D)) :
    s.1 ≠ e ∧ (c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) := by
  have hmem : (s.1, s.2.1) ∈ (pre ++ mergedFace V W A B C D :: post).flatMap Face.ends :=
    List.mem_flatMap.2 ⟨mergedFace V W A B C D, by simp, (Face.mem_ends _).2 ⟨_, hs⟩⟩
  have := hwf.edge_notMem s.1 s.2.1 ((ends_contract (pre := pre) (post := post) hV hW).mem_iff.2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
  simp only [List.flatMap_cons, List.mem_append, not_or] at this
  exact ⟨ne_of_mem_contract hV hW hwf hmem, this.1.1, this.2.1⟩

include hV hwf in
/-- The letters of the edge are not letters of handles. -/
theorem edge_notMem_handleLetters {F : Face α κ} (hF : F ∈ V :: (pre ++ W :: post)) :
    c e ∉ F.handleLetters ∧ u e ∉ F.handleLetters := by
  have h := hwf.edge_notMem e b
    (mem_flatMap_ends List.mem_cons_self ((Face.mem_ends _).2 ⟨d, by simp [hV]⟩))
  exact ⟨fun h' => h.1 (List.mem_flatMap.2 ⟨F, hF, h'⟩),
    fun h' => h.2 (List.mem_flatMap.2 ⟨F, hF, h'⟩)⟩

include hinj in
/-- The loop along the edge under the substitution. -/
theorem mergePull_apply_c (z : G) (x : α → G) :
    (bif d then mergePull c u V A B C e d z x (c e) else (mergePull c u V A B C e d z x (c e))⁻¹) =
      (mergeFactor c u V A B
        (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹)
          (open Classical in update x (c e) z)))⁻¹ * z := by
  classical
  simp only [mergePull, update_of_ne (c_ne_u hinj e e), mergeSubst, update_self]
  cases d <;> simp

/-- The connecting letter of the edge under the substitution. -/
theorem mergePull_apply_u (z : G) (x : α → G) : mergePull c u V A B C e d z x (u e) = 1 := by
  simp [mergePull]

include hinj hV hW hwf in
/-- The other letters under the substitution. -/
theorem mergePull_apply {a : α} (hc : a ≠ c e) (hu : a ≠ u e) (z : G) (x : α → G) :
    mergePull c u V A B C e d z x a =
      conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹) x a := by
  classical
  simp only [mergePull, update_of_ne hu, mergeSubst, update_of_ne hc]
  have hK : sidesVal c u (update x (c e) z) (C ++ B) = sidesVal c u x (C ++ B) :=
    (sidesVal_update hinj (fun s hs => (side_merged hV hW hwf (List.mem_append_left _ hs)).1)
      x z).1
  simp only [conjHandles, hK, update_of_ne hc]

include hinj hV hW hwf in
/-- The relation of the first face under the substitution is conjugate to the new value. -/
theorem faceVal_mergePull_left (z : G) (x : α → G) :
    ∃ k : G, faceVal c u (mergePull c u V A B C e d z x) V = k * z * k⁻¹ := by
  classical
  set y := mergePull c u V A B C e d z x with hy
  set K := fun x : α → G => (sidesVal c u x (C ++ B))⁻¹ with hK
  have hside : ∀ s ∈ A ++ B, s.1 ≠ e ∧ (c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) :=
    fun s hs => side_merged (pre := pre) (post := post) hV hW hwf (by simp at hs ⊢; tauto)
  have he := edge_notMem_handleLetters hV hwf (F := V) List.mem_cons_self
  have hH : handlesVal y V.handles = handlesVal (conjHandles V K (update x (c e) z)) V.handles := by
    rw [hy, mergePull, mergeSubst, handlesVal_update he.2, handlesVal_update he.1]
  have hL : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ A ++ B) →
      sidesVal c u y L = sidesVal c u (conjHandles V K (update x (c e) z)) L := fun L hL => by
    rw [hy, mergePull, mergeSubst, (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) _ _).2,
      (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) _ _).1]
  refine ⟨(sidesVal c u y B)⁻¹, ?_⟩
  have hend : endVal u y e b = 1 := by cases b <;> simp [endVal, hy, mergePull_apply_u]
  rw [faceVal, hV, sidesVal_append, sidesVal_cons, sideVal, hend, hy, mergePull_apply_c hinj,
    ← hy, mergeFactor, ← hH, ← hL A fun s hs => List.mem_append_left _ hs,
    ← hL B fun s hs => List.mem_append_right _ hs]
  group

include hinj hV hW hwf in
/-- The relation of the second face under the substitution. -/
theorem faceVal_mergePull_right (z : G) (x : α → G) :
    ∃ k : G, faceVal c u (mergePull c u V A B C e d z x) W =
      k * ((handlesVal x W.handles * sidesVal c u x C)⁻¹ *
        faceVal c u x (mergedFace V W A B C D) *
          (handlesVal x W.handles * sidesVal c u x C) * z⁻¹) * k⁻¹ := by
  classical
  set y := mergePull c u V A B C e d z x with hy
  set K := fun x : α → G => (sidesVal c u x (C ++ B))⁻¹ with hK
  have hside : ∀ s ∈ C ++ B ++ (A ++ D),
      s.1 ≠ e ∧ (c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) :=
    fun s hs => side_merged (pre := pre) (post := post) hV hW hwf hs
  have he := edge_notMem_handleLetters hV hwf (F := V) List.mem_cons_self
  have heW := edge_notMem_handleLetters hV hwf (F := W) (by simp)
  have hL : ∀ L : List (κ × Bool × Bool), (∀ s ∈ L, s ∈ C ++ B ++ (A ++ D)) →
      sidesVal c u y L = sidesVal c u x L ∧
        sidesVal c u (conjHandles V K (update x (c e) z)) L = sidesVal c u x L := fun L hL => by
    have h1 : sidesVal c u (conjHandles V K (update x (c e) z)) L = sidesVal c u x L := by
      rw [sidesVal_conjHandles (fun s hs => (hside s (hL s hs)).2),
        (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) _ _).1]
    rw [hy, mergePull, mergeSubst, (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) _ _).2,
      (sidesVal_update hinj (fun s hs => (hside s (hL s hs)).1) _ _).1, h1]
    exact ⟨rfl, rfl⟩
  have hHW : handlesVal y W.handles = handlesVal x W.handles := by
    rw [hy, mergePull, mergeSubst, handlesVal_update heW.2, handlesVal_update heW.1]
    refine handlesVal_congr fun p hp => ?_
    have hmem : ∀ a ∈ [p.1, p.2], a ∈ W.handleLetters := fun a ha =>
      List.mem_flatMap.2 ⟨p, hp, ha⟩
    have hnot : ∀ a ∈ W.handleLetters, conjHandles V K (update x (c e) z) a = x a := fun a ha => by
      rw [conjHandles_of_notMem, update_of_ne fun h : a = c e => heW.1 (h ▸ ha)]
      intro haV
      have := hwf.nodup_handles
      rw [List.flatMap_cons, List.nodup_append] at this
      exact this.2.2 a haV a (List.mem_flatMap.2 ⟨W, by simp, ha⟩) rfl
    exact ⟨hnot _ (hmem _ (by simp)), hnot _ (hmem _ (by simp))⟩
  have hHV : handlesVal (conjHandles V K (update x (c e) z)) V.handles =
      (sidesVal c u x (C ++ B))⁻¹ * handlesVal x V.handles * sidesVal c u x (C ++ B) := by
    rw [handlesVal_conjHandles, handlesVal_update he.1]
    simp only [hK, inv_inv, (sidesVal_update hinj
      (fun s hs => (hside s (List.mem_append_left _ hs)).1) x z).1]
  refine ⟨handlesVal x W.handles * sidesVal c u x C * z⁻¹, ?_⟩
  have hend : endVal u y e (!b) = 1 := by cases b <;> simp [endVal, hy, mergePull_apply_u]
  have hbif : ∀ w : G, (bif !d then w else w⁻¹) = (bif d then w else w⁻¹)⁻¹ := fun w => by
    cases d <;> simp
  rw [faceVal, hHW, hW, sidesVal_append, sidesVal_cons, sideVal, hend, hbif, hy,
    mergePull_apply_c hinj, ← hy, mergeFactor, hHV,
    (hL A fun s hs => by simp [hs]).2, (hL B fun s hs => by simp [hs]).2,
    (hL C fun s hs => by simp [hs]).1, (hL D fun s hs => by simp [hs]).1, faceVal, mergedFace]
  simp only [handlesVal_append, sidesVal_append]
  group

end Setting

/-- The substitution commutes with homomorphisms. -/
theorem map_mergePull (f : H →* G) (z : H) (x : α → H) (a : α) :
    f (mergePull c u V A B C e d z x a) =
      mergePull c u V A B C e d (f z) (fun a => f (x a)) a := by
  classical
  have hupd : (fun a => f (update x (c e) z a)) = update (fun a => f (x a)) (c e) (f z) :=
    funext fun a => apply_update (fun _ => f) x (c e) z a
  have hconj : (fun a => f (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹)
      (update x (c e) z) a)) = conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹)
        (update (fun a => f (x a)) (c e) (f z)) := by
    funext a
    simp only [conjHandles]
    split_ifs <;> simp [map_sidesVal, ← hupd]
  have hfac : f (mergeFactor c u V A B (conjHandles V (fun x => (sidesVal c u x (C ++ B))⁻¹)
      (update x (c e) z))) = mergeFactor c u V A B (conjHandles V
        (fun x => (sidesVal c u x (C ++ B))⁻¹) (update (fun a => f (x a)) (c e) (f z))) := by
    simp only [mergeFactor, map_mul, map_sidesVal, map_handlesVal, hconj]
  by_cases hau : a = u e
  · subst hau
    simp [mergePull]
  simp only [mergePull, update_of_ne hau, mergeSubst]
  by_cases hac : a = c e
  · subst hac
    simp only [update_self]
    cases d <;> simp only [cond_true, cond_false, map_mul, map_inv, hfac]
  · simp only [update_of_ne hac]
    exact congrFun hconj a

section Integral

variable [TopologicalSpace G] [IsTopologicalGroup G]

variable (c u) in
omit [Group H] in
/-- Products of handles are continuous in the letters. -/
theorem continuous_handlesVal (L : List (α × α)) : Continuous fun x : α → G => handlesVal x L :=
  continuous_list_prod L fun p _ => by unfold handleVal; fun_prop

omit [Group H] in
/-- Products of sides are continuous in the letters. -/
theorem continuous_sidesVal (L : List (κ × Bool × Bool)) :
    Continuous fun x : α → G => sidesVal c u x L :=
  continuous_list_prod L fun s _ => by
    obtain ⟨f, b, d⟩ := s
    cases b <;> cases d <;> simp only [sideVal, endVal, cond_true, cond_false] <;> fun_prop

omit [Group H] in
/-- Relations are continuous in the letters. -/
theorem continuous_faceVal (F : Face α κ) : Continuous fun x : α → G => faceVal c u x F :=
  (continuous_handlesVal F.handles).mul (continuous_sidesVal F.sides)

omit [Group H] in
/-- Conjugations of handles by continuous functions are continuous. -/
theorem continuous_conjHandles {K : (α → G) → G} (hK : Continuous K) :
    Continuous (conjHandles V K) := by
  refine continuous_pi fun a => ?_
  unfold conjHandles
  split_ifs <;> fun_prop

omit [Group H] in
/-- The substitution is continuous. -/
theorem continuous_mergeSubst : Continuous (mergeSubst c u V A B C e d (G := G)) := by
  classical
  have h1 : Continuous (conjHandles V (fun x : α → G => (sidesVal c u x (C ++ B))⁻¹)) :=
    continuous_conjHandles (continuous_sidesVal _).inv
  have h2 : Continuous (mergeFactor c u V A B (G := G)) :=
    ((continuous_sidesVal B).mul (continuous_handlesVal _)).mul (continuous_sidesVal A)
  refine h1.update _ ?_
  cases d <;> simp only [cond_true, cond_false] <;> fun_prop

omit [Group H] in
/-- The letters before the contraction depend continuously on those after it. -/
theorem continuous_mergePull :
    Continuous fun p : (α → G) × G => mergePull c u V A B C e d p.2 p.1 := by
  classical
  exact (continuous_mergeSubst.comp (continuous_fst.update _ continuous_snd)).update _
    continuous_const

variable [Fintype α] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [Group H] [IsProbabilityMeasure μ] in
/-- Conjugations seen from a face preserve the law. -/
theorem measurePreserving_gauge (F : Face α κ) (k : G) :
    MeasurePreserving (gauge c u F k) (Measure.pi fun _ : α => μ) (Measure.pi fun _ : α => μ) := by
  have h := measurePreserving_translateOn μ (fun _ : α => True) (fun _ => gaugeLeft c u F k)
    (fun _ => gaugeRight c u F k) (fun _ => true) continuous_const continuous_const
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  have heq : translateOn (fun _ : α => True) (fun _ => gaugeLeft c u F k)
      (fun _ => gaugeRight c u F k) (fun _ => true) = gauge c u F k := by
    funext x a
    simp [translateOn, gauge]
  rw [← heq]
  exact h

variable {W : Face α κ} {pre post : List (Face α κ)} {b : Bool} {D : List (κ × Bool × Bool)}
  (hinj : Injective (Sum.elim c u)) (hV : V.sides = A ++ (e, b, d) :: B)
  (hW : W.sides = C ++ (e, !b, !d) :: D)
  (hwf : IsWellFormed c u (V :: (pre ++ W :: post)))

include hinj hV hW hwf in
omit [Group H] [IsProbabilityMeasure μ] in
/-- The substitution preserves the law. -/
theorem measurePreserving_mergeSubst :
    MeasurePreserving (mergeSubst c u V A B C e d) (Measure.pi fun _ : α => μ)
      (Measure.pi fun _ : α => μ) := by
  classical
  have hside : ∀ s ∈ C ++ B ++ (A ++ D),
      s.1 ≠ e ∧ (c s.1 ∉ V.handleLetters ∧ u s.1 ∉ V.handleLetters) :=
    fun s hs => side_merged (pre := pre) (post := post) hV hW hwf hs
  have he := edge_notMem_handleLetters hV hwf (F := V) List.mem_cons_self
  set K := fun x : α → G => (sidesVal c u x (C ++ B))⁻¹ with hK
  have hKc : Continuous K := (continuous_sidesVal _).inv
  have hKd : ∀ x y : α → G, (∀ a, a ∉ V.handleLetters → x a = y a) → K x = K y := fun x y h => by
    simp only [hK]
    rw [sidesVal_congr fun s hs =>
      ⟨h _ (hside s (List.mem_append_left _ hs)).2.1,
        h _ (hside s (List.mem_append_left _ hs)).2.2⟩]
  have h1 := measurePreserving_translateOn μ (fun a => a ∈ V.handleLetters) (fun x _ => K x)
    (fun x _ => (K x)⁻¹) (fun _ => true) (by fun_prop) (by fun_prop)
    (fun x y h => funext fun _ => hKd x y h) (fun x y h => funext fun _ => by rw [hKd x y h])
  let P := fun y : α → G => mergeFactor c u V A B y
  have hPc : Continuous P :=
    ((continuous_sidesVal B).mul (continuous_handlesVal _)).mul (continuous_sidesVal A)
  have hPd : ∀ x y : α → G, (∀ a, ¬a = c e → x a = y a) → P x = P y := fun x y h => by
    have hs : ∀ s, s ∈ A ∨ s ∈ B → x (c s.1) = y (c s.1) ∧ x (u s.1) = y (u s.1) := fun s hs =>
      ⟨h _ fun h' => (hside s (by simp; tauto)).1 ((c_inj hinj).1 h'),
        h _ (c_ne_u hinj _ _).symm⟩
    have hh : ∀ p ∈ V.handles, x p.1 = y p.1 ∧ x p.2 = y p.2 := fun p hp =>
      ⟨h _ fun h' => he.1 (h' ▸ List.mem_flatMap.2 ⟨p, hp, by simp⟩),
        h _ fun h' => he.1 (h' ▸ List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩
    simp only [P, mergeFactor]
    rw [sidesVal_congr fun s h' => hs s (.inr h'), handlesVal_congr hh,
      sidesVal_congr fun s h' => hs s (.inl h')]
  have h2 := measurePreserving_translateOn μ (fun a => a = c e)
    (fun y _ => bif d then (P y)⁻¹ else 1) (fun y _ => bif d then 1 else P y) (fun _ => d)
    (by cases d <;> simp only [cond_true, cond_false] <;> fun_prop)
    (by cases d <;> simp only [cond_true, cond_false] <;> fun_prop)
    (fun x y h => funext fun _ => by rw [hPd x y h])
    (fun x y h => funext fun _ => by rw [hPd x y h])
  convert h2.comp h1 using 1
  funext x
  have hx : translateOn (fun a => a ∈ V.handleLetters) (fun x _ => K x) (fun x _ => (K x)⁻¹)
      (fun _ => true) x = conjHandles V K x := by
    funext a
    simp [translateOn, conjHandles]
  simp only [comp_apply, hx]
  funext a
  simp only [mergeSubst, translateOn]
  by_cases ha : a = c e
  · subst ha
    rw [if_pos rfl, update_self, conjHandles_of_notMem (K := K) he.1]
    cases d <;> simp [P, K]
  · rw [if_neg ha, update_of_ne ha]

include hinj hV hwf in
omit [Group H] in
open Classical in
/-- **The connecting letter of an edge between two faces may be taken `1`.** -/
theorem integral_eq_integral_update_one (hb : (e, !b) ∉ V.ends) {h : (α → G) → ℝ}
    (hc : Continuous h) (hh : ∀ k x, h (gauge c u V k x) = h x) :
    ∫ x, h x ∂Measure.pi (fun _ : α => μ) =
      ∫ x, h (update x (u e) 1) ∂Measure.pi (fun _ : α => μ) := by
  have hbV : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
  have hl := hwf.leftLetter_iff hinj List.mem_cons_self (mem_flatMap_ends List.mem_cons_self hbV)
  have hr := hwf.rightLetter_iff hinj List.mem_cons_self (mem_flatMap_ends List.mem_cons_self hbV)
  rw [integral_eq_integral_update μ (u e) hc]
  have hcu : Continuous fun p : (α → G) × G => h (update p.1 (u e) p.2) :=
    hc.comp (continuous_fst.update _ continuous_snd)
  rw [integral_integral_swap (hcu.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have key : ∀ z : G, ∫ x, h (update x (u e) z) ∂Measure.pi (fun _ : α => μ) =
      ∫ x, h (update x (u e) 1) ∂Measure.pi (fun _ : α => μ) := by
    intro z
    set k : G := bif b then z⁻¹ else z
    have hmp := measurePreserving_gauge μ (c := c) (u := u) V k
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (f := fun x => h (update x (u e) 1)) hmp.measurable.aemeasurable
      (hc.comp (continuous_id.update _ continuous_const)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← hh k (update x (u e) z)]
    congr 1
    funext a
    by_cases ha : a = u e
    · subst ha
      rw [update_self]
      cases b
      · simp only [Bool.not_false] at hb
        simp [gauge, gaugeLeft, gaugeRight, hl.2, hr.2, hbV, hb, k]
      · simp only [Bool.not_true] at hb
        simp [gauge, gaugeLeft, gaugeRight, hl.2, hr.2, hbV, hb, k]
    · simp [gauge, update_of_ne ha]
  simp only [key, integral_const, probReal_univ, one_smul]

omit [Group H] [Fintype α] [μ.IsHaarMeasure] [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- An average by a nonnegative weight is near the value at `1` when the weight lives where the
function is near that value. -/
theorem abs_integral_weight_sub_le {w q : G → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (hq : Continuous q) {ε : ℝ} (hε : ∀ z, w z ≠ 0 → |q z - q 1| ≤ ε) :
    |(∫ z, w z * q z ∂μ) - (∫ z, w z ∂μ) * q 1| ≤ ε * ∫ z, w z ∂μ := by
  have hint : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_mul_const, ← integral_sub (f := fun z => w z * q z) (g := fun z => w z * q 1)
    (hint _ (hw.mul hq)) (hint _ (hw.mul continuous_const)), ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint _ (continuous_const.mul hw)) (.of_forall fun z => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw0 z), Real.norm_eq_abs, mul_comm ε]
  rcases eq_or_ne (w z) 0 with hz | hz
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hε z hz) (hw0 z)

omit [Group H] [Fintype α] [μ.IsHaarMeasure] [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- Weights which live where a function is near its values at `1` evaluate it there, after an
integration in a parameter. -/
theorem abs_integral_integral_weight_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X)
    [IsFiniteMeasure ν] {w f : X → G → ℝ} {R : X → ℝ} (hw : Continuous w.uncurry)
    (hw0 : ∀ x z, 0 ≤ w x z) (hf : Continuous f.uncurry) (hR : Continuous R) (hR0 : ∀ x, 0 ≤ R x)
    {ε : ℝ} (hε : ∀ x z, w x z ≠ 0 → |f x z - f x 1| ≤ ε) :
    |∫ x, ∫ z, w x z * (R x * f x z) ∂μ ∂ν - ∫ x, (∫ z, w x z ∂μ) * (R x * f x 1) ∂ν| ≤
      ε * ∫ x, (∫ z, w x z ∂μ) * R x ∂ν := by
  have hint : ∀ g : X → ℝ, Continuous g → Integrable g ν := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpar : ∀ k : X → G → ℝ, Continuous k.uncurry → Continuous fun x => ∫ z, k x z ∂μ :=
    fun k hk => by
      have h := continuous_parametric_integral_of_continuous (μ := μ) hk isCompact_univ
      simp only [Measure.restrict_univ] at h
      exact h
  have hwi : Continuous fun x => ∫ z, w x z ∂μ := hpar w hw
  have hi1 : Continuous fun x => ∫ z, w x z * (R x * f x z) ∂μ :=
    hpar _ (hw.mul ((hR.comp continuous_fst).mul hf))
  have hf1 : Continuous fun x => f x 1 := hf.comp (continuous_id.prodMk continuous_const)
  rw [← integral_sub (f := fun x => ∫ z, w x z * (R x * f x z) ∂μ)
    (g := fun x => (∫ z, w x z ∂μ) * (R x * f x 1)) (hint _ hi1)
    (hint _ (hwi.mul (hR.mul hf1))), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hint _ (hi1.sub (hwi.mul (hR.mul hf1))).abs)
    (hint _ (continuous_const.mul (hwi.mul hR))) fun x => ?_)
  have h := abs_integral_weight_sub_le μ (w := w x) (q := f x)
    (hw.comp (continuous_const.prodMk continuous_id)) (hw0 x)
    (hf.comp (continuous_const.prodMk continuous_id)) (hε x)
  have e : ∫ z, w x z * (R x * f x z) ∂μ = R x * ∫ z, w x z * f x z ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => mul_left_comm _ _ _)
  simp only
  rw [e, mul_left_comm _ (R x), ← mul_sub, abs_mul, abs_of_nonneg (hR0 x), ← mul_assoc,
    mul_comm (R x)]
  exact mul_le_mul_of_nonneg_right h (hR0 x)

include hinj hV hW hwf in
omit [Group H] in
open Classical in
/-- **Contraction of an edge.** The weights of the two faces at the edge merge to their convolution
up to the variation of the function averaged over the support of the first weight. -/
theorem abs_integral_merge_le {χ₁ χ₂ : G → ℝ} (h₁ : Continuous χ₁) (h₂ : Continuous χ₂)
    (h₁0 : ∀ z, 0 ≤ χ₁ z) (h₂0 : ∀ z, 0 ≤ χ₂ z) (h₁c : ∀ k z, χ₁ (k * z * k⁻¹) = χ₁ z)
    (h₂c : ∀ k z, χ₂ (k * z * k⁻¹) = χ₂ z) {R φ : (α → G) → ℝ} (hR : Continuous R)
    (hR0 : ∀ x, 0 ≤ R x) (hφ : Continuous φ)
    (hRd : ∀ x y, (∀ a, Letter c u (pre ++ post) a → x a = y a) → R x = R y)
    (hRg : ∀ k x, R (gauge c u V k x) = R x) (hφg : ∀ k x, φ (gauge c u V k x) = φ x)
    {ε : ℝ} (hε : ∀ z, χ₁ z ≠ 0 → ∀ x, |φ (mergePull c u V A B C e d z x) -
      φ (mergePull c u V A B C e d 1 x)| ≤ ε) :
    |∫ x, χ₁ (faceVal c u x V) * (χ₂ (faceVal c u x W) * (R x * φ x))
          ∂Measure.pi (fun _ : α => μ) -
        ∫ x, convUnit μ χ₁ χ₂ (faceVal c u x (mergedFace V W A B C D)) *
          (R x * φ (mergePull c u V A B C e d 1 x)) ∂Measure.pi (fun _ : α => μ)| ≤
      ε * ∫ x, convUnit μ χ₁ χ₂ (faceVal c u x (mergedFace V W A B C D)) * R x
          ∂Measure.pi (fun _ : α => μ) := by
  set L := V :: (pre ++ W :: post) with hL
  have hbV : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
  have hbW : (e, !b) ∈ W.ends := (Face.mem_ends _).2 ⟨!d, by simp [hW]⟩
  have hWL : W ∈ L := by simp [hL]
  have hWV : W ≠ V := fun h => by
    have := hwf.nodup_ends
    rw [List.flatMap_cons, List.nodup_append] at this
    exact this.2.2 (e, b) hbV (e, b)
      (List.mem_flatMap.2 ⟨W, by simp, h ▸ hbV⟩) rfl
  have hnb : (e, !b) ∉ V.ends := fun h' => hWV (hwf.eq_of_mem_ends hWL List.mem_cons_self hbW h')
  set μ' := Measure.pi (fun _ : α => μ)
  have hint : ∀ f : (α → G) → ℝ, Continuous f → Integrable f μ' := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the two weights after the substitution
  set M₀ : (α → G) → G := fun x => (handlesVal x W.handles * sidesVal c u x C)⁻¹ *
    faceVal c u x (mergedFace V W A B C D) * (handlesVal x W.handles * sidesVal c u x C)
  have hM₀ : Continuous M₀ :=
    ((((continuous_handlesVal _).mul (continuous_sidesVal _)).inv).mul (continuous_faceVal _)).mul
      ((continuous_handlesVal _).mul (continuous_sidesVal _))
  have hψ : ∀ x, convUnit μ χ₁ χ₂ (M₀ x) =
      convUnit μ χ₁ χ₂ (faceVal c u x (mergedFace V W A B C D)) := fun x => by
    have := convUnit_conj μ h₁ h₂ h₁c h₂c (handlesVal x W.handles * sidesVal c u x C)⁻¹
      (faceVal c u x (mergedFace V W A B C D))
    rwa [inv_inv] at this
  set f : (α → G) → G → ℝ := fun x z => φ (mergePull c u V A B C e d z x)
  have hfc : Continuous f.uncurry := hφ.comp continuous_mergePull
  -- the first integral
  have hkeep : ∀ z x, R (mergePull c u V A B C e d z x) = R x := fun z x => hRd _ _ fun a ha => by
    have he : ∀ F ∈ pre ++ post, F ∈ L := fun F hF => by
      rw [hL]
      rcases List.mem_append.1 hF with h | h
      exacts [List.mem_cons_of_mem _ (List.mem_append_left _ h),
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))]
    rcases ha with ha | ⟨f, b', hf, ha⟩
    · obtain ⟨F, hF, haF⟩ := List.mem_flatMap.1 ha
      have hne := edge_notMem_handleLetters hV hwf (he F hF)
      rw [mergePull_apply hinj hV hW hwf (fun h => hne.1 (h ▸ haF)) (fun h => hne.2 (h ▸ haF)),
        conjHandles_of_notMem]
      intro haV
      have := hwf.nodup_handles
      rw [List.flatMap_cons, List.nodup_append] at this
      refine this.2.2 a haV a (List.mem_flatMap.2 ⟨F, ?_, haF⟩) rfl
      rcases List.mem_append.1 hF with h | h
      exacts [List.mem_append_left _ h, List.mem_append_right _ (List.mem_cons_of_mem _ h)]
    · obtain ⟨F, hF, hfF⟩ := List.mem_flatMap.1 hf
      have hfe : f ≠ e := ne_of_mem_contract (D := D) hV hW hwf (b' := b') (by
        refine List.mem_flatMap.2 ⟨F, ?_, hfF⟩
        rcases List.mem_append.1 hF with h | h
        exacts [List.mem_append_left _ h, List.mem_append_right _ (List.mem_cons_of_mem _ h)])
      have hnot := hwf.edge_notMem f b' (mem_flatMap_ends (he F hF) hfF)
      simp only [hL, List.flatMap_cons, List.mem_append, not_or] at hnot
      rcases ha with rfl | rfl
      · rw [mergePull_apply hinj hV hW hwf (fun h => hfe ((c_inj hinj).1 h)) (c_ne_u hinj _ _),
          conjHandles_of_notMem hnot.1.1]
      · rw [mergePull_apply hinj hV hW hwf (c_ne_u hinj _ _).symm
          (fun h => hfe ((u_inj hinj).1 h)), conjHandles_of_notMem hnot.2.1]
  have hbody : ∀ z x, (fun y => χ₁ (faceVal c u y V) * (χ₂ (faceVal c u y W) * (R y * φ y)))
      (mergePull c u V A B C e d z x) = χ₁ z * (χ₂ (M₀ x * z⁻¹) * (R x * f x z)) := fun z x => by
    obtain ⟨k, hk⟩ := faceVal_mergePull_left hinj hV hW hwf z x
    obtain ⟨k', hk'⟩ := faceVal_mergePull_right hinj hV hW hwf z x
    simp only [hk, hk', h₁c, h₂c, hkeep, f, M₀]
  have hh : Continuous fun y => χ₁ (faceVal c u y V) * (χ₂ (faceVal c u y W) * (R y * φ y)) :=
    (h₁.comp (continuous_faceVal V)).mul ((h₂.comp (continuous_faceVal W)).mul (hR.mul hφ))
  have hg : ∀ k x, (fun y => χ₁ (faceVal c u y V) * (χ₂ (faceVal c u y W) * (R y * φ y)))
      (gauge c u V k x) =
        χ₁ (faceVal c u x V) * (χ₂ (faceVal c u x W) * (R x * φ x)) := fun k x => by
    simp only [hwf.faceVal_gauge hinj List.mem_cons_self List.mem_cons_self,
      hwf.faceVal_gauge hinj List.mem_cons_self hWL, if_neg hWV, if_true, h₁c, hRg, hφg]
  have hmp := measurePreserving_mergeSubst μ hinj hV hW hwf
  have hfirst : ∫ x, χ₁ (faceVal c u x V) * (χ₂ (faceVal c u x W) * (R x * φ x)) ∂μ' =
      ∫ x, ∫ z, χ₁ z * (χ₂ (M₀ x * z⁻¹) * (R x * f x z)) ∂μ ∂μ' := by
    rw [integral_eq_integral_update_one μ hinj hV hwf hnb hh hg]
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map
      (f := fun x => (fun y => χ₁ (faceVal c u y V) * (χ₂ (faceVal c u y W) * (R y * φ y)))
        (update x (u e) 1)) hmp.measurable.aemeasurable
      (hh.comp (continuous_id.update _ continuous_const)).aestronglyMeasurable,
      integral_eq_integral_update μ (c e)
        (f := fun x => (fun y => χ₁ (faceVal c u y V) * (χ₂ (faceVal c u y W) * (R y * φ y)))
          (update (mergeSubst c u V A B C e d x) (u e) 1))
        ((hh.comp (continuous_id.update _ continuous_const)).comp continuous_mergeSubst)]
    exact integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun z => hbody z x))
  -- the comparison
  have hwc : Continuous (fun p : (α → G) × G => χ₁ p.2 * χ₂ (M₀ p.1 * p.2⁻¹)) :=
    (h₁.comp continuous_snd).mul (h₂.comp ((hM₀.comp continuous_fst).mul continuous_snd.inv))
  have h := abs_integral_integral_weight_sub_le μ μ'
    (w := fun x z => χ₁ z * χ₂ (M₀ x * z⁻¹)) (f := f) hwc
    (fun x z => mul_nonneg (h₁0 z) (h₂0 _)) hfc hR hR0
    fun x z hz => hε z (left_ne_zero_of_mul hz) x
  rw [hfirst]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2
    · exact integral_congr_ae (.of_forall fun x =>
        integral_congr_ae (.of_forall fun z => (mul_assoc _ _ _).symm))
    · exact integral_congr_ae (.of_forall fun x => congrArg (· * (R x * f x 1)) (hψ x).symm)
  · congr 1
    exact integral_congr_ae (.of_forall fun x => congrArg (· * R x) (hψ x))

end Integral

end ConjectureProofs.SymplecticVolume
