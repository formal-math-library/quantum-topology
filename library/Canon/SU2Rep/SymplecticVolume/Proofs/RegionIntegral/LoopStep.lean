/-
An edge from a face to itself in an average over the letters of the face.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Contract

/-!
# Making a handle in a weighted average

An edge from a face to itself, run through in opposite directions, becomes a handle by a
substitution which preserves the law of uniform letters, so the average is unchanged.

## Main statements

* `ConjectureProofs.SymplecticVolume.loopPull`: the inverse substitution.
* `ConjectureProofs.SymplecticVolume.integral_loop`: the average is unchanged.
-/

open MeasureTheory Function

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {α κ G H : Type*} [Group G] [Group H] (c u : κ → α)

/-- The connecting letter and then the loop of an edge from those of the handle it becomes. -/
def loopPull (s : κ × Bool × Bool) (B : List (κ × Bool × Bool)) (x : α → G) : α → G :=
  open Classical in
  let y := update x (u s.1)
    (bif s.2.1 then (x (u s.1))⁻¹ * sidesVal c u x B else (sidesVal c u x B)⁻¹ * x (u s.1))
  update y (c s.1) ((endVal u y s.1 s.2.1)⁻¹ * (bif s.2.2 then y (c s.1) else (y (c s.1))⁻¹) *
    endVal u y s.1 s.2.1)

variable {c u} {F : Face α κ} {e : κ} {b d : Bool} {B C : List (κ × Bool × Bool)}
  (hinj : Injective (Sum.elim c u))

/-- The substitution commutes with homomorphisms. -/
theorem map_loopPull (f : H →* G) (s : κ × Bool × Bool) (B : List (κ × Bool × Bool)) (x : α → H)
    (a : α) : f (loopPull c u s B x a) = loopPull c u s B (fun a => f (x a)) a := by
  classical
  obtain ⟨e, b, d⟩ := s
  simp only [loopPull, ← map_sidesVal, update_apply]
  cases b <;> cases d <;> simp only [endVal, cond_true, cond_false, update_apply] <;>
    split_ifs <;> simp

section Values

variable (hB : ∀ s ∈ B, s.1 ≠ e)

include hinj hB in
omit [Group H] in
/-- **The substitution and the making of a handle** are inverse. -/
theorem loopVal_loopPull (x : α → G) :
    loopVal c u (e, b, d) B (loopPull c u (e, b, d) B x) = x := by
  classical
  have hne : c e ≠ u e := c_ne_u hinj e e
  set y := loopPull c u (e, b, d) B x with hy
  have hother : ∀ a, a ≠ c e → a ≠ u e → y a = x a := fun a h1 h2 => by
    simp [hy, loopPull, h1, h2]
  have hS : sidesVal c u y B = sidesVal c u x B := sidesVal_congr fun s hs =>
    ⟨hother _ (fun h => hB s hs ((c_inj hinj).1 h)) (c_ne_u hinj _ _),
      hother _ (c_ne_u hinj _ _).symm fun h => hB s hs ((u_inj hinj).1 h)⟩
  funext a
  by_cases hu : a = u e
  · subst hu
    simp only [loopVal, update_self, hS]
    cases b <;> simp [endVal, hy, loopPull, hne.symm]
  by_cases hc : a = c e
  · subst hc
    cases b <;> cases d <;>
      simp [loopVal, sideVal, endVal, hy, loopPull, hne, hne.symm, mul_assoc]
  simp [loopVal, hu, hc, hother a hc hu]

include hinj hB in
omit [Group H] in
/-- **The making of a handle and the substitution** are inverse. -/
theorem loopPull_loopVal (x : α → G) :
    loopPull c u (e, b, d) B (loopVal c u (e, b, d) B x) = x := by
  classical
  have hne : c e ≠ u e := c_ne_u hinj e e
  set y := loopVal c u (e, b, d) B x with hy
  have hother : ∀ a, a ≠ c e → a ≠ u e → y a = x a := fun a h1 h2 => by
    simp [hy, loopVal, h1, h2]
  have hS : sidesVal c u y B = sidesVal c u x B := sidesVal_congr fun s hs =>
    ⟨hother _ (fun h => hB s hs ((c_inj hinj).1 h)) (c_ne_u hinj _ _),
      hother _ (c_ne_u hinj _ _).symm fun h => hB s hs ((u_inj hinj).1 h)⟩
  funext a
  by_cases hu : a = u e
  · subst hu
    simp only [loopPull, hS]
    cases b <;> simp [endVal, hy, loopVal, hne.symm]
  by_cases hc : a = c e
  · subst hc
    simp only [loopPull, hS]
    cases b <;> cases d <;>
      simp [loopVal, sideVal, endVal, hy, hne, mul_assoc]
  simp [loopPull, hu, hc, hother a hc hu]

end Values

variable (hF : F.sides = (e, b, d) :: (B ++ (e, !b, !d) :: C)) (hwf : IsWellFormed c u [F])

include hF hwf in
omit [Group G] [Group H] in
/-- The other sides are along other edges. -/
theorem ne_of_mem_loop {s : κ × Bool × Bool} (hs : s ∈ B ++ C) : s.1 ≠ e := by
  rintro rfl
  have hnd := hwf.nodup_ends
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Face.ends, hF, List.map_cons,
    List.map_append, List.nodup_cons, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq,
    List.nodup_append] at hnd
  obtain ⟨s1, s2, s3⟩ := s
  rcases Bool.eq_or_eq_not s2 b with rfl | rfl <;> simp at hs <;> rcases hs with hs | hs
  · exact hnd.1 (.inl ⟨_, hs, rfl, rfl⟩)
  · exact hnd.1 (.inr (.inr ⟨_, hs, rfl, rfl⟩))
  · exact hnd.2.2.2 _ ⟨_, hs, rfl⟩ _ (.inl rfl) rfl
  · exact hnd.2.2.1.1 ⟨_, hs, rfl, rfl⟩

include hinj hF hwf in
omit [Group H] in
/-- **Making a handle keeps the relation.** -/
theorem faceVal_loopVal (x : α → G) :
    faceVal c u (loopVal c u (e, b, d) B x) (loopFace c u F e B C) = faceVal c u x F := by
  classical
  have he := hwf.edge_notMem e b
    (mem_flatMap_ends List.mem_cons_self ((Face.mem_ends _).2 ⟨d, by simp [hF]⟩))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
  set y := loopVal c u (e, b, d) B x with hy
  have hkeep : ∀ a, a ≠ c e → a ≠ u e → y a = x a := fun a h1 h2 => by
    simp [hy, loopVal, h1, h2]
  have hH : handlesVal y F.handles = handlesVal x F.handles := handlesVal_congr fun p hp => by
    have hm : ∀ a ∈ [p.1, p.2], y a = x a := fun a ha =>
      hkeep a (fun h => he.1 (h ▸ List.mem_flatMap.2 ⟨p, hp, ha⟩))
        fun h => he.2 (h ▸ List.mem_flatMap.2 ⟨p, hp, ha⟩)
    exact ⟨hm _ (by simp), hm _ (by simp)⟩
  have hS : sidesVal c u y (B ++ C) = sidesVal c u x (B ++ C) := sidesVal_congr fun s hs =>
    ⟨hkeep _ (fun h => ne_of_mem_loop hF hwf hs ((c_inj hinj).1 h)) (c_ne_u hinj _ _),
      hkeep _ (c_ne_u hinj _ _).symm fun h => ne_of_mem_loop hF hwf hs ((u_inj hinj).1 h)⟩
  have hvc : y (c e) = sideVal c u x (e, b, d) := by simp [hy, loopVal, c_ne_u hinj e e]
  have hvu : y (u e) = sidesVal c u x B * endVal u x e (!b) * (endVal u x e b)⁻¹ := by
    simp [hy, loopVal]
  have hz : ∀ z : G, (bif !d then z else z⁻¹) = (bif d then z else z⁻¹)⁻¹ := fun z => by
    cases d <;> simp
  rw [faceVal, loopFace, handlesVal_append, hH, hS, faceVal, hF]
  simp only [handlesVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    handleVal, hvc, hvu, sideVal, hz, sidesVal_append, sidesVal_cons]
  simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]

include hinj hF hwf in
omit [Group H] in
/-- The relation of the face under the substitution is that of the face with the handle. -/
theorem faceVal_loopPull (x : α → G) :
    faceVal c u (loopPull c u (e, b, d) B x) F = faceVal c u x (loopFace c u F e B C) := by
  conv_rhs => rw [← loopVal_loopPull (d := d) (b := b) hinj
    (fun s hs => ne_of_mem_loop hF hwf (List.mem_append_left _ hs)) x]
  rw [faceVal_loopVal hinj hF hwf]

omit [Group H] in
/-- Conjugation seen from the only face conjugates all its letters. -/
theorem gauge_apply_single {F : Face α κ} (hwf : IsWellFormed c u [F]) (k : G) (x : α → G)
    {a : α} (ha : Letter c u [F] a) : gauge c u F k x a = k * x a * k⁻¹ := by
  have hlr : LeftLetter c u F a ∧ RightLetter c u F a := by
    rcases ha with ha | ⟨f, b', hf, ha⟩
    · exact ⟨.inl (by simpa using ha), .inl (by simpa using ha)⟩
    · have hall : ∀ b'', (f, b'') ∈ F.ends := fun b'' => by
        have h1 : (f, b') ∈ F.ends := by simpa using hf
        have h2 : (f, !b') ∈ F.ends := by simpa using hwf.both_ends f b' hf
        rcases Bool.eq_or_eq_not b'' b' with rfl | rfl
        exacts [h1, h2]
      rcases ha with rfl | rfl
      exacts [⟨.inr (.inl ⟨f, hall _, rfl⟩), .inr ⟨f, hall _, .inl rfl⟩⟩,
        ⟨.inr (.inr ⟨f, hall _, rfl⟩), .inr ⟨f, hall _, .inr rfl⟩⟩]
  simp [gauge, gaugeLeft, gaugeRight, hlr.1, hlr.2]

include hF hwf in
omit [Group H] in
/-- **An admissible function read after making a handle is admissible.** -/
theorem IsAdmissible.comp_loopPull (hwf' : IsWellFormed c u [loopFace c u F e B C]) {X : Type*}
    {φ : (α → G) → X} (hφ : IsAdmissible c u [F] φ) :
    IsAdmissible c u [loopFace c u F e B C] fun x => φ (loopPull c u (e, b, d) B x) := by
  classical
  set F' := loopFace c u F e B C with hF'
  have hl : ∀ {a}, Letter c u [F] a → Letter c u [F'] a := by
    intro a ha
    rcases ha with ha | ⟨f, b', hf, ha⟩
    · refine .inl ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hF', loopFace,
        Face.handleLetters, List.flatMap_append, List.mem_append] at ha ⊢
      exact .inl ha
    · by_cases hfe : f = e
      · subst hfe
        refine .inl ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hF', loopFace,
          Face.handleLetters, List.flatMap_append, List.mem_append]
        exact .inr (by simpa using ha)
      · refine .inr ⟨f, b', ?_, ha⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hF', loopFace, Face.ends,
          hF, List.map_cons, List.map_append, List.mem_append, List.mem_cons,
          Prod.mk.injEq, hfe, false_and, false_or] at hf ⊢
        exact hf
  have hsee : ∀ x y : α → G, (∀ a, Letter c u [F'] a → x a = y a) → ∀ a, Letter c u [F] a →
      loopPull c u (e, b, d) B x a = loopPull c u (e, b, d) B y a := by
    intro x y h a ha
    have hue : x (u e) = y (u e) := h _ (.inl (by simp [hF', loopFace, Face.handleLetters]))
    have hce : x (c e) = y (c e) := h _ (.inl (by simp [hF', loopFace, Face.handleLetters]))
    have hS : sidesVal c u x B = sidesVal c u y B := sidesVal_congr fun s hs => by
      have := (letter_of_mem (c := c) (u := u) (Fs := [F']) (F := F') List.mem_cons_self).2 s
        (List.mem_append_left _ hs)
      exact ⟨h _ this.1, h _ this.2⟩
    simp only [loopPull, update_apply, endVal, hS, hue, h a (hl ha)]
    split_ifs <;> cases b <;> simp [hce]
  refine ⟨fun x y h => hφ.congr _ _ (hsee x y h), fun F₀ hF₀ k x => ?_⟩
  obtain rfl := List.mem_singleton.1 hF₀
  refine Eq.trans (hφ.congr _ _ fun a ha => ?_) (hφ.gauge F List.mem_cons_self k _)
  rw [hsee _ (fun a => k * x a * k⁻¹) (fun a ha => gauge_apply_single hwf' k x ha) a ha,
    gauge_apply_single hwf k _ ha]
  exact (map_loopPull (MulAut.conj k).toMonoidHom (e, b, d) B x a).symm

section Integral

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [Group H] in
/-- The substitution is continuous. -/
theorem continuous_loopPull (s : κ × Bool × Bool) (B : List (κ × Bool × Bool)) :
    Continuous (loopPull c u s B (G := G)) := by
  classical
  obtain ⟨e, b, d⟩ := s
  have hS := continuous_sidesVal (G := G) (c := c) (u := u) B
  unfold loopPull
  cases b <;> cases d <;> simp only [endVal, cond_true, cond_false] <;> fun_prop

variable [Fintype α] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

include hinj in
omit [Group H] [IsProbabilityMeasure μ] in
/-- The substitution preserves the law. -/
theorem measurePreserving_loopPull (hB : ∀ s ∈ B, s.1 ≠ e) :
    MeasurePreserving (loopPull c u (e, b, d) B) (Measure.pi fun _ : α => μ)
      (Measure.pi fun _ : α => μ) := by
  classical
  have hne : c e ≠ u e := c_ne_u hinj e e
  have hS := continuous_sidesVal (G := G) (c := c) (u := u) B
  have hSd : ∀ x y : α → G, (∀ a, ¬a = u e → x a = y a) → sidesVal c u x B = sidesVal c u y B :=
    fun x y h => sidesVal_congr fun s hs =>
      ⟨h _ (c_ne_u hinj _ _), h _ fun h' => hB s hs ((u_inj hinj).1 h')⟩
  have h1 := measurePreserving_translateOn μ (fun a => a = u e)
    (fun x _ => bif b then 1 else (sidesVal c u x B)⁻¹)
    (fun x _ => bif b then sidesVal c u x B else 1) (fun _ => !b)
    (by cases b <;> simp only [cond_true, cond_false] <;> fun_prop)
    (by cases b <;> simp only [cond_true, cond_false] <;> fun_prop)
    (fun x y h => funext fun _ => by rw [hSd x y h])
    (fun x y h => funext fun _ => by rw [hSd x y h])
  have h2 := measurePreserving_translateOn μ (fun a => a = c e)
    (fun y _ => (endVal u y e b)⁻¹) (fun y _ => endVal u y e b) (fun _ => d)
    (by cases b <;> simp only [endVal, cond_true, cond_false] <;> fun_prop)
    (by cases b <;> simp only [endVal, cond_true, cond_false] <;> fun_prop)
    (fun x y h => funext fun _ => by simp [endVal, h _ hne.symm])
    (fun x y h => funext fun _ => by simp [endVal, h _ hne.symm])
  convert h2.comp h1 using 1
  funext x a
  simp only [comp_apply, loopPull]
  by_cases hc : a = c e
  · subst hc
    cases b <;> cases d <;> simp [translateOn, endVal, hne]
  · by_cases hu : a = u e
    · subst hu
      cases b <;> simp [translateOn, hne.symm]
    · simp [translateOn, hc, hu]

include hinj hF hwf in
omit [Group H] [IsProbabilityMeasure μ] in
/-- **Making a handle leaves the average unchanged.** -/
theorem integral_loop {χ : G → ℝ} (hχ : Continuous χ) {φ : (α → G) → ℝ} (hφ : Continuous φ) :
    ∫ x, χ (faceVal c u x F) * φ x ∂Measure.pi (fun _ : α => μ) =
      ∫ x, χ (faceVal c u x (loopFace c u F e B C)) * φ (loopPull c u (e, b, d) B x)
        ∂Measure.pi (fun _ : α => μ) := by
  have hmp := measurePreserving_loopPull hinj μ (b := b) (d := d)
    fun s hs => ne_of_mem_loop hF hwf (List.mem_append_left C hs)
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map (f := fun x => χ (faceVal c u x F) * φ x) hmp.measurable.aemeasurable
    ((hχ.comp (continuous_faceVal F)).mul hφ).aestronglyMeasurable]
  simp only [faceVal_loopPull hinj hF hwf]

end Integral

end ConjectureProofs.SymplecticVolume
