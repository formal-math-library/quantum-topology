import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShapeIso
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PointSum
import Canon.Other.Proofs.TQFT.Extended.Arcs

/-!
# Connected bordisms

An arc joins two source points of opposite signs, two target points of opposite signs, or a source
point and a target point of one sign. Connected bordisms between the same objects are isomorphic
when any two signs are equal or opposite. Concatenating with a connected bordism keeps connectivity
when every component of the other one reaches the junction.

## Main results

* `MooreBordism.Linked.hasSign_eq`: the signs at the two ends of an arc.
* `MooreBordism.ends_eq_of_isPreconnected`: a connected bordism has no ends or those of one arc.
* `MooreBordism.nonempty_iso_of_isPreconnected`: connected bordisms with the same ends are
  isomorphic.
* `MooreBordism.isPreconnected_comp_left`, `MooreBordism.isPreconnected_comp_right`: connectivity
  of composites.
-/

open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

namespace MooreBordism

variable {M N : MooreBordism X Y} {γ : ℝ → ℝ × BordismAmbient}

/-- The sign of the velocity along the reversed curve is the opposite one. -/
theorem hasSign_velocity_neg {s : ℝ} {a : ε}
    (h : M.toSubmanifold.HasSign (γ s) (fun _ ↦ deriv γ s) a) :
    M.toSubmanifold.HasSign (γ (-(-s))) (fun _ ↦ deriv (fun t ↦ γ (-t)) (-s)) (-a) := by
  have hd : (Matrix.diagonal fun _ : Fin 1 ↦ (-1 : ℝ)).det < 0 := by simp
  have h' := M.toSubmanifold.hasSign_of_det_neg h hd
  rw [neg_neg, deriv_comp_neg, neg_neg]
  convert h' using 1
  funext i
  simp [frameComb, Fin.fin_one_eq_zero i]

/-- The velocity over an end has the opposite of the sign of a source point and the sign of a
target point. -/
theorem IsCurve.sign_eq_of_endsAt (hγ : M.IsCurve γ) {s : ℝ} {a b : ε}
    (hb : M.toSubmanifold.HasSign (γ s) (fun _ ↦ deriv γ s) b) :
    (∀ x, EndsAtSource γ x → X.toSubmanifold.HasSign x Fin.elim0 a → b = -a) ∧
      ∀ y, EndsAtTarget γ y → Y.toSubmanifold.HasSign y Fin.elim0 a → b = a := by
  refine ⟨fun x ⟨c, hc⟩ ha ↦ ?_, fun y ⟨c, hc⟩ ha ↦ ?_⟩ <;>
    obtain ⟨T, hT⟩ := eventually_atTop.1 hc
  · set t := max T c + 1
    have hT' : T < t := (le_max_left T c).trans_lt (lt_add_one _)
    have hd : deriv γ t = (-1, 0) := by
      have h1 : HasDerivAt (fun u ↦ (c - u, x)) ((-1, 0) : ℝ × BordismAmbient) t :=
        ((hasDerivAt_id t).const_sub c).prodMk (hasDerivAt_const t x)
      exact (h1.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds hT') fun u hu ↦ hT u (mem_Ioi.1 hu).le)).deriv
    have hbt := M.toSubmanifold.hasSign_of_hasSign_curve hγ.contDiff hγ.mem
      (CurveMatch.deriv_source_ne_zero hγ) hb t
    rw [hT t hT'.le, hd] at hbt
    have hc0 : c - t ≤ 0 := by linarith [le_max_right T c]
    have hneg : (Matrix.diagonal fun _ : Fin 1 ↦ (-1 : ℝ)).det < 0 := by simp
    have hcyl := X.toSubmanifold.cylinder.hasSign_of_det_neg
      (X.toSubmanifold.hasSign_cylinderFrame ha (c - t)) hneg
    refine SignedSubmanifold.hasSign_unique (((M.mem_iff_of_neg hc0).2 _ _).1 hbt) ?_
    convert hcyl using 1
    funext i
    simp [frameComb, cylinderFrame, Fin.fin_one_eq_zero i]
  · set t := max T (M.length - c) + 1
    have hT' : T < t := (le_max_left T _).trans_lt (lt_add_one _)
    have hd : deriv γ t = (1, 0) := by
      have h1 : HasDerivAt (fun u ↦ (u + c, y)) ((1, 0) : ℝ × BordismAmbient) t :=
        ((hasDerivAt_id t).add_const c).prodMk (hasDerivAt_const t y)
      exact (h1.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds hT') fun u hu ↦ hT u (mem_Ioi.1 hu).le)).deriv
    have hbt := M.toSubmanifold.hasSign_of_hasSign_curve hγ.contDiff hγ.mem
      (CurveMatch.deriv_source_ne_zero hγ) hb t
    rw [hT t hT'.le, hd] at hbt
    have hc0 : M.length ≤ t + c := by linarith [le_max_right T (M.length - c)]
    refine SignedSubmanifold.hasSign_unique (((M.mem_iff_of_length_le hc0).2 _ _).1 hbt) ?_
    convert Y.toSubmanifold.hasSign_cylinderFrame ha (t + c) using 1
    funext i
    simp [cylinderFrame, Fin.fin_one_eq_zero i]

/-- The two ends of an arc have opposite signs on one side and the same sign on opposite sides. -/
theorem Linked.hasSign_eq {z z' : BordismAmbient ⊕ BordismAmbient} (h : M.Linked z z') {a b : ε}
    (ha : Sum.elim (X.toSubmanifold.HasSign · Fin.elim0 a)
        (Y.toSubmanifold.HasSign · Fin.elim0 a) z)
    (hb : Sum.elim (X.toSubmanifold.HasSign · Fin.elim0 b)
      (Y.toSubmanifold.HasSign · Fin.elim0 b) z') :
    (z.isLeft = z'.isLeft → b = -a) ∧ (z.isLeft ≠ z'.isLeft → b = a) := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := h
  obtain ⟨c, hc, -⟩ := M.toSubmanifold.existsUnique_hasSign
    (SignedSubmanifold.isTangentFrame_velocity (hδ.contDiff.differentiable (by simp)) hδ.mem
      (CurveMatch.deriv_source_ne_zero hδ) 0)
  have hc' := hasSign_velocity_neg hc
  rcases z with x | y <;> rcases z' with x' | y'
  · have e₁ := (hδ.sign_eq_of_endsAt hc).1 x h₁ ha
    have e₂ := (hδ.comp_neg.sign_eq_of_endsAt hc').1 x' h₂ hb
    exact ⟨fun _ ↦ by rw [← e₁, ← neg_neg b, ← e₂, neg_neg], fun h ↦ absurd rfl h⟩
  · have e₁ := (hδ.sign_eq_of_endsAt hc).1 x h₁ ha
    have e₂ := (hδ.comp_neg.sign_eq_of_endsAt hc').2 y' h₂ hb
    exact ⟨fun h ↦ (by cases h), fun _ ↦ by rw [← e₂, e₁, neg_neg]⟩
  · have e₁ := (hδ.sign_eq_of_endsAt hc).2 y h₁ ha
    have e₂ := (hδ.comp_neg.sign_eq_of_endsAt hc').1 x' h₂ hb
    exact ⟨fun h ↦ (by cases h), fun _ ↦ by rw [← neg_inj, ← e₂, e₁]⟩
  · have e₁ := (hδ.sign_eq_of_endsAt hc).2 y h₁ ha
    have e₂ := (hδ.comp_neg.sign_eq_of_endsAt hc').2 y' h₂ hb
    exact ⟨fun _ ↦ by rw [← e₁, ← e₂], fun h ↦ absurd rfl h⟩

/-- The time of an end is on the curve. -/
theorem endPoint_mem (M : MooreBordism X Y) {z : BordismAmbient ⊕ BordismAmbient}
    (hz : M.IsEnd z) : M.endPoint z ∈ M.toSubmanifold.carrier := by
  rcases z with x | y
  exacts [(M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hz⟩,
    (M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hz⟩]

/-- A connected bordism has no ends other than the two of any of its arcs. -/
theorem ends_eq_of_isPreconnected (hM : IsPreconnected M.toSubmanifold.carrier)
    {z z' w : BordismAmbient ⊕ BordismAmbient} (h : M.Linked z z') (hw : M.IsEnd w) :
    w = z ∨ w = z' := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := h
  have hr : M.endPoint w ∈ range δ := by
    rw [hδ.range_eq_connectedComponentIn 0, hM.connectedComponentIn (hδ.mem 0)]
    exact M.endPoint_mem hw
  rcases hδ.endsAt_or hr with e | e
  exacts [Or.inl (h₁.unique e).symm, Or.inr (h₂.unique e).symm]

/-- A connected bordism with an end has no circles. -/
theorem circles_eq_empty_of_isPreconnected (hM : IsPreconnected M.toSubmanifold.carrier)
    {z : BordismAmbient ⊕ BordismAmbient} (hz : M.IsEnd z) : M.circles = ∅ := by
  refine eq_empty_of_forall_notMem fun C hC ↦ ?_
  obtain ⟨δ, T, hδ, hT, hper, -⟩ := hC
  obtain ⟨t, ht⟩ : M.endPoint z ∈ range δ := by
    rw [hδ.range_eq_connectedComponentIn 0, hM.connectedComponentIn (hδ.mem 0)]
    exact M.endPoint_mem hz
  have := hδ.fst_mem_Ioo_of_periodic hT hper t
  rw [ht] at this
  rcases z with x | y
  exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]

/-- A connected bordism without ends is one circle, with both directions. -/
theorem circles_eq_singleton_of_isPreconnected (hM : IsPreconnected M.toSubmanifold.carrier)
    (hε : ∀ a b : ε, b = a ∨ b = -a) (hne : M.toSubmanifold.carrier.Nonempty)
    (h : ∀ z, ¬ M.IsEnd z) :
    M.circles = {M.toSubmanifold.carrier} ∧ ∀ a, M.HasCircleSign M.toSubmanifold.carrier a := by
  obtain ⟨p, hp⟩ := hne
  have hmem : M.toSubmanifold.carrier ∈ M.circles := by
    rcases M.mem_circles_or_linked hp with hC | ⟨z, z', ⟨δ, hδ, h₁, -⟩, -⟩
    · rwa [hM.connectedComponentIn hp] at hC
    · exact absurd (h₁.isEnd hδ).2.1 (h z)
  refine ⟨eq_singleton_iff_unique_mem.2 ⟨hmem, ?_⟩, fun a ↦ ?_⟩
  · rintro C ⟨δ, T, hδ, -, -, rfl⟩
    rw [hδ.range_eq_connectedComponentIn 0, hM.connectedComponentIn (hδ.mem 0)]
  · obtain ⟨δ, T, hδ, -, -, hr⟩ := hmem
    obtain ⟨b, hb, -⟩ := M.toSubmanifold.existsUnique_hasSign
      (SignedSubmanifold.isTangentFrame_velocity (hδ.contDiff.differentiable (by simp)) hδ.mem
        (CurveMatch.deriv_source_ne_zero hδ) 0)
    rcases hε b a with rfl | rfl
    · exact ⟨δ, hδ, hr, hb⟩
    · refine ⟨fun t ↦ δ (-t), hδ.comp_neg, (range_comp_neg δ).trans hr, ?_⟩
      simpa using hasSign_velocity_neg hb

/-- Connected bordisms between the same objects are diffeomorphic by a map keeping the positions
far out. -/
theorem exists_diffeo_of_isPreconnected (hε : ∀ a b : ε, b = a ∨ b = -a)
    (hM : IsPreconnected M.toSubmanifold.carrier) (hN : IsPreconnected N.toSubmanifold.carrier)
    (hne : M.toSubmanifold.carrier.Nonempty) (hne' : N.toSubmanifold.carrier.Nonempty) :
    ∃ φ : M.Diffeo N, ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2 := by
  have hlink : ∀ z z', M.Linked z z' → N.Linked z z' := fun z z' h ↦ by
    have hne := h.ne
    obtain ⟨δ, hδ, h₁, -⟩ := h.symm
    have hz' : N.IsEnd z' := (h₁.isEnd hδ).2.1
    obtain ⟨δ', hδ', h₁', -⟩ := h
    have hz : N.IsEnd z := (h₁'.isEnd hδ').2.1
    obtain ⟨w, hw⟩ := N.exists_linked hz
    rcases ends_eq_of_isPreconnected hN hw hz' with e | e
    · exact absurd e.symm hne
    · exact e ▸ hw
  by_cases hz : ∃ z, M.IsEnd z
  · obtain ⟨z, hz⟩ := hz
    have hz' : N.IsEnd z := hz
    have : IsEmpty M.circles := isEmpty_coe_sort.2 (circles_eq_empty_of_isPreconnected hM hz)
    have : IsEmpty N.circles := isEmpty_coe_sort.2 (circles_eq_empty_of_isPreconnected hN hz')
    exact exists_diffeo_of_shape hlink (Equiv.equivOfIsEmpty _ _) fun C ↦ isEmptyElim C
  · push Not at hz
    obtain ⟨eM, -⟩ := circles_eq_singleton_of_isPreconnected hM hε hne hz
    obtain ⟨eN, hsign⟩ := circles_eq_singleton_of_isPreconnected hN hε hne' hz
    have e : M.circles ≃ N.circles :=
      (Equiv.setCongr eM).trans ((Equiv.ofUnique _ _).trans (Equiv.setCongr eN).symm)
    refine exists_diffeo_of_shape hlink e fun C a _ ↦ ?_
    rw [show ((e C : N.circles) : Set _) = N.toSubmanifold.carrier from
      mem_singleton_iff.1 (eN ▸ (e C).2)]
    exact hsign a

/-- Connected bordisms between the same objects are isomorphic. -/
theorem nonempty_iso_of_isPreconnected (hε : ∀ a b : ε, b = a ∨ b = -a)
    (hM : IsPreconnected M.toSubmanifold.carrier) (hN : IsPreconnected N.toSubmanifold.carrier)
    (hne : M.toSubmanifold.carrier.Nonempty) (hne' : N.toSubmanifold.carrier.Nonempty) :
    Nonempty (M ≅ N) :=
  let ⟨φ, hfix⟩ := exists_diffeo_of_isPreconnected hε hM hN hne hne'
  TwoCell.nonempty_iso_of_diffeo φ hfix

section Comp

variable (A : MooreBordism X Y) (B : MooreBordism Y Z)

/-- A connected piece of the first bordism gives one of the composite. -/
theorem image_min_subset_comp {S : Set (ℝ × BordismAmbient)} (hS : IsPreconnected S)
    (hSA : S ⊆ A.toSubmanifold.carrier) :
    IsPreconnected ((fun q : ℝ × BordismAmbient ↦ (min q.1 A.length, q.2)) '' S) ∧
      (fun q : ℝ × BordismAmbient ↦ (min q.1 A.length, q.2)) '' S ⊆
        (A.comp B).toSubmanifold.carrier := by
  refine ⟨hS.image _ (by fun_prop), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine Or.inl ⟨min_le_right _ _, ?_⟩
  rcases le_or_gt q.1 A.length with h | h
  · simpa [min_eq_left h] using hSA hq
  · refine (A.mem_iff_of_length_le (by simp [min_eq_right h.le])).1.2 ⟨trivial, ?_⟩
    exact ((A.mem_iff_of_length_le h.le).1.1 (hSA hq)).2

/-- A connected piece of the second bordism gives one of the composite. -/
theorem image_max_subset_comp {S : Set (ℝ × BordismAmbient)} (hS : IsPreconnected S)
    (hSB : S ⊆ B.toSubmanifold.carrier) :
    IsPreconnected ((fun q : ℝ × BordismAmbient ↦ (max q.1 0 + A.length, q.2)) '' S) ∧
      (fun q : ℝ × BordismAmbient ↦ (max q.1 0 + A.length, q.2)) '' S ⊆
        (A.comp B).toSubmanifold.carrier := by
  refine ⟨hS.image _ (by fun_prop), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases le_or_gt q.1 0 with h | h
  · refine Or.inl ⟨by simp [max_eq_right h], (A.mem_iff_of_length_le (by simp [max_eq_right h])).1.2
      ⟨trivial, ?_⟩⟩
    exact ((B.mem_iff_of_neg h).1.1 (hSB hq)).2
  · refine Or.inr ⟨by simp [max_eq_left h.le, h], ?_⟩
    simpa [max_eq_left h.le] using hSB hq

/-- A composite with a connected second bordism is connected if every component of the first
reaches the junction. -/
theorem isPreconnected_comp_left (hB : IsPreconnected B.toSubmanifold.carrier)
    (hA : ∀ q ∈ A.toSubmanifold.carrier, ∃ S, IsPreconnected S ∧ S ⊆ A.toSubmanifold.carrier ∧
      q ∈ S ∧ ∃ y, (A.length, y) ∈ S)
    (hY : Y.toSubmanifold.carrier.Nonempty) :
    IsPreconnected (A.comp B).toSubmanifold.carrier := by
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨hT, hTc⟩ := image_max_subset_comp A B hB subset_rfl
  set T := (fun q : ℝ × BordismAmbient ↦ (max q.1 0 + A.length, q.2)) '' B.toSubmanifold.carrier
  have hjoin : ∀ y ∈ Y.toSubmanifold.carrier, (A.length, y) ∈ T := fun y hy ↦
    ⟨(0, y), (B.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hy⟩, by simp⟩
  refine isPreconnected_of_forall (A.length, y₀) fun p hp ↦ ?_
  rcases hp with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
  · obtain ⟨S, hS, hSA, hpS, y, hy⟩ := hA p hp₂
    obtain ⟨hI, hIc⟩ := image_min_subset_comp A B hS hSA
    have hyY : y ∈ Y.toSubmanifold.carrier := ((A.mem_iff_of_length_le le_rfl).1.1 (hSA hy)).2
    exact ⟨_, union_subset hIc hTc, Or.inr (hjoin y₀ hy₀),
      Or.inl ⟨p, hpS, by simp [min_eq_left hp₁]⟩,
      hI.union (A.length, y) ⟨_, hy, by simp⟩ (hjoin y hyY) hT⟩
  · exact ⟨T, hTc, hjoin y₀ hy₀,
      ⟨_, hp₂, by simp [max_eq_left (sub_nonneg.2 hp₁.le)]⟩, hT⟩

/-- A composite with a connected first bordism is connected if every component of the second
reaches the junction. -/
theorem isPreconnected_comp_right (hA : IsPreconnected A.toSubmanifold.carrier)
    (hB : ∀ q ∈ B.toSubmanifold.carrier, ∃ S, IsPreconnected S ∧ S ⊆ B.toSubmanifold.carrier ∧
      q ∈ S ∧ ∃ y, (0, y) ∈ S)
    (hY : Y.toSubmanifold.carrier.Nonempty) :
    IsPreconnected (A.comp B).toSubmanifold.carrier := by
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨hT, hTc⟩ := image_min_subset_comp A B hA subset_rfl
  set T := (fun q : ℝ × BordismAmbient ↦ (min q.1 A.length, q.2)) '' A.toSubmanifold.carrier
  have hjoin : ∀ y ∈ Y.toSubmanifold.carrier, (A.length, y) ∈ T := fun y hy ↦
    ⟨(A.length, y), (A.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hy⟩, by simp⟩
  refine isPreconnected_of_forall (A.length, y₀) fun p hp ↦ ?_
  rcases hp with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
  · exact ⟨T, hTc, hjoin y₀ hy₀, ⟨p, hp₂, by simp [min_eq_left hp₁]⟩, hT⟩
  · obtain ⟨S, hS, hSB, hpS, y, hy⟩ := hB _ hp₂
    obtain ⟨hI, hIc⟩ := image_max_subset_comp A B hS hSB
    have hyY : y ∈ Y.toSubmanifold.carrier := ((B.mem_iff_of_neg le_rfl).1.1 (hSB hy)).2
    exact ⟨_, union_subset hTc hIc, Or.inl (hjoin y₀ hy₀),
      Or.inr ⟨_, hpS, by simp [max_eq_left (sub_nonneg.2 hp₁.le)]⟩,
      hT.union (A.length, y) (hjoin y hyY) ⟨_, hy, by simp⟩ hI⟩

end Comp

variable {X' : BordismPoints ε} (e : X.DiffeoRep X')

/-- The arc from a point of the source over a bijection. -/
theorem exists_isPreconnected_mem_arcs {q : ℝ × BordismAmbient}
    (hq : q ∈ (arcs e).toSubmanifold.carrier) :
    ∃ S, IsPreconnected S ∧ S ⊆ (arcs e).toSubmanifold.carrier ∧ q ∈ S ∧
      (∃ x, (0, x) ∈ S) ∧ ∃ y, ((arcs e).length, y) ∈ S := by
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := e.carrier_arcsCurve ▸ hq
  have hsub : (univ : Set ℝ) ×ˢ {u} ⊆ X.toSubmanifold.cylinder.carrier :=
    fun r hr ↦ ⟨trivial, hr.2.symm ▸ hp.2⟩
  refine ⟨arcsMap e.toFun '' (univ ×ˢ {u}),
    (isPreconnected_univ.prod isPreconnected_singleton).image _
      (e.isSignedMap_arcsMap.2.1.continuousOn.mono hsub),
    (image_mono hsub).trans e.carrier_arcsCurve.symm.subset, ⟨(t, u), ⟨trivial, rfl⟩, rfl⟩,
    ⟨u, (0, u), ⟨trivial, rfl⟩, ?_⟩, ⟨e.toFun u, (1, u), ⟨trivial, rfl⟩, ?_⟩⟩
  · exact Prod.ext rfl (arcsPosition_of_le _ (by norm_num) u)
  · exact Prod.ext rfl (arcsPosition_of_ge _ (by norm_num) u)

/-- The arcs over a bijection between one-point objects form one arc. -/
theorem isPreconnected_arcs (h : X.toSubmanifold.carrier.Subsingleton) :
    IsPreconnected (arcs e).toSubmanifold.carrier := by
  rw [show (arcs e).toSubmanifold.carrier = _ from e.carrier_arcsCurve]
  exact (isPreconnected_univ.prod h.isPreconnected).image _ e.isSignedMap_arcsMap.2.1.continuousOn

end MooreBordism

end Canon
