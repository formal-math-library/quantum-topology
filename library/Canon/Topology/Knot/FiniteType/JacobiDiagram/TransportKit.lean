import Canon.Topology.Knot.FiniteType.JacobiDiagram.GlueWalk


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₁ u₂ u₃

section Single

variable {X : TangleSkeleton} {Y : Type u₂}

theorem eq_of_ends_eq_of_pair_eq {D D' : JacobiDiagram X Y} (he : D.ends = D'.ends)
    (hp : ∀ e ∈ D.ends, D.pair e = D'.pair e) : D = D' := by
  refine JacobiDiagram.ext he (funext fun e => ?_)
  by_cases h : e ∈ D.ends
  · exact hp e h
  · rw [(D.pair_eq_self e).2 h, (D'.pair_eq_self e).2 (he ▸ h)]

variable (R : Type u₁) [CommRing R]

theorem ofPairing_eq_single {D : JacobiDiagram X Y} {E : Finset (HalfEdge X Y)}
    {p : HalfEdge X Y → HalfEdge X Y} (hE : D.ends = E) (hp : ∀ e ∈ E, D.pair e = p e) :
    ofPairing R E p = .single D 1 := by
  have h : ∃ D' : JacobiDiagram X Y, D'.ends = E ∧ ∀ e ∈ E, D'.pair e = p e := ⟨D, hE, hp⟩
  rw [ofPairing, dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := h.choose_spec
  exact eq_of_ends_eq_of_pair_eq (h1.trans hE.symm) fun e he =>
    (h2 e (h1 ▸ he)).trans (hp e (h1 ▸ he)).symm

theorem ofPairing_ends_pair (D : JacobiDiagram X Y) : ofPairing R D.ends D.pair = .single D 1 :=
  ofPairing_eq_single R rfl fun _ _ => rfl

theorem _root_.JacobiWheels.ofPairing_congr {E E' : Finset (HalfEdge X Y)}
    {p q : HalfEdge X Y → HalfEdge X Y} (hE : E = E') (hpq : ∀ e ∈ E, p e = q e) :
    ofPairing R E p = ofPairing R E' q := by
  subst hE
  by_cases h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e
  · obtain ⟨D, hD, hDp⟩ := h
    rw [ofPairing_eq_single R hD hDp,
      ofPairing_eq_single R hD fun e he => (hDp e he).trans (hpq e he)]
  · have h' : ¬ ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = q e :=
      fun ⟨D, hD, hDq⟩ => h ⟨D, hD, fun e he => (hDq e he).trans (hpq e he).symm⟩
    rw [ofPairing, ofPairing, dif_neg h, dif_neg h']

end Single

section Transport

variable {X X' : TangleSkeleton} {Y : Type u₂} {Y' : Type u₃}

structure IsDiagramMap (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) : Prop where
  injOn : Set.InjOn f D.ends
  inner : ∀ v, ∃ w r, ∀ k, f (.inner v k) = .inner w (k + r)
  not_inner : ∀ e ∈ D.ends, e.isInner = false → (f e).isInner = false

theorem mem_image_iff_of_inst {α : Type u₂} {β : Type u₃} {inst : DecidableEq β} {f : α → β}
    {s : Finset α} {b : β} : b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := by
  letI := inst
  exact Finset.mem_image

theorem existsUnique_preimage [DecidableEq Y'] {f : HalfEdge X Y → HalfEdge X' Y'}
    {D : JacobiDiagram X Y}
    (hf : Set.InjOn f D.ends) {e : HalfEdge X' Y'} (he : e ∈ D.ends.image f) :
    ∃! x, x ∈ D.ends ∧ f x = e := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  exact ⟨x, ⟨hx, rfl⟩, fun x' hx' => hf hx'.1 hx hx'.2⟩

def transportPair [DecidableEq Y'] (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y)
    (hf : Set.InjOn f D.ends) (e : HalfEdge X' Y') : HalfEdge X' Y' :=
  if he : e ∈ D.ends.image f then
    f (D.pair (D.ends.choose (f · = e) (existsUnique_preimage hf he)))
  else e

theorem transportPair_apply [DecidableEq Y'] {f : HalfEdge X Y → HalfEdge X' Y'}
    {D : JacobiDiagram X Y} (hf : Set.InjOn f D.ends) {x : HalfEdge X Y} (hx : x ∈ D.ends) :
    transportPair f D hf (f x) = f (D.pair x) := by
  have he : f x ∈ D.ends.image f := Finset.mem_image_of_mem f hx
  rw [transportPair, dif_pos he,
    hf (Finset.choose_mem _ _ _) hx (Finset.choose_property (f · = f x) _ _)]

theorem transportPair_of_not_mem [DecidableEq Y'] {f : HalfEdge X Y → HalfEdge X' Y'}
    {D : JacobiDiagram X Y} (hf : Set.InjOn f D.ends) {e : HalfEdge X' Y'}
    (he : e ∉ D.ends.image f) : transportPair f D hf e = e :=
  dif_neg he

def transportDiagram [DecidableEq Y'] (f : HalfEdge X Y → HalfEdge X' Y')
    (D : JacobiDiagram X Y) (hf : IsDiagramMap f D) : JacobiDiagram X' Y' where
  ends := D.ends.image f
  pair := transportPair f D hf.injOn
  pair_pair e := by
    by_cases he : e ∈ D.ends.image f
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      rw [transportPair_apply hf.injOn hx,
        transportPair_apply hf.injOn (JacobiWheels.pair_mem_ends_of_mem hx), D.pair_pair]
    · rw [transportPair_of_not_mem hf.injOn he, transportPair_of_not_mem hf.injOn he]
  pair_eq_self e := by
    by_cases he : e ∈ D.ends.image f
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      rw [transportPair_apply hf.injOn hx]
      refine iff_of_false (fun h => ?_) (not_not.2 he)
      exact (D.pair_eq_self x).1 (hf.injOn (JacobiWheels.pair_mem_ends_of_mem hx) hx h) hx
    · exact iff_of_true (transportPair_of_not_mem hf.injOn he) he
  inner_mem w k k' h := by
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 h
    rcases x with ⟨v, l⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · obtain ⟨w', r, hw⟩ := hf.inner v
      rw [hw] at hfx
      obtain ⟨rfl, -⟩ := HalfEdge.inner.inj hfx
      refine Finset.mem_image.2 ⟨.inner v (k' - r), D.inner_mem v l _ hx, ?_⟩
      rw [hw, sub_add_cancel]
    · have := hf.not_inner _ hx rfl
      rw [hfx] at this
      cases this
    · have := hf.not_inner _ hx rfl
      rw [hfx] at this
      cases this

theorem transportDiagram_ends [DecidableEq Y'] {f : HalfEdge X Y → HalfEdge X' Y'}
    {D : JacobiDiagram X Y} (hf : IsDiagramMap f D) :
    (transportDiagram f D hf).ends = D.ends.image f :=
  rfl

theorem transportDiagram_pair [DecidableEq Y'] {f : HalfEdge X Y → HalfEdge X' Y'}
    {D : JacobiDiagram X Y} (hf : IsDiagramMap f D) {x : HalfEdge X Y} (hx : x ∈ D.ends) :
    (transportDiagram f D hf).pair (f x) = f (D.pair x) :=
  transportPair_apply hf.injOn hx

variable (R : Type u₁) [CommRing R]

theorem transport_eq_single [DecidableEq Y'] (f : HalfEdge X Y → HalfEdge X' Y')
    (D : JacobiDiagram X Y) (hf : IsDiagramMap f D) :
    transport R f D = .single (transportDiagram f D hf) 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  rw [transport]
  refine ofPairing_eq_single R (Finset.ext fun e => ?_) fun e he => ?_
  · rw [transportDiagram_ends, mem_image_iff_of_inst, mem_image_iff_of_inst]
  · obtain ⟨x, hx, rfl⟩ := mem_image_iff_of_inst.1 he
    rw [transportDiagram_pair hf hx, hf.injOn.leftInvOn_invFunOn hx]

theorem exists_transport_eq_single (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y)
    (hf : IsDiagramMap f D) : ∃ F : JacobiDiagram X' Y', transport R f D = .single F 1 := by
  classical
  exact ⟨_, transport_eq_single R f D hf⟩

theorem transport_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (f : HalfEdge X Y → HalfEdge X' Y') (hf : Set.InjOn f D'.ends) :
    transport R f D' = transport R (f ∘ σ) D := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  have hσ : Set.InjOn (f ∘ σ) D.ends := fun a ha b hb hab =>
    σ.injective (hf ((mem_ends_iff_of_isRelabel h a).2 ha) ((mem_ends_iff_of_isRelabel h b).2 hb)
      hab)
  rw [transport, transport]
  refine JacobiWheels.ofPairing_congr R (Finset.ext fun e => ?_) fun e he => ?_
  · rw [mem_image_iff_of_inst, mem_image_iff_of_inst]
    refine ⟨fun ⟨x, hx, hxe⟩ => ⟨σ.symm x, ?_, by
        rw [Function.comp_apply, Equiv.apply_symm_apply, hxe]⟩,
      fun ⟨x, hx, hxe⟩ => ⟨σ x, (mem_ends_iff_of_isRelabel h x).2 hx, hxe⟩⟩
    rw [← mem_ends_iff_of_isRelabel h, Equiv.apply_symm_apply]
    exact hx
  · obtain ⟨x, hx, rfl⟩ := mem_image_iff_of_inst.1 he
    have hx' : σ.symm x ∈ D.ends := by
      rw [← mem_ends_iff_of_isRelabel h, Equiv.apply_symm_apply]
      exact hx
    have e1 : f x = (f ∘ σ) (σ.symm x) := by rw [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hf.leftInvOn_invFunOn hx, e1, hσ.leftInvOn_invFunOn hx', Function.comp_apply,
      ← h (σ.symm x), Equiv.apply_symm_apply]

end Transport

section STU

variable {X : TangleSkeleton} {Y : Type u₂}

theorem swap_foot_leg {inst : DecidableEq (HalfEdge X Y)} (j j' : Fin X.circles ⊕ Fin X.arcs)
    (t t' : ℕ) (y : Y) (n : ℕ) :
    @Equiv.swap _ inst (.foot j t) (.foot j' t') (.leg y n) = .leg y n :=
  @Equiv.swap_apply_of_ne_of_ne _ inst _ _ _ nofun nofun

theorem legIndices_eq_of_isSTU₂₃ {S T U : JacobiDiagram X Y} (h : IsSTU S T U) (y : Y) :
    U.legIndices y = T.legIndices y := by
  obtain ⟨v, j, t, t', -, -, -, hTU, -⟩ := h
  exact JacobiWheels.legIndices_eq_of_isRelabel hTU fun n => swap_foot_leg _ _ _ _ y n

theorem legIndices_eq_of_isSTU₁₂ {S T U : JacobiDiagram X Y} (h : IsSTU S T U) (y : Y) :
    T.legIndices y = S.legIndices y := by
  obtain ⟨v, j, t, t', -, hS0, -, -, hT⟩ := h
  have hmemk : ∀ k, HalfEdge.inner v k ∈ S.ends := fun k => S.inner_mem v 0 k (by
    by_contra hn
    have := (S.pair_eq_self _).2 hn
    rw [hS0] at this
    cases this)
  ext n
  rw [mem_legIndices, mem_legIndices, ← not_iff_not, ← T.pair_eq_self, ← S.pair_eq_self, hT,
    if_neg nofun, if_neg nofun, if_neg (by rintro ⟨k, hk⟩; cases hk)]
  split_ifs with h1 h2
  · refine iff_of_false nofun fun hp => (S.pair_eq_self _).1 hp ?_
    rw [h1]
    exact JacobiWheels.pair_mem_ends_of_mem (hmemk 1)
  · refine iff_of_false nofun fun hp => (S.pair_eq_self _).1 hp ?_
    rw [h2]
    exact JacobiWheels.pair_mem_ends_of_mem (hmemk 2)
  · exact Iff.rfl

variable (R : Type u₁) [CommRing R]

theorem relator_legHomogeneous {asihx : Bool} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R asihx r) (y : Y) : LegHomogeneous R y r := by
  cases hr with
  | @iso D D' h =>
    refine legHomogeneous_pair R y (card_legIndices_eq_of_isIso h y) _ fun E h1 h2 => ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, sub_zero]
  | @as D D' _ h =>
    refine legHomogeneous_pair R y (D := D) (D' := D') (by rw [legIndices_eq_of_isAS h]) _
      fun E h1 h2 => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero]
  | @ihx D₁ D₂ D₃ _ h =>
    refine ⟨(D₁.legIndices y).card, fun E hE => ?_⟩
    by_cases h1 : E = D₁
    · rw [h1]
    by_cases h2 : E = D₂
    · rw [h2, legIndices_eq_of_isIHX₁₂ h]
    by_cases h3 : E = D₃
    · rw [h3, legIndices_eq_of_isIHX₂₃ h, legIndices_eq_of_isIHX₁₂ h]
    refine absurd ?_ (Finsupp.mem_support_iff.1 hE)
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h1,
      Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, add_zero, add_zero]
  | @stu S T U h =>
    refine ⟨(S.legIndices y).card, fun E hE => ?_⟩
    by_cases h1 : E = S
    · rw [h1]
    by_cases h2 : E = T
    · rw [h2, legIndices_eq_of_isSTU₁₂ h]
    by_cases h3 : E = U
    · rw [h3, legIndices_eq_of_isSTU₂₃ h, legIndices_eq_of_isSTU₁₂ h]
    refine absurd ?_ (Finsupp.mem_support_iff.1 hE)
    rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne h1,
      Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, sub_zero, add_zero]

end STU

end JacobiDiagram
