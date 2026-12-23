import Canon.Other.Proofs.Lemmas.TQFT.Extended.ComponentSplit
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ConnectedShape

/-!
# Every bordism is built from arcs and elbows

Cutting off one component at a time, a Moore bordism between zero-manifolds is, up to isomorphism,
obtained by composition and disjoint union from arcs over bijections and from connected elbows of
either direction, one pair for each sign.

## Main results

* `MooreBordism.induction_arcs_elbows`: a property of bordisms which is invariant under
  isomorphism, composition and disjoint union and holds for arcs and elbows holds for all bordisms.
-/

open Set Function CategoryTheory

noncomputable section

namespace Canon

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace BordismPoints

/-- An object without points is the empty object. -/
theorem eq_empty_of_carrier (h : X.toSubmanifold.carrier = ∅) : X = BordismPoints.empty := by
  refine BordismPoints.ext (SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  have h₀ : (BordismPoints.empty (ε := ε)).toSubmanifold.carrier = ∅ := rfl
  exact ⟨by rw [h, h₀], fun v a ↦ iff_of_false
    (fun hv ↦ by simpa [h] using (X.toSubmanifold.isTangentFrame hv).1)
    fun hv ↦ by simpa [h₀] using ((BordismPoints.empty (ε := ε)).toSubmanifold.isTangentFrame hv).1⟩

/-- Two pairs of points with matching signs are in bijection. -/
theorem nonempty_diffeo_pair {Z : BordismPoints ε} {x x' p q : BordismAmbient} {a a' : ε}
    (hX : X.toSubmanifold.carrier = {x, x'}) (hne : x ≠ x')
    (hZ : Z.toSubmanifold.carrier = {p, q}) (hne' : p ≠ q)
    (hx : X.toSubmanifold.HasSign x Fin.elim0 a) (hx' : X.toSubmanifold.HasSign x' Fin.elim0 a')
    (hp : Z.toSubmanifold.HasSign p Fin.elim0 a) (hq : Z.toSubmanifold.HasSign q Fin.elim0 a') :
    Nonempty (X.DiffeoRep Z) := by
  classical
  refine ⟨DiffeoRep.ofBijOn (fun u ↦ if u = x then p else q) (fun u ↦ if u = p then x else x')
    (fun u _ ↦ ?_) (fun u _ ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_) fun u b hb ↦ ?_⟩
  · rw [hZ]
    by_cases h : u = x <;> simp [h]
  · rw [hX]
    by_cases h : u = p <;> simp [h]
  · rw [hX] at hu
    rcases hu with rfl | rfl <;> simp [hne.symm, hne'.symm]
  · rw [hZ] at hu
    rcases hu with rfl | rfl <;> simp [hne.symm, hne'.symm]
  · have hu := (X.toSubmanifold.isTangentFrame hb).1
    rw [hX] at hu
    rcases hu with rfl | rfl
    · rw [if_pos rfl, SignedSubmanifold.hasSign_unique hb hx]; exact hp
    · rw [if_neg hne.symm, SignedSubmanifold.hasSign_unique hb hx']; exact hq

/-- Two points of one sign are in bijection. -/
theorem nonempty_diffeo_singleton {Z : BordismPoints ε} {x p : BordismAmbient} {a : ε}
    (hX : X.toSubmanifold.carrier = {x}) (hZ : Z.toSubmanifold.carrier = {p})
    (hx : X.toSubmanifold.HasSign x Fin.elim0 a) (hp : Z.toSubmanifold.HasSign p Fin.elim0 a) :
    Nonempty (X.DiffeoRep Z) := by
  refine ⟨DiffeoRep.ofBijOn (fun _ ↦ p) (fun _ ↦ x) (fun u _ ↦ by simp [hZ])
    (fun u _ ↦ by simp [hX]) (fun u hu ↦ ?_) (fun u hu ↦ ?_) fun u b hb ↦ ?_⟩
  · rw [hX] at hu; exact hu.symm
  · rw [hZ] at hu; exact hu.symm
  · have hu := (X.toSubmanifold.isTangentFrame hb).1
    rw [hX] at hu
    obtain rfl : u = x := hu
    rwa [SignedSubmanifold.hasSign_unique hb hx]

end BordismPoints

namespace MooreBordism

variable (hε : ∀ a b : ε, b = a ∨ b = -a)
  (P : ∀ {X Y : BordismPoints ε}, MooreBordism X Y → Prop)
  (iso : ∀ {X Y : BordismPoints ε} {M N : MooreBordism X Y}, Nonempty (M ≅ N) → P M → P N)
  (arcs' : ∀ {X Y : BordismPoints ε} (e : X.DiffeoRep Y), P (arcs e))
  (comp' : ∀ {X Y Z : BordismPoints ε} {M : MooreBordism X Y} {N : MooreBordism Y Z},
    P M → P N → P (M.comp N))
  (elbows : ∀ a : ε, ∃ (Z : BordismPoints ε) (p q : BordismAmbient),
    Z.toSubmanifold.carrier = {p, q} ∧ p ≠ q ∧ Z.toSubmanifold.HasSign p Fin.elim0 a ∧
      Z.toSubmanifold.HasSign q Fin.elim0 (-a) ∧
      ∃ (C : MooreBordism BordismPoints.empty Z) (D : MooreBordism Z BordismPoints.empty),
        IsPreconnected C.toSubmanifold.carrier ∧ IsPreconnected D.toSubmanifold.carrier ∧
          P C ∧ P D)

include hε iso arcs' comp' elbows in
/-- A connected bordism is a composite of arcs and elbows up to isomorphism. -/
theorem of_isPreconnected (M : MooreBordism X Y) (hM : IsPreconnected M.toSubmanifold.carrier)
    (hne : M.toSubmanifold.carrier.Nonempty) : P M := by
  suffices ∃ N : MooreBordism X Y, IsPreconnected N.toSubmanifold.carrier ∧
      N.toSubmanifold.carrier.Nonempty ∧ P N by
    obtain ⟨N, hN, hN', hPN⟩ := this
    exact iso (nonempty_iso_of_isPreconnected hε hN hM hN' hne) hPN
  by_cases hz : ∃ z, M.IsEnd z
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hl⟩ := M.exists_linked hz
    have hz' : M.IsEnd z' := by
      obtain ⟨δ, hδ, h₁, -⟩ := hl.symm
      exact (h₁.isEnd hδ).2.1
    have hends : ∀ w, M.IsEnd w → w = z ∨ w = z' := fun w hw ↦ ends_eq_of_isPreconnected hM hl hw
    clear hne
    rcases z with x | y <;> rcases z' with x' | y'
    · have hne : x ≠ x' := fun h ↦ hl.ne (congrArg Sum.inl h)
      have hX : X.toSubmanifold.carrier = {x, x'} := Subset.antisymm
        (fun w hw ↦ (hends (.inl w) hw).imp Sum.inl_injective.eq_iff.1
          fun h ↦ Sum.inl_injective h)
        (insert_subset hz (singleton_subset_iff.2 hz'))
      obtain rfl : Y = BordismPoints.empty := BordismPoints.eq_empty_of_carrier
        (eq_empty_of_forall_notMem fun w hw ↦ (hends (.inr w) hw).elim nofun nofun)
      obtain ⟨a, ha⟩ := X.exists_hasSign_point hz
      obtain ⟨b, hb⟩ := X.exists_hasSign_point hz'
      obtain rfl := (hl.hasSign_eq (a := a) (b := b) ha hb).1 rfl
      obtain ⟨Z, p, q, hZ, hpq, hp, hq, -, D, -, hD, -, hPD⟩ := elbows a
      obtain ⟨e⟩ := BordismPoints.nonempty_diffeo_pair hX hne hZ hpq ha hb hp hq
      refine ⟨(arcs e).comp D, isPreconnected_comp_left _ _ hD (fun r hr ↦ ?_)
        ⟨p, hZ ▸ Or.inl rfl⟩, ⟨_, endPoint_mem _ (z := .inl x) hz⟩, comp' (arcs' e) hPD⟩
      obtain ⟨S, hS, hSA, hrS, -, hy⟩ := exists_isPreconnected_mem_arcs e hr
      exact ⟨S, hS, hSA, hrS, hy⟩
    · have hX : X.toSubmanifold.carrier = {x} := Subset.antisymm
        (fun w hw ↦ (hends (.inl w) hw).elim (fun h ↦ Sum.inl_injective h) nofun)
        (singleton_subset_iff.2 hz)
      have hY : Y.toSubmanifold.carrier = {y'} := Subset.antisymm
        (fun w hw ↦ (hends (.inr w) hw).elim nofun fun h ↦ Sum.inr_injective h)
        (singleton_subset_iff.2 hz')
      obtain ⟨a, ha⟩ := X.exists_hasSign_point hz
      obtain ⟨b, hb⟩ := Y.exists_hasSign_point hz'
      obtain rfl := (hl.hasSign_eq (a := a) (b := b) ha hb).2 nofun
      obtain ⟨e⟩ := BordismPoints.nonempty_diffeo_singleton hX hY ha hb
      exact ⟨arcs e, isPreconnected_arcs e (hX ▸ subsingleton_singleton),
        ⟨_, endPoint_mem _ (z := .inl x) hz⟩, arcs' e⟩
    · have hX : X.toSubmanifold.carrier = {x'} := Subset.antisymm
        (fun w hw ↦ (hends (.inl w) hw).elim nofun fun h ↦ Sum.inl_injective h)
        (singleton_subset_iff.2 hz')
      have hY : Y.toSubmanifold.carrier = {y} := Subset.antisymm
        (fun w hw ↦ (hends (.inr w) hw).elim (fun h ↦ Sum.inr_injective h) nofun)
        (singleton_subset_iff.2 hz)
      obtain ⟨a, ha⟩ := X.exists_hasSign_point hz'
      obtain ⟨b, hb⟩ := Y.exists_hasSign_point hz
      obtain rfl := (hl.symm.hasSign_eq (a := a) (b := b) ha hb).2 nofun
      obtain ⟨e⟩ := BordismPoints.nonempty_diffeo_singleton hX hY ha hb
      exact ⟨arcs e, isPreconnected_arcs e (hX ▸ subsingleton_singleton),
        ⟨_, endPoint_mem _ (z := .inl x') hz'⟩, arcs' e⟩
    · have hne : y ≠ y' := fun h ↦ hl.ne (congrArg Sum.inr h)
      have hY : Y.toSubmanifold.carrier = {y, y'} := Subset.antisymm
        (fun w hw ↦ (hends (.inr w) hw).imp (fun h ↦ Sum.inr_injective h)
          fun h ↦ Sum.inr_injective h)
        (insert_subset hz (singleton_subset_iff.2 hz'))
      obtain rfl : X = BordismPoints.empty := BordismPoints.eq_empty_of_carrier
        (eq_empty_of_forall_notMem fun w hw ↦ (hends (.inl w) hw).elim nofun nofun)
      obtain ⟨a, ha⟩ := Y.exists_hasSign_point hz
      obtain ⟨b, hb⟩ := Y.exists_hasSign_point hz'
      obtain rfl := (hl.hasSign_eq (a := a) (b := b) ha hb).1 rfl
      obtain ⟨Z, p, q, hZ, hpq, hp, hq, C, -, hC, -, hPC, -⟩ := elbows a
      obtain ⟨e⟩ := BordismPoints.nonempty_diffeo_pair hZ hpq hY hne hp hq ha hb
      refine ⟨C.comp (arcs e), isPreconnected_comp_right _ _ hC (fun r hr ↦ ?_)
        ⟨p, hZ ▸ Or.inl rfl⟩, ⟨_, endPoint_mem _ (z := .inr y) hz⟩, comp' hPC (arcs' e)⟩
      obtain ⟨S, hS, hSA, hrS, hx, -⟩ := exists_isPreconnected_mem_arcs e hr
      exact ⟨S, hS, hSA, hrS, hx⟩
  · push Not at hz
    obtain ⟨r, hr⟩ := hne
    obtain ⟨v, a, -⟩ := M.toSubmanifold.exists_hasSign hr
    obtain rfl : X = BordismPoints.empty :=
      BordismPoints.eq_empty_of_carrier (eq_empty_of_forall_notMem fun w ↦ hz (.inl w))
    obtain rfl : Y = BordismPoints.empty :=
      BordismPoints.eq_empty_of_carrier (eq_empty_of_forall_notMem fun w ↦ hz (.inr w))
    obtain ⟨Z, p, q, hZ, -, -, -, C, D, hC, hD, hPC, hPD⟩ := elbows a
    have hpZ : p ∈ Z.toSubmanifold.carrier := hZ ▸ Or.inl rfl
    have hCp : (C.length, p) ∈ C.toSubmanifold.carrier :=
      (C.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hpZ⟩
    exact ⟨C.comp D, isPreconnected_comp_left _ _ hD
      (fun r hr ↦ ⟨_, hC, subset_rfl, hr, p, hCp⟩) ⟨p, hpZ⟩,
      ⟨_, Or.inl ⟨le_rfl, hCp⟩⟩, comp' hPC hPD⟩

variable (disjUnion' : ∀ {X Y X' Y' : BordismPoints ε} {M : MooreBordism X Y}
  {N : MooreBordism X' Y'}, P M → P N → P (M.disjUnion N))

include hε iso arcs' comp' elbows disjUnion' in
/-- A property of bordisms which is invariant under isomorphism, composition and disjoint union and
holds for arcs over bijections and for connected elbows holds for all bordisms. -/
theorem induction_arcs_elbows (M : MooreBordism X Y) : P M := by
  suffices ∀ n, ∀ {X Y : BordismPoints ε} (M : MooreBordism X Y),
      (connectedComponentIn M.toSubmanifold.carrier '' M.toSubmanifold.carrier).ncard ≤ n → P M from
    this _ M le_rfl
  intro n
  induction n with
  | zero =>
    intro X Y M hn
    have h0 : M.toSubmanifold.carrier = ∅ :=
      image_eq_empty.1 ((ncard_eq_zero M.finite_components).1 (Nat.le_zero.1 hn))
    have hnoend : ∀ z, ¬ M.IsEnd z := fun z hz ↦ (h0.subset (M.endPoint_mem hz)).elim
    obtain rfl : X = BordismPoints.empty :=
      BordismPoints.eq_empty_of_carrier (eq_empty_of_forall_notMem fun w ↦ hnoend (.inl w))
    obtain rfl : Y = BordismPoints.empty :=
      BordismPoints.eq_empty_of_carrier (eq_empty_of_forall_notMem fun w ↦ hnoend (.inr w))
    have h0' : (arcs (.refl (BordismPoints.empty (ε := ε)))).toSubmanifold.carrier = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq ↦ ?_
      obtain ⟨S, -, hSA, -, ⟨x, hx⟩, -⟩ := exists_isPreconnected_mem_arcs _ hq
      exact (((arcs _).mem_iff_of_neg le_rfl).1.1 (hSA hx)).2.elim
    have hcirc : ∀ N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty,
        N.toSubmanifold.carrier = ∅ → IsEmpty N.circles := fun N hN ↦ isEmpty_coe_sort.2
      (eq_empty_of_forall_notMem fun C ⟨δ, _, hδ, _, _, _⟩ ↦ (hN.subset (hδ.mem 0)).elim)
    have := hcirc M h0
    have := hcirc _ h0'
    refine iso (nonempty_iso_of_shape (M := arcs (.refl _)) (N := M) (fun z z' h ↦ ?_)
      (Equiv.equivOfIsEmpty _ _) fun C ↦ isEmptyElim C) (arcs' _)
    obtain ⟨δ, hδ, -, -⟩ := h
    exact (h0'.subset (hδ.mem 0)).elim
  | succ n ih =>
    intro X Y M hn
    rcases eq_empty_or_nonempty M.toSubmanifold.carrier with h0 | ⟨p, hp⟩
    · exact ih M (by simp [h0])
    set C := connectedComponentIn M.toSubmanifold.carrier p
    have hCs : C ⊆ M.toSubmanifold.carrier := connectedComponentIn_subset _ _
    have hCc : IsClosed C := M.isClosed_component p
    set U : Set (ℝ × BordismAmbient) :=
      (⋃ D ∈ connectedComponentIn M.toSubmanifold.carrier '' M.toSubmanifold.carrier \ {C}, D)ᶜ
    have hUo : IsOpen U := by
      refine (((M.finite_components.sdiff (t := {C})).isClosed_biUnion) fun D hD ↦ ?_).isOpen_compl
      obtain ⟨⟨q, -, rfl⟩, -⟩ := hD
      exact M.isClosed_component q
    have hinter : M.toSubmanifold.carrier ∩ U = C := by
      refine Subset.antisymm (fun q hq ↦ ?_) fun q hq ↦ ⟨hCs hq, fun hq' ↦ ?_⟩
      · by_contra hqC
        exact hq.2 (mem_biUnion ⟨mem_image_of_mem _ hq.1,
          fun h ↦ hqC (h ▸ mem_connectedComponentIn hq.1)⟩ (mem_connectedComponentIn hq.1))
      · obtain ⟨D, ⟨⟨r, -, rfl⟩, hD⟩, hqD⟩ := mem_iUnion₂.1 hq'
        exact hD ((connectedComponentIn_eq hqD).trans (connectedComponentIn_eq hq).symm)
    have hC : IsClosed (M.toSubmanifold.carrier ∩ U) := hinter.symm ▸ hCc
    obtain ⟨e⟩ := M.nonempty_iso_split hUo hC
    refine iso ⟨e.symm⟩ (comp' (arcs' _) (comp' (disjUnion' ?_ ?_) (arcs' _)))
    · refine of_isPreconnected hε P iso arcs' comp' elbows _ ?_ ?_ <;>
        rw [carrier_part, hinter]
      exacts [isPreconnected_connectedComponentIn, ⟨p, mem_connectedComponentIn hp⟩]
    · refine ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hn))
      rw [carrier_part, hinter]
      refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨C, mem_image_of_mem _ hp, ?_⟩)
        M.finite_components
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨q, hq.1, Subset.antisymm ?_ (connectedComponentIn_mono q inter_subset_left)⟩
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hq.1) fun r hr ↦
            ⟨connectedComponentIn_subset _ _ hr, fun hrC ↦ hq.2 ?_⟩
        have : connectedComponentIn M.toSubmanifold.carrier q = C :=
          (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hrC).symm
        exact this ▸ mem_connectedComponentIn hq.1
      · rintro ⟨q, hq, hqC⟩
        exact hq.2 (hqC ▸ mem_connectedComponentIn hq)

end MooreBordism

end Canon
