/-
The multicurve induced under a 2–3 move by an essential one is essential.
-/
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Marks

/-!
# The induced multicurve is essential

Weights that single out a component of the induced multicurve are carried from weights of the arcs
before the move, and those single out one component there.  The signed numbers of arcs of the two
components give equal fluxes on the sides outside the bipyramid, so if the first component is
null-homologous, so is the second.

## Main results

* `SpineCalculus.MoveTransport.isEssential_induced`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The weight `1` or `-1` by the direction at an arc of non-zero weight. -/
def unitWeight (p : Bool × ℤ) : Bool × ℤ :=
  (p.1, if p.2 = 0 then 0 else if p.1 then 1 else -1)

/-- The unit weights follow a change of direction. -/
theorem unitWeight_negItem (p : Bool × ℤ) :
    unitWeight (DartSurface.negItem p) = DartSurface.negItem (unitWeight p) := by
  obtain ⟨b, z⟩ := p
  by_cases hz : z = 0 <;> cases b <;> simp [unitWeight, DartSurface.negItem, hz]

/-- Arcs weighted on one component give its signed numbers of arcs. -/
theorem componentTurning_eq_sum (γ : T.NormalMulticurve)
    {W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    (hfst : ∀ t a c, (W t a c).map Prod.fst = γ.arcs t a c) {x : T.Tet × Fin 4 × Fin 4 × ℕ}
    (hsupp : ∀ t a c j, j < (γ.arcs t a c).length →
      (weightAt W (t, a, c, j) ≠ 0 ↔ γ.SameComponent x (t, a, c, j)))
    (t : T.Tet) (a c : Fin 4) :
    γ.componentTurning x t a c = (((W t a c).map unitWeight).map Prod.snd).sum := by
  classical
  have hl : (W t a c).length = (γ.arcs t a c).length := by rw [← hfst, List.length_map]
  rw [NormalMulticurve.componentTurning, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_)
  simp only [List.length_ofFn] at h1
  have hi : i < (W t a c).length := hl ▸ h1
  have e1 : ((W t a c)[i]).1 = (γ.arcs t a c)[i] := by
    simp [← hfst]
  have e2 : weightAt W (t, a, c, i) = ((W t a c)[i]).2 := by
    simp [weightAt, List.getElem?_eq_getElem hi]
  simp only [List.getElem_ofFn, List.getElem_map, unitWeight, Fin.getElem_fin]
  rw [e1]
  by_cases hs : ((W t a c)[i]).2 = 0
  · rw [if_pos hs, if_neg fun h => (hsupp t a c i h1).2 h (e2.trans hs)]
  · rw [if_neg hs, if_pos ((hsupp t a c i h1).1 fun h => hs (e2.symm.trans h))]

/-- The weights of the crossings of a side, summed. -/
theorem sum_fromCorner (W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)) (t : T.Tet)
    (a c d : Fin 4) :
    ((fromCorner DartSurface.negItem W t a c d).map Prod.snd).sum =
      ((W t a c).map Prod.snd).sum - ((W t a d).map Prod.snd).sum := by
  have hneg : ∀ l : List (Bool × ℤ), ((l.map DartSurface.negItem).map Prod.snd).sum =
      -(l.map Prod.snd).sum := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp [DartSurface.negItem]
      ring
  rw [fromCorner, List.map_append, List.sum_append, hneg, List.map_reverse, List.sum_reverse]
  ring

variable {m : TwoThreeMove T T'}

/-- Carried fitting weights have the flux of the weights before on corresponding sides. -/
theorem IsPushed.sideFlux_sideCorr {W : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)}
    {W' : T'.Tet → Fin 4 → Fin 4 → List (Bool × ℤ)} (h : IsPushed DartSurface.negItem m W W')
    (hW : IsFitted DartSurface.negItem W) {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4}
    {σ : Perm (Fin 4)} (hc : m.SideCorr x x' σ) {a : Fin 4} (ha : a ≠ x.2) :
    T'.sideFlux (fun t a c => ((W' t a c).map Prod.snd).sum) x'.1 (σ a) x'.2 =
      T.sideFlux (fun t a c => ((W t a c).map Prod.snd).sum) x.1 a x.2 := by
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a x.2 ha
  have hne : ∀ i, i ≠ 1 → π i ≠ x.2 := fun i hi => hb ▸ π.injective.ne hi
  have e := congrArg (fun l => (List.map Prod.snd l).sum)
    (h.fromCorner_sideCorr (fun p => by simp [DartSurface.negItem]) (commonAgree_oldList hW) hc
      (hne 0 (by decide)) (hne 2 (by decide)) (hne 3 (by decide))
      (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))
      (π.injective.ne (by decide : (2 : Fin 4) ≠ 3)))
  simp only [sum_fromCorner] at e
  rw [← hc.apply, ← hb, ← Perm.mul_apply, ← Perm.mul_apply, sideFlux_eq_sign _ x'.1 (σ * π),
    Perm.sign_mul, hc.sign, one_mul, sideFlux_eq _ x.1 π hπ, hπ]
  simp [Perm.mul_apply, e]

/-- **The multicurve induced by an essential one is essential.** -/
theorem isEssential_induced (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    {γ : T.NormalMulticurve} (hγ : γ.IsEssential) : (m.induced γ hT'.2).IsEssential := by
  intro t a c i hi hnull
  set γ' := m.induced γ hT'.2 with hγ'
  have hneg : Function.Involutive DartSurface.negItem := fun p => by simp [DartSurface.negItem]
  have hfst0 : ∀ q, Prod.fst (DartSurface.negItem q) = !q.1 := fun _ => rfl
  have hnil : ∀ {δ : Type} {l : List δ} {n : ℕ}, l.length = n → n = 0 → l = [] := fun h h0 =>
    List.eq_nil_of_length_eq_zero (h.trans h0)
  obtain ⟨W', hW', hfst', -, hsupp'⟩ := γ'.exists_componentList hT' hi
  obtain ⟨W, hpush, hW, hlen⟩ := exists_isPushed hneg hT γ (m := m) hW' fun t a c => by
    rw [← List.length_map (f := Prod.fst), hfst']
    rfl
  have hWself : ∀ t a, W t a a = [] := fun t a => hnil (hlen t a a) (by rw [γ.arcs_self]; rfl)
  have hfst : ∀ t a c, (W t a c).map Prod.fst = γ.arcs t a c := by
    have h1 : IsPushed not m (fun t a c => (W t a c).map Prod.fst) γ'.arcs := by
      have h2 := hpush.map Prod.fst hfst0
      simpa only [hfst'] using h2
    have h3 := h1.eq_of_length (isPushed_induced m γ) Bool.not_not
      (isFitted_map Prod.fst hfst0 hW) (γ.isFitted hT) (fun t a c => by simp [hlen])
      fun t a => by simp [hWself]
    exact fun t a c => congrFun (congrFun (congrFun h3 t) a) c
  have hW'self : ∀ t a, W' t a a = [] := fun t a => hnil (n := 0)
    (by rw [← List.length_map (f := Prod.fst), hfst', γ'.arcs_self]; rfl) rfl
  -- an arc of non-zero weight before the move, and the weights of its component
  obtain ⟨t₀, a₀, c₀, p₀, hp₀, hz₀⟩ : ∃ t a c, ∃ p ∈ W t a c, p.2 ≠ 0 := by
    by_contra! hzero
    have hall := (hpush.forall_iff hneg hW hWself hW'self (P := fun p => p.2 = 0)
      fun p => by simp [DartSurface.negItem]).1 hzero
    have hi' : i < (W' t a c).length := by
      rwa [← List.length_map (f := Prod.fst), hfst']
    refine (hsupp' t a c i hi).2 (.refl _) ?_
    simp [weightAt, List.getElem?_eq_getElem hi', hall t a c _ (List.getElem_mem hi')]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp₀
  have hy : j < (γ.arcs t₀ a₀ c₀).length := by rwa [← hlen]
  obtain ⟨V, hV, hfstV, -, hsuppV⟩ := γ.exists_componentList hT hy
  -- both weights together
  let flipP : Bool × ℤ × ℤ → Bool × ℤ × ℤ := fun p => (!p.1, -p.2.1, -p.2.2)
  let π₁ : Bool × ℤ × ℤ → Bool × ℤ := fun p => (p.1, p.2.1)
  let π₂ : Bool × ℤ × ℤ → Bool × ℤ := fun p => (p.1, p.2.2)
  let P : T.Tet → Fin 4 → Fin 4 → List (Bool × ℤ × ℤ) := fun t a c =>
    List.zipWith (fun p q => (p.1, p.2, q.2)) (W t a c) (V t a c)
  have hflipP : Function.Involutive flipP := fun p => by simp [flipP]
  have hπ₁ : ∀ p, π₁ (flipP p) = DartSurface.negItem (π₁ p) := fun _ => rfl
  have hπ₂ : ∀ p, π₂ (flipP p) = DartSurface.negItem (π₂ p) := fun _ => rfl
  have hlenV : ∀ t a c, (V t a c).length = (W t a c).length := fun t a c => by
    rw [hlen, ← hfstV, List.length_map]
  have hP₁ : ∀ t a c, (P t a c).map π₁ = W t a c := fun t a c =>
    List.ext_getElem (by simp [P, hlenV]) fun k h1 h2 => by simp [P, π₁]
  have hP₂ : ∀ t a c, (P t a c).map π₂ = V t a c := fun t a c =>
    List.ext_getElem (by simp [P, hlenV]) fun k h1 h2 => by
      have e : ((W t a c).map Prod.fst)[k]'(by simpa [hlenV] using h2) =
          ((V t a c).map Prod.fst)[k]'(by simpa using h2) := by
        simp only [hfst, hfstV]
      simp only [List.getElem_map] at e
      exact Prod.ext (by simpa [P, π₂] using e) (by simp [P, π₂])
  have hinj : Function.Injective fun p => (π₁ p, π₂ p) := fun p q h => by
    simp only [π₁, π₂, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.2)
  have hP : IsFitted flipP P := by
    intro t b a c d hab hcb hdb hac had hcd
    have e1 := hW t b a c d hab hcb hdb hac had hcd
    have e2 := hV t b a c d hab hcb hdb hac had hcd
    simp only [show W = fun t a c => (P t a c).map π₁ by simp only [hP₁],
      fromCorner_map π₁ hπ₁] at e1
    simp only [show V = fun t a c => (P t a c).map π₂ by simp only [hP₂],
      fromCorner_map π₂ hπ₂] at e2
    have hl := congrArg List.length e1
    simp only [List.length_map] at hl
    refine List.ext_getElem hl fun k h1 h2 => hinj (Prod.ext ?_ ?_)
    · have := List.getElem_of_eq e1 (i := k) (by simpa using h1)
      rwa [List.getElem_map, List.getElem_map] at this
    · have := List.getElem_of_eq e2 (i := k) (by simpa using h1)
      rwa [List.getElem_map, List.getElem_map] at this
  have hPself : ∀ t a, P t a a = [] := fun t a => by simp [P, hWself]
  set P' := pushLists flipP m P with hP'
  have hPP : IsPushed flipP m P P' := isPushed_pushLists m P
  have hP'self : ∀ t a, P' t a a = [] := pushLists_self m hPself
  have hP'₁ : ∀ t a c, (P' t a c).map π₁ = W' t a c := fun t a c => by
    rcases eq_or_ne a c with rfl | hac
    · rw [hP'self, hW'self]
      rfl
    · have h1 := hPP.map π₁ hπ₁
      simp only [hP₁] at h1
      exact h1.unique hpush t hac
  have hNV : IsFitted DartSurface.negItem fun t a c => (P' t a c).map π₂ :=
    isFitted_map π₂ hπ₂ (hPP.isFitted hflipP hP)
  have hNVfst : ∀ t a c, ((P' t a c).map π₂).map Prod.fst = γ'.arcs t a c := fun t a c => by
    rw [← hfst', ← hP'₁, List.map_map, List.map_map]
    rfl
  have hat : ∀ t a c k (hk : k < (P' t a c).length),
      weightAt W' (t, a, c, k) = ((P' t a c)[k]).2.1 ∧
        weightAt (fun t a c => (P' t a c).map π₂) (t, a, c, k) = ((P' t a c)[k]).2.2 :=
    fun t a c k hk => by simp [weightAt, ← hP'₁, π₁, π₂, hk]
  -- the two weights of the carried lists single out the same component
  have hsub : ∀ t a c, ∀ p ∈ P t a c, p.2.1 ≠ 0 → p.2.2 ≠ 0 := by
    obtain ⟨t₁, a₁, c₁, q, hq, hq₁, hq₂⟩ :
        ∃ t a c, ∃ p ∈ P' t a c, p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := by
      by_contra! hnone
      have hj₁ : j < (P t₀ a₀ c₀).length := by simp [P, hlenV, hj]
      have := (hPP.forall_iff hflipP hP hPself hP'self (P := fun p => p.2.1 ≠ 0 → p.2.2 = 0)
        fun p => by simp [flipP]).2 hnone t₀ a₀ c₀ _ (List.getElem_mem hj₁)
      have hV0 : ((V t₀ a₀ c₀)[j]'(by rwa [hlenV])).2 = 0 := by
        simpa [P] using this (by simpa [P] using hz₀)
      refine (hsuppV t₀ a₀ c₀ j hy).2 (.refl _) ?_
      simp [weightAt, List.getElem?_eq_getElem (show j < _ by rwa [hlenV]), hV0]
    obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨e₁, e₁'⟩ := hat t₁ a₁ c₁ k₁ hk₁
    refine (hPP.forall_iff hflipP hP hPself hP'self (P := fun p => p.2.1 ≠ 0 → p.2.2 ≠ 0)
      fun p => by simp [flipP]).2 fun t₂ a₂ c₂ p hp hp₁ => ?_
    obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨e₂, e₂'⟩ := hat t₂ a₂ c₂ k₂ hk₂
    have hl : ∀ {t a c}, (P' t a c).length = (γ'.arcs t a c).length := fun {t a c} => by
      rw [← hfst', ← hP'₁, List.length_map, List.length_map]
    have s₁ := (hsupp' t₁ a₁ c₁ k₁ (hl ▸ hk₁)).1 (e₁ ▸ hq₁)
    have s₂ := (hsupp' t₂ a₂ c₂ k₂ (hl ▸ hk₂)).1 (e₂ ▸ hp₁)
    have := hNV.weightAt_eq_zero_iff hNVfst
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ s₁) s₂)
    rw [e₁', e₂'] at this
    exact fun h => hq₂ (this.2 h)
  have hsupp : ∀ t a c, ∀ p ∈ P t a c, (p.2.1 = 0 ↔ p.2.2 = 0) := by
    refine fun t a c p hp => ⟨fun h => ?_, fun h => not_not.1 fun h1 => hsub t a c p hp h1 h⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hkW : k < (W t a c).length := by simpa [P, hlenV] using hk
    by_contra h2
    have s := (hsuppV t a c k (by rwa [← hlen])).1 (by
      simpa [weightAt, List.getElem?_eq_getElem (show k < _ by rwa [hlenV]), P] using h2)
    have := hW.weightAt_eq_zero_iff hfst s
    simp only [weightAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hkW,
      Option.elim_some] at this
    exact hz₀ (this.2 (by simpa [P] using h))
  -- the fluxes of the two components agree outside the bipyramid
  have hU := hpush.map unitWeight unitWeight_negItem
  have hUfit := isFitted_map unitWeight unitWeight_negItem hW
  have hturn' : γ'.componentTurning (t, a, c, i) = fun t a c =>
      (((W' t a c).map unitWeight).map Prod.snd).sum := by
    funext t a c
    exact componentTurning_eq_sum γ' hfst' hsupp' t a c
  have hturn : γ.componentTurning (t₀, a₀, c₀, j) = fun t a c =>
      (((W t a c).map unitWeight).map Prod.snd).sum := by
    funext t a c
    rw [componentTurning_eq_sum γ hfstV hsuppV t a c, ← hP₂, ← hP₁, List.map_map, List.map_map,
      List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp [unitWeight, π₁, π₂, hsupp t a c p hp]
  refine hγ t₀ a₀ c₀ j hy (mem_peripheralBoundaries_of_sideCorr (m := m) hT ?_ hnull
    fun x x' σ hc u hu => ?_)
  · rw [hturn]
    exact hUfit.sideFlux_mem_peripheralCycles hT
  · rw [hturn, hturn']
    exact hU.sideFlux_sideCorr hUfit hc hu

end SpineCalculus.MoveTransport

end
