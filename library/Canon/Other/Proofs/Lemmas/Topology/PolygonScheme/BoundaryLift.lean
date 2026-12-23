import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Developing
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.BoundaryMatch

/-!
# Lifting an isomorphism of boundary path structures to the sheets

For separated polygons with matched free sides an isomorphism of the boundary path structures
develops into the coverings with free shifts. The images of the free generators are the shifts,
and the sheet of a free side is that of the image of its beginning.

## Main results

* `Canon.PolygonScheme.SideMatch.nonempty_sheetLift`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon.PolygonScheme

variable {α β B : Type} {P : PolygonScheme Unit α PUnit} {T : PolygonScheme Unit β PUnit}
  {b : P.freeRim ≃ₜ T.freeRim}

private theorem continuous_sidePt {γ : Type} {G : Type*} [Group G] (S : PolygonScheme Unit γ G)
    (g : G)
    (a : γ × Bool) : Continuous fun s : ℝ => S.sidePt g a s :=
  (S.continuous_pt g ()).comp ((continuous_polygonPoint _).comp (by fun_prop))

/-- The weights with given shifts are the images of the free weights. -/
theorem weight_withShift {G : Type*} [Group G] {ψ : FreeGroup P.GluedLabel →* G} {a : α × Bool}
    (ha : a ∈ P.word ()) (ha' : flipSide a ∈ P.word ()) :
    (P.withShift fun l => ψ (FreeGroup.of l)).weight a = ψ (P.freeShift.weight a) := by
  obtain ⟨y, _ | _⟩ := a <;> simp only [flipSide, Bool.not_false, Bool.not_true] at ha' <;>
    simp [weight, withShift, freeShift, ha, ha']

/-- An isomorphism of boundary path structures along matched free sides lifts to the sheets. -/
theorem SideMatch.nonempty_sheetLift (M : SideMatch P T b B) (hP : P.IsSeparated)
    (hT : T.IsSeparated)
    (Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))) :
    Nonempty (M.SheetLift Θ) := by
  have := hP.simplyConnectedSpace_freeShift
  have := hT.simplyConnectedSpace_freeShift
  have : Nonempty P.freeRim := by
    obtain ⟨k, hk⟩ : ∃ k, ¬ P.GluedAt k := by
      by_cases h : P.GluedAt 0
      exacts [⟨1, hP.not_gluedAt_succ h⟩, ⟨0, h⟩]
    exact ⟨⟨_, k, hk, k, ⟨le_rfl, by linarith⟩, rfl⟩⟩
  have hp := hP.freeShift.isQuotientCoveringMap_proj
  have hq := hT.freeShift.isQuotientCoveringMap_proj
  obtain ⟨F, ψ, hψ, hFg, hFγ⟩ := Θ.exists_developing hp hq
  -- the points of the free sides
  have hfree : ∀ x (s : I), P.unshift.sidePt 1 (M.fstSide x) s ∈ P.freeRim := fun x s => by
    classical
    obtain ⟨hm, hf⟩ : M.fstSide x ∈ P.word () ∧ flipSide (M.fstSide x) ∉ P.word () :=
      M.range_fst.le (mem_range_self x)
    have hlt := List.idxOf_lt_length_iff.2 hm
    refine ⟨(P.word ()).idxOf (M.fstSide x), ?_, (P.word ()).idxOf (M.fstSide x) + s,
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by simp [sidePt, PolygonScheme.unshift]⟩
    rintro ⟨c, hc, hc'⟩
    rw [Nat.mod_eq_of_lt hlt, IsSide, List.getElem?_eq_getElem hlt, List.getElem_idxOf] at hc
    exact hf (Option.some_injective _ hc ▸ hc')
  let U : B → I → P.freeRim := fun x s => ⟨_, hfree x s⟩
  let W : ∀ x s, P.freeShift.proj ⁻¹' {P.rimIncl (U x s)} := fun x s =>
    ⟨P.freeShift.sidePt 1 (M.fstSide x) s, rfl⟩
  have hb : ∀ x (s : I), T.rimIncl (b (U x s)) =
      T.unshift.sidePt 1 (M.sndSide x) (if M.turned x then 1 - (s : ℝ) else s) := fun x s =>
    M.apply_side x s s.2 (U x s) rfl
  have hπ : ∀ x, ∃ g : FreeGroup T.GluedLabel, g • T.freeShift.sidePt 1 (M.sndSide x)
      (if M.turned x then 1 - ((0 : I) : ℝ) else (0 : I)) = (F _ (W x 0)).1 := fun x => by
    refine (hT.freeShift.proj_eq_proj_iff (x := (F _ (W x 0)).1)).1 ?_
    exact (F _ (W x 0)).2.trans (hb x 0)
  choose π hπ using hπ
  have htarget : ∀ g h x s, g • M.target π h x s = M.target π (g * h) x s := fun g h x s =>
    (T.freeShift.smul_pt g (h * π x) _ _).trans (by rw [← mul_assoc]; rfl)
  have hside : ∀ x (s : I), (F _ (W x s)).1 = M.target π 1 x s := fun x s => by
    have hU : Continuous fun t : I => U x (t * s) :=
      ((P.unshift.continuous_sidePt 1 _).comp
        (continuous_subtype_val.comp (by fun_prop : Continuous fun t : I => t * s))).subtype_mk _
    let a : Path (U x 0) (U x s) := ⟨⟨_, hU⟩, by simp, by simp⟩
    let Γ : Path (W x 0).1 (W x s).1 :=
      ⟨⟨fun t => P.freeShift.sidePt 1 (M.fstSide x) (t * s : I),
        (P.freeShift.continuous_sidePt 1 _).comp (by fun_prop)⟩, by simp [W], by simp [W]⟩
    have h₀ : F _ (W x 0) = ⟨M.target π 1 x ((0 : I) : ℝ), (hb x 0).symm⟩ :=
      Subtype.ext ((hπ x).symm.trans ((T.freeShift.smul_pt (π x) 1 _ _).trans
        (by rw [mul_one, ← one_mul (π x)]; rfl)))
    let Δ : Path (M.target π 1 x ((0 : I) : ℝ)) (M.target π 1 x s) :=
      ⟨⟨fun t => M.target π 1 x (t * s : I), (T.freeShift.continuous_sidePt _ _).comp
        (by split_ifs <;> fun_prop)⟩, by simp, by simp⟩
    have e₁ : hp.isCoveringMap.monodromy (.mk (a.map P.rimIncl.continuous)) (W x 0) = W x s :=
      hP.monodromy_eq Γ (a.map P.rimIncl.continuous) _ _ fun t => rfl
    have e₂ : Θ.toEquiv _ _ (.mk (a.map P.rimIncl.continuous)) =
        .mk ((a.map (b : C(P.freeRim, T.freeRim)).continuous).map T.rimIncl.continuous) :=
      Θ.map_boundary _ _ (Path.Homotopic.Quotient.mk a)
    refine congrArg Subtype.val ((congrArg (F _) e₁.symm).trans ((hFγ _ _ _ _).trans ?_) :
      F _ (W x s) = ⟨M.target π 1 x s, (hb x s).symm⟩)
    refine ((congrArg (hq.isCoveringMap.monodromy · (F _ (W x 0))) e₂).trans
      (congrArg (hq.isCoveringMap.monodromy _) h₀)).trans ?_
    exact hT.monodromy_eq Δ _ _ _ fun t => (hb x (t * s)).symm
  have hcongr : ∀ {u v} (w : P.freeShift.proj ⁻¹' {P.rimIncl u})
      (w' : P.freeShift.proj ⁻¹' {P.rimIncl v}), u = v → w.1 = w'.1 → (F u w).1 = (F v w').1 := by
    rintro u _ w w' rfl e
    rw [Subtype.ext e]
  refine ⟨{
    sheet := π
    shift := fun l => ψ (FreeGroup.of l)
    injective_lift := ?_
    compatible := ?_
    induces := ?_ }⟩
  · rwa [show FreeGroup.lift (fun l => ψ (FreeGroup.of l)) = ψ from
      FreeGroup.ext_hom _ _ fun l => by simp]
  · intro g g' x x' s hs s' hs' h
    have hQ : (P.withShift fun l => ψ (FreeGroup.of l)).IsSeparated :=
      ⟨hP.nodup, hP.two_le, hP.separated⟩
    have hU : U x ⟨s, hs⟩ = U x' ⟨s', hs'⟩ :=
      Subtype.ext (congrArg (P.withShift fun l => ψ (FreeGroup.of l)).proj h)
    have e₁ := hside x ⟨s, hs⟩
    have e₂ := hside x' ⟨s', hs'⟩
    rw [← mul_one g, ← htarget, ← mul_one g', ← htarget, ← e₁, ← e₂]
    rcases hQ.pt_eq_pt_iff.1 h with ⟨rfl, e⟩ | ⟨h', ⟨⟩, ⟨⟩, k, l, a, t, hk, hl, ht, hx, hy⟩
    · exact congrArg (g • ·) (hcongr _ _ hU (congrArg (P.freeShift.pt 1 ()) e))
    · obtain rfl : g = h' := congrArg (fun p => p.1.1) hx
      have eg : g' = g * (P.withShift fun l => ψ (FreeGroup.of l)).weight a :=
        congrArg (fun p => p.1.1) hy
      rw [eg, weight_withShift hk.mem hl.mem, mul_smul]
      refine congrArg (g • ·) ((hcongr _ (hp.toPermFiber _ (P.freeShift.weight a) (W x' ⟨s', hs'⟩))
        hU ?_).trans (congrArg Subtype.val (hFg _ _ _)))
      show P.freeShift.pt 1 () _ = P.freeShift.weight a • P.freeShift.pt 1 () _
      rw [smul_pt, mul_one]
      refine (congrArg (P.freeShift.pt 1 ()) (congrArg (fun p => p.2) hx)).trans ?_
      refine ((P.freeShift.pt_eq_of_isSide hk hl ht 1).trans ?_)
      rw [one_mul]
      exact congrArg (P.freeShift.pt _ ()) (congrArg (fun p => p.2) hy).symm
  · intro g g' x x' s hs s' hs' Γ u v hu hv
    let Q := P.withShift fun l => ψ (FreeGroup.of l)
    have hQ : Q.IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩
    obtain rfl : u = U x ⟨s, hs⟩ := Subtype.ext hu
    obtain rfl : v = U x' ⟨s', hs'⟩ := Subtype.ext hv
    let c : Path (P.rimIncl (U x ⟨s, hs⟩)) (P.rimIncl (U x' ⟨s', hs'⟩)) :=
      (Γ.map Q.continuous_proj).cast hu hv
    let L := hp.isCoveringMap.liftPath c.toContinuousMap (W x ⟨s, hs⟩).1 c.source
    have hL : ∀ t, P.freeShift.proj (L t) = c t := fun t =>
      congrFun (hp.isCoveringMap.liftPath_lifts c.toContinuousMap (W x ⟨s, hs⟩).1 _) t
    have hL₀ : L 0 = (W x ⟨s, hs⟩).1 := hp.isCoveringMap.liftPath_zero _ _ _
    obtain ⟨h, hh⟩ : ∃ h : FreeGroup P.GluedLabel, h • (W x' ⟨s', hs'⟩).1 = L 1 :=
      hP.freeShift.proj_eq_proj_iff.1 (by exact (hL 1).trans c.target)
    -- the lift goes to a lift in the covering with the shifts
    let Φ : P.freeShift.Realisation → Q.Realisation :=
      Quot.map (fun p => ⟨(ψ p.1.1, p.1.2), p.2⟩) fun p p' hpp => by
        obtain ⟨k₀, ⟨⟩, ⟨⟩, k, l, a, t, hk, hl, ht, rfl, rfl⟩ := hpp
        exact ⟨ψ k₀, (), (), k, l, a, t, hk, hl, ht, rfl, by
          rw [map_mul, ← weight_withShift (ψ := ψ) hk.mem hl.mem]; rfl⟩
    have hΦ : Continuous Φ :=
      P.freeShift.continuous_iff.2 fun k i => by exact Q.continuous_pt (ψ k) i
    have hΦp : ∀ w, Q.proj (Φ w) = P.freeShift.proj w := fun w => by
      obtain ⟨k₀, ⟨⟩, z, rfl⟩ := P.freeShift.exists_pt_eq w
      rfl
    have hΓ : ∀ t, Γ t = g • Φ (L t) := congrFun <| hQ.isCoveringMap_proj.eq_of_comp_eq
      Γ.continuous ((hΦ.comp L.continuous).const_smul g)
      (funext fun t => ((Q.proj_smul g _).trans ((hΦp _).trans (hL t))).symm) 0 (by
        rw [Γ.source, hL₀]; exact ((Q.smul_pt g _ _ _).trans (by rw [map_one, mul_one]; rfl)).symm)
    have hg : g' = g * ψ h := by
      have e := hΓ 1
      rw [Γ.target, ← hh] at e
      have e' : Q.pt g' () _ = Q.pt (g * ψ (h * 1)) () _ := e
      rw [mul_one] at e'
      rcases hQ.pt_eq_pt_iff.1 e' with ⟨e', -⟩ | e'
      exacts [e', (hQ.ne_of_glue e' rfl).elim]
    have hmon : hp.isCoveringMap.monodromy (.mk c) (W x ⟨s, hs⟩) =
        hp.toPermFiber _ h (W x' ⟨s', hs'⟩) :=
      hP.monodromy_eq (⟨L, hL₀, hh.symm⟩ : Path (W x ⟨s, hs⟩).1 (h • (W x' ⟨s', hs'⟩).1)) c _ _ hL
    have key := (hFg _ h (W x' ⟨s', hs'⟩)).symm.trans
      ((congrArg (F _) hmon.symm).trans (hFγ _ _ (W x ⟨s, hs⟩) (.mk c)))
    have key' : hq.isCoveringMap.monodromy (Θ.toEquiv _ _ (.mk c))
        (hq.toPermFiber _ g (F _ (W x ⟨s, hs⟩))) = hq.toPermFiber _ g' (F _ (W x' ⟨s', hs'⟩)) :=
      hq.monodromy_toPermFiber.trans
        ((congrArg (hq.toPermFiber _ g) key.symm).trans (by rw [hg, map_mul]; rfl))
    have lift : ∀ {p q} (γ : Quotient p q) (e : T.freeShift.proj ⁻¹' {p}) e',
        hq.isCoveringMap.monodromy γ e = e' → ∀ {a a'}, e.1 = a → e'.1 = a' →
        ∃ (Δ : Path a a') (h₁ : p = T.freeShift.proj a) (h₂ : q = T.freeShift.proj a'),
          γ = ((Path.Homotopic.Quotient.mk Δ).map
            (⟨_, T.freeShift.continuous_proj⟩ : C(_, _))).cast h₁ h₂ := by
      rintro p q γ e _ rfl _ _ rfl rfl
      obtain ⟨Δ, hΔ⟩ :=
        Path.Homotopic.Quotient.mk_surjective (hq.isCoveringMap.liftPathQuotient γ e)
      refine ⟨Δ, e.2.symm, (hq.isCoveringMap.monodromy γ e).2.symm, ?_⟩
      rw [hΔ, hq.isCoveringMap.map_liftPathQuotient γ e]
      exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
    obtain ⟨Δ, h₁, h₂, e⟩ := lift _ _ _ key' (a := M.target π g x s) (a' := M.target π g' x' s')
      ((congrArg (g • ·) (hside x ⟨s, hs⟩)).trans ((htarget _ _ _ _).trans (by rw [mul_one])))
      ((congrArg (g' • ·) (hside x' ⟨s', hs'⟩)).trans ((htarget _ _ _ _).trans (by rw [mul_one])))
    refine ⟨Δ, h₁, h₂, Eq.trans (congrArg (Θ.toEquiv _ _) ?_) e⟩
    rfl

end Canon.PolygonScheme
