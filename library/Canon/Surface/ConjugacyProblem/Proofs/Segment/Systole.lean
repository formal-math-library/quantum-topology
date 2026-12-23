/-
The segment lemma for the curves of a marked surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Bound

/-!
# Curves near the systole cross boundedly

Two curves of a marked surface in one part off a multicurve, whose weighted crossings with two
families are at most `R` times the least of that part, cross at most `2 (2 R + 1) ^ 2` times: the
classes are carried by one minimal family, and a short loop crossing the second curve carries a
curve of the part, so has weight at least the least.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_carries`: curves which are not null-homotopic
  carry classes.
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_minimalFamily_carries`: minimal families carry
  classes.
* `NormalSurfaces.Conjugacy.MarkedSurface.inter_le_of_systole`: the bound.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

/-- A curve that is not null-homotopic carries a class. -/
theorem exists_carries (s : SimpleClosedCurve (𝓡 2) M.carrier)
    (hs : ∀ z, ¬ LoopHomotopic s.toFun fun _ => z) : ∃ q, M.Carries s q := by
  let ℓ : Path (s.toFun 0) (s.toFun 0) :=
    { toFun := fun t => s.toFun t
      continuous_toFun := s.contMDiff_toFun.continuous.comp continuous_subtype_val
      source' := rfl
      target' := show s.toFun 1 = s.toFun 0 by simpa using s.periodic 0 }
  let q := PathConnectedSpace.somePath M.base (s.toFun 0)
  set g := FundamentalGroup.fromPath (.mk ((q.trans ℓ).trans q.symm)) with hg
  have hrep : LoopRepresents s.toFun g := ⟨ℓ, q, fun _ => rfl, rfl⟩
  set x := M.marking.symm (MulOpposite.op g)
  have hx : M.elt x = g := by simp [elt, x]
  refine ⟨elementClass x, x, fun h => ?_, rfl, hx ▸ hrep⟩
  have h1 : g = 1 := hx ▸ M.elt_eq_one_iff.2 h
  have hone : LoopRepresents (fun _ => M.base) g := by
    refine ⟨Path.refl M.base, Path.refl M.base, fun _ => rfl, h1.trans ?_⟩
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
    rfl
  obtain ⟨H, hH, hH0, hH1⟩ := hrep.exists_homotopy hone s.periodic fun _ => rfl
  exact hs M.base ⟨H, H.continuous, hH0 0 le_rfl, hH1 1 le_rfl, hH⟩

/-- Finitely many classes, repeated or not, are carried by a minimal family. -/
theorem exists_minimalFamily_carries {J : Type*} [Fintype J] (q : J → M.Curve) :
    ∃ γ : J → SimpleClosedCurve (𝓡 2) M.carrier, SimpleClosedCurve.IsMinimalFamily γ ∧
      ∀ j, M.Carries (γ j) (q j).1 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  set e := Fintype.equivFin J
  choose r hr using fun j => (q j).2
  obtain ⟨d, hd, hdr⟩ := SimpleClosedCurve.exists_isMinimalFamily o (fun i => r (e.symm i))
    fun i => (hr _).not_null
  refine ⟨fun j => d (e j), ⟨fun i j h => hd.transverse (e.injective.ne h),
    fun i j h => hd.minimal (e.injective.ne h), fun i j k h h' h'' =>
      hd.triple _ _ _ (e.injective.ne h) (e.injective.ne h') (e.injective.ne h'')⟩, fun j => ?_⟩
  refine (hr j).of_isHomotopicTo ?_
  simpa [e] using hdr (e j)

/-- Along a curve in minimal position with carriers of classes, their arc weight is the sum of
their crossing numbers with its class. -/
theorem arcWeight_eq_sum_inter {ι : Type} [Fintype ι] (o : ManifoldOrientation (𝓡 2) M.carrier)
    {δ : SimpleClosedCurve (𝓡 2) M.carrier} {e : M.Curve} (he : M.Carries δ e.1)
    {a : ι → SimpleClosedCurve (𝓡 2) M.carrier} {cls : ι → M.Curve}
    (hacar : ∀ i, M.Carries (a i) (cls i).1) (ht : ∀ i, (a i).IsTransverse δ)
    (hmin : ∀ i, (a i).IsMinimalWith δ) (w : ι → ℕ) :
    arcWeight a w δ.toFun (Ico 0 1) = ((∑ i, w i * M.inter (cls i) e : ℕ) : ℕ∞) := by
  rw [arcWeight, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  congr 1
  rw [inter_eq_ncard (hacar i) he (ht i) (hmin i), (finite_inter_range o (ht i)).cast_ncard_eq,
    ← δ.image_Ico_inter_preimage (a i).range 0, zero_add,
    InjOn.encard_image ((δ.injOn_Ico 0).mono fun t ht => ?_)]
  exact show t ∈ Ico (0 : ℝ) (0 + 1) by simpa using ht.1

/-- **Curves near the systole cross boundedly.** -/
theorem inter_le_of_systole (F₀ : Finset M.Curve) {C : Finset M.Curve} {c d : M.Curve}
    (F F' : Finset M.Curve) (u v m : ℕ) {R N : ℕ} (hc : (M.curveData F₀).Off C c)
    (hcd : (M.curveData F₀).Linked C c d) (hm : 0 < m)
    (hsys : ∀ e, (M.curveData F₀).Linked C c e →
      m ≤ u * (M.curveData F₀).weight F e + v * (M.curveData F₀).weight F' e)
    (hcR : u * (M.curveData F₀).weight F c + v * (M.curveData F₀).weight F' c ≤ R * m)
    (hdR : u * (M.curveData F₀).weight F d + v * (M.curveData F₀).weight F' d ≤ R * m)
    (hRN : R ≤ N) : (M.curveData F₀).inter c d ≤ 2 * (2 * N + 1) ^ 2 := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  have hdoff : (M.curveData F₀).Off C d := by
    rcases Relation.ReflTransGen.cases_tail hcd with rfl | ⟨b, -, -, h, -⟩
    exacts [hc, h]
  obtain ⟨γ, hγ, hcar⟩ := M.exists_minimalFamily_carries
    (Sum.elim (fun j : C => j.1) (Sum.elim (fun b : Bool => if b then c else d)
      (Sum.elim (fun x : F => x.1) fun x : F' => x.1)))
  set cγ := γ (.inr (.inl true))
  set dγ := γ (.inr (.inl false))
  let a : F ⊕ F' → SimpleClosedCurve (𝓡 2) M.carrier := fun i => γ (.inr (.inr i))
  let w : F ⊕ F' → ℕ := Sum.elim (fun _ => u) fun _ => v
  let cls : F ⊕ F' → M.Curve := Sum.elim Subtype.val Subtype.val
  have hacar : ∀ i, M.Carries (a i) (cls i).1 := by
    rintro (x | x)
    exacts [hcar (.inr (.inr (.inl x))), hcar (.inr (.inr (.inr x)))]
  have hccar : M.Carries cγ c.1 := hcar (.inr (.inl true))
  have hCcar : ∀ j : C, M.Carries (γ (.inl j)) j.1.1 := fun j => hcar (.inl j)
  have hdcar : M.Carries dγ d.1 := hcar (.inr (.inl false))
  have hcdne : (Sum.inr (Sum.inl true) : C ⊕ Bool ⊕ (F ⊕ F')) ≠ .inr (.inl false) := by simp
  have hsum : ∀ f : M.Curve → ℕ, ∑ i, w i * f (cls i) = u * ∑ x ∈ F, f x + v * ∑ x ∈ F', f x := by
    intro f
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    simp only [w, cls, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_coe_sort F fun x => u * f x, ← Finset.sum_coe_sort F' fun x => v * f x]
  -- a member of the family read along another
  have hweight : ∀ (b : Bool) (e : M.Curve), M.Carries (γ (.inr (.inl b))) e.1 →
      arcWeight a w (γ (.inr (.inl b))).toFun (Ico 0 1) =
        ((u * (M.curveData F₀).weight F e + v * (M.curveData F₀).weight F' e : ℕ) : ℕ∞) := by
    intro b e he
    rw [CurveData.weight, CurveData.weight, ← hsum fun x => (M.curveData F₀).inter x e]
    exact M.arcWeight_eq_sum_inter o he hacar
      (fun i => hγ.transverse (by simp)) (fun i => hγ.minimal (by simp)) w
  have hoffC : ∀ (b : Bool) (e : M.Curve), M.Carries (γ (.inr (.inl b))) e.1 →
      (M.curveData F₀).Off C e → ∀ j : C,
        Disjoint (γ (.inr (.inl b))).range (γ (.inl j)).range := by
    intro b e he heoff j
    have hne : (Sum.inl j : C ⊕ Bool ⊕ (F ⊕ F')) ≠ .inr (.inl b) := by simp
    have h0 : M.inter j.1 e = 0 := heoff.2 j.1 j.2
    rw [inter_eq_ncard (hCcar j) he (hγ.transverse hne) (hγ.minimal hne),
      ncard_eq_zero (finite_inter_range o (hγ.transverse hne))] at h0
    exact (disjoint_iff_inter_eq_empty.2 h0).symm
  show M.inter c d ≤ _
  rw [inter_eq_ncard hccar hdcar (hγ.transverse hcdne) (hγ.minimal hcdne)]
  refine le_trans (ncard_inter_le_of_isShortBound o (a := a) (w := w)
    (C := fun j : C => γ (.inl j)) (R := R) hm (hγ.transverse hcdne) hdcar.not_null
    (hγ.minimal hcdne) ?_ (hoffC true c hccar hc) (hoffC false d hdcar hdoff)
    (fun i => hγ.triple _ _ _ hcdne (by simp) (by simp)) ?_ ?_) ?_
  · -- a short curve misses the second
    intro s hsC _ φ hsφ hφ
    by_cases hnull : ∃ z, LoopHomotopic s.toFun fun _ => z
    · exact .inl hnull
    right
    push Not at hnull
    obtain ⟨q, hq⟩ := M.exists_carries s hnull
    let e : M.Curve := ⟨q, s, hq⟩
    by_cases heC : e ∈ C
    · exact ⟨γ (.inl ⟨e, heC⟩), hq.isHomotopicTo (hCcar ⟨e, heC⟩),
        (hoffC false d hdcar hdoff ⟨e, heC⟩).symm⟩
    obtain ⟨y, hy, hys, hymin⟩ := exists_homotopic_isMinimalWith o hγ hnull
    have hycar : M.Carries y e.1 := hq.of_isHomotopicTo hys
    by_cases hde : M.inter d e = 0
    · refine ⟨y, hys.symm, disjoint_iff_inter_eq_empty.2 ?_⟩
      rw [← ncard_eq_zero (finite_inter_range o (hy.transverse _)),
        ← inter_eq_ncard hycar hdcar (hy.transverse _) (hymin _).1, inter_comm, hde]
    exfalso
    have heoff : (M.curveData F₀).Off C e := ⟨heC, fun x hx => Nat.le_zero.1 <|
      (inter_le_ncard (hCcar ⟨x, hx⟩) hq ((hsC ⟨x, hx⟩).symm.inter_eq ▸ finite_empty)).trans
        (by simp [(hsC ⟨x, hx⟩).symm.inter_eq])⟩
    have hlinked : (M.curveData F₀).Linked C c e := hcd.tail ⟨hdoff, heoff, hde⟩
    obtain ⟨ε, hε, hys'⟩ := hys
    have hφp : Periodic φ 1 := by
      obtain ⟨H, -, -, h1, hper⟩ := hsφ
      exact fun t => by rw [← h1, ← h1, hper]
    have hle : ((u * (M.curveData F₀).weight F e + v * (M.curveData F₀).weight F' e : ℕ) : ℕ∞) ≤
        arcWeight a w φ (Ico 0 1) := by
      rw [CurveData.weight, CurveData.weight, ← hsum fun x => (M.curveData F₀).inter x e,
        arcWeight, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul]
      refine mul_le_mul_right ?_ _
      show ((M.inter (cls i) e : ℕ) : ℕ∞) ≤ _
      rw [inter_eq_ncard (hacar i) hycar (hy.transverse _).symm (hymin _).2]
      exact ((hymin _).2 _ (hys'.trans (hsφ.comp_mul hε))).trans
        (encard_preimage_comp_mul hφp hε _)
    exact (hφ.trans_le (Nat.cast_le.2 (hsys e hlinked))).not_ge hle
  · rw [hweight true c hccar]
    exact_mod_cast hcR
  · rw [hweight false d hdcar]
    exact_mod_cast hdR
  · gcongr

end NormalSurfaces.Conjugacy.MarkedSurface

end
