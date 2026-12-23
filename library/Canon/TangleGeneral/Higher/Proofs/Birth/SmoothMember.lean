import Canon.TangleGeneral.Higher.Proofs.Birth.Form
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm

/-!
# The birth form of a member and its aligned birth charts

The chart of the form of a birth of one marked member, read in the positions of tangles, is an
aligned birth chart of the member as a family over the point, and conversely an aligned birth
chart of the member gives a chart of the form, with the same coordinates, height and shift.  So
the members with the form have, near each parameter, smooth charts of the families.

## Main definitions

* `TangleGeneral.Higher.formPosition φ`: a chart of the form in the positions of tangles.
* `TangleGeneral.Higher.formPoint φ`: a chart of positions among the points of bordisms.

## Main results

* `TangleGeneral.Higher.isBirthChart_formPosition`: from the form to the aligned chart.
* `TangleGeneral.Higher.exists_isBirthChart_of_hasBirthForm`: the members with the form.
* `TangleGeneral.Higher.isBirthChart_formPoint`: from the aligned chart to the form.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherBord CobordismLow
open CobordismGeneral (CriticalData labelType)
open CobordismGeneral.Generation (Coord rowDir val_rowDir)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l N : ℕ} {p : Fin (n + 1)}

/-- The parameters of a family at one parameter are all the same. -/
theorem topologicalSimplex_zero_eq (s t : Canon.TopologicalSimplex (SimplexCategory.mk 0).len) :
    s = t :=
  (inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim s t

/-- The coordinates, with the only parameter, of a point of coordinates and parameters. -/
def formArg (u : Coord (n + 1)) :
    Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len :=
  (u, stdSimplex.vertex 0)

/-- A map from coordinates to points of bordisms, in the positions of tangles. -/
def formPosition (k : ℕ)
    (φ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len →
      (Fin N → ℝ) × Coord (n + 1))
    (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  ((prependTimesEquiv k (n + 1)).symm (inclLinear (n + 1) N (φ (formArg q.1)))).2

/-- A map from coordinates to positions of tangles, among the points of bordisms. -/
def formPoint (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (q : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len) :
    (Fin k → ℝ) × Coord (n + 1) :=
  (fun a ↦ φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) (Fin.castAdd (n + 1) a),
    fun i ↦ φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) (Fin.natAdd k i))

/-- The points of a chart of positions are those of the positions. -/
theorem inclLinear_formPoint (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (q : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len) :
    inclLinear (n + 1) k (formPoint φ q) = prependTimesEquiv k (n + 1)
      ((0 : ℕ → ℝ), φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rw [prependTimesEquiv_fst]
  by_cases h : j < k <;> simp [inclLinear, formPoint, h]

variable {Q' : CriticalData (n + 1) → Prop} {k' : Fin (n + 1) → ℕ}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1 k' (SimplexCategory.mk 0)}
  {W : Set (Point (n + 1) 0)} {P : Set (Total 0 (k + (n + 1)) 0)}

/-- **From the form to the aligned chart**: when the points of the part are the positions `P`
without further coordinates, a chart of the form is an aligned birth chart of `P`. -/
theorem isBirthChart_formPosition
    {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len →
      (Fin N → ℝ) × Coord (n + 1)}
    {F : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → ℝ}
    {sh : ℝ × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → Coord (n + 1)}
    (h : CobordismGeneral.Generation.IsBirthChart p Q' σ W dom φ F sh)
    (hP : W ∩ σ.family.total = Prod.fst ⁻¹' (prependTimesEquiv k (n + 1) ''
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈ P})) :
    IsBirthChart (l := 0) p P {q | formArg q.1 ∈ dom} (formPosition k φ)
      (fun q ↦ F (formArg q.1)) (fun z ↦ sh (z.1, stdSimplex.vertex 0)) := by
  let T := prependTimesEquiv k (n + 1)
  set D : Set (Coord (n + 1)) := {u | formArg u ∈ dom}
  have hD : IsOpen D := h.isPatch.isOpen.preimage (Continuous.prodMk_left _)
  have hpt : ∀ u ∈ D, (T.symm (inclLinear (n + 1) N (φ (formArg u)))).1 = 0 ∧
      ((0 : Fin 0 → ℝ), formPosition k φ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1),
        (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈ P := fun u hu ↦ by
    have hm := hP.le (h.isPatch.image_eq.subset (mem_image_of_mem _ hu))
    rw [mem_preimage, inclPoint_eq] at hm
    obtain ⟨e, ⟨he₀, heP⟩, he⟩ := hm
    have he' : T.symm (inclLinear (n + 1) N (φ (formArg u))) = e :=
      (congrArg T.symm he.symm).trans (T.symm_apply_apply e)
    refine ⟨by rw [he']; exact he₀, ?_⟩
    rwa [show formPosition k φ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1) = e.2 from
      congrArg Prod.snd he']
  have heq : ∀ u ∈ D, ∀ w, inclLinear (n + 1) N (φ (formArg u)) =
      T ((0 : ℕ → ℝ), formPosition k φ (u, w)) := fun u hu w ↦ by
    rw [show ((0 : ℕ → ℝ), formPosition k φ (u, w)) =
      T.symm (inclLinear (n + 1) N (φ (formArg u))) from Prod.ext (hpt u hu).1.symm rfl]
    exact (T.apply_symm_apply _).symm
  let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] Canon.Bordism.Ambient (k + (n + 1)) :=
    (T.symm : Canon.Bordism.Ambient (n + 1) →L[ℝ] Canon.Bordism.Ambient (k + (n + 1))).comp
      (inclLinear (n + 1) N)
  have hφ : ContDiffOn ℝ ∞ (fun u ↦ φ (formArg u)) D := fun u hu ↦
    (h.isPatch.smooth.1 (formArg u) hu).contDiffWithinAt
  have hpos : ContDiffOn ℝ ∞ (fun u ↦ (L (φ (formArg u))).2) D :=
    ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) _).comp L).contDiff.comp_contDiffOn hφ
  refine
    { isOpen := hD.preimage continuous_fst
      contDiffOn := hpos.comp contDiff_fst.contDiffOn fun _ hq ↦ hq
      injective_fderiv := fun q hq ↦ ?_
      injOn := fun q hq q' hq' e ↦ ?_
      mem_iff := fun y s ↦ ⟨fun hy ↦ ?_, ?_⟩
      contDiff_height := ?_
      isAxisFunction := fun _ ↦ h.isAxisFunction _
      contDiff_shift := ?_
      shift_axis := fun _ ↦ h.shift_axis _
      last_eq := fun q hq ↦ ?_
      row_eq := fun q hq i hi hi' ↦ ?_ }
  · have hd : HasFDerivAt (fun u ↦ φ (formArg u)) (fibreDeriv φ (formArg q.1)) q.1 :=
      h.isPatch.smooth.hasFDerivAt (q := formArg q.1) hq
    have h₂ := ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)).comp
      L).hasFDerivAt.comp q.1 hd
    have h₁0 : ∀ (j : ℕ) w, (L (fibreDeriv φ (formArg q.1) w)).1 j = 0 := fun j w ↦ by
      let Lj : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)).comp L)
      exact DFunLike.congr_fun ((Lj.hasFDerivAt.comp q.1 hd).unique
        ((hasFDerivAt_const (0 : ℝ) q.1).congr_of_eventuallyEq
          (eventually_of_mem (hD.mem_nhds hq) fun u hu ↦ congrFun (hpt u hu).1 j))) w
    intro u v huv
    rw [show fderiv ℝ (fun x ↦ formPosition k φ (x, q.2)) q.1 = _ from h₂.fderiv] at huv
    refine h.isPatch.injective_fibreDeriv _ hq ?_
    have e₁ : L (fibreDeriv φ (formArg q.1) u) = L (fibreDeriv φ (formArg q.1) v) :=
      Prod.ext (funext fun j ↦ (h₁0 j u).trans (h₁0 j v).symm) huv
    exact Function.LeftInverse.injective (g := projLinear (n + 1) N) projLinear_inclLinear
      (T.symm.injective e₁)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hφe : φ (formArg q.1) = φ (formArg q'.1) :=
      Function.LeftInverse.injective (g := projLinear (n + 1) N) projLinear_inclLinear <| by
        rw [heq q.1 hq q.2, heq q'.1 hq' q'.2]
        exact congrArg (fun y ↦ T ((0 : ℕ → ℝ), y)) e₁
    exact Prod.ext (Prod.mk.inj (h.isPatch.injOn hq hq' (Prod.ext hφe rfl))).1 e₂
  · rw [Subsingleton.elim s (ExtSimplex.vertex 0)] at hy
    have hm : ((T ((0 : ℕ → ℝ), y), stdSimplex.vertex 0) : Point (n + 1) 0) ∈
        W ∩ σ.family.total := hP.ge ⟨((0 : ℕ → ℝ), y), ⟨rfl, hy⟩, rfl⟩
    obtain ⟨⟨u, t⟩, hu, he⟩ := h.isPatch.image_eq.superset hm
    obtain rfl := topologicalSimplex_zero_eq t (stdSimplex.vertex 0)
    refine ⟨u, hu, ?_⟩
    simp only [inclPoint_eq] at he
    show (T.symm (inclLinear (n + 1) N (φ (formArg u)))).2 = y
    rw [show inclLinear (n + 1) N (φ (formArg u)) = T ((0 : ℕ → ℝ), y) from congrArg Prod.fst he,
      T.symm_apply_apply]
  · rintro ⟨u, hu, rfl⟩
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact (hpt u hu).2
  · exact ContDiff.comp (g := fun u ↦ F (formArg u))
      (contDiff_iff_contDiffAt.2 fun u ↦ h.smooth.1 (formArg u) trivial) contDiff_fst
  · exact ContDiff.comp (g := fun X ↦ sh (X, stdSimplex.vertex 0))
      (contDiff_iff_contDiffAt.2 fun X ↦ h.smooth_shift.1 (X, stdSimplex.vertex 0) trivial)
      contDiff_fst
  · have := congrArg (fun z ↦ z.2 (Fin.last n)) (heq q.1 hq q.2)
    rw [← h.last (formArg q.1) hq]
    refine Eq.trans ?_ this.symm
    exact congrArg (formPosition k φ q) (Fin.ext rfl)
  · let i' : Fin ((p : ℕ) + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have := congrArg (fun z ↦ z.2 (rowDir i')) (heq q.1 hq q.2)
    have hrow := h.row (formArg q.1) hq i' hi'
    refine Eq.trans ?_ hrow
    refine Eq.trans ?_ this.symm
    exact congrArg (formPosition k φ q) (Fin.ext (by
      simp only [Fin.val_natAdd, val_rowDir, i']
      omega))

/-- **The members with the form have aligned birth charts**: near the points of the member in the
boxes of the form, with the chart of the form giving it. -/
theorem exists_isBirthChart_of_hasBirthForm {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    {μ : TangMember (markProj π (Mark k n)) K} (hμ : HasBirthForm p Q μ)
    {M : Set (Total 0 (k + (n + 1)) l)} {s : ExtSimplex l} {W₀ : Set (Fin (k + (n + 1)) → ℝ)}
    (hpart : ∀ e, e ∈ μ.base.part 0 ↔
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ M ∧ e.2 ∈ W₀) :
    ∃ (N : ℕ) (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len))
      (φ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len →
        (Fin N → ℝ) × Coord (n + 1))
      (F : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → ℝ)
      (sh : ℝ × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → Coord (n + 1)),
      HasFramedAxisData (a := SimplexCategory.mk 0) p Q (fun _ ↦ μ) dom φ F ∧
      IsOpen dom ∧ IsSmoothAlongFibres φ dom ∧
      (∀ q ∈ dom, (inclPoint N (φ q, q.2)).1 ∈ prependTimesEquiv k (n + 1) '' μ.base.part 0) ∧
      IsBirthChart (l := 0) p (memberOverPoint M s ∩ {y | y.2.1 ∈ W₀}) {q | formArg q.1 ∈ dom}
        (formPosition k φ) (fun q ↦ F (formArg q.1)) (fun z ↦ sh (z.1, stdSimplex.vertex 0)) := by
  obtain ⟨k', σ, W, N, dom, φ, F, sh, -, heq, hc, hdata⟩ := hμ
  refine ⟨N, dom, φ, F, sh, hdata, hc.isPatch.isOpen, hc.isPatch.smooth,
    fun q hq ↦ heq.le (hc.isPatch.mem_inter hq),
    isBirthChart_formPosition hc (heq.trans ?_)⟩
  congr 2
  ext e
  exact hpart e

/-- **From the aligned chart to the form**: when the points of the part are the positions `P`
without further coordinates, an aligned birth chart of `P` is a chart of the form. -/
theorem isBirthChart_formPoint {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart (l := 0) p P dom φ F sh)
    (hP : W ∩ σ.family.total = Prod.fst ⁻¹' (prependTimesEquiv k (n + 1) ''
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈ P})) :
    CobordismGeneral.Generation.IsBirthChart p (fun _ ↦ True) σ W
      {q | (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom} (formPoint φ)
      (fun q ↦ F (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (fun z ↦ sh (z.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) := by
  let T := prependTimesEquiv k (n + 1)
  set o : Fin 1 → ℝ := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  set D : Set (Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len) :=
    {q | (q.1, o) ∈ dom}
  have harg : ContDiff ℝ ∞ fun u : Coord (n + 1) ↦ (u, o) := contDiff_id.prodMk contDiff_const
  have hD : IsOpen D := h.isOpen.preimage (continuous_fst.prodMk continuous_const)
  have hD₀ : IsOpen {u : Coord (n + 1) | (u, o) ∈ dom} := h.isOpen.preimage harg.continuous
  let S : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin k → ℝ) × Coord (n + 1) :=
    (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (Fin.castAdd (n + 1) a)).prod
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd k i))
  have hS : ∀ y y', S y = S y' → y = y' := fun y y' e ↦ funext fun i ↦ by
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
    · exact congrFun (congrArg Prod.fst e) a
    · exact congrFun (congrArg Prod.snd e) a
  have hφ : ContDiffOn ℝ ∞ (fun u ↦ φ (u, o)) {u : Coord (n + 1) | (u, o) ∈ dom} :=
    h.contDiffOn.comp harg.contDiffOn fun _ hu ↦ hu
  have hsmooth : IsSmoothAlongFibres (formPoint φ) D :=
    isSmoothAlongFibres_iff_forall.2 fun j ↦
      (IsContDiffAlongFibres.of_contDiffOn (k := j) (g := fun u ↦ S (φ (u, o))) hD₀
        (S.contDiff.comp_contDiffOn (hφ.of_le (mod_cast le_top)))).mono fun _ hq ↦ ⟨hq, trivial⟩
  refine
    { isPatch := ⟨hD, hsmooth, fun q hq q' hq' e ↦ ?_, fun q hq ↦ ?_, ?_⟩
      smooth := (IsSmoothAlongFibres.of_contDiff (g := fun u ↦ F (u, o))
        (h.contDiff_height.comp harg)).mono (subset_univ _)
      smooth_shift := (IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ sh (X, o))
        (h.contDiff_shift.comp (contDiff_id.prodMk contDiff_const))).mono (subset_univ _)
      isAxisFunction := fun _ ↦ h.isAxisFunction o
      shift_axis := fun z ↦ h.shift_axis _
      last := fun q hq ↦ ?_
      row := fun q hq i hi ↦ ?_
      data := fun _ _ _ _ _ _ _ _ _ ↦ trivial }
  · have e₁ : φ (q.1, o) = φ (q'.1, o) := hS _ _ (congrArg Prod.fst e :)
    exact Prod.ext (Prod.mk.inj (h.injOn hq hq' (Prod.ext e₁ rfl))).1
      (topologicalSimplex_zero_eq _ _)
  · have hd : HasFDerivAt (fun u ↦ formPoint φ (u, q.2))
        (S.comp (fderiv ℝ (fun u ↦ φ (u, o)) q.1)) q.1 :=
      S.hasFDerivAt.comp q.1
        ((hφ.contDiffAt (hD₀.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    intro u v huv
    rw [show fibreDeriv (formPoint φ) q = _ from hd.fderiv] at huv
    exact h.injective_fderiv (q.1, o) hq (hS _ _ huv)
  · rw [hP]
    ext z
    obtain ⟨e, t⟩ := z
    simp only [mem_image, mem_preimage, inclPoint_eq, inclLinear_formPoint]
    constructor
    · rintro ⟨⟨u, t'⟩, hu, he⟩
      exact ⟨_, ⟨rfl, (h.mem_iff _ _).2 ⟨u, hu, rfl⟩⟩, congrArg Prod.fst he⟩
    · rintro ⟨y, ⟨hy₀, hy⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := (h.mem_iff _ _).1 hy
      refine ⟨(u, t), hu, Prod.ext (congrArg T (Prod.ext hy₀.symm ?_)) rfl⟩
      exact he
  · exact (congrArg (φ (q.1, o)) (Fin.ext rfl)).trans (h.last_eq (q.1, o) hq)
  · have hi' : (i : ℕ) ≤ p := Nat.lt_succ_iff.1 i.2
    refine Eq.trans ?_ (h.row_eq (q.1, o) hq (i.castLE p.isLt) hi' hi)
    exact congrArg (φ (q.1, o)) (Fin.ext (by
      simp only [Fin.val_natAdd, val_rowDir, Fin.val_castLE]
      omega))

end TangleGeneral.Higher
