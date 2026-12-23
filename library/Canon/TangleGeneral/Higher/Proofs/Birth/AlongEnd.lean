import Canon.TangleGeneral.Higher.Proofs.Birth.AlongLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMemberChart
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStage
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame

/-!
# The end of the contraction along the axis

At scale `0` the axis of a contracted member is its tangent line at the centre, and across it the
member has the linear part and the form there.  So it is the graph, over the plane of the
horizontal velocities at the centre, of any height which on this plane is the profile plus that
form, and the labels are those of the point of the member at the centre following the shears:
the contraction ends where straight moves of graphs over planes start.

## Main definitions

* `TangleGeneral.Higher.IsAlongEnd p σ ζ c P h J`: the planes and heights at the centres.

## Main results

* `TangleGeneral.Higher.isAlongEnd_profile_form`: heights of a profile and forms at the centres.
* `TangleGeneral.Higher.isAlongEnd_timedHeight`: frames of straight moves at their starts.
* `TangleGeneral.Higher.alongSet_eq_planeGraphSet`: **the members at scale `0` are the graph.**
* `TangleGeneral.Higher.alongLabelled_eq_planeGraphLabelled`: **so are the labelled families.**
* `TangleGeneral.Higher.toSimplex_alongStage_one`: so the deformation ends at these graphs.
-/

open Set Filter HigherBord HigherTangle
open CobordismGeneral.Generation
open scoped Matrix
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

/-- **The planes and heights at the centres**: in some chart of each member over the span, the
point of the centre lies over `c`, its horizontal velocities fill the plane `P`, and on it over
the span `h` is the profile plus the form there. -/
def IsAlongEnd (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (ζ : (Fin (l + 1) → ℝ) → ℝ) (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (K' i) l) : Prop :=
  ∀ s : ExtSimplex l, ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
    (∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      (Pi.single p X, pointParam) ∈ D) ∧
    c s.1 = axisCurve p ψ pointParam (ζ s.1) ∧
    (∀ y, P s.1 y = y ↔ ∃ v, fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
      (Pi.single p (ζ s.1)) v = y) ∧
    ∀ v, ζ s.1 + v p ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) →
      h (c s.1 + fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
          (Pi.single p (ζ s.1)) v, s.1) =
        G (Pi.single p (ζ s.1 + v p), pointParam) + axisForm p G (ζ s.1, pointParam) v v

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {ζ T : (Fin (l + 1) → ℝ) → ℝ} {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- At scale `0` the horizontal position is that of the centre moved by the velocity there. -/
theorem IsBirthChart.horizontal_alongPoint_zero {M : Set (Total 0 (k + (n + 1)) l)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sg : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (g : IsBirthChart p M D ψ G sg) {c : ℝ}
    {w : Fin (l + 1) → ℝ} (hc : (Pi.single p c, w) ∈ D) (x : Fin (n + 1) → ℝ) :
    horizontal k n (alongPoint p ψ G c 0 (x, w)) = axisCurve p ψ w c +
      fderiv ℝ (fun y ↦ horizontal k n (ψ (y, w))) (Pi.single p c)
        (Pi.single p (x p - c) + axisCross p x) := by
  have hl : HasDerivAt (fun Z : ℝ ↦ (Pi.single p Z : Fin (n + 1) → ℝ)) (Pi.single p 1) c :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
      (x := c) |>.hasDerivAt
  have hd : HasFDerivAt (fun y ↦ horizontal k n (ψ (y, w)))
      (fderiv ℝ (fun y ↦ horizontal k n (ψ (y, w))) (Pi.single p c)) (Pi.single p c) :=
    ((horizontal k n).differentiableAt.comp _
      ((g.contDiffAt_slice hc).differentiableAt (by simp))).hasFDerivAt
  have he : deriv (axisCurve p ψ w) c =
      fderiv ℝ (fun y ↦ horizontal k n (ψ (y, w))) (Pi.single p c) (Pi.single p 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun Z : ℝ ↦ (Pi.single p Z : Fin (n + 1) → ℝ)) c hd
      hl).deriv
  rw [map_add, show (Pi.single p (x p - c) : Fin (n + 1) → ℝ) = (x p - c) • Pi.single p 1 by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, ← he]
  funext i
  simp [alongPoint, axisChord, horizontal, add_assoc]

/-- At a point of the axis the velocities move the axis direction by the axis coordinate. -/
theorem IsBirthChart.fderiv_horizontal_axisDir {M : Set (Total 0 (k + (n + 1)) l)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sg : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (g : IsBirthChart p M D ψ G sg) (hn : 1 ≤ n)
    {X : ℝ} {w : Fin (l + 1) → ℝ} (hX : (Pi.single p X, w) ∈ D) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y ↦ horizontal k n (ψ (y, w))) (Pi.single p X) v ⟨k + n - 1, by omega⟩ =
      v p := by
  have hd := ((g.contDiffAt_slice hX).differentiableAt (by simp)).hasFDerivAt
  rw [← g.fderiv_axisDir hn hX v]
  exact congrFun (DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _ hd).fderiv v)
    ⟨k + n - 1, by omega⟩

variable (hn : 1 ≤ n) (hc : ∀ s : ExtSimplex l,
  ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
  (he : IsAlongEnd p σ ζ c P h J)
include hn hc he

/-- **At scale `0` the contracted members are the graph.** -/
theorem alongSet_eq_planeGraphSet (hT : ∀ s : ExtSimplex l, T s.1 = 0) :
    alongSet p σ.M ζ T J = planeGraphSet c P h J := by
  ext ⟨a, y, s⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain ⟨D, ψ, G, sg, g, hax, hcs, hP, hh⟩ := he s
  have hc₀ := hax _ (hc s)
  constructor
  · rintro ⟨hbox, D', ψ', G', sg', g', u, hu, hue⟩
    dsimp only at hu hue
    obtain ⟨x, hxp, hx, hxe⟩ := g.exists_alongPoint_chart hn g' hu
    rw [hue, hT] at hxe
    let v : Fin (n + 1) → ℝ := Pi.single p (x p - ζ s.1) + axisCross p x
    have hy : horizontal k n y = c s.1 +
        fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1)) v := by
      rw [← hxe, g.horizontal_alongPoint_zero hc₀, hcs]
    refine ⟨hbox, (hP _).2 ⟨v, by rw [hy, add_sub_cancel_left]⟩, ?_⟩
    dsimp only
    have hX : y (axisDir k n) = x p := by
      rw [← hxe]
      refine g.alongPoint_axisDir hn (q := (x, pointParam)) ?_
      dsimp only
      rw [← hT, hxp]
      exact hx
    have hb : y (axisDir k n) ∈ Ioo _ _ := mem_Ioo.2 (hbox (axisDir k n))
    rw [hX] at hb
    rw [hy, hh v (by simpa [v, axisCross_self] using hb), ← hxe]
    simp [v, alongPoint, axisForm, axisCross_self, axisCross_single,
      axisCross_eq_self p (axisCross_self p x)]
  · rintro ⟨hbox, hy, hlast⟩
    dsimp only at hy hlast
    obtain ⟨v, hv⟩ := (hP _).1 hy
    let x : Fin (n + 1) → ℝ := Pi.single p (ζ s.1 + v p) + axisCross p v
    have hxp : x p = ζ s.1 + v p := by simp [x]
    have hxv : Pi.single p (x p - ζ s.1) + axisCross p x = v := by
      rw [hxp, add_sub_cancel_left,
        show axisCross p x = axisCross p v by
          simp [x, axisCross_single, axisCross_eq_self p (axisCross_self p v)],
        single_add_axisCross]
    have hhor : horizontal k n (alongPoint p ψ G (ζ s.1) 0 (x, pointParam)) = horizontal k n y := by
      rw [g.horizontal_alongPoint_zero hc₀, hxv, ← hcs, hv, add_sub_cancel]
    have hX : x p = y (axisDir k n) := by
      have e := congrFun hhor ⟨k + n - 1, by omega⟩
      rw [g.horizontal_alongPoint_zero hc₀, hxv] at e
      simp only [horizontal, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, castSucc_eq_axisDir, axisCurve] at e
      rw [← e, g.part_axisDir hn hc₀, hxp]
      simp only [Pi.single_eq_same, add_right_inj]
      exact (g.fderiv_horizontal_axisDir hn hc₀ v).symm
    have hspan : y (axisDir k n) ∈ Ioo _ _ := mem_Ioo.2 (hbox (axisDir k n))
    rw [← hX] at hspan
    have hye : alongPoint p ψ G (ζ s.1) 0 (x, pointParam) = y := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ hlast.symm
        rw [show horizontal k n y = c s.1 +
          fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1)) v by
            rw [hv, add_sub_cancel], hh v (hxp ▸ hspan)]
        simp [x, alongPoint, axisForm, axisCross_single,
          axisCross_eq_self p (axisCross_self p v)]
      | cast i => simpa [horizontal] using congrFun hhor i
    refine ⟨hbox, D, ψ, G, sg, g, x, ?_, ?_⟩ <;> dsimp only <;> rw [hT]
    · exact ⟨hax _ hspan, fun a _ ↦ by simpa using hc₀⟩
    · exact hye

omit hc he in
/-- **Heights of a profile and forms at the centres**: where the profile is that of a chart over
the span and the quadratic of the form reads twice the form across the axis there. -/
theorem isAlongEnd_profile_form {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {q : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) → ℝ}
    (hs : ∀ s : ExtSimplex l, ∃ D ψ G sg,
      IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
        (∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
          (Pi.single p X, pointParam) ∈ D ∧ μ (X, s.1) = G (Pi.single p X, pointParam)) ∧
        (Pi.single p (ζ s.1), pointParam) ∈ D ∧ c s.1 = axisCurve p ψ pointParam (ζ s.1) ∧
        (∀ y, P s.1 y = y ↔ ∃ v, fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
          (Pi.single p (ζ s.1)) v = y) ∧
        ∀ v, q s.1 (fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
            (Pi.single p (ζ s.1)) v) = 2 * axisForm p G (ζ s.1, pointParam) v v) :
    IsAlongEnd p σ ζ c P
      (fun z ↦ μ (z.1 ⟨k + n - 1, by omega⟩, z.2) + 1 / 2 * q z.2 (z.1 - c z.2)) J := by
  intro s
  obtain ⟨D, ψ, G, sg, g, hax, hc₀, hcs, hP, hq⟩ := hs s
  refine ⟨D, ψ, G, sg, g, fun X hX ↦ (hax X hX).1, hcs, hP, fun v hv ↦ ?_⟩
  dsimp only
  rw [add_sub_cancel_left, hq, ← (hax _ hv).2, Pi.add_apply,
    g.fderiv_horizontal_axisDir hn hc₀, hcs,
    show axisCurve p ψ pointParam (ζ s.1) ⟨k + n - 1, by omega⟩ = ζ s.1 from
      (g.part_axisDir hn hc₀).trans (Pi.single_eq_same ..)]
  ring

omit hc he in
/-- **Frames of straight moves start at the end of the contraction**: where their planes and
centres are those at the centres, their profiles those of a chart over the span and their forms
read twice the form across the axis there. -/
theorem isAlongEnd_timedHeight {i : ℕ} (F : StraightFrame k n i l)
    (hs : ∀ s : ExtSimplex l, ∃ D ψ G sg,
      IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
        (∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
          (Pi.single p X, pointParam) ∈ D ∧ F.profile (X, s.1) = G (Pi.single p X, pointParam)) ∧
        (Pi.single p (ζ s.1), pointParam) ∈ D ∧
        F.centre s.1 = axisCurve p ψ pointParam (ζ s.1) ∧
        (∀ y, F.plane s.1 y = y ↔ ∃ v, fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
          (Pi.single p (ζ s.1)) v = y) ∧
        ∀ v, F.read s.1 (fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
            (Pi.single p (ζ s.1)) v) ⬝ᵥ F.form s.1 *ᵥ F.read s.1
              (fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam))) (Pi.single p (ζ s.1)) v) =
          2 * axisForm p G (ζ s.1, pointParam) v v) :
    IsAlongEnd p σ ζ F.centre F.plane
      (F.timedHeight (⟨k + n - 1, by omega⟩ : Fin (k + n)) fun _ ↦ 0) J := fun s ↦ by
  obtain ⟨D, ψ, G, sg, g, hax, hcs, hP, hh⟩ :=
    isAlongEnd_profile_form (μ := F.profile) (c := F.centre) (P := F.plane)
      (q := fun u y ↦ F.read u y ⬝ᵥ F.form u *ᵥ F.read u y) hn hs s
  exact ⟨D, ψ, G, sg, g, hax, hcs, hP, fun v hv ↦
    (F.timedHeight_zero _ _ s).trans (hh v hv)⟩

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (α : TwistAction k (n + 1) V)

omit he in
/-- **The end of the contraction along the axis is the labelled graph**: over the planes at the
centres, with the marks of the points at the centres following the shears. -/
theorem alongLabelled_eq_planeGraphLabelled
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    (he : IsAlongEnd p ρ.toPBordSimplex ζ c P h J) (hroom : IsAlongRoom p ρ.toPBordSimplex J ζ)
    (hζ : ContDiff ℝ ∞ ζ) (hTd : ContDiff ℝ ∞ T)
    (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) {C : (Fin (l + 1) → ℝ) → ℝ}
    (hC : ContDiff ℝ ∞ C) (hC' : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
    (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
    (hcut : AlongCuts p ρ.toPBordSimplex J ζ T) (hT : ∀ s : ExtSimplex l, T s.1 = 0)
    {hP : IsPlaneField P} {hcd : ContDiff ℝ ∞ c} {hh : ContDiff ℝ ∞ h}
    {hJ : IsPlanePlaced c P h J}
    {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ s, o s ∈ fibre ρ.M s}
    {hU : ∀ q : points (planeGraphBordism hP hcd hh J hJ).M,
      IsSourcePlane (P q.1.2.1) (⟨k + n - 1, by omega⟩ : Fin (k + n))
        (pathStart (markProj π V) (ρ.label (sectionPoints _ o ho q)))}
    (hsrc : ∀ s, o s = euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint ρ.toPBordSimplex (ζ s.1, s))) :
    alongLabelled α hn hroom hζ hTd hT' hC hC' hTC hcut =
      planeGraphLabelled hP hcd hh hJ α 0 ρ (sectionPoints _ o ho) hU := by
  refine shearFollowed_congr (hG := toSubmodule_normalPlanes _) (hG' := toSubmodule_normalPlanes _)
    _ _ rfl (PBordSimplex.ext rfl (alongSet_eq_planeGraphSet hn hc he hT)) (fun q q' e ↦ ?_)
    fun _ _ _ ↦ rfl
  change (euclid 0 _ ((0 : Fin 0 → ℝ), alongSource ρ.toPBordSimplex ζ T C
    (familyPoint (alongBordism hn hroom hζ hTd hT' hcut) q).1), q.1.2) = (o q'.1.2, q'.1.2)
  have hC₀ : C q.1.2.1 = 0 :=
    (hTC q.1.2).resolve_left fun e₁ ↦ zero_ne_one ((hT q.1.2).symm.trans e₁)
  rw [alongSource_of_eq_zero (z := (familyPoint _ q).1) hC₀, ← congrArg Prod.snd e, hsrc]
  simp [familyPoint, shrunkAxis, shrinkPoint, hT]

end TangleGeneral.Higher

namespace TangleGeneral.Higher

open CategoryTheory Opposite
open TangleGeneral.Labels (Labelled)

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}

/-- **The contraction along the axis of the data ends at the labelled graphs** over the planes at
the centres. -/
theorem toSimplex_alongStage_one (S : SimplexData (Z : SSet))
    (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
    (α : TwistAction k (n + 1) V) (hn : 1 ≤ n)
    (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
      ∀ i, IntSimplex (d.unop i).len L.unop.len)
    (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
      J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
    (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
    (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
      (s : ExtSimplex L'.unop.len),
      ζ ((Z : SSet).map f z) s.1 = ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
    (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
    (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      alongImage r α hn J ζ hζ hroom hcut w z ∈ Z.obj L)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ}
    {P : (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h : (Fin (k + n) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (he : IsAlongEnd p (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D)))
      (ζ (S.toSimplex D)) c P h (J (S.toSimplex D)))
    {hP : IsPlaneField P} {hcd : ContDiff ℝ ∞ c} {hh : ContDiff ℝ ∞ h}
    {hpl : IsPlanePlaced c P h (J (S.toSimplex D))}
    {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ s, o s ∈ fibre (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D))).M s}
    {hU : ∀ q : points (planeGraphBordism hP hcd hh (J (S.toSimplex D)) hpl).M,
      IsSourcePlane (P q.1.2.1) (⟨k + n - 1, by omega⟩ : Fin (k + n))
        (pathStart (markProj π V) ((r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k)
          (n := n + 1) (pathStart (markProj π V)) _ _).label (sectionPoints _ o ho q)))}
    (hsrc : ∀ s, o s = euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D)))
        (ζ (S.toSimplex D) s.1, s))) :
    (S.toSimplex ((alongStage S r α hn J hJ ζ hζ hζn hroom hcut hmem).deform
      (fun _ ↦ 1) D)).1 =
      planeGraphLabelled hP hcd hh hpl α 0
        (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
          (pathStart (markProj π V)) _ _) (sectionPoints _ o ho) hU :=
  (toSimplex_alongStage S r α hn J hJ ζ hζ hζn hroom hcut hmem _ D).trans
    (alongLabelled_eq_planeGraphLabelled hn (hroom _).centre α he _ _ _ _ _ _ _ _
      (fun s ↦ alongScale_one s) hsrc)

end TangleGeneral.Higher
