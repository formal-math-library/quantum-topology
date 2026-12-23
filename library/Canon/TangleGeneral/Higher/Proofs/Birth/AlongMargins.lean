import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongRows
import Canon.TangleGeneral.Higher.Proofs.Birth.CrossForm
import Canon.TangleGeneral.Higher.Proofs.Birth.LegWidth

/-!
# The margins of a leg bind the contraction along the axis

On a member which is, on the axis, another magnified across it (the horizontal points and
velocities stay and the forms across are multiplied), as after flattening, cutting down and
contracting across, the steep rows and the narrow tube of the other bound the rows and the other
coordinates before the axis.  Over a width where the axis varies less than a bound the chords stay
that near the point at the centre, so rows narrowed about it keep the gaps: the member has the
margins of the contraction along the axis, and so do the numbers of a leg.

## Main definitions

* `TangleGeneral.Higher.IsMagnifiedOn`: the axis of one chart is that of another magnified across.

## Main results

* `TangleGeneral.Higher.isMagnifiedOn_of_height`, `IsMagnifiedOn.across`: flattened and contracted
  charts.
* `TangleGeneral.Higher.IsBirthChart.hasAlongMargins`: **the margins from the bounds.**
* `TangleGeneral.Higher.hasAlongMargins_legNumbers`, `hasAlongMargins_legWidth`: **from the
  numbers of a leg**, for any width or for the chosen one about the inflection.
-/

open CategoryTheory Opposite Set Filter Function HigherBord HigherTangle
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation (axisCross_eq_self)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **The axis of `φ` over a set is that of `ψ` magnified by `c` across it**: the horizontal points
and velocities across are those of `ψ` and the forms across are `c` times those of `ψ`. -/
def IsMagnifiedOn (p : Fin (n + 1)) (S : Set ℝ) (c : ℝ)
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ)
    (ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) : Prop :=
  ∀ X ∈ S, horizontal k n (φ (Pi.single p X, pointParam)) =
      horizontal k n (ψ (Pi.single p X, pointParam)) ∧
    ∀ v : Fin (n + 1) → ℝ, v p = 0 →
      horizontal k n (fderiv ℝ (fun y ↦ φ (y, pointParam)) (Pi.single p X) v) =
          horizontal k n (fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p X) v) ∧
        ∀ w : Fin (n + 1) → ℝ, w p = 0 →
          fderiv ℝ (fderiv ℝ fun y ↦ F (y, pointParam)) (Pi.single p X) v w =
            c * fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p X) v w

variable {M M' : Set (Total 0 (k + (n + 1)) 0)}
  {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  {ψ' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg' : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  {D' : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))} {S : Set ℝ} {c : ℝ}

/-- **A height which is a function along the axis and a multiple of another magnifies it**, as
flattened and shifted heights do, where the horizontal coordinates are the same. -/
theorem isMagnifiedOn_of_height (g : IsBirthChart p M D ψ G sg)
    (g' : IsBirthChart p M' D' ψ' G' sg')
    (hhor : ∀ u, (u, pointParam) ∈ D' →
      horizontal k n (ψ' (u, pointParam)) = horizontal k n (ψ (u, pointParam))) {b : ℝ → ℝ}
    (he : ∀ u, G' (u, pointParam) = b (u p) + c * G (u, pointParam))
    (hS : ∀ X ∈ S, (Pi.single p X, pointParam) ∈ D ∧ (Pi.single p X, pointParam) ∈ D') :
    IsMagnifiedOn p S c ψ' G' ψ G := by
  intro X hX
  refine ⟨hhor _ (hS X hX).2, fun v hv ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · have e : (fun y ↦ horizontal k n (ψ' (y, pointParam))) =ᶠ[𝓝 (Pi.single p X)]
        fun y ↦ horizontal k n (ψ (y, pointParam)) :=
      (g'.eventually_mem (hS X hX).2).mono fun y hy ↦ hhor _ hy
    have h₁ := ((horizontal k n).hasFDerivAt.comp _
      ((g'.contDiffAt_slice (hS X hX).2).differentiableAt (by simp)).hasFDerivAt)
    have h₂ := ((horizontal k n).hasFDerivAt.comp _
      ((g.contDiffAt_slice (hS X hX).1).differentiableAt (by simp)).hasFDerivAt)
    exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq e)) v
  · have hF : ContDiff ℝ 2 fun y ↦ G' (y, pointParam) :=
      (g'.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hG : ContDiff ℝ 2 fun y ↦ G (y, pointParam) :=
      (g.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have e₁ : ∀ y, fderiv ℝ (fun y ↦ G' (y, pointParam)) y w =
        c * fderiv ℝ (fun y ↦ G (y, pointParam)) y w := fun y ↦ by
      refine (hasDerivAt_line (hF.differentiable two_ne_zero) y w).unique ?_
      refine (((hasDerivAt_line (hG.differentiable two_ne_zero) y w).const_mul c).const_add
        (b (y p))).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      simp [he, hw]
    refine (hasDerivAt_fderiv_line hF _ v w).unique ?_
    exact ((hasDerivAt_fderiv_line hG _ v w).const_mul c).congr_of_eventuallyEq
      (.of_forall fun r ↦ e₁ _)

/-- **Contracting across the axis keeps it magnified.** -/
theorem IsMagnifiedOn.across (hmag : IsMagnifiedOn p S c ψ' G' ψ G)
    (g' : IsBirthChart p M' D ψ' G' sg') (hS : ∀ X ∈ S, (Pi.single p X, pointParam) ∈ D) (t : ℝ) :
    IsMagnifiedOn p S c (fun q ↦ acrossPath p ψ' G' t q) (fun q ↦ acrossHeight p G' t q) ψ G := by
  intro X hX
  obtain ⟨h₀, h⟩ := hmag X hX
  refine ⟨by simpa only [g'.acrossPath_single (hS X hX)] using h₀,
    fun v hv ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · simpa only [g'.fderiv_acrossPath_single (hS X hX)] using (h v hv).1
  · simpa only [hessian_acrossHeight g'.contDiff_height g'.isAxisFunction] using (h v hv).2 w hw

/-- Over a width where the slope times it is at most `e` the chords about the middle stay within
`e` of the value there. -/
theorem abs_axisChord_sub_le {a : ℝ → ℝ} {x₀ W e t X : ℝ} (hW : 0 < W)
    (hd : ∀ Y ∈ Icc (x₀ - W) (x₀ + W), DifferentiableAt ℝ a Y)
    (he : ∀ Y ∈ Icc (x₀ - W) (x₀ + W), |deriv a Y| * W ≤ e) (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Icc (x₀ - W) (x₀ + W)) : |axisChord a x₀ t X - a x₀| ≤ e := by
  have h₀ : x₀ ∈ Icc (x₀ - W) (x₀ + W) := ⟨by linarith, by linarith⟩
  have hXW : |X - x₀| ≤ W := abs_le.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp only [axisChord, if_true, add_sub_cancel_left, smul_eq_mul, abs_mul]
    nlinarith [he x₀ h₀, mul_le_mul_of_nonneg_left hXW (abs_nonneg (deriv a x₀))]
  have hZ : x₀ + t • (X - x₀) ∈ Icc (x₀ - W) (x₀ + W) :=
    (convex_Icc _ _).add_smul_sub_mem h₀ hX ht
  have hb := (convex_Icc (x₀ - W) (x₀ + W)).norm_image_sub_le_of_norm_deriv_le (C := e / W) hd
    (fun Y hY ↦ (le_div_iff₀ hW).2 (he Y hY)) h₀ hZ
  simp only [axisChord, if_neg ht₀, add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_nonneg ht.1] at hb ⊢
  rw [inv_mul_le_iff₀ (lt_of_le_of_ne ht.1 ht₀.symm)]
  refine hb.trans ?_
  have he₀ : 0 ≤ e := (mul_nonneg (abs_nonneg _) hW.le).trans (he x₀ h₀)
  calc e / W * (t * |X - x₀|) ≤ e / W * (t * W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXW ht.1) (div_nonneg he₀ hW.le)
    _ = t * e := by field_simp

variable {K K' K₁ : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {s : ExtSimplex l}

/-- **The vectors across the axis of the whole member and of a chart of an open part**
correspond, with the same velocities and forms. -/
theorem IsBirthChart.exists_crossMap_part (hn : 1 ≤ n)
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
    {D₀ : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g₀ : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) D₀ ψ₀ G₀ sg₀) {X : ℝ}
    (hX : X ∈ foldSet σ s) (hW : foldPoint σ (X, s) ∈ W₀) :
    (Pi.single p X, pointParam) ∈ D₀ ∧
      ∃ L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ), Bijective L ∧ (∀ v, L v p = v p) ∧
        (∀ v, fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p X) (L v) =
          fderiv ℝ (fun y ↦ ψ₀ (y, pointParam)) (Pi.single p X) v) ∧
        ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ G₀ (y, pointParam)) (Pi.single p X) v w =
          fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p X) (L v) (L w) := by
  obtain ⟨hy, hf, hyX⟩ := foldPoint_mem (σ := σ) (z := (X, s)) hX
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ hW₀ g₀ (isCompact_singleton (x := foldPoint σ (X, s)))
      (singleton_subset_iff.2 hW) fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hy
  obtain ⟨x₁, hx₁, hxe⟩ := (h₁.mem_iff _ s).1 ⟨hy, hCV _ (mem_singleton _)⟩
  have hp : x₁ p = X := (h₁.part_axisDir hn hx₁).symm.trans ((congrFun hxe _).trans hyX)
  have hx : x₁ = Pi.single p X := by
    rw [h₁.eq_single_of_isFoldTangent hn inter_subset_left hx₁ (hxe.symm ▸ hf), hp]
  subst hx
  refine ⟨(hφ₁ _ hx₁ rfl).1, ?_⟩
  obtain ⟨L, hL, hLp, hLv, hLH⟩ := h₁.exists_crossMap hn inter_subset_left g hx₁
  refine ⟨L, ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩, hLp,
    fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [hLv, Filter.EventuallyEq.fderiv_eq
      ((h₁.eventually_mem hx₁).mono fun u hu ↦ (hφ₁ _ hu rfl).2)]
  · rw [← hLH, show (fun y ↦ F₁ (y, s.1)) = fun y ↦ G₀ (y, pointParam) from funext hF₁]

variable {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ l} {J : ∀ i, IntSimplex (K' i) l}
  {ζ : (Fin (l + 1) → ℝ) → ℝ} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **The margins from the bounds**: on a member magnified across from one with steep rows and a
narrow tube around a core, when over the new span, about the centre, the axis varies at most `e`,
the profile is within the width, and the intervals before the axis keep from the point at the
centre `e` and the bounds. -/
theorem IsBirthChart.hasAlongMargins (h : IsBirthChart p (memberOverPoint ν.M s) dom φ F sh)
    (hn : 1 ≤ n) (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {lo hi W δ eps ρ Λ W' e : ℝ}
    (hmag : IsMagnifiedOn p (Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
      (1 + Λ) φ F ψ G)
    (hfold : Icc lo hi ⊆ foldSet σ s) (hcore : ∀ X ∈ Icc lo hi, (foldPoint σ (X, s), s) ∈ Z)
    (hrows : HasCoreChart p σ Z s (IsRowSteep p lo hi W δ Λ)) (hδ : 0 < δ)
    (hcross : IsCrossNarrow p σ Z s lo hi eps ρ) (hflat : 2 * W ≤ (1 + Λ) * ρ)
    (hcentre : ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hW' : 0 < W')
    (hnear : Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (ζ s.1 - W') (ζ s.1 + W'))
    (hwide : Icc (ζ s.1 - W') (ζ s.1 + W') ⊆ Icc lo hi)
    (hslope : ∀ Y ∈ Icc (ζ s.1 - W') (ζ s.1 + W'), ∀ r : Fin (k + n),
      |deriv (fun Z ↦ foldPoint σ (Z, s) r.castSucc) Y| * W' ≤ e)
    (hwindow : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      F (Pi.single p X, pointParam) - W ≤ (J (Fin.last (k + n))).a 0 s ∧
        (J (Fin.last (k + n))).b (Fin.last _) s ≤ F (Pi.single p X, pointParam) + W)
    (hnarrow : ∀ r : Fin (k + n), IsNarrowRow k n p r.castSucc →
      foldPoint σ (ζ s.1, s) r.castSucc - ρ + e ≤ (J r.castSucc).a 0 s ∧
        (J r.castSucc).b (Fin.last _) s + e ≤ foldPoint σ (ζ s.1, s) r.castSucc + ρ)
    (hgap : ∀ r : Fin (k + n), r.castSucc < axisDir k n → ∀ j,
      let B := if IsNarrowRow k n p r.castSucc then δ else eps
      foldPoint σ (ζ s.1, s) r.castSucc + (e + B) < (J r.castSucc).a j s ∨
        (J r.castSucc).b j s + (e + B) < foldPoint σ (ζ s.1, s) r.castSucc) :
    HasAlongMargins p ν J ζ s := by
  set I := Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) with hI
  set a : ℝ → Fin (k + n) → ℝ := axisCurve p ψ pointParam with ha_def
  have hax : ∀ Y ∈ Icc lo hi, (Pi.single p Y, pointParam) ∈ D ∧
      ψ (Pi.single p Y, pointParam) = foldPoint σ (Y, s) := fun Y hY ↦
    (mem_foldPoints_iff hn g).1 (foldPoint_mem (hfold hY))
  have hopen : IsOpen {Y | (Pi.single p Y, pointParam) ∈ D} :=
    g.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk continuous_const)
  have hea : ∀ Y, (Pi.single p Y, pointParam) ∈ D → ∀ r, a Y r = foldPoint σ (Y, s) r.castSucc :=
    fun Y hY r ↦ by
      have hyM : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ σ.M :=
        (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY, rfl⟩
      have hmem : Y ∈ foldSet σ s := (mem_foldSet_iff hn g).2 hY
      rw [← ((mem_foldPoints_iff hn g).1 (foldPoint_mem (z := (Y, s)) hmem)).2]
      rfl
  -- the chords keep near the point at the centre
  have hchord : ∀ X ∈ Icc (ζ s.1 - W') (ζ s.1 + W'), ∀ t ∈ Icc (0 : ℝ) 1,
      ζ s.1 + t • (X - ζ s.1) ∈ I → ∀ r : Fin (k + n),
      |axisChord (axisCurve p φ pointParam) (ζ s.1) t X r -
        foldPoint σ (ζ s.1, s) r.castSucc| ≤ e := fun X hX t ht hsh r ↦ by
    have hc := hax (ζ s.1) (hwide ⟨by linarith, by linarith⟩)
    rw [axisChord_congr (a := axisCurve p φ pointParam) (b := a)
        (eventually_of_mem (isOpen_Ioo.mem_nhds hcentre) fun Y hY ↦ (hmag Y hY).1)
        (hmag _ hsh).1,
      axisChord_apply (g.differentiableAt_axisCurve hc.1), ← hea _ hc.1]
    refine abs_axisChord_sub_le hW' (fun Y hY ↦ ?_) (fun Y hY ↦ ?_) ht hX
    · exact differentiableAt_pi.1 (g.differentiableAt_axisCurve (hax _ (hwide hY)).1) r
    · refine le_of_eq_of_le ?_ (hslope Y hY r)
      rw [Filter.EventuallyEq.deriv_eq ((hopen.eventually_mem (hax _ (hwide hY)).1).mono
        fun Z hZ ↦ hea Z hZ r)]
  have hrowN : ∀ i (hi : i < p), (p : ℕ) + 1 ≤ n + i →
      IsNarrowRow k n p (rowOf k p i hi).castSucc := fun i hi hi' ↦ by
    have := Fin.lt_def.1 hi
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rowOf, Fin.val_castSucc] <;> omega
  have hshrink : ∀ X ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, ζ s.1 + t • (X - ζ s.1) ∈ I := fun X hX t ht ↦
    (convex_Ioo _ _).add_smul_sub_mem hcentre hX ht
  refine ⟨dom, φ, F, sh, W, ρ, δ, eps, h, hδ, ⟨hwindow, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X hX t ht i hi hi'
    obtain ⟨l₁, l₂⟩ :=
      abs_le.1 (hchord X (hnear hX) t ht (hshrink X hX t ht) (rowOf k p i hi))
    obtain ⟨n₁, n₂⟩ := hnarrow _ (hrowN i hi hi')
    exact ⟨by linarith, by linarith⟩
  · intro X hX t ht r hr j
    obtain ⟨l₁, l₂⟩ := abs_le.1 (hchord X (hnear hX) t ht (hshrink X hX t ht) r)
    exact (hgap r hr j).imp (fun e ↦ by linarith) fun e ↦ by linarith
  · intro X hX r hr j
    have hXn : X ∈ Icc (ζ s.1 - W') (ζ s.1 + W') :=
      closure_minimal hnear isClosed_Icc ((closure_Ioo (hcentre.1.trans hcentre.2).ne).symm ▸ hX)
    obtain ⟨l₁, l₂⟩ := abs_le.1
      (hchord X hXn 0 (left_mem_Icc.2 zero_le_one) (by simpa using hcentre) r)
    exact (hgap r hr j).imp (fun e ↦ by linarith) fun e ↦ by linarith
  · intro X hX v hv hW hcrit i hi hi'
    obtain ⟨W₀, D₀, ψ₀, G₀, sg₀, hW₀, g₀, hZ, hsteep⟩ := id hrows
    have hXs := hwide (hnear hX)
    have hfX := hfold hXs
    obtain ⟨hX₀, L, hL, hLp, hLv, hLH⟩ :=
      g.exists_crossMap_part hn hW₀ g₀ hfX (hZ _ (foldPoint_mem hfX).1 (hcore X hXs))
    obtain ⟨v₀, rfl⟩ := hL.2 v
    have hv₀ : v₀ p = 0 := (hLp v₀).symm.trans hv
    have hrow : ∀ u a (ha : a < p), (p : ℕ) + 1 ≤ n + a → u p = 0 → L u a = u a :=
      fun u a ha ha' hu ↦ by
      have e := congrFun (hLv u) (rowOf k p a ha).castSucc
      rwa [g.fderiv_rowOf (hax X hXs).1 ha ha' ((hLp u).trans hu),
        g₀.fderiv_rowOf hX₀ ha ha' hu] at e
    obtain ⟨-, hm⟩ := hmag X hX
    rw [if_pos (hrowN i hi hi'), hrow v₀ i hi hi' hv₀]
    have hF₀ : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × Unit ↦ G₀ (q.1, pointParam) :=
      g₀.contDiff_height.comp (contDiff_fst.prodMk contDiff_const)
    refine (IsSteepRows.abs_lt_of_axisForm hF₀ hsteep (fun _ ↦ g₀.isAxisFunction pointParam) hδ
      (X := X) (Icc_subset_uIcc hXs) hv₀ (fun u hu ↦ ?_) ?_ hi).le
    · by_cases hp : (p : ℕ) < n
      swap
      · rw [show u = 0 from funext fun a ↦ hu a (Fin.le_def.2 (by omega))]
        exact map_zero _
      show fderiv ℝ (fderiv ℝ fun y ↦ G₀ (y, pointParam)) (Pi.single p X) v₀ u = 0
      have hu' : ∀ a, a ≤ p → L u a = 0 := fun a ha ↦ by
        rcases ha.eq_or_lt with rfl | ha'
        · exact (hLp u).trans (hu _ le_rfl)
        · exact (hrow u a ha' (by omega) (hu p le_rfl)).trans (hu a ha)
      have e := hcrit (L u) hu'
      rw [(hm _ hv).2 _ (hu' p le_rfl)] at e
      rw [hLH]
      exact (mul_eq_zero.1 e).resolve_left (by linarith [hsteep.1])
    · refine le_of_le_of_eq (abs_le.1 hW).1 ?_
      simp only [axisForm, ContinuousLinearMap.bilinearComp_apply, smul_apply, smul_eq_mul,
        axisCross_eq_self p hv, axisCross_eq_self p hv₀, (hm _ hv).2 _ hv, ← hLH]
      ring
  · intro X hX v hv hW hvr r hr hk
    obtain ⟨W₀, D₀, ψ₀, G₀, sg₀, hW₀, g₀, hZ, hsmall⟩ := hcross.exists_chart
    have hXs := hwide (hnear hX)
    have hfX := hfold hXs
    obtain ⟨hX₀, L, hL, hLp, hLv, hLH⟩ :=
      g.exists_crossMap_part hn hW₀ g₀ hfX (hZ _ (foldPoint_mem hfX).1 (hcore X hXs))
    obtain ⟨v₀, rfl⟩ := hL.2 v
    have hv₀ : v₀ p = 0 := (hLp v₀).symm.trans hv
    obtain ⟨-, hm⟩ := hmag X hX
    rw [if_neg fun hN : IsNarrowRow k n p r.castSucc ↦ by
      obtain ⟨h₁, -, h₃⟩ := hN
      simp only [Fin.val_castSucc] at h₁ h₃
      omega]
    have hΛ : 0 < 1 + Λ := by
      obtain ⟨_, _, _, _, _, -, -, -, hsteep⟩ := id hrows
      linarith [hsteep.1]
    have hform : 2 * |axisForm p G₀ (X, pointParam) v₀ v₀| ≤ ρ := by
      have e : axisForm p F (X, pointParam) (L v₀) (L v₀) =
          (1 + Λ) * axisForm p G₀ (X, pointParam) v₀ v₀ := by
        simp only [axisForm, ContinuousLinearMap.bilinearComp_apply, smul_apply, smul_eq_mul,
          axisCross_eq_self p hv, axisCross_eq_self p hv₀, (hm _ hv).2 _ hv, ← hLH]
        ring
      rw [e, abs_mul, abs_of_pos hΛ] at hW
      nlinarith
    obtain ⟨-, hlt⟩ := hsmall X (Icc_subset_uIcc hXs) 0 (left_mem_Icc.2 zero_le_one) v₀ hv₀
      (fun i hi hi' ↦ by
        have e := congrFun (hLv v₀) (rowOf k p i hi).castSucc
        rw [g.fderiv_rowOf (hax X hXs).1 hi hi' hv, g₀.fderiv_rowOf hX₀ hi hi' hv₀] at e
        rw [← e]
        exact hvr i hi hi')
      (by rwa [axisZoom_zero_eq_axisForm g₀.contDiff_height hv₀])
    have hb := norm_fderiv_lt_of_norm_axisBlow hv₀
      ((g₀.contDiffAt_slice hX₀).differentiableAt (by simp)) hlt r
    rw [← hLv v₀] at hb
    exact (congrArg abs (congrFun (hm (L v₀) hv).1 r)).trans_le hb.le

/-- Narrowed outer intervals stay within the size of the point at the centre. -/
private theorem narrowed_mem {c R g e ρ a₀ b₀ a₁ b₁ : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hlen : R * (b₁ - a₀) + e < ρ) (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (ho₀ : b₀ + g ≤ c)
    (ho₁ : c + g ≤ a₁) :
    c - ρ + e ≤ c + R * (a₀ - c) ∧ c + R * (b₁ - c) + e ≤ c + ρ := by
  constructor <;> nlinarith

/-- A gap kept from an interval keeps the narrowed one and what lies below it. -/
private theorem narrowed_gap {c R g e δ a b : ℝ} (hR : 0 < R) (he : e + δ ≤ R * g)
    (h : c + g < a ∨ b + g < c) :
    c + (e + δ) < c + R * (a - c) ∨ c + R * (b - c) + (e + δ) < c :=
  h.imp (fun h ↦ by nlinarith) fun h ↦ by nlinarith

/-- The variation and the bound of the horizontal coordinates are within the gap. -/
private theorem add_eps_le {g e : ℝ} (hg : 0 ≤ g) (he : e ≤ g / 4) : e + g / 4 ≤ g := by
  linarith

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfoldStar : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The numbers of a leg give the margins** to a family whose members are, on their axes, the
reached ones magnified across by one more than the flattening, in intervals over a width about
the centre, with the rows inside those narrowed about the point there at the rate, the others
before the axis inside the reached ones and the last time inside the reached levels. -/
theorem hasAlongMargins_legNumbers {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {K₁ : Fin (k + (n + 1)) → ℕ} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ L.unop.len}
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len} {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {s : ExtSimplex L.unop.len} {W' : ℝ}
    (hmag : ∃ dom φ F sh D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) D ψ G sg ∧
      IsMagnifiedOn p (Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
        (1 + legFlattening r hfoldStar hn hcharts flat hflat z s.1) φ F ψ G ∧
      ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        F (Pi.single p X, pointParam) ∈ Icc (((reachedFamily r z).I (Fin.last (k + n))).a 0 s)
          (((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s))
    (hlast : ((reachedFamily r z).I (Fin.last (k + n))).a 0 s ≤ (J (Fin.last (k + n))).a 0 s ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤
        ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s)
    (hcentre : ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hwidth : IsAxisWidth (reachedFamily r z).toPBordSimplex
      ((spanStart r hfoldStar hn).value z) ((spanEnd r hfoldStar hn).value z) (fun t ↦ ζ t.1)
      ((legVariation r hfoldStar hn hcharts).value z) s W')
    (hnear : Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (ζ s.1 - W') (ζ s.1 + W'))
    (hrow : ∀ i, IsNarrowRow k n p i → ∀ j,
      let c := foldPoint (reachedFamily r z).toPBordSimplex (ζ s.1, s) i
      let R := (legRate r hfoldStar hn hcharts).value z s
      c + R * (((reachedFamily r z).I i).a j s - c) ≤ (J i).a j s ∧
        (J i).b j s ≤ c + R * (((reachedFamily r z).I i).b j s - c))
    (hother : ∀ i, i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j,
      ((reachedFamily r z).I i).a j s ≤ (J i).a j s ∧
        (J i).b j s ≤ ((reachedFamily r z).I i).b j s) :
    HasAlongMargins p ν J ζ s := by
  obtain ⟨dom, φ, F, sh, D, ψ, G, sg, h, g, hm, hF⟩ := hmag
  obtain ⟨hW', hP, hQ, hslope⟩ := hwidth
  obtain ⟨hR, hδ, he, heδ, heg, hlen⟩ := legRate_spec r hfoldStar hn hcharts z s
  obtain ⟨-, -, hcross, -⟩ := legNear_spec r hfoldStar hn hcharts z s
  obtain ⟨-, hsteep, hle, -⟩ := legFlattening_spec r hfoldStar hn hcharts flat hflat z s.1
  have hs : simplexPoint s.1 = s := Subtype.ext (by simp [simplexPoint_val])
  simp only [hs] at hsteep hle
  have hwide : Icc (ζ s.1 - W') (ζ s.1 + W') ⊆
      Icc ((spanStart r hfoldStar hn).value z s) ((spanEnd r hfoldStar hn).value z s) :=
    Icc_subset_Icc hP.le hQ.le
  have hgap : IsRowGap (reachedFamily r z).toPBordSimplex ((spanStart r hfoldStar hn).value z)
      ((spanEnd r hfoldStar hn).value z) s ((rowGapValue r hfoldStar hn hcharts).value z s) :=
    (gapMargins r hfoldStar hn hcharts).allows_choice z s
  have hcin := hwide (show ζ s.1 ∈ _ from ⟨by linarith, by linarith⟩)
  have hspan := span_subset_foldSet r hfoldStar hn z s
  refine h.hasAlongMargins (σ := (reachedFamily r z).toPBordSimplex) hn g
    (Z := legCore (reachedFamily r z).I)
    (lo := (spanStart r hfoldStar hn).value z s) (hi := (spanEnd r hfoldStar hn).value z s)
    hm hspan ?_ (HasCoreChart.mono hsteep fun _ _ _ hf ↦ hf.1) hδ hcross hle.le hcentre hW'
    hnear hwide (fun Y hY a ↦ (hslope Y hY a.castSucc a.castSucc_lt_last.ne).le) ?_ ?_ ?_
  · exact fun X hX ↦
      foldPoint_mem_legCore hn (hcharts z) (hfoldStar z).some hX (foldPoint_mem (hspan hX))
  · intro X hX
    have e : ((legSetting r hfoldStar hn hcharts).width.value z s : ℝ) =
        ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s -
          ((reachedFamily r z).I (Fin.last (k + n))).a 0 s := rfl
    obtain ⟨h₁, h₂⟩ := hF X hX
    constructor <;> linarith [hlast.1, hlast.2]
  · intro a ha
    obtain ⟨o₁, o₂⟩ := hgap.outer hspan hcin ha.ne.2
    obtain ⟨m₁, m₂⟩ := narrowed_mem hR.1.le hgap.1.le (hlen _ ha)
      ((((reachedFamily r z).I _).lt 0 s).le) ((((reachedFamily r z).I _).lt (Fin.last _) s).le)
      o₁.le o₂.le
    exact ⟨m₁.trans (hrow _ ha 0).1, (add_le_add_left (hrow _ ha (Fin.last _)).2 _).trans m₂⟩
  · intro a ha j
    dsimp only
    have hall := hgap.2 (ζ s.1) hcin a.castSucc a.castSucc_lt_last.ne j
    by_cases hN : IsNarrowRow k n p a.castSucc
    · rw [if_pos hN]
      exact (narrowed_gap hR.1 heδ hall).imp (fun e ↦ e.trans_le (hrow _ hN j).1)
        fun e ↦ lt_of_le_of_lt (by linarith [(hrow _ hN j).2]) e
    · rw [if_neg hN]
      obtain ⟨h₁, h₂⟩ := hother _ ha hN j
      have hE : (legVariation r hfoldStar hn hcharts).value z s +
          (legEps r hfoldStar hn hcharts).value z s ≤
            (rowGapValue r hfoldStar hn hcharts).value z s := add_eps_le hgap.1.le heg
      refine hall.imp (fun h ↦ ?_) fun h ↦ ?_ <;> linarith

variable (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
  ∃ Y ∈ Icc ((innerStart r hfoldStar).value z s) ((innerEnd r hfoldStar).value z s),
    deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)

/-- **The chosen width and magnification give the margins** about the inflection. -/
theorem hasAlongMargins_legWidth {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {K₁ : Fin (k + (n + 1)) → ℕ} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ L.unop.len}
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len} {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {s : ExtSimplex L.unop.len}
    (hζ : ζ s.1 = (legInflection r hfoldStar hn hcharts hdown).value z s)
    (hmag : ∃ dom φ F sh D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) D ψ G sg ∧
      IsMagnifiedOn p (Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
        (1 + legMagnification r hfoldStar hn hcharts hdown flat hflat z s.1) φ F ψ G ∧
      ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        F (Pi.single p X, pointParam) ∈ Icc (((reachedFamily r z).I (Fin.last (k + n))).a 0 s)
          (((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s))
    (hlast : ((reachedFamily r z).I (Fin.last (k + n))).a 0 s ≤ (J (Fin.last (k + n))).a 0 s ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤
        ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s)
    (hcentre : ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hnear : Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (ζ s.1 - (legWidth r hfoldStar hn hcharts hdown).value z s)
        (ζ s.1 + (legWidth r hfoldStar hn hcharts hdown).value z s))
    (hrow : ∀ i, IsNarrowRow k n p i → ∀ j,
      let c := legCentre r hfoldStar hn hcharts hdown z s i
      let R := (legRate r hfoldStar hn hcharts).value z s
      c + R * (((reachedFamily r z).I i).a j s - c) ≤ (J i).a j s ∧
        (J i).b j s ≤ c + R * (((reachedFamily r z).I i).b j s - c))
    (hother : ∀ i, i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j,
      ((reachedFamily r z).I i).a j s ≤ (J i).a j s ∧
        (J i).b j s ≤ ((reachedFamily r z).I i).b j s) :
    HasAlongMargins p ν J ζ s := by
  obtain ⟨hW, hP, hQ, hslope⟩ :=
    (legWidthMargins r hfoldStar hn hcharts hdown).allows_choice z s
  obtain ⟨-, -, hP', hQ'⟩ := span_eq r hfoldStar hn z s
  refine hasAlongMargins_legNumbers r hfoldStar hn hcharts
    (magnificationMargins r hfoldStar hn hcharts hdown flat hflat)
    (fun _ z s ↦ isUpperSet_andAbove _ _ _ _ z s) z hmag hlast hcentre
    (W' := (legWidth r hfoldStar hn hcharts hdown).value z s) ?_ hnear ?_ hother
  · rw [IsAxisWidth, hζ]
    exact ⟨hW, hP'.trans hP, hQ.trans hQ', hslope⟩
  · simpa only [legCentre, hζ] using hrow

end TangleGeneral.Higher
