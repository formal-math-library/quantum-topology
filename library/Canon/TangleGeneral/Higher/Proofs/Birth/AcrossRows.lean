import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossCuts
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.CoreCharts

/-!
# The cuts of the rows through the contraction across the axis

The zoomed height at a scale is that of the height at the scaled point, so steep rows of a height
which is, across the axis, a multiple of one around the core keep the cuts of the rows at every
scale, where the intervals of the rows are away from the axis and the height is not more than the
width below the profile.  With the intervals of the directions which are not read clear of the
contracted points the contraction has all its cuts.

## Main definitions

* `TangleGeneral.Higher.IsZoomSteep`: steep rows of a height, up to a factor across the axis.

## Main results

* `TangleGeneral.Higher.axisZoom_flattened`: a flattened height is such a multiple.
* `TangleGeneral.Higher.hasAcrossCuts_of_steep`: **the cuts from the margins.**
-/

open Set Filter Function HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **Steep rows up to a factor**: across the axis the height is a positive multiple of one with
steep rows for this multiple. -/
def IsZoomSteep (p : Fin (n + 1)) (lo hi W δ : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∃ f₀ Λ, ContDiff ℝ ∞ f₀ ∧ IsAxisFunction f₀ p ∧
    (∀ u t, axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) (u, (), t) =
      (1 + Λ) * axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f₀ q.1) (u, (), t)) ∧
    IsRowSteep p lo hi W δ Λ f₀

/-- **Moving the profile and magnifying beyond it magnifies the zoom**, at every scale. -/
theorem axisZoom_flattened {f f₀ : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hA : IsAxisFunction f p) (hf₀ : ContDiff ℝ ∞ f₀) (hA₀ : IsAxisFunction f₀ p) {b : ℝ → ℝ}
    {c : ℝ} (he : ∀ u, f u = b (u p) + c * (f₀ u - f₀ (Pi.single p (u p))))
    (u : Fin (n + 1) → ℝ) (t : ℝ) :
    axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) (u, (), t) =
      c * axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f₀ q.1) (u, (), t) := by
  have hS := isSmoothAlongFibres_const_slice hf
  have hS₀ := isSmoothAlongFibres_const_slice hf₀
  have hz : ∀ {g : (Fin (n + 1) → ℝ) → ℝ},
      IsSmoothAlongFibres (fun q : (Fin (n + 1) → ℝ) × Unit ↦ g q.1) univ → Continuous fun t ↦
        axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ g q.1) (u, (), t) := fun hg ↦
    (continuous_axisZoom hg).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hz hS)
    (continuous_const.mul (hz hS₀)) fun r hr ↦ mul_left_cancel₀ (pow_ne_zero 2 hr) ?_) t
  have e := sq_mul_axisZoom p hS (fun _ ↦ hA) u () r
  have e₀ := sq_mul_axisZoom p hS₀ (fun _ ↦ hA₀) u () r
  dsimp only at e e₀
  simp only [Pi.mul_apply]
  rw [e, mul_left_comm, e₀, he, he]
  simp

variable {K K' : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {J : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}

/-- **The cuts from the margins**: steep rows up to a factor around a core which holds the axis
and the sources, in a span and above the width below the profile; intervals of the rows away from
the axis and those of the directions which are not read clear of the contracted points. -/
theorem hasAcrossCuts_of_steep (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n) (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hlast : ∀ j (s : ExtSimplex l), ∃ c, (σ.I (Fin.last (k + n))).a c s ≤
      (J (Fin.last (k + n))).a j s ∧
        (J (Fin.last (k + n))).b j s ≤ (σ.I (Fin.last (k + n))).b c s)
    (haxis : ∀ (s : ExtSimplex l) (X : ℝ), ∀ a ∈ foldPoints σ (X, s), (a, s) ∈ boxFamily J →
      ∀ j, X ∉ Icc ((J (axisDir k n)).a j s) ((J (axisDir k n)).b j s))
    (lo hi W δ : ExtSimplex l → ℝ) (hδ : ∀ s, 0 < δ s)
    (hsteep : ∀ s, HasCoreChart p σ Z s (IsZoomSteep p (lo s) (hi s) (W s) (δ s)))
    (hcore : ∀ z ∈ acrossSet p σ.M T J, (acrossSource p σ.M T z, z.2.2) ∈ Z ∧
      z.2.1 (axisDir k n) ∈ uIcc (lo z.2.2) (hi z.2.2) ∧
        ∀ a ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2), (a, z.2.2) ∈ Z ∧
          a (Fin.last (k + n)) - W z.2.2 ≤ z.2.1 (Fin.last (k + n)))
    (hfar : ∀ z ∈ acrossSet p σ.M T J, ∀ i : Fin (k + (n + 1)), i < axisDir k n → k ≤ (i : ℕ) →
      k + n ≤ i + ((p : ℕ) + 1) → ∀ j, (J i).a j z.2.2 ≤ z.2.1 i → z.2.1 i ≤ (J i).b j z.2.2 →
        ∀ a ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2), δ z.2.2 ≤ |z.2.1 i - a i|)
    (hunread : ∀ z ∈ acrossSet p σ.M T J, ∀ i : Fin (k + (n + 1)), i < axisDir k n →
      ((i : ℕ) < k ∨ (i : ℕ) + ((p : ℕ) + 1) < k + n) →
        ∀ j, z.2.1 i ∉ Icc ((J i).a j z.2.2) ((J i).b j z.2.2)) :
    HasAcrossCuts p σ T J := by
  refine hasAcrossCuts_of_before hroom hn hT hT01 hlast haxis fun z hz i hi' j h₁ h₂ ↦ ?_
  by_cases hrow : k ≤ (i : ℕ) ∧ k + n ≤ i + ((p : ℕ) + 1)
  swap
  · exact absurd ⟨h₁, h₂⟩ (hunread z hz i hi' (by omega) j)
  obtain ⟨hk, hr⟩ := hrow
  have hik : (i : ℕ) < k + n - 1 := hi'
  -- a chart at the point
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  set s := z.2.2
  have hzp : z.2.1 (axisDir k n) = x p := by
    rw [← he, ← axisDir_eq_row p (by omega)]
    exact h.acrossPath_axis hn (q := (x, s.1)) hx
  have hfa : φ (Pi.single p (x p), s.1) ∈ foldPoints σ (z.2.1 (axisDir k n), s) :=
    ⟨hM ((h.mem_iff _ s).2 ⟨_, hx.1, rfl⟩), h.isFoldTangent_single hn hM hx.1,
      (h.part_axisDir hn hx.1).trans (by simp [hzp])⟩
  obtain ⟨hsrcZ, hspan, hfold⟩ := hcore z hz
  obtain ⟨haZ, hlev⟩ := hfold _ hfa
  have hfar' := hfar z hz i hi' hk hr j h₁ h₂ _ hfa
  rw [acrossSource_eq hn hz h hM hx he] at hsrcZ
  -- a chart with the height of the core
  obtain ⟨W₀, D, ψ, G, sg, hW₀, g, hgZ, f₀, Λ, hf₀, hA₀, hzoom, hrows⟩ := hsteep s
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    {φ (Pi.single p (x p), s.1), φ (axisScale p (T s.1) x, s.1)}
  have hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ (rfl | rfl)
    · exact hfa.1
    · exact hM ((h.mem_iff _ s).2 ⟨_, hx.2, rfl⟩)
  have hCW : C ⊆ W₀ := by
    rintro _ (rfl | rfl)
    exacts [hgZ _ (hCM _ (mem_insert _ _)) haZ, hgZ _ (hCM _ (mem_insert_of_mem _ rfl)) hsrcZ]
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, hCV, -, hc, -, hF, -, -⟩ :=
    exists_isBirthChart_near σ hW₀ g (((finite_singleton _).insert _).isCompact : IsCompact C)
      hCW hCM
  obtain ⟨u, hu, hue, -⟩ := h.exists_acrossPath_eq hn hM hc inter_subset_left hx
    ⟨hCM _ (mem_insert _ _), hCV _ (mem_insert _ _)⟩
    ⟨hCM _ (mem_insert_of_mem _ rfl), hCV _ (mem_insert_of_mem _ rfl)⟩
  rw [he] at hue
  refine ⟨_, dom₁, φ₁, F₁, sh₁, inter_subset_left, hc, u, hu, hue, ?_⟩
  have hup : u p = x p := by
    rw [← hzp, ← hue, ← axisDir_eq_row p (by omega)]
    exact (hc.acrossPath_axis hn (q := (u, s.1)) hu).symm
  have hau : φ₁ (Pi.single p (u p), s.1) = φ (Pi.single p (x p), s.1) := by
    obtain ⟨y, hy, hye⟩ := (hc.mem_iff _ s).1 ⟨hCM _ (mem_insert _ _), hCV _ (mem_insert _ _)⟩
    have hyp : y p = u p := by
      rw [hup, ← hzp, show z.2.1 (axisDir k n) = φ (Pi.single p (x p), s.1) (axisDir k n) from
        hfa.2.2.symm, ← hye]
      exact (hc.part_axisDir hn hy).symm
    rw [← hye, hc.eq_single_of_isFoldTangent hn inter_subset_left hy (hye ▸ hfa.2.1), hyp]
  have hc₁ := hc.across hn hT (M' := {y : Total 0 (k + (n + 1)) l |
    ∃ u, (u, y.2.2.1) ∈ acrossDom p dom₁ T ∧
      acrossPath p φ₁ F₁ (T y.2.2.1) (u, y.2.2.1) = y.2.1}) fun _ _ ↦ Iff.rfl
  have hd := hc₁.fderiv_slice (q := (u, s.1)) hu
  simp only [hd]
  have hslice : ∀ y t, axisZoom p F₁ (y, s.1, t) =
      (1 + Λ) * axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f₀ q.1) (y, (), t) := by
    intro y t
    rw [← hzoom y t, ← axisZoom_slice (isSmoothAlongFibres_height hc.contDiff_height)
      (fun w ↦ hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) y s.1 t]
    simp only [hF]
  -- the row
  let a : Fin (n + 1) := ⟨i + ((p : ℕ) + 1) - (k + n), by omega⟩
  have ha : a < p := Fin.lt_def.2 (show (i : ℕ) + ((p : ℕ) + 1) - (k + n) < p by omega)
  have ha' : (p : ℕ) + 1 ≤ n + a :=
    show (p : ℕ) + 1 ≤ n + ((i : ℕ) + ((p : ℕ) + 1) - (k + n)) by omega
  have hia : (⟨k + n + a - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) = i :=
    Fin.ext (show k + n + ((i : ℕ) + ((p : ℕ) + 1) - (k + n)) - ((p : ℕ) + 1) = i by omega)
  have hrowu : z.2.1 i - φ (Pi.single p (x p), s.1) i = u a := by
    rw [← hau, ← hue, ← hia, hc.acrossPath_row (q := (u, s.1)) hu a ha.le ha',
      hc.row_eq _ hu.1 a ha.le ha']
    simp [ha.ne]
  refine hc₁.surjective_of_isSteepRows (P := Unit) (F := fun q ↦ f₀ q.1)
    (isSmoothAlongFibres_const_slice hf₀) (fun _ ↦ hA₀) (lo := fun _ ↦ lo s) (hi := fun _ ↦ hi s)
    (W := fun _ ↦ W s) (δ := fun _ ↦ δ s) (s := ()) hrows (hδ s) (q := (u, s.1)) hu (X := u p)
    (t := T s.1) (c := F₁ (Pi.single p (u p), s.1)) (by rwa [hup, ← hzp]) (hT01 s)
    (fun y hy ↦ ?_) ?_ ha (by simpa [← hrowu] using hfar') hk hr
  · rw [acrossHeight, hslice]
    dsimp only at hy ⊢
    rw [hy]
    simp only [← hy, single_add_axisCross]
  · dsimp only
    rw [hue, ← hc.last_eq _ hu.1, hau]
    exact hlev

end TangleGeneral.Higher
