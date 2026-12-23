import Canon.Lemmas.TangleGeneral.ContractMap
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSet

/-!
# Members contracted along their axis

Once a member is contracted across its axis to scale `0`, contracting it along the axis about a
centre sends the axis to its chord through the centre, down to the tangent line there at scale
`0`, keeps the profile and takes across the axis at a point the linear part and the form of the
shrunk point.  These points do not depend on the chart, so the family of contracted members needs
no choice and restricts along maps of vertices.

## Main definitions

* `TangleGeneral.Higher.axisChord a c t`: a path contracted about a parameter.
* `TangleGeneral.Higher.alongPoint p φ F c t`: the contracted points about the centre `c`.
* `TangleGeneral.Higher.alongSet p M ζ T J`: the points at the scales `T` about the centres `ζ`.

## Main results

* `TangleGeneral.Higher.contractAbout_eq_axisChord`: the smooth form of the chords.
* `TangleGeneral.Higher.IsBirthChart.exists_alongPoint_eq`: independence of the chart.
* `TangleGeneral.Higher.alongSet_spatial`: naturality.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Chord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ → E} {c t X : ℝ}

/-- **A path contracted about a parameter**: the chord from its point there, stretched back, and
at scale `0` the tangent line. -/
def axisChord (a : ℝ → E) (c t X : ℝ) : E :=
  if t = 0 then a c + (X - c) • deriv a c else a c + t⁻¹ • (a (c + t • (X - c)) - a c)

/-- At scale `1` it is the path. -/
theorem axisChord_one : axisChord a c 1 X = a X := by
  simp [axisChord]

/-- It depends on the germ at the centre and on the shrunk parameter. -/
theorem axisChord_congr (h₀ : a =ᶠ[𝓝 c] b) (h₁ : a (c + t • (X - c)) = b (c + t • (X - c))) :
    axisChord a c t X = axisChord b c t X := by
  simp only [axisChord, h₀.eq_of_nhds, h₀.deriv_eq, h₁]

/-- A constant stays. -/
theorem axisChord_const (e : E) : axisChord (fun _ ↦ e) c t X = e := by
  simp [axisChord]

/-- The parameter stays. -/
theorem axisChord_id : axisChord (fun Y : ℝ ↦ Y) c t X = X := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [axisChord]
  · simp [axisChord, ht, add_sub_cancel_left]

/-- It is taken coordinate by coordinate. -/
theorem axisChord_apply {m : ℕ} {a : ℝ → Fin m → ℝ} (ha : DifferentiableAt ℝ a c) (i : Fin m) :
    axisChord a c t X i = axisChord (fun Y ↦ a Y i) c t X := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [axisChord, (hasDerivAt_pi.1 ha.hasDerivAt i).deriv]
  · simp [axisChord, ht]

/-- **On a set starred about the centres it is the contraction about them.** -/
theorem contractAbout_eq_axisChord {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace E] {f : ℝ × W → E} {U : Set (ℝ × W)} {ζ : W → ℝ} (hU : IsOpen U)
    (hζ : ContDiff ℝ ∞ ζ) (hstar : ∀ q ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (shrinkPoint ζ a q, q.2) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (t X : ℝ) {w : W} (hq : (shrinkPoint ζ t (X, w), w) ∈ U) :
    contractAbout f ζ t (X, w) = axisChord (fun Y ↦ f (Y, w)) (ζ w) t X := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (ζ w, w) ∈ U := by simpa [shrinkPoint] using hq
    rw [contractAbout_zero hU hζ hf (q := (X, w)) h0, axisChord, if_pos rfl,
      ((hasFDerivAt_section hU hf h0).hasDerivAt).deriv]
    simp [← map_smul]
  · rw [contractAbout_eq hU hζ hstar hf ht (q := (X, w)) hq, axisChord, if_neg ht]
    rfl

end Chord

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The horizontal positions of the axis. -/
def axisCurve (p : Fin (n + 1))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (w : Fin (l + 1) → ℝ) (X : ℝ) : Fin (k + n) → ℝ :=
  horizontal k n (φ (Pi.single p X, w))

/-- **The contracted point**: over the chord of the axis, with the linear part and the form
across it of the shrunk point. -/
def alongPoint (p : Fin (n + 1))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (c t : ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (axisChord (axisCurve p φ q.2) c t (q.1 p) +
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, q.2))) (Pi.single p (c + t • (q.1 p - c)))
        (axisCross p q.1))
    (F (Pi.single p (q.1 p), q.2) + axisForm p F (c + t • (q.1 p - c), q.2) q.1 q.1)

/-- At scale `1` the centre plays no part. -/
theorem alongPoint_one {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (c : ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    alongPoint p φ F c 1 q = alongPoint p φ F 0 1 q := by
  simp [alongPoint, axisChord_one]

/-- **The points of the axis which a chart holds to contract**: that at `X`, and those between
the centre `c` and the point shrunk to `t` of the offset. -/
def HoldsAxis (p : Fin (n + 1)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (w : Fin (l + 1) → ℝ) (c t X : ℝ) : Prop :=
  (Pi.single p X, w) ∈ dom ∧
    ∀ a ∈ Icc (0 : ℝ) 1, (Pi.single p (c + a • (c + t • (X - c) - c)), w) ∈ dom

namespace HoldsAxis

variable {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))} {w : Fin (l + 1) → ℝ} {c t X : ℝ}
  (h : HoldsAxis p dom w c t X)
include h

/-- It holds the centre. -/
theorem centre : (Pi.single p c, w) ∈ dom := by
  simpa using h.2 0 (left_mem_Icc.2 zero_le_one)

/-- It holds the shrunk point. -/
theorem shrunk : (Pi.single p (c + t • (X - c)), w) ∈ dom := by
  simpa using h.2 1 (right_mem_Icc.2 zero_le_one)

end HoldsAxis

/-- **The points at the scales `T` about the centres `ζ` in the boxes `J`**, by charts of whole
members. -/
def alongSet (p : Fin (n + 1)) (M : Set (Total 0 (k + (n + 1)) l))
    (ζ T : (Fin (l + 1) → ℝ) → ℝ) {K' : Fin (k + (n + 1)) → ℕ} (J : ∀ i, IntSimplex (K' i) l) :
    Set (Total 0 (k + (n + 1)) l) :=
  Prod.snd ⁻¹' boxFamily J ∩ {z | ∃ dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint M z.2.2) dom φ F sh ∧
      ∃ x, HoldsAxis p dom pointParam (ζ z.2.2.1) (T z.2.2.1) (x p) ∧
        alongPoint p φ F (ζ z.2.2.1) (T z.2.2.1) (x, pointParam) = z.2.1}

variable {K' : Fin (k + (n + 1)) → ℕ}

/-- The contracted points are in the boxes. -/
theorem alongSet_subset_box {M : Set (Total 0 (k + (n + 1)) l)} {ζ T : (Fin (l + 1) → ℝ) → ℝ}
    {J : ∀ i, IntSimplex (K' i) l} {z : Total 0 (k + (n + 1)) l} (hz : z ∈ alongSet p M ζ T J) :
    z.2 ∈ boxFamily J :=
  hz.1

/-- **The contraction restricts along maps of vertices.** -/
theorem alongSet_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (M : Set (Total 0 (k + (n + 1)) l)) (ζ T : (Fin (l + 1) → ℝ) → ℝ)
    (J : ∀ i, IntSimplex (K' i) l) :
    alongSet p (Total.map f ⁻¹' M) (ζ ∘ ExtSimplex.pushforward f) (T ∘ ExtSimplex.pushforward f)
        (fun i ↦ (J i).spatial f) =
      Total.map f ⁻¹' alongSet p M ζ T J :=
  rfl

namespace IsBirthChart

variable {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {M M' : Set (Total 0 (k + (n + 1)) l)}
  {dom dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

variable (hn : 1 ≤ n) (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} {c t : ℝ}
include hn hM

/-- **Independence of the chart**: a chart of a part with the points of the axis, and those near
the centre, gives the point alike. -/
theorem exists_alongPoint_eq (h' : IsBirthChart p M' dom' φ' F' sh') (hM' : M' ⊆ σ.M)
    (hax : HoldsAxis p dom s.1 c t (x p))
    (hmem : ((0 : Fin 0 → ℝ), φ (Pi.single p (x p), s.1), s) ∈ M')
    (hseg : ∀ a ∈ Icc (0 : ℝ) 1,
      ((0 : Fin 0 → ℝ), φ (Pi.single p (c + a • (c + t • (x p - c) - c)), s.1), s) ∈ M')
    (hnear : ∀ᶠ Y in 𝓝 c, ((0 : Fin 0 → ℝ), φ (Pi.single p Y, s.1), s) ∈ M') :
    ∃ y, y p = x p ∧ HoldsAxis p dom' s.1 c t (x p) ∧
      alongPoint p φ' F' c t (y, s.1) = alongPoint p φ F c t (x, s.1) := by
  obtain ⟨hx', -, hFax⟩ := h.axisRestriction_eq hn h' hM hM' hax.1 hmem
  have hFax' : F' (Pi.single p (x p), s.1) = F (Pi.single p (x p), s.1) := hFax
  have hs : ∀ a ∈ Icc (0 : ℝ) 1, (Pi.single p (c + a • (c + t • (x p - c) - c)), s.1) ∈ dom' :=
    fun a ha ↦ (h.axisRestriction_eq hn h' hM hM' (hax.2 a ha) (hseg a ha)).1
  set X' := c + t • (x p - c)
  have hmem' : ((0 : Fin 0 → ℝ), φ (Pi.single p X', s.1), s) ∈ M' := by
    simpa [X'] using hseg 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨hX', hφX', -⟩ := h.axisRestriction_eq hn h' hM hM' hax.shrunk hmem'
  have hchord : axisChord (axisCurve p φ' s.1) c t (x p) =
      axisChord (axisCurve p φ s.1) c t (x p) := by
    refine axisChord_congr ?_ (congrArg (horizontal k n) hφX')
    have hc : ∀ᶠ Y in 𝓝 c, (Pi.single p Y, s.1) ∈ dom :=
      (h.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
        (continuous_const (y := s.1)))).eventually_mem hax.centre
    filter_upwards [hc, hnear] with Y hY hY'
    exact congrArg (horizontal k n) (h.axisRestriction_eq hn h' hM hM' hY hY').2.1
  obtain ⟨ψ, -, hψp, hψd, hψH⟩ := h.hessian_eq_transition hn h' hM hM' hax.shrunk hmem'
  let v := fderiv ℝ ψ (Pi.single p X') (axisCross p x)
  have hv : v p = 0 := (hψp _).trans (axisCross_self p x)
  let y : Fin (n + 1) → ℝ := Pi.single p (x p) + v
  have e : y p = x p := by simp [y, hv]
  have hcross : axisCross p y = v := by simp [y, map_add, axisCross_eq_self p hv]
  refine ⟨y, e, ⟨hx', hs⟩, ?_⟩
  have hd : ∀ {N : Set (Total 0 (k + (n + 1)) l)} {D ψ₁ G sg},
      IsBirthChart p N D ψ₁ G sg → (Pi.single p X', s.1) ∈ D → ∀ u,
        fderiv ℝ (fun y ↦ horizontal k n (ψ₁ (y, s.1))) (Pi.single p X') u =
          horizontal k n (fderiv ℝ (fun y ↦ ψ₁ (y, s.1)) (Pi.single p X') u) :=
    fun g hg u ↦ DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _
      ((g.contDiffAt_slice hg).differentiableAt (by simp)).hasFDerivAt).fderiv u
  simp only [alongPoint]
  rw [e, hcross, hd h' hX', hd h hax.shrunk, hψd, hchord, hFax']
  congr 1
  simp only [axisForm, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, hcross, hψH, v, X']

end IsBirthChart

end TangleGeneral.Higher
