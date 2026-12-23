import Canon.Lemmas.Tangle.Higher.BoxFamily
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.TangleGeneral.Higher.Proofs.Box.Graph
import Canon.TangleGeneral.Higher.Proofs.SheetFamily

/-!
# Closed sets that are graphs over moving planes near each point

A subset of a family of boxes that agrees near a point with the carrier of a graph over a moving
plane is near that point a submersive family of `n`-manifolds; it is submersive on a cut where the
differential of the sheet maps onto the coordinates of the cut, and its members have the image of
this differential as tangent plane.

## Main definitions

* `TangleGeneral.Higher.position`: the position and parameter of a point.
* `TangleGeneral.Higher.Agrees`: agreement with a graph in an open set of positions.

## Main statements

* `TangleGeneral.Higher.Agrees.submersion`, `Agrees.cut_submersive`,
  `Agrees.exists_fibreEquation`.
-/

open Filter Module Set HigherBord
open HigherTangle (fibre)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l d : ℕ}

/-- The position of a point of a family of boxes without further directions. -/
def position (x : Total 0 d l) : (Fin d → ℝ) × (Fin (l + 1) → ℝ) :=
  (x.2.1, x.2.2.1)

/-- The position is continuous. -/
theorem continuous_position : Continuous (position (d := d) (l := l)) :=
  (continuous_fst.comp continuous_snd).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-- The set `M` consists, at the positions in `V`, of the points of the graph. -/
def Agrees (g : Graph k n l) (M : Set (Total 0 (k + n) l))
    (V : Set ((Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ))) : Prop :=
  IsOpen V ∧ ∀ x, position x ∈ V → (x ∈ M ↔ position x ∈ g.carrier)

namespace Agrees

variable {g : Graph k n l} {M : Set (Total 0 (k + n) l)}
  {V : Set ((Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ))} (h : Agrees g M V)
include h

/-- In the ambient vector space the graph and the sum of the simplex coordinates give a local
equation, whose derivative kills exactly the derivatives of the sheet along the simplex. -/
theorem exists_ambientEquation {x : Total 0 (k + n) l} (hx : x ∈ M) (hV : position x ∈ V) :
    ∃ F : Ambient 0 (k + n) l → Fin (k + 1) → ℝ,
      IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
      ∀ e, fderiv ℝ F x.toAmbient e = 0 ↔ e.2.2 ∈ simplexDirection l ∧
        ∃ a, e.2.1 = fderiv ℝ g.sheet (g.param (position x)) (a, e.2.2) := by
  obtain ⟨G, U, hG, hUo, hxU, hGU, hsurj, hker⟩ := g.exists_equation ((h.2 x hV).1 hx)
  let φ : ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let S : (Fin (l + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  let p : Ambient 0 (k + n) l →L[ℝ] (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _
  have hS : ∀ w, S w = ∑ i, w i := fun w => by simp [S]
  have hp : ∀ y : Total 0 (k + n) l, p y.toAmbient = position y := fun _ => rfl
  have hF : HasFDerivAt (fun e => φ (G (p e), S (p e).2 - 1))
      ((φ : _ →L[ℝ] _).comp (((fderiv ℝ G (position x)).comp p).prod
        (S.comp ((ContinuousLinearMap.snd ℝ _ _).comp p)))) x.toAmbient :=
    φ.hasFDerivAt.comp _ ((HasFDerivAt.comp x.toAmbient
      (hG.differentiable (by simp) (position x)).hasFDerivAt p.hasFDerivAt).prodMk
        ((S.comp ((ContinuousLinearMap.snd ℝ _ _).comp p)).hasFDerivAt.sub_const 1))
  refine ⟨fun e => φ (G (p e), S (p e).2 - 1), ⟨φ.contDiff.comp ((hG.comp p.contDiff).prodMk
    ((S.comp ((ContinuousLinearMap.snd ℝ _ _).comp p)).contDiff.sub contDiff_const)), fun w => ?_,
      p ⁻¹' (V ∩ U), (h.1.inter hUo).preimage p.continuous, ⟨hV, hxU⟩, ?_⟩, fun e => ?_⟩
  · obtain ⟨w, rfl⟩ := φ.surjective w
    obtain ⟨t, ht⟩ := hsurj (w.1 - fderiv ℝ G (position x) (0, Pi.single 0 w.2))
    refine ⟨(0, t, Pi.single 0 w.2), ?_⟩
    rw [hF.fderiv]
    change φ (fderiv ℝ G (position x) (t, Pi.single 0 w.2), S (Pi.single 0 w.2)) = φ w
    rw [show ((t, Pi.single 0 w.2) : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) =
      (t, 0) + (0, Pi.single 0 w.2) by simp, map_add, ht, hS]
    simp
  · ext e
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, map_eq_zero_iff φ φ.injective,
      Prod.mk_eq_zero, sub_eq_zero, hS]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyV, hyU⟩
      exact ⟨⟨((Set.ext_iff.1 hGU _).1 ⟨(h.2 y hyV).1 hy, hyU⟩).1, y.2.2.2⟩, hyV, hyU⟩
    · rintro ⟨⟨h1, h2⟩, heV, heU⟩
      refine ⟨⟨(e.1, e.2.1, ⟨e.2.2, h2⟩), ?_, rfl⟩, heV, heU⟩
      exact (h.2 (e.1, e.2.1, ⟨e.2.2, h2⟩) heV).2 ((Set.ext_iff.1 hGU (p e)).2 ⟨h1, heU⟩).1
  · rw [hF.fderiv]
    change φ (fderiv ℝ G (position x) (p e), S (p e).2) = 0 ↔ _
    rw [map_eq_zero_iff φ φ.injective, Prod.mk_eq_zero, hker, hS, mem_simplexDirection, and_comm]
    rfl

/-- **A graph submerses onto the simplex.** -/
theorem submersion {x : Total 0 (k + n) l} (hx : x ∈ M) (hV : position x ∈ V) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj 0 (k + n) l)
      (simplexDirection l) x.toAmbient := by
  obtain ⟨F, hF, hker⟩ := h.exists_ambientEquation hx hV
  refine ⟨mem_image_of_mem _ hx, k + 1, F, by rw [finrank_ambient]; omega, hF,
    fun e he => ((hker e).1 he).1, fun w hw =>
      ⟨(0, fderiv ℝ g.sheet (g.param (position x)) (0, w), w), (hker _).2 ⟨hw, 0, rfl⟩, rfl⟩⟩

/-- **A graph submerses onto the coordinates from a cut and the simplex** where the differential
of the sheet maps onto these coordinates. -/
theorem cut_submersive {x : Total 0 (k + n) l} (hx : x ∈ M) (hV : position x ∈ V) {i : Fin (k + n)}
    (hi : Function.Surjective fun a => fun j : {j // i ≤ j} =>
      g.tangentMap (g.param (position x)) a j.1) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj 0 (k + n) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨F, hF, hker⟩ := h.exists_ambientEquation hx hV
  refine ⟨mem_image_of_mem _ hx, k + 1, F, by rw [finrank_ambient]; omega, hF,
    fun e he => ⟨trivial, ((hker e).1 he).1⟩, ?_⟩
  rintro ⟨y, w⟩ ⟨-, hw⟩
  set C := fderiv ℝ g.sheet (g.param (position x))
  obtain ⟨a, ha⟩ := hi fun j => y j - C (0, w) j.1
  refine ⟨(0, C (a, w), w), (hker _).2 ⟨hw, a, rfl⟩, Prod.ext (funext fun j => ?_) rfl⟩
  change C (a, w) j.1 = _
  rw [show ((a, w) : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) = (a, 0) + (0, w) by simp, map_add]
  change g.tangentMap (g.param (position x)) a j.1 + C (0, w) j.1 = _
  rw [show g.tangentMap (g.param (position x)) a j.1 = y j - C (0, w) j.1 from congrFun ha j,
    sub_add_cancel]

/-- A member has a local equation at each point in the window, and its tangent plane there is
the image of the differential of the sheet. -/
theorem exists_fibreEquation (s : ExtSimplex l) {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hv : v ∈ fibre M s) (hV : ((fun i => v (Sum.inr i), s.1) : _ × _) ∈ V) :
    (∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquation (fibre M s) v F) ∧
      tangentSpace (fibre M s) v =
        ((euclidVectorL (k + n)).comp (g.tangentMap (g.param (fun i => v (Sum.inr i), s.1)))).range := by
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)),
      ((fun i => w (Sum.inr i), s.1) : _ × _) ∈ V →
        (w ∈ fibre M s ↔ ((fun i => w (Sum.inr i), s.1) : _ × _) ∈ g.carrier) := fun w hw =>
    h.2 (fun i => w (Sum.inl i), fun j => w (Sum.inr j), s) hw
  obtain ⟨G, U, hG, hUo, hxU, hGU, hsurj, hker⟩ := g.exists_equation ((hmem v hV).1 hv)
  let B : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] (Fin (k + n) → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inr i)
  let J : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun w => (B w, s.1)
  let e : (Fin k → ℝ) ≃L[ℝ] (Fin (0 + k) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hJ : ContDiff ℝ ∞ J := B.contDiff.prodMk contDiff_const
  have hd : ∀ w, fderiv ℝ (e ∘ G ∘ J) v w = e (fderiv ℝ G (B v, s.1) (B w, 0)) := by
    intro w
    rw [(e.hasFDerivAt.comp v ((hG.differentiable (by simp) (J v)).hasFDerivAt.comp v
      (B.hasFDerivAt.prodMk (hasFDerivAt_const s.1 v)))).fderiv]
    rfl
  have hF : IsLocalEquation (fibre M s) v (e ∘ G ∘ J) := by
    refine ⟨e.contDiff.comp (hG.comp hJ), fun w => ?_, J ⁻¹' (V ∩ U),
      (h.1.inter hUo).preimage hJ.continuous, ⟨hV, hxU⟩, ?_⟩
    · obtain ⟨t, ht⟩ := hsurj (e.symm w)
      refine ⟨euclidVectorL (k + n) t, ?_⟩
      rw [hd, show B (euclidVectorL (k + n) t) = t from rfl]
      exact (congrArg e ht).trans (e.apply_symm_apply w)
    · ext w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply,
        map_eq_zero_iff e e.injective]
      exact ⟨fun ⟨hw, hwV, hwU⟩ =>
          ⟨((Set.ext_iff.1 hGU _).1 ⟨(hmem w hwV).1 hw, hwU⟩).1, hwV, hwU⟩,
        fun ⟨h1, hwV, hwU⟩ =>
          ⟨(hmem w hwV).2 ((Set.ext_iff.1 hGU _).2 ⟨h1, hwU⟩).1, hwV, hwU⟩⟩
  refine ⟨⟨e ∘ G ∘ J, hF⟩, ?_⟩
  rw [tangentSpace_eq_ker hF hv]
  ext w
  rw [LinearMap.mem_ker]
  change fderiv ℝ (e ∘ G ∘ J) v w = 0 ↔ _
  rw [hd, map_eq_zero_iff e e.injective]
  refine (hker _).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change euclidVectorL (k + n) (g.tangentMap (g.param (B v, s.1)) a) = w
    rw [← euclidVectorL_eq w]
    exact congrArg (euclidVectorL (k + n)) ha.symm
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩

end Agrees

end TangleGeneral.Higher
