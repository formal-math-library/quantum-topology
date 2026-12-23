/-
Tests for the standard cobordism of an excision along tori.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Canon.TopologicalTheories.Excision.CylindricalEnd.Sanity
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.TopologicalTheories.Excision.SliceClasses
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.TopologicalTheories.Excision.TorusFields
import Canon.Lemmas.TopologicalTheories.Excision.TorusLinkAway
import Canon.Lemmas.TopologicalTheories.Excision.TorusNeck
import Canon.Lemmas.TopologicalTheories.Excision.TransportedMetric
import Canon.Lemmas.TopologicalTheories.Excision.TransportedStructure
import Canon.Lemmas.GaugeAnalysis.ExcisionWavyTorus
import Canon.Lemmas.GaugeAnalysis.ExcisionCoreBand
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample
import Canon.Lemmas.GaugeAnalysis.ExcisionDuals
import Canon.Lemmas.GaugeAnalysis.ExcisionGluing
import Canon.Lemmas.GaugeAnalysis.ExcisionProductTop
import Canon.Lemmas.GaugeAnalysis.ExcisionShearedField
import Canon.Lemmas.GaugeAnalysis.ExcisionSliceDuals
import Canon.Lemmas.GaugeAnalysis.ExcisionTorusDuals
import Canon.Lemmas.GaugeAnalysis.ProductField
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Exists
import Canon.Lemmas.GaugeAnalysis.TwistedTorusData
import Canon.Lemmas.FurtherProofs.Excision.ProductField

/-!
# Tests for the standard excision cobordism

The early end of the standard cobordism is `Y` and the late end is `Y'`, with the two sides of the
tori attached crosswise at the late end; the surface, the surface dual to `w₂` and the
hypersurfaces restrict at the early end to the link, to `ω` and to the push-offs of the tori.
-/

noncomputable section

namespace FarTopology.Excision.StandardCobordismSanity

open scoped Manifold ContDiff
open Set

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- The parametrisation of the two tori of a pair of collars is injective. -/
theorem injective_core {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) :
    Function.Injective fun p : Fin 2 × (Circle × Circle) => c p.1 (p.2, 0) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (e : c i (a, 0) = c j (b, 0))
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl (congrArg Prod.fst ((h.1 i).1.injective e))
  · exfalso
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact disjoint_left.1 h.2 ⟨_, rfl⟩ ⟨_, e.symm⟩
    · exact disjoint_left.1 h.2 ⟨_, rfl⟩ ⟨_, e⟩
    · exact hij rfl

/-- A point off the tori is no value of the parametrisation. -/
theorem not_exists_core {Y : Type} {c : Fin 2 → TorusLine → Y} {y : Y} (hy : y ∉ coreTori c) :
    ¬ ∃ p : Fin 2 × (Circle × Circle), c p.1 (p.2, 0) = y :=
  fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

variable (S : D.StandardCobordism)

/-- A point off the tori gives points of the first piece at all times. -/
theorem mem_piece {y : X.Y} (hy : y ∉ D.tori) (t : ℝ) :
    (t, y) ∈ (univ : Set ℝ) ×ˢ D.toriᶜ :=
  mk_mem_prod trivial hy

/-- Off the tori the early end is the first piece. -/
theorem left_of_notMem (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) : S.left (t, y) = S.body (t, y) :=
  Function.extend_apply' _ _ _ (not_exists_core hy)

/-- The tori of the early end lie over the imaginary rays, `T₁` over the upper one. -/
theorem left_core (t : ℝ) (θ : Circle × Circle) :
    S.left (t, D.collar 0 (θ, 0)) = S.neck (θ, Complex.I * (Real.sqrt |t| : ℂ)) ∧
      S.left (t, D.collar 1 (θ, 0)) = S.neck (θ, -Complex.I * (Real.sqrt |t| : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact ((injective_core D.isCollarPair).extend_apply _ _ ((0 : Fin 2), θ)).trans (by simp)
  · exact ((injective_core D.isCollarPair).extend_apply _ _ ((1 : Fin 2), θ)).trans (by simp)

/-- Off the new tori the late end is the first piece through the inverse identification. -/
theorem right_of_notMem (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) = S.body (t, D.uncut y) :=
  Function.extend_apply' _ _ _ (not_exists_core hy)

/-- The new tori lie over the real rays, `T'₂` over the positive one. -/
theorem right_core (t : ℝ) (θ : Circle × Circle) :
    S.right (t, D.collar' 0 (θ, 0)) = S.neck (θ, -(Real.sqrt |t| : ℂ)) ∧
      S.right (t, D.collar' 1 (θ, 0)) = S.neck (θ, (Real.sqrt |t| : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact ((injective_core D.isCollarPair').extend_apply _ _ ((0 : Fin 2), θ)).trans (by simp)
  · exact ((injective_core D.isCollarPair').extend_apply _ _ ((1 : Fin 2), θ)).trans (by simp)

/-- Beside a torus the early end is the neck at the square root of time plus `i` height in the
upper half plane for `T₁`, in the lower one for `T₂`. -/
theorem left_collar (θ : Circle × Circle) {t s : ℝ} (hs : s ≠ 0) (z : ℂ)
    (hre : (z ^ 2).re = t) (him : (z ^ 2).im = s) :
    S.left (t, D.collar (if 0 < z.im then 0 else 1) (θ, s)) = S.neck (θ, z) := by
  rw [left_of_notMem S t (D.isCollarPair.notMem_coreTori _ _ hs),
    S.neck_eq θ z (him ▸ hs), hre, him]

/-- Beside a new torus the late end is the neck at the square root in the right half plane for
`T'₂` and in the left one for `T'₁`: positive sides have changed their torus. -/
theorem right_collar (θ : Circle × Circle) {t s : ℝ} (hs : s ≠ 0) (z : ℂ)
    (hre : (z ^ 2).re = t) (him : (z ^ 2).im = s) :
    S.right (t, D.collar' (if 0 < z.re then 1 else 0) (θ, s)) = S.neck (θ, z) := by
  rw [right_of_notMem S t (y := D.collar' _ (θ, s))
      (D.isCollarPair'.notMem_coreTori _ _ hs), S.neck_eq θ z (him ▸ hs), hre, him]
  refine congrArg (fun y => S.body (t, y)) ?_
  have h2 : s = 2 * z.re * z.im := by rw [← him, sq, Complex.mul_im]; ring
  have hr : z.re ≠ 0 := fun h => hs (by rw [h2, h]; ring)
  have hi : z.im ≠ 0 := fun h => hs (by rw [h2, h]; ring)
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hk : ∀ k, D.uncut (D.collar' k (θ, s)) = D.collar k (θ, s) := fun k =>
      D.symm.cut_neg k θ s hneg
    rw [hk]
    rcases lt_or_gt_of_ne hr with a | a <;> rcases lt_or_gt_of_ne hi with b | b
    · exfalso; nlinarith [mul_pos_of_neg_of_neg a b]
    · simp [a.not_gt, b]
    · simp [a, b.not_gt]
    · exfalso; nlinarith [mul_pos a b]
  · have hk : ∀ k, D.uncut (D.collar' k (θ, s)) = D.collar k.rev (θ, s) := fun k =>
      D.symm.cut_pos k θ s hpos
    rw [hk]
    rcases lt_or_gt_of_ne hr with a | a <;> rcases lt_or_gt_of_ne hi with b | b
    · simp [a.not_gt, b.not_gt]
    · exfalso; nlinarith [mul_neg_of_neg_of_pos a b]
    · exfalso; nlinarith [mul_neg_of_pos_of_neg a b]
    · simp [a, b]

/-- The neck over a ray of the tori is off the first piece. -/
theorem left_core_notMem (t : ℝ) (k : Fin 2) (θ : Circle × Circle) :
    S.left (t, D.collar k (θ, 0)) ∉ S.body '' (univ ×ˢ D.toriᶜ) := by
  have h0 : ∀ c : ℂ, c = Complex.I ∨ c = -Complex.I →
      ((c * (Real.sqrt |t| : ℂ)) ^ 2).im = 0 := by
    rintro c (rfl | rfl) <;> simp [sq, Complex.mul_im, Complex.mul_re]
  fin_cases k
  · exact (left_core S t θ).1 ▸ S.neck_notMem θ _ (h0 _ (Or.inl rfl))
  · exact (left_core S t θ).2 ▸ S.neck_notMem θ _ (h0 _ (Or.inr rfl))

/-- The early end is embedded. -/
theorem injOn_left : InjOn S.left (Iio (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩ ⟨t', y'⟩ ⟨ht', -⟩ e
  by_cases hy : y ∈ D.tori <;> by_cases hy' : y' ∈ D.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k', θ', rfl⟩ := mem_iUnion.1 hy'
    have key : k = k' ∧ θ = θ' ∧ |t| = |t'| := by
      have hp : 0 < Real.sqrt |t| := Real.sqrt_pos.2 (abs_pos.2 (ne_of_lt ht))
      have hp' : 0 < Real.sqrt |t'| := Real.sqrt_pos.2 (abs_pos.2 (ne_of_lt ht'))
      fin_cases k <;> fin_cases k' <;>
        simp only [Fin.zero_eta, Fin.mk_one, left_core S] at e <;>
        have h := congrArg Prod.fst (S.injective_neck e) <;>
        have hz := congrArg (fun q : (Circle × Circle) × ℂ => q.2.im) (S.injective_neck e) <;>
        simp at hz h <;> first
          | exact ⟨rfl, h, hz⟩
          | linarith
    obtain ⟨rfl, rfl, hr⟩ := key
    rw [abs_of_neg ht, abs_of_neg ht', neg_inj] at hr
    rw [hr]
  · exfalso
    obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    exact left_core_notMem S t k θ (e ▸ ⟨(t', y'), (mem_piece hy' _), (left_of_notMem S t' hy').symm⟩)
  · exfalso
    obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy'
    exact left_core_notMem S t' k θ (e ▸ ⟨(t, y), (mem_piece hy _), (left_of_notMem S t hy).symm⟩)
  · rw [left_of_notMem S t hy, left_of_notMem S t' hy'] at e
    exact S.injOn_body (mem_piece hy _) (mem_piece hy' _) e

/-- The surface meets the early end in the link. -/
theorem left_mem_surface_iff (t : ℝ) (y : X.Y) : S.left (t, y) ∈ S.surface ↔ y ∈ X.link := by
  constructor
  · rintro ⟨⟨t', y'⟩, ⟨-, hy'⟩, e⟩
    have hy'' : y' ∉ D.tori := D.isCollarPair.notMem_coreTori_of_mem_link hy'
    by_cases hy : y ∈ D.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      exact absurd ⟨(t', y'), (mem_piece hy'' _), e⟩ (left_core_notMem S t k θ)
    · rw [left_of_notMem S t hy] at e
      obtain rfl : y' = y :=
        congrArg Prod.snd (S.injOn_body (mem_piece hy'' _) (mem_piece hy _) e)
      exact hy'
  · intro hy
    exact ⟨(t, y), mk_mem_prod trivial hy,
      (left_of_notMem S t (D.isCollarPair.notMem_coreTori_of_mem_link hy)).symm⟩

/-- The surface dual to `w₂` meets the early end in `ω`. -/
theorem left_mem_curve_iff (t : ℝ) (y : X.Y) : S.left (t, y) ∈ S.curve ↔ y ∈ X.curve := by
  have hfeet : ∀ k θ, D.collar k (θ, 0) ∈ X.curve ↔ θ ∈ D.feet := fun k θ => by
    have := Set.ext_iff.1 (D.isCollarPair.1 k).2.2.2.2 (θ, 0)
    simpa using this
  by_cases hy : y ∈ D.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    rw [hfeet]
    constructor
    · rintro (⟨p, ⟨-, hp⟩, e⟩ | ⟨⟨φ, z⟩, ⟨hφ, -⟩, e⟩)
      · exact absurd ⟨p, (mem_piece hp.2 _), e⟩ (left_core_notMem S t k θ)
      · fin_cases k
        · obtain rfl : φ = θ := congrArg Prod.fst (S.injective_neck (e.trans (left_core S t θ).1))
          exact hφ
        · obtain rfl : φ = θ := congrArg Prod.fst (S.injective_neck (e.trans (left_core S t θ).2))
          exact hφ
    · intro h
      fin_cases k
      · exact Or.inr ⟨_, ⟨h, trivial⟩, (left_core S t θ).1.symm⟩
      · exact Or.inr ⟨_, ⟨h, trivial⟩, (left_core S t θ).2.symm⟩
  · rw [left_of_notMem S t hy]
    constructor
    · rintro (⟨p, ⟨-, hp⟩, e⟩ | ⟨⟨φ, z⟩, ⟨hφ, -⟩, e⟩)
      · have h : p.2 = y :=
          congrArg Prod.snd (S.injOn_body (mem_piece hp.2 p.1) (mem_piece hy t) e)
        exact h ▸ hp.1
      · have hz : (z ^ 2).im ≠ 0 := fun h => S.neck_notMem φ z h (e ▸ ⟨(t, y), (mem_piece hy _), rfl⟩)
        rw [S.neck_eq φ z hz] at e
        have h : _ = y := congrArg Prod.snd (S.injOn_body
          (mem_piece (D.isCollarPair.notMem_coreTori _ φ hz) _) (mem_piece hy t) e)
        rw [← h]
        exact (Set.ext_iff.1 (D.isCollarPair.1 _).2.2.2.2 _).2 ⟨hφ, trivial⟩
    · exact fun h => Or.inl ⟨(t, y), ⟨trivial, h, hy⟩, rfl⟩

/-- The surface meets the late end in the new link. -/
theorem right_mem_surface_iff (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) ∈ S.surface ↔ y ∈ X'.link := by
  rw [right_of_notMem S t hy, ← left_of_notMem S t (D.mapsTo_uncut hy), left_mem_surface_iff]
  exact ⟨fun h => D.cut_uncut y hy ▸ D.image_link ▸ mem_image_of_mem D.cut h,
    fun h => D.symm.image_link ▸ mem_image_of_mem D.uncut h⟩

/-- The surface dual to `w₂` meets the late end off the new tori in `ω'`. -/
theorem right_mem_curve_iff (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) ∈ S.curve ↔ y ∈ X'.curve := by
  rw [right_of_notMem S t hy, ← left_of_notMem S t (D.mapsTo_uncut hy), left_mem_curve_iff]
  exact D.symm.cut_mem_curve_iff y hy

/-- On the new tori the surface dual to `w₂` meets the late end in `ω'` as well. -/
theorem right_core_mem_curve_iff (t : ℝ) (k : Fin 2) (θ : Circle × Circle) :
    S.right (t, D.collar' k (θ, 0)) ∈ S.curve ↔ D.collar' k (θ, 0) ∈ X'.curve := by
  have hfeet : D.collar' k (θ, 0) ∈ X'.curve ↔ θ ∈ D.feet := by
    have := Set.ext_iff.1 (D.isCollarPair'.1 k).2.2.2.2 (θ, 0)
    simpa using this
  have hz : ∀ r : ℝ, (((r : ℂ)) ^ 2).im = 0 := fun r => by simp [sq]
  have he : ∃ r : ℝ, S.right (t, D.collar' k (θ, 0)) = S.neck (θ, (r : ℂ)) := by
    fin_cases k
    · exact ⟨-Real.sqrt |t|, (right_core S t θ).1.trans (by simp)⟩
    · exact ⟨Real.sqrt |t|, (right_core S t θ).2⟩
  obtain ⟨r, hr⟩ := he
  rw [hfeet, hr]
  constructor
  · rintro (⟨p, ⟨-, hp⟩, e⟩ | ⟨⟨φ, z⟩, ⟨hφ, -⟩, e⟩)
    · exact absurd ⟨p, mem_piece hp.2 _, e⟩ (S.neck_notMem θ _ (hz r))
    · obtain rfl : φ = θ := congrArg Prod.fst (S.injective_neck e)
      exact hφ
  · exact fun h => Or.inr ⟨_, ⟨h, trivial⟩, rfl⟩

/-- A class restricts along the identity to itself and to nothing else. -/
theorem isRestriction_id_iff {Y : Type} [TopologicalSpace Y] (s s' : signClasses Y) :
    CobordismData.IsRestriction id s s' ↔ s = s' := by
  refine ⟨fun h => Subtype.ext (funext fun x => funext fun γ => h x γ γ fun _ => rfl), ?_⟩
  rintro rfl x γ δ h
  exact congrArg (s.1 x) (Path.ext (funext h))

/-- Early and late times do not meet. -/
theorem left_ne_right {t t' : ℝ} (ht : t < 0) (ht' : 0 < t') (y : X.Y) {y' : X'.Y}
    (hy' : y' ∉ D.symm.tori) : S.left (t, y) ≠ S.right (t', y') := by
  rw [right_of_notMem S t' hy']
  intro e
  by_cases hy : y ∈ D.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    exact left_core_notMem S t k θ (e ▸ ⟨_, mem_piece (D.mapsTo_uncut hy') t', rfl⟩)
  · rw [left_of_notMem S t hy] at e
    have := congrArg Prod.fst
      (S.injOn_body (mem_piece hy t) (mem_piece (D.mapsTo_uncut hy') t') e)
    linarith [(this : t = t')]

/-- Cutting and gluing the field back gives the first field: the relation is symmetric. -/
theorem isTransported_symm {a a'} (h : D.IsTransported a a') :
    D.symm.IsTransported a' a := by
  intro i x' hx' j x hx hT hK e
  have hy : a.atlas.chart j x ∉ D.tori := e ▸ D.mapsTo_uncut hT
  have hK' : a.atlas.chart j x ∉ X.link := fun hK' => hK (by
    have h' : D.cut (a.atlas.chart j x) ∈ D.cut '' X.link := mem_image_of_mem D.cut hK'
    have he : D.cut (a.atlas.chart j x) = a'.atlas.chart i x' := by
      rw [e]; exact D.cut_uncut _ hT
    exact he ▸ D.image_link.le h')
  have hcut : a'.atlas.chart i x' = D.cut (a.atlas.chart j x) := e ▸ (D.cut_uncut _ hT).symm
  obtain ⟨c, hc, key⟩ := h j x hx i x' hx' hy hK' hcut
  have hopen : ∀ {X : TwistedLink} {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y},
      IsCollarPair X F c → IsOpen (coreTori c)ᶜ := fun hc =>
    ((isCompact_iUnion fun k => isCompact_range
      ((hc.1 k).1.continuous.comp (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl
  have d₁ : MDifferentiableAt (𝓡 3) (𝓡 3) D.cut (a.atlas.chart j x) :=
    (D.contMDiffOn_cut.contMDiffAt ((hopen D.isCollarPair).mem_nhds hy)).mdifferentiableAt
      (by simp)
  have d₂ : MDifferentiableAt (𝓡 3) (𝓡 3) D.uncut (D.cut (a.atlas.chart j x)) :=
    (D.contMDiffOn_uncut.contMDiffAt
      ((hopen D.isCollarPair').mem_nhds (D.mapsTo_cut hy))).mdifferentiableAt (by simp)
  have hid : mfderiv (𝓡 3) (𝓡 3) (D.uncut ∘ D.cut) (a.atlas.chart j x) =
      ContinuousLinearMap.id ℝ _ := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := D.uncut ∘ D.cut) (f := id)
      (Filter.eventuallyEq_of_mem ((hopen D.isCollarPair).mem_nhds hy) fun y hy => D.uncut_cut y hy)]
    exact mfderiv_id
  have hd := DFunLike.congr_fun (hid.symm.trans (mfderiv_comp _ d₂ d₁))
    (mfderiv 𝓘(ℝ, InstantonWeb.Coord 3) (𝓡 3) (a.atlas.chart j) x (a.field.toFun j x))
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  show mfderiv (𝓡 3) (𝓡 3) D.uncut (a'.atlas.chart i x') _ = _
  refine Eq.trans ?_ (congrArg (c⁻¹ • ·) hd.symm)
  rw [show a'.atlas.chart i x' = D.cut (a.atlas.chart j x) from hcut]
  refine Eq.trans ?_ (map_smul (mfderiv (𝓡 3) (𝓡 3) D.uncut (D.cut (a.atlas.chart j x))) c⁻¹ _)
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) D.uncut (D.cut (a.atlas.chart j x)))
    ((inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) key.symm))

/-- The hypersurfaces meet the early end in the push-offs of the tori at the heights `-1` and `1`,
and avoid the tori. -/
theorem left_mem_slices_iff (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
    S.left (t, y) ∈ S.slices ↔ ∃ k θ, y = D.collar k (θ, -1) ∨ y = D.collar k (θ, 1) := by
  have off : ∀ k θ (s : ℝ), s ∈ ({-1, 1} : Set ℝ) → D.collar k (θ, s) ∉ D.tori := fun k θ s hs =>
    D.isCollarPair.notMem_coreTori k θ (by rcases hs with rfl | rfl <;> norm_num)
  rw [left_of_notMem S t hy]
  constructor
  · intro h
    obtain ⟨k, p, ⟨-, q, ⟨-, hs⟩, hq⟩, e⟩ := mem_iUnion.1 h
    have this : p.2 = y := congrArg Prod.snd (S.injOn_body (x₁ := p)
      (mk_mem_prod trivial (hq ▸ off k q.1 q.2 hs : p.2 ∉ D.tori)) (mem_piece hy t) e)
    refine ⟨k, q.1, ?_⟩
    rcases hs with hs | hs
    · left; rw [← this, ← hq, ← hs]
    · right; rw [← this, ← hq, ← (hs : q.2 = 1)]
  · rintro ⟨k, θ, rfl | rfl⟩
    · exact mem_iUnion.2 ⟨k, (t, _), mk_mem_prod trivial
        (mem_image_of_mem (D.collar k) (mk_mem_prod trivial (by simp : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ)))),
        rfl⟩
    · exact mem_iUnion.2 ⟨k, (t, _), mk_mem_prod trivial
        (mem_image_of_mem (D.collar k) (mk_mem_prod trivial (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)))),
        rfl⟩

/-- The hypersurfaces meet the late end in the push-offs of the new tori at the same heights. -/
theorem right_mem_slices_iff (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) ∈ S.slices ↔
      ∃ k θ, y = D.collar' k (θ, -1) ∨ y = D.collar' k (θ, 1) := by
  rw [right_of_notMem S t hy, ← left_of_notMem S t (D.mapsTo_uncut hy),
    left_mem_slices_iff S t (D.mapsTo_uncut hy)]
  have hc : y = D.cut (D.uncut y) := (D.cut_uncut y hy).symm
  constructor
  · rintro ⟨k, θ, h | h⟩ <;> rw [hc, h]
    · exact ⟨k, θ, Or.inl (D.cut_neg k θ (-1) (by norm_num))⟩
    · exact ⟨k.rev, θ, Or.inr (D.cut_pos k θ 1 one_pos)⟩
  · rintro ⟨k, θ, rfl | rfl⟩
    · exact ⟨k, θ, Or.inl (D.symm.cut_neg k θ (-1) (by norm_num))⟩
    · exact ⟨k.rev, θ, Or.inr (D.symm.cut_pos k θ 1 one_pos)⟩

/-! ### Adapted fields -/

section Adapted

open InstantonWeb

open scoped Matrix in
/-- An orthogonal structure with the value `(0, ξ)` at the direction of time takes the inner product
with `ξ` to the time component, and back. -/
theorem mulVec_of_field {G : Matrix (Fin 3) (Fin 3) ℝ} {J : Matrix (Fin 4) (Fin 4) ℝ}
    (h2 : J * J = -1) (ho : Jᵀ * productGram G * J = productGram G) {ξ : Fin 3 → ℝ}
    (h0 : J 0 0 = 0) (h1 : ∀ k : Fin 3, J k.succ 0 = ξ k) (u : Fin 4 → ℝ) :
    (J *ᵥ u) 0 = -∑ μ, (∑ ν, G μ ν * ξ ν) * u μ.succ ∧
      ∑ μ, (∑ ν, G μ ν * ξ ν) * (J *ᵥ u) μ.succ = u 0 := by
  have key : ∀ u w, (J *ᵥ u) ⬝ᵥ (productGram G *ᵥ (J *ᵥ w)) = u ⬝ᵥ (productGram G *ᵥ w) := by
    intro u w
    conv_rhs => rw [← ho, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have e0 : J *ᵥ Pi.single 0 1 = Fin.cons 0 ξ := by
    ext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [h0, h1]
  have e1 : ∀ v : Fin 4 → ℝ, v ⬝ᵥ (productGram G *ᵥ Pi.single 0 1) = v 0 := fun v => by
    simp [dotProduct, Fin.sum_univ_succ, productGram]
  have e2 : ∀ v : Fin 4 → ℝ, v ⬝ᵥ (productGram G *ᵥ Fin.cons 0 ξ) =
      ∑ μ, (∑ ν, G μ ν * ξ ν) * v μ.succ := fun v => by
    have hP : productGram G *ᵥ Fin.cons 0 ξ = Fin.cons 0 (G *ᵥ ξ) := by
      ext k
      refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), productGram]
    rw [hP, dotProduct, Fin.sum_univ_succ]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · have h3 := key u (J *ᵥ Pi.single 0 1)
    rw [Matrix.mulVec_mulVec _ J J, h2, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg,
      dotProduct_neg, e0, e2, e1] at h3
    linarith
  · rw [← e2, ← e0, key, e1]

/-- Every tangent vector at a point of a collar comes from the torus times the line. -/
theorem exists_mfderiv_collar {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (h : IsCollarPair X F c) (k : Fin 2) (p : TorusLine) (y : TangentSpace (𝓡 3) (c k p)) :
    ∃ u, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) p u = y := by
  obtain ⟨q, -, rfl⟩ := GaugeAnalysis.ExcisionDataExample.exists_torusCoord p
  have h1 := (h.1 k).2.2.1 q
  rw [Manifold.frameSign] at h1
  split_ifs at h1 with hb
  · obtain ⟨b, hb, -⟩ := hb
    refine ⟨mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q
      (∑ i, b.repr y i • EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)), ?_⟩
    refine (DFunLike.congr_fun (mfderiv_comp q (((h.1 k).2.1 _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_torusCoord q).contMDiffAt.mdifferentiableAt (by simp))) _).symm.trans ?_
    refine Eq.trans ?_ (b.sum_repr y)
    rw [hb]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  · norm_num at h1

/-- The vectors of a chart along the torus of a collar at the parameter `θ`. -/
def torusVectors (D : TorusExcision X X') (A : BifoldAtlas 3 (𝓡 3) X.Y X.link) (i : A.Index)
    (x : Coord 3) (k : Fin 2) (θ : Circle × Circle) : Set (Coord 3) :=
  {v | ∃ w, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v =
    mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, 0) (w, (0 : ℝ))}

/-- The field of data has length one. -/
theorem flat_field (a : TwistedFloerData X (dualClasses D.tori)) {i : a.atlas.Index} {x : Coord 3}
    (hx : x ∈ a.atlas.domain i) :
    ∑ μ, a.field.flat i x μ * a.field.toFun i x μ = 1 := by
  rw [← a.field.unit i x hx]
  simp only [OrbifoldField.flat, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- **What it means to be adapted**: the almost complex structure of the data carries the directions
of `{t} × T` to directions of `{t} × T`, so that the tori are complex curves, and its value at the
direction of time points up the collars, which gives the tori their orientation. -/
theorem isAdapted_iff (a : TwistedFloerData X (dualClasses D.tori)) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {g : BifoldMetric A} {f : ℝ × X.Y → W} {T : Set ℝ} (e : CylindricalEnd g a.metric f T)
    {J : ComplexField g} (hJ : e.HasField J a.field) {t : ℝ} (ht : t ∈ T) :
    D.IsAdapted a ↔ ∀ i, ∀ x ∈ a.atlas.domain i, ∀ k θ, a.atlas.chart i x = D.collar k (θ, 0) →
      (∀ v ∈ torusVectors D a.atlas i x k θ, ∃ v' ∈ torusVectors D a.atlas i x k θ,
        (J.toFun (e.index i) (timeCons t x)).mulVec (timeCons 0 v) = timeCons 0 v') ∧
      ∀ (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (s : ℝ),
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x (a.field.toFun i x) =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, 0) (w, s) →
        0 < s := by
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun k θ =>
    forall_congr' fun hθ => ?_
  have hd : timeCons t x ∈ A.domain (e.index i) := by
    rw [e.domain_index]
    exact ⟨ht, hx⟩
  have ho := J.orthogonal _ _ hd
  rw [e.gram_index i t ht x hx] at ho
  have hv := fun v : Coord 3 => mulVec_of_field (J.square _ _ hd) ho (hJ i t ht x hx).1
    (hJ i t ht x hx).2 (timeCons 0 v)
  have hξ := flat_field a hx
  constructor
  · intro h
    refine ⟨fun v ⟨w, hw⟩ => ?_, fun w s hs => ?_⟩
    · have h0 : ∑ μ, a.field.flat i x μ * v μ = 0 := by simpa using h v w 0 hw
      refine ⟨WithLp.toLp 2 fun μ =>
        (J.toFun (e.index i) (timeCons t x)).mulVec (timeCons 0 v) μ.succ, ?_, ?_⟩
      · obtain ⟨⟨w', s⟩, hw'⟩ := exists_mfderiv_collar D.isCollarPair k (θ, 0)
          (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x (WithLp.toLp 2 fun μ =>
            (J.toFun (e.index i) (timeCons t x)).mulVec (timeCons 0 v) μ.succ))
        have h1 := h _ w' s hw'.symm
        rw [show ∑ μ, a.field.flat i x μ * (WithLp.toLp 2 fun μ : Fin 3 =>
          (J.toFun (e.index i) (timeCons t x)).mulVec (timeCons 0 v) μ.succ : Coord 3) μ = 0 from
          (hv v).2, sign_zero, eq_comm, sign_eq_zero_iff] at h1
        exact ⟨w', h1 ▸ hw'.symm⟩
      · ext μ
        refine Fin.cases ?_ (fun μ => rfl) μ
        exact (hv v).1.trans (neg_eq_zero.2 h0)
    · have h1 := h _ w s hs
      rw [hξ, sign_one] at h1
      exact sign_eq_one_iff.1 h1.symm
  · rintro ⟨hc, hup⟩ v w s hs
    obtain ⟨⟨w₀, s₀⟩, h0⟩ := exists_mfderiv_collar D.isCollarPair k (θ, 0)
      (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (a.atlas.chart i) x (a.field.toFun i x))
    have hs₀ := hup w₀ s₀ h0.symm
    have hm : v - (s / s₀) • a.field.toFun i x ∈ torusVectors D a.atlas i x k θ := by
      refine ⟨w - (s / s₀) • w₀, ?_⟩
      have h4 : ((w - (s / s₀) • w₀, (0 : ℝ)) :
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
          (w, s) - (s / s₀) • (w₀, s₀) := by
        refine Prod.ext rfl ?_
        simp [hs₀.ne']
      refine ((map_sub _ _ _).trans ?_).trans (congrArg _ h4.symm)
      refine (congrArg₂ (fun b c : Coord 3 => b - c) hs
        ((map_smul _ _ _).trans (congrArg (fun b : Coord 3 => (s / s₀) • b) h0.symm))).trans ?_
      exact (((map_sub _ _ _).trans (congrArg₂ (· - ·) rfl (map_smul _ _ _))).symm)
    obtain ⟨v', -, hv'⟩ := hc _ hm
    have h1 := (hv (v - (s / s₀) • a.field.toFun i x)).1
    rw [hv'] at h1
    have h2 : ∑ μ, a.field.flat i x μ * (v - (s / s₀) • a.field.toFun i x : Coord 3) μ = 0 :=
      neg_eq_zero.1 h1.symm
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm _ (s / s₀), ← Finset.mul_sum, hξ, mul_one, sub_eq_zero] at h2
    rw [h2, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hs₀), mul_one]

end Adapted

variable {a : TwistedFloerData X (dualClasses D.tori)} {a' : TwistedFloerData X' (dualClasses D.symm.tori)}

/-- The surface dual to `w₂` is no free choice: there are no data on the standard cobordism with
the empty one in its place, as `ω` crosses the tori. -/
theorem isEmpty_cobordismData_without_curve :
    IsEmpty (CobordismData a a' S.left S.right S.surface (∅ : Set S.W) (dualClasses S.slices)) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨θ, hθ⟩ := Finset.card_pos.1 D.odd_feet.pos
  exact (E.meetsInCurves.1 (-2) (by norm_num) (D.collar 0 (θ, 0))).2
    ((Set.ext_iff.1 (D.isCollarPair.1 0).2.2.2.2 (θ, 0)).2 ⟨hθ, trivial⟩)

/-- **Uniqueness**: over one metric a standard cobordism has at most one product field for `a`. -/
theorem toFun_eq_of_isProductField {A : InstantonWeb.BifoldAtlas 4 (𝓡 4) S.W S.surface}
    {g : InstantonWeb.BifoldMetric A} {J J' : ComplexField g} (h : S.IsProductField J a)
    (h' : S.IsProductField J' a) {i : A.Index} {z : InstantonWeb.Coord 4} (hz : z ∈ A.domain i) :
    J.toFun i z = J'.toFun i z :=
  h.toFun_eq h' hz

/-- Fields transported from one field have the same direction off the new tori and the new link: they
differ by the lengths in their metrics. -/
theorem eq_smul_of_isTransported {a₁ a₂} (h₁ : D.IsTransported a a₁)
    (h₂ : D.IsTransported a a₂) {i : a₁.atlas.Index} {x : InstantonWeb.Coord 3} (hx : x ∈ a₁.atlas.domain i)
    {j : a₂.atlas.Index} {x' : InstantonWeb.Coord 3} (hx' : x' ∈ a₂.atlas.domain j)
    (e : a₁.atlas.chart i x = a₂.atlas.chart j x') (hT : a₁.atlas.chart i x ∉ D.symm.tori)
    (hK : a₁.atlas.chart i x ∉ X'.link) :
    ∃ c > (0 : ℝ),
      mfderiv 𝓘(ℝ, InstantonWeb.Coord 3) (𝓡 3) (a₁.atlas.chart i) x (a₁.field.toFun i x) =
        c • mfderiv 𝓘(ℝ, InstantonWeb.Coord 3) (𝓡 3) (a₂.atlas.chart j) x'
          (a₂.field.toFun j x') := by
  obtain ⟨k, y, hy, ey⟩ := a.atlas.exists_chart (D.uncut (a₁.atlas.chart i x))
  have hy' : a.atlas.chart k y ∉ D.tori := by rw [ey]; exact D.mapsTo_uncut hT
  have hcut : D.cut (a.atlas.chart k y) = a₁.atlas.chart i x := by
    rw [ey]; exact D.cut_uncut _ hT
  have hK' : a.atlas.chart k y ∉ X.link := fun h =>
    hK (hcut ▸ D.image_link.le (mem_image_of_mem D.cut h))
  obtain ⟨c₁, hc₁, e₁⟩ := h₁ k y hy i x hx hy' hK' hcut.symm
  obtain ⟨c₂, hc₂, e₂⟩ := h₂ k y hy j x' hx' hy' hK' (e.symm.trans hcut.symm)
  refine ⟨c₁⁻¹ * c₂, mul_pos (inv_pos.2 hc₁) hc₂, ?_⟩
  exact (inv_smul_smul₀ hc₁.ne' _).symm.trans ((congrArg (c₁⁻¹ • ·) (e₁.symm.trans e₂)).trans
    (smul_smul _ _ _))

/-- **The metrics are free**: over charts in which one field is transported from that of `a`, every
metric has exactly one transported field. -/
theorem exists_field_of_isTransported (h : D.IsTransported a a')
    (g : InstantonWeb.BifoldMetric a'.atlas) :
    ∃ ξ : OrbifoldField g, TorusExcision.IsTransported.IsCarriedField D.cut D.tori a.field ξ ∧
      ∀ η : OrbifoldField g, TorusExcision.IsTransported.IsCarriedField D.cut D.tori a.field η →
        ∀ i, ∀ x ∈ a'.atlas.domain i, η.toFun i x = ξ.toFun i x :=
  h.exists_field g

/-- **Cutting and gluing an almost complex structure**: if `J'` is obtained from an invariant almost
complex structure `J` of the cylinder by cutting and gluing, then data with the unit fields of `J` and
`J'` are transported, whatever their metrics are. -/
theorem isTransported_of_isCutAndGlued
    {J : a.atlas.Index → InstantonWeb.Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : IsInvariantComplexStructure a.atlas J)
    {J' : a'.atlas.Index → InstantonWeb.Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ' : IsInvariantComplexStructure a'.atlas J') (h : D.IsCutAndGlued a a' J J')
    (ha : a.field = hJ.field a.metric) (ha' : a'.field = hJ'.field a'.metric) :
    D.IsTransported a a' :=
  D.isTransported_of_isCutAndGlued hJ hJ' h ha ha'

/-- If the identification of the complements is an isometry off the link, data are transported exactly
when their orthogonal almost complex structures are obtained from each other by cutting and gluing. -/
theorem isTransported_iff_isCutAndGlued
    {J : a.atlas.Index → InstantonWeb.Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : a.IsComplexStructure J)
    {J' : a'.atlas.Index → InstantonWeb.Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ' : a'.IsComplexStructure J')
    (hg : ∀ i x j x' v v', D.Carries a a' i x j x' v v' →
      v ⬝ᵥ (a.metric.gram i x).mulVec v = v' ⬝ᵥ (a'.metric.gram j x').mulVec v') :
    D.IsTransported a a' ↔ D.IsCutAndGlued a a' J J' :=
  D.isTransported_iff_complexStructure hJ hJ' hg

/-- The two clauses of a product field together fix the direction of the field of the early end: on
the collars next to the tori it is that of the height, so the two tori are met in the same sense. -/
theorem field_eq_height_of_isProductField {A : InstantonWeb.BifoldAtlas 4 (𝓡 4) S.W S.surface}
    {g : InstantonWeb.BifoldMetric A} {J : ComplexField g} (h : S.IsProductField J a) :
    ∃ ε > (0 : ℝ), ∀ j, ∀ x ∈ a.atlas.domain j, ∀ k θ, ∀ s : ℝ, s ≠ 0 → |s| < ε →
      a.atlas.chart j x = D.collar k (θ, s) → ∃ c > (0 : ℝ),
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s) ((0, 0), (1 : ℝ)) =
          c • mfderiv 𝓘(ℝ, InstantonWeb.Coord 3) (𝓡 3) (a.atlas.chart j) x
            (a.field.toFun j x) := by
  obtain ⟨ε, hε, t, κ, hκ, hcore⟩ := h.2
  refine ⟨ε, hε, fun j x hx k θ s hs hsε e => ?_⟩
  have hy : D.collar k (θ, s) ∉ D.tori := D.isCollarPair.notMem_coreTori k θ hs
  have hK : D.collar k (θ, s) ∉ X.link :=
    disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨_, rfl⟩
  obtain ⟨z, hz, hk⟩ : ∃ z : ℂ, z ^ 2 = Complex.I * s ∧ (0 < z.im ↔ k = 0) := by
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = Complex.I * (s : ℂ) :=
      ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have hw0 : w.im ≠ 0 := fun h0 => by
      have := congrArg Complex.im hw
      simp [sq, Complex.mul_im, h0] at this
      exact hs this.symm
    rcases lt_or_gt_of_ne hw0 with hlt | hgt <;> fin_cases k
    · exact ⟨-w, by rw [neg_sq, hw], by simp [hlt]⟩
    · exact ⟨w, hw, by simp [hlt.le]⟩
    · exact ⟨w, hw, by simp [hgt]⟩
    · exact ⟨-w, by rw [neg_sq, hw], by simp [hgt.le]⟩
  have hre : (z ^ 2).re = 0 := by simp [hz]
  have him : (z ^ 2).im = s := by simp [hz]
  have hz0 : z.im ≠ 0 := fun h0 => by simp [sq, Complex.mul_im, h0] at him; exact hs him.symm
  have hmem := mem_piece (D := D) hy 0
  obtain ⟨i, v₀, hv₀, ev₀⟩ := A.exists_chart (S.body (0, D.collar k (θ, s)))
  have hfree : InstantonWeb.IsFree (A.axes i) v₀ := by
    by_contra hn
    obtain ⟨p, ⟨-, hp⟩, ep⟩ := ev₀ ▸ (A.chart_mem_iff i v₀ hv₀).2 hn
    refine hK ?_
    have := congrArg Prod.snd (S.injOn_body
      (mem_piece (D.isCollarPair.notMem_coreTori_of_mem_link hp) p.1) hmem ep)
    exact (show p.2 = D.collar k (θ, s) from this) ▸ hp
  let Φ : (Circle × Circle) × ℂ → ℝ × X.Y := fun q =>
    ((q.2 ^ 2).re, D.collar k (q.1, (q.2 ^ 2).im))
  have hΦ : Φ (θ, z) = (0, D.collar k (θ, s)) := by simp [Φ, hre, him]
  have hloc : S.neck =ᶠ[nhds (θ, z)] S.body ∘ Φ := by
    have h1 : ∀ᶠ q : (Circle × Circle) × ℂ in nhds (θ, z),
        (q.2 ^ 2).im ≠ 0 ∧ (0 < q.2.im ↔ k = 0) := by
      refine ((ContinuousAt.eventually_ne (by fun_prop) (by simpa [him] using hs)).and ?_)
      have hc : ContinuousAt (fun q : (Circle × Circle) × ℂ => q.2.im) (θ, z) := by fun_prop
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with q hq
        exact ⟨fun h' => absurd h' (not_lt.2 hq.le), fun h' => absurd (hk.2 h') (not_lt.2 hlt.le)⟩
      · filter_upwards [hc.eventually (Ioi_mem_nhds hgt)] with q hq
        exact ⟨fun _ => hk.1 hgt, fun _ => hq⟩
    filter_upwards [h1] with q hq
    rw [show q = (q.1, q.2) from rfl, S.neck_eq _ _ hq.1, Function.comp_apply]
    refine congrArg (fun m => S.body ((q.2 ^ 2).re, D.collar m (q.1, (q.2 ^ 2).im))) ?_
    by_cases hpos : 0 < q.2.im
    · rw [if_pos hpos, hq.2.1 hpos]
    · rw [if_neg hpos]
      exact (Fin.eq_one_of_ne_zero k fun h' => hpos (hq.2.2 h')).symm
  have ez : A.chart i v₀ = S.neck (θ, z) := by rw [ev₀, hloc.eq_of_nhds, Function.comp_apply, hΦ]
  have hsq : HasFDerivAt (fun u : ℂ => u ^ 2) ((2 * z) • (1 : ℂ →L[ℝ] ℂ)) z := by
    simpa using (hasDerivAt_pow 2 z).complexToReal_fderiv
  have hψ := (hasMFDerivAt_fst (x := (θ, z)) (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓘(ℝ, ℂ))).prodMk
    ((Complex.imCLM.hasFDerivAt.comp z hsq).hasMFDerivAt.comp (θ, z) (hasMFDerivAt_snd (θ, z)))
  have hd2 := (((D.isCollarPair.1 k).2.1 (θ, (z ^ 2).im)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (θ, z) hψ
  have hd := ((Complex.reCLM.hasFDerivAt.comp z hsq).hasMFDerivAt.comp (θ, z)
    (hasMFDerivAt_snd (θ, z))).prodMk hd2
  have hb := S.isLocalDiffeomorphOn_body ⟨_, hmem⟩
  have key : ∀ c : ℂ, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck (θ, z) ((0, 0), c) =
      mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (0, D.collar k (θ, s))
        ((2 * z * c).re, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)
          ((0, 0), (2 * z * c).im)) := fun c => by
    have hb' : HasMFDerivAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (Φ (θ, z)) _ :=
      MDifferentiableAt.hasMFDerivAt (by rw [hΦ]; exact hb.mdifferentiableAt (by simp))
    refine (DFunLike.congr_fun (hloc.mfderiv_eq.trans (hb'.comp (θ, z) hd).mfderiv) _).trans ?_
    rw [← hΦ]
    show mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (Φ (θ, z))
      ((((2 * z) • (1 : ℂ →L[ℝ] ℂ)) c).re,
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, (z ^ 2).im)
          ((0, 0), (((2 * z) • (1 : ℂ →L[ℝ] ℂ)) c).im)) = _
    rw [him]
    rfl
  have hzc : 2 * z * (2 * z)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero fun h0 => hz0 (by simp [h0]))
  have hpos : 0 < (2 * z * κ z (2 * z)⁻¹).im := by
    have h1 := hκ z (2 * z)⁻¹ (inv_ne_zero (left_ne_zero_of_mul_eq_one hzc))
    rwa [div_inv_eq_mul, mul_comm] at h1
  obtain ⟨v, hv⟩ := (A.bijective_mfderiv i v₀ hv₀ hfree).surjective
    (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck (θ, z) ((0, 0), (2 * z)⁻¹))
  have hplane := (hcore i v₀ hv₀ θ z (by rwa [him]) ez v).2 _ hv
  have hbody : mfderiv 𝓘(ℝ, InstantonWeb.Coord 4) (𝓡 4) (A.chart i) v₀ v =
      mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (0, a.atlas.chart j x)
        ((1 : ℝ), 0) := by
    rw [hv, key, hzc, e, Complex.one_re, Complex.one_im]
    refine congrArg _ (Prod.ext rfl ?_)
    exact map_zero (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s))
  obtain ⟨c, hc, hline⟩ := h.1 i v₀ hv₀ j x hx 0 (by rwa [e]) (by rwa [e]) (by rw [ev₀, e]) v hbody
  have h2 := (hline.symm.trans (hplane.trans (key _))).symm
  rw [e] at h2
  have h3 := congrArg Prod.snd ((hb.mfderivToContinuousLinearEquiv (by simp)).injective
    (h2.trans (map_smul (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body
      (0, D.collar k (θ, s))) c _).symm))
  refine ⟨_, mul_pos (inv_pos.2 hpos) hc, Eq.trans ?_ (mul_smul _ _ _).symm⟩
  refine (eq_inv_smul_iff₀ hpos.ne').2 (Eq.trans ?_ h3)
  refine (map_smul (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar k) (θ, s)) _ _).symm.trans
    (congrArg _ (Prod.ext (smul_zero _) (mul_one _)))

/-! ### Normal fields and product structures on flat models -/

section Flat

open InstantonWeb InstantonWeb.FlatModel
open CylindricalEndSanity (lineAtlas lineMetric lineField standardJ lift_eq)
open scoped Matrix

/-- The angle by which the models turn away from the standard ones: `0` up to the height `1` and a
quarter turn from the height `2` on. -/
def turnAngle (h : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (h ^ 2 - 1)

theorem turnAngle_near {h : ℝ} (hh : |h| < 1) : turnAngle h = 0 := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith [sq_abs h, abs_nonneg h]

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

open GaugeAnalysis.Excision in
/-- For the collars along the third axis the field that turns from this axis to the first one as it
leaves the tori is their positive normal: beside the tori adapted fields are free. -/
theorem isPositiveNormal_twisting :
    TorusExcision.IsAdapted.IsPositiveNormal upCollar twistingField ∧
      ∀ (k : Fin 2) (θ : Circle × Circle) (s : ℝ), 0 < s → s < 1 →
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) ((smoothAtlas 3).chart ()) (upCollar k (θ, s))
            (twistingField.toFun () (upCollar k (θ, s))) ≠
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (upCollar k) (θ, s) ((0, 0), (1 : ℝ)) :=
  ⟨isPositiveNormal_twistingField, fun k θ _ => twistingField_ne k θ⟩

open GaugeAnalysis.Excision in
/-- The first coordinate field of space is tangent to the planes across the third axis, so it is not
the normal for the collars along this axis. -/
theorem not_isPositiveNormal_horizontal :
    ¬ TorusExcision.IsAdapted.IsPositiveNormal upCollar CylindricalEndSanity.spaceField := by
  intro h
  have h1 := h () 0 trivial 0 ((1 : Circle), (1 : Circle)) (map_zero upMap).symm
    (EuclideanSpace.single 2 1) (0, 0) 1 (by
      rw [(hasMFDerivAt_upCollar _ _).mfderiv, show (smoothAtlas 3).chart () = id from rfl,
        mfderiv_id]
      show EuclideanSpace.single 2 1 = upMap 1
      simp [upMap])
  simp [OrbifoldField.flat, CylindricalEndSanity.spaceField, flatMetric, Matrix.one_apply] at h1

/-- The plane of the neck as the first two axes of flat 4-space. -/
def planeMap : ℂ →L[ℝ] Coord 4 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

/-- A flattened neck. -/
def planeNeck (q : (Circle × Circle) × ℂ) : Coord 4 := planeMap q.2

theorem hasMFDerivAt_planeNeck (q : (Circle × Circle) × ℂ) :
    HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) planeNeck q
      (planeMap.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℂ)) :=
  planeMap.hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q)

/-- The matrix `e₀ ↦ e₂`, `e₃ ↦ e₁`. -/
def crossedJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The standard structure near the four rays of the plane, turned away from them. -/
def turnedStructure : ComplexField lineMetric where
  toFun _ z := Real.cos (turnAngle (2 * z 0 * z 1)) • standardJ +
    Real.sin (turnAngle (2 * z 0 * z 1)) • crossedJ
  contDiffOn_toFun _ μ ν := by
    have h : ContDiff ℝ ∞ fun z : Coord 4 => turnAngle (2 * z 0 * z 1) :=
      contDiff_turnAngle.comp (by fun_prop)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((Real.contDiff_cos.comp h).mul contDiff_const).add
      ((Real.contDiff_sin.comp h).mul contDiff_const)).contDiffOn
  square _ z _ := by
    have := Real.sin_sq_add_cos_sq (turnAngle (2 * z 0 * z 1))
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [standardJ, crossedJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  orthogonal _ z _ := by
    have := Real.sin_sq_add_cos_sq (turnAngle (2 * z 0 * z 1))
    show (_ + _)ᵀ * 1 * _ = 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [standardJ, crossedJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  positive _ z _ v u := by
    generalize Real.cos (turnAngle (2 * z 0 * z 1)) = c
    generalize Real.sin (turnAngle (2 * z 0 * z 1)) = s
    have key : (Matrix.of ![v, (c • standardJ + s • crossedJ) *ᵥ v, u,
        (c • standardJ + s • crossedJ) *ᵥ u]).det =
        (c ^ 2 + s ^ 2) * (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 +
          (c * (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) +
            s * (v 1 * u 0 - v 0 * u 1 + v 3 * u 2 - v 2 * u 3)) ^ 2 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, standardJ, crossedJ, dotProduct,
        Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1, (lift_eq hl hr).2]

/-- It is a product near the core of the flattened neck. -/
theorem isProductNearCore_turnedStructure :
    TorusExcision.StandardCobordism.IsProductField.IsNearCore planeNeck turnedStructure := by
  refine ⟨1, one_pos, fun _ _ => 0, fun _ c => Complex.I * c, fun _ _ hc => by simp [hc],
    fun i z _ θ u hu e v => ⟨fun w hv => ?_, fun c hv => ?_⟩⟩
  · rw [(hasMFDerivAt_planeNeck _).mfderiv, show lineAtlas.chart i = id from rfl, mfderiv_id] at hv
    have hv0 : v = 0 := hv.trans (map_zero planeMap)
    rw [(hasMFDerivAt_planeNeck _).mfderiv, show lineAtlas.chart i = id from rfl, mfderiv_id]
    show (WithLp.toLp 2 (turnedStructure.toFun i z *ᵥ fun μ => v μ) : Coord 4) = planeMap 0
    rw [map_zero]
    refine coord_ext fun l => ?_
    simp [hv0, Matrix.mulVec, dotProduct]
  · rw [(hasMFDerivAt_planeNeck _).mfderiv, show lineAtlas.chart i = id from rfl,
      mfderiv_id] at hv ⊢
    have hv' : v = planeMap c := hv
    have hz : turnAngle (2 * z 0 * z 1) = 0 := by
      rw [show z = planeMap u from e]
      refine turnAngle_near ?_
      rw [sq, Complex.mul_im] at hu
      convert hu using 2
      simp [planeMap]
      ring
    show (WithLp.toLp 2 (turnedStructure.toFun i z *ᵥ fun μ => v μ) : Coord 4) =
      planeMap (Complex.I * c)
    refine coord_ext fun l => ?_
    fin_cases l <;>
      simp [turnedStructure, hz, hv', standardJ, crossedJ, planeMap, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- The matrix that multiplies the plane by `-i` is no product near the core: it turns the plane in
the negative sense. -/
theorem not_isProductNearCore_conjugate (J : ComplexField lineMetric)
    (hJ : J.toFun = fun _ _ => -standardJ) :
    ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore planeNeck J := by
  rintro ⟨ε, hε, t, k, hk, h⟩
  have h1 := (h (0 : Fin 3) 0 trivial ((1 : Circle), (1 : Circle)) 0 (by simpa using hε)
    (map_zero planeMap).symm (EuclideanSpace.single 0 1)).2 1 (by
      rw [(hasMFDerivAt_planeNeck _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
        mfderiv_id]
      show (EuclideanSpace.single 0 1 : Coord 4) = planeMap 1
      refine coord_ext fun l => ?_
      fin_cases l <;> simp [planeMap])
  rw [(hasMFDerivAt_planeNeck _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
    mfderiv_id, hJ] at h1
  have h2 := congrArg (fun z : Coord 4 => z 1) (show (WithLp.toLp 2
    ((-standardJ) *ᵥ fun μ => (EuclideanSpace.single 0 1 : Coord 4) μ) : Coord 4) =
      planeMap (k 0 1) from h1)
  have h3 := hk 0 1 one_ne_zero
  simp [standardJ, planeMap, Matrix.mulVec, dotProduct] at h2 h3
  linarith

/-- The plane as the first two axes of flat 4-space, the second one at double speed. -/
def stretchedMap : ℂ →L[ℝ] Coord 4 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 2)

/-- The standard structure is a product near the core of a neck whose plane is stretched in one
direction, and does not multiply this plane by `i`: a product may have any structure on the plane. -/
theorem isNearCore_stretched :
    (WithLp.toLp 2 (standardJ *ᵥ fun μ => stretchedMap 1 μ) : Coord 4) ≠ stretchedMap Complex.I ∧
      TorusExcision.StandardCobordism.IsProductField.IsNearCore
        (fun q : (Circle × Circle) × ℂ => stretchedMap q.2) lineField := by
  have hd : ∀ q : (Circle × Circle) × ℂ, HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4)
      (fun q : (Circle × Circle) × ℂ => stretchedMap q.2) q (stretchedMap.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℂ)) :=
    fun q => stretchedMap.hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q)
  refine ⟨fun h => ?_, 1, one_pos, fun _ _ => 0, fun _ c => ⟨-2 * c.im, c.re / 2⟩, fun _ c hc => ?_,
    fun i z _ θ u _ _ v => ⟨fun w hv => ?_, fun c hv => ?_⟩⟩
  · have h1 := congrArg (fun w : Coord 4 => w 1) h
    simp [standardJ, stretchedMap, Matrix.mulVec, dotProduct] at h1
  · have h1 := Complex.normSq_pos.2 hc
    have h2 : (⟨-2 * c.im, c.re / 2⟩ / c : ℂ).im =
        (c.re ^ 2 / 2 + 2 * c.im ^ 2) / Complex.normSq c := by
      rw [Complex.div_im]
      ring
    rw [h2]
    refine div_pos ?_ h1
    rw [Complex.normSq_apply] at h1
    nlinarith
  · rw [(hd _).mfderiv, show lineAtlas.chart i = id from rfl, mfderiv_id] at hv ⊢
    have hv0 : v = 0 := hv.trans (map_zero stretchedMap)
    show (WithLp.toLp 2 (standardJ *ᵥ fun μ => v μ) : Coord 4) = stretchedMap 0
    rw [map_zero]
    refine coord_ext fun l => ?_
    simp [hv0, Matrix.mulVec, dotProduct]
  · rw [(hd _).mfderiv, show lineAtlas.chart i = id from rfl, mfderiv_id] at hv ⊢
    have hv' : v = stretchedMap c := hv
    show (WithLp.toLp 2 (standardJ *ᵥ fun μ => v μ) : Coord 4) = stretchedMap ⟨-2 * c.im, c.re / 2⟩
    refine coord_ext fun l => ?_
    fin_cases l <;>
      simp [hv', standardJ, stretchedMap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- Space and time as the axes of flat 4-space. -/
def bodyMap : ℝ × Coord 3 →L[ℝ] Coord 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => CylindricalEndSanity.lineCollar q
      map_add' := fun p q => coord_ext fun l => by
        cases l using Fin.cases <;> simp [CylindricalEndSanity.lineCollar, timeCons]
      map_smul' := fun c q => coord_ext fun l => by
        cases l using Fin.cases <;> simp [CylindricalEndSanity.lineCollar, timeCons] }

theorem hasMFDerivAt_bodyMap (q : ℝ × Coord 3) :
    HasMFDerivAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) CylindricalEndSanity.lineCollar q
      bodyMap := by
  have h := (bodyMap.hasFDerivAt (x := q)).hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h

/-- On flat space the structure `e₀ ↦ e₁` takes time to the first coordinate field of space, and
to no other: not to the opposite one. -/
theorem isCarriedAlong_standard :
    TorusExcision.StandardCobordism.IsProductField.IsCarriedAlong
        CylindricalEndSanity.lineCollar ∅ lineField CylindricalEndSanity.spaceField ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsCarriedAlong
        CylindricalEndSanity.lineCollar ∅ lineField CylindricalEndSanity.oppositeField := by
  have e0 : bodyMap ((1 : ℝ), (0 : Coord 3)) = EuclideanSpace.single 0 1 :=
    coord_ext fun l => by
      cases l using Fin.cases <;>
        simp [bodyMap, CylindricalEndSanity.lineCollar, timeCons]
  refine ⟨fun i z _ j x _ t _ _ _ v hv => ⟨1, one_pos, ?_⟩, fun h => ?_⟩
  · rw [(hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart i = id from rfl, mfderiv_id] at hv
    rw [one_smul, (hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart i = id from rfl,
      show (smoothAtlas 3).chart j = id from rfl, mfderiv_id, mfderiv_id]
    have hv' : v = EuclideanSpace.single 0 1 := hv.trans e0
    show (WithLp.toLp 2 (standardJ *ᵥ fun μ => v μ) : Coord 4) =
      bodyMap (0, EuclideanSpace.single 0 1)
    refine coord_ext fun l => ?_
    fin_cases l <;>
      simp [hv', standardJ, bodyMap, CylindricalEndSanity.lineCollar, timeCons,
        Matrix.mulVec, dotProduct] <;> rfl
  · obtain ⟨c, hc, h1⟩ := h (0 : Fin 3) (CylindricalEndSanity.lineCollar (0, 0)) trivial () 0 trivial 0
      (notMem_empty _) (notMem_empty _) rfl (EuclideanSpace.single 0 1) (by
        rw [(hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
          mfderiv_id]
        exact e0.symm)
    rw [(hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
      show (smoothAtlas 3).chart () = id from rfl, mfderiv_id, mfderiv_id] at h1
    have h2 := congrArg (fun w : Coord 4 => w 1) (show (WithLp.toLp 2
      (standardJ *ᵥ fun μ => (EuclideanSpace.single 0 1 : Coord 4) μ) : Coord 4) =
        c • bodyMap (0, -EuclideanSpace.single 0 1) from h1)
    simp [standardJ, bodyMap, CylindricalEndSanity.lineCollar, timeCons, Matrix.mulVec,
      dotProduct] at h2
    linarith

/-- The standard structure at early times, turned at late ones. -/
def lateStructure : ComplexField lineMetric where
  toFun _ z := Real.cos (Real.pi / 2 * Real.smoothTransition (z 0)) • standardJ +
    Real.sin (Real.pi / 2 * Real.smoothTransition (z 0)) • crossedJ
  contDiffOn_toFun _ μ ν := by
    have h : ContDiff ℝ ∞ fun z : Coord 4 => Real.pi / 2 * Real.smoothTransition (z 0) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((Real.contDiff_cos.comp h).mul contDiff_const).add
      ((Real.contDiff_sin.comp h).mul contDiff_const)).contDiffOn
  square _ z _ := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * Real.smoothTransition (z 0))
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [standardJ, crossedJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  orthogonal _ z _ := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * Real.smoothTransition (z 0))
    show (_ + _)ᵀ * 1 * _ = 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [standardJ, crossedJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  positive _ z _ v u := by
    generalize Real.cos (Real.pi / 2 * Real.smoothTransition (z 0)) = c
    generalize Real.sin (Real.pi / 2 * Real.smoothTransition (z 0)) = s
    have key : (Matrix.of ![v, (c • standardJ + s • crossedJ) *ᵥ v, u,
        (c • standardJ + s • crossedJ) *ᵥ u]).det =
        (c ^ 2 + s ^ 2) * (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 +
          (c * (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) +
            s * (v 1 * u 0 - v 0 * u 1 + v 3 * u 2 - v 2 * u 3)) ^ 2 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, standardJ, crossedJ, dotProduct,
        Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1, (lift_eq hl hr).2]

/-- A structure is carried along at all times: to be standard at early times is not enough. -/
theorem not_isCarriedAlong_late :
    (∀ i z, z 0 ≤ 0 → lateStructure.toFun i z = standardJ) ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsCarriedAlong
        CylindricalEndSanity.lineCollar ∅ lateStructure CylindricalEndSanity.spaceField := by
  refine ⟨fun i z hz => ?_, fun h => ?_⟩
  · simp [lateStructure, Real.smoothTransition.zero_of_nonpos hz]
  · have e0 : bodyMap ((1 : ℝ), (0 : Coord 3)) = EuclideanSpace.single 0 1 :=
      coord_ext fun l => by
        cases l using Fin.cases <;>
          simp [bodyMap, CylindricalEndSanity.lineCollar, timeCons]
    obtain ⟨c, hc, h1⟩ := h (0 : Fin 3) (CylindricalEndSanity.lineCollar (1, 0)) trivial () 0 trivial 1
      (notMem_empty _) (notMem_empty _) rfl (EuclideanSpace.single 0 1) (by
        rw [(hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
          mfderiv_id]
        exact e0.symm)
    rw [(hasMFDerivAt_bodyMap _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
      show (smoothAtlas 3).chart () = id from rfl, mfderiv_id, mfderiv_id] at h1
    have h2 := congrArg (fun w : Coord 4 => w 1) (show (WithLp.toLp 2
      (lateStructure.toFun (0 : Fin 3) (CylindricalEndSanity.lineCollar (1, 0)) *ᵥ
        fun μ => (EuclideanSpace.single 0 1 : Coord 4) μ) : Coord 4) =
        c • bodyMap (0, EuclideanSpace.single 0 1) from h1)
    simp [lateStructure, standardJ, crossedJ, bodyMap, CylindricalEndSanity.lineCollar, timeCons,
      Matrix.mulVec, dotProduct, Real.smoothTransition.one_of_one_le] at h2
    exact hc.ne h2

section Leaning

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
/-- The cosine of the first angle of a torus. -/
def firstCosine (θ : Circle × Circle) : ℝ := ((θ.1 : Circle) : ℂ).re

theorem mdifferentiableAt_firstCosine (θ : Circle × Circle) :
    MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine θ :=
  (((Complex.reCLM.contDiff (n := ∞)).contMDiff.comp contMDiff_coe_sphere).comp contMDiff_fst θ).mdifferentiableAt
    (by simp)

/-- At a quarter turn some direction lowers it at speed one. -/
theorem exists_lowering : ∃ w, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine
    (Circle.exp (Real.pi / 2), (1 : Circle)) w = (-1 : ℝ) := by
  let γ : ℝ → Circle × Circle := fun s => (Circle.exp s, 1)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) γ (Real.pi / 2) :=
    ((contMDiff_circleExp (m := ∞)).prodMk contMDiff_const _).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) γ (Real.pi / 2) (1 : ℝ), ?_⟩
  have h := mfderiv_comp (Real.pi / 2) (mdifferentiableAt_firstCosine (γ (Real.pi / 2))) hγ
  have e : firstCosine ∘ γ = Real.cos := funext fun s => TorusModel.coe_exp_re s
  rw [e, mfderiv_eq_fderiv, (Real.hasDerivAt_cos _).hasFDerivAt.fderiv, Real.sin_pi_div_two] at h
  refine (DFunLike.congr_fun h (1 : ℝ)).symm.trans ?_
  exact one_smul ℝ (-1 : ℝ)

/-- Height and a number as two directions in space. -/
def leanMap : ℝ × ℝ →L[ℝ] Coord 3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- Collars whose height runs along the first axis and whose tori lean towards it. -/
def leaningLine (_ : Fin 2) (p : TorusLine) : Coord 3 := leanMap (p.2, firstCosine p.1)

theorem hasMFDerivAt_leaningLine (k : Fin 2) (p : TorusLine) :
    HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (leaningLine k) p
      (leanMap.comp ((ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ).prod
          ((mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine p.1).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ)))) := by
  have hL := (leanMap.hasFDerivAt (x := (p.2, firstCosine p.1))).hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hL
  exact hL.comp p ((hasMFDerivAt_snd p).prodMk
    ((mdifferentiableAt_firstCosine p.1).hasMFDerivAt.comp p (hasMFDerivAt_fst p)))

/-- A field along the height of leaning tori is not their normal, though it is the derivative in the
height everywhere: adapted fields are orthogonal to the tori. -/
theorem not_isPositiveNormal_leaning :
    (∀ k p, (CylindricalEndSanity.spaceField.toFun () (leaningLine k p) : Coord 3) =
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (leaningLine k) p ((0, 0), (1 : ℝ))) ∧
      ¬ TorusExcision.IsAdapted.IsPositiveNormal leaningLine CylindricalEndSanity.spaceField := by
  refine ⟨fun k p => ?_, ?_⟩
  · rw [(hasMFDerivAt_leaningLine k p).mfderiv]
    show (EuclideanSpace.single 0 1 : Coord 3) =
      leanMap (1, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine p.1 0)
    rw [map_zero]
    show _ = leanMap ((1 : ℝ), (0 : ℝ))
    simp [leanMap]
  · intro h
    obtain ⟨w, hw⟩ := exists_lowering
    have e : (smoothAtlas 3).chart () (0 : Coord 3) =
        leaningLine 0 ((Circle.exp (Real.pi / 2), (1 : Circle)), 0) := by
      show (0 : Coord 3) = leanMap (0, firstCosine _)
      rw [show firstCosine (Circle.exp (Real.pi / 2), (1 : Circle)) = 0 from
        (TorusModel.coe_exp_re _).trans Real.cos_pi_div_two]
      exact (map_zero leanMap).symm
    have h1 := h () 0 trivial 0 _ e
      (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) w 0 (by
        rw [show (smoothAtlas 3).chart () = id from rfl, mfderiv_id,
          (hasMFDerivAt_leaningLine _ _).mfderiv]
        show (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) : Coord 3) =
          leanMap ((0 : ℝ), mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine
            (Circle.exp (Real.pi / 2), (1 : Circle)) w)
        rw [hw]
        simp [leanMap, add_comm])
    simp [OrbifoldField.flat, CylindricalEndSanity.spaceField, flatMetric, Matrix.one_apply] at h1

/-- The first collar stands upright along the first axis, the second one leans towards it. -/
def halfLeaningLine (k : Fin 2) (p : TorusLine) : Coord 3 :=
  if k = 0 then leanMap (p.2, 0) else leaningLine k p

/-- Adapted fields are normal to both tori: leaning at the second torus alone is enough to fail. -/
theorem not_isPositiveNormal_halfLeaning :
    (∀ (p : TorusLine) (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (halfLeaningLine 0) p (w, (0 : ℝ)) = 0) ∧
      ¬ TorusExcision.IsAdapted.IsPositiveNormal halfLeaningLine
        CylindricalEndSanity.spaceField := by
  have h0 : halfLeaningLine 0 =
      fun p : TorusLine => (leanMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) p.2 := rfl
  have h1 : halfLeaningLine 1 = leaningLine 1 := rfl
  refine ⟨fun p w => ?_, ?_⟩
  · rw [h0]
    refine (DFunLike.congr_fun (((leanMap.comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).hasFDerivAt.hasMFDerivAt).comp p
      (hasMFDerivAt_snd p)).mfderiv (w, (0 : ℝ))).trans ?_
    exact map_zero (leanMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
  · intro h
    obtain ⟨w, hw⟩ := exists_lowering
    have e : (smoothAtlas 3).chart () (0 : Coord 3) =
        halfLeaningLine 1 ((Circle.exp (Real.pi / 2), (1 : Circle)), 0) := by
      show (0 : Coord 3) = leanMap (0, firstCosine _)
      rw [show firstCosine (Circle.exp (Real.pi / 2), (1 : Circle)) = 0 from
        (TorusModel.coe_exp_re _).trans Real.cos_pi_div_two]
      exact (map_zero leanMap).symm
    have h2 := h () 0 trivial 1 _ e
      (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) w 0 (by
        rw [show (smoothAtlas 3).chart () = id from rfl, mfderiv_id, h1,
          (hasMFDerivAt_leaningLine _ _).mfderiv]
        show (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) : Coord 3) =
          leanMap ((0 : ℝ), mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine
            (Circle.exp (Real.pi / 2), (1 : Circle)) w)
        rw [hw]
        simp [leanMap, add_comm])
    simp [OrbifoldField.flat, CylindricalEndSanity.spaceField, flatMetric, Matrix.one_apply] at h2

/-- A point of the plane and a number as directions in flat 4-space. -/
def crookedMap : ℂ × ℝ →L[ℝ] Coord 4 :=
  planeMap.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1)

/-- A neck whose tori lean into the plane. -/
def crookedNeck (q : (Circle × Circle) × ℂ) : Coord 4 := crookedMap (q.2, firstCosine q.1)

theorem hasMFDerivAt_crookedNeck (q : (Circle × Circle) × ℂ) :
    HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) crookedNeck q
      (crookedMap.comp ((ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℂ).prod
          ((mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine q.1).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℂ)))) := by
  have hL := (crookedMap.hasFDerivAt (x := (q.2, firstCosine q.1))).hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hL
  exact hL.comp q ((hasMFDerivAt_snd q).prodMk
    ((mdifferentiableAt_firstCosine q.1).hasMFDerivAt.comp q (hasMFDerivAt_fst q)))

/-- The standard structure is no product near the core of a neck with leaning tori, though it
multiplies the plane by `i` everywhere: product structures preserve the tori. -/
theorem not_isNearCore_crooked :
    (∀ c : ℂ, (WithLp.toLp 2 (standardJ *ᵥ fun μ => planeMap c μ) : Coord 4) =
        planeMap (Complex.I * c)) ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore crookedNeck lineField := by
  refine ⟨fun c => coord_ext fun l => ?_, ?_⟩
  · fin_cases l <;> simp [standardJ, planeMap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rintro ⟨ε, hε, t, _, -, h⟩
    obtain ⟨w, hw⟩ := exists_lowering
    have e : lineAtlas.chart (0 : Fin 3) (0 : Coord 4) =
        crookedNeck ((Circle.exp (Real.pi / 2), (1 : Circle)), 0) := by
      show (0 : Coord 4) = crookedMap (0, firstCosine _)
      rw [show firstCosine (Circle.exp (Real.pi / 2), (1 : Circle)) = 0 from
        (TorusModel.coe_exp_re _).trans Real.cos_pi_div_two]
      exact (map_zero crookedMap).symm
    have h1 := (h (0 : Fin 3) 0 trivial _ 0 (by simpa using hε) e
      (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1))).1 w (by
        rw [show lineAtlas.chart (0 : Fin 3) = id from rfl, mfderiv_id,
          (hasMFDerivAt_crookedNeck _).mfderiv]
        show (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1) : Coord 4) =
          crookedMap ((0 : ℂ), mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine
            (Circle.exp (Real.pi / 2), (1 : Circle)) w)
        rw [hw]
        simp [crookedMap, add_comm])
    rw [show lineAtlas.chart (0 : Fin 3) = id from rfl, mfderiv_id,
      (hasMFDerivAt_crookedNeck _).mfderiv] at h1
    let r : ℝ := mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) firstCosine
      (Circle.exp (Real.pi / 2), (1 : Circle)) (t (Circle.exp (Real.pi / 2), (1 : Circle)) w)
    have h2 := congrArg (fun z : Coord 4 => z 1) (show (WithLp.toLp 2 (standardJ *ᵥ
        fun μ => (-(EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1) : Coord 4) μ) :
          Coord 4) = crookedMap ((0 : ℂ), r) from h1)
    simp [standardJ, crookedMap, planeMap, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2

end Leaning

open GaugeAnalysis.ExcisionWavyTorus in
/-- On the flat four-torus the standard structure is a product near the core of the neck whose
plane is the first two coordinates and whose tori are the last two, and turns the directions of
the tori; it is none for the neck that takes the first and third coordinates for its plane. -/
theorem isNearCore_torusNeck :
    TorusExcision.StandardCobordism.IsProductField.IsNearCore (TorusNeck.neck (Equiv.refl _))
        FourTorus.torusField ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore
        (TorusNeck.neck (Equiv.swap 1 2)) FourTorus.torusField := by
  have hc : ∀ (i : FourTorus.torusAtlas.Index) (z v : Coord 4),
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (FourTorus.torusAtlas.chart i) z v = v := fun i z v => by
    show mfderiv (𝓡 4) (𝓡 4) Manifold.FlatTorus.proj z v = v
    rw [Manifold.FlatTorus.mfderiv_proj]
    rfl
  choose lift hlift using fun θ => TorusNeck.param_surjective (Equiv.refl (Fin 4)) (θ, (0 : ℂ))
  refine ⟨⟨1, one_pos, fun θ w => (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
    (TorusNeck.param (Equiv.refl _)) (lift θ) (WithLp.toLp 2 (FlatChart.flatJ *ᵥ
      WithLp.ofLp (show Coord 4 from mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4)
        (TorusNeck.neck (Equiv.refl _)) (θ, 0) (w, (0 : ℂ)))))).1, fun _ c => Complex.I * c,
          fun _ _ hc => by simp [hc], fun i z _ θ u _ _ v => ?_⟩, ?_⟩
  · set x : Coord 4 := WithLp.toLp 2 ![u.re, u.im, lift θ 2, lift θ 3] with hxe
    have hang : TorusNeck.anglePart (Equiv.refl _) x =
        TorusNeck.anglePart (Equiv.refl _) (lift θ) := by
      simp [hxe, TorusNeck.anglePart]
    have hx : TorusNeck.param (Equiv.refl _) x = (θ, u) :=
      Prod.ext ((show _ = (TorusNeck.param (Equiv.refl _) (lift θ)).1 by
          simp only [TorusNeck.param, hang]).trans ((congrArg Prod.fst (hlift θ)).trans rfl))
        (by simp [hxe, TorusNeck.param, TorusNeck.planePart, Complex.re_add_im])
    have hinj := (TorusNeck.bijective_mfderiv_neck (Equiv.refl (Fin 4)) (θ, u)).injective
    have key : ∀ y : Coord 4, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4)
        (TorusNeck.neck (Equiv.refl _)) (θ, u) (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
          (TorusNeck.param (Equiv.refl _)) x y) = y := fun y =>
      hx ▸ TorusNeck.mfderiv_neck_param _ x y
    set Jv : Coord 4 := WithLp.toLp 2 ((FourTorus.torusField.toFun i z).mulVec fun μ => v μ)
      with hJ
    refine ⟨fun w hw => ?_, fun c hw => ?_⟩
    · rw [hc] at hw ⊢
      have h2 := congrArg Prod.snd (hinj ((key v).trans hw))
      rw [(TorusNeck.mfderiv_param _ x v).1] at h2
      have h0 : v 0 = 0 ∧ v 1 = 0 := ⟨by simpa [TorusNeck.planePart] using congrArg Complex.re h2,
        by simpa [TorusNeck.planePart] using congrArg Complex.im h2⟩
      have hv0 : mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4)
          (TorusNeck.neck (Equiv.refl _)) (θ, 0) (w, (0 : ℂ)) = v := by
        refine Eq.trans (congrArg _ (Prod.ext ?_ ?_).symm)
          (hlift θ ▸ TorusNeck.mfderiv_neck_param _ (lift θ) v)
        · exact (mfderiv_param_fst _ hang v).symm.trans
            (congrArg Prod.fst (hinj ((key v).trans hw)))
        · refine (TorusNeck.mfderiv_param _ (lift θ) v).1.trans ?_
          simp [TorusNeck.planePart, h0]
      beta_reduce
      erw [hv0]
      refine (key Jv).symm.trans (congrArg _ (Prod.ext (mfderiv_param_fst _ hang Jv) ?_))
      refine (TorusNeck.mfderiv_param _ x Jv).1.trans ?_
      simp [hJ, TorusNeck.planePart, FourTorus.torusField, FlatChart.flatJ,
        dotProduct, Fin.sum_univ_four, h0]
    · rw [hc] at hw ⊢
      have flat : ∀ (d : ℂ) (y : Coord 4), y 0 = d.re → y 1 = d.im → y 2 = 0 → y 3 = 0 →
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (TorusNeck.neck (Equiv.refl _)) (θ, u)
            ((0, 0), d) = y := fun d y a b e f => by
        refine Eq.trans (congrArg _ ?_) (key y)
        refine (Prod.ext ?_ ?_).symm
        · exact (TorusNeck.mfderiv_param _ x y).2 (by simp [TorusNeck.anglePart, e, f])
        · refine (TorusNeck.mfderiv_param _ x y).1.trans ?_
          simp [TorusNeck.planePart, a, b, Complex.re_add_im]
      have hv : v = WithLp.toLp 2 ![c.re, c.im, 0, 0] :=
        hw.trans (flat c _ rfl rfl rfl rfl)
      refine (flat _ Jv ?_ ?_ ?_ ?_).symm <;>
        simp [hJ, hv, FourTorus.torusField, FlatChart.flatJ]
  · rintro ⟨ε, hε, t, _, -, h⟩
    set σ : Fin 4 ≃ Fin 4 := Equiv.swap 1 2
    have hx : TorusNeck.param σ 0 = (((1 : Circle), (1 : Circle)), (0 : ℂ)) := by
      simp [TorusNeck.param, TorusNeck.planePart, TorusNeck.anglePart]
    have key : ∀ y : Coord 4, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4)
        (TorusNeck.neck σ) (((1 : Circle), (1 : Circle)), 0)
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param σ) 0 y) = y := fun y =>
      hx ▸ TorusNeck.mfderiv_neck_param σ 0 y
    set v : Coord 4 := EuclideanSpace.single 1 1
    set Jv : Coord 4 := WithLp.toLp 2 ((FourTorus.torusField.toFun (0 : Coord 4) 0).mulVec
      fun μ => v μ) with hJ
    have hw' := (h (0 : Coord 4) 0 (Metric.mem_ball_self (by norm_num)) _ 0
      (by simpa using hε) ((TorusNeck.neck_param σ 0).symm.trans (congrArg _ hx)) v).1 _ (by
        refine (hc _ _ _).trans ((key v).symm.trans (congrArg _ (Prod.ext rfl ?_)))
        refine (TorusNeck.mfderiv_param σ 0 v).1.trans ?_
        simp [v, σ, TorusNeck.planePart, Equiv.swap_apply_of_ne_of_ne])
    have h2 := congrArg Prod.snd ((TorusNeck.bijective_mfderiv_neck σ _).injective
      ((key Jv).trans ((hc _ _ Jv).symm.trans hw')))
    rw [(TorusNeck.mfderiv_param σ 0 Jv).1] at h2
    have h3 := congrArg Complex.re h2
    simp [hJ, v, σ, TorusNeck.planePart, FourTorus.torusField, FlatChart.flatJ, dotProduct,
      Equiv.swap_apply_of_ne_of_ne] at h3

open GaugeAnalysis.ExcisionWavyTorus in
/-- A structure on the four-torus that keeps the directions of the tori and is `i` on the planes,
with a structure of the tori that changes along the plane, is no product near the core: a product
has one structure of the torus for all points of the plane. -/
theorem not_isNearCore_wavy :
    (∀ x : Coord 4, wavyMatrix (wave x) *ᵥ ![1, 0, 0, 0] = ![0, 1, 0, 0] ∧
      wavyMatrix (wave x) *ᵥ ![0, 0, 1, 0] =
        ![0, 0, 0, wave x]) ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore (TorusNeck.neck (Equiv.refl _))
        wavyField := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · ext l; fin_cases l <;> simp [wavyMatrix]
  · ext l; fin_cases l <;> simp [wavyMatrix]
  rintro ⟨ε, hε, t, _, -, h⟩
  set σ : Fin 4 ≃ Fin 4 := Equiv.refl _
  have hc : ∀ (i : FourTorus.torusAtlas.Index) (z v : Coord 4),
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (FourTorus.torusAtlas.chart i) z v = v := fun i z v => by
    show mfderiv (𝓡 4) (𝓡 4) Manifold.FlatTorus.proj z v = v
    rw [Manifold.FlatTorus.mfderiv_proj]
    rfl
  -- the direction of the first circle over a real point `a` of the plane
  have key : ∀ a : ℝ,
      (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param σ)
          (EuclideanSpace.single 0 a)
          ((2 + Real.sin (2 * Real.pi * a)) • EuclideanSpace.single 3 1)).1 =
        t ((1 : Circle), (1 : Circle)) (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ))
          (TorusNeck.param σ) 0 (EuclideanSpace.single 2 1)).1 := fun a => by
    set x : Coord 4 := EuclideanSpace.single 0 a with hxe
    have hang : TorusNeck.anglePart σ x = TorusNeck.anglePart σ 0 := by
      simp [hxe, σ, TorusNeck.anglePart]
    have hx : TorusNeck.param σ x = (((1 : Circle), (1 : Circle)), (a : ℂ)) := by
      simp [hxe, σ, TorusNeck.param, TorusNeck.planePart, TorusNeck.anglePart]
    have hk : ∀ y : Coord 4, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (TorusNeck.neck σ)
        (((1 : Circle), (1 : Circle)), (a : ℂ))
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param σ) x y) = y :=
      fun y => hx ▸ TorusNeck.mfderiv_neck_param σ x y
    set v : Coord 4 := EuclideanSpace.single 2 1 with hv
    have h1 := (h x x (Metric.mem_ball_self (by norm_num)) ((1 : Circle), (1 : Circle)) (a : ℂ)
      (by rw [← Complex.ofReal_pow, Complex.ofReal_im, abs_zero]; exact hε)
      ((TorusNeck.neck_param σ x).symm.trans (congrArg _ hx)) v).1 _ (by
        refine (hc _ _ _).trans ((hk v).symm.trans (congrArg _ (Prod.ext
          (mfderiv_param_fst σ hang v) ?_)))
        refine (TorusNeck.mfderiv_param σ x v).1.trans ?_
        simp [hv, σ, TorusNeck.planePart])
    have hJ : (WithLp.toLp 2 (wavyField.toFun x x *ᵥ fun μ => v μ) : Coord 4) =
        (2 + Real.sin (2 * Real.pi * a)) • EuclideanSpace.single 3 1 := by
      refine coord_ext fun l => ?_
      fin_cases l <;>
        simp [hxe, hv, wavyField, wavyMatrix, wave,
          Matrix.mulVec, dotProduct]
    exact congrArg Prod.fst ((TorusNeck.bijective_mfderiv_neck σ _).injective
      ((hk _).trans (hJ.symm.trans ((hc _ _ _).symm.trans h1))))
  have hang : TorusNeck.anglePart σ (EuclideanSpace.single 0 (1 / 4 : ℝ)) =
      TorusNeck.anglePart σ (EuclideanSpace.single 0 (0 : ℝ)) := by
    simp [σ, TorusNeck.anglePart]
  have h3 := ((key (1 / 4)).trans (key 0).symm).trans
    (mfderiv_param_fst σ hang.symm _)
  set x : Coord 4 := EuclideanSpace.single 0 (1 / 4 : ℝ)
  have hp : ∀ r : ℝ, (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param σ) x
      (r • EuclideanSpace.single 3 1)).2 = 0 := fun r => by
    refine (TorusNeck.mfderiv_param σ x _).1.trans ?_
    show TorusNeck.planePart σ (r • (EuclideanSpace.single 3 1 : Coord 4)) = 0
    rw [map_smul]
    simp [σ, TorusNeck.planePart]
  have h4 := congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (TorusNeck.neck σ)
      (TorusNeck.param σ x)) (Prod.ext h3 ((hp _).trans (hp _).symm))
  erw [TorusNeck.mfderiv_neck_param, TorusNeck.mfderiv_neck_param] at h4
  have h5 := congrArg (fun y : Coord 4 => y 3) h4
  have hs : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp only [hs, mul_zero, Real.sin_zero] at h5
  erw [PiLp.smul_apply, PiLp.smul_apply] at h5
  norm_num at h5

open GaugeAnalysis.ExcisionWavyTorus in
/-- The same structure keeps the directions of the tori and of the planes for the neck that takes the
last two coordinates for its plane, but turns the planes differently over different points of the
torus.  So it is no product near the core: a product has one structure of the plane for all points of
the torus. -/
theorem not_isNearCore_wavyPlane :
    ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore
      (TorusNeck.neck (Equiv.swap 0 2 * Equiv.swap 1 3)) wavyField := by
  rintro ⟨ε, hε, _, k, -, h⟩
  set σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have h2 : σ.symm 0 = 2 ∧ σ.symm 1 = 3 ∧ σ.symm 2 = 0 ∧ σ.symm 3 = 1 := by decide
  have hc : ∀ (i : FourTorus.torusAtlas.Index) (z v : Coord 4),
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (FourTorus.torusAtlas.chart i) z v = v := fun i z v => by
    show mfderiv (𝓡 4) (𝓡 4) Manifold.FlatTorus.proj z v = v
    rw [Manifold.FlatTorus.mfderiv_proj]
    rfl
  -- the structure of the plane at the origin, read over the point `a` of the first circle
  have key : ∀ a : ℝ, (k 0 1).im = 2 + Real.sin (2 * Real.pi * a) := fun a => by
    set x : Coord 4 := EuclideanSpace.single 0 a with hxe
    have hx : (TorusNeck.param σ x).2 = 0 := by
      simp [hxe, TorusNeck.param, TorusNeck.planePart, h2]
    have hk : ∀ y : Coord 4, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (TorusNeck.neck σ)
        ((TorusNeck.param σ x).1, 0)
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (TorusNeck.param σ) x y) = y :=
      fun y => hx ▸ TorusNeck.mfderiv_neck_param σ x y
    have flat : ∀ y : Coord 4, y 0 = 0 → y 1 = 0 →
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (TorusNeck.neck σ)
          ((TorusNeck.param σ x).1, 0) ((0, 0), TorusNeck.planePart σ y) = y := fun y h0 h1 => by
      refine Eq.trans (congrArg _ (Prod.ext ?_ ?_).symm) (hk y)
      · exact (TorusNeck.mfderiv_param σ x y).2 (by simp [TorusNeck.anglePart, h2, h0, h1])
      · exact (TorusNeck.mfderiv_param σ x y).1
    set v : Coord 4 := EuclideanSpace.single 2 1 with hv
    have hp : TorusNeck.planePart σ v = 1 := by simp [hv, TorusNeck.planePart, h2]
    have h1 := (h x x (Metric.mem_ball_self (by norm_num)) (TorusNeck.param σ x).1 0
      (by simpa using hε) ((TorusNeck.neck_param σ x).symm.trans (congrArg _ (Prod.ext rfl hx))) v).2 1
      ((hc _ _ _).trans (hp ▸ (flat v (by simp [hv]) (by simp [hv])).symm))
    have hJ : (WithLp.toLp 2 (wavyField.toFun x x *ᵥ fun μ => v μ) : Coord 4) =
        (2 + Real.sin (2 * Real.pi * a)) • EuclideanSpace.single 3 1 := by
      refine coord_ext fun l => ?_
      fin_cases l <;>
        simp [hxe, hv, wavyField, wavyMatrix, wave, Matrix.mulVec, dotProduct]
    have h3 := congrArg Prod.snd ((TorusNeck.bijective_mfderiv_neck σ _).injective
      ((flat _ (by simp) (by simp)).trans (hJ.symm.trans ((hc _ _ _).symm.trans h1))))
    simpa [TorusNeck.planePart, h2, -Complex.ofReal_sin] using congrArg Complex.im h3.symm
  have h3 := (key (1 / 4)).symm.trans (key 0)
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_zero,
    Real.sin_zero] at h3
  norm_num at h3

theorem hasMFDerivAt_reflection (x : Coord 3) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (fun y : Coord 3 => -y) x (-ContinuousLinearMap.id ℝ (Coord 3)) :=
  (-ContinuousLinearMap.id ℝ (Coord 3)).hasFDerivAt.hasMFDerivAt

/-- The reflection in the origin carries the first coordinate field of space to its opposite. -/
theorem isCarriedField_reflection :
    TorusExcision.IsTransported.IsCarriedField (fun y : Coord 3 => -y) ∅ CylindricalEndSanity.spaceField
      CylindricalEndSanity.oppositeField := by
  intro i x _ j x' _ _ _ _
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, show (smoothAtlas 3).chart i = id from rfl,
    show (smoothAtlas 3).chart j = id from rfl, mfderiv_id, mfderiv_id,
    (hasMFDerivAt_reflection _).mfderiv]
  rfl

/-- It does not carry that field to itself. -/
theorem not_isCarriedField_self :
    ¬ TorusExcision.IsTransported.IsCarriedField (fun y : Coord 3 => -y) ∅ CylindricalEndSanity.spaceField
      CylindricalEndSanity.spaceField := by
  intro h
  obtain ⟨c, hc, h1⟩ := h () 0 trivial () 0 trivial (notMem_empty _) (notMem_empty _)
    (by simp [smoothAtlas])
  rw [show (smoothAtlas 3).chart () = id from rfl, mfderiv_id,
    (hasMFDerivAt_reflection _).mfderiv] at h1
  have h2 := congrArg (fun z : Coord 3 => z 0)
    (show -(EuclideanSpace.single 0 1 : Coord 3) = c • EuclideanSpace.single 0 1 from h1)
  simp at h2
  linarith

end Flat

/-! ### A standard cobordism -/

/-- Every excision has a standard cobordism: its two pieces glue to a manifold. -/
theorem nonempty_standardCobordism {X X' : TwistedLink} (D : TorusExcision X X') :
    Nonempty D.StandardCobordism := by
  obtain ⟨W, _, _, _, _, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_standardPieces D
  exact ⟨⟨W, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

/-- Two three-tori go to one by a cobordism in which, over the crossing of `ω` with the first
torus, the surface dual to the second class holds the upper imaginary ray of the neck. -/
theorem exists_torus_cobordism :
    ∃ S : TorusModel.torusExample.StandardCobordism,
      S.neck (((1 : Circle), (1 : Circle)), Complex.I) ∈ S.curve ∧
        S.neck (((1 : Circle), (1 : Circle)), Complex.I) ∉ S.surface := by
  obtain ⟨S⟩ := nonempty_standardCobordism TorusModel.torusExample
  refine ⟨S, Or.inr ⟨_, ⟨by simp [TorusModel.torusExample], trivial⟩, rfl⟩, ?_⟩
  rintro ⟨p, ⟨-, hp⟩, e⟩
  exact S.neck_notMem _ Complex.I (by simp [sq])
    ⟨p, ⟨trivial, TorusModel.torusExample.isCollarPair.notMem_coreTori_of_mem_link hp⟩, e⟩

/-! ### The cobordism between the two ends -/

open TorusModel in
/-- An excision with a knot away from the tori has a cobordism whose surface holds the knot on
both ends and not the rest of its component: the surface is neither empty nor everything. -/
theorem exists_knot_surface :
    ∃ S : knotExample.StandardCobordism,
      (S.left (-2, Sum.inr (mk 1 1 1)) ∈ S.surface ∧
          S.left (-2, Sum.inr (mk (Circle.exp Real.pi) 1 1)) ∉ S.surface) ∧
        ∀ y ∈ tripleKnot.link, S.right (2, knotExample.cut y) ∈ S.surface := by
  obtain ⟨S⟩ := nonempty_standardCobordism knotExample
  refine ⟨S, ⟨(left_mem_surface_iff S _ _).2 ⟨mk 1 1 1, by simp [axis, angles_mk], rfl⟩, ?_⟩,
    fun y hy => (right_mem_surface_iff S _ (knotExample.mapsTo_cut
      (knotExample.isCollarPair.notMem_coreTori_of_mem_link hy))).2 ?_⟩
  · rw [left_mem_surface_iff]
    rintro ⟨p, hp, e⟩
    obtain rfl := Sum.inr_injective e
    exact exp_ne_one (abs_pos.2 Real.pi_ne_zero)
      ((abs_of_pos Real.pi_pos).le.trans_lt (by linarith [Real.pi_pos]))
      (by simpa [axis, angles_mk] using hp)
  · exact knotExample.image_link.subset (mem_image_of_mem _ hy)

/-- Both ends are cylinders, they are disjoint, their far parts are closed and what is between
them is compact: a standard cobordism carries the conditions on ends of cobordism data. -/
theorem standardCobordism_ends {X X' : TwistedLink} {D : TorusExcision X X'}
    (S : D.StandardCobordism) :
    (∀ t < (0 : ℝ), ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.left (t, y)) ∧
    (∀ t > (0 : ℝ), ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.right (t, y)) ∧
    Disjoint (S.left '' (Iio (-1) ×ˢ univ)) (S.right '' (Ioi 1 ×ˢ univ)) ∧
    (∀ c < (-1 : ℝ), IsClosed (S.left '' (Iic c ×ˢ univ))) ∧
    (∀ c > (1 : ℝ), IsClosed (S.right '' (Ici c ×ˢ univ))) ∧
    IsCompact (S.left '' (Iio (-1) ×ˢ univ) ∪ S.right '' (Ioi 1 ×ˢ univ))ᶜ :=
  ⟨fun _ ht y => isLocalDiffeomorphAt_left S ht y, fun _ ht y => isLocalDiffeomorphAt_right S ht y,
    disjoint_standardEnds S, fun _ hc => isClosed_left_image S hc,
    fun _ hc => isClosed_right_image S hc, isCompact_standardMiddle S⟩

/-- The classes dual to the hypersurfaces restrict into the groups of the two pairs of tori. -/
theorem slices_restrict {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
    (s : signClasses S.W) (hs : s ∈ dualClasses S.slices) :
    (∃ s₀ ∈ dualClasses D.tori, CobordismData.IsRestriction (fun y => S.left (-2, y)) s s₀) ∧
      ∃ s₀ ∈ dualClasses D.symm.tori, CobordismData.IsRestriction (fun y => S.right (2, y)) s s₀ :=
  ⟨S.exists_restriction_left (by norm_num) hs, S.exists_restriction_right two_pos hs⟩

/-- The classes dual to the hypersurfaces restrict onto the groups of the two pairs of tori: every
dual class of the tori, and of the new tori, is the restriction of one of them. -/
theorem slices_restrict_onto {X X' : TwistedLink} {D : TorusExcision X X'}
    (S : D.StandardCobordism) :
    (∀ s₀ ∈ dualClasses D.tori,
        ∃ s ∈ dualClasses S.slices, CobordismData.IsRestriction (fun y => S.left (-2, y)) s s₀) ∧
      ∀ s₀ ∈ dualClasses D.symm.tori,
        ∃ s ∈ dualClasses S.slices, CobordismData.IsRestriction (fun y => S.right (2, y)) s s₀ :=
  ⟨fun _ h => GaugeAnalysis.Excision.exists_sliceClass_left S (-2) h,
    fun _ h => GaugeAnalysis.Excision.exists_sliceClass_right S 2 h⟩

/-! ### The gluing seen from the ends -/

/-- At negative times the early end is continuous across the tori and at positive times the late
end is continuous across the new tori: each side of a torus is continued by the ray of the neck
that carries it. -/
theorem continuousAt_ends {X X' : TwistedLink} {D : TorusExcision X X'}
    (S : D.StandardCobordism) :
    (∀ t < (0 : ℝ), ∀ y, ContinuousAt S.left (t, y)) ∧
      ∀ t > (0 : ℝ), ∀ y, ContinuousAt S.right (t, y) :=
  ⟨fun _ ht y => (isLocalDiffeomorphAt_left S ht y).contMDiffAt.continuousAt,
    fun _ ht y => (isLocalDiffeomorphAt_right S ht y).contMDiffAt.continuousAt⟩

open Filter Topology in
/-- The standard cobordism glues as the excision does: before time zero both sides of a torus
close up along it; after time zero the negative side closes up along the new torus of the same
number, the positive side along the other and not along that of its own number. -/
theorem sides_glue {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
    (k : Fin 2) (θ : Circle × Circle) :
    (∀ t < (0 : ℝ), Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[≠] 0)
        (𝓝 (S.left (t, D.collar k (θ, 0))))) ∧
      ∀ t > (0 : ℝ),
        Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[<] 0)
            (𝓝 (S.right (t, D.collar' k (θ, 0)))) ∧
          Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[>] 0)
            (𝓝 (S.right (t, D.collar' k.rev (θ, 0)))) ∧
          ¬ Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[>] 0)
            (𝓝 (S.right (t, D.collar' k (θ, 0)))) :=
  ⟨fun _ ht => GaugeAnalysis.Excision.tendsto_body_early S ht k θ, fun _ ht =>
    ⟨GaugeAnalysis.Excision.tendsto_body_late_neg S ht k θ,
      GaugeAnalysis.Excision.tendsto_body_late_pos S ht k θ,
      GaugeAnalysis.Excision.not_tendsto_body_late_pos S ht k θ⟩⟩

/-- The cobordism from two three-tori to one is connected, though its early end is not. -/
theorem torus_cobordism_connected (S : TorusModel.torusExample.StandardCobordism) :
    PreconnectedSpace S.W :=
  GaugeAnalysis.Excision.preconnectedSpace_torus_cobordism S

/-! ### The group of the data -/

open GaugeAnalysis.Excision in
/-- The group of the data in the example of two three-tori is generated by the duals of the two
tori, one for each: the dual of a torus is one on the circle crossing it and zero on the other. -/
theorem data_group_example :
    dualClasses TorusModel.torusExample.tori = AddSubgroup.closure {pairDual 0, pairDual 1} ∧
      ∀ k j, (pairDual k).1 _ (crossing j) = if j = k then 1 else 0 :=
  ⟨dualClasses_tori_eq_closure, pairDual_apply_crossing⟩

open GaugeAnalysis.Excision in
/-- For the excision back the two tori are homologous and have one dual, which generates. -/
theorem data_group_example_symm :
    dualClasses (Y := TorusModel.Torus) TorusModel.torusExample.symm.tori =
      AddSubgroup.closure
        ({TorusModel.windingClass (angle 2)} : Set (signClasses TorusModel.Torus)) :=
  dualClasses_symm_tori_eq_closure

/-- Where every loop is contractible the tori have no dual classes: the group is trivial. -/
theorem data_group_simplyConnected {X X' : TwistedLink} (D : TorusExcision X X')
    [SimplyConnectedSpace X.Y] : dualClasses D.tori = ⊥ :=
  GaugeAnalysis.Excision.dualClasses_eq_bot D.tori

/-! ### The bifold part of data -/

/-- Every link in a closed oriented manifold has the orbifold structure and metric that data ask,
and a change of charts reversing orientation at any point, also on the link, belongs to none. -/
theorem data_bifold (X : TwistedLink) :
    (∃ P : PositiveAtlas X.orientation X.link, Nonempty (InstantonWeb.BifoldMetric P.atlas)) ∧
      ∀ (A : InstantonWeb.BifoldAtlas 3 (𝓡 3) X.Y X.link) (i j : A.Index)
        (U : Set (InstantonWeb.Coord 3)) (ψ : InstantonWeb.Coord 3 → InstantonWeb.Coord 3),
        A.IsLift i j U ψ → ∀ x ∈ U, (InstantonWeb.jacobian ψ x).det < 0 →
          ¬ ∃ P : PositiveAtlas X.orientation X.link, P.atlas = A :=
  ⟨(GaugeAnalysis.TwistedLinkAtlas.exists_positiveAtlas X).imp fun _ h => h.2,
    fun _ _ _ _ _ h _ hx hneg ⟨P, hP⟩ =>
      GaugeAnalysis.not_isPositiveAtlas_of_det_neg h hx hneg (hP ▸ P.isPositive)⟩

/-! ### A product structure on the cobordism of two three-tori -/

open InstantonWeb FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField in
/-- On a standard cobordism of the excision of two three-tori some structure continues the vertical
field along the lines and at the same time is a product near the core of the neck. -/
theorem exists_product_structure :
    ∃ (S : TorusModel.torusExample.StandardCobordism) (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
      (g : BifoldMetric A) (J : ComplexField g),
      IsCarriedAlong S.body TorusModel.torusExample.tori J
          (TorusFields.heightField TorusFields.hasTurnLifts_pairAtlas TorusFields.collarSpeed) ∧
        IsNearCore S.neck J :=
  GaugeAnalysis.ProductField.exists_productField

/-! ### Fields on the tori of the excision of two three-tori -/

section Tori

open InstantonWeb InstantonWeb.FlatModel TorusModel TorusFields GaugeAnalysis.ExcisionDataExample
open scoped Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- On the two three-tori the field up the third angle is the positive normal of the tori; turned
over on either copy it is not. -/
theorem isPositiveNormal_tori :
    TorusExcision.IsAdapted.IsPositiveNormal torusExample.collar pairUp ∧
      ∀ k, ¬ TorusExcision.IsAdapted.IsPositiveNormal torusExample.collar (pairDownOn k) :=
  ⟨isPositiveNormal_pairUp, not_isPositiveNormal_pairDownOn⟩

/-- Cutting and regluing the two three-tori halves the third angle.  It carries the field up this
angle to the field up the angle of the one torus, for every metric of that torus in which the lengths
along the angle are those of a profile, and not to the field down it. -/
theorem isCarriedField_tori :
    (∀ f : Profile, TorusExcision.IsTransported.IsCarriedField torusExample.cut torusExample.tori
        pairUp (heightField hasTurnLifts_torusAtlas f)) ∧
      ¬ TorusExcision.IsTransported.IsCarriedField torusExample.cut torusExample.tori pairUp
        (negField torusUp) := by
  refine ⟨fun f i x _ j x' _ hT _ e => ?_, fun h => ?_⟩
  · obtain ⟨-, hd⟩ := cut_up i.1 (collarSpeed.toFun (x 2)) hT e
    refine ⟨collarSpeed.toFun (x 2) / 2 / f.toFun (x' 2),
      div_pos (half_pos (collarSpeed.pos _)) (f.pos _), hd.trans ?_⟩
    refine Eq.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) cover x') ?_)
      (map_smul (mfderiv (𝓡 3) (𝓡 3) cover x') _ _)
    exact (congrArg (fun r : ℝ => r • (EuclideanSpace.single 2 1 : Coord 3))
      (div_mul_cancel₀ _ (f.pos _).ne').symm).trans (smul_smul _ _ _).symm
  · set x : Coord 3 := EuclideanSpace.single 2 Real.pi
    have hT : copy (0 : Fin 2) (cover x) ∉ torusExample.tori := fun hin => by
      have h1 := (mem_coreTori_collar_iff _ _).1 hin
      rw [cover_eq, angles_mk] at h1
      exact exp_ne_one (by simp [x, Real.pi_pos.ne'])
        (by simp [x, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) h1
    obtain ⟨c, x', hx', e⟩ := torusAtlas.exists_chart (cut (copy 0 (cover x)))
    obtain ⟨-, hd⟩ := cut_up 0 (collarSpeed.toFun (x 2)) hT e
    obtain ⟨r, hr, h1⟩ := h ((0 : Fin 2), x) x (Metric.mem_ball_self one_pos) c x' hx' hT
      (notMem_empty _) e
    have h2 := (bijective_mfderiv_cover x').injective ((hd.symm.trans h1).trans
      (map_smul (mfderiv (𝓡 3) (𝓡 3) cover x') r _).symm)
    have h3 := congrArg (fun z : Coord 3 => z 2) (show
      ((collarSpeed.toFun (x 2) / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Coord 3) =
        r • -((torusUp.toFun c x' : Coord 3)) from h2)
    have h4 : 0 < (torusUp.toFun c x' : Coord 3) 2 := by
      simpa [torusUp, heightField] using halfSpeed.pos _
    simp at h3
    nlinarith [collarSpeed.pos (x 2), mul_pos hr h4]

end Tori

/-! ### A product in a band -/

open InstantonWeb GaugeAnalysis.Excision in
/-- A structure that multiplies the plane by `i` around the origin and turns away from it far out
on the real rays is no product near the core: the band follows all four rays. -/
theorem core_band :
    (∀ u c : ℂ, ‖u‖ < 1 →
      WithLp.toLp 2 ((rayTurned.toFun (0 : Fin 3) (coreMap u)).mulVec fun μ => coreMap c μ) =
        coreMap (Complex.I * c)) ∧
      ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore flatNeck rayTurned :=
  ⟨fun _ c h => product_near_origin_rayTurned h c, not_isNearCore_rayTurned⟩

/-! ### Data on an actual excision -/

open GaugeAnalysis.ExcisionDataExample in
/-- With a circle times the sphere added to two three-tori there are data on both sides, adapted to
the tori and carried into each other, with a zero chain group; turning the field over at either
torus loses the one property, turning it over far from the tori the other. -/
theorem data_example :
    (sphereExample.IsAdapted upData ∧ sphereExample.symm.IsAdapted upData' ∧
      sphereExample.IsTransported upData upData') ∧
      (∀ k, ¬ sphereExample.IsAdapted (downData k)) ∧
        ¬ sphereExample.IsTransported upData backData' ∧
          Subsingleton upData.Chain ∧ Subsingleton upData'.Chain :=
  ⟨⟨isAdapted_upData, isAdapted_upData', isTransported_upData⟩, not_isAdapted_downData,
    not_isTransported_backData', subsingleton_chain⟩

open GaugeAnalysis.ExcisionDataExample in
/-- The structure of the data of an excision sees the tori: there are data of the first manifold, with
the field turned over on a torus, that are no data of the excision. -/
theorem exists_ne_data :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X') (b : TwistedFloerData X (dualClasses D.tori)),
      ∀ a : D.Data, a.toTwistedFloerData ≠ b :=
  ⟨_, _, sphereExample, downData 0, fun a h =>
    not_isAdapted_downData 0 (h ▸ a.isPositiveNormal)⟩

/-! ### The group of the data in general, and what it identifies -/

open GaugeAnalysis.Excision in
/-- For every excision the group of the data is generated by the duals of the two tori, each one
on a loop that crosses its torus once; it is trivial where both tori separate. -/
theorem data_group {X X' : TwistedLink} (D : TorusExcision X X') :
    dualClasses D.tori = AddSubgroup.closure (range fun k => collarDual (D.isCollarPair.1 k).1) ∧
      (∀ k p (δ : Path (D.collar k (p, -2)) (D.collar k (p, 2))),
        (∀ t, δ t ∉ core (D.collar k)) →
          (collarDual (D.isCollarPair.1 k).1).1 _
            ((vertical (D.isCollarPair.1 k).1.continuous p 2 (-2)).trans δ) = 1) ∧
        ((∀ k, ∃ A B : Set X.Y, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
          (core (D.collar k))ᶜ ⊆ A ∪ B ∧ (∀ p r, r < 0 → D.collar k (p, r) ∈ A) ∧
          ∀ p r, 0 < r → D.collar k (p, r) ∈ B) → dualClasses D.tori = ⊥) :=
  ⟨dualClasses_torusExcision_eq_closure D,
    fun _ p δ hδ => collarDual_apply_crossing _ p δ hδ, dualClasses_torusExcision_eq_bot D⟩

open GaugeAnalysis.Excision in
/-- The group of the data of an excision is generated by the duals of the two tori, and the
perturbation of every datum is invariant under these. -/
theorem data_group_of_data {X X' : TwistedLink} (D : TorusExcision X X') (a : D.Data) :
    TorusExcision.Data.group D =
        AddSubgroup.closure (range fun k => collarDual (D.isCollarPair.1 k).1) ∧
      IsInvariantPerturbation
        (AddSubgroup.closure (range fun k => collarDual (D.isCollarPair.1 k).1))
        a.invariantPerturbation.1 :=
  ⟨dualClasses_torusExcision_eq_closure D,
    (dualClasses_torusExcision_eq_closure D : TorusExcision.Data.group D = _) ▸
      a.invariantPerturbation.2⟩

open GaugeAnalysis.ExcisionDataExample GaugeAnalysis.Excision TorusModel in
/-- There are data of an excision whose group sees both tori: for each there is a class of the
group that is one on a loop missing the other torus, the circle across it in its three-torus. -/
theorem exists_data_group_class :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X') (_ : D.Data),
      ∀ k : Fin 2, ∃ s ∈ TorusExcision.Data.group D, ∃ (x : X.Y) (γ : Path x x),
        (∀ t q, γ t ≠ D.collar k.rev (q, 0)) ∧ s.1 x γ = 1 := by
  refine ⟨_, _, sphereExample, ⟨upData, isAdapted_upData⟩, fun k => ?_⟩
  have h2 : Continuous fun a : ℝ =>
      (Sum.inl (point k 1 1 (Circle.exp a)) : pairSphereLink.Y) :=
    continuous_inl.comp ((contMDiff_copy k).continuous.comp
      (continuous_mk.comp (f := fun a => ((1 : Circle), (1 : Circle), Circle.exp a))
        (by fun_prop)))
  have e : Circle.exp (2 * Real.pi + heightAngle 2 0 (-2)) =
      Circle.exp (heightAngle 2 0 (-2)) := Circle.exp_eq_exp.2 ⟨1, by ring⟩
  let δ : Path (sphereExample.collar k ((1, 1), -2)) (sphereExample.collar k ((1, 1), 2)) :=
    ((Path.segment (2 * Real.pi + heightAngle 2 0 (-2)) (heightAngle 2 0 2)).map h2).cast
      (congrArg (fun u => (Sum.inl (point k 1 1 u) : pairSphereLink.Y)) e.symm) rfl
  refine ⟨collarDual (sphereExample.isCollarPair.1 k).1, ?_, _, _, ?_,
    collarDual_apply_crossing _ (1, 1) δ fun t => ?_⟩
  · rw [(data_group_of_data sphereExample ⟨upData, isAdapted_upData⟩).1]
    exact AddSubgroup.subset_closure (mem_range_self k)
  · intro t q hq
    have hk : ∃ p, (Sum.inl (copy k p) : pairSphereLink.Y) =
        Sum.inl (TorusModel.collar k.rev (q, 0)) := by
      have hmem : sphereExample.collar k.rev (q, 0) ∈ range _ := ⟨t, hq⟩
      rw [Path.trans_range] at hmem
      rcases hmem with ⟨r, hr⟩ | ⟨r, hr⟩ <;> exact ⟨_, hr⟩
    obtain ⟨p, hp⟩ := hk
    have := (copy_injective_iff.1 (Sum.inl_injective hp)).1
    fin_cases k <;> simp at this
  · rintro ⟨q, hq⟩
    have h := congrArg (fun y => (pairAngles y).2.2) (Sum.inl_injective hq)
    simp only [collar, point, pairAngles_copy, angles_mk, heightAngle, Real.arctan_zero,
      mul_zero, add_zero, Circle.exp_zero] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h.symm
    simp [Path.segment, Real.arctan_neg, AffineMap.lineMap_apply_module, smul_eq_mul] at hn
    have h1 := Real.arctan_lt_pi_div_two (2 : ℝ)
    have h0 : 0 < Real.arctan 2 := Real.arctan_pos.2 (by norm_num)
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    replace hn : (1 - (t : ℝ)) * (2 * Real.pi + -(2 * Real.arctan 2)) + t * (2 * Real.arctan 2) =
        n * (2 * Real.pi) := hn
    have hn0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at hn0 hn1
    omega

open GaugeAnalysis.ExcisionDataExample InstantonWeb in
/-- The excision of two three-tori next to the circle times the sphere has a product structure
for actual data, and the same structure is none for the data turned over on either three-torus,
nor for the data turned over on the circle times the sphere. -/
theorem product_field_example :
    ∃ (S : sphereExample.StandardCobordism) (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
      (g : BifoldMetric A) (J : ComplexField g), S.IsProductField J upData ∧
        (∀ k, ¬ S.IsProductField J (downData k)) ∧
        ¬ S.IsProductField J (pairSphereData pairUp (negField circleField)) :=
  GaugeAnalysis.ExcisionProductTop.exists_isProductField

open InstantonWeb in
/-- Whether a structure is a product one depends on the data. -/
theorem product_field_sees_data :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X') (S : D.StandardCobordism)
      (A : BifoldAtlas 4 (𝓡 4) S.W S.surface) (g : BifoldMetric A) (J : ComplexField g)
      (a a' : TwistedFloerData X (dualClasses D.tori)), S.IsProductField J a ∧ ¬ S.IsProductField J a' := by
  obtain ⟨S, A, g, J, h, -, h'⟩ := product_field_example
  exact ⟨_, _, _, S, A, g, J, _, _, h, h'⟩

open InstantonWeb TorusExcision.StandardCobordism.IsProductField in
/-- A structure that continues the field of actual data along the lines need not be a product
structure: it may tilt the tori over the rays out of the neck's layers. -/
theorem product_field_sees_core :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X') (S : D.StandardCobordism)
      (A : BifoldAtlas 4 (𝓡 4) S.W S.surface) (g : BifoldMetric A) (J : ComplexField g)
      (a : TwistedFloerData X (dualClasses D.tori)),
      IsCarriedAlong S.body D.tori J a.field ∧ ¬ S.IsProductField J a := by
  obtain ⟨S, A, g, J, h⟩ := GaugeAnalysis.ExcisionProductTop.exists_isCarriedAlong_not_isProductField
  exact ⟨_, _, _, S, A, g, J, _, h⟩

section TwistedTorus

open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas metric)
open GaugeAnalysis.TwistedTorus (dualCircle thirdTorus circleConnection flippedConnection torusTwisted
  torusUntwisted)

variable {hgood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 2}

/-- On the twisted three-torus the dual of a torus makes the two flat connections one generator up
to sign; for the trivial group neither generator is a multiple of the other. -/
theorem data_identifies
    (hfree : ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle)) :
    (∀ p q : (torusTwisted hgood hfree).OrientedPoint, p.connection = circleConnection →
      q.connection = flippedConnection →
        ∃ ε : ℤ, IsUnit ε ∧ SignedQuotient.point TwistedFloerData.SamePoint p =
          ε • SignedQuotient.point TwistedFloerData.SamePoint q) ∧
      ∀ p q : (torusUntwisted hgood hfree).OrientedPoint, p.connection = circleConnection →
        q.connection = flippedConnection → ∀ k : ℤ,
          SignedQuotient.point TwistedFloerData.SamePoint p ≠
            k • SignedQuotient.point TwistedFloerData.SamePoint q :=
  GaugeAnalysis.TwistedTorus.chain_twistedTorus hfree

/-- On the twisted torus every critical connection is in the class of the first flat one for the
dual of a torus, and neither group has a trajectory of index one. -/
def OnlyFlatClasses (hgood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 2)
    (hfree : ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle)) :
    Prop :=
  (∀ c : (torusTwisted hgood hfree).CriticalPoint,
    ∃ τ, IsTwistedIso (dualClasses thirdTorus) c.1 circleConnection τ) ∧
  (∀ r O s σ, ¬ TwistedFloerData.IsIncidence (a := torusTwisted hgood hfree) r O s σ) ∧
  ∀ r O s σ, ¬ TwistedFloerData.IsIncidence (a := torusUntwisted hgood hfree) r O s σ

/-- With the two classes the only critical ones and no trajectory of index one, the homology of
the twisted three-torus is cyclic and non-zero for the dual of a torus and not cyclic for the
trivial group. -/
theorem data_homology
    (hfree : ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle))
    (h : OnlyFlatClasses hgood hfree)
    (p : (torusTwisted hgood hfree).OrientedPoint) (hp : p.connection = circleConnection)
    (p₀ q₀ : (torusUntwisted hgood hfree).OrientedPoint)
    (hp₀ : p₀.connection = circleConnection)
    (hq₀ : q₀.connection = flippedConnection) :
    (IsAddCyclic (torusTwisted hgood hfree).homology ∧
      Nontrivial (torusTwisted hgood hfree).homology) ∧
      ¬ IsAddCyclic (torusUntwisted hgood hfree).homology :=
  GaugeAnalysis.TwistedTorus.homology_twistedTorus hfree h.1 p hp p₀ q₀ hp₀ hq₀ h.2.1 h.2.2

end TwistedTorus

end FarTopology.Excision.StandardCobordismSanity

end
