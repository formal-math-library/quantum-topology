/-
Tests for isotopic systems of curves.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.MarkedSurface.SimpleLoops
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported.Sanity
import Canon.Published2.CutSystem.Isotopy
import Canon.Surface.CutSystem
import Canon.Surface.MaximalCutSystem

/-!
# Tests for isotopic systems of curves

* Isotopy is an equivalence relation, and the numbering of the curves does not matter.
* For single curves it is ambient isotopy of subsets with compact support.
* Link: systems of curves that represent cut systems and are isotopic represent one
  `Surface.CutSystem`.
* A system of smooth circles that is isotopic to a maximal cut system is a maximal cut system.
* Example: parallel meridians of the torus are isotopic.
* Non-examples: a meridian and a longitude of the torus; two disjoint parallel meridians and the
  same meridian listed twice, although each curve of the first system is isotopic to each of the
  second.
-/

namespace Published2.CutSystemIsotopySanity

open AmbientIsotopy CutSystem Function Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι κ μ : Type*}

/-! ### An equivalence relation -/

/-- Every system of curves is isotopic to itself. -/
theorem refl (C : ι → Set S) : IsIsotopic J C C :=
  ⟨.refl J S, .refl ι, ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => image_id _⟩

/-- Isotopies may be run backwards. -/
theorem symm {C : ι → Set S} {D : κ → Set S} (h : IsIsotopic J C D) : IsIsotopic J D C := by
  obtain ⟨F, σ, ⟨K, hKU, hK, hF⟩, h⟩ := h
  refine ⟨F.symm, σ.symm, ⟨K, hKU, hK, fun t x hx => ?_⟩, fun j => ?_⟩
  · conv_lhs => rw [← hF t x hx]
    exact (F.stage t).symm_apply_apply x
  · rw [← σ.apply_symm_apply j, ← h, image_image, σ.symm_apply_apply]
    exact (image_congr fun x _ => (F.stage 1).symm_apply_apply x).trans (image_id' _)

/-- Isotopies may be composed. -/
theorem trans {C : ι → Set S} {D : κ → Set S} {D' : μ → Set S} (h : IsIsotopic J C D)
    (h' : IsIsotopic J D D') : IsIsotopic J C D' := by
  obtain ⟨F, σ, ⟨K, hKU, hK, hF⟩, h⟩ := h
  obtain ⟨G, τ, ⟨L, hLU, hL, hG⟩, h'⟩ := h'
  have hs (t x) : (F.trans G).stage t x = G.stage t (F.stage t x) :=
    congrArg (fun p => (G.track p).2) (F.track_apply t x)
  refine ⟨F.trans G, σ.trans τ, ⟨K ∪ L, union_subset hKU hLU, hK.union hL, fun t x hx => ?_⟩,
    fun i => ?_⟩
  · rw [hs, hF t x fun h => hx (.inl h), hG t x fun h => hx (.inr h)]
  · rw [Equiv.trans_apply, ← h', ← h, image_image]
    exact image_congr fun x _ => hs 1 x

/-- The curves are not numbered: a system with its curves in another order is isotopic to it. -/
theorem comp_equiv (σ : κ ≃ ι) (C : ι → Set S) : IsIsotopic J (C ∘ σ) C :=
  ⟨.refl J S, σ, ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => image_id _⟩

/-- Isotopic systems have the same number of curves. -/
theorem card_eq [Fintype ι] [Fintype κ] {C : ι → Set S} {D : κ → Set S} (h : IsIsotopic J C D) :
    Fintype.card ι = Fintype.card κ :=
  let ⟨_, σ, _⟩ := h
  Fintype.card_congr σ

/-- For systems of one curve it is ambient isotopy of subsets. -/
theorem single_iff (A B : Set S) :
    IsIsotopic J (fun _ : Unit => A) (fun _ : Unit => B) ↔ SetIsotopicIn J univ A B :=
  ⟨fun ⟨F, _, hF, h⟩ => ⟨F, hF, h ()⟩, fun ⟨F, hF, h⟩ => ⟨F, .refl _, hF, fun _ => h⟩⟩

/-! ### Links with the library -/

/-- An ambient isotopy with compact support gives an isotopy with compact support in the topological
sense of `Surface.IsotopicWithCompactSupport`. -/
theorem isotopicWithCompactSupport {F : AmbientIsotopy J S} (hF : F.IsCompactlySupportedIn univ)
    (A : Set S) : Surface.IsotopicWithCompactSupport A (F.stage 1 '' A) := by
  obtain ⟨K, -, hK, hF⟩ := hF
  refine ⟨fun t => (F.stage t).toHomeomorph, ?_, ?_, ⟨K, hK, fun t => hF t⟩, rfl⟩
  · exact continuous_snd.comp (F.track.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · ext x
    exact congrArg Prod.snd (F.track_zero x)

/-- Link.  Isotopic systems of curves that represent cut systems of a surface represent the same
cut system. -/
theorem cutSystem_eq {g : ℕ} {s t : Surface.CutSystem S g} {c : ι → Set S} {d : κ → Set S}
    (hc : ∀ i, Surface.IsSimpleClosedCurve (c i)) (hd : ∀ j, Surface.IsSimpleClosedCurve (d j))
    (hs : s.curves = range fun i => .mk (c i) (hc i))
    (ht : t.curves = range fun j => .mk (d j) (hd j)) (h : IsIsotopic J c d) : s = t := by
  obtain ⟨F, σ, hF, h⟩ := h
  refine Surface.CutSystem.ext ?_
  rw [hs, ht, ← σ.surjective.range_comp]
  refine congrArg range (funext fun i => Surface.CurveClass.mk_eq_mk_iff.2 ?_)
  rw [← h]
  exact isotopicWithCompactSupport hF _

/-- A system of smooth circles that is isotopic to a maximal cut system is a maximal cut system. -/
theorem isMaximalCutSystem [IsManifold J ∞ S] {γ : ι → Circle → S} {δ : κ → Circle → S}
    (hγ : Surface.IsMaximalCutSystem J γ)
    (hδ : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (δ j))
    (h : IsIsotopic J (fun i => range (γ i)) fun j => range (δ j)) :
    Surface.IsMaximalCutSystem J δ := by
  obtain ⟨F, σ, -, h⟩ := h
  obtain ⟨-, h1, h2, h3⟩ := hγ
  let φ : S ≃ₜ S := (F.stage 1).toHomeomorph
  have hr (j) : range (δ j) = φ '' range (γ (σ.symm j)) :=
    ((h (σ.symm j)).trans (congrArg (fun j => range (δ j)) (σ.apply_symm_apply j))).symm
  have hU : ⋃ j, range (δ j) = φ '' ⋃ i, range (γ i) := by
    simp only [hr, ← image_iUnion]
    rw [σ.symm.surjective.iUnion_comp fun i => range (γ i)]
  refine ⟨hδ, fun i j hij => ?_, ?_, fun ε hε hd hcon => ?_⟩
  · simp only [onFun, hr]
    exact (disjoint_image_iff φ.injective).2 (h1 (σ.symm.injective.ne hij))
  · rw [hU, ← φ.image_compl]
    exact h2.image φ φ.continuous.continuousOn
  · have he : range ((F.stage 1).symm ∘ ε) = φ.symm '' range ε := range_comp _ _
    have hb : φ.symm '' ⋃ j, range (δ j) = ⋃ i, range (γ i) := by
      rw [hU]
      exact φ.toEquiv.symm_image_image _
    refine h3 _ (hε.diffeomorph_comp (F.stage 1).symm) ?_ ?_
    · rw [he, ← hb]
      exact (disjoint_image_iff φ.symm.injective).2 hd
    · rw [he, ← hb, ← image_union, ← φ.symm.image_compl]
      exact hcon.image φ.symm φ.symm.continuous.continuousOn

/-! ### The torus -/

/-- Turning the second factor of the torus by the angle `a t` is smooth in the time `t` and the
point. -/
theorem contMDiff_turn (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
      fun p : ℝ × Circle × Circle => (p.1, p.2.1, Circle.exp (a * p.1) * p.2.2) :=
  contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
    ((contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).mul
      (contMDiff_snd.comp contMDiff_snd)))

/-- The ambient isotopy of the torus that turns the second factor by the angle `π t`. -/
noncomputable def turn : AmbientIsotopy ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  track :=
    { toFun := fun p => (p.1, p.2.1, Circle.exp (Real.pi * p.1) * p.2.2)
      invFun := fun p => (p.1, p.2.1, Circle.exp (-Real.pi * p.1) * p.2.2)
      left_inv := fun p => by simp [Circle.exp_neg]
      right_inv := fun p => by simp [Circle.exp_neg]
      contMDiff_toFun := contMDiff_turn _
      contMDiff_invFun := contMDiff_turn _ }
  fst_track _ := rfl
  track_zero x := by
    change ((0 : ℝ), x.1, Circle.exp (Real.pi * 0) * x.2) = (0, x)
    simp

/-- The meridian of the torus at the height `w`. -/
def meridian (w : Circle) : Set (Circle × Circle) := {q | q.2 = w}

/-- Example.  Two parallel meridians of the torus are isotopic, as systems of one curve. -/
theorem meridian_one_neg_one :
    IsIsotopic ((𝓡 1).prod (𝓡 1)) (fun _ : Unit => meridian 1) fun _ : Unit => meridian (-1) := by
  refine ⟨turn, .refl _, ⟨univ, subset_rfl, isCompact_univ, fun _ _ h => (h trivial).elim⟩,
    fun _ => ?_⟩
  have hs (q : Circle × Circle) : turn.stage 1 q = (q.1, -q.2) := by
    change (q.1, Circle.exp (Real.pi * 1) * q.2) = _
    rw [mul_one]
    refine Prod.ext rfl (Circle.ext ?_)
    simp [Circle.coe_exp]
  ext q
  constructor
  · rintro ⟨x, hx : x.2 = 1, rfl⟩
    change (turn.stage 1 x).2 = -1
    rw [hs, hx]
  · intro (hq : q.2 = -1)
    exact ⟨(q.1, 1), rfl, (hs _).trans (Prod.ext rfl hq.symm)⟩

/-- Non-example.  A meridian and a longitude of the torus are not isotopic. -/
theorem not_meridian_longitude :
    ¬ IsIsotopic ((𝓡 1).prod (𝓡 1)) (fun _ : Unit => meridian 1) fun _ : Unit =>
      {q : Circle × Circle | q.1 = 1} := by
  rintro ⟨F, σ, hF, h⟩
  obtain ⟨f, hf, hf0, -, h1⟩ := isotopicWithCompactSupport hF (meridian 1)
  exact MarkedSurface.not_ambientIsotopic_torus_axes
    ⟨f, hf, hf0, fun _ _ hx => hx.elim, h1.trans (h ())⟩

/-- Non-example.  One isotopy moves all curves: two disjoint parallel meridians of the torus are not
isotopic to a meridian that is listed twice, although each curve of the first system is isotopic to
each curve of the second. -/
theorem not_meridians_twice :
    (∀ i : Fin 2, IsIsotopic ((𝓡 1).prod (𝓡 1)) (fun _ : Unit => meridian (![1, -1] i))
      fun _ : Unit => meridian 1) ∧
      ¬ IsIsotopic ((𝓡 1).prod (𝓡 1)) (fun i : Fin 2 => meridian (![1, -1] i))
        fun _ : Fin 2 => meridian 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [refl _, symm meridian_one_neg_one]
  · rintro ⟨F, σ, -, h⟩
    have h01 : meridian 1 = meridian (-1) :=
      (F.stage 1).injective.image_injective ((h 0).trans (h 1).symm)
    have h2 : ((1, 1) : Circle × Circle) ∈ meridian (-1) := h01 ▸ rfl
    have h3 := congrArg (fun z : Circle => (z : ℂ)) (h2 : (1 : Circle) = -1)
    norm_num at h3

end Published2.CutSystemIsotopySanity
