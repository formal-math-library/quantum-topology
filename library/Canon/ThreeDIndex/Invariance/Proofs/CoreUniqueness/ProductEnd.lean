/-
Collars of the end of the product of a torus and a line.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.Homeomorph
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Mathlib.Analysis.Convex.Contractible

/-!
# Collars of the end of a torus times a line

An open embedding of `T² × ℝ` in itself that is a collar of the upper end, in the sense that its
upper parts are closed, lie arbitrarily high and swallow every high enough level, is the product
collar up to a homeomorphism fixed on the lower half. The region between a level and a level of
the collar retracts from the upper half, so both of its ends carry its group; it is irreducible as
it lies in an irreducible space, and product recognition makes it a product.

## Main results

* `SpineCalculus.exists_markedSurface_torus`: the torus as a surface without marked points.
* `SpineCalculus.IsEndCollar.exists_homeomorph`: the straightening of a collar of the end.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval Manifold

namespace SpineCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane and the line as space, with the coordinate of the line first. -/
def lineFirst : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.2, p.1 0, p.1 1]
  invFun v := (!₂[v 1, v 2], v 0)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Round every point of the torus times the line there is a chart in space whose first coordinate
is a given function of the coordinate of the line. -/
theorem exists_chart_height (h : ℝ ≃ₜ ℝ) (p : (Circle × Circle) × ℝ) :
    ∃ e : OpenPartialHomeomorph ((Circle × Circle) × ℝ) (EuclideanSpace ℝ (Fin 3)),
      p ∈ e.source ∧ ∀ q ∈ e.source, e q 0 = h q.2 := by
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_circle_prod_circle p.1
  refine ⟨(φ.prod h.toOpenPartialHomeomorph).trans lineFirst.toOpenPartialHomeomorph,
    by simp [hφ], fun q _ => ?_⟩
  simp [lineFirst]

/-- The torus is a compact surface without boundary and without marked points. -/
theorem exists_markedSurface_torus :
    ∃ (P : MarkedSurface) (_ : P.carrier ≃ₜ Circle × Circle), P.boundary = ∅ := by
  have hint : manifoldInterior 2 (Circle × Circle) = univ :=
    eq_univ_of_forall TopManifold.exists_chart_circle_prod_circle
  let R := Empty × Circle
  let κ : R × ℝ → Circle × Circle := fun q => isEmptyElim q.1.1
  have hκ : IsOpenEmbedding κ :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, fun q => isEmptyElim q.1.1⟩, range_eq_empty κ ▸ isOpen_empty⟩
  have hc : RimCollar κ (univ : Set (Circle × Circle)) :=
    ⟨hκ, fun q => isEmptyElim q.1.1, fun y _ => .inl (by simp)⟩
  have hor : IsOrientableManifold 2 (Circle × Circle) :=
    isOrientableManifold_two_of_prod_real
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint)
      isOrientableManifold_torusLine
  obtain ⟨P, Φ, hΦ⟩ := hc.exists_markedSurface (hasPlaneCharts_of_manifoldInterior_eq_univ hint)
    hor (Homeomorph.refl R) isCompact_univ univ_nonempty
  refine ⟨P, Φ.trans (Homeomorph.Set.univ _), eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨p, -⟩ := (hΦ x).1 hx
  exact isEmptyElim p.1

/-- The group of the torus is not trivial. -/
theorem nontrivial_fundamentalGroup_torus (z : Circle × Circle) :
    Nontrivial (FundamentalGroup (Circle × Circle) z) :=
  (FundamentalGroup.torusEquiv z.1 z.2).toEquiv.nontrivial

/-- A torus in the torus times the line whose projection to the torus is a homotopy equivalence
lies in no embedded ball. -/
theorem not_range_subset_ball (e : ContinuousMap.HomotopyEquiv (Circle × Circle) (Circle × Circle))
    (j : C(Circle × Circle, (Circle × Circle) × ℝ)) (hj : ∀ z, (j z).1 = e.toFun z)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → (Circle × Circle) × ℝ} (hf : IsEmbedding f) :
    ¬ range j ⊆ range f := by
  intro hsub
  have := Convex.contractibleSpace (convex_closedBall (0 : E3) 1) ⟨0, by simp⟩
  let j' : C(Circle × Circle, closedBall (0 : E3) 1) :=
    ⟨fun z => hf.toHomeomorph.symm ⟨j z, hsub (mem_range_self z)⟩,
      hf.toHomeomorph.symm.continuous.comp (j.continuous.subtype_mk _)⟩
  let π : C(closedBall (0 : E3) 1, Circle × Circle) :=
    ⟨fun x => (f x).1, continuous_fst.comp hf.continuous⟩
  have hcomp : π.comp j' = e.toFun := by
    ext1 z
    show (f (hf.toHomeomorph.symm ⟨j z, _⟩)).1 = _
    rw [← hj z]
    exact congrArg (fun w : range f => w.1.1) (hf.toHomeomorph.apply_symm_apply _)
  have h := FundamentalGroup.map_bijective_of_homotopyEquiv e (1, 1)
  have := nontrivial_fundamentalGroup_torus (1, 1)
  rw [← hcomp] at h
  obtain ⟨α, β, hαβ⟩ := exists_pair_ne (FundamentalGroup (Circle × Circle) (1, 1))
  refine hαβ (h.1 ?_)
  induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction β using Path.Homotopic.Quotient.ind with | mk b => ?_
  exact Quotient.sound
    ((SimplyConnectedSpace.paths_homotopic (a.map j'.continuous) (b.map j'.continuous)).map π)

/-- A collar of the upper end of the torus times the line: an open embedding whose upper parts
are closed, lie high, and contain every high enough level. -/
structure IsEndCollar (c : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) : Prop where
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding c
  /-- Its upper parts are closed. -/
  isClosed_image : ∀ s : ℝ, IsClosed (c '' {q | s ≤ q.2})
  /-- Each upper part contains all high enough levels. -/
  exists_deep : ∀ s : ℝ, ∃ R : ℝ, ∀ p : (Circle × Circle) × ℝ,
    R ≤ p.2 → p ∈ c '' {q | s ≤ q.2}
  /-- Thin enough collars are high. -/
  exists_thin : ∀ R : ℝ, ∃ s : ℝ, ∀ q : (Circle × Circle) × ℝ, s ≤ q.2 → R ≤ (c q).2

namespace IsEndCollar

variable {c : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ}

/-- A collar of the end is the product collar up to a homeomorphism fixed on the lower half: the
levels from one on are carried to the levels of the collar. -/
theorem exists_homeomorph (hc : IsEndCollar c) :
    ∃ (Ψ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ) (g : Circle × Circle ≃ₜ Circle × Circle)
      (s₁ : ℝ), (∀ p, p.2 ≤ 0 → Ψ p = p) ∧ ∀ z t, 1 ≤ t → Ψ (z, t) = c (g z, s₁ + (t - 1)) := by
  classical
  choose ec hec hec' using fun p : (Circle × Circle) × ℝ =>
    exists_chart_height (Homeomorph.refl ℝ) p
  let _ : ChartedSpace E3 ((Circle × Circle) × ℝ) :=
    { atlas := range ec, chartAt := ec, mem_chart_source := hec, chart_mem_atlas := mem_range_self }
  obtain ⟨s₁, hs₁⟩ := hc.exists_thin 1
  let e := hc.isOpenEmbedding.toOpenPartialHomeomorph c
  have hes : ∀ q, e.symm (c q) = q := fun q => e.left_inv (x := q) (by simp [e])
  have hinj := hc.isOpenEmbedding.injective
  set C : Set ((Circle × Circle) × ℝ) := c '' {q | s₁ ≤ q.2} with hC
  set C₀ : Set ((Circle × Circle) × ℝ) := c '' {q | s₁ < q.2} with hC₀
  have hC₀o : IsOpen C₀ :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hC1 : ∀ p ∈ C, 1 ≤ p.2 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hs₁ q hq
  have hlev : ∀ z, c (z, s₁) ∈ C ∧ c (z, s₁) ∉ C₀ := fun z =>
    ⟨mem_image_of_mem c (show (z, s₁) ∈ {q | s₁ ≤ q.2} from le_refl s₁), fun ⟨q, hq, hqz⟩ => by
      obtain rfl := hinj hqz
      exact lt_irrefl s₁ hq⟩
  have hCC₀ : ∀ p ∈ C, p ∉ C₀ → ∃ z, c (z, s₁) = p := by
    rintro _ ⟨⟨z, s⟩, hs, rfl⟩ hn
    exact ⟨z, by rw [show s₁ = s from (hs : s₁ ≤ s).antisymm
      (not_lt.1 fun hlt => hn (mem_image_of_mem c hlt))]⟩
  set U : Set ((Circle × Circle) × ℝ) := {p | 0 < p.2} \ C with hU
  set W : Set ((Circle × Circle) × ℝ) := {p | 0 ≤ p.2} \ C₀ with hW
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter (hc.isClosed_image s₁).isOpen_compl
  have hWc : IsClosed W :=
    (isClosed_le continuous_const continuous_snd).inter hC₀o.isClosed_compl
  have hcl : closure U = W := by
    refine subset_antisymm (closure_minimal (fun p hp => ⟨(show 0 < p.2 from hp.1).le,
      fun h => hp.2 (image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) h)⟩) hWc)
      fun p hp => ?_
    by_cases hpC : p ∈ C
    · obtain ⟨z, rfl⟩ := hCC₀ p hpC hp.2
      have hc' : Continuous fun s : ℝ => c (z, s) :=
        hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_right z)
      refine mem_closure_of_tendsto (f := fun s : ℝ => c (z, s)) (b := 𝓝[<] s₁)
        ((hc'.tendsto s₁).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds (((isOpen_lt continuous_const continuous_snd).preimage
        hc').mem_nhds (show (0 : ℝ) < (c (z, s₁)).2 by linarith [hC1 _ hpC])),
        self_mem_nhdsWithin] with s hs0 hs
      refine ⟨hs0, fun ⟨q, hq, hqs⟩ => ?_⟩
      obtain rfl := hinj hqs
      exact absurd (show s₁ ≤ s from hq) (not_le.2 hs)
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ p.2 from hp.1) with h0 | h0
      · have ht : Tendsto (fun t : ℝ => (p.1, t)) (𝓝[>] 0) (𝓝 p) :=
          ((Continuous.prodMk_right p.1).tendsto' 0 p (Prod.ext rfl h0)).mono_left
            nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
          with t ht1 ht0
        exact ⟨ht0, fun h => absurd (hC1 _ h) (not_le.2 ht1)⟩
      · exact subset_closure ⟨h0, hpC⟩
  have hfr : frontier U = {p | p.2 = 0} ∪ range fun z => c (z, s₁) := by
    rw [hUo.frontier_eq, hcl]
    ext p
    constructor
    · rintro ⟨⟨hp0, hpC₀⟩, hpU⟩
      by_cases hpC : p ∈ C
      · exact .inr (hCC₀ p hpC hpC₀)
      · exact .inl (le_antisymm (not_lt.1 fun h => hpU ⟨h, hpC⟩) hp0)
    · rintro (hp | ⟨z, rfl⟩)
      · refine ⟨⟨(hp.ge :), fun h => ?_⟩, fun h => lt_irrefl (0 : ℝ) (hp ▸ h.1)⟩
        have := hC1 p (image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) h)
        linarith [show p.2 = 0 from hp]
      · exact ⟨⟨show (0 : ℝ) ≤ _ by linarith [hC1 _ (hlev z).1], (hlev z).2⟩,
          fun h => h.2 (hlev z).1⟩
  have hflat : IsFlatSide U := by
    refine ⟨hUo, fun p hp => ?_⟩
    rw [hfr] at hp
    rcases hp with hp | ⟨z, rfl⟩
    · obtain ⟨φ, hφ, hφ'⟩ := exists_chart_height (Homeomorph.refl ℝ) p
      refine ⟨φ.restrOpen {q | q.2 < 1} (isOpen_lt continuous_snd continuous_const),
        ⟨hφ, show p.2 < 1 by linarith [show p.2 = 0 from hp]⟩, fun y hy => ?_⟩
      show y ∈ U ↔ 0 < φ y 0
      rw [hφ' y hy.1]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd (hC1 y h') (not_le.2 hy.2)⟩⟩
    · obtain ⟨φ, hφ, hφ'⟩ := exists_chart_height (Homeomorph.subLeft s₁) (z, s₁)
      refine ⟨(e.symm.trans φ).restrOpen {q | 0 < q.2} (isOpen_lt continuous_const continuous_snd),
        ⟨⟨by simp [e], by show e.symm (c (z, s₁)) ∈ φ.source; rw [hes]; exact hφ⟩,
          show (0 : ℝ) < _ by linarith [hC1 _ (hlev z).1]⟩, fun y hy => ?_⟩
      obtain ⟨q, rfl⟩ : y ∈ range c := by simpa [e] using hy.1.1
      have hq : q ∈ φ.source := by
        have h' : e.symm (c q) ∈ φ.source := hy.1.2
        rwa [hes] at h'
      show c q ∈ U ↔ 0 < φ (e.symm (c q)) 0
      rw [hes, hφ' q hq]
      show _ ↔ 0 < s₁ - q.2
      rw [sub_pos]
      exact ⟨fun h => not_le.1 fun hle => h.2 (mem_image_of_mem c hle),
        fun h => ⟨hy.2, fun ⟨q', hq', he⟩ => absurd (hinj he ▸ hq' : s₁ ≤ q.2) (not_le.2 h)⟩⟩
  -- the retraction of the space on the region
  let ρ : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun p =>
    if p ∈ C then c ((e.symm p).1, s₁) else (p.1, max p.2 0)
  have hρC : ∀ q, s₁ ≤ q.2 → ρ (c q) = c (q.1, s₁) := fun q hq => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem c hq), hes]
  have hρn : ∀ p, p ∉ C₀ → ρ p = (p.1, max p.2 0) := fun p hp => by
    by_cases hpC : p ∈ C
    · obtain ⟨z, rfl⟩ := hCC₀ p hpC hp
      rw [hρC (z, s₁) le_rfl, max_eq_left (by linarith [hC1 _ hpC])]
    · exact if_neg hpC
  have hρW : ∀ p, ρ p ∈ W := fun p => by
    by_cases hpC : p ∈ C
    · obtain ⟨q, hq, rfl⟩ := hpC
      rw [hρC q hq]
      exact ⟨show (0 : ℝ) ≤ _ by linarith [hC1 _ (hlev q.1).1], (hlev q.1).2⟩
    · rw [show ρ p = (p.1, max p.2 0) from if_neg hpC]
      refine ⟨show (0 : ℝ) ≤ max p.2 0 from le_max_right _ _, fun h => ?_⟩
      have hC' : (p.1, max p.2 0) ∈ C :=
        image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) h
      have : max p.2 0 = p.2 := by
        rcases le_total p.2 0 with h' | h'
        · linarith [hC1 _ hC', max_eq_right h']
        · exact max_eq_left h'
      rw [this] at hC'
      exact hpC hC'
  have hρid : ∀ p ∈ W, ρ p = p := fun p hp => by
    rw [hρn p hp.2, max_eq_left (show (0 : ℝ) ≤ p.2 from hp.1)]
  have hρc : Continuous ρ := by
    rw [← continuousOn_univ]
    have h1 : ContinuousOn ρ C := by
      refine ContinuousOn.congr (f := fun p => c ((e.symm p).1, s₁)) ?_ fun p hp => if_pos hp
      refine hc.isOpenEmbedding.continuous.comp_continuousOn
        ((continuous_fst.comp_continuousOn (e.continuousOn_symm.mono ?_)).prodMk continuousOn_const)
      rintro _ ⟨q, -, rfl⟩
      simp [e]
    have h2 : ContinuousOn ρ C₀ᶜ :=
      ((continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousOn).congr
        fun p hp => hρn p hp
    refine (h1.union_of_isClosed h2 (hc.isClosed_image s₁) hC₀o.isClosed_compl).mono fun p _ => ?_
    by_cases hp : p ∈ C₀
    · exact .inl (image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) hp)
    · exact .inr hp
  -- the region
  let ρW : C((Circle × Circle) × ℝ, W) := ⟨fun p => ⟨ρ p, hρW p⟩, hρc.subtype_mk _⟩
  have hρWid : ∀ w : W, ρW w = w := fun w => Subtype.ext (hρid w w.2)
  let r : C(W, Circle × Circle) := ⟨fun w => w.1.1, by fun_prop⟩
  let i₀ : C(Circle × Circle, W) :=
    ⟨fun z => ⟨(z, 0), (le_refl (0 : ℝ) :), fun h => by
      linarith [hC1 _ (image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) h)]⟩, by fun_prop⟩
  let i₁ : C(Circle × Circle, W) :=
    ⟨fun z => ⟨c (z, s₁), show (0 : ℝ) ≤ _ by linarith [hC1 _ (hlev z).1], (hlev z).2⟩,
      (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_left s₁)).subtype_mk _⟩
  have hflow : (i₀.comp r).Homotopic (ContinuousMap.id W) := ⟨{
    toFun := fun x => ρW (x.2.1.1, (x.1 : ℝ) * x.2.1.2)
    continuous_toFun := ρW.continuous.comp (by fun_prop)
    map_zero_left := fun w => Subtype.ext (by
      show ρ (w.1.1, (0 : ℝ) * w.1.2) = _
      rw [zero_mul]
      exact hρid _ (i₀ w.1.1).2)
    map_one_left := fun w => by
      show ρW (w.1.1, (1 : ℝ) * w.1.2) = w
      rw [one_mul]
      exact hρWid w }⟩
  -- the two ends carry the group
  obtain ⟨R, hR⟩ := hc.exists_deep s₁
  obtain ⟨s', hs'⟩ := hc.exists_thin R
  have hrange : ∀ p : (Circle × Circle) × ℝ, R ≤ p.2 → p ∈ e.target := fun p hp => by
    obtain ⟨q, -, rfl⟩ := hR p hp
    simp [e]
  let back : C(Circle × Circle, Circle × Circle) :=
    ⟨fun z => (e.symm (z, R)).1, continuous_fst.comp (e.continuousOn_symm.comp_continuous
      (Continuous.prodMk_left R) fun z => hrange _ le_rfl)⟩
  let q₁ : C(Circle × Circle, Circle × Circle) := r.comp i₁
  let q₂ : C(Circle × Circle, Circle × Circle) :=
    ⟨fun z => (c (z, s')).1,
      continuous_fst.comp (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_left s'))⟩
  have h12 : q₁.Homotopic q₂ := ⟨{
    toFun := fun x => (c (x.2, (1 - (x.1 : ℝ)) * s₁ + (x.1 : ℝ) * s')).1
    continuous_toFun := continuous_fst.comp (hc.isOpenEmbedding.continuous.comp (by fun_prop))
    map_zero_left := fun z => by simp [q₁, r, i₁]
    map_one_left := fun z => by simp [q₂] }⟩
  have hleft : (back.comp q₁).Homotopic (ContinuousMap.id _) := by
    refine ((ContinuousMap.Homotopic.refl back).comp h12).trans ?_
    have hh : ∀ x : I × (Circle × Circle),
        R ≤ (1 - (x.1 : ℝ)) * R + (x.1 : ℝ) * (c (x.2, s')).2 := fun x => by
      nlinarith [x.1.2.1, hs' (x.2, s') le_rfl]
    have hcs : Continuous fun x : I × (Circle × Circle) => c (x.2, s') :=
      hc.isOpenEmbedding.continuous.comp (by fun_prop)
    exact ⟨{
      toFun := fun x => (e.symm ((c (x.2, s')).1,
        (1 - (x.1 : ℝ)) * R + (x.1 : ℝ) * (c (x.2, s')).2)).1
      continuous_toFun := continuous_fst.comp (e.continuousOn_symm.comp_continuous
        ((continuous_fst.comp hcs).prodMk (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp hcs))))
        fun x => hrange _ (hh x))
      map_zero_left := fun z => by simp [back, q₂]
      map_one_left := fun z => by simp [hes] }⟩
  have hright : (q₁.comp back).Homotopic (ContinuousMap.id _) := by
    have hes' : Continuous fun z : Circle × Circle => e.symm (z, R) :=
      e.continuousOn_symm.comp_continuous (Continuous.prodMk_left R) fun z => hrange _ le_rfl
    exact ⟨{
      toFun := fun x => (c ((e.symm (x.2, R)).1,
        (1 - (x.1 : ℝ)) * s₁ + (x.1 : ℝ) * (e.symm (x.2, R)).2)).1
      continuous_toFun := continuous_fst.comp (hc.isOpenEmbedding.continuous.comp
        ((continuous_fst.comp (hes'.comp continuous_snd)).prodMk (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_snd.comp (hes'.comp continuous_snd))))))
      map_zero_left := fun z => by simp [q₁, back, r, i₁]
      map_one_left := fun z => by
        obtain ⟨q, -, hq⟩ := hR (z, R) le_rfl
        simp [← hq, hes]
        rw [hq] }⟩
  let he₀ : ContinuousMap.HomotopyEquiv (Circle × Circle) W :=
    { toFun := i₀, invFun := r, left_inv := by exact ContinuousMap.Homotopic.refl _
      right_inv := hflow }
  let he₁ : ContinuousMap.HomotopyEquiv (Circle × Circle) W :=
    { toFun := i₁, invFun := back.comp r, left_inv := hleft
      right_inv := by
        refine (((ContinuousMap.Homotopic.refl i₁).comp
          (ContinuousMap.Homotopic.refl (back.comp r)))).trans ?_
        exact ((hflow.symm.comp (ContinuousMap.Homotopic.refl (i₁.comp (back.comp r)))).trans
          ((ContinuousMap.Homotopic.refl i₀).comp
            (hright.comp (ContinuousMap.Homotopic.refl r)))).trans hflow }
  let heq : ContinuousMap.HomotopyEquiv (Circle × Circle) (Circle × Circle) :=
    { toFun := q₁, invFun := back, left_inv := hleft, right_inv := hright }
  -- the region is compact, connected, orientable and irreducible
  obtain ⟨R', hR'⟩ := hc.exists_deep (s₁ + 1)
  have hWR : W ⊆ univ ×ˢ Icc 0 R' := fun p hp => ⟨trivial, hp.1, not_lt.1 fun h => hp.2
    (image_mono (fun q hq => show s₁ < q.2 by linarith [show s₁ + 1 ≤ q.2 from hq]) (hR' p h.le))⟩
  have : CompactSpace W := isCompact_iff_compactSpace.1
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset hWc hWR)
  have : ConnectedSpace (Circle × Circle) :=
    (Circle.exp_surjective.prodMap Circle.exp_surjective).connectedSpace
      (Circle.exp.continuous.prodMap Circle.exp.continuous)
  have : ConnectedSpace W :=
    (show Surjective ρW from fun w => ⟨w, hρWid w⟩).connectedSpace ρW.continuous
  have hne : U.Nonempty := by
    refine ⟨((1, 1), 1 / 2), show (0 : ℝ) < 1 / 2 by norm_num, fun h => ?_⟩
    linarith [show (1 : ℝ) ≤ 1 / 2 from hC1 _ h]
  have hWo : IsOrientableManifold 3 W :=
    hcl ▸ hflat.isOrientableManifold hne isOrientableManifold_torusLine
  have hWi : Canon.IsIrreducible W := hcl ▸ hflat.isIrreducible isOpen_univ
    (isIrreducible_torusLine.of_homeomorph (Homeomorph.Set.univ _).symm) (subset_univ _)
    fun y hy f hf _ hsub => by
      rw [hfr] at hy
      have key : ∀ (e' : ContinuousMap.HomotopyEquiv (Circle × Circle) (Circle × Circle))
          (j : C(Circle × Circle, (Circle × Circle) × ℝ)), (∀ z, (j z).1 = e'.toFun z) →
          y ∈ range j → range j ⊆ frontier U → False := fun e' j hj hyj hjf =>
        not_range_subset_ball e' j hj hf
          (((isPreconnected_range j.continuous).subset_connectedComponentIn hyj hjf).trans hsub)
      rcases hy with hy | ⟨z, rfl⟩
      · exact key (Homeomorph.refl _).toHomotopyEquiv ⟨fun z => (z, 0), by fun_prop⟩
          (fun z => rfl) ⟨y.1, Prod.ext rfl (hy : y.2 = 0).symm⟩ (by
            rintro _ ⟨z, rfl⟩
            exact hfr ▸ .inl rfl)
      · exact key heq ⟨fun z => c (z, s₁),
          hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_left s₁)⟩ (fun z => rfl)
          ⟨z, rfl⟩ (by rintro _ ⟨w, rfl⟩; exact hfr ▸ .inr ⟨w, rfl⟩)
  have hbd : manifoldBoundary 3 W = range i₀ ∪ range i₁ := by
    have hb : manifoldBoundary 3 (closure U) = Subtype.val ⁻¹' frontier U :=
      hflat.manifoldBoundary_eq
    rw [← image_manifoldBoundary (Homeomorph.setCongr hcl), hb, hfr]
    ext w
    constructor
    · rintro ⟨v, hv | ⟨z, hz⟩, rfl⟩
      · exact .inl ⟨v.1.1, Subtype.ext (Prod.ext rfl (hv : v.1.2 = 0).symm)⟩
      · exact .inr ⟨z, Subtype.ext hz⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;>
        refine ⟨(Homeomorph.setCongr hcl).symm _, ?_,
          (Homeomorph.setCongr hcl).apply_symm_apply _⟩
      · exact .inl rfl
      · exact .inr ⟨z, rfl⟩
  -- the region is a product
  obtain ⟨P, Φ, hP⟩ := exists_markedSurface_torus
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hPe : IsEmpty P.boundary := by rw [hP]; infer_instance
  let side : C(P.boundary × I, W) := ⟨fun x => isEmptyElim x.1, by
    exact continuous_of_const fun x => isEmptyElim x.1⟩
  have hπ : ∀ (i : C(Circle × Circle, W)) (e' : ContinuousMap.HomotopyEquiv (Circle × Circle) W),
      e'.toFun = i → ∀ x, Bijective (FundamentalGroup.map
        (i.comp (Φ : C(P.carrier, Circle × Circle))) x) := by
    rintro i e' rfl x
    exact FundamentalGroup.map_bijective_of_homotopyEquiv (Φ.toHomotopyEquiv.trans e') x
  have hi₀ : IsEmbedding i₀ := (IsEmbedding.of_comp i₀.continuous continuous_subtype_val
    (isEmbedding_prodMkLeft (X := Circle × Circle) (0 : ℝ)) :)
  have hi₁ : IsEmbedding i₁ := (IsEmbedding.of_comp i₁.continuous continuous_subtype_val
    (hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (X := Circle × Circle) s₁)) :)
  obtain ⟨g, H, hH0, hH1, -, -⟩ := exists_homeomorph_prod_of_ends hWi hWo
    (fun x =>
      have : Nontrivial (FundamentalGroup (Circle × Circle) (Φ.toHomotopyEquiv.toFun x)) :=
        nontrivial_fundamentalGroup_torus _
      (FundamentalGroup.map_bijective_of_homotopyEquiv Φ.toHomotopyEquiv x).2.nontrivial)
    (i₀.comp (Φ : C(P.carrier, Circle × Circle)))
    (i₁.comp (Φ : C(P.carrier, Circle × Circle))) (Homeomorph.refl _) side
    (hi₀.comp Φ.isEmbedding) (hi₁.comp Φ.isEmbedding)
    ⟨⟨Subsingleton.elim _ _⟩, fun x => isEmptyElim x.1⟩ isEmptyElim isEmptyElim
    (Set.disjoint_left.2 fun w ⟨x, hx⟩ ⟨x', hx'⟩ => by
      have h : (Φ x, (0 : ℝ)) = c (Φ x', s₁) := congrArg Subtype.val (hx.trans hx'.symm)
      have h1 := hC1 _ (hlev (Φ x')).1
      linarith [congrArg Prod.snd h, show ((Φ x, (0 : ℝ)) : (Circle × Circle) × ℝ).2 = 0 from rfl])
    (fun w ⟨⟨x, hx⟩, _⟩ => isEmptyElim x.1) (fun w ⟨⟨x, hx⟩, _⟩ => isEmptyElim x.1)
    (by
      rw [hbd, range_eq_empty side, union_empty]
      congr 1 <;> exact (Φ.surjective.range_comp _).symm)
    (hπ i₀ he₀ rfl) (hπ i₁ he₁ rfl)
  -- the homeomorphism
  let g' : Circle × Circle ≃ₜ Circle × Circle := (Φ.symm.trans g).trans Φ
  let K : (Circle × Circle) × ℝ → W := fun p =>
    H (Φ.symm p.1, projIcc 0 1 zero_le_one p.2)
  have hK0 : ∀ p : (Circle × Circle) × ℝ, p.2 = 0 → (K p : (Circle × Circle) × ℝ) = p :=
    fun p hp => by
    show (H (Φ.symm p.1, projIcc 0 1 zero_le_one p.2)).1 = p
    rw [projIcc_of_le_left _ hp.le, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hH0]
    exact Prod.ext (Φ.apply_symm_apply p.1) hp.symm
  have hK1 : ∀ p : (Circle × Circle) × ℝ, p.2 = 1 → (K p : (Circle × Circle) × ℝ) =
      c (g' p.1, s₁ + (p.2 - 1)) := fun p hp => by
    show (H (Φ.symm p.1, projIcc 0 1 zero_le_one p.2)).1 = _
    rw [projIcc_of_right_le _ hp.ge, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl,
      hH1, hp, sub_self, add_zero]
    rfl
  let ψ : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun p =>
    if p.2 ≤ 0 then p else if p.2 ≤ 1 then (K p).1 else c (g' p.1, s₁ + (p.2 - 1))
  have hψc : Continuous ψ := by
    refine Continuous.if_le continuous_id ?_ continuous_snd continuous_const fun p hp => ?_
    · refine Continuous.if_le ?_ (hc.isOpenEmbedding.continuous.comp (by fun_prop))
        continuous_snd continuous_const fun p hp => hK1 p hp
      exact continuous_subtype_val.comp (H.continuous.comp
        ((Φ.symm.continuous.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd)))
    · rw [if_pos (by linarith [show p.2 = 0 from hp])]
      exact (hK0 p hp).symm
  have hmid : ∀ p, ¬ p.2 ≤ 0 → p.2 ≤ 1 → ψ p = (K p).1 := fun p h1 h2 => by
    simp only [ψ, if_neg h1, if_pos h2]
  have htop : ∀ p, ¬ p.2 ≤ 1 → ψ p = c (g' p.1, s₁ + (p.2 - 1)) := fun p h => by
    simp only [ψ, if_neg h, if_neg (fun h0 : p.2 ≤ 0 => h (h0.trans zero_le_one))]
  have htop' : ∀ p, ¬ p.2 ≤ 1 → ψ p ∈ C₀ := fun p h => by
    rw [htop p h]
    exact mem_image_of_mem c (show s₁ < s₁ + (p.2 - 1) by linarith [not_le.1 h])
  have hKinj : ∀ p q, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 → K p = K q → p = q :=
    fun p q hp hq h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (H.injective h)
    simp only [projIcc_of_mem zero_le_one hp, projIcc_of_mem zero_le_one hq,
      Subtype.mk.injEq] at h2
    exact Prod.ext (Φ.symm.injective h1) h2
  have hlow : ∀ p, ¬ p.2 ≤ 0 → ¬ (ψ p).2 ≤ 0 := fun p hp hψ => by
    by_cases h1 : p.2 ≤ 1
    · rw [hmid p hp h1] at hψ
      have h0 : (K p).1.2 = 0 := hψ.antisymm (K p).2.1
      have e0 : (K p).1 = ((K p).1.1, 0) := Prod.ext rfl h0
      have : p = ((K p).1.1, 0) := hKinj _ _ ⟨(not_le.1 hp).le, h1⟩ ⟨le_rfl, zero_le_one⟩
        (Subtype.ext (e0.trans (hK0 ((K p).1.1, 0) rfl).symm))
      exact hp (le_of_eq (congrArg Prod.snd this))
    · linarith [hC1 _ (image_mono (fun q hq => show s₁ ≤ q.2 from le_of_lt hq) (htop' p h1))]
  have hψi : Injective ψ := fun p q h => by
    by_cases hp : p.2 ≤ 0 <;> by_cases hq : q.2 ≤ 0
    · simpa only [ψ, if_pos hp, if_pos hq] using h
    · exact absurd (show (ψ p).2 ≤ 0 by simpa only [ψ, if_pos hp]) (h ▸ hlow q hq)
    · exact absurd (show (ψ q).2 ≤ 0 by simpa only [ψ, if_pos hq]) (h ▸ hlow p hp)
    · by_cases hp1 : p.2 ≤ 1 <;> by_cases hq1 : q.2 ≤ 1
      · rw [hmid p hp hp1, hmid q hq hq1] at h
        exact hKinj p q ⟨(not_le.1 hp).le, hp1⟩ ⟨(not_le.1 hq).le, hq1⟩ (Subtype.ext h)
      · have := htop' q hq1
        rw [← h, hmid p hp hp1] at this
        exact absurd this (K p).2.2
      · have := htop' p hp1
        rw [h, hmid q hq hq1] at this
        exact absurd this (K q).2.2
      · rw [htop p hp1, htop q hq1] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj h)
        exact Prod.ext (g'.injective h1) (by simpa using h2)
  have hψs : Surjective ψ := fun y => by
    by_cases hy : y.2 ≤ 0
    · exact ⟨y, if_pos hy⟩
    by_cases hyC : y ∈ C₀
    · obtain ⟨⟨z, s⟩, hs, rfl⟩ := hyC
      refine ⟨(g'.symm z, s - s₁ + 1), (htop _ (not_le.2 ?_)).trans ?_⟩
      · show (1 : ℝ) < s - s₁ + 1
        linarith [show s₁ < s from hs]
      · simp
    · let w : W := ⟨y, (not_le.1 hy).le, hyC⟩
      have hKw : K (Φ (H.symm w).1, ((H.symm w).2 : ℝ)) = w := by
        show H (Φ.symm (Φ (H.symm w).1), projIcc 0 1 zero_le_one ((H.symm w).2 : ℝ)) = w
        rw [Φ.symm_apply_apply, projIcc_val, H.apply_symm_apply]
      refine ⟨(Φ (H.symm w).1, ((H.symm w).2 : ℝ)),
        (hmid _ (fun h0 => ?_) (H.symm w).2.2.2).trans (congrArg Subtype.val hKw)⟩
      have hz : ((H.symm w).2 : ℝ) = 0 := le_antisymm h0 (H.symm w).2.2.1
      have hy0 := hK0 (Φ (H.symm w).1, ((H.symm w).2 : ℝ)) hz
      rw [hKw] at hy0
      exact hy (le_of_eq ((congrArg Prod.snd hy0).trans hz))
  refine ⟨(Equiv.ofBijective ψ ⟨hψi, hψs⟩).toHomeomorphOfContinuousOpen hψc
    (Brouwer.isOpenMap_of_continuous_of_injective (E := E3) (F := E3) rfl (ι := id) continuous_id
      injective_id (fun p => ⟨_, hec p⟩) (fun p => ⟨_, hec p⟩) hψc hψi), g', s₁,
    fun p hp => if_pos hp, fun z t ht => ?_⟩
  show ψ (z, t) = _
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact (hmid (z, 1) (by norm_num) le_rfl).trans (hK1 (z, 1) rfl)
  · exact htop (z, t) (not_le.2 ht')

end IsEndCollar

end SpineCalculus

end
