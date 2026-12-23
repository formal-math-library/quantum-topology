import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Moving and thinning band graphs

A homeomorphism that carries the middle lines of one band graph to those of another carries the
loops along its edges with them. When a band graph carries the loops at one of its squares, the
edges within reach of that square carry them at each of their own squares.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

namespace BandData

variable {X : Type*} {Y : Type*}

/-- The same squares, bands and incidences with other maps. -/
@[reducible] def withMaps (G : BandData X) (d : Fin G.numVertices → Plane → Y)
    (b : Fin G.numEdges → Plane → Y) : BandData Y where
  numVertices := G.numVertices
  numEdges := G.numEdges
  disc := d
  band := b
  src := G.src
  tgt := G.tgt
  srcSide := G.srcSide
  tgtSide := G.tgtSide
  width := G.width
  length := G.length

/-- Some of the bands, with all the squares. -/
@[reducible] def selectEdges (G : BandData X) {k : ℕ} (ι : Fin k → Fin G.numEdges) :
    BandData X where
  numVertices := G.numVertices
  numEdges := k
  disc := G.disc
  band i := G.band (ι i)
  src i := G.src (ι i)
  tgt i := G.tgt (ι i)
  srcSide i := G.srcSide (ι i)
  tgtSide i := G.tgtSide (ι i)
  width := G.width
  length i := G.length (ι i)

variable [TopologicalSpace X]

/-- Without bands only constant paths follow the edges. -/
lemma Follows.exists_homotopic_refl {G : BandData X} (h0 : G.numEdges = 0)
    {v w : Fin G.numVertices} {γ : Path (G.center v) (G.center w)} (h : G.Follows γ) :
    ∃ hvw : v = w, γ.Homotopic ((Path.refl (G.center v)).cast rfl (by rw [hvw])) := by
  induction h with
  | refl γ h => exact ⟨rfl, h⟩
  | edge e γ h => exact (Fin.cast h0 e).elim0
  | symm _ ih =>
    obtain ⟨rfl, ih⟩ := ih
    exact ⟨rfl, by simpa using ih.symm₂⟩
  | trans _ _ h ih ih' =>
    obtain ⟨rfl, ih⟩ := ih
    obtain ⟨rfl, ih'⟩ := ih'
    exact ⟨rfl, h.trans ((ih.hcomp ih').trans ⟨Path.Homotopy.reflTrans _⟩)⟩

end BandData

open BandData

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism that carries the middle points and middle lines of a band graph to those of
another carries its loops to it. -/
theorem CarriesLoops.of_homeomorph {G : BandData X} (h : X ≃ₜ Y)
    {d : Fin G.numVertices → Plane → Y} {b : Fin G.numEdges → Plane → Y}
    (hl : ∀ e, 0 ≤ G.length e + 2)
    (hc : ∀ v, h (G.center v) = (G.withMaps d b).center v)
    (he : ∀ e, ∀ t ∈ Icc (-1 : ℝ) (G.length e + 1),
      h (G.edgePoint e t) = (G.withMaps d b).edgePoint e t)
    {v : Fin G.numVertices} (hv : CarriesLoops G v) : CarriesLoops (G.withMaps d b) v := by
  have key : ∀ {v w : Fin G.numVertices} {γ : Path (G.center v) (G.center w)}, G.Follows γ →
      (G.withMaps d b).Follows ((γ.map h.continuous).cast (hc v).symm (hc w).symm) := by
    intro v w γ hγ
    induction hγ with
    | refl γ hh =>
      refine .refl _ ?_
      convert (hh.map ⟨h, h.continuous⟩).pathCast (hc _).symm (hc _).symm using 1
      exact Path.ext (funext fun t => by simp [hc])
    | edge e γ hh =>
      refine .edge (G := G.withMaps d b) e _ fun t => ?_
      show h (γ t) = _
      rw [hh t, he e]
      exact ⟨by nlinarith [t.2.1, hl e], by nlinarith [t.2.2, hl e]⟩
    | @symm v' w' γ' _ ih =>
      exact ih.symm
    | @trans u v' w' γ' δ ε _ _ hh ih ih' =>
      refine .trans ih ih' ?_
      convert (hh.map ⟨h, h.continuous⟩).pathCast (hc _).symm (hc _).symm using 1
      ext t
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl
  intro γ
  have hs : ∀ u, h.symm ((G.withMaps d b).center u) = G.center u := fun u => by
    rw [← hc u, h.symm_apply_apply]
  have hk := key (hv ((γ.map h.symm.continuous).cast (hs v).symm (hs v).symm))
  refine .trans hk (.refl (Path.refl _) (.refl _)) ?_
  refine Path.Homotopic.trans ?_ ⟨(Path.Homotopy.transRefl _).symm⟩
  rw [← Path.Homotopic.Quotient.eq]
  congr 1
  ext t
  simp

/-- A loop moved along a path and back. -/
private lemma homotopic_conjugate {x y : X} (p : Path x y) (γ : Path y y) :
    γ.Homotopic ((p.symm.trans ((p.trans γ).trans p.symm)).trans p) := by
  simp only [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}

/-- Some bands of a band graph form a band graph with all the squares. -/
lemma IsBandGraph.selectEdges (hG : IsBandGraph o G) {k : ℕ} {ι : Fin k → Fin G.numEdges}
    (hι : Function.Injective ι) : IsBandGraph o (G.selectEdges ι) where
  width_pos := hG.width_pos
  width_le := hG.width_le
  one_le_length _ := hG.one_le_length _
  disc_patch := hG.disc_patch
  disc_disjoint := hG.disc_disjoint
  band_patch _ := hG.band_patch _
  band_disjoint := fun _ _ h => hG.band_disjoint (hι.ne h)
  band_start _ := hG.band_start _
  band_end _ := hG.band_end _
  band_square _ := hG.band_square _

/-- When a band graph carries the loops at a square, the bands within reach of that square carry
them at the squares where they start. -/
theorem exists_selectEdges_carriesLoops (hG : IsBandGraph o G) {v : Fin G.numVertices}
    (hv : CarriesLoops G v) :
    ∃ G₁ : BandData F, IsBandGraph o G₁ ∧
      (∀ e : Fin G₁.numEdges, CarriesLoops G₁ (G₁.src e)) ∧
      (G₁.numEdges = 0 → ∀ γ : Path (G.center v) (G.center v), γ.Homotopic (Path.refl _)) := by
  classical
  let Reach : Fin G.numVertices → Prop := fun w => ∃ p : Path (G.center v) (G.center w), G.Follows p
  let e₀ := Fintype.equivFin {e : Fin G.numEdges // Reach (G.src e)}
  let ι : Fin (Fintype.card {e : Fin G.numEdges // Reach (G.src e)}) → Fin G.numEdges :=
    fun i => (e₀.symm i).1
  have hι : Function.Injective ι := Subtype.val_injective.comp e₀.symm.injective
  have key : ∀ {a b : Fin G.numVertices} {γ : Path (G.center a) (G.center b)}, G.Follows γ →
      (Reach a ↔ Reach b) ∧ (Reach a → (G.selectEdges ι).Follows γ) := by
    intro a b γ hγ
    induction hγ with
    | refl γ h => exact ⟨Iff.rfl, fun _ => .refl (G := G.selectEdges ι) γ h⟩
    | edge e γ h =>
      refine ⟨⟨fun ⟨p, hp⟩ => ⟨_, .trans hp (.edge e γ h) (.refl _)⟩,
        fun ⟨p, hp⟩ => ⟨_, .trans hp (.symm (.edge e γ h)) (.refl _)⟩⟩, fun hr => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, ι i = e := ⟨e₀ ⟨e, hr⟩, by simp [ι]⟩
      exact .edge (G := G.selectEdges ι) i γ h
    | symm _ ih => exact ⟨ih.1.symm, fun hr => .symm (ih.2 (ih.1.2 hr))⟩
    | trans _ _ h ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hr => .trans (ih.2 hr) (ih'.2 (ih.1.1 hr)) h⟩
  have hrefl : Reach v := ⟨Path.refl _, .refl _ (.refl _)⟩
  have hv' : CarriesLoops (G.selectEdges ι) v := fun γ => (key (hv γ)).2 hrefl
  refine ⟨G.selectEdges ι, hG.selectEdges hι, fun i γ => ?_, fun h0 γ => ?_⟩
  · obtain ⟨p, hp⟩ := (e₀.symm i).2
    have hp' := (key hp).2 hrefl
    exact .trans (.trans (.symm hp') (hv' ((p.trans γ).trans p.symm)) (.refl _)) hp'
      (homotopic_conjugate p γ)
  · obtain ⟨hvw, hh⟩ := (hv' γ).exists_homotopic_refl h0
    exact hh

end Canon.Skein.BandModel
