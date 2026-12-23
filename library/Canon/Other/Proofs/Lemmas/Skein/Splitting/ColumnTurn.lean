import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepStates
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Turn

/-!
# A full turn in a column off the cuts

A column off the cuts of a cut surface lifts to one piece. So one full turn of the framing in it
multiplies the state sum of classes by `-A³`, as it does the classes in that piece.
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein LineKink

variable {S : MarkedSurface} {G : SurfaceGluing S}
  {χ : EuclideanSpace ℝ (Fin 2) → S.punctured} {c r : ℝ} {k₀ : Fin G.numPieces}
  {χ' : EuclideanSpace ℝ (Fin 2) → (G.piece k₀).punctured}

/-- Framed points in a lifted column lie over those in the column. -/
lemma framedProj_columnFramed (hp : ∀ v, G.proj k₀ (χ' v) = χ v) (hχ' : IsPlaneChartMap χ')
    (q : Space × Space) :
    G.framedProj k₀ (columnFramed χ' c r q) = columnFramed χ c r q := by
  have he : windowMap χ (fun _ => c) r = G.thickProj k₀ ∘ windowMap χ' (fun _ => c) r :=
    funext fun p => Prod.ext (hp _).symm rfl
  have h := tangentMap_comp_at (I := 𝓡 3) (I' := thickeningModel) (I'' := thickeningModel)
    (f := windowMap χ' (fun _ => c) r) (g := G.thickProj k₀)
    (⟨q.1, q.2⟩ : TangentBundle (𝓡 3) Space)
    ((((G.proj_contMDiff k₀).prodMap contMDiff_id) _).mdifferentiableAt (by simp))
    ((contMDiff_windowMap hχ' contDiff_const).mdifferentiableAt (by simp))
  rw [← he] at h
  exact h.symm

variable {R : Type*} [CommRing R] {u : Rˣ} {T : StatedTangle S.punctured}

/-- **One full turn off the cuts**: it multiplies the state sum of classes by `-A³`, `A = u²`. -/
theorem classValue_turned (hχ : IsPositivePlaneChart S.puncturedOrientation χ)
    (hoff : ∀ v, χ v ∈ G.offCut) (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle)
    (hpre : ∃ β, G.IsPreimage T.toTangle β) :
    G.classValue u (W.replaced isLocalFamily_turned 0) =
      ((-((u ^ 2) ^ 3) : Rˣ) : R) • G.classValue u T := by
  classical
  obtain ⟨k₀, χ', hχ', hp⟩ := G.exists_isPositivePlaneChart_lift hχ hoff
  obtain ⟨β, hβ⟩ := hpre
  have hχm := hχ'.isPlaneChartMap
  have hwin : ∀ p, G.thickProj k₀ (windowMap χ' (fun _ => c) r p) =
      windowMap χ (fun _ => c) r p := fun p => Prod.ext (hp _) rfl
  have hfr : ∀ q, G.framedProj k₀ (columnFramed χ' c r q) = columnFramed χ c r q :=
    framedProj_columnFramed hp hχm
  -- a point over the column is a point of the lifted column
  have hover : ∀ k (z : (G.piece k).punctured × ℝ) p,
      G.thickProj k z = windowMap χ (fun _ => c) r p →
        (⟨k, z⟩ : Σ k, (G.piece k).punctured × ℝ) = ⟨k₀, windowMap χ' (fun _ => c) r p⟩ := by
    intro k z p h
    have h1 : G.proj k z.1 = χ (Skein.planePoint p) := congrArg Prod.fst h
    have h2 := G.eq_of_proj_eq (x := ⟨k, z.1⟩) (y := ⟨k₀, χ' (Skein.planePoint p)⟩)
      (h1.trans (hp _).symm) (by show G.proj k z.1 ∈ _; rw [h1]; exact hoff _)
    obtain ⟨x, t⟩ := z
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2
    obtain rfl : x = χ' (Skein.planePoint p) := eq_of_heq h3
    exact congrArg (Sigma.mk k) (Prod.ext rfl (congrArg Prod.snd h :))
  -- the segment in the piece
  have W' : IsColumnTrack χ' c r modelBox axisCurve (β k₀) :=
    { chart := hχm
      pos := W.pos
      bottom := W.bottom
      top := W.top
      isOpen := W.isOpen
      subset := W.subset
      smooth := W.smooth
      coord := W.coord
      standard := W.standard
      mem_box := W.mem_box
      mem := fun σ hσ => by
        rw [hβ k₀, mem_preimage, hfr]
        exact W.mem σ hσ
      only := fun q hq hqB => by
        obtain ⟨p, hpB, hpe⟩ := hqB
        have hm : G.framedProj k₀ q ∈ T.support := (hβ k₀).subset hq
        obtain ⟨σ, hσ, e⟩ := W.only _ hm ⟨p, hpB, (hwin p).symm.trans (congrArg _ hpe)⟩
        refine ⟨σ, hσ, G.framedProj_injective_at ?_ (e.trans (hfr _).symm)⟩
        rw [← hpe]
        have : windowMap χ (fun _ => c) r p = windowMap χ (fun _ => c) r (axisCurve σ).1 :=
          ((hwin p).symm.trans (congrArg _ hpe)).trans
            (congrArg (fun w : FramedPoint S.punctured => w.proj) e)
        rw [windowMap_injective W.chart W.pos.ne' this]
        rfl }
  set Γ : ℝ × ℝ → Space × Space := turned
  have hΓproj : ∀ σ, (columnFramed χ c r (Γ (0, σ))).proj =
      (columnFramed χ c r (axisCurve σ)).proj := fun σ => rfl
  have hΓproj' : ∀ σ, (columnFramed χ' c r (Γ (0, σ))).proj =
      (columnFramed χ' c r (axisCurve σ)).proj := fun σ => rfl
  set hb' := W'.isTrackFamily (T := ⟨β k₀, fun _ => 1⟩) isLocalFamily_turned
    fun s σ => (isLocalFamily_turned.mem_box_iff s σ).2
  let φ : ∀ k, FramedPoint (G.piece k).punctured → FramedPoint (G.piece k).punctured :=
    Function.update (fun _ => id) k₀ (trackMove (windowMap χ' (fun _ => c) r '' modelBox)
      (IsColumnTrack.coordinate χ') (fun p => columnFramed χ' c r (turned p)) 0)
  have hφ₀ : φ k₀ = trackMove (windowMap χ' (fun _ => c) r '' modelBox)
      (IsColumnTrack.coordinate χ') (fun p => columnFramed χ' c r (turned p)) 0 := update_self ..
  have hφn : ∀ k, k ≠ k₀ → φ k = id := fun k h => update_of_ne h _ _
  have htr' := W'.isTrack (T := ⟨β k₀, fun _ => 1⟩)
  have hφT : ∀ k, IsTangle fun j t => φ k ((β k).strands j t) := fun k => by
    rcases eq_or_ne k k₀ with rfl | h
    · rw [hφ₀]
      exact htr'.isTangle_trackMove hb' 0
    · rw [hφn k h]
      exact (β k).isTangle_strands
  let β' : ∀ k, Tangle (G.piece k).punctured := fun k =>
    ⟨(β k).numLoops, (β k).numArcs, fun i t => φ k ((β k).strands (.inl i) t),
      fun i t => φ k ((β k).strands (.inr i) t), hφT k⟩
  have hproj : ∀ k, ∀ q ∈ (β k).support, (φ k q).proj = q.proj := fun k q hq => by
    rcases eq_or_ne k k₀ with rfl | h
    · rw [hφ₀]
      exact htr'.proj_trackMove (fun σ _ => hΓproj' σ) hq
    · rw [hφn k h]; rfl
  have hsupp : ∀ k, (β' k).support = φ k '' (β k).support := fun k => by
    ext q
    have hst : (β' k).strands = fun j t => φ k ((β k).strands j t) := by
      funext j
      cases j <;> rfl
    rw [Tangle.mem_support_iff_strands, hst]
    constructor
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨_, (β k).mem_support_iff_strands.2 ⟨j, t, ht, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, t, ht, rfl⟩ := (β k).mem_support_iff_strands.1 hp
      exact ⟨j, t, ht, rfl⟩
  have hs : (W.replaced isLocalFamily_turned 0).support =
      {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' modelBox} ∪
        (fun σ => columnFramed χ c r (Γ (0, σ))) '' Ioo (-1) 1 := by
    rw [IsColumnTrack.replaced, IsColumnTrack.moved, IsTrack.support_moved]
  have hpre' : G.IsPreimage (W.replaced isLocalFamily_turned 0).toTangle β' := by
    intro k
    rw [hsupp, hs, hβ k]
    ext q
    constructor
    · rintro ⟨p, hp', rfl⟩
      rw [mem_preimage]
      by_cases hbox : G.thickProj k p.proj ∈ windowMap χ (fun _ => c) r '' modelBox
      · obtain ⟨σ, hσ, e⟩ := W.only _ hp' hbox
        have hz := hover k p.proj _ (congrArg (fun w : FramedPoint S.punctured => w.proj) e :)
        obtain ⟨rfl, hz⟩ := Sigma.mk.inj hz
        have hpe : p = columnFramed χ' c r (axisCurve σ) :=
          G.framedProj_injective_at (eq_of_heq hz) (e.trans (hfr _).symm)
        rw [hpe, hφ₀, htr'.trackMove_track 0 (abs_lt.1 hσ)]
        exact .inr ⟨σ, abs_lt.1 hσ, (hfr _).symm⟩
      · refine .inl ?_
        have hφp : φ k p = p := by
          rcases eq_or_ne k k₀ with rfl | h
          · rw [hφ₀]
            refine if_neg fun ⟨w, hw, hwe⟩ => hbox ⟨w, hw, ?_⟩
            rw [← hwin, hwe]
          · rw [hφn k h]; rfl
        rw [hφp]
        exact ⟨hp', hbox⟩
    · rintro (⟨hq, hbox⟩ | ⟨σ, hσ, e⟩)
      · refine ⟨q, hq, ?_⟩
        rcases eq_or_ne k k₀ with rfl | h
        · rw [hφ₀]
          refine if_neg fun ⟨w, hw, hwe⟩ => hbox ⟨w, hw, ?_⟩
          show _ = G.thickProj k q.proj
          rw [← hwin, hwe]
        · rw [hφn k h]; rfl
      · have hz := hover k q.proj _
          ((congrArg (fun w : FramedPoint S.punctured => w.proj) e).symm.trans (hΓproj σ) :)
        obtain ⟨rfl, hz⟩ := Sigma.mk.inj hz
        refine ⟨columnFramed χ' c r (axisCurve σ), ?_, ?_⟩
        · show G.framedProj k _ ∈ T.support
          rw [hfr]
          exact W.mem σ (abs_lt.2 hσ)
        · rw [hφ₀, htr'.trackMove_track 0 hσ]
          exact (G.framedProj_injective_at ((eq_of_heq hz).trans (hΓproj' σ).symm)
            (e.symm.trans (hfr _).symm)).symm
  have hE : (W.replaced isLocalFamily_turned 0).statedEnds = T.statedEnds := by
    rw [IsColumnTrack.replaced, IsColumnTrack.moved, IsTrack.statedEnds_moved]
  have hend : ∀ k p, ((β' k).endPoint p).proj = ((β k).endPoint p).proj := fun k p =>
    hproj k _ ((β k).endPoint_mem_support p)
  have hstates : G.compatibleStates T β' = G.compatibleStates T β := by
    refine Finset.filter_congr fun s _ => ?_
    simp only [IsCompatibleState, hend]
    exact Iff.rfl
  rw [classValue_eq hpre', classValue_eq hβ, classSum, classSum, stateValue, stateValue,
    compatibleStates_eq_of_statedEnds_eq hE, hstates, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hother : ∀ k, k ≠ k₀ →
      StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β' k, s k⟩ =
        StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩ := fun k h => by
    refine StatedSkeinAlgebra.mk_eq_of_isIsotopic (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_)
    · rw [hsupp, hφn k h, image_id]
    · exact congrArg range (funext fun p => Prod.ext (hend k p) rfl)
  have W₀ : IsColumnTrack χ' c r modelBox axisCurve
      (⟨β k₀, s k₀⟩ : StatedTangle (G.piece k₀).punctured).toTangle := W'
  have hmain : StatedSkeinAlgebra.mk (G.piece k₀).puncturedOrientation u ⟨β' k₀, s k₀⟩ =
      ((-((u ^ 2) ^ 3) : Rˣ) : R) •
        StatedSkeinAlgebra.mk (G.piece k₀).puncturedOrientation u ⟨β k₀, s k₀⟩ := by
    rw [← IsColumnTrack.mk_turned W₀ hχ']
    refine StatedSkeinAlgebra.mk_eq_of_isIsotopic (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_)
    · rw [hsupp, hφ₀]
      ext q
      rw [Tangle.mem_support_iff_strands]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨j, t, ht, rfl⟩ := (β k₀).mem_support_iff_strands.1 hp
        refine ⟨j, t, ht, ?_⟩
        cases j <;> rfl
      · rintro ⟨j, t, ht, e⟩
        refine ⟨(β k₀).strands j t, (β k₀).mem_support_iff_strands.2 ⟨j, t, ht, rfl⟩, ?_⟩
        rw [← e]
        cases j <;> rfl
    · rw [IsColumnTrack.replaced, IsColumnTrack.moved, IsTrack.statedEnds_moved]
      exact congrArg range (funext fun p => Prod.ext (hend k₀ p) rfl)
  have hfun : (fun k => StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β' k, s k⟩) =
      update (fun k => StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩) k₀
        (((-((u ^ 2) ^ 3) : Rˣ) : R) •
          StatedSkeinAlgebra.mk (G.piece k₀).puncturedOrientation u ⟨β k₀, s k₀⟩) :=
    funext fun k => by
      rcases eq_or_ne k k₀ with rfl | h
      · rw [update_self]; exact hmain
      · rw [update_of_ne h]; exact hother k h
  rw [hfun, (PiTensorProduct.tprod R).map_update_smul, update_eq_self]

end Canon.SurfaceGluing

end
