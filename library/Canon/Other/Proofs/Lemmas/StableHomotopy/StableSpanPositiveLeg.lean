import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.AvoidCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.ContractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanColimit

/-!
# The positive leg of the stable span

In the colimit over the stages the leg of the stable span into `γ MTH` is an equivalence, as on
each stage it is one followed by the twist of the inclusion into `MTH`.
-/

noncomputable section

namespace Canon.StableHomotopy.StableSymmetryType.Splitting

open CategoryTheory

variable {P : StableSymmetryType} {s a : ℕ} {hs : Disjoint {s} (auxiliary a)}

/-- The leg to the twist of the spectrum in one dimension less is an equivalence, as the
contraction of the coordinate `s` has a section. -/
theorem borelEquivalences_toPositive (σ : P.Splitting s a hs) {S : Finset ℕ}
    (hS : Disjoint S (auxiliary a)) (hsS : s ∈ S) :
    borelEquivalences TwoGroup (σ.toPositive hS hsS) :=
  ThomDatum.Contraction.Section.stableEquivalences_spectrumMap
    { hom := MonoidHom.inl _ _
      continuous_hom := continuous_id.prodMk continuous_const
      hom_hom := fun _ => rfl
      mem_N := fun _ _ => by simp
      hom_hom_of_mem := fun x hx =>
        Prod.ext rfl (signToTwo_injective (by simpa using hx)).symm }

variable {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- A class of `γ E` read as a class of `E`. -/
def ofTwist (E : Spectrum) (k : ℤ) :
    (gammaTwistFunctor.obj E).V.StableHomotopyGroup k ≃ E.StableHomotopyGroup (k + 1 - (1 : ℕ)) :=
  ((E.shift 1).loopHomotopyEquiv k).trans (E.shiftHomotopyEquiv 1 (k + 1))

theorem ofTwist_map {E F : Spectrum} (φ : E ⟶ F) (k : ℤ)
    (c : (gammaTwistFunctor.obj E).V.StableHomotopyGroup k) :
    ofTwist F k (Spectrum.stableHomotopyMap (gammaTwistFunctor.map φ).hom k c) =
      Spectrum.stableHomotopyMap φ _ (ofTwist E k c) := by
  obtain ⟨a⟩ := c
  rfl

/-- In the colimit the leg to the positive side is an equivalence: the colimit of the boundary
spectra is the twist of `MTH`. -/
theorem stableSpan_proj_mem_borelEquivalences :
    borelEquivalences TwoGroup (σ.stableSpan hn).proj := by
  let E := σ.boundarySequence hn ⋙ Action.forget Spectrum TwoGroup
  have : ∀ i q, T1Space ((E.obj i).space q) := fun i q =>
    inferInstanceAs (T1Space ((σ.boundaryDatum (disjoint_stageCoords n i)
      (last_mem_stageCoords hn i)).ThomSpace q))
  have htp := fun i (k : ℤ) => σ.borelEquivalences_toPositive
    (disjoint_stageCoords n i) (last_mem_stageCoords hn i) k
  have hstage : ∀ i k a, ofTwist _ k (Spectrum.stableHomotopyMap
      (Spectrum.colimitInclusion E i ≫ (σ.stableSpan hn).proj.hom) k a) =
      Spectrum.stableHomotopyMap (P.toStable _) _ (ofTwist _ k (Spectrum.stableHomotopyMap
        (σ.toPositive (disjoint_stageCoords n i) (last_mem_stageCoords hn i)).hom k a)) := by
    intro i k a
    rw [show Spectrum.colimitInclusion E i ≫ (σ.stableSpan hn).proj.hom =
        (σ.toPositive (disjoint_stageCoords n i) (last_mem_stageCoords hn i) ≫
          gammaTwistFunctor.map (P.toStable _)).hom from
      Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)]
    exact (congrArg (ofTwist _ k) (congrFun (Spectrum.stableHomotopyMap_comp _ _ k) a)).trans
      (ofTwist_map _ k _)
  refine Spectrum.stableEquivalences_of_stages (E := E)
    (fun i q => σ.isClosedEmbedding_boundaryMap_app _ _ _ _ _ q) _ (fun k c => ?_)
    fun k i a b e => ?_
  · obtain ⟨S, hd, d, hd'⟩ := P.exists_toStable_eq (insert (n - 1) (auxiliary n)) (ofTwist _ k c)
    rw [Finset.disjoint_insert_right] at hd
    obtain ⟨j, hj⟩ := exists_subset_stageCoords hd.2
    have hj' : S ⊆ (stageCoords n j).erase (n - 1) := fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hd.1 (e ▸ hi), hj hi⟩
    obtain ⟨a, ha⟩ := (htp j k).2
      ((ofTwist _ k).symm (Spectrum.stableHomotopyMap (P.bordismMap hj') _ d))
    refine ⟨j, a, (ofTwist _ k).injective ((hstage j k a).trans ?_)⟩
    refine (congrArg _ ((congrArg (ofTwist _ k) ha).trans (Equiv.apply_symm_apply _ _))).trans ?_
    exact (P.stableHomotopyMap_toStable hj' d).trans hd'
  · have e' := (hstage i k a).symm.trans ((congrArg (ofTwist _ k) e).trans (hstage i k b))
    obtain ⟨U, h, h', eU⟩ := P.exists_bordismMap_eq e'
    have hd : Disjoint ((stageCoords n i).erase (n - 1)) (insert (n - 1) (auxiliary n)) :=
      Finset.disjoint_insert_right.2 ⟨Finset.notMem_erase _ _,
        (disjoint_stageCoords n i).mono_left (Finset.erase_subset _ _)⟩
    obtain ⟨U', g, g', hU, eU'⟩ := P.exists_eq_avoiding _ hd hd h h' eU
    rw [Finset.disjoint_insert_right] at hU
    obtain ⟨j, hj⟩ := exists_subset_stageCoords hU.2
    have hij : i ≤ max i j := le_max_left i j
    have hU' : U' ⊆ (stageCoords n (max i j)).erase (n - 1) := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hU.1 (e ▸ hx), stageCoords_mono n (le_max_right i j) (hj hx)⟩
    have hnat : (E.map (homOfLE hij)) ≫
        (σ.toPositive (disjoint_stageCoords n _) (last_mem_stageCoords hn _)).hom =
        (σ.toPositive (disjoint_stageCoords n i) (last_mem_stageCoords hn i)).hom ≫
          (gammaTwistFunctor.map (P.bordismMap (Finset.erase_subset_erase (n - 1)
            (stageCoords_mono n hij)))).hom :=
      (congrArg Action.Hom.hom (σ.spanMap (disjoint_stageCoords n i)
        (disjoint_stageCoords n (max i j)) (last_mem_stageCoords hn i)
        (last_mem_stageCoords hn (max i j)) (stageCoords_mono n hij)).proj_comm).symm
    have hval : ∀ x, ofTwist _ k (Spectrum.stableHomotopyMap
        (σ.toPositive (disjoint_stageCoords n _) (last_mem_stageCoords hn _)).hom k
          (Spectrum.stableHomotopyMap (E.map (homOfLE hij)) k x)) =
        Spectrum.stableHomotopyMap (P.bordismMap (g.trans hU')) _ (ofTwist _ k
          (Spectrum.stableHomotopyMap (σ.toPositive (disjoint_stageCoords n i)
            (last_mem_stageCoords hn i)).hom k x)) := fun x =>
      ((congrArg (ofTwist _ k) (((congrFun (Spectrum.stableHomotopyMap_comp _ _ k) x).symm.trans
        (congrArg (fun φ => Spectrum.stableHomotopyMap φ k x) hnat)).trans
          (congrFun (Spectrum.stableHomotopyMap_comp _ _ k) x)))).trans (ofTwist_map _ k _)
    refine ⟨max i j, hij, (htp (max i j) k).1 ((ofTwist _ k).injective ?_)⟩
    refine (hval a).trans (Eq.trans ?_ (hval b).symm)
    rw [← P.bordismMap_comp g hU', Spectrum.stableHomotopyMap_comp, Function.comp_apply,
      Function.comp_apply, eU']

end Canon.StableHomotopy.StableSymmetryType.Splitting

end
