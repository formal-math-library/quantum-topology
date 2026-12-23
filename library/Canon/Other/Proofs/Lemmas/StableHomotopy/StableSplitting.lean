import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanColimit
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlainExtended
import Canon.Other.Proofs.Lemmas.StableHomotopy.RetractionEquiv

/-!
# The stable splitting

In the colimit over the stages the leg of the stable span into `MTH^β` is an equivalence: this is
the stable splitting of Freed and Hopkins.
-/

noncomputable section

namespace Canon.StableHomotopy.StableSymmetryType.Splitting

open CategoryTheory OnePoint

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- In the colimit the leg to the bulk is an equivalence, the stable splitting of Freed and
Hopkins: the colimit of the maps `Σⁿ⁻¹ MTHₙ₋₁ → Σⁿ MTHₙ` is one. -/
theorem stableSpan_incl_mem_borelEquivalences :
    borelEquivalences TwoGroup (σ.stableSpan hn).incl := by
  let E := σ.boundarySequence hn ⋙ Action.forget Spectrum TwoGroup
  let B := P.bulkSequence hn ⋙ Action.forget Spectrum TwoGroup
  have : ∀ i q, T1Space ((E.obj i).space q) := fun i q =>
    inferInstanceAs (T1Space ((σ.boundaryDatum (disjoint_stageCoords n i)
      (last_mem_stageCoords hn i)).ThomSpace q))
  have : ∀ i q, T1Space ((B.obj i).space q) := fun i q =>
    inferInstanceAs (T1Space ((P.extendedDatum _ n (disjoint_stageCoords n i)).ThomSpace q))
  have hB : ∀ i q, Topology.IsClosedEmbedding (Spectrum.transition B (Nat.le_succ i) q) :=
    fun i q => P.isClosedEmbedding_reflectionMap_app _ _
      (last_mem_stageCoords hn i) (last_mem_stageCoords hn (i + 1)) _ q
  have hincl : ∀ j, Spectrum.colimitInclusion E j ≫ (σ.stableSpan hn).incl.hom =
      (σ.toBulk (disjoint_stageCoords n j) (last_mem_stageCoords hn j)).hom ≫
        Spectrum.colimitInclusion B j :=
    fun _ => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  let S := stageCoords n
  let α : ∀ j, E.obj j ⟶ B.obj j := fun j => (σ.stageToBulk hn).app j
  -- `Σᵐ MTH` sits by an equivalence in each bulk, `Σᵐ⁻¹ MTH` in each boundary
  let ψ : ∀ j, P.bordismSpectrum (S j) ⟶ B.obj j := fun j =>
    (plainExtended (P := P) (disjoint_stageCoords n j)).spectrumMap
  have hψ : ∀ j (k : ℤ), Function.Bijective (Spectrum.stableHomotopyMap (ψ j) k) := fun j => by
    exact stableEquivalences_plainExtended (P := P) (disjoint_stageCoords n j)
      (last_mem_stageCoords hn j)
  let φ : ∀ j, P.bordismSpectrum ((S j).erase (n - 1)) ⟶ E.obj j := fun j =>
    (σ.plainBoundary (disjoint_stageCoords n j) (last_mem_stageCoords hn j)).spectrumMap
  have hφ : ∀ j (k : ℤ), Function.Bijective (Spectrum.stableHomotopyMap (φ j) k) := fun j =>
    σ.stableEquivalences_plainBoundary _ _
  have comm : ∀ {X Y Y' Z : Spectrum} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z},
      f ≫ g = f' ≫ g' → ∀ k x, Spectrum.stableHomotopyMap g k (Spectrum.stableHomotopyMap f k x) =
        Spectrum.stableHomotopyMap g' k (Spectrum.stableHomotopyMap f' k x) := fun h k x => by
    have := congrArg (fun l => Spectrum.stableHomotopyMap l k x) h
    simpa only [Spectrum.stableHomotopyMap_comp, Function.comp_apply] using this
  have hfactor : ∀ j, φ j ≫ α j = P.bordismMap ((S j).erase_subset (n - 1)) ≫ ψ j := fun j => by
    let hS := disjoint_stageCoords n j
    let hsS := last_mem_stageCoords hn j
    let H : (P.plainDatum ((S j).erase (n - 1))).Map (P.extendedDatum (S j) n hS) :=
      { coord := coordIncl ((S j).erase_subset (n - 1))
        hom := (P.toExtended (S j) n hS).comp (P.pullbackMap ((S j).erase_subset (n - 1)))
        continuous_hom := (P.continuous_toExtended _ n hS).comp (P.continuous_pullbackMap _)
        mem_N := fun g _ => (plainExtended (P := P) hS).mem_N _ trivial
        extendsMatrix := fun g => by
          rw [MonoidHom.comp_apply, P.coe_extendedRho_toExtended]
          exact P.extendsMatrix_pullbackMap _ g }
    refine (ThomDatum.Map.spectrumMap_comp (σ.plainBoundary hS hsS) (σ.bulkDatumMap hS hsS) H
      (fun _ => rfl) fun g => ?_).trans
      (ThomDatum.Map.spectrumMap_comp (P.plainMap ((S j).erase_subset (n - 1)))
        (plainExtended (P := P) hS) H (fun _ => rfl) fun _ => rfl).symm
    change _ = σ.prodHom hS hsS (g, 1)
    simp [H, Splitting.prodHom]
    rfl
  -- the leg is the colimit of the legs of the stages
  let G : Spectrum.sequentialColimit E ⟶ Spectrum.sequentialColimit B :=
    Spectrum.colimitMap (σ.stageToBulk hn)
  refine Spectrum.stableEquivalences_of_stages (E := E)
    (fun i q => σ.isClosedEmbedding_boundaryMap_app _ _ _ _ _ q) G
    (fun k c => ?_) fun k i x y e => ?_
  · obtain ⟨j, b, rfl⟩ := Spectrum.exists_stableHomotopyMap_colimitInclusion hB c
    obtain ⟨a, rfl⟩ := (hψ j k).2 b
    obtain ⟨T', U, h, h', a', hd, e⟩ := P.exists_class_avoiding (insert (n - 1) (auxiliary n)) a
    rw [Finset.disjoint_insert_right] at hd
    obtain ⟨W, g, g', hW, eW⟩ :=
      P.exists_eq_avoiding (auxiliary n) hd.2 (disjoint_stageCoords n j) h' h e
    obtain ⟨l, hl⟩ := exists_subset_stageCoords hW
    let m := max j l
    have hjm : S j ⊆ S m := stageCoords_mono n (le_max_left j l)
    have hWm : W ⊆ S m := hl.trans (stageCoords_mono n (le_max_right j l))
    have hTm : T' ⊆ (S m).erase (n - 1) := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hd.1 (e ▸ hx), hWm (g hx)⟩
    have hψnat : ψ j ≫ B.map (homOfLE (le_max_left j l)) = P.bordismMap hjm ≫ ψ m :=
      plainExtended_reflectionMap (P := P) (disjoint_stageCoords n j) (disjoint_stageCoords n m)
        (last_mem_stageCoords hn j) (last_mem_stageCoords hn m) hjm
    refine ⟨m, Spectrum.stableHomotopyMap (φ m) k
      (Spectrum.stableHomotopyMap (P.bordismMap hTm) k a'), ?_⟩
    rw [Spectrum.stableHomotopyMap_comp]
    refine (comm (show _ = α m ≫ Spectrum.colimitInclusion B m from hincl m)
      k _).trans ?_
    rw [comm (hfactor m) k, ← Spectrum.map_comp_colimitInclusion (E := B) (le_max_left j l),
      Spectrum.stableHomotopyMap_comp]
    refine congrArg _ (Eq.trans (congrArg _ ?_) (comm hψnat k a).symm)
    have := congrArg (Spectrum.stableHomotopyMap (P.bordismMap hWm) k) eW
    simp only [← Function.comp_apply (f := Spectrum.stableHomotopyMap _ k),
      ← Spectrum.stableHomotopyMap_comp, P.bordismMap_comp] at this ⊢
    exact this
  · have hstage : ∀ z, Spectrum.stableHomotopyMap
        (Spectrum.colimitInclusion E i ≫ G) k z =
        Spectrum.stableHomotopyMap (Spectrum.colimitInclusion B i) k
          (Spectrum.stableHomotopyMap (α i) k z) := fun z => by
      rw [Spectrum.stableHomotopyMap_comp]
      exact comm (show _ = α i ≫ Spectrum.colimitInclusion B i from hincl i) k z
    rw [hstage, hstage] at e
    obtain ⟨j, hij, _, e⟩ := (Spectrum.stableHomotopyMap_colimitInclusion_eq_iff hB _ _).1 e
    have hαnat := comm ((σ.stageToBulk hn).naturality (homOfLE hij)).symm k
    rw [hαnat, hαnat] at e
    obtain ⟨a, ha⟩ := (hφ j k).2 (Spectrum.stableHomotopyMap (E.map (homOfLE hij)) k x)
    obtain ⟨b, hb⟩ := (hφ j k).2 (Spectrum.stableHomotopyMap (E.map (homOfLE hij)) k y)
    rw [← ha, ← hb, comm (hfactor j) k, comm (hfactor j) k] at e
    have hd : Disjoint ((S j).erase (n - 1)) (insert (n - 1) (auxiliary n)) :=
      Finset.disjoint_insert_right.2 ⟨Finset.notMem_erase _ _,
        (disjoint_stageCoords n j).mono_left (Finset.erase_subset _ _)⟩
    obtain ⟨W, g, g', hW, eW⟩ := P.exists_eq_avoiding _ hd hd
      ((S j).erase_subset (n - 1)) ((S j).erase_subset (n - 1)) ((hψ j k).1 e)
    rw [Finset.disjoint_insert_right] at hW
    obtain ⟨l, hl⟩ := exists_subset_stageCoords hW.2
    let m := max j l
    have hWm : W ⊆ (S m).erase (n - 1) := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hW.1 (e ▸ hx), stageCoords_mono n (le_max_right j l) (hl hx)⟩
    refine ⟨m, hij.trans (le_max_left j l), ?_⟩
    have hφnat : φ j ≫ E.map (homOfLE (le_max_left j l)) =
        P.bordismMap (g.trans hWm) ≫ φ m :=
      σ.plainBoundary_boundaryMap _ _ _ _ (stageCoords_mono n (le_max_left j l))
    rw [← homOfLE_comp hij (le_max_left j l), Functor.map_comp, Spectrum.stableHomotopyMap_comp,
      Function.comp_apply, Function.comp_apply, ← ha, ← hb, comm hφnat k, comm hφnat k,
      ← P.bordismMap_comp g hWm, Spectrum.stableHomotopyMap_comp, Function.comp_apply,
      Function.comp_apply, eW]

end Canon.StableHomotopy.StableSymmetryType.Splitting

end
