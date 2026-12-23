import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift

/-!
# The boundary map of the homotopy fibre

A loop of the target gives a point of the homotopy fibre. This boundary map is trivial on the loops
coming from the source, and sends a class to the trivial one only when it comes from the source.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum} {n : ℕ}

/-- The point of the fibre given by a loop of the target. -/
def boundaryPoint (φ : E ⟶ F) (q : Path (F.base n) (F.base n)) : FibreSpace φ n :=
  ⟨(E.base n, q.toContinuousMap), q.source, q.target.trans (φ.map_base n).symm⟩

theorem continuous_boundaryPoint (φ : E ⟶ F) (n : ℕ) :
    Continuous (boundaryPoint φ : Path (F.base n) (F.base n) → FibreSpace φ n) :=
  (continuous_const.prodMk (ContinuousMap.continuous_of_continuous_uncurry _
    (Continuous.eval (F := Path (F.base n) (F.base n)) continuous_fst continuous_snd))).subtype_mk _

/-- The boundary map from the loops of the target to the homotopy fibre. -/
def fibreBoundary (φ : E ⟶ F) : F.loop ⟶ homotopyFibre φ where
  app n := ⟨boundaryPoint φ, continuous_boundaryPoint φ n⟩
  map_base _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))
  comm n t q := Subtype.ext (Prod.ext
    (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm (ContinuousMap.ext fun _ => rfl))

/-- A loop of the source cut off at a time, with the path from the base point to its image. -/
def cutPoint (φ : E ⟶ F) (a : I) (q : Path (E.base n) (E.base n)) : FibreSpace φ n :=
  ⟨(q a, ⟨fun s => φ.app n (q (a * s)), (map_continuous _).comp
      ((map_continuous q).comp (continuous_const.mul continuous_id))⟩),
    (congrArg (φ.app n) ((congrArg q (mul_zero a)).trans q.source)).trans (φ.map_base n),
    congrArg (φ.app n) (congrArg q (mul_one a))⟩

theorem continuous_cutPoint (φ : E ⟶ F) (n : ℕ) :
    Continuous fun z : Path (E.base n) (E.base n) × I => cutPoint φ z.2 z.1 :=
  ((Continuous.eval (F := Path (E.base n) (E.base n)) continuous_fst continuous_snd).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _
      (show Continuous fun r : (Path (E.base n) (E.base n) × I) × I =>
        φ.app n (r.1.1 (r.1.2 * r.2)) from (map_continuous (φ.app n)).comp
      (Continuous.eval (F := Path (E.base n) (E.base n)) (continuous_fst.comp continuous_fst)
        ((continuous_snd.comp continuous_fst).mul continuous_snd))))).subtype_mk _

/-- Cutting off, as a homotopy of maps of spectra. -/
def cutHomotopy (φ : E ⟶ F) : E.loop ⟶ (homotopyFibre φ).paths where
  app n := ⟨fun q => (⟨fun a => cutPoint φ a q, (continuous_cutPoint φ n).comp
      (continuous_const.prodMk continuous_id)⟩ : C(I, FibreSpace φ n)),
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_cutPoint φ n)⟩
  map_base n := ContinuousMap.ext fun a => Subtype.ext
    (Prod.ext rfl (ContinuousMap.ext fun _ => φ.map_base n))
  comm n t q := ContinuousMap.ext fun a => Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s => φ.comm n t (asPath q (a * s))))

/-- The boundary map is trivial on the loops that come from the source. -/
theorem Q_loopMap_fibreBoundary (φ : E ⟶ F) :
    stableEquivalences.Q.map (loopMap φ ≫ fibreBoundary φ) =
      stableEquivalences.Q.map (trivialMap E.loop (homotopyFibre φ)) := by
  refine (Q_map_eq_of_homotopy (cutHomotopy φ) ?_ ?_).symm
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun q => Subtype.ext (Prod.ext ?_
      (ContinuousMap.ext fun s => ?_)))
    · exact (asPath q).source
    · exact (congrArg (φ.app n) ((congrArg (asPath q) (zero_mul s)).trans (asPath q).source)).trans
        (φ.map_base n)
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun q => Subtype.ext (Prod.ext ?_
      (ContinuousMap.ext fun s => ?_)))
    · exact (asPath q).target
    · exact congrArg (φ.app n) (congrArg (asPath q) (one_mul s))

/-- The image under the boundary map of a loop read in the loop spectrum. -/
theorem mapLoop_fibreBoundary_reloop (φ : E ⟶ F) {m : ℕ}
    (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n)) :
    mapLoop (fibreBoundary φ) (F.reloop L) = fibreLoopOfTarget φ L :=
  GenLoop.ext _ _ fun _ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

/-- A point moving from the corner `(0, 0)` to the corner `(1, 1)` of the square along two sides. -/
def sideCorner (u : I) : ℝ × ℝ := (min (2 * (u : ℝ)) 1, max (2 * (u : ℝ) - 1) 0)

/-- A loop whose loop in the fibre is null is homotopic to the image of a loop of the source. -/
theorem exists_homotopic_mapLoop_of_null (φ : E ⟶ F) {m : ℕ}
    (L : Ω^ (Fin (m + 1)) (F.space n) (F.base n))
    (h : GenLoop.Homotopic (fibreLoopOfTarget φ L) GenLoop.const) :
    ∃ M : Ω^ (Fin (m + 1)) (E.space n) (E.base n), GenLoop.Homotopic L (mapLoop φ M) := by
  obtain ⟨H⟩ := h
  let G : I × (Fin m → I) → FibreSpace φ n := fun q => H q
  have hG : Continuous G := map_continuous H
  have hγ : Continuous fun q : (I × (Fin m → I)) × I => (G q.1).1.2 q.2 :=
    ((continuous_snd.comp continuous_subtype_val).comp (hG.comp continuous_fst)).eval continuous_snd
  have hbd : ∀ t, ∀ y ∈ Cube.boundary (Fin m), G (t, y) = (homotopyFibre φ).base n := fun t y hy =>
    (H.eq_fst t hy).trans ((fibreLoopOfTarget φ L).2 y hy)
  have h0 : ∀ y, G (0, y) = fibreLoopOfTarget φ L y := H.apply_zero
  have h1 : ∀ y, G (1, y) = (homotopyFibre φ).base n := H.apply_one
  have hmem : ∀ y : Fin (m + 1) → I, y ∈ Cube.boundary (Fin (m + 1)) →
      Fin.init y ∈ Cube.boundary (Fin m) ∨ y (Fin.last m) = 0 ∨ y (Fin.last m) = 1 := fun y
      ⟨i, hi⟩ => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
    · exact .inl ⟨l, hi⟩
    · exact .inr hi
  let M : Ω^ (Fin (m + 1)) (E.space n) (E.base n) :=
    ⟨⟨fun y => (G (unitInterval.symm (y (Fin.last m)), Fin.init y)).1.1,
      (continuous_fst.comp continuous_subtype_val).comp (hG.comp
        ((unitInterval.continuous_symm.comp (continuous_apply (Fin.last m))).prodMk
          (continuous_pi fun i : Fin m => continuous_apply i.castSucc)))⟩, fun y hy => by
      rcases hmem y hy with hb | h0' | h1'
      · exact congrArg (fun z : FibreSpace φ n => z.1.1) (hbd _ _ hb)
      · change (G (unitInterval.symm (y (Fin.last m)), Fin.init y)).1.1 = _
        rw [h0', unitInterval.symm_zero, h1]
        rfl
      · change (G (unitInterval.symm (y (Fin.last m)), Fin.init y)).1.1 = _
        rw [h1', unitInterval.symm_one, h0]
        rfl⟩
  let a : I × (Fin (m + 1) → I) → ℝ := fun z =>
    (1 - (z.2 (Fin.last m) : ℝ)) * (sideCorner z.1).1
  let b : I × (Fin (m + 1) → I) → ℝ := fun z =>
    (1 - (z.2 (Fin.last m) : ℝ)) * (sideCorner z.1).2 + z.2 (Fin.last m)
  have hs : Continuous fun z : I × (Fin (m + 1) → I) => (z.2 (Fin.last m) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
  have hu : Continuous fun z : I × (Fin (m + 1) → I) => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ha : Continuous a :=
    (continuous_const.sub hs).mul ((continuous_const.mul hu).min continuous_const)
  have hb : Continuous b :=
    ((continuous_const.sub hs).mul (((continuous_const.mul hu).sub continuous_const).max
      continuous_const)).add hs
  let K : I × (Fin (m + 1) → I) → F.space n := fun z =>
    (G (Set.projIcc 0 1 zero_le_one (a z), Fin.init z.2)).1.2 (Set.projIcc 0 1 zero_le_one (b z))
  have hK : Continuous K := hγ.comp (f := fun z : I × (Fin (m + 1) → I) =>
      ((Set.projIcc 0 1 zero_le_one (a z), Fin.init z.2), Set.projIcc 0 1 zero_le_one (b z)))
    (((continuous_projIcc.comp ha).prodMk
      (continuous_pi fun i : Fin m => (continuous_apply i.castSucc).comp continuous_snd)).prodMk
        (continuous_projIcc.comp hb))
  refine ⟨M, ⟨⟨⟨⟨K, hK⟩, fun y => ?_, fun y => ?_⟩, fun u y hy => ?_⟩⟩⟩
  · have ea : a (0, y) = 0 := by simp [a, sideCorner]
    have eb : b (0, y) = (y (Fin.last m) : ℝ) := by simp [b, sideCorner]
    change (G (Set.projIcc 0 1 zero_le_one (a (0, y)), Fin.init y)).1.2 _ = _
    rw [ea, eb, Set.projIcc_left, Set.projIcc_val, show (⟨0, _⟩ : I) = 0 from rfl, h0]
    exact congrArg L (Fin.snoc_init_self y)
  · have ea : a (1, y) = (unitInterval.symm (y (Fin.last m)) : ℝ) := by
      norm_num [a, sideCorner, unitInterval.coe_symm_eq]
    have eb : b (1, y) = 1 := by norm_num [b, sideCorner]
    change (G (Set.projIcc 0 1 zero_le_one (a (1, y)), Fin.init y)).1.2 _ = _
    rw [ea, eb, Set.projIcc_val, Set.projIcc_right]
    exact (G _).2.2
  · change K (u, y) = L.1 y
    rw [L.2 y hy]
    rcases hmem y hy with hb' | h0' | h1'
    · exact congrArg (fun z : FibreSpace φ n => z.1.2 (Set.projIcc 0 1 zero_le_one (b (u, y))))
        (hbd _ _ hb')
    · simp only [K, a, b, h0', Set.Icc.coe_zero, sub_zero, one_mul, add_zero, sideCorner]
      rcases le_total (2 * (u : ℝ)) 1 with hu' | hu'
      · rw [max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith), Set.projIcc_left]
        exact (G _).2.1
      · rw [min_eq_right hu', Set.projIcc_right, show (⟨1, _⟩ : I) = 1 from rfl, h1]
        rfl
    · simp only [K, a, b, h1', Set.Icc.coe_one, sub_self, zero_mul, zero_add]
      rw [Set.projIcc_left, Set.projIcc_right, show (⟨0, _⟩ : I) = 0 from rfl, h0]
      exact L.2 _ ⟨Fin.last m, Or.inr (by simp)⟩

end Spectrum

end StableHomotopy

end Canon

end
