import Canon.Other.Proofs.Lemmas.StableHomotopy.HalfSmashSphere
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageBottom
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageConnectivity
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageRetract
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereExponent
import Canon.Other.Proofs.Lemmas.Topology.CompactGroupRetract

/-!
# The stable homotopy of the Thom spaces of the stages

The Mayer–Vietoris sequence of the cylinder decomposition shows by induction on the stage that the
stable homotopy of the Thom space of a stage is finitely generated up to an exponent when the stems
are, and that the bottom of the stage `L + 1` reaches all classes up to degree `(L + 1) d + L`, `d`
the number of coordinates of the datum.

## Main results

* `Canon.StableHomotopy.ThomDatum.exists_surjective_bottom`
* `Canon.StableHomotopy.ThomDatum.fgUpToExponent_stageThom`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum OnePoint LinkHomology Topology
open scoped unitInterval

namespace JoinStage

/-- For a group with a faithful orthogonal representation a stage is a retract of a finite union of
open convex sets. -/
theorem exists_retract_convexUnion {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
    {N : ℕ} {φ : K →* orthogonal N} (hφ : Continuous φ) (hφi : Function.Injective φ) (L : ℕ) :
    ∃ (d : ℕ) (U : Set (Fin (L + 1) → ℝ × EuclideanSpace ℝ (Fin d))),
      IsFiniteConvexUnion U ∧ ∃ (i : C(JoinStage K L, U)) (r : C(U, JoinStage K L)),
        r.comp i = ContinuousMap.id _ := by
  classical
  obtain ⟨d, s, i, r, hri⟩ := exists_retract_iUnion_ball hφ hφi
  let r' : EuclideanSpace ℝ (Fin d) → K := fun x =>
    if h : x ∈ ⋃ b ∈ s, Metric.ball b.1 b.2 then r ⟨x, h⟩ else 1
  have he : Continuous fun k => (i k).1 := continuous_subtype_val.comp i.continuous
  obtain ⟨V, R, hV, hKV, hR, hRe⟩ := JoinStage.exists_retract he
    (U := ⋃ b ∈ s, Metric.ball b.1 b.2)
    (isOpen_biUnion fun b _ => Metric.isOpen_ball) (Set.range_subset_iff.2 fun k => (i k).2)
    (r := r') (continuousOn_iff_continuous_domRestrict.2 (r.continuous.congr fun x => by
      simp only [Set.domRestrict_apply, r']
      rw [dif_pos x.2]))
    (fun k => (dif_pos (i k).2).trans (hri k)) L
  have hc : Continuous (position fun k => (i k).1 : JoinStage K L → _) := continuous_position he L
  choose ρ hρ hball using fun x : JoinStage K L =>
    Metric.isOpen_iff.1 hV _ (hKV ⟨x, rfl⟩)
  obtain ⟨t, ht⟩ := (isCompact_range hc).elim_finite_subcover
    (fun x => Metric.ball (position (fun k => (i k).1) x) (ρ x)) (fun _ => Metric.isOpen_ball)
    (Set.range_subset_iff.2 fun x => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (hρ x)⟩)
  let U := ⋃ b ∈ t.image fun x => (position (fun k => (i k).1) x, ρ x), Metric.ball b.1 b.2
  have hmem : ∀ x, position (fun k => (i k).1) x ∈ U := fun x => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht ⟨x, rfl⟩)
    exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hy, hxy⟩
  refine ⟨d, U, isFiniteConvexUnion_iUnion_ball _, ⟨_, hc.subtype_mk hmem⟩,
    ⟨fun y => R y.1, ?_⟩, ContinuousMap.ext hRe⟩
  · refine hR.comp_continuous continuous_subtype_val fun y => ?_
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    exact hball x hyb

/-- The projection of the half smash product of a stage with a sphere to the sphere has no kernel
on stable homotopy below the dimension of the sphere plus the stage. -/
theorem eq_zero_of_collapse_eq_zero {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [One K] (L : ℕ) {Y : TopCat.{0}} {y₀ : Y} {m : ℕ} (θ : SphereWedge m Unit ≃ₜ Y)
    (hθ : θ SphereWedge.base = y₀) {k : ℤ} (hk : k < (m : ℤ) + L)
    (c : (suspensionSpectrum (halfSmash (JoinStage K L) y₀)
      (HalfSmash.base (JoinStage K L) y₀)).StableHomotopyGroup k)
    (hc : stableHomotopyMap
      (suspensionMap (HalfSmash.collapse (JoinStage K L) y₀) rfl) k c = 0) : c = 0 := by
  let q : C(JoinStage K L, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hatp : HalfSmash.atPoint y₀ PUnit.unit y₀ = HalfSmash.base PUnit.{1} y₀ := HalfSmash.mk_base _
  have h₁ : stableHomotopyMap (suspensionMap (HalfSmash.map y₀ q) (HalfSmash.map_base q)) k c = 0 := by
    have e : (HalfSmash.atPoint y₀ PUnit.unit).comp (HalfSmash.collapse (JoinStage K L) y₀) =
        HalfSmash.map y₀ q := ContinuousMap.ext fun a => by
      induction a using HalfSmash.induction with
      | pair p => rfl
      | point => exact hatp
    refine Eq.trans ?_ ((congrArg _ hc).trans
      (stableHomotopyMap_zero (suspensionMap (HalfSmash.atPoint y₀ PUnit.unit) hatp) k))
    refine Eq.trans ?_ (stableHomotopyMap_suspensionMap_comp _ _ _ hatp k c).symm
    simp only [e]
  -- moved down by the sphere, the class is killed by the projection to a point
  let pair : C(JoinStage K L, JoinStage K L × PUnit.{1}) :=
    ⟨fun x => (x, PUnit.unit), continuous_id.prodMk continuous_const⟩
  let E := halfSmashSphereEquiv (JoinStage K L) θ hθ k
  have h₂ : plusHom q (k - m) (E c) = 0 :=
    (halfSmashSphereEquiv_map θ hθ q k c).symm.trans
      ((congrArg _ h₁).trans (map_zero (halfSmashSphereEquiv PUnit.{1} θ hθ k)))
  have h₃ : plusHom pair (k - m) (E c) = 0 :=
    eq_zero_of_plusHom_snd_eq_zero L PUnit.{1} (k - m) (by omega) _
      ((plusHom_plusHom _ pair _ _).trans (by
        rw [show (ContinuousMap.snd : C(JoinStage K L × PUnit.{1}, PUnit.{1})).comp pair = q from
          ContinuousMap.ext fun _ => rfl]
        exact h₂))
  have h₄ : E c = 0 := by
    rw [← plusHom_id (k - m) (E c), show ContinuousMap.id (JoinStage K L) =
      (ContinuousMap.fst : C(JoinStage K L × PUnit.{1}, JoinStage K L)).comp pair from
        ContinuousMap.ext fun _ => rfl, ← plusHom_plusHom, h₃, map_zero]
  exact E.map_eq_zero_iff.1 h₄

end JoinStage

namespace ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) (L : ℕ)

/-- The bottom of the next stage gives all stable classes up to its connectivity. -/
theorem exists_surjective_bottom (hN : D.N = ⊤) (K : ℤ)
    (hK : K ≤ ((L + 1) * Fintype.card ι : ℕ) + (L : ℤ)) :
    ∃ (Z : TopCat.{0}) (z₀ : Z) (j : C(Z, D.StageThom (L + 1)))
      (hj : j z₀ = D.stageBase (L + 1)), (∀ z, j z ∈ D.stageBottom L) ∧
        Function.Surjective (stableHomotopyMap (suspensionMap j hj) K) := by
  refine ⟨D.bottomSpace L, D.bottomBase L, ⟨Subtype.val, continuous_subtype_val⟩, rfl,
    fun z => z.2, fun c => ?_⟩
  let f := D.sideToBottom L
  let g := D.sideToSphere L
  have hf : f (HalfSmash.base _ _) = D.bottomBase L := D.sideToBottom_base L
  have hg : g (HalfSmash.base _ _) = vectorInfty ι L := D.sideToSphere_base L
  have hΘ : D.stageCylinderMap L (DoubleCylinder.base f g (HalfSmash.base _ _) (D.bottomBase L)) =
      D.stageBase (L + 1) := rfl
  have : CompactSpace (D.bottomSpace L) :=
    (D.bijective_bottomMap L).2.compactSpace (D.bottomMap L).continuous
  obtain ⟨c, rfl⟩ := (stableEquivalences_suspensionMap_of_bijective (D.stageCylinderMap L) hΘ
    (D.bijective_stageCylinderMap L hN) K).2 c
  have hd : cylinderBoundary f (D.bottomBase L) hg K c = 0 :=
    JoinStage.eq_zero_of_collapse_eq_zero L (compactifiedVectors (Fin (L + 1) × ι))
      (compactifiedVectors_base _) (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega) _ (suspensionMap_cylinderBoundary hg K c)
  obtain ⟨x, y, rfl⟩ := (cylinderBoundary_eq_zero_iff hf hg K c).1 hd
  -- the projection to the sphere has a section
  let s : C(vectorSphere ι L, D.sideSpace L) :=
    HalfSmash.atPoint (vectorInfty ι L) JoinStage.point
  have hs : s (vectorInfty ι L) = HalfSmash.base _ _ := HalfSmash.mk_base _
  let y' := stableHomotopyMap (suspensionMap s hs) K y
  have hy : stableHomotopyMap (suspensionMap g hg) K y' = y := by
    refine (stableHomotopyMap_suspensionMap_comp s hs g hg K y).trans ?_
    have e : suspensionMap (g.comp s) ((congrArg g hs).trans hg) =
        𝟙 (suspensionSpectrum (vectorSphere ι L) (vectorInfty ι L)) :=
      Eq.trans (by congr 1) suspensionMap_id
    exact (congrArg (fun φ => stableHomotopyMap φ K y) e).trans
      (congrFun (stableHomotopyMap_id _ K) y)
  refine ⟨x + stableHomotopyMap (suspensionMap f hf) K y', ?_⟩
  rw [show (stableHomotopyMap (cylinderRight f (D.bottomBase L) hg) K y) =
    stableHomotopyMap (cylinderLeft f g (HalfSmash.base _ _) (D.bottomBase L)) K
      (stableHomotopyMap (suspensionMap f hf) K y') from
      ((cylinderLeft_map_eq_cylinderRight_map hf hg K y').trans (congrArg _ hy)).symm]
  exact (stableHomotopyMap_suspensionMap_comp (Z' := doubleCylinderSpace f g _ _)
    (Z'' := D.StageThom (L + 1)) _ rfl (D.stageCylinderMap L) hΘ K _).symm.trans
    (congrArg _ (map_add (stableHomotopyHom _ K) x _))

/-- The stable homotopy of the Thom space of a stage is finitely generated up to an exponent when
each positive stem is killed by a positive number. -/
theorem fgUpToExponent_stageThom (hN : D.N = ⊤)
    (hφ : ∃ (N : ℕ) (φ : D.K →* orthogonal N), Continuous φ ∧ Function.Injective φ)
    (hstem : ∀ k : ℤ, 0 < k → ∃ e : ℕ, 0 < e ∧
      ∀ c : sphereSpectrum.StableHomotopyGroup k, e • c = 0) (k : ℤ) :
    FGUpToExponent
      ((suspensionSpectrum (D.StageThom L) (D.stageBase L)).StableHomotopyGroup k) := by
  obtain ⟨N, φ, hφ, hφi⟩ := hφ
  have hsphere := fgUpToExponent_sphereWedge hstem
  induction L generalizing k with
  | zero =>
    have : CompactSpace (sphereWedge 0 Unit) := inferInstanceAs (CompactSpace (SphereWedge 0 Unit))
    exact (hsphere 0 k).of_surjective
      (stableHomotopyHom (suspensionMap D.zeroStageMap rfl) k)
      (stableEquivalences_suspensionMap_of_bijective _ _ (D.bijective_zeroStageMap hN) k).2
  | succ L ih =>
    let f := D.sideToBottom L
    let g := D.sideToSphere L
    have hf : f (HalfSmash.base _ _) = D.bottomBase L := D.sideToBottom_base L
    have hg : g (HalfSmash.base _ _) = vectorInfty ι L := D.sideToSphere_base L
    have : CompactSpace (D.bottomSpace L) :=
      (D.bijective_bottomMap L).2.compactSpace (D.bottomMap L).continuous
    have hX : ∀ k, FGUpToExponent ((suspensionSpectrum (D.bottomSpace L)
        (D.bottomBase L)).StableHomotopyGroup k) := fun k =>
      ((ih (k - (Fintype.card ι : ℕ))).of_equiv
        (sphereSmashEquiv (D.StageThom L) (D.stageBase L) (Fintype.card ι) k).symm).of_surjective
        (stableHomotopyHom (suspensionMap (D.bottomMap L) (D.bottomMap_base L)) k)
        (stableEquivalences_suspensionMap_of_bijective _ _ (D.bijective_bottomMap L) k).2
    have hY : ∀ k, FGUpToExponent ((suspensionSpectrum (vectorSphere ι L)
        (vectorInfty ι L)).StableHomotopyGroup k) := fun k => by
      have : CompactSpace (sphereWedge (Fintype.card (Fin (L + 1) × ι)) Unit) :=
        inferInstanceAs (CompactSpace (SphereWedge (Fintype.card (Fin (L + 1) × ι)) Unit))
      let θ : C(sphereWedge (Fintype.card (Fin (L + 1) × ι)) Unit, vectorSphere ι L) :=
        ⟨compactifiedVectors (Fin (L + 1) × ι), (compactifiedVectors _).continuous⟩
      have hθ : θ SphereWedge.base = vectorInfty ι L := compactifiedVectors_base _
      exact (hsphere _ k).of_surjective (stableHomotopyHom (suspensionMap θ hθ) k)
        (stableEquivalences_suspensionMap_of_bijective θ hθ
          (compactifiedVectors (Fin (L + 1) × ι)).bijective k).2
    obtain ⟨d, U, hU, i, r, hri⟩ := JoinStage.exists_retract_convexUnion hφ hφi L
    have hA : FGUpToExponent ((suspensionSpectrum (D.sideSpace L)
        (HalfSmash.base _ _)).StableHomotopyGroup (k - ((1 : ℕ) : ℤ))) :=
      fgUpToExponent_halfSmash hU i r hri hY _
    have hΘ : D.stageCylinderMap L (DoubleCylinder.base f g (HalfSmash.base _ _)
        (D.bottomBase L)) = D.stageBase (L + 1) := rfl
    refine (((hX k).prod (hY k)).of_exact hA
      ((stableHomotopyHom (cylinderLeft f g (HalfSmash.base _ _) (D.bottomBase L)) k).coprod
        (stableHomotopyHom (cylinderRight f (D.bottomBase L) hg) k))
      (cylinderBoundary f (D.bottomBase L) hg k) fun b hb => ?_).of_surjective
        (stableHomotopyHom (suspensionMap (D.stageCylinderMap L) hΘ) k)
        (stableEquivalences_suspensionMap_of_bijective _ _
          (D.bijective_stageCylinderMap L hN) k).2
    obtain ⟨x, y, rfl⟩ := (cylinderBoundary_eq_zero_iff hf hg k b).1 hb
    exact ⟨(x, y), rfl⟩

end ThomDatum

end StableHomotopy

end Canon

end
