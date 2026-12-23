/-
An inner action off finitely many points of a closed surface is an isotopy to the identity.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GenusZeroMappingClass
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Complement
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.GenusZero
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Homeomorphisms of a closed surface that fix finitely many points

Let `f` be an orientation-preserving homeomorphism of a closed surface that fixes finitely many
points and acts as an inner automorphism on the fundamental group of the rest.  Off the points it
is isotopic to the identity.

Route: induction on the number of points.  With one point `p` filled in, an isotopy from the
identity drags `p` round a loop.  For negative Euler characteristic the class of the loop is
central, as `f` is the identity on the fundamental group at `p`, so trivial, and the isotopy is
deformed to fix `p`; the plane and the sphere are simply connected, and the torus and the annulus
are groups, whose translations bring `p` back.

## Main results

* `Surface.exists_isotopicThrough_fixing_of_group`
* `Surface.isotopicThrough_one_of_finite_compl`
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)
open Homeomorph (IsotopicThrough fixing)

noncomputable section

namespace Surface

/-- In a space homeomorphic to a topological group an isotopy can be chosen to keep any point
that its end keeps. -/
theorem exists_isotopicThrough_fixing_of_group {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (d : X ≃ₜ G) {x : X}
    {F : I → X ≃ₜ X} (hF : Continuous fun p : I × X => F p.1 p.2) (hF0 : F 0 = 1)
    (h1 : F 1 x = x) : IsotopicThrough (⊤ ⊓ fixing {x}) (F 1) 1 := by
  let L : I → X ≃ₜ X := fun t =>
    (d.trans (Homeomorph.mulLeft (d (F t x) * (d x)⁻¹))).trans d.symm
  have hv : Continuous fun t : I => d (F t x) * (d x)⁻¹ :=
    (d.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))).mul continuous_const
  have hL0 : L 0 = 1 := Homeomorph.ext fun y => by simp [L, hF0]
  have hL1 : L 1 = 1 := Homeomorph.ext fun y => by simp [L, h1]
  have hL' : Continuous fun p : I × X => (L p.1).symm p.2 := by
    show Continuous fun p : I × X => d.symm ((d (F p.1 x) * (d x)⁻¹)⁻¹ * d p.2)
    exact d.symm.continuous.comp
      ((hv.comp continuous_fst).inv.mul (d.continuous.comp continuous_snd))
  have h := Homeomorph.isotopicThrough_fixing_of_eq_track (G := ⊤) (L := L) (x := x) hF
    (fun _ => Subgroup.mem_top _) hF0 hL' (fun _ => Subgroup.mem_top _) hL0
    (fun t => by simp [L]) h1
  rwa [hL1] at h

variable {S : Type} [TopologicalSpace S] {g k : ℕ}

/-- The torus and the annulus are topological groups. -/
theorem IsOfType.exists_homeomorph_group (hS : IsOfType S g 0 k)
    (h : g = 1 ∧ k = 0 ∨ g = 0 ∧ k = 2) :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : Group G) (_ : IsTopologicalGroup G),
      Nonempty (S ≃ₜ G) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨d⟩ := hS.nonempty_homeomorph_standard
    exact ⟨Circle × Circle, inferInstance, inferInstance, inferInstance,
      ⟨d.trans torusHomeomorphStandard.symm⟩⟩
  · obtain ⟨d⟩ := nonempty_homeomorph_of_isOfType hS
      PuncturedPlane.isPuncturedSurface_toSphere.isOfType
    exact ⟨ℂˣ, inferInstance, inferInstance, inferInstance,
      ⟨d.trans (unitsHomeomorphNeZero (G₀ := ℂ)).symm⟩⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A point of an open subset of a surface is the centre of an embedded plane inside it. -/
theorem exists_isOpenEmbedding_plane (U : Opens M) (p : U) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → U, IsOpenEmbedding e ∧ e 0 = p := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ p)))
  let T := (OpenPartialHomeomorph.univBall (c p) r).trans c.symm
  have hT : T.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter,
      OpenPartialHomeomorph.symm_source]
    refine eq_univ_of_forall fun v => hball ?_
    rw [← OpenPartialHomeomorph.univBall_target (c p) hr]
    exact (OpenPartialHomeomorph.univBall (c p) r).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  refine ⟨T, T.isOpenEmbedding hT, ?_⟩
  show c.symm (OpenPartialHomeomorph.univBall (c p) r 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact c.left_inv (mem_chart_source _ p)

/-- The track of a point under an isotopy from the identity to a map which fixes it and acts
trivially on the fundamental group there is central. -/
theorem fromPath_track_mem_center {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {x : X}
    (hx : f x = x)
    (h : ∀ a, fundamentalGroupMulEquivOfPath ((Path.refl x).cast hx rfl)
      (map (f : C(X, X)) x a) = a)
    {F : I → X ≃ₜ X} (hF : Continuous fun p : I × X => F p.1 p.2) (hF0 : F 0 = 1) (hF1 : F 1 = f)
    {q : Path x x} (hq : ∀ t, q t = F t x) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ Subgroup.center (FundamentalGroup X x) := by
  let H : ContinuousMap.Homotopy (ContinuousMap.id X) (f : C(X, X)) :=
    ⟨⟨fun z => F z.1 z.2, hF⟩, fun y => by simp [hF0], fun y => by simp [hF1]⟩
  refine Subgroup.mem_center_iff.2 fun a => ?_
  induction a using Path.Homotopic.Quotient.ind with | mk r => ?_
  let rf : Path x x := (r.map f.continuous).cast hx.symm hx.symm
  have hrf : fromPath (Path.Homotopic.Quotient.mk rf) =
      fromPath (Path.Homotopic.Quotient.mk r) := by
    refine Eq.trans ?_ (h _)
    rw [show map (f : C(X, X)) x (fromPath (Path.Homotopic.Quotient.mk r)) =
        fromPath (Path.Homotopic.Quotient.mk (r.map f.continuous)) from rfl]
    have key : ∀ (z : X) (e : z = x) (r : Path z z),
        fromPath (Path.Homotopic.Quotient.mk (r.cast e.symm e.symm)) =
          fundamentalGroupMulEquivOfPath ((Path.refl x).cast e rfl)
            (fromPath (Path.Homotopic.Quotient.mk r)) := by
      rintro _ rfl r
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm
    exact key _ hx _
  have h2 := FundamentalGroup.fromPath_mk_eq_iff.2
    (PointPush.homotopic_trans_track H hq r (gc := rf) fun _ => rfl)
  rw [FundamentalGroup.fromPath_mk_trans, FundamentalGroup.fromPath_mk_trans, hrf] at h2
  exact h2.symm

variable [T2Space M] [CompactSpace M]

/-- Off finitely many fixed points an orientation-preserving homeomorphism of a closed surface
with an inner action on the fundamental group is isotopic to the identity. -/
theorem isotopicThrough_one_of_finite_compl (Sg : ClosedOriented M g) {f : M ≃ₜ M}
    (hf : Sg.orientation.HomeomorphPreserves Sg.orientation f) (U : Opens M)
    (hU : ((U : Set M)ᶜ).Finite) (hfix : ∀ q ∉ U, f q = q) (fU : U ≃ₜ U)
    (hfU : ∀ x, (fU x : M) = f x)
    (hinner : ∀ x, fU.Induces (MonoidHom.id (FundamentalGroup U x)) 1) :
    IsotopicThrough ⊤ fU 1 := by
  induction hn : ((U : Set M)ᶜ).ncard generalizing U with
  | zero =>
    have huniv : ∀ x, x ∈ U := fun x => by
      by_contra hx
      exact (ncard_ne_zero_of_mem (show x ∈ (U : Set M)ᶜ from hx) hU) hn
    let d : U ≃ₜ M :=
      (Homeomorph.setCongr (eq_univ_of_forall huniv)).trans (Homeomorph.Set.univ M)
    have hd : ∀ x, f (d x) = d (fU x) := fun x => (hfU x).symm
    rcases g with _ | g
    · exact (Sg.isotopicThrough_one_of_genus_zero hf).transfer d hd
    · obtain ⟨x⟩ : Nonempty M := Sg.isOfType.connectedSpace.toNonempty
      obtain ⟨q, hq⟩ := (hinner (d.symm x)).push_surjective (k := (d : C(U, M))) hd
        (FundamentalGroup.map_homeomorph_bijective d _).2
      refine (Sg.isOfType.isotopicThrough_one_of_conj (by omega) f q 1 fun a => ?_).transfer d hd
      rw [map_one]
      exact (hq a).symm
  | succ k ih =>
    obtain ⟨p, hp⟩ : ((U : Set M)ᶜ).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    let U' : Opens M := ⟨insert p (U : Set M), by
      rw [← isClosed_compl_iff]
      exact (hU.subset (compl_subset_compl.2 (subset_insert p _))).isClosed⟩
    have hU'c : (U' : Set M)ᶜ = (U : Set M)ᶜ \ {p} := by
      show (insert p (U : Set M))ᶜ = _
      ext x
      simp [and_comm]
    have hU' : ((U' : Set M)ᶜ).Finite := hU'c ▸ hU.sdiff
    have hn' : ((U' : Set M)ᶜ).ncard = k := by
      rw [hU'c, ncard_sdiff_singleton_of_mem hp, hn]
      omega
    have hmem : ∀ x, x ∈ U' ↔ f x ∈ U' := by
      have hcase : ∀ x, x ∉ U' → f x = x := fun x hx => hfix x fun h => hx (mem_insert_of_mem p h)
      refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · by_contra h
        exact h ((f.injective (hcase _ h)).symm ▸ hx)
      · by_contra h
        exact h (hcase x h ▸ hx)
    let fU' : U' ≃ₜ U' := f.subtype hmem
    obtain ⟨p', hp'p⟩ : ∃ p' : U', (p' : M) = p := ⟨⟨p, mem_insert p _⟩, rfl⟩
    have hp' : fU' p' = p' := Subtype.ext (show f p' = p' by rw [hp'p]; exact hfix p hp)
    -- the piece is the filled piece without the point
    let W : Set U' := {p'}ᶜ
    let j : W ≃ₜ U :=
      { toFun := fun z => ⟨z.1.1, z.1.2.resolve_left fun h => z.2 (Subtype.ext (h.trans hp'p.symm))⟩
        invFun := fun z => ⟨⟨z.1, mem_insert_of_mem p z.2⟩,
          fun h => hp (((congrArg Subtype.val (mem_singleton_iff.1 h)).trans hp'p :
            (z : M) = p) ▸ z.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let fW : W ≃ₜ W := (j.trans fU).trans j.symm
    have hfW : ∀ z, (fW z : U') = fU' z := fun z => Subtype.ext (hfU (j z))
    have hinnerW : ∀ z, fW.Induces (MonoidHom.id (FundamentalGroup W z)) 1 := fun z =>
      (hinner (j z)).push_surjective (k := (j.symm : C(U, W))) (f' := fW) (fun a => by simp [fW])
        (FundamentalGroup.map_homeomorph_bijective j.symm _).2
    have : CompactSpace M := inferInstance
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
    have hU'type := hn' ▸ Sg.isOfType.of_finite_compl U' hU'
    have : PathConnectedSpace U' := hU'type.pathConnectedSpace
    have : ConnectedSpace U' := hU'type.connectedSpace
    have hWtype := hU'type.compl_singleton_of_finite_compl p'
    have : PathConnectedSpace W := hWtype.pathConnectedSpace
    have : LocallyPathConnectedSpace U' := hU'type.locallyPathConnectedSpace
    let ι : C(W, U') := ⟨Subtype.val, continuous_subtype_val⟩
    have hsurj : ∀ z, Surjective (map ι z) :=
      (Canon.isPathConnected_compl_point_and_surjective
        (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ p' :
          p' ∈ Canon.manifoldInterior 2 U')).2
    obtain ⟨z₀⟩ : Nonempty W := inferInstance
    have hinner' : ∀ x, fU'.Induces (MonoidHom.id (FundamentalGroup U' x)) 1 := fun x =>
      ((hinnerW z₀).push_surjective (k := ι) (fun z => (hfW z).symm) (hsurj z₀)).change_base
        (PathConnectedSpace.somePath _ _)
    have hiso := ih U' hU' (fun q hq => hfix q fun h => hq (mem_insert_of_mem p h)) fU'
      (fun _ => rfl) hinner' hn'
    obtain ⟨F, hF, -, hF0, hF1, q, hq⟩ := exists_track_of_isotopicThrough_one hiso hp'
    let o := Sg.orientation.restrictOpens U'
    have hdeform : q.Homotopic (Path.refl p') → IsotopicThrough (⊤ ⊓ fixing {p'}) fU' 1 :=
      fun hqn => by
      have := isotopicThrough_fixing_of_homotopic_tracks (o := o) (G := ⊤) le_top
        (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
        BoundarylessManifold.isInteriorPoint hF (fun _ => Subgroup.mem_top _) hF0
        (F' := fun _ => 1) continuous_snd
        (fun _ => Subgroup.one_mem _) rfl hq (p' := Path.refl p') (fun _ => rfl) hqn
      rwa [hF1] at this
    have hfixp : IsotopicThrough (⊤ ⊓ fixing {p'}) fU' 1 := by
      by_cases hχ : 2 < 2 * g + k
      · refine hdeform (FundamentalGroup.fromPath_mk_eq_iff.1 ?_)
        rw [FundamentalGroup.fromPath_mk_refl]
        obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_plane U' p'
        have hcentral := fromPath_track_mem_center hp' (fun a => ?_) hF hF0 hF1 hq
        · rwa [hU'type.center_fundamentalGroup_eq_bot (by omega) p', Subgroup.mem_bot] at hcentral
        clear hdeform
        revert a
        subst he0
        have heM : IsOpenEmbedding (fun v => (e v : M)) := U'.2.isOpenEmbedding_subtypeVal.comp he
        have hdeg := hf.otherPreservingAt_of_fixed heM (p := 0)
          (congrArg Subtype.val hp' : f (e 0 : M) = (e 0 : M))
        refine mulEquivOfPath_map_eq_self_of_induces_one he hp' ?_ (f' := fW) hfW hinnerW
          (hWtype.isFreeGroup_of_puncture (by omega))
          (isMulTorsionFree_fundamentalGroup_opens Sg.orientation U') hsurj fun r hr => ?_
        · rw [Canon.isOrientationPreservingAt_iff] at hdeg ⊢
          refine hdeg.congr ?_
          filter_upwards [((fU'.continuous.comp he.continuous).continuousAt
            (x := 0)).preimage_mem_nhds (he.isOpen_range.mem_nhds ⟨0, hp'.symm⟩)] with v ⟨w, hw⟩
          show (heM.toOpenPartialHomeomorph _).symm (f (e v : M)) =
            (he.toOpenPartialHomeomorph e).symm (fU' (e v))
          rw [show f (e v : M) = (e w : M) from (congrArg Subtype.val hw).symm,
            show fU' (e v) = e w from hw.symm]
          exact (heM.toOpenPartialHomeomorph_left_inv _).trans
            (he.toOpenPartialHomeomorph_left_inv _).symm
        · exact hU'type.map_circle_ne_one (by omega) (D := fun v => e (r • v))
            (he.comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding) (by simp) _ fun _ => rfl
      · obtain ⟨rfl, hk⟩ | hgroup : g = 0 ∧ k ≤ 1 ∨ (g = 1 ∧ k = 0 ∨ g = 0 ∧ k = 2) := by omega
        · have := hU'type.subsingleton_fundamentalGroup hk p'
          exact hdeform (FundamentalGroup.fromPath_mk_eq_iff.1 (Subsingleton.elim _ _))
        · obtain ⟨G, _, _, _, ⟨d⟩⟩ := hU'type.exists_homeomorph_group hgroup
          have := exists_isotopicThrough_fixing_of_group d hF hF0 (by rw [hF1, hp'])
          rwa [hF1] at this
    -- restrict the isotopy to the piece
    obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hfixp
    choose L hL hLK using hK
    have hLp : ∀ t, L t p' = p' := fun t => (Homeomorph.mem_inf_fixing_singleton.1 (hL t)).2
    have hKW : ∀ q : I × W, K (q.1, q.2.1) ∈ W := fun q h => q.2.2
      ((L q.1).injective (((hLK q.1 q.2.1).trans (mem_singleton_iff.1 h)).trans (hLp q.1).symm))
    have hW : IsotopicThrough ⊤ fW 1 := Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun q => ⟨K (q.1, q.2.1), hKW q⟩, (K.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk hKW⟩,
        fun z => Subtype.ext ((hK0 z).trans (hfW z).symm), fun z => Subtype.ext (hK1 z),
        fun t => ⟨(L t).subtype fun x => not_congr ⟨fun h => by rw [h, hLp]; exact mem_singleton p',
          fun h => (L t).injective (h.trans (hLp t).symm)⟩, trivial,
          fun z => Subtype.ext (hLK t z)⟩⟩
    exact hW.transfer j.symm fun x => congrArg (fun y => j.symm (fU y)) (j.apply_symm_apply x)

end Surface
