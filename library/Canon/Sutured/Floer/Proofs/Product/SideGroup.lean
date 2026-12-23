/-
The fundamental group of a side of the sutures.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Parts
import Canon.KnotFloer.Proofs.Fibred.Inclusions

/-!
# The fundamental group of a side of the sutures

A side of a sutured manifold is a deformation retract of the part of the edge of its piece on that
side, along the collars.  So it carries the fundamental group of the manifold when that part carries
the one of the piece.

## Main results

* `FarFloer.Sutured.bijective_map_of_part`
-/

noncomputable section

open Set Filter Topology Function Manifold
open Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {e : M → N}

/-- A side of the sutures of a manifold embedded onto a piece carries the fundamental group of the
manifold when the part of the edge of the piece on that side carries that of the piece. -/
theorem bijective_map_of_part (he : IsEmbedding e) (hr : range e = P.side)
    (hbd : e '' (𝓡∂ 3).boundary M = P.edge) {R : Set M} {a : ℝ} (hs : γ.IsSideOfPiece P e R a)
    (hcol : ∀ i p, 0 ≤ a * P.sign (e (γ.collar i p)) ↔ 0 ≤ a * p.2) {S : Set N}
    (hS : S = {n | P.height n = 0 ∧ 0 ≤ a * P.sign n}) (hc : IsPathConnected S)
    (hb : ∀ (h : S ⊆ P.side) (x : S),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x)) :
    IsConnected R ∧ ∀ x : R, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, M)) x) := by
  subst hS
  have ha := hs.abs_eq
  have haa : a * a = 1 := by nlinarith [sq_abs a]
  -- the part of the boundary over the part of the edge
  set R' : Set M := {y | y ∈ (𝓡∂ 3).boundary M ∧ 0 ≤ a * P.sign (e y)}
  have hmem : ∀ y : M, y ∈ R' ↔ e y ∈ {n | P.height n = 0 ∧ 0 ≤ a * P.sign n} := fun y => by
    refine and_congr_left fun _ => ?_
    rw [← he.injective.mem_set_image, hbd]
    rfl
  let eR : R' ≃ₜ ↥{n | P.height n = 0 ∧ 0 ≤ a * P.sign n} :=
    (he.homeomorphImage R').trans (Homeomorph.setCongr (by
      ext n
      refine ⟨?_, fun hn => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hmem y).1 hy
      · obtain ⟨y, rfl⟩ := hr.ge (show n ∈ P.side from hn.1.ge)
        exact ⟨y, (hmem y).2 hn, rfl⟩))
  let E : M ≃ₜ ↥P.side := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  let incl : C(R', M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : ∀ x : R', Bijective (FundamentalGroup.map incl x) := fun x => by
    have hsub : {n | P.height n = 0 ∧ 0 ≤ a * P.sign n} ⊆ P.side := fun n hn => hn.1.ge
    have h1 : Bijective (FundamentalGroup.map ((E : C(M, P.side)).comp incl) x) := by
      have hcomp : (E : C(M, P.side)).comp incl =
          (ContinuousMap.inclusion hsub).comp (eR : C(R', _)) := rfl
      rw [hcomp, funext fun v => FundamentalGroup.map_comp_apply
        (ContinuousMap.inclusion hsub) (eR : C(R', _)) x v]
      exact (hb hsub _).comp (FundamentalGroup.map_homeomorph_bijective eR x)
    rw [funext fun v => FundamentalGroup.map_comp_apply (E : C(M, P.side)) incl x v] at h1
    exact (Bijective.of_comp_iff' (FundamentalGroup.map_homeomorph_bijective E _) _).1 h1
  -- the side is a deformation retract of it along the collars
  let G : I → ℝ → ℝ := fun u t => t + a * max 0 (u - |t|)
  have hGc : Continuous (uncurry G) := by
    simp only [G, uncurry_def]
    fun_prop
  have hGfix : ∀ u : I, ∀ t, 1 ≤ |t| → G u t = t := fun u t ht => by
    simp [G, max_eq_left (by linarith [u.2.2] : (u : ℝ) - |t| ≤ 0)]
  have hGmul : ∀ u t, 0 ≤ a * t → a * G u t = max (a * t) u := fun u t ht => by
    have : a * t = |t| := by rw [← abs_of_nonneg ht, abs_mul, ha, one_mul]
    calc a * G u t = a * t + a * a * max 0 (u - |t|) := by simp only [G]; ring
      _ = max (a * t) u := by rw [haa, one_mul, this, ← max_add_add_left]; simp
  let lift : I × R' → (𝓡∂ 3).boundary M := fun p => γ.collarLift (G p.1) ⟨p.2, p.2.2.1⟩
  have hlift : Continuous lift := (γ.continuous_collarLift hGc hGfix).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  -- it stays over the part of the edge and ends in the side
  have hkey : ∀ u, ∀ y : R', (lift (u, y) : M) ∈ R' ∧ ((y : M) ∈ R → (lift (u, y) : M) = y) ∧
      ((u : ℝ) = 1 → (lift (u, y) : M) ∈ R) := by
    rintro u ⟨y, hy, hya⟩
    by_cases hcol : ∃ i, (⟨y, hy⟩ : (𝓡∂ 3).boundary M) ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, hp⟩ := hcol
      obtain rfl : y = γ.collar i (z, t) := (congrArg Subtype.val hp).symm
      have hl : (lift (u, ⟨_, hy, hya⟩) : M) = γ.collar i (z, G u t) := by
        show (γ.collarLift (G u) ⟨_, hy⟩ : M) = _
        rw [← hp, γ.collarLift_apply]
        rfl
      rw [hcol] at hya
      rw [hl]
      refine ⟨⟨γ.collar_subset i (mem_range_self _), ?_⟩, fun hR => ?_, fun hu => ?_⟩
      · rw [hcol, hGmul u t hya]
        exact hya.trans (le_max_left _ _)
      · have h1 : 1 ≤ a * t := (hs.mem_collar i (z, t)).1 hR
        rw [hGfix u t ?_]
        rwa [← abs_of_nonneg hya, abs_mul, ha, one_mul] at h1
      · rw [hs.mem_collar]
        show 1 ≤ a * G u t
        rw [hGmul u t hya, hu]
        exact le_max_right _ _
    · push Not at hcol
      have hl : lift (u, ⟨y, hy, hya⟩) = ⟨y, hy⟩ := γ.collarLift_of_notMem _ hcol
      rw [hl]
      exact ⟨⟨hy, hya⟩, fun _ => rfl, fun _ =>
        (hs.mem_off y hy fun i ⟨p, hp⟩ => hcol i ⟨p, Subtype.ext hp⟩).2 hya⟩
  have hlift0 : ∀ y : R', (lift (0, y) : M) = y := fun y => congrArg Subtype.val
    (γ.collarLift_eq_self fun _ _ t _ => show G 0 t = t by simp [G])
  have hRR' : R ⊆ R' := fun y hy => by
    refine ⟨hs.subset_boundary hy, ?_⟩
    by_cases hcol : ∃ i, y ∈ range (γ.collar i)
    · obtain ⟨i, p, rfl⟩ := hcol
      rw [hcol]
      exact zero_le_one.trans ((hs.mem_collar i p).1 hy)
    · push Not at hcol
      exact (hs.mem_off y (hs.subset_boundary hy) hcol).1 hy
  let ret : C(R', R) := ⟨fun y => ⟨lift (1, y), (hkey 1 y).2.2 rfl⟩,
    (continuous_subtype_val.comp (hlift.comp (by fun_prop))).subtype_mk _⟩
  let inc : C(R, R') := ContinuousMap.inclusion hRR'
  have hret : ret.comp inc = ContinuousMap.id R :=
    ContinuousMap.ext fun x => Subtype.ext ((hkey 1 (inc x)).2.1 x.2)
  let H : I × R' → R' := fun p => ⟨lift p, (hkey p.1 p.2).1⟩
  have hH : Continuous H := (continuous_subtype_val.comp hlift).subtype_mk _
  -- the side is connected
  have hR'c : IsPathConnected R' := by
    have := isPathConnected_iff_pathConnectedSpace.1 hc
    exact isPathConnected_iff_pathConnectedSpace.2
      (eR.symm.surjective.pathConnectedSpace eR.symm.continuous)
  have : PathConnectedSpace R' := isPathConnected_iff_pathConnectedSpace.1 hR'c
  have hsurj : Surjective ret := fun x => ⟨inc x, congrArg (fun f : C(R, R) => f x) hret⟩
  have : PathConnectedSpace R := hsurj.pathConnectedSpace ret.continuous
  refine ⟨(isPathConnected_iff_pathConnectedSpace.2 ‹_›).isConnected, fun x => ?_⟩
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(R, M)) = incl.comp inc := rfl
  rw [hcomp, funext fun v => FundamentalGroup.map_comp_apply incl inc x v]
  refine (hincl _).comp ⟨fun g g' hg => ?_, fun g => ?_⟩
  · have hid : Injective (FundamentalGroup.map (ContinuousMap.id R) x) := by
      refine (fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk p => exact hq
    refine fundamentalGroup_map_injective_of_homotopic
      (hret ▸ ContinuousMap.Homotopic.refl _ : (ContinuousMap.id R).Homotopic (ret.comp inc)) hid ?_
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply, hg]
  · induction g using Path.Homotopic.Quotient.ind with | mk q => ?_
    have hbase : ∀ u, H (u, inc x) = inc x := fun u => Subtype.ext ((hkey u (inc x)).2.1 x.2)
    have hx : ret (inc x) = x := congrArg (fun f : C(R, R) => f x) hret
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((q.map ret.continuous).cast hx.symm hx.symm)), Path.Homotopic.Quotient.eq.2 ?_⟩
    exact ⟨(Path.Homotopy.symm
      { toFun := fun p => H (p.1, q p.2)
        continuous_toFun := hH.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
        map_zero_left := fun t => Subtype.ext (hlift0 (q t))
        map_one_left := fun t => rfl
        prop' := fun u t ht => by
          rcases ht with rfl | rfl
          · show H (u, q 0) = q 0
            rw [q.source]
            exact hbase u
          · show H (u, q 1) = q 1
            rw [q.target]
            exact hbase u } : Path.Homotopy _ _)⟩

end FarFloer.Sutured
