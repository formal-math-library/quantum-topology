/-
A periodic point of the stretched representative off one orbit of monogons.
-/
import Canon.Lemmas.Surface.FatGraph.CycleSurjective
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.PeriodicPoint
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Candidate
import Canon.Surface.NielsenThurstonTypes.Proofs.SizeBound
import Canon.Surface.NielsenThurstonTypes.Proofs.Spine

/-!
# A periodic point off one orbit of monogons

When the removed points of a closed surface of genus `g ≥ 2` are one orbit, one of them a monogon
of an efficient representative, some other point has period at most `2 g` under the stretched
representative.

Route: the surface is the glued panels, so the stretched map of the panels permutes their
punctures transitively; hence every boundary cycle is a monogon and gives one puncture
(`Surface.FatGraph.FatMap.GluingData.exists_periodic`), so the graph with its boundary cycles
filled has the Euler characteristic of the surface and rank `2 g`.

## Main results

* `Surface.exists_periodicPoint_of_isMonogon`: the periodic point.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g : ℕ}

open FatGraph

/-- **A periodic point off one orbit of monogons.** -/
theorem exists_periodicPoint_of_isMonogon (hS : IsPuncturedSurface ι g 0) (hg : 2 ≤ g)
    (U : Opens S) {G : FatGraph} (gm : FatMap G G) (θ : G.blowUp.Thickening ≃ₜ U)
    (φ : homeoGroup o (∅ : Set S)) (ψ χ : homeoGroup (o.restrictOpens U) (∅ : Set U))
    (gb : WalkMap G.blowUp G.blowUp) (F : C(G.blowUp.Space, G.blowUp.Space)) (q : S)
    (hfin : (U : Set S)ᶜ.Finite) (hres : ∀ x : U, (ψ.1 x : S) = φ.1 x)
    (hw : gb.word = gm.blowUpWord) (hF : gb.IsSpaceMap F)
    (hH : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((χ.1 : C(U, U)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (D : gm.GluingData) (horbit : (U : Set S)ᶜ = range fun i => φ.1^[i] q)
    (hmono : ∀ d, TendsTo (fun p => ι (θ p)) d (ι q) → D.IsMonogon d)
    (H : D.toFolding.panels.Space ≃ₜ Sbar)
    (hQ : H '' D.toFolding.punctures = (range fun x : U => ι x)ᶜ)
    (hconj : ∀ s : U, ι (ψ.1 s) = H (D.toFolding.stretch (H.symm (ι s)))) :
    ∃ (x : S) (k : ℕ), x ∈ U ∧ 1 ≤ k ∧ k ≤ 2 * g ∧ φ.1^[k] x = x := by
  have := hS.1.t2Space
  have hι := hS.2.1
  have hsurj : Surjective ι :=
    range_eq_univ.1 (compl_empty_iff.1 ((ncard_eq_zero hS.2.2.1).1 hS.2.2.2))
  -- the representative is the stretched map everywhere
  have hall : ∀ s, ι (φ.1 s) = H (D.toFolding.stretch (H.symm (ι s))) := fun s =>
    congrFun (Continuous.ext_on (f := fun s => ι (φ.1 s))
      (g := fun s => H (D.toFolding.stretch (H.symm (ι s)))) (dense_of_finite_compl hS hfin)
      (hι.continuous.comp φ.1.continuous)
      (H.continuous.comp (D.toFolding.stretch.continuous.comp
        (H.symm.continuous.comp hι.continuous)))
      fun s hs => by
        show ι (φ.1 s) = _
        rw [← hres ⟨s, hs⟩]
        exact hconj ⟨s, hs⟩) s
  have hiter : ∀ (i : ℕ) s,
      D.toFolding.stretch^[i] (H.symm (ι s)) = H.symm (ι (φ.1^[i] s)) := by
    intro i
    induction i with
    | zero => exact fun s => rfl
    | succ i ih =>
      intro s
      rw [iterate_succ_apply', ih, iterate_succ_apply', hall, H.symm_apply_apply]
  -- the punctures are the removed points
  have hmem : ∀ x : D.toFolding.panels.Space,
      x ∈ D.toFolding.punctures ↔ ∃ s ∉ U, H.symm (ι s) = x := by
    intro x
    rw [← H.injective.mem_set_image, hQ]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := hsurj (H x)
      exact ⟨s, fun hsU => hx ⟨⟨s, hsU⟩, hs⟩, by rw [hs, H.symm_apply_apply]⟩
    · rintro ⟨s, hs, rfl⟩ ⟨y, hy⟩
      have he : (y : S) = s := hι.injective (hy.trans (H.apply_symm_apply _))
      exact hs (he ▸ y.2)
  -- one orbit
  obtain ⟨a, b, hab, he⟩ := hfin.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => φ.1^[i] q) fun i => horbit ▸ mem_range_self i
  have hperiod : IsPeriodicPt φ.1 (b - a) q := by
    refine (φ.1.injective.iterate a) ?_
    rw [← iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact he.symm
  have horb : ∀ x ∈ D.toFolding.punctures, ∀ y ∈ D.toFolding.punctures,
      ∃ i : ℕ, D.toFolding.stretch^[i] x = y := by
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := (hmem x).1 hx
    obtain ⟨t, ht, rfl⟩ := (hmem y).1 hy
    obtain ⟨i, rfl⟩ := (horbit ▸ hs : s ∈ range fun i => φ.1^[i] q)
    obtain ⟨j, rfl⟩ := (horbit ▸ ht : t ∈ range fun i => φ.1^[i] q)
    have hle : i ≤ (b - a) * i := Nat.le_mul_of_pos_left i (Nat.sub_pos_of_lt hab)
    refine ⟨(b - a) * i - i + j, ?_⟩
    rw [hiter, ← iterate_add_apply, add_right_comm, Nat.sub_add_cancel hle, add_comm,
      iterate_add_apply, (hperiod.mul_const i).eq]
  -- a monogon
  have hq : q ∉ U := fun h => (horbit.ge ⟨0, rfl⟩ : q ∈ (U : Set S)ᶜ) h
  have hsurf := hS.comp_val hfin
  obtain ⟨d, hd⟩ := exists_tendsTo_puncture hS hfin θ hq
  have hG : G.IsConnected :=
    ⟨nonempty_dart_of_homeomorph hsurf θ, exists_isWalk_of_homeomorph hsurf θ⟩
  obtain ⟨π, hπ⟩ := D.exists_facePerm
  have hmarked : G.marked = ∅ :=
    FatMap.GluingData.marked_eq_empty hπ horb (Classical.choice hG.1)
  obtain ⟨e, rfl⟩ : ∃ e, Sum.inl e = d := by
    rcases d with e | ⟨u, -⟩
    · exact ⟨e, rfl⟩
    · exact absurd u.2 (by simp [hmarked])
  -- the rank
  have hcount : D.toFolding.punctures.ncard = 0 + (U : Set S)ᶜ.ncard := by
    rw [← ncard_image_of_injective _ H.injective, hQ]
    exact hsurf.2.2.2
  have hrank : Module.finrank ℚ G.ClosedCycles = 2 * g := by
    have h1 := two_mul_card_vertex_sub_card_dart_blowUp hsurf θ
    have h2 := hG.two_mul_finrank_closedCycles
    rw [card_vertex_blowUp hmarked, ← Nat.card_congr (blowUpEquiv hmarked), ← hcount,
      D.toFolding.ncard_punctures hmarked] at h1
    omega
  obtain ⟨k, hk, x, hx, hkx⟩ := D.exists_periodic horb hG (hmono _ hd : D.IsMonogonFace e)
    (fun f hf => FatMap.exists_chainMap_eq hG hmarked gm hw hF θ χ.1 hH hf) (by omega)
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  obtain ⟨s, hs⟩ := hsurj (H x)
  have hxs : H.symm (ι s) = x := by rw [hs, H.symm_apply_apply]
  refine ⟨s, k, by_contra fun hsU => hx ((hmem x).2 ⟨s, hsU, hxs⟩), hk1, hrank ▸ hk2, ?_⟩
  refine hι.injective (H.symm.injective ?_)
  rw [← hiter, hxs]
  exact hkx

end Surface
