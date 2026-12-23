import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Loops next to a set without loops

Let the loops of a set `R` be null. If near each point of a path arbitrarily small neighbourhoods
meet `R` in path connected sets, and some neighbourhood of it holds no loop that is not null, the
path is, with short ways into `R` at its ends, a path of `R`. So such loops are null as well.

## Main results

* `Canon.homotopic_refl_of_localSide`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {R : Set X}

/-- A loop is null if loops of `R` are and `R` is, near each of its points, in one part. -/
theorem homotopic_refl_of_localSide
    (hnull : ∀ ⦃y : X⦄ (η : Path y y), range η ⊆ R → η.Homotopic (Path.refl y)) {a : X}
    (γ : Path a a)
    (hloc : ∀ x ∈ range γ, ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsPathConnected (W ∩ R))
    (hsc : ∀ x ∈ range γ, ∃ B ∈ 𝓝 x, ∀ ⦃u v : X⦄ (p q : Path u v),
      range p ⊆ B → range q ⊆ B → p.Homotopic q) :
    γ.Homotopic (Path.refl a) := by
  -- the way into the set at each point of the loop
  choose B hB hBh using hsc
  choose W hW hWB hWR using fun x hx => hloc x hx _ (hB x hx)
  choose y hy using fun x hx => (hWR x hx).nonempty
  have hway : ∀ x hx, ∃ e : Path x (y x hx), range e ⊆ B x hx ∧
      ∀ z (hz : z ∈ range γ), x ∈ interior (W z hz) →
        ∃ (p : Path x (y z hz)) (η : Path (y z hz) (y x hx)),
          range p ⊆ B z hz ∧ range η ⊆ R ∧ mk e = (mk p).trans (mk η) := by
    intro x hx
    obtain ⟨V, ⟨hV, hVc⟩, hVB⟩ := (path_connected_basis x).mem_iff.1 (hB x hx)
    obtain ⟨W₀, hW₀, hW₀V, hW₀R⟩ := hloc x hx _ (Filter.inter_mem hV (hW x hx))
    obtain ⟨u, hu, huR⟩ := hW₀R.nonempty
    have hj := hVc.joinedIn x (mem_of_mem_nhds hV) u (hW₀V hu).1
    have hk := (hWR x hx).joinedIn u ⟨(hW₀V hu).2, huR⟩ (y x hx) (hy x hx)
    refine ⟨hj.somePath.trans hk.somePath, ?_, fun z hz hzx => ?_⟩
    · rw [Path.trans_range, union_subset_iff]
      exact ⟨range_subset_iff.2 fun t => hVB (hj.somePath_mem t),
        range_subset_iff.2 fun t => hWB x hx (hk.somePath_mem t).1⟩
    obtain ⟨V₁, ⟨hV₁, hV₁c⟩, hV₁B⟩ := (path_connected_basis x).mem_iff.1
      (Filter.inter_mem (hB x hx) (mem_interior_iff_mem_nhds.1 hzx))
    obtain ⟨W₁, hW₁, hW₁V, hW₁R⟩ := hloc x hx _ (Filter.inter_mem hV₁ (hW x hx))
    obtain ⟨v, hv, hvR⟩ := hW₁R.nonempty
    have hl := hV₁c.joinedIn x (mem_of_mem_nhds hV₁) v (hW₁V hv).1
    have hm := (hWR x hx).joinedIn v ⟨(hW₁V hv).2, hvR⟩ (y x hx) (hy x hx)
    have hn := (hWR z hz).joinedIn v ⟨(hV₁B (hW₁V hv).1).2, hvR⟩ (y z hz) (hy z hz)
    refine ⟨hl.somePath.trans hn.somePath, hn.somePath.symm.trans hm.somePath, ?_, ?_, ?_⟩
    · rw [Path.trans_range, union_subset_iff]
      exact ⟨range_subset_iff.2 fun t => hWB z hz (hV₁B (hl.somePath_mem t)).2,
        range_subset_iff.2 fun t => hWB z hz (hn.somePath_mem t).1⟩
    · rw [Path.trans_range, union_subset_iff, Path.symm_range]
      exact ⟨range_subset_iff.2 fun t => (hn.somePath_mem t).2,
        range_subset_iff.2 fun t => (hm.somePath_mem t).2⟩
    · have hB' : mk (hj.somePath.trans hk.somePath) = mk (hl.somePath.trans hm.somePath) := by
        refine Path.Homotopic.Quotient.eq.2 (hBh x hx _ _ ?_ ?_) <;>
          rw [Path.trans_range, union_subset_iff]
        · exact ⟨range_subset_iff.2 fun t => hVB (hj.somePath_mem t),
            range_subset_iff.2 fun t => hWB x hx (hk.somePath_mem t).1⟩
        · exact ⟨range_subset_iff.2 fun t => (hV₁B (hl.somePath_mem t)).1,
            range_subset_iff.2 fun t => hWB x hx (hm.somePath_mem t).1⟩
      rw [hB']
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (mk hn.somePath),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  choose e he hez using hway
  -- along short pieces the ways differ by a path of the set
  obtain ⟨t, ht₀, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z : range γ => γ ⁻¹' interior (W z z.2))
    (fun z => isOpen_interior.preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨⟨γ s, s, rfl⟩, mem_interior_iff_mem_nhds.2 (hW _ _)⟩
  have key : ∀ j, ∃ η : Path (y (γ (t 0)) ⟨_, rfl⟩) (y (γ (t j)) ⟨_, rfl⟩), range η ⊆ R ∧
      (mk (γ.subpath (t 0) (t j))).trans (mk (e (γ (t j)) ⟨_, rfl⟩)) =
        (mk (e (γ (t 0)) ⟨_, rfl⟩)).trans (mk η) := by
    intro j
    induction j with
    | zero =>
      refine ⟨Path.refl _, range_subset_iff.2 fun s => (hy _ _).2, ?_⟩
      rw [Path.subpath_self]
      simp
    | succ j ih =>
      obtain ⟨η, hηR, hη⟩ := ih
      obtain ⟨⟨z, hz⟩, hjz⟩ := hsub j
      have hlo : γ (t j) ∈ interior (W z hz) := hjz ⟨le_rfl, hmono j.le_succ⟩
      have hhi : γ (t (j + 1)) ∈ interior (W z hz) := hjz ⟨hmono j.le_succ, le_rfl⟩
      obtain ⟨p, α, hp, hα, hpe⟩ := hez _ ⟨_, rfl⟩ z hz hlo
      obtain ⟨q, β, hq, hβ, hqe⟩ := hez _ ⟨_, rfl⟩ z hz hhi
      have hstep : (mk (γ.subpath (t j) (t (j + 1)))).trans (mk q) = mk p := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        refine Path.Homotopic.Quotient.eq.2 (hBh z hz _ _ ?_ hp)
        rw [Path.trans_range, union_subset_iff, Path.range_subpath_of_le γ _ _ (hmono j.le_succ)]
        exact ⟨image_subset_iff.2 fun s hs => hWB z hz (interior_subset (hjz hs)), hq⟩
      refine ⟨(η.trans α.symm).trans β, ?_, ?_⟩
      · rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff,
          union_subset_iff]
        exact ⟨⟨hηR, hα⟩, hβ⟩
      rw [← Path.Homotopic.Quotient.eq.2
        ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t j) (t (j + 1))⟩]
      have hp' : mk p = (mk (e _ ⟨_, rfl⟩)).trans (mk α).symm := by
        rw [hpe, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [hqe, ← Path.Homotopic.Quotient.trans_assoc (mk (γ.subpath (t j) (t (j + 1)))), hstep,
        hp', Path.Homotopic.Quotient.trans_assoc (mk (e _ ⟨_, rfl⟩)),
        ← Path.Homotopic.Quotient.trans_assoc (mk (γ.subpath (t 0) (t j))), hη,
        Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨η, hηR, hη⟩ := key m
  have hclose : ∀ {u v : X} (hu : u ∈ range γ) (hv : v ∈ range γ), u = a → v = a →
      ∀ (δ : Path u v) (η : Path (y u hu) (y v hv)), range η ⊆ R →
      (mk δ).trans (mk (e v hv)) = (mk (e u hu)).trans (mk η) →
      ∀ (hu' : a = u) (hv' : a = v), (δ.cast hu' hv').Homotopic (Path.refl a) := by
    rintro u v hu hv rfl rfl δ η hηR hη - -
    rw [Path.Homotopic.Quotient.eq.2 (hnull η hηR), Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl] at hη
    have := congrArg (fun z => z.trans (mk (e _ hv)).symm) hη
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at this
    exact Path.Homotopic.Quotient.eq.1 (this.trans (Path.Homotopic.Quotient.mk_refl _).symm)
  have h0 : γ (t 0) = a := by rw [ht₀, γ.source]
  have h1 : γ (t m) = a := by rw [hm m le_rfl, γ.target]
  have h2 := hclose _ _ h0 h1 _ η hηR hη h0.symm h1.symm
  refine Path.Homotopic.trans ?_ h2
  refine Eq.subst (motive := fun p => γ.Homotopic p) ?_ (Path.Homotopic.refl γ)
  ext s
  show γ s = γ.subpath (t 0) (t m) s
  rw [ht₀, hm m le_rfl, Path.subpath_zero_one]
  rfl

end Canon

end
