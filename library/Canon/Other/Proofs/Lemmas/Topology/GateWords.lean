import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Paths as words in the gates of a cover

Let a space be covered by open pieces such that two pieces meet in path connected gates, each
marked by a point. Then up to homotopy every path between marked points is a word
whose letters are paths inside one piece from one marked point to another, so a property of path
classes that holds at the start and is kept by such letters holds of all of them. In simply
connected pieces the letters are determined by their ends.

## Main results

* `Canon.induction_on_gates`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two paths in a simply connected subset with the same ends are homotopic. -/
theorem IsSimplyConnected.mk_eq_mk {U : Set X} (hU : IsSimplyConnected U) {a b : X}
    (p q : Path a b) (hp : range p ⊆ U) (hq : range q ⊆ U) : mk p = mk q := by
  have := hU.simplyConnectedSpace
  let i : ∀ (r : Path a b), range r ⊆ U → Path (⟨a, hp ⟨0, p.source⟩⟩ : U) ⟨b, hp ⟨1, p.target⟩⟩ :=
    fun r hr => { toFun := fun t => ⟨r t, hr ⟨t, rfl⟩⟩
                  continuous_toFun := r.continuous.subtype_mk _
                  source' := Subtype.ext r.source
                  target' := Subtype.ext r.target }
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (i p hp) (i q hq)
  exact Path.Homotopic.Quotient.eq.2 ⟨(F.map ⟨Subtype.val, continuous_subtype_val⟩)⟩

variable {ι κ : Type*}

/-- Induction on path classes from a marked point along the letters of a gated cover. -/
theorem induction_on_gates {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {m : κ → X} {M : κ → Set X}
    (hm : ∀ g, m g ∈ M g) (hM : ∀ g, IsPathConnected (M g))
    (hgate : ∀ i j x, i ≠ j → x ∈ U i → x ∈ U j → ∃ g, x ∈ M g ∧ M g ⊆ U i ∩ U j)
    {g₀ : κ} {P : ∀ g, Quotient (m g₀) (m g) → Prop} (h₀ : P g₀ (Quotient.refl _))
    (hstep : ∀ i g g' (p : Path (m g) (m g')), range p ⊆ U i → m g ∈ U i → m g' ∈ U i →
      ∀ w, P g w → P g' (w.trans (mk p)))
    {g : κ} (w : Quotient (m g₀) (m g)) : P g w := by
  induction w using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨t, ht₀, htmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    fun s _ => mem_iUnion.2 (hcov (γ s))
  choose j hj using hsub
  let head : ∀ k, Path (m g₀) (γ (t k)) := fun k => (γ.subpath 0 (t k)).cast γ.source.symm rfl
  have hseg : ∀ k, range (γ.subpath (t k) (t (k + 1))) ⊆ U (j k) := fun k => by
    rw [Path.range_subpath]
    rintro _ ⟨u, hu, rfl⟩
    exact hj k (uIcc_of_le (htmono (Nat.le_succ k)) ▸ hu)
  have key : ∀ k, ∃ (h : κ) (v : Quotient (m g₀) (m h)) (q : Path (m h) (γ (t k))),
      P h v ∧ range q ⊆ U (j k) ∧ mk (head k) = v.trans (mk q) := by
    intro k
    induction k with
    | zero =>
      refine ⟨g₀, Quotient.refl _, head 0, h₀, ?_, (Quotient.refl_trans _).symm⟩
      rintro _ ⟨s, rfl⟩
      simp only [head, Path.cast_coe]
      have : γ.subpath 0 (t 0) s ∈ γ '' uIcc 0 (t 0) := Path.range_subpath γ 0 (t 0) ▸ ⟨s, rfl⟩
      obtain ⟨u, hu, e⟩ := this
      rw [← e]
      exact hj 0 ⟨by simp_all, by
        rw [ht₀, uIcc_self, mem_singleton_iff] at hu
        rw [hu, ← ht₀]
        exact htmono (Nat.le_succ 0)⟩
    | succ k ih =>
      obtain ⟨h, v, q, hv, hq, hhead⟩ := ih
      have hsucc : mk (head (k + 1)) = v.trans (mk (q.trans (γ.subpath (t k) (t (k + 1))))) := by
        rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, ← hhead,
          ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨((Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm).pathCast
          γ.source.symm rfl⟩
      have hrange : range (q.trans (γ.subpath (t k) (t (k + 1)))) ⊆ U (j k) := by
        rw [Path.trans_range]; exact union_subset hq (hseg k)
      rcases eq_or_ne (j k) (j (k + 1)) with e | e
      · exact ⟨h, v, _, hv, e ▸ hrange, hsucc⟩
      · obtain ⟨h', hxM, hMU⟩ := hgate _ _ (γ (t (k + 1))) e
          (hj k ⟨htmono (Nat.le_succ k), le_rfl⟩) (hj (k + 1) ⟨le_rfl, htmono (Nat.le_succ _)⟩)
        let r : Path (m h') (γ (t (k + 1))) := ((hM h').joinedIn _ (hm h') _ hxM).somePath
        have hr : range r ⊆ M h' := range_subset_iff.2 (JoinedIn.somePath_mem _)
        let p : Path (m h) (m h') := (q.trans (γ.subpath (t k) (t (k + 1)))).trans r.symm
        have hp : range p ⊆ U (j k) := by
          rw [Path.trans_range, Path.symm_range]
          exact union_subset hrange (hr.trans (hMU.trans inter_subset_left))
        refine ⟨h', v.trans (mk p), r,
          hstep _ h h' p hp (hq ⟨0, q.source⟩) (hMU (hm h')).1 v hv,
          hr.trans (hMU.trans inter_subset_right), ?_⟩
        rw [hsucc]
        simp [p, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨h, v, q, hv, hq, hhead⟩ := key n
  have htn : γ (t n) = m g := by rw [hn n le_rfl]; exact γ.target
  have he : mk γ = v.trans (mk (q.cast rfl htn.symm)) := by
    have hcast : ∀ (y : X) (e : y = m g) (δ : Path (m g₀) y) (q : Path (m h) y),
        mk δ = v.trans (mk q) → mk (δ.cast rfl e.symm) = v.trans (mk (q.cast rfl e.symm)) := by
      rintro y rfl δ q hδ
      exact hδ
    rw [← hcast _ htn (head n) q hhead]
    congr 1
    ext s
    simp [head, Path.subpath, hn n le_rfl]
  rw [he]
  refine hstep (j n) h g _ (by simpa using hq) (hq ⟨0, q.source⟩) ?_ v hv
  exact hq ⟨1, q.target.trans htn⟩

end Canon
