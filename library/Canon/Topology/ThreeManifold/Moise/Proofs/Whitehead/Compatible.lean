import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Step
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Two triangulations of class `C¹` become compatible everywhere

A locally compact, σ-compact space is covered by the compact shells of an exhaustion. Shells three
steps apart have disjoint neighbourhoods, so each of three classes of shells is treated at once,
and after three steps the two triangulations are compatible over the whole space.

## Main results

* `Canon.IsC1Triangulation.exists_compatible`
-/

open Set Filter Geometry Function
open scoped Topology

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {𝔄 : Set (OpenPartialHomeomorph M F)}
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}

/-- A locally compact, σ-compact space is covered by compact sets with open neighbourhoods forming
a locally finite family in which members three steps apart are disjoint. -/
theorem exists_compact_shells (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] :
    ∃ R V : ℕ → Set X, (∀ n, IsCompact (R n)) ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, R n ⊆ V n) ∧
      ⋃ n, R n = univ ∧ LocallyFinite V ∧ ∀ n m, n + 3 ≤ m → Disjoint (V n) (V m) := by
  classical
  set L : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  have hL0 : L 0 = ∅ := rfl
  refine ⟨fun n => L (n + 1) \ interior (L n), fun n => interior (L (n + 2)) \ L (n - 1),
    fun n => (L.isCompact _).diff isOpen_interior,
    fun n => isOpen_interior.sdiff (L.isCompact _).isClosed, fun n x hx => ?_, ?_, fun x => ?_,
    fun n m h => disjoint_left.2 fun x hx hx' => hx'.2 (L.subset
      (show n + 2 ≤ m - 1 by omega) (interior_subset hx.1))⟩
  · refine ⟨L.subset_interior_succ _ hx.1, fun h => ?_⟩
    rcases n with _ | m
    · simp [hL0] at h
    · exact hx.2 (L.subset_interior_succ _ h)
  · refine eq_univ_of_forall fun x => ?_
    have hex := L.exists_mem x
    rcases h : Nat.find hex with _ | m
    · exact absurd (h ▸ Nat.find_spec hex) (by simp [hL0])
    · exact mem_iUnion.2 ⟨m, h ▸ Nat.find_spec hex, fun hm =>
        Nat.find_min hex (h.symm ▸ m.lt_succ_self) (interior_subset hm)⟩
  · obtain ⟨k, hk⟩ := L.exists_mem x
    refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hk),
      (finite_Iic (k + 1)).subset fun n hn => ?_⟩
    obtain ⟨y, hyV, hy⟩ := hn
    by_contra h
    exact hyV.2 (L.subset (show k + 1 ≤ n - 1 by simp only [mem_Iic] at h; omega)
      (interior_subset hy))

/-- The union of the members in one residue class of a family covering the space three steps at a
time is closed. -/
theorem isClosed_biUnion_of_locallyFinite {X : Type*} [TopologicalSpace X] {R : ℕ → Set X}
    (hfin : LocallyFinite R) (hR : ∀ n, IsClosed (R n)) (S : Set ℕ) :
    IsClosed (⋃ n ∈ S, R n) := by
  rw [biUnion_eq_iUnion]
  exact (hfin.comp_injective Subtype.val_injective).isClosed_iUnion fun n => hR n

/-- Two triangulations of class `C¹` of a locally compact, σ-compact space become compatible
everywhere after homeomorphisms of the space. -/
theorem IsC1Triangulation.exists_compatible [T2Space M] [LocallyCompactSpace M]
    [SigmaCompactSpace M] (hat : IsC1Atlas 𝔄) (h𝔄 : ∀ p, ∃ φ ∈ 𝔄, p ∈ φ.source)
    (hf : IsC1Triangulation 𝔄 K f) (hg : IsC1Triangulation 𝔄 L g) :
    ∃ Φ Γ : M ≃ₜ M, IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧
      IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) univ := by
  obtain ⟨R, V, hR, hV, hRV, hcov, hfin, hdis⟩ := exists_compact_shells M
  have key : ∀ c, c ≤ 3 → ∃ (Φ Γ : M ≃ₜ M) (U : Set M),
      IsC1Triangulation 𝔄 K (Φ ∘ f) ∧ IsC1Triangulation 𝔄 L (Γ ∘ g) ∧ IsOpen U ∧
        (⋃ n ∈ {n | n % 3 < c}, R n) ⊆ U ∧ IsFacewiseCompatibleOn K (Φ ∘ f) L (Γ ∘ g) U := by
    intro c
    induction c with
    | zero =>
      refine fun _ => ⟨Homeomorph.refl M, Homeomorph.refl M, ∅, hf, hg, isOpen_empty, by simp,
        fun s _ => ?_⟩
      simp only [preimage_empty, inter_empty]
      exact ⟨continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩
    | succ c ih =>
      intro hc
      obtain ⟨Φ, Γ, U, hf', hg', hU, hRU, hcU⟩ := ih (by omega)
      obtain ⟨Φ', Γ', U', hf'', hg'', hU', hRU', hcU'⟩ :=
        hf'.exists_compatible_family hat hg' hU hcU
          (isClosed_biUnion_of_locallyFinite (hfin.subset hRV) (fun n => (hR n).isClosed) _) hRU
          (C := fun j => R (3 * j + c)) (V := fun j => V (3 * j + c)) (fun j => hR _)
          (fun j => hV _) (fun j => hRV _)
          (hfin.comp_injective (g := fun j => 3 * j + c)
            fun a b (hab : 3 * a + c = 3 * b + c) => by omega)
          (fun a b hab => by
            rcases lt_or_gt_of_ne hab with h | h
            · exact hdis _ _ (by omega)
            · exact (hdis _ _ (by omega)).symm)
          fun _ p _ => h𝔄 p
      refine ⟨Φ.trans Φ', Γ.trans Γ', U', hf'', hg'', hU', fun x hx => ?_, hcU'⟩
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show n % 3 < c + 1 from hn) with hn' | hn'
      · exact hRU' (Or.inl (mem_iUnion₂.2 ⟨n, hn', hxn⟩))
      · exact hRU' (Or.inr (mem_iUnion.2 ⟨n / 3, by
          rwa [show 3 * (n / 3) + c = n by omega]⟩))
  obtain ⟨Φ, Γ, U, hf', hg', -, hRU, hcU⟩ := key 3 le_rfl
  refine ⟨Φ, Γ, hf', hg', fun s hs => (hcU s hs).mono fun z hz => ⟨hz.1, ?_⟩⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ ((Φ ∘ f) z)))
  exact hRU (mem_iUnion₂.2 ⟨n, show n % 3 < 3 by omega, hn⟩)

end Canon
