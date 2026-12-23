import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains
import Canon.Other.Proofs.Manifold.RelativeCohomology

/-!
# First cocycles on small simplices

For an open cover a 1-cochain that is closed on the small 2-simplices is, on the small 1-simplices,
one cocycle of the space: by subdivision every 1-chain is, up to a boundary, a small one, and a
small chain that bounds, bounds a small chain. Coefficients are arbitrary.

## Main results

* `Canon.exists_cocycle_eq_on_small`
* `Canon.eq_of_eq_on_small`
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {ι : Type*} {U : ι → Set X}

/-- Every 1-chain is small up to a boundary. -/
theorem exists_smallChains_sub_boundary (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (d : singularChains X 1) :
    ∃ c ∈ smallChains U 1, ∃ w, singularBoundary X 1 w = d - c := by
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem hU hcover d).exists
  refine ⟨_, hr, ?_⟩
  have h₀ : ∀ c : singularChains X 0, chainHomotopy X 0 c = 0 := fun c ↦
    DFunLike.congr_fun (singularChains_addHom_ext (f := chainHomotopy X 0) (g := 0) fun σ ↦ by
      simp [chainHomotopy_toChain, subdivisionHomotopy]) c
  clear hr
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + chainHomotopy X 1 ((subdivideChain X 1)^[r] d), ?_⟩
    have h := singularBoundary_chainHomotopy ((subdivideChain X 1)^[r] d)
    rw [h₀, add_zero] at h
    rw [Function.iterate_succ_apply', map_add, hw, h]
    abel

/-- Two cocycles that agree on the small simplices are equal. -/
theorem eq_of_eq_on_small (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {f g : SingularSimplex X 1 → A} (hf : singularCoboundary X A 1 f = 0)
    (hg : singularCoboundary X A 1 g = 0)
    (h : ∀ σ : SingularSimplex X 1, (∃ i, range σ ⊆ U i) → f σ = g σ) : f = g := by
  funext σ
  obtain ⟨c, hc, w, hw⟩ := exists_smallChains_sub_boundary hU hcover σ.toChain
  have hsmall : evalChain f c = evalChain g c :=
    sub_eq_zero.1 (chainsOf_le (H := (evalChain f - evalChain g).ker) (fun τ hτ ↦ by
      simp [AddMonoidHom.mem_ker, h τ hτ]) hc)
  have hz : ∀ e : SingularSimplex X 1 → A, singularCoboundary X A 1 e = 0 →
      e σ = evalChain e c := fun e he ↦ by
    have h' := evalChain_singularCoboundary e w
    rw [he, hw, map_sub, evalChain_toChain] at h'
    exact sub_eq_zero.1 (h'.symm.trans (DFunLike.congr_fun (singularChains_addHom_ext
      (f := evalChain (0 : SingularSimplex X 2 → A)) (g := 0) fun τ ↦ by simp) w))
  rw [hz f hf, hz g hg, hsmall]

/-- A cochain closed on the small 2-simplices agrees on the small 1-simplices with a cocycle. -/
theorem exists_cocycle_eq_on_small (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : SingularSimplex X 1 → A)
    (hf : ∀ σ : SingularSimplex X 2, (∃ i, range σ ⊆ U i) →
      singularCoboundary X A 1 f σ = 0) :
    ∃ F : SingularSimplex X 1 → A, singularCoboundary X A 1 F = 0 ∧
      ∀ σ : SingularSimplex X 1, (∃ i, range σ ⊆ U i) → F σ = f σ := by
  have hclosed : ∀ c ∈ smallChains U 2, evalChain f (singularBoundary X 1 c) = 0 :=
    fun c hc ↦ chainsOf_le (H := ((evalChain f).comp (singularBoundary X 1)).ker) (fun τ hτ ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← evalChain_singularCoboundary,
        evalChain_toChain, hf τ hτ]) hc
  choose rep hrep bd hbd using exists_smallChains_sub_boundary hU hcover
  have key : ∀ (d : singularChains X 1), ∀ c ∈ smallChains U 1, ∀ w,
      singularBoundary X 1 w = d - c → evalChain f (rep d) = evalChain f c := fun d c hc w hw ↦ by
    obtain ⟨v, hv, hv'⟩ := exists_smallChains_boundary_eq hU hcover (sub_mem (hrep d) hc)
      (c := w - bd d) (by rw [map_sub, hw, hbd]; abel)
    have h := hclosed v hv
    rwa [hv', map_sub, sub_eq_zero] at h
  let Φ : singularChains X 1 →+ A := AddMonoidHom.mk' (fun d ↦ evalChain f (rep d)) fun a b ↦ by
    rw [key (a + b) (rep a + rep b) (add_mem (hrep a) (hrep b)) (bd a + bd b)
      (by rw [map_add, hbd, hbd]; abel), map_add]
  have hΦ : ∀ d, evalChain (fun σ ↦ Φ σ.toChain) d = Φ d := fun d ↦
    DFunLike.congr_fun (singularChains_addHom_ext fun σ ↦ evalChain_toChain _ σ) d
  refine ⟨fun σ ↦ Φ σ.toChain, funext fun τ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [← evalChain_toChain (singularCoboundary X A 1 _) τ, evalChain_singularCoboundary, hΦ]
    show evalChain f (rep _) = _
    rw [key _ 0 (zero_mem _) τ.toChain (sub_zero _).symm, map_zero]
    rfl
  · show evalChain f (rep _) = _
    rw [key _ _ (toChain_mem_chainsOf hσ) 0 (by simp), evalChain_toChain]

end Canon
