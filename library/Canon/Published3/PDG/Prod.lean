import Canon.Algebra.PDG.Module
import Mathlib.LinearAlgebra.Prod

/-!
# The direct sum of two p-DG modules

The pairs of elements of two p-DG modules over the same p-DG algebra form a p-DG module. It is the
product and the coproduct of the two modules in the category of p-DG modules.

## Main definition

* `Published3.PDG.prod M N`: the direct sum of the p-DG modules `M` and `N`.
-/

noncomputable section

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}

/-- The pairs of homogeneous elements of the same degree form a grading of the pairs. -/
theorem isInternal_prodGrading (M N : PDG.Mod A) :
    DirectSum.IsInternal fun i => (M.grading i).prod (N.grading i) := by
  obtain ⟨hMi, hMt⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  obtain ⟨hNi, hNt⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
  have hfst (i : ℤ) : (⨆ (j) (_ : j ≠ i), (M.grading j).prod (N.grading j)) ≤
      (⨆ (j) (_ : j ≠ i), M.grading j).comap (LinearMap.fst k _ _) := iSup₂_le fun j hj y hy =>
    le_iSup₂ (f := fun j (_ : j ≠ i) => M.grading j) j hj (Submodule.mem_prod.1 hy).1
  have hsnd (i : ℤ) : (⨆ (j) (_ : j ≠ i), (M.grading j).prod (N.grading j)) ≤
      (⨆ (j) (_ : j ≠ i), N.grading j).comap (LinearMap.snd k _ _) := iSup₂_le fun j hj y hy =>
    le_iSup₂ (f := fun j (_ : j ≠ i) => N.grading j) j hj (Submodule.mem_prod.1 hy).2
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => Submodule.disjoint_def.2 fun x hx hx' => Prod.ext
      (Submodule.disjoint_def.1 (hMi i) _ (Submodule.mem_prod.1 hx).1 (hfst i hx'))
      (Submodule.disjoint_def.1 (hNi i) _ (Submodule.mem_prod.1 hx).2 (hsnd i hx')))
    (eq_top_iff.2 fun x _ => ?_)
  have hM : (⨆ i, M.grading i) ≤
      (⨆ i, (M.grading i).prod (N.grading i)).comap (LinearMap.inl k _ _) := iSup_le fun i m hm =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_prod.2 ⟨hm, zero_mem _⟩)
  have hN : (⨆ i, N.grading i) ≤
      (⨆ i, (M.grading i).prod (N.grading i)).comap (LinearMap.inr k _ _) := iSup_le fun i n hn =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_prod.2 ⟨zero_mem _, hn⟩)
  have h1 : x.1 ∈ ⨆ i, M.grading i := hMt ▸ Submodule.mem_top
  have h2 : x.2 ∈ ⨆ i, N.grading i := hNt ▸ Submodule.mem_top
  have h := add_mem (Submodule.mem_comap.1 (hM h1)) (Submodule.mem_comap.1 (hN h2))
  rwa [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h

/-- The direct sum `M ⊕ N` of two p-DG modules over the same p-DG algebra: the pairs `(m, n)`, with
the action, the grading and the differential of the components. It is both the product and the
coproduct of `M` and `N` in the abelian category of p-DG modules.

See more: khovanov-qi-approach-categorification-some p.14
See more: standard notion (direct sum of two p-DG modules) -/
def prod (M N : PDG.Mod A) : PDG.Mod A where
  carrier := M.carrier × N.carrier
  grading i := (M.grading i).prod (N.grading i)
  d := M.d.prodMap N.d
  isInternal := isInternal_prodGrading M N
  smul_mem _ _ _ _ ha hx := ⟨M.smul_mem ha hx.1, N.smul_mem ha hx.2⟩
  map_mem i _ hx := ⟨M.map_mem i _ hx.1, N.map_mem i _ hx.2⟩
  leibniz a x := Prod.ext (M.leibniz a x.1) (N.leibniz a x.2)
  pow_eq_zero := (map_pow (LinearMap.prodMapRingHom k M.carrier N.carrier) (M.d, N.d) p).symm.trans
    ((congrArg _ (Prod.ext M.pow_eq_zero N.pow_eq_zero)).trans (map_zero _))

end Published3.PDG
