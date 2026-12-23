import Canon.Algebra.Lie.Metrized.Casimir
import Canon.Lie.Casimir
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# The tower of centralizer algebras of an orthogonal or symplectic group

Let `V` be a vector space with a bilinear form `B` and let `G` be the group of the isometries of
`B`: the orthogonal group if `B` is symmetric and nondegenerate, the symplectic group if `B` is
alternating and nondegenerate. The endomorphisms of the tensor powers of `V` that commute with `G`
form a tower of algebras, `End_G(V^{⊗0}) ⊆ End_G(V^{⊗1}) ⊆ End_G(V^{⊗2}) ⊆ …`, by `a ↦ a ⊗ 1`. It
has two families of elements, the crossings and the hooks. They are the images of the generators of
Brauer's algebra, with the parameter `dim V` in the orthogonal case and `-dim V` in the symplectic
case.

* `Published5.centralizerAlgebra B n`: the algebra `End_G(V^{⊗n})`.
* `Published5.centralizerAlgebra.incl B n`: the inclusion of the `n`-th algebra in the next one.
* `Published5.centralizerAlgebra.crossing B i`: the exchange of the factors `i` and `i + 1`, with
  the sign `-1` in the symplectic case.
* `Published5.centralizerAlgebra.hook B i`: the pairing of the factors `i` and `i + 1` by `B`,
  followed by the invariant element of `V ⊗ V` at their place.
-/

open TensorProduct

namespace Published5

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The `n`-th **centralizer algebra** `End_G(V^{⊗n})` of a vector space `V` with a bilinear form
`B`: the endomorphisms `a` of the `n`-th tensor power with `a ∘ (g ⊗ ⋯ ⊗ g) = (g ⊗ ⋯ ⊗ g) ∘ a` for
every linear isomorphism `g` that preserves `B`. For a nondegenerate symmetric form `G` is the full
orthogonal group, for a nondegenerate alternating form the symplectic group.

Convention: the form may be any bilinear form over any field; the source takes the complex groups `O(N)` and `Sp(N)`.

See more: tuba-wenzl-braided p.19 -/
noncomputable def centralizerAlgebra (B : LinearMap.BilinForm k V) (n : ℕ) :
    Subalgebra k (Module.End k (⨂[k]^n V)) :=
  Subalgebra.centralizer k
    (Set.range fun g : B.IsometryEquiv B =>
      PiTensorProduct.map fun _ => g.toLinearEquiv.toLinearMap)

namespace centralizerAlgebra

variable {B : LinearMap.BilinForm k V} {n : ℕ}

theorem mem_iff {a : Module.End k (⨂[k]^n V)} :
    a ∈ centralizerAlgebra B n ↔ ∀ (g : B.IsometryEquiv B) (x : ⨂[k]^n V),
      PiTensorProduct.map (fun _ => g.toLinearEquiv.toLinearMap) (a x) =
        a (PiTensorProduct.map (fun _ => g.toLinearEquiv.toLinearMap) x) := by
  rw [centralizerAlgebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun g => LinearMap.ext_iff

theorem splitFactor_map (i : Fin (n + 1)) (g : V →ₗ[k] V) (x : ⨂[k]^(n + 1) V) :
    TensorPower.splitFactor k V i (PiTensorProduct.map (fun _ => g) x) =
      TensorProduct.map (PiTensorProduct.map fun _ => g) g (TensorPower.splitFactor k V i x) := by
  suffices h : (TensorPower.splitFactor k V i).toLinearMap ∘ₗ PiTensorProduct.map (fun _ => g) =
      TensorProduct.map (PiTensorProduct.map fun _ => g) g ∘ₗ
        (TensorPower.splitFactor k V i).toLinearMap from LinearMap.congr_fun h x
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [TensorPower.splitFactor, PiTensorProduct.tmulEquiv_symm_apply]

/-- The **inclusion** `a ↦ a ⊗ 1` of a centralizer algebra in the next one: `a` acts on the first
`n` factors, the last factor stays.

See more: tuba-wenzl-braided p.13 -/
noncomputable def incl (B : LinearMap.BilinForm k V) (n : ℕ) :
    centralizerAlgebra B n →ₐ[k] centralizerAlgebra B (n + 1) :=
  ((((TensorPower.splitFactor k V (Fin.last n)).symm.conjAlgEquiv k).toAlgHom.comp
    (Module.End.rTensorAlgHom k (⨂[k]^n V) V)).comp (centralizerAlgebra B n).val).codRestrict _
      fun a => mem_iff.2 fun g x => by
        let e := TensorPower.splitFactor k V (Fin.last n)
        have h : ∀ y, e.symm (TensorProduct.map (PiTensorProduct.map fun _ =>
            g.toLinearEquiv.toLinearMap) g.toLinearEquiv.toLinearMap y) =
              PiTensorProduct.map (fun _ => g.toLinearEquiv.toLinearMap) (e.symm y) := fun y => by
          rw [LinearEquiv.symm_apply_eq, splitFactor_map, LinearEquiv.apply_symm_apply]
        change PiTensorProduct.map _ (e.symm (LinearMap.rTensor V a.1 (e x))) =
          e.symm (LinearMap.rTensor V a.1 (e (PiTensorProduct.map _ x)))
        rw [← h, splitFactor_map]
        congr 1
        generalize e x = y
        induction y with
        | zero => simp
        | tmul u v => simp [mem_iff.1 a.2 g u]
        | add u v hu hv => simp only [map_add, hu, hv]

open scoped Classical in
/-- The **crossing** `Tᵢ`: the permutation of the factors `i` and `i + 1` of the tensor power, and
for an alternating form the negative of this permutation. The number `i` starts from `0`.

Convention: in the symplectic case, for which the source gives no formula, the sign `-1` is the one with which the relation `Eᵢ Tᵢ = Eᵢ` of Brauer's algebra holds, with the parameter `-dim V`; for a form that is not alternating, also outside the source's two cases, there is no sign.

See more: tuba-wenzl-braided p.19 -/
noncomputable def crossing (B : LinearMap.BilinForm k V) (i : Fin (n + 1)) :
    centralizerAlgebra B (n + 2) :=
  (if B.IsAlt then -1 else 1 : k) •
    ⟨(PiTensorProduct.reindex k (fun _ => V) (Equiv.swap i.castSucc i.succ)).toLinearMap,
      mem_iff.2 fun g x => PiTensorProduct.map_reindex (fun _ => g.toLinearEquiv.toLinearMap) _ x⟩

/-- The factors `i` and `i + 1` of a tensor power, pulled out. -/
noncomputable def splitPair (k V : Type*) [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i : Fin (n + 1)) : ⨂[k]^(n + 2) V ≃ₗ[k] ⨂[k]^n V ⊗[k] (V ⊗[k] V) :=
  (TensorPower.splitFactor k V i.succ).trans
    ((TensorProduct.congr (TensorPower.splitFactor k V i) (.refl k V)).trans
      (TensorProduct.assoc k _ V V))

theorem splitPair_map (i : Fin (n + 1)) (g : V →ₗ[k] V) (x : ⨂[k]^(n + 2) V) :
    splitPair k V i (PiTensorProduct.map (fun _ => g) x) =
      TensorProduct.map (PiTensorProduct.map fun _ => g) (TensorProduct.map g g)
        (splitPair k V i x) := by
  simp only [splitPair, LinearEquiv.trans_apply, splitFactor_map]
  generalize TensorPower.splitFactor k V i.succ x = y
  induction y with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, splitFactor_map,
      LinearEquiv.refl_apply]
    generalize TensorPower.splitFactor k V i u = z
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b => simp

variable [FiniteDimensional k V]

theorem map_casimirTensor (g : B.IsometryEquiv B) :
    TensorProduct.map g.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap
      (LieAlgebra.casimirTensor B) = LieAlgebra.casimirTensor B := by
  unfold LieAlgebra.casimirTensor
  split_ifs with hB
  · let e := LinearEquiv.ofBijective B hB
    have h1 : ∀ c : Module.Dual k V ⊗[k] V,
        TensorProduct.map g.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap
          (LinearMap.rTensor V e.symm.toLinearMap c) = LinearMap.rTensor V e.symm.toLinearMap
            (TensorProduct.congr g.toLinearEquiv.symm.dualMap g.toLinearEquiv c) := fun c => by
      induction c with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul φ y =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.congr_tmul]
        congr 1
        rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.eq_symm_apply]
        ext z
        have h := g.map_app' (e.symm φ) (g.toLinearEquiv.symm z)
        rw [show B (e.symm φ) = φ from e.apply_symm_apply φ] at h
        simpa [e] using h
    have h2 : ∀ c : Module.Dual k V ⊗[k] V, dualTensorHomEquiv k V V
        (TensorProduct.congr g.toLinearEquiv.symm.dualMap g.toLinearEquiv c) =
          g.toLinearEquiv.toLinearMap ∘ₗ dualTensorHomEquiv k V V c ∘ₗ
            g.toLinearEquiv.symm.toLinearMap := fun c => by
      induction c with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]
      | tmul φ y => ext z; simp
    refine (h1 _).trans (congrArg _ ((dualTensorHomEquiv k V V).injective ?_))
    rw [h2, LinearEquiv.apply_symm_apply]
    ext z
    simp
  · exact map_zero _

/-- The **hook** `Eᵢ = 1 ⊗ ẽ ⊗ 1` at the factors `i` and `i + 1`, the number `i` starting from `0`:
the endomorphism `ẽ` of `V ⊗ V` sends `v ⊗ w` to `B(w, v) ∑ eₐ ⊗ eᵃ`, for a basis `eₐ` and its dual
basis `eᵃ`, `B(eₐ, eᵇ) = δₐᵇ`. So its square is `dim V` times itself for a symmetric form, and
`-dim V` times itself for an alternating form.

Convention: for a degenerate form the hook is `0`.

See more: tuba-wenzl-braided p.14
See more: tuba-wenzl-braided p.19 -/
noncomputable def hook (B : LinearMap.BilinForm k V) (i : Fin (n + 1)) :
    centralizerAlgebra B (n + 2) :=
  ⟨(splitPair k V i).symm ∘ₗ LinearMap.lTensor (⨂[k]^n V)
      ((TensorProduct.lift B.flip).smulRight (LieAlgebra.casimirTensor B)) ∘ₗ splitPair k V i,
    mem_iff.2 fun g x => by
      apply (splitPair k V i).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, splitPair_map,
        LinearEquiv.apply_symm_apply]
      generalize splitPair k V i x = y
      induction y with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u w =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.smulRight_apply,
          map_smul, map_casimirTensor]
        congr 2
        induction w with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a b => simp⟩

end centralizerAlgebra

end Published5
