/-
The locally finite-dimensional objects of the category `Rep_q(G)` over a field.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf
import Canon.Lemmas.Hopf.Representation

/-!
# Locally finite-dimensional objects of `Rep_q(G)`

Let `G` be a connected reductive group with weight lattice `Λ` and `q` a unit of a field `k`, for
instance a root of unity.  An object of `Rep_q(G)` is locally finite-dimensional when every
vector lies in a finite-dimensional subobject, that is, in a finite-dimensional subspace that is
stable under the quantum group and is the sum of its homogeneous parts.  These objects form a
monoidal subcategory.

## Main definitions

* `QuantumGroup.LusztigRep.isLocallyFiniteDim G k q`: the property.
* `QuantumGroup.LocallyFiniteLusztigRep G k q`: the full monoidal subcategory.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The property of an object of `Rep_q(G)` over a field that every vector lies in a
finite-dimensional subobject: a subspace that is stable under the quantum group and is the sum
of its homogeneous parts. -/
def LusztigRep.isLocallyFiniteDim (G : ReductiveDatum I Λ) (k : Type u) [Field k] (q : kˣ) :
    ObjectProperty (LusztigRep G k q) := fun V =>
  ∀ v : V.V, ∃ N : Submodule k V.V, v ∈ N ∧ Module.Finite k N ∧
    (∀ a, ∀ w ∈ N, V.ρ a w ∈ N) ∧ N ≤ ⨆ x, N ⊓ V.weight x

/-- The category `Rep_q(G)` of the locally finite-dimensional modules over Lusztig's form
`U_q^L` of the quantum group of the connected reductive group with root datum `G`, at a unit `q`
of a field `k`, whose weights lie in the weight lattice `Λ`: the full subcategory of
`QuantumGroup.LusztigRep G k q` of the objects in which every vector lies in a finite-dimensional
subobject.  An object carries its decomposition into the weight spaces of the elements `x` of
`Λ`, on which `K_μ` acts as `q ^ ⟨x, μ⟩` and the binomial elements by the values of that weight.

See more: ganev-jordan-safronov p.7
Convention: the third of the passage's five categories, over any field and unit `q`; weights are a grading by `Λ` kept by morphisms, as at a root of unity Cartan values may not determine them; the action does where simple coroots separate `Λ`; integrable, as local finiteness implies. -/
abbrev LocallyFiniteLusztigRep (G : ReductiveDatum I Λ) (k : Type u) [Field k] (q : kˣ) :
    Type _ :=
  (LusztigRep.isLocallyFiniteDim G k q).FullSubcategory

namespace LusztigRep

variable {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- Every vector of a tensor product of two locally finite-dimensional objects lies in a
finite-dimensional subobject. -/
theorem exists_finite_subobject_tensor {X Y : LusztigRep G k q}
    (hX : isLocallyFiniteDim G k q X) (hY : isLocallyFiniteDim G k q Y) (t : X.V ⊗[k] Y.V) :
    ∃ P : Submodule k (X.V ⊗[k] Y.V), t ∈ P ∧ Module.Finite k P ∧
      (∀ a, ∀ w ∈ P, RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ a w ∈ P) ∧
      P ≤ ⨆ z, P ⊓ Submodule.tensorGrading X.weight Y.weight z := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨⊥, Submodule.zero_mem _, inferInstance,
      fun a w hw => by rw [(Submodule.mem_bot k).1 hw, map_zero]; exact Submodule.zero_mem _,
      bot_le⟩
  | tmul v w =>
    obtain ⟨N, hvN, hN, hNρ, hNg⟩ := hX v
    obtain ⟨M, hwM, hM, hMρ, hMg⟩ := hY w
    set P : Submodule k (X.V ⊗[k] Y.V) :=
      LinearMap.range (TensorProduct.map N.subtype M.subtype) with hP
    have hmem : ∀ n ∈ N, ∀ m ∈ M, n ⊗ₜ[k] m ∈ P := fun n hn m hm =>
      ⟨(⟨n, hn⟩ : N) ⊗ₜ[k] (⟨m, hm⟩ : M), rfl⟩
    refine ⟨P, hmem v hvN w hwM, Module.Finite.range _, fun a u hu => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := hu
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | tmul n m =>
        let _ := RestrictedUq.hopfAlgebraOfIsFiniteType G.latticeDatum k q G.isFiniteType
        rw [TensorProduct.map_tmul, RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType,
          Hopf.tensorRep_eq_sum, LinearMap.sum_apply]
        exact Submodule.sum_mem _ fun i _ => hmem _ (hNρ _ n n.2) _ (hMρ _ m m.2)
      | add s s' hs hs' => rw [map_add, map_add]; exact Submodule.add_mem _ hs hs'
    · rintro u ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | tmul n m =>
        have hout : ∀ x, ∀ a ∈ N, a ∈ X.weight x → ∀ b ∈ M,
            a ⊗ₜ[k] b ∈ ⨆ z, P ⊓ Submodule.tensorGrading X.weight Y.weight z := by
          intro x a haN hax b hb
          have hb' := hMg hb
          clear hb
          induction hb' using Submodule.iSup_induction' with
          | mem y b hb =>
            exact Submodule.mem_iSup_of_mem (x + y)
              ⟨hmem a haN b hb.1, Submodule.tmul_mem_tensorGrading hax hb.2⟩
          | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
          | add b b' _ _ h h' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h h'
        rw [TensorProduct.map_tmul]
        suffices hsum : ∀ a ∈ ⨆ x, N ⊓ X.weight x,
            a ⊗ₜ[k] (m : Y.V) ∈ ⨆ z, P ⊓ Submodule.tensorGrading X.weight Y.weight z from
          hsum n (hNg n.2)
        intro a ha
        induction ha using Submodule.iSup_induction' with
        | mem x a ha => exact hout x a ha.1 ha.2 m m.2
        | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
        | add a a' _ _ h h' => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h h'
      | add s s' hs hs' => rw [map_add]; exact Submodule.add_mem _ hs hs'
  | add s t hs ht =>
    obtain ⟨N, hsN, hN, hNρ, hNg⟩ := hs
    obtain ⟨M, htM, hM, hMρ, hMg⟩ := ht
    refine ⟨N ⊔ M, Submodule.add_mem _ (Submodule.mem_sup_left hsN)
      (Submodule.mem_sup_right htM), Submodule.finite_sup N M, fun a u hu => ?_,
      sup_le (hNg.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_left))
        (hMg.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_right))⟩
    obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hNρ a n hn))
      (Submodule.mem_sup_right (hMρ a m hm))

/-- The trivial object is locally finite-dimensional, and so is the tensor product of two
locally finite-dimensional objects. -/
instance isMonoidal_isLocallyFiniteDim : (isLocallyFiniteDim G k q).IsMonoidal where
  prop_unit _ := ⟨⊤, Submodule.mem_top, inferInstanceAs (Module.Finite k (⊤ : Submodule k k)),
    fun _ _ _ => Submodule.mem_top, by
      simp only [top_inf_eq]
      exact (LusztigRep.iSup_weight (trivial G k q)).ge⟩
  prop_tensor _ _ hX hY := exists_finite_subobject_tensor hX hY

end LusztigRep

end QuantumGroup

end
