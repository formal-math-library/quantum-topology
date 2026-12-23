/-
The bead value of Gauss words from legs chosen crossing by crossing.
-/
import Canon.Bridge.Proofs.Hennings.HalfTurns
import Canon.Trisection.Proofs.Evaluation.GaussSweep

/-!
# Legs chosen at each crossing

The bead value of a signed Gauss word system only depends on the tensor of the pairs of legs, so
each crossing may get its own family with that tensor.

## Main results

* `HandleCalculus.gaussValue_eq_sum_legs`: the value from such families.
-/

noncomputable section

open Finset Function
open scoped TensorProduct

namespace HandleCalculus

universe u v

/-- A sum over the functions into the image of an embedding. -/
theorem sum_piFinset_map {C β κ M : Type*} [Fintype C] [DecidableEq C] [Fintype β]
    [AddCommMonoid M] (j : β ↪ κ) (F : (C → κ) → M) :
    ∑ f ∈ Fintype.piFinset (fun _ : C => univ.map j), F f = ∑ f : C → β, F fun c => j (f c) := by
  refine (Finset.sum_nbij (fun (f : C → β) (c : C) => j (f c))
    (fun f _ => by simp [Fintype.mem_piFinset])
    (fun f _ f' _ e => funext fun c => j.injective (congrFun e c)) (fun f hf => ?_)
    fun f _ => rfl).symm
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_map, Finset.mem_univ,
    true_and] at hf
  choose b hb using hf
  exact ⟨b, by simp, funext hb⟩

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [HopfAlgebra k A] {J C ι : Type*}
  [Fintype J] [Fintype C] [DecidableEq C] [Fintype ι]

/-- The bead value from families of legs with the same tensor at every crossing. -/
theorem gaussValue_eq_sum_legs (ρ : J → A × A) (ε : C → Bool) {m m' : ℕ}
    (L₁ : Fin m → List (C × Bool)) (L₂ : Fin m' → List (C × Bool))
    (μ : Fin m ⊕ Fin m' → A →ₗ[k] k)
    (h : (List.ofFn L₁ ++ List.ofFn L₂).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn L₁ ++ List.ofFn L₂).flatten) (g : C → ι → A × A)
    (hg : ∀ c, ∑ i, (g c i).1 ⊗ₜ[k] (g c i).2 = ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2) :
    gaussValue ρ ε (Sum.elim L₁ L₂) μ = ∑ f : C → ι, ∏ i, μ i ((Sum.elim L₁ L₂ i).map fun p =>
      if p.2 then (if ε p.1 then (g p.1 (f p.1)).1 else HopfAlgebra.antipode k (g p.1 (f p.1)).1)
      else (g p.1 (f p.1)).2).reverse.prod := by
  classical
  set L := Sum.elim L₁ L₂
  have hL : ∀ c o, ∑ i, (L i).count (c, o) = 1 := fun c o => by
    have h1 := List.count_eq_one_of_mem h.1 (h.2 (c, o))
    rw [List.flatten_append, List.count_append, List.count_flatten, List.count_flatten,
      List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at h1
    rw [Fintype.sum_sum_type]
    exact h1
  let P : C → A × A → A × A :=
    fun c e => (if ε c then e.1 else HopfAlgebra.antipode k e.1, e.2)
  let G : C → Option (ι ⊕ J) → A × A := fun c o =>
    o.elim 0 (Sum.elim (fun i => P c (g c i)) fun j => P c (ρ j))
  let T₁ : C → Finset (Option (ι ⊕ J)) := fun _ =>
    univ.map (Embedding.inl.trans Embedding.some)
  let T₂ : C → Finset (Option (ι ⊕ J)) := fun _ =>
    univ.map (Embedding.inr.trans Embedding.some)
  have hP : ∀ c, ∑ i, (P c (g c i)).1 ⊗ₜ[k] (P c (g c i)).2 =
      ∑ j, (P c (ρ j)).1 ⊗ₜ[k] (P c (ρ j)).2 := fun c => by
    cases he : ε c
    · simpa [P, he, map_sum] using congrArg ((HopfAlgebra.antipode k).rTensor A) (hg c)
    · simpa [P, he] using hg c
  have key := Hennings.sum_piFinset_eq_of_tensor (k := k) (C := C) (κ := Option (ι ⊕ J))
    (fun h : C → A × A => ∏ i, μ i ((L i).map fun p =>
      if p.2 then (h p.1).1 else (h p.1).2).reverse.prod)
    (fun c h' => exists_linearMap_pair_words μ L c (hL c) h') G T₁ T₂ fun c => by
      simpa [T₁, T₂, G, sum_map] using hP c
  rw [sum_piFinset_map, sum_piFinset_map] at key
  exact key.symm

end HandleCalculus

end
