import Canon.Algebra.PDG.Tensor

/-!
# The exterior tensor product of morphisms of p-DG modules

Morphisms `f : M → M'` and `g : N → N'` of p-DG modules over two p-DG algebras `A` and `B` induce a
morphism `f ⊠ g : M ⊠ N → M' ⊠ N'` of p-DG modules over `A ⊗ B`.

## Main definitions

* `Published3.PDG.boxMap f g`: the morphism `f ⊠ g`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  {M M' : PDG.Mod A} {N N' : PDG.Mod B}

omit [Fact p.Prime] [CharP k p] in
/-- The tensor product of maps of degrees `a` and `b` has degree `a + b`. -/
theorem tensorMap_mem {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier} {a b : ℤ}
    (hf : ∀ i, ∀ m ∈ M.grading i, f m ∈ M'.grading (i + a))
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ N'.grading (i + b)) {i : ℤ} {t : M.carrier ⊗[k] N.carrier}
    (ht : t ∈ Submodule.tensorGrading M.grading N.grading i) :
    TensorProduct.map f g t ∈ Submodule.tensorGrading M'.grading N'.grading (i + (a + b)) := by
  refine Submodule.tensorGrading_induction
    (p := fun t => TensorProduct.map f g t ∈
      Submodule.tensorGrading M'.grading N'.grading (i + (a + b)))
    (by rw [map_zero]; exact zero_mem _) (fun c d hcd m hm n hn => ?_)
    (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
  rw [TensorProduct.map_tmul, ← hcd, add_add_add_comm]
  exact Submodule.tmul_mem_tensorGrading (hf c m hm) (hg d n hn)

/-- The tensor product of maps that commute with the differentials commutes with them. -/
theorem tensorMap_d {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    (hf : ∀ m, f (M.d m) = M'.d (f m)) (hg : ∀ n, g (N.d n) = N'.d (g n)) (t : (M.box N).carrier) :
    TensorProduct.map f g ((M.box N).d t) = (M'.box N').d (TensorProduct.map f g t) := by
  refine LinearMap.congr_fun (f := TensorProduct.map f g ∘ₗ (M.box N).d)
    (g := (M'.box N').d ∘ₗ TensorProduct.map f g) (TensorProduct.ext' fun m n => ?_) t
  change TensorProduct.map f g (M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n) =
    M'.d (f m) ⊗ₜ[k] g n + f m ⊗ₜ[k] N'.d (g n)
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hf, hg]

/-- The tensor product of an `A`-linear and a `B`-linear map, linear over `A ⊗ B`. -/
def boxLinearMap (f : M.carrier →ₗ[A.carrier] M'.carrier) (g : N.carrier →ₗ[B.carrier] N'.carrier) :
    (M.box N).carrier →ₗ[(PDG.Alg.tensor A B).carrier] (M'.box N').carrier where
  toFun := TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
  map_add' := map_add _
  map_smul' := fun (x : A.carrier ⊗[k] B.carrier) (t : M.carrier ⊗[k] N.carrier) => by
    change TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
        (PDG.Mod.boxAction M N x t) =
      PDG.Mod.boxAction M' N' x (TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) t)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add,
        LinearMap.add_apply]
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul m n => simp [PDG.Mod.boxAction_tmul]

/-- The exterior tensor product `f ⊠ g : M ⊠ N → M' ⊠ N'` of two morphisms of p-DG modules over `A`
and over `B`: it sends `m ⊗ n` to `f m ⊗ g n`.

See more: khovanov-qi-approach-categorification-some p.52
Convention: any two p-DG algebras `A` and `B` in place of the nilHecke algebras of the source, whose functor is given there by its value on modules; this is its value on morphisms. -/
def boxMap (f : M ⟶ M') (g : N ⟶ N') : M.box N ⟶ M'.box N' where
  toLinearMap := boxLinearMap f.toLinearMap g.toLinearMap
  map_mem i t ht := by
    have h := tensorMap_mem (f := f.toLinearMap.restrictScalars k)
      (g := g.toLinearMap.restrictScalars k) (a := 0) (b := 0)
      (fun i m hm => (add_zero i).symm ▸ f.map_mem i m hm)
      (fun i n hn => (add_zero i).symm ▸ g.map_mem i n hn) ht
    rwa [add_zero, add_zero] at h
  map_d := tensorMap_d f.map_d g.map_d

end Published3.PDG
