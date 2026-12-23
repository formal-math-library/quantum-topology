import Canon.Soergel.Tensor

/-!
# The external tensor product of complexes of graded bimodules

Two complexes of graded bimodules, over polynomial rings in `m` and in `n` variables, have a tensor
product over the ground ring. It is a complex of graded bimodules over the polynomial ring in all
`m + n` variables. For complexes attached to braids it corresponds to putting the braids side by
side.
-/

open TensorProduct

noncomputable section

namespace Published3

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {m n : ℕ}

/-- A tensor product of homogeneous maps is homogeneous. -/
private theorem map_mem_tensorPiece (M : BimoduleComplex k m) (N : BimoduleComplex k n)
    {f : M.carrier →ₗ[k] M.carrier} {g : N.carrier →ₗ[k] N.carrier} {a b a' b' : ℤ}
    (hf : ∀ p q x, x ∈ M.piece p q → f x ∈ M.piece (p + a) (q + b))
    (hg : ∀ p q y, y ∈ N.piece p q → g y ∈ N.piece (p + a') (q + b')) {c d : ℤ}
    {t : M.carrier ⊗[k] N.carrier} (ht : t ∈ Internal.tensorPiece
      (fun p : ℤ × ℤ => M.piece p.1 p.2) (fun p : ℤ × ℤ => N.piece p.1 p.2) (c, d)) :
    TensorProduct.map f g t ∈ Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => N.piece p.1 p.2) (c + a + a', d + b + b') := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, x, y, hx, hy, rfl⟩ := ht
    refine Submodule.subset_span ⟨(p.1 + a, p.2 + b), f x, g y, hf _ _ x hx, ?_, rfl⟩
    have := hg _ _ y hy
    simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
    convert this using 2 <;> ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **The external tensor product** `M ⊔ N = M ⊗[k] N` of a complex of graded bimodules over
`k[x_1, …, x_m]` and one over `k[x_1, …, x_n]`, over the polynomial ring in `m + n` variables: the
first `m` variables act on `M` and the last `n` variables act on `N`, both degrees are added, and
the differential is `x ⊗ y ↦ d x ⊗ y + (-1)^b x ⊗ d y` for `x` of homological degree `b`.

See more: hogancamp-mellit-torus-link-homology p.12
Convention: the sign in the differential is the Koszul sign `(-1)^b` on the second summand, `b` the homological degree of the first factor, as for the tensor product over the polynomial ring. -/
def externalTensor (M : BimoduleComplex k m) (N : BimoduleComplex k n) :
    BimoduleComplex k (m + n) where
  carrier := M.carrier ⊗[k] N.carrier
  xl := Fin.addCases (fun i => (M.xl i).rTensor N.carrier) fun i => (N.xl i).lTensor M.carrier
  xr := Fin.addCases (fun i => (M.xr i).rTensor N.carrier) fun i => (N.xr i).lTensor M.carrier
  xl_comm i j := by
    refine TensorProduct.ext' fun x y => ?_
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [M.xl_comm_apply _ _ x, N.xl_comm_apply _ _ y]
  xr_comm i j := by
    refine TensorProduct.ext' fun x y => ?_
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [M.xr_comm_apply _ _ x, N.xr_comm_apply _ _ y]
  xl_xr_comm i j := by
    refine TensorProduct.ext' fun x y => ?_
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [M.xl_xr_comm_apply _ _ x, N.xl_xr_comm_apply _ _ y]
  piece a b := Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => N.piece p.1 p.2) (a, b)
  isInternal := Internal.isInternal_tensorPiece _ _ M.isInternal N.isInternal
  xl_mem i a b t ht := by
    induction i using Fin.addCases with
    | left i =>
      simpa [LinearMap.rTensor] using map_mem_tensorPiece M N (a' := 0) (b' := 0) (b := 0)
        (fun p q x hx => by simpa using M.xl_mem i p q x hx) (g := LinearMap.id) (by simp) ht
    | right i =>
      simpa [LinearMap.lTensor] using map_mem_tensorPiece M N (a := 0) (b := 0) (b' := 0)
        (f := LinearMap.id) (by simp) (fun p q x hx => by simpa using N.xl_mem i p q x hx) ht
  xr_mem i a b t ht := by
    induction i using Fin.addCases with
    | left i =>
      simpa [LinearMap.rTensor] using map_mem_tensorPiece M N (a' := 0) (b' := 0) (b := 0)
        (fun p q x hx => by simpa using M.xr_mem i p q x hx) (g := LinearMap.id) (by simp) ht
    | right i =>
      simpa [LinearMap.lTensor] using map_mem_tensorPiece M N (a := 0) (b := 0) (b' := 0)
        (f := LinearMap.id) (by simp) (fun p q x hx => by simpa using N.xr_mem i p q x hx) ht
  d := M.d.rTensor N.carrier + TensorProduct.map M.sign N.d
  d_xl i := by
    refine TensorProduct.ext' fun x y => ?_
    induction i using Fin.addCases with
    | left i =>
      have := LinearMap.congr_fun (M.sign_comp_xl i) x
      simp only [LinearMap.coe_comp, Function.comp_apply] at this
      simp [M.d_xl_apply, this]
    | right i => simp [N.d_xl_apply]
  d_xr i := by
    refine TensorProduct.ext' fun x y => ?_
    induction i using Fin.addCases with
    | left i =>
      have := LinearMap.congr_fun (M.sign_comp_xr i) x
      simp only [LinearMap.coe_comp, Function.comp_apply] at this
      simp [M.d_xr_apply, this]
    | right i => simp [N.d_xr_apply]
  d_mem a b t ht := by
    refine add_mem ?_ ?_
    · simpa [LinearMap.rTensor] using map_mem_tensorPiece M N (a := 0) (a' := 0) (b' := 0)
        (fun p q x hx => by simpa using M.d_mem p q x hx) (g := LinearMap.id) (by simp) ht
    · simpa using map_mem_tensorPiece M N (a := 0) (b := 0) (a' := 0)
        (fun p q x hx => by simpa using M.sign_mem hx)
        (fun p q x hx => by simpa using N.d_mem p q x hx) ht
  d_comp_d := by
    refine TensorProduct.ext' fun x y => ?_
    have := LinearMap.congr_fun M.sign_comp_d x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at this
    simp [M.d_d_apply, N.d_d_apply, this, TensorProduct.neg_tmul]

end Published3
