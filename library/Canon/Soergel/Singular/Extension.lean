import Canon.Soergel.Singular.Basic

/-!
# Extension of scalars by further variables and change of variables

A complex of bimodules over two polynomial rings tensored over the coefficients with a further
polynomial ring is a complex of bimodules over the two enlarged rings; renaming the variables of
the two rings by maps that keep their degrees gives complexes over other rings.

## Main definitions

* `Soergel.GradedBimoduleComplex.extendScalars M ws`: tensoring with the variables of degrees
  `ws`.
* `Soergel.GradedBimoduleComplex.comap M f g`: renaming the variables.
-/

open TensorProduct

noncomputable section

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ σ : Type} {wl : ι → ℤ} {wr : κ → ℤ}

/-- Renaming the variables of both rings by maps that keep the degrees. -/
def comap (M : GradedBimoduleComplex k wl wr) {ι' κ' : Type} {wl' : ι' → ℤ} {wr' : κ' → ℤ}
    (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i) (hg : ∀ j, wr (g j) = wr' j) :
    GradedBimoduleComplex k wl' wr' where
  carrier := M.carrier
  xl i := M.xl (f i)
  xr j := M.xr (g j)
  xl_comm _ _ := M.xl_comm _ _
  xr_comm _ _ := M.xr_comm _ _
  xl_xr_comm _ _ := M.xl_xr_comm _ _
  piece := M.piece
  isInternal := M.isInternal
  xl_mem i a b m hm := hf i ▸ M.xl_mem (f i) a b m hm
  xr_mem j a b m hm := hg j ▸ M.xr_mem (g j) a b m hm
  d := M.d
  d_xl _ := M.d_xl _
  d_xr _ := M.d_xr _
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

variable (M : GradedBimoduleComplex k wl wr) (ws : σ → ℤ)

/-- The pieces of the tensor product with the polynomial ring of the further variables. -/
def extendedPiece (a b : ℤ) : Submodule k (M.carrier ⊗[k] MvPolynomial σ k) :=
  Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => if p.2 = 0 then MvPolynomial.weightedHomogeneousSubmodule k ws p.1 else ⊥)
    (a, b)

theorem map_mem_extendedPiece (f : M.carrier →ₗ[k] M.carrier)
    (g : MvPolynomial σ k →ₗ[k] MvPolynomial σ k) {u v e : ℤ}
    (hf : ∀ a b m, m ∈ M.piece a b → f m ∈ M.piece (a + u) (b + e))
    (hg : ∀ a p, MvPolynomial.IsWeightedHomogeneous ws p a →
      MvPolynomial.IsWeightedHomogeneous ws (g p) (a + v))
    {a b : ℤ} {t : M.carrier ⊗[k] MvPolynomial σ k} (ht : t ∈ extendedPiece M ws a b) :
    TensorProduct.map f g t ∈ extendedPiece M ws (a + (u + v)) (b + e) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨p, h⟩, m, q, hm, hq, rfl⟩ := ht
    rw [TensorProduct.map_tmul]
    refine Submodule.subset_span ⟨(p + u, h + e), f m, g q, hf p h m hm, ?_, rfl⟩
    simp only [Prod.snd_sub, Prod.fst_sub] at hq ⊢
    by_cases hb : b - h = 0
    · rw [if_pos hb, MvPolynomial.mem_weightedHomogeneousSubmodule] at hq
      rw [if_pos (by omega), MvPolynomial.mem_weightedHomogeneousSubmodule,
        show a + (u + v) - (p + u) = a - p + v by ring]
      exact hg _ _ hq
    · rw [if_neg hb, Submodule.mem_bot] at hq
      simp [hq]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- A variable of an enlarged ring: an old one acts on the first factor, a further one on the
second. -/
def extendedOp {τ : Type} (op : τ → M.carrier →ₗ[k] M.carrier) :
    τ ⊕ σ → (M.carrier ⊗[k] MvPolynomial σ k →ₗ[k] M.carrier ⊗[k] MvPolynomial σ k) :=
  Sum.elim (fun i => TensorProduct.map (op i) LinearMap.id)
    (fun s => TensorProduct.map LinearMap.id (LinearMap.mulLeft k (MvPolynomial.X s)))

theorem extendedOp_mem {τ : Type} {wt : τ → ℤ} {op : τ → M.carrier →ₗ[k] M.carrier}
    (hop : ∀ i a b m, m ∈ M.piece a b → op i m ∈ M.piece (a + wt i) b) (x : τ ⊕ σ) {a b : ℤ}
    {t : M.carrier ⊗[k] MvPolynomial σ k} (ht : t ∈ extendedPiece M ws a b) :
    extendedOp M op x t ∈ extendedPiece M ws (a + Sum.elim wt ws x) b := by
  cases x with
  | inl i =>
    simpa [extendedOp] using map_mem_extendedPiece M ws (op i) LinearMap.id (e := 0) (v := 0)
      (fun a b m hm => by simpa using hop i a b m hm) (fun a p hp => by simpa using hp) ht
  | inr s =>
    simpa [extendedOp] using map_mem_extendedPiece M ws LinearMap.id
      (LinearMap.mulLeft k (MvPolynomial.X s)) (u := 0) (e := 0)
      (fun a b m hm => by simpa using hm)
      (fun a p hp => add_comm (ws s) a ▸ (MvPolynomial.isWeightedHomogeneous_X k ws s).mul hp) ht

theorem extendedOp_comm {τ τ' : Type} {op : τ → M.carrier →ₗ[k] M.carrier}
    {op' : τ' → M.carrier →ₗ[k] M.carrier} (h : ∀ i j, op i ∘ₗ op' j = op' j ∘ₗ op i)
    (x : τ ⊕ σ) (y : τ' ⊕ σ) :
    extendedOp M op x ∘ₗ extendedOp M op' y = extendedOp M op' y ∘ₗ extendedOp M op x := by
  rcases x with i | s <;> rcases y with j | t <;>
    simp only [extendedOp, Sum.elim_inl, Sum.elim_inr, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id]
  · rw [h]
  · congr 1
    exact LinearMap.ext fun p => mul_left_comm _ _ p

/-- The tensor product over the coefficients with the polynomial ring in further variables of
degrees `ws s`, in homological degree zero: a complex over the two rings enlarged by them, the
further variables acting alike on both sides. -/
def extendScalars :
    GradedBimoduleComplex k (Sum.elim wl ws : ι ⊕ σ → ℤ) (Sum.elim wr ws : κ ⊕ σ → ℤ) where
  carrier := M.carrier ⊗[k] MvPolynomial σ k
  xl := extendedOp M M.xl
  xr := extendedOp M M.xr
  xl_comm := extendedOp_comm M M.xl_comm
  xr_comm := extendedOp_comm M M.xr_comm
  xl_xr_comm := extendedOp_comm M M.xl_xr_comm
  piece := extendedPiece M ws
  isInternal := Internal.isInternal_tensorPiece _ _ M.isInternal
    (Internal.isInternal_slice _ (MvPolynomial.weightedDecomposition k ws).isInternal 0)
  xl_mem x _ _ _ hm := extendedOp_mem M ws M.xl_mem x hm
  xr_mem x _ _ _ hm := extendedOp_mem M ws M.xr_mem x hm
  d := TensorProduct.map M.d LinearMap.id
  d_xl x := by
    rcases x with i | s <;>
      simp [extendedOp, ← TensorProduct.map_comp, M.d_xl]
  d_xr x := by
    rcases x with i | s <;>
      simp [extendedOp, ← TensorProduct.map_comp, M.d_xr]
  d_mem a b t ht := by
    simpa using map_mem_extendedPiece M ws M.d LinearMap.id (u := 0) (v := 0) (e := 1)
      (fun a b m hm => by simpa using M.d_mem a b m hm) (fun a p hp => by simpa using hp) ht
  d_comp_d := by
    rw [← TensorProduct.map_comp, M.d_comp_d, TensorProduct.map_zero_left]

end Soergel.GradedBimoduleComplex
