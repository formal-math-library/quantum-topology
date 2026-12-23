import Canon.Soergel.Basic

/-!
# The tensor product of complexes of graded bimodules

The tensor product over the polynomial ring of two complexes of graded bimodules, with the
usual sign in the differential: `Soergel.BimoduleComplex.tensor`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

theorem sign_mem (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    M.sign m ∈ M.piece a b := by
  rw [M.sign_of_mem hm]
  exact Submodule.smul_mem _ _ hm

theorem sign_comp_xl (M : BimoduleComplex k n) (i : Fin n) :
    M.sign ∘ₗ M.xl i = M.xl i ∘ₗ M.sign := by
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [M.sign_of_mem (M.xl_mem i a b m hm), M.sign_of_mem hm, map_smul]

theorem sign_comp_xr (M : BimoduleComplex k n) (i : Fin n) :
    M.sign ∘ₗ M.xr i = M.xr i ∘ₗ M.sign := by
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [M.sign_of_mem (M.xr_mem i a b m hm), M.sign_of_mem hm, map_smul]

theorem sign_comp_d (M : BimoduleComplex k n) : M.sign ∘ₗ M.d = -(M.d ∘ₗ M.sign) := by
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply]
  rw [M.sign_of_mem (M.d_mem a b m hm), M.sign_of_mem hm, map_smul, Int.negOnePow_succ]
  simp

theorem sign_comp_sign (M : BimoduleComplex k n) : M.sign ∘ₗ M.sign = LinearMap.id := by
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
  rw [M.sign_of_mem hm, map_smul, M.sign_of_mem hm, smul_smul]
  have : ((b.negOnePow : ℤ) : k) * ((b.negOnePow : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (by simp)]
    simp
  rw [this, one_smul]

/-- The elements of `M ⊗ N` that are divided out to form the tensor product over the polynomial
ring: right multiplication by a variable on `M` is identified with left multiplication on `N`. -/
def tensorRel (M N : BimoduleComplex k n) : Set (M.carrier ⊗[k] N.carrier) :=
  {t | ∃ i m m', M.xr i m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl i m' = t}

/-- The submodule of `M ⊗ N` spanned by the relations `tensorRel`. -/
def tensorKer (M N : BimoduleComplex k n) : Submodule k (M.carrier ⊗[k] N.carrier) :=
  Submodule.span k (tensorRel M N)

/-- The underlying differential of the tensor product before passing to the quotient:
`m ⊗ m' ↦ d m ⊗ m' + (-1)^|m| m ⊗ d m'`. -/
def tensorD (M N : BimoduleComplex k n) : M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier :=
  TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d

theorem map_mem_tensorKer (M N : BimoduleComplex k n)
    (f : M.carrier →ₗ[k] M.carrier) (g : N.carrier →ₗ[k] N.carrier)
    (hf : ∀ i, f ∘ₗ M.xr i = M.xr i ∘ₗ f) (hg : ∀ i, g ∘ₗ N.xl i = N.xl i ∘ₗ g) :
    tensorKer M N ≤ (tensorKer M N).comap (TensorProduct.map f g) := by
  rw [tensorKer, Submodule.span_le]
  rintro _ ⟨i, m, m', rfl⟩
  simp only [Submodule.comap_coe, Set.mem_preimage, map_sub, TensorProduct.map_tmul,
    SetLike.mem_coe]
  have h1 : f (M.xr i m) = M.xr i (f m) := LinearMap.congr_fun (hf i) m
  have h2 : g (N.xl i m') = N.xl i (g m') := LinearMap.congr_fun (hg i) m'
  rw [h1, h2]
  exact Submodule.subset_span ⟨i, f m, g m', rfl⟩

theorem tensorD_mem_tensorKer (M N : BimoduleComplex k n) :
    tensorKer M N ≤ (tensorKer M N).comap (tensorD M N) := by
  intro t ht
  rw [Submodule.mem_comap, tensorD, LinearMap.add_apply]
  refine add_mem ?_ ?_
  · exact map_mem_tensorKer M N M.d LinearMap.id (fun i => M.d_xr i) (fun i => rfl) ht
  · exact map_mem_tensorKer M N M.sign N.d (fun i => M.sign_comp_xr i) (fun i => N.d_xl i) ht

theorem tensorD_comp_tensorD (M N : BimoduleComplex k n) : tensorD M N ∘ₗ tensorD M N = 0 := by
  refine TensorProduct.ext' fun m m' => ?_
  have h1 : M.d (M.d m) = 0 := LinearMap.congr_fun M.d_comp_d m
  have h2 : N.d (N.d m') = 0 := LinearMap.congr_fun N.d_comp_d m'
  have h3 : M.sign (M.d m) = -(M.d (M.sign m)) := LinearMap.congr_fun M.sign_comp_d m
  simp only [tensorD, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add, h1, h2, h3, zero_tmul, tmul_zero,
    LinearMap.zero_apply, neg_tmul]
  abel

/-- The set of relations between homogeneous elements. -/
def tensorRelHom (M N : BimoduleComplex k n) : Set (M.carrier ⊗[k] N.carrier) :=
  {t | ∃ (i : Fin n) (p q : ℤ × ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece p.1 p.2 ∧ m' ∈ N.piece q.1 q.2 ∧
    M.xr i m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl i m' = t}

theorem tensorKer_eq_span_hom (M N : BimoduleComplex k n) :
    tensorKer M N = Submodule.span k (tensorRelHom M N) := by
  apply le_antisymm
  · rw [tensorKer, Submodule.span_le]
    rintro _ ⟨i, m, m', rfl⟩
    refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
      (motive := fun m => M.xr i m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl i m' ∈
        Submodule.span k (tensorRelHom M N)) ?_ ?_ ?_ m
    · simp
    · intro p m hm
      refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => N.piece p.1 p.2) N.isInternal
        (motive := fun m' => M.xr i m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl i m' ∈
          Submodule.span k (tensorRelHom M N)) ?_ ?_ ?_ m'
      · simp
      · intro q m' hm'
        exact Submodule.subset_span ⟨i, p, q, m, m', hm, hm', rfl⟩
      · intro v w hv hw
        have : M.xr i m ⊗ₜ[k] (v + w) - m ⊗ₜ[k] N.xl i (v + w) =
            (M.xr i m ⊗ₜ[k] v - m ⊗ₜ[k] N.xl i v) + (M.xr i m ⊗ₜ[k] w - m ⊗ₜ[k] N.xl i w) := by
          rw [map_add, tmul_add, tmul_add]; abel
        rw [this]; exact add_mem hv hw
    · intro v w hv hw
      have : M.xr i (v + w) ⊗ₜ[k] m' - (v + w) ⊗ₜ[k] N.xl i m' =
          (M.xr i v ⊗ₜ[k] m' - v ⊗ₜ[k] N.xl i m') + (M.xr i w ⊗ₜ[k] m' - w ⊗ₜ[k] N.xl i m') := by
        rw [map_add, add_tmul, add_tmul]; abel
      rw [this]; exact add_mem hv hw
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, p, q, m, m', -, -, rfl⟩
    exact ⟨i, m, m', rfl⟩

theorem tensorRelHom_mem (M N : BimoduleComplex k n) :
    ∀ t ∈ tensorRelHom M N, ∃ c : ℤ × ℤ, t ∈ Internal.tensorPiece
      (fun p : ℤ × ℤ => M.piece p.1 p.2) (fun p : ℤ × ℤ => N.piece p.1 p.2) c := by
  rintro _ ⟨i, p, q, m, m', hm, hm', rfl⟩
  refine ⟨(p.1 + q.1 + 2, p.2 + q.2), sub_mem ?_ ?_⟩
  · refine Submodule.subset_span ⟨(p.1 + 2, p.2), M.xr i m, m', M.xr_mem i _ _ m hm, ?_, rfl⟩
    have : ((p.1 + q.1 + 2, p.2 + q.2) : ℤ × ℤ) - (p.1 + 2, p.2) = q := by
      ext <;> simp
    rw [this]; exact hm'
  · refine Submodule.subset_span ⟨p, m, N.xl i m', hm, ?_, rfl⟩
    have : ((p.1 + q.1 + 2, p.2 + q.2) : ℤ × ℤ) - p = (q.1 + 2, q.2) := by
      ext
      · simp; ring
      · simp
    rw [this]; exact N.xl_mem i _ _ m' hm'

/-- The part of bidegree `(a, b)` of the tensor product over the polynomial ring: the span of
the classes of the pure tensors of homogeneous elements whose bidegrees add up to `(a, b)`. -/
def tensorPiece (M N : BimoduleComplex k n) (a b : ℤ) :
    Submodule k ((M.carrier ⊗[k] N.carrier) ⧸ tensorKer M N) :=
  Submodule.span k {t | ∃ (p q : ℤ) (m : M.carrier) (m' : N.carrier),
    m ∈ M.piece p q ∧ m' ∈ N.piece (a - p) (b - q) ∧ (tensorKer M N).mkQ (m ⊗ₜ[k] m') = t}

theorem tensorPiece_eq_map (M N : BimoduleComplex k n) (a b : ℤ) :
    tensorPiece M N a b = (Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => N.piece p.1 p.2) (a, b)).map (tensorKer M N).mkQ := by
  rw [Internal.tensorPiece, Submodule.map_span, tensorPiece]
  congr 1
  ext t
  constructor
  · rintro ⟨p, q, m, m', hm, hm', rfl⟩
    exact ⟨m ⊗ₜ[k] m', ⟨(p, q), m, m', hm, hm', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, m, m', hm, hm', rfl⟩, rfl⟩
    exact ⟨p.1, p.2, m, m', hm, hm', rfl⟩

theorem isInternal_tensorPiece (M N : BimoduleComplex k n) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => tensorPiece M N p.1 p.2) := by
  have h := Internal.isInternal_map_of_span _
    (Internal.isInternal_tensorPiece _ _ M.isInternal N.isInternal) (tensorKer M N).mkQ
    (Submodule.mkQ_surjective _) (tensorRelHom M N)
    (by rw [Submodule.ker_mkQ, tensorKer_eq_span_hom]) (tensorRelHom_mem M N)
  have heq : (fun p : ℤ × ℤ => tensorPiece M N p.1 p.2) = fun p : ℤ × ℤ =>
      (Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
        (fun p : ℤ × ℤ => N.piece p.1 p.2) p).map (tensorKer M N).mkQ :=
    funext fun p => tensorPiece_eq_map M N p.1 p.2
  rw [heq]
  exact h

theorem mapQ_mem_tensorPiece (M N : BimoduleComplex k n)
    (f : M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier)
    (hf : tensorKer M N ≤ (tensorKer M N).comap f) (a b a' b' : ℤ)
    (h : ∀ (p : ℤ × ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece p.1 p.2 →
      m' ∈ N.piece (a - p.1) (b - p.2) → f (m ⊗ₜ[k] m') ∈ Internal.tensorPiece
        (fun p : ℤ × ℤ => M.piece p.1 p.2) (fun p : ℤ × ℤ => N.piece p.1 p.2) (a', b')) :
    ∀ t ∈ tensorPiece M N a b, (tensorKer M N).mapQ (tensorKer M N) f hf t ∈
      tensorPiece M N a' b' := by
  intro t ht
  rw [tensorPiece_eq_map] at ht ⊢
  obtain ⟨u, hu, rfl⟩ := ht
  rw [Submodule.mkQ_apply, Submodule.mapQ_apply]
  refine Submodule.mem_map_of_mem ?_
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, m, m', hm, hm', rfl⟩ := ht
    exact h p m m' hm hm'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The tensor product over the polynomial ring `R` of two complexes of graded bimodules: the
quotient of the tensor product over `k` identifying the right action of each variable on the
first factor with its left action on the second, graded by total bidegree, with differential
`m ⊗ m' ↦ d m ⊗ m' + (-1)^b m ⊗ d m'` for `m` of homological degree `b`.

See more: khovanov-triply-graded p.5
See more: elias-hogancamp-torus-link-homology p.17
See more: hogancamp-mellit-torus-link-homology p.8
Convention: the sign in the differential is the Koszul sign `(-1)^b` on the second summand, `b` the homological degree of the first factor. -/
def tensor (M N : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := (M.carrier ⊗[k] N.carrier) ⧸ tensorKer M N
  xl i := (tensorKer M N).mapQ (tensorKer M N) (TensorProduct.map (M.xl i) LinearMap.id)
    (map_mem_tensorKer M N (M.xl i) LinearMap.id (fun j => M.xl_xr_comm i j) (fun _ => rfl))
  xr i := (tensorKer M N).mapQ (tensorKer M N) (TensorProduct.map LinearMap.id (N.xr i))
    (map_mem_tensorKer M N LinearMap.id (N.xr i) (fun _ => rfl) (fun j => (N.xl_xr_comm j i).symm))
  xl_comm i j := by
    apply Submodule.linearMap_qext
    refine TensorProduct.ext' fun m m' => ?_
    simp [M.xl_comm_apply i j]
  xr_comm i j := by
    apply Submodule.linearMap_qext
    refine TensorProduct.ext' fun m m' => ?_
    simp [N.xr_comm_apply i j]
  xl_xr_comm i j := by
    apply Submodule.linearMap_qext
    refine TensorProduct.ext' fun m m' => ?_
    simp
  piece := tensorPiece M N
  isInternal := isInternal_tensorPiece M N
  xl_mem i a b t ht := by
    refine mapQ_mem_tensorPiece M N _ _ a b (a + 2) b ?_ t ht
    intro p m m' hm hm'
    rw [TensorProduct.map_tmul]
    refine Submodule.subset_span ⟨(p.1 + 2, p.2), M.xl i m, m', M.xl_mem i _ _ m hm, ?_, rfl⟩
    have : ((a + 2, b) : ℤ × ℤ) - (p.1 + 2, p.2) = (a - p.1, b - p.2) := by
      ext <;> simp
    rw [this]; exact hm'
  xr_mem i a b t ht := by
    refine mapQ_mem_tensorPiece M N _ _ a b (a + 2) b ?_ t ht
    intro p m m' hm hm'
    rw [TensorProduct.map_tmul]
    refine Submodule.subset_span ⟨p, m, N.xr i m', hm, ?_, rfl⟩
    have : ((a + 2, b) : ℤ × ℤ) - p = (a - p.1 + 2, b - p.2) := by
      ext
      · simp; ring
      · simp
    rw [this]; exact N.xr_mem i _ _ m' hm'
  d := (tensorKer M N).mapQ (tensorKer M N) (tensorD M N) (tensorD_mem_tensorKer M N)
  d_xl i := by
    apply Submodule.linearMap_qext
    refine TensorProduct.ext' fun m m' => ?_
    have h := LinearMap.congr_fun (M.sign_comp_xl i) m
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    simp [tensorD, M.d_xl_apply, h]
  d_xr i := by
    apply Submodule.linearMap_qext
    refine TensorProduct.ext' fun m m' => ?_
    simp [tensorD, N.d_xr_apply]
  d_mem a b t ht := by
    refine mapQ_mem_tensorPiece M N _ _ a b a (b + 1) ?_ t ht
    intro p m m' hm hm'
    rw [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
    refine add_mem ?_ ?_
    · refine Submodule.subset_span ⟨(p.1, p.2 + 1), M.d m, m', M.d_mem _ _ m hm, ?_, rfl⟩
      have : ((a, b + 1) : ℤ × ℤ) - (p.1, p.2 + 1) = (a - p.1, b - p.2) := by
        ext <;> simp
      rw [this]; exact hm'
    · refine Submodule.subset_span ⟨p, M.sign m, N.d m', M.sign_mem hm, ?_, rfl⟩
      have : ((a, b + 1) : ℤ × ℤ) - p = (a - p.1, b - p.2 + 1) := by
        ext
        · simp
        · simp; ring
      rw [this]; exact N.d_mem _ _ m' hm'
  d_comp_d := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun t => ?_
    have h : tensorD M N (tensorD M N t) = 0 := LinearMap.congr_fun (tensorD_comp_tensorD M N) t
    simp [h]

end BimoduleComplex

end Soergel
