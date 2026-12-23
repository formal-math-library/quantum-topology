import Canon.Lemmas.KazhdanWenzl.DihedralPlane
import Canon.Lie.Casimir.Sanity
import Canon.LinearAlgebra.SymplecticGroup.VectorRepresentation
import Canon.Published5.CentralizerTower
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for the tower of centralizer algebras

* The algebra of the dot product is the commutant of the orthogonal group, that of the standard
  symplectic form the commutant of the symplectic group in its vector representation. In degree one
  both consist of the scalars; in degree two the algebra of the orthogonal group has the basis
  `1`, crossing, hook, as the source's `D₂` does.
* The inclusions are `a ↦ a ⊗ 1`, they are injective, and they keep the numbers of the crossings
  and hooks.
* Crossings and hooks satisfy the relations of Brauer's algebra, with the parameter `dim V` for the
  orthogonal group and `-dim V` for the symplectic group.
-/

namespace Published5.CentralizerTowerSanity

open TensorProduct centralizerAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {B : LinearMap.BilinForm k V} {n : ℕ}

section Groups

/-- An element lies in the centralizer algebra of a nondegenerate form exactly when it commutes
with every matrix that preserves the form. -/
theorem mem_iff_forall_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {B : LinearMap.BilinForm k (m → k)} (hB : B.Nondegenerate)
    {a : Module.End k (⨂[k]^n (m → k))} :
    a ∈ centralizerAlgebra B n ↔
      ∀ A : Matrix m m k, (∀ x y, B (A.mulVec x) (A.mulVec y) = B x y) →
        ∀ t : ⨂[k]^n (m → k), PiTensorProduct.map (fun _ => Matrix.toLin' A) (a t) =
          a (PiTensorProduct.map (fun _ => Matrix.toLin' A) t) := by
  rw [mem_iff]
  constructor
  · intro h A hA t
    have hi : Function.Injective (Matrix.toLin' A) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine hB.1 x fun y => ?_
      rw [← hA, ← Matrix.toLin'_apply, hx, map_zero, LinearMap.zero_apply]
    let e := LinearEquiv.ofInjectiveEndo _ hi
    exact h ⟨e, fun x y => hA x y⟩ t
  · intro h g t
    have h1 := h (LinearMap.toMatrix' g.toLinearEquiv.toLinearMap) (fun x y => by
      rw [← Matrix.toLin'_apply, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      exact g.map_app' x y) t
    rwa [Matrix.toLin'_toMatrix'] at h1

/-- The dot product is nondegenerate. -/
theorem nondegenerate_dotProduct (N : ℕ) :
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)).Nondegenerate :=
  ⟨fun _ h => dotProduct_eq_zero _ h, fun _ h => dotProduct_eq_zero _ fun w => by
    rw [dotProduct_comm]; exact h w⟩

/-- The matrices that preserve the dot product are the orthogonal ones. -/
theorem mem_orthogonalGroup_iff_dotProduct {N : ℕ} {A : Matrix (Fin N) (Fin N) k} :
    A ∈ Matrix.orthogonalGroup (Fin N) k ↔
      ∀ x y, A.mulVec x ⬝ᵥ A.mulVec y = x ⬝ᵥ y := by
  rw [Matrix.mem_orthogonalGroup_iff']
  constructor
  · intro h x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
      Matrix.one_mulVec]
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun x => dotProduct_eq _ _ fun y => ?_)
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, h, Matrix.toLin'_one, LinearMap.id_apply]

/-- **The orthogonal case**: for the dot product the algebra consists of the endomorphisms that
commute with the full orthogonal group. -/
theorem mem_orthogonal_iff {N : ℕ} {a : Module.End k (⨂[k]^n (Fin N → k))} :
    a ∈ centralizerAlgebra (dotProductBilin k k) n ↔
      ∀ (A : Matrix.orthogonalGroup (Fin N) k) (t : ⨂[k]^n (Fin N → k)),
        PiTensorProduct.map (fun _ => Matrix.toLin' A.1) (a t) =
          a (PiTensorProduct.map (fun _ => Matrix.toLin' A.1) t) := by
  rw [mem_iff_forall_matrix (nondegenerate_dotProduct N)]
  exact ⟨fun h A => h A.1 (mem_orthogonalGroup_iff_dotProduct.1 A.2),
    fun h A hA => h ⟨A, mem_orthogonalGroup_iff_dotProduct.2 hA⟩⟩

/-- The standard symplectic form is nondegenerate. -/
theorem nondegenerate_symplecticForm (l : Type*) [Fintype l] [DecidableEq l] :
    (SymplecticGroup.symplecticForm l k).Nondegenerate := by
  refine Matrix.Nondegenerate.toBilin' (.of_det_mem_nonZeroDivisors ?_)
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_det_J l k).mem_nonZeroDivisors

/-- **The symplectic case**: for the standard symplectic form the algebra consists of the
endomorphisms that commute with the symplectic group in its vector representation. -/
theorem mem_symplectic_iff {l : Type*} [Fintype l] [DecidableEq l]
    {a : Module.End k (⨂[k]^n (l ⊕ l → k))} :
    a ∈ centralizerAlgebra (SymplecticGroup.symplecticForm l k) n ↔
      ∀ (g : Matrix.symplecticGroup l k) (t : ⨂[k]^n (l ⊕ l → k)),
        PiTensorProduct.map (fun _ => SymplecticGroup.vectorRep l k g) (a t) =
          a (PiTensorProduct.map (fun _ => SymplecticGroup.vectorRep l k g) t) := by
  rw [mem_iff_forall_matrix (nondegenerate_symplecticForm l)]
  exact ⟨fun h g => h g.1 (SymplecticGroup.mem_iff_symplecticForm.1 g.2),
    fun h A hA => h ⟨A, SymplecticGroup.mem_iff_symplecticForm.2 hA⟩⟩

/-- An endomorphism of the first tensor power that commutes with the matrices of a set `S` is a
scalar, if the matrices that commute with `S` are scalars. -/
theorem exists_eq_smul_one_of_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {a : Module.End k (⨂[k]^1 (m → k))} (S : Set (Matrix m m k))
    (h : ∀ A ∈ S, ∀ t : ⨂[k]^1 (m → k), PiTensorProduct.map (fun _ => Matrix.toLin' A) (a t) =
      a (PiTensorProduct.map (fun _ => Matrix.toLin' A) t))
    (hS : ∀ M : Matrix m m k, (∀ A ∈ S, M * A = A * M) → ∃ c : k, M = c • 1) :
    ∃ c : k, a = c • 1 := by
  let e : ⨂[k]^1 (m → k) ≃ₗ[k] (m → k) := PiTensorProduct.subsingletonEquiv (s := fun _ => m → k) 0
  have he : ∀ (A : Matrix m m k) (t : ⨂[k]^1 (m → k)),
      e (PiTensorProduct.map (fun _ => Matrix.toLin' A) t) = Matrix.toLin' A (e t) := fun A t => by
    obtain ⟨x, rfl⟩ := e.symm.surjective t
    simp [e, PiTensorProduct.subsingletonEquiv_apply_tprod]
  obtain ⟨c, hc⟩ := hS (LinearMap.toMatrix' (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap))
    fun A hA => by
      refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      change e (a (e.symm (Matrix.toLin' A x))) = Matrix.toLin' A (e (a (e.symm x)))
      rw [← he, h A hA]
      congr 2
      rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  refine ⟨c, LinearMap.ext fun t => e.injective ?_⟩
  have h1 := LinearMap.congr_fun (congrArg Matrix.toLin' hc) (e t)
  rw [Matrix.toLin'_toMatrix'] at h1
  simpa using h1

/-- The first algebra of the orthogonal group consists of the scalars: the vector representation is
simple. -/
theorem exists_eq_smul_one_orthogonal {k : Type} [Field k] {N : ℕ} (h2 : (2 : k) ≠ 0)
    (a : centralizerAlgebra (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 1) :
    ∃ c : k, a = c • 1 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_matrix (a := a.1)
    (Matrix.orthogonalGroup (Fin N) k : Set (Matrix (Fin N) (Fin N) k))
    (fun A hA => mem_orthogonal_iff.1 a.2 ⟨A, hA⟩)
    fun M hM => TubaWenzl.exists_eq_smul_one_of_commute_orthogonal h2 fun A hA =>
      hM A ((Matrix.mem_orthogonalGroup_iff _ _).2 hA)
  exact ⟨c, Subtype.ext hc⟩

/-- The first algebra of the symplectic group consists of the scalars. -/
theorem exists_eq_smul_one_symplectic {k : Type} [Field k] [CharZero k] {l : Type} [Fintype l]
    [DecidableEq l] (a : centralizerAlgebra (SymplecticGroup.symplecticForm l k) 1) :
    ∃ c : k, a = c • 1 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_matrix (a := a.1)
    (Matrix.symplecticGroup l k : Set (Matrix (l ⊕ l) (l ⊕ l) k))
    (fun A hA => mem_symplectic_iff.1 a.2 ⟨A, hA⟩)
    fun M hM => TubaWenzl.exists_eq_smul_one_of_commute_symplectic hM
  exact ⟨c, Subtype.ext hc⟩

/-- The quarter turn of the plane commutes with all rotations, but not with the reflections: it does
not lie in the first algebra of the orthogonal group. -/
theorem quarterTurn_notMem : PiTensorProduct.map (fun _ => Matrix.toLin' !![0, -1; 1, 0]) ∉
    centralizerAlgebra (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin 2 → ℚ)) 1 := fun h => by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_orthogonal two_ne_zero ⟨_, h⟩
  have h1 := congrArg (fun t => PiTensorProduct.subsingletonEquiv (s := fun _ => Fin 2 → ℚ)
    (0 : Fin 1) t 1) (LinearMap.congr_fun (congrArg Subtype.val hc)
      (PiTensorProduct.tprod ℚ fun _ => ![1, 0]))
  simp [PiTensorProduct.subsingletonEquiv_apply_tprod] at h1

/-- Every endomorphism of the zeroth tensor power, which is the field, lies in the algebra. -/
theorem centralizerAlgebra_zero (B : LinearMap.BilinForm k V) : centralizerAlgebra B 0 = ⊤ := by
  refine eq_top_iff.2 fun a _ => mem_iff.2 fun g x => ?_
  have h : ∀ y : ⨂[k]^0 V, PiTensorProduct.map (fun _ => g.toLinearEquiv.toLinearMap) y = y :=
    fun y => by
      suffices h : PiTensorProduct.map (fun _ => g.toLinearEquiv.toLinearMap) =
          (LinearMap.id : ⨂[k]^0 V →ₗ[k] _) from LinearMap.congr_fun h y
      refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
      rw [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.compMultilinearMap_apply, LinearMap.id_apply]
      exact congrArg _ (funext fun i => i.elim0)
  rw [h, h]

end Groups

section Inclusion

/-- The factor `i` of a pure tensor, pulled out. -/
theorem splitFactor_tprod (i : Fin (n + 1)) (v : Fin (n + 1) → V) :
    TensorPower.splitFactor k V i (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun j => v (i.succAbove j)) ⊗ₜ v i := by
  simp only [TensorPower.splitFactor, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod]
  rw [PiTensorProduct.tmulEquiv_symm_apply]
  simp [TensorProduct.congr_tmul]

/-- The product `t ⊗ w` of a tensor with one more vector. -/
noncomputable def append (t : ⨂[k]^n V) (w : V) : ⨂[k]^(n + 1) V :=
  TensorPower.mulEquiv (t ⊗ₜ (PiTensorProduct.tprod k ![w] : ⨂[k]^1 V))

theorem append_tprod (u : Fin n → V) (w : V) :
    append (PiTensorProduct.tprod k u) w =
      PiTensorProduct.tprod k (Fin.snoc u w : Fin (n + 1) → V) := by
  refine (TensorPower.tprod_mul_tprod k _ _).trans (congrArg _ (funext fun j => ?_))
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact (Fin.append_right u ![w] 0).trans (Fin.snoc_last (α := fun _ => V) _ _).symm
  · exact (Fin.append_left u ![w] j).trans (Fin.snoc_castSucc (α := fun _ => V) _ _ _).symm

theorem append_add (s t : ⨂[k]^n V) (w : V) : append (s + t) w = append s w + append t w := by
  rw [append, TensorProduct.add_tmul, map_add, append, append]

theorem append_sum {ι : Type*} (s : Finset ι) (t : ι → ⨂[k]^n V) (w : V) :
    append (∑ i ∈ s, t i) w = ∑ i ∈ s, append (t i) w := by
  simp only [append, TensorProduct.sum_tmul, map_sum]

theorem append_smul (c : k) (t : ⨂[k]^n V) (w : V) : append (c • t) w = c • append t w := by
  rw [append, ← TensorProduct.smul_tmul', map_smul, append]

theorem splitFactor_append (t : ⨂[k]^n V) (w : V) :
    TensorPower.splitFactor k V (Fin.last n) (append t w) = t ⊗ₜ w := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [append_smul, map_smul, append_tprod, splitFactor_tprod, ← TensorProduct.smul_tmul']
    simp
  | add x y hx hy => rw [append_add, map_add, hx, hy, TensorProduct.add_tmul]

/-- The inclusion sends `a` to `a ⊗ 1`: the new factor is the last one. -/
theorem incl_append (a : centralizerAlgebra B n) (t : ⨂[k]^n V) (w : V) :
    (incl B n a).1 (append t w) = append (a.1 t) w := by
  change (TensorPower.splitFactor k V (Fin.last n)).symm (LinearMap.rTensor V a.1
    (TensorPower.splitFactor k V (Fin.last n) _)) = _
  rw [splitFactor_append, LinearMap.rTensor_tmul, LinearEquiv.symm_apply_eq, splitFactor_append]

theorem ext_tprod {a b : centralizerAlgebra B n}
    (h : ∀ v, a.1 (PiTensorProduct.tprod k v) = b.1 (PiTensorProduct.tprod k v)) : a = b :=
  Subtype.ext (PiTensorProduct.ext (MultilinearMap.ext h))

/-- An element of the algebra is determined by its values on the tensors `t ⊗ v ⊗ w`. -/
theorem ext_append_append {a b : centralizerAlgebra B (n + 2)}
    (h : ∀ t v w, a.1 (append (append t v) w) = b.1 (append (append t v) w)) : a = b :=
  ext_tprod fun v => by
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self (Fin.init v), ← append_tprod, ← append_tprod,
      h]

theorem mul_val_apply (a b : centralizerAlgebra B n) (t : ⨂[k]^n V) :
    (a * b).1 t = a.1 (b.1 t) := rfl

/-- The algebras form a **tower**: the inclusions are injective. -/
theorem incl_injective [Nontrivial V] : Function.Injective (incl B n) := fun a b h => by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ w ≠ 0 := by
    by_contra! h1
    exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 h1)
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have h1 := congrArg (fun c => TensorProduct.rid k _ (LinearMap.lTensor (⨂[k]^n V) φ
    (TensorPower.splitFactor k V (Fin.last n) (c.1 (append t w))))) h
  simpa [incl_append, splitFactor_append, hφ] using h1

end Inclusion

section Crossing

/-- The two factors `i` and `i + 1` replaced with `x` and `y`. -/
def put {V : Type*} {n : ℕ} (v : Fin (n + 2) → V) (i : Fin (n + 1)) (x y : V) : Fin (n + 2) → V :=
  Function.update (Function.update v i.castSucc x) i.succ y

section Put

variable {V : Type*} {n : ℕ} (v : Fin (n + 2) → V) (i : Fin (n + 1)) (x y : V)

theorem put_castSucc : put v i x y i.castSucc = x := by
  simp [put, (Fin.castSucc_lt_succ (i := i)).ne]

theorem put_succ : put v i x y i.succ = y := by
  simp [put]

theorem put_of_ne {j : Fin (n + 2)} (h1 : j ≠ i.castSucc) (h2 : j ≠ i.succ) :
    put v i x y j = v j := by
  simp [put, h1, h2]

theorem put_self : put v i (v i.castSucc) (v i.succ) = v := by
  simp [put]

theorem put_put (x' y' : V) : put (put v i x y) i x' y' = put v i x' y' := by
  funext j
  by_cases h2 : j = i.succ
  · subst h2; simp only [put_succ]
  by_cases h3 : j = i.castSucc
  · subst h3; simp only [put_castSucc]
  · simp only [put_of_ne _ _ _ _ h3 h2]

/-- The last two vectors are replaced. -/
theorem put_snoc_snoc (u : Fin n → V) (x' y' : V) :
    put (Fin.snoc (Fin.snoc u x' : Fin (n + 1) → V) y' : Fin (n + 2) → V) (Fin.last n) x y =
      Fin.snoc (Fin.snoc u x : Fin (n + 1) → V) y := by
  funext j
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · rw [Fin.snoc_last, ← Fin.succ_last, put_succ]
  · rw [Fin.snoc_castSucc, Fin.snoc_last, put_castSucc]
  · rw [put_of_ne]
    · simp only [Fin.snoc_castSucc]
    · exact fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
    · exact (Fin.castSucc_lt_last _).ne

end Put

open scoped Classical in
/-- The sign in the crossing. -/
noncomputable def sign (B : LinearMap.BilinForm k V) : k := if B.IsAlt then -1 else 1

theorem sign_mul_sign : sign B * sign B = 1 := by
  rw [sign]
  split_ifs <;> ring

/-- A symmetric or alternating form is symmetric up to the sign. -/
theorem sign_mul (hs : B.IsSymm ∨ B.IsAlt) (x y : V) : sign B * B x y = B y x := by
  rw [sign]
  split_ifs with h
  · rw [neg_one_mul, h.neg_eq]
  · rw [one_mul, (hs.resolve_right h).eq]

/-- The crossing exchanges the factors `i` and `i + 1`, up to the sign. -/
theorem crossing_tprod (i : Fin (n + 1)) (v : Fin (n + 2) → V) :
    (crossing B i).1 (PiTensorProduct.tprod k v) =
      sign B • PiTensorProduct.tprod k (put v i (v i.succ) (v i.castSucc)) := by
  have h : (crossing B i).1 (PiTensorProduct.tprod k v) = sign B • PiTensorProduct.reindex k
      (fun _ => V) (Equiv.swap i.castSucc i.succ) (PiTensorProduct.tprod k v) := rfl
  rw [h, PiTensorProduct.reindex_tprod]
  congr 2
  funext j
  by_cases h2 : j = i.succ
  · subst h2; simp [put_succ]
  by_cases h3 : j = i.castSucc
  · subst h3; simp [put_castSucc]
  · simp [put_of_ne _ _ _ _ h3 h2, h2, h3, Equiv.swap_apply_of_ne_of_ne]

/-- **The value of the crossing in the orthogonal case**: the vectors in the places `i` and `i + 1`
of a pure tensor are exchanged. -/
theorem crossing_apply_of_isSymm (hB : B.Nondegenerate) (hs : B.IsSymm) (i : Fin (n + 1))
    (v : Fin (n + 2) → V) : (crossing B i).1 (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k
      (Function.update (Function.update v i.castSucc (v i.succ)) i.succ (v i.castSucc)) := by
  rw [crossing_tprod]
  by_cases h : v i.succ = 0
  · rw [(PiTensorProduct.tprod k).map_coord_zero i.castSucc (by rw [put_castSucc, h]), smul_zero]
    exact ((PiTensorProduct.tprod k).map_coord_zero i.castSucc
      ((put_castSucc v i _ (v i.castSucc)).trans h)).symm
  · obtain ⟨w, hw⟩ : ∃ w, B (v i.succ) w ≠ 0 := by
      by_contra! h1
      exact h (hB.1 _ h1)
    rw [mul_right_cancel₀ hw ((sign_mul (.inl hs) _ _).trans ((hs.eq _ _).symm.trans
      (one_mul _).symm)), one_smul]
    rfl

/-- **The value of the crossing in the symplectic case**: the vectors in the places `i` and `i + 1`
of a pure tensor are exchanged, and the sign changes. -/
theorem crossing_apply_of_isAlt (hs : B.IsAlt) (i : Fin (n + 1)) (v : Fin (n + 2) → V) :
    (crossing B i).1 (PiTensorProduct.tprod k v) = -PiTensorProduct.tprod k
      (Function.update (Function.update v i.castSucc (v i.succ)) i.succ (v i.castSucc)) := by
  rw [crossing_tprod, sign, if_pos hs, neg_one_smul]
  rfl

/-- Two factors of `t ⊗ w` before the last one are replaced. -/
theorem append_tprod_put (v : Fin (n + 2) → V) (w : V) (i : Fin (n + 1)) (x y : V) :
    append (PiTensorProduct.tprod k (put v i x y)) w =
      PiTensorProduct.tprod k (put (Fin.snoc v w : Fin (n + 3) → V) i.castSucc x y) := by
  rw [append_tprod]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, put_of_ne, Fin.snoc_last]
    · exact (Fin.castSucc_lt_last _).ne'
    · rw [Fin.succ_castSucc]
      exact (Fin.castSucc_lt_last _).ne'
  · rw [Fin.snoc_castSucc]
    simp only [put, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      Fin.snoc_castSucc]

/-- The inclusion sends crossings to crossings, with the same number. -/
theorem incl_crossing (i : Fin (n + 1)) :
    incl B (n + 2) (crossing B i) = crossing B i.castSucc := by
  refine ext_tprod fun v => ?_
  rw [← Fin.snoc_init_self v, ← append_tprod, incl_append, crossing_tprod, append_smul,
    append_tprod_put, append_tprod, crossing_tprod]
  rw [Fin.succ_castSucc, Fin.snoc_castSucc (α := fun _ => V), Fin.snoc_castSucc (α := fun _ => V)]

/-- The last crossing exchanges the two last factors, up to the sign. -/
theorem crossing_append_append (t : ⨂[k]^n V) (v w : V) :
    (crossing B (Fin.last n)).1 (append (append t v) w) = sign B • append (append t w) v := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    simp only [append_smul, map_smul, append_tprod, crossing_tprod, put_snoc_snoc]
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc (α := fun _ => V), Fin.snoc_last, smul_comm]
  | add x y hx hy => simp only [append_add, map_add, hx, hy, smul_add]

/-- `a ⊗ 1 ⊗ 1` commutes with the last crossing. -/
theorem commute_incl_incl_crossing (a : centralizerAlgebra B n) :
    Commute (incl B (n + 1) (incl B n a)) (crossing B (Fin.last n)) :=
  ext_append_append fun t v w => by
    simp only [mul_val_apply, incl_append, crossing_append_append, map_smul]

end Crossing

section Hook

/-- The factors `i` and `i + 1` of a pure tensor, pulled out. -/
theorem splitPair_tprod_put (i : Fin (n + 1)) (v : Fin (n + 2) → V) (x y : V) :
    splitPair k V i (PiTensorProduct.tprod k (put v i x y)) =
      PiTensorProduct.tprod k (fun j => v (i.succ.succAbove (i.succAbove j))) ⊗ₜ (x ⊗ₜ y) := by
  have h2 : i.succ.succAbove i = i.castSucc := by simp [Fin.succAbove_of_castSucc_lt]
  simp only [splitPair, LinearEquiv.trans_apply, splitFactor_tprod, TensorProduct.congr_tmul,
    TensorProduct.assoc_tmul, LinearEquiv.refl_apply, h2, put_castSucc, put_succ]
  congr 3
  funext j
  refine put_of_ne _ _ _ _ ?_ (Fin.succAbove_ne _ _)
  rw [← h2]
  exact fun h => Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)

section Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Module.Basis ι k V} {e' : ι → V}
    (h : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0)
include h

/-- A vector in terms of a basis `e` with the dual family `e'`. -/
theorem sum_left (x : V) : ∑ a, B x (e' a) • e a = x := by
  have h1 : ∑ a, (B.flip (e' a)).smulRight (e a) = LinearMap.id := e.ext fun b => by
    simp [LinearMap.sum_apply, h]
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun h1 x

/-- A vector in terms of the dual family. -/
theorem sum_right (hB : B.Nondegenerate) (x : V) : ∑ a, B (e a) x • e' a = x := by
  refine sub_eq_zero.1 (hB.2 _ fun y => ?_)
  have h1 := congrArg (fun z => B z x) (sum_left h y)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  rw [map_sub, map_sum, sub_eq_zero, ← h1]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The Casimir tensor is symmetric up to the sign. -/
theorem sum_comm_tmul (hs : B.IsSymm ∨ B.IsAlt) :
    ∑ a, e' a ⊗ₜ[k] e a = sign B • ∑ a, e a ⊗ₜ[k] e' a := by
  have h1 : ∀ a, e' a ⊗ₜ[k] e a = ∑ b, B (e' a) (e' b) • (e b ⊗ₜ[k] e a) := fun a => by
    conv_lhs => rw [← sum_left h (e' a)]
    rw [TensorProduct.sum_tmul]
    rfl
  have h2 : ∀ b, sign B • (e b ⊗ₜ[k] e' b) = ∑ a, B (e' a) (e' b) • (e b ⊗ₜ[k] e a) := fun b => by
    conv_lhs => rw [← sum_left h (e' b)]
    rw [TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_smul, smul_smul, sign_mul hs]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun b _ => h2 b,
    Finset.sum_comm]

theorem sum_left_tprod {m : ℕ} (v : Fin m → V) (p : Fin m) (x : V) :
    ∑ a, B x (e' a) • PiTensorProduct.tprod k (Function.update v p (e a)) =
      PiTensorProduct.tprod k (Function.update v p x) := by
  have h1 := congrArg ((PiTensorProduct.tprod k).toLinearMap v p) (sum_left h x)
  simpa only [map_sum, map_smul, MultilinearMap.toLinearMap_apply] using h1

theorem sum_right_tprod (hB : B.Nondegenerate) {m : ℕ} (v : Fin m → V) (p : Fin m) (x : V) :
    ∑ a, B (e a) x • PiTensorProduct.tprod k (Function.update v p (e' a)) =
      PiTensorProduct.tprod k (Function.update v p x) := by
  have h1 := congrArg ((PiTensorProduct.tprod k).toLinearMap v p) (sum_right h hB x)
  simpa only [map_sum, map_smul, MultilinearMap.toLinearMap_apply] using h1

end Dual

variable [FiniteDimensional k V]

/-- **The value of the hook** on a pure tensor: it pairs the factors `i` and `i + 1` and puts the
Casimir tensor in their place. -/
theorem hook_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : Module.Basis ι k V} {e' : ι → V}
    (h : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0) (i : Fin (n + 1)) (v : Fin (n + 2) → V) :
    (hook B i).1 (PiTensorProduct.tprod k v) = B (v i.succ) (v i.castSucc) •
      ∑ a, PiTensorProduct.tprod k (put v i (e a) (e' a)) := by
  have h0 := splitPair_tprod_put (k := k) i v (v i.castSucc) (v i.succ)
  rw [put_self] at h0
  change (splitPair k V i).symm (LinearMap.lTensor (⨂[k]^n V)
    ((TensorProduct.lift B.flip).smulRight (LieAlgebra.casimirTensor B))
      (splitPair k V i (PiTensorProduct.tprod k v))) = _
  rw [LinearEquiv.symm_apply_eq, h0, LinearMap.lTensor_tmul, LinearMap.smulRight_apply,
    LieAlgebra.casimirTensor_eq_sum B e e' h]
  simp only [TensorProduct.lift.tmul, LinearMap.BilinForm.flip_apply, map_smul, map_sum,
    splitPair_tprod_put, TensorProduct.tmul_smul, TensorProduct.tmul_sum]

/-- A basis has a dual family with respect to a nondegenerate form. -/
theorem exists_dual (hB : B.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι k V) : ∃ e' : ι → V, ∀ i j, B (e i) (e' j) = if i = j then 1 else 0 := by
  have hB' : B.flip.Nondegenerate := by
    rw [← LieAlgebra.bijective_iff_nondegenerate] at hB ⊢
    exact LieAlgebra.bijective_flip B hB
  refine ⟨B.flip.dualBasis hB' e, fun i j => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left hB' e j i
  simpa using this

section Relations

omit [FiniteDimensional k V] in
/-- The relation `Tᵢ² = 1`. -/
theorem crossing_mul_self (i : Fin (n + 1)) : crossing B i * crossing B i = 1 := by
  refine ext_tprod fun v => ?_
  rw [mul_val_apply, crossing_tprod, map_smul, crossing_tprod, put_put, put_castSucc, put_succ,
    put_self, smul_smul, sign_mul_sign, one_smul]
  rfl

variable (hB : B.Nondegenerate)
include hB

theorem hook_mul_self {ε : k} (hε : ∀ v w, B w v = ε * B v w) (i : Fin (n + 1)) :
    hook B i * hook B i = (ε * Module.finrank k V) • hook B i := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_tprod fun v => ?_
  change (hook B i).1 ((hook B i).1 (PiTensorProduct.tprod k v)) =
    (ε * Module.finrank k V) • (hook B i).1 (PiTensorProduct.tprod k v)
  simp only [hook_tprod h, map_smul, map_sum, put_put, put_castSucc, put_succ,
    hε (Module.finBasis k V _), h, if_true, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_comm (B _ _), mul_smul,
    smul_comm ε (Module.finrank k V : k)]

/-- **The square of the hook in the orthogonal case**: the parameter is `dim V`. -/
theorem hook_mul_self_of_isSymm (hs : B.IsSymm) (i : Fin (n + 1)) :
    hook B i * hook B i = (Module.finrank k V : k) • hook B i := by
  rw [hook_mul_self hB (ε := 1) fun v w => by rw [one_mul, hs.eq], one_mul]

/-- **The square of the hook in the symplectic case**: the parameter is `-dim V`. -/
theorem hook_mul_self_of_isAlt (hs : B.IsAlt) (i : Fin (n + 1)) :
    hook B i * hook B i = (-Module.finrank k V : k) • hook B i := by
  rw [hook_mul_self hB (ε := -1) fun v w => by rw [neg_one_mul, hs.neg_eq], neg_one_mul]

variable (hs : B.IsSymm ∨ B.IsAlt)
include hs

/-- The relation `Eᵢ Tᵢ = Eᵢ`. -/
theorem hook_mul_crossing (i : Fin (n + 1)) : hook B i * crossing B i = hook B i := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_tprod fun v => ?_
  rw [mul_val_apply, crossing_tprod, map_smul, hook_tprod h, hook_tprod h, smul_smul, put_castSucc,
    put_succ, sign_mul hs]
  simp only [put_put]

/-- The relation `Tᵢ Eᵢ = Eᵢ`. -/
theorem crossing_mul_hook (i : Fin (n + 1)) : crossing B i * hook B i = hook B i := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_tprod fun v => ?_
  rw [mul_val_apply, hook_tprod h, map_smul, map_sum]
  congr 1
  simp only [crossing_tprod, put_put, put_castSucc, put_succ]
  apply (splitPair k V i).injective
  simp only [map_smul, map_sum, splitPair_tprod_put, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
  rw [← TensorProduct.tmul_smul, sum_comm_tmul h hs, smul_smul, sign_mul_sign, one_smul]

end Relations

section Neighbours

/-- The three factors `i`, `i + 1` and `i + 2` replaced with `x`, `y` and `z`. -/
def putThree {V : Type*} {n : ℕ} (v : Fin (n + 3) → V) (i : Fin (n + 1)) (x y z : V) :
    Fin (n + 3) → V :=
  Function.update (Function.update (Function.update v i.castSucc.castSucc x) i.succ.castSucc y)
    i.succ.succ z

section PutThree

variable {V : Type*} {n : ℕ} (v : Fin (n + 3) → V) (i : Fin (n + 1)) (x y z x' y' z' : V)

theorem put_castSucc_putThree :
    put (putThree v i x y z) i.castSucc x' y' = putThree v i x' y' z := by
  funext j
  simp only [put, putThree, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem put_succ_putThree : put (putThree v i x y z) i.succ y' z' = putThree v i x y' z' := by
  funext j
  simp only [put, putThree, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> rfl

theorem putThree_fst : putThree v i x y z i.castSucc.castSucc = x := by
  simp only [putThree, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem putThree_snd : putThree v i x y z i.castSucc.succ = y := by
  simp [putThree, Fin.ext_iff]

theorem putThree_snd' : putThree v i x y z i.succ.castSucc = y := by
  simp [putThree, Fin.ext_iff]

theorem putThree_thd : putThree v i x y z i.succ.succ = z := by
  simp [putThree]

theorem putThree_self :
    putThree v i (v i.castSucc.castSucc) (v i.succ.castSucc) (v i.succ.succ) = v := by
  simp [putThree]

theorem update_fst_putThree :
    Function.update (putThree v i x y z) i.castSucc.castSucc x' = putThree v i x' y z := by
  funext j
  simp only [putThree, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

theorem update_thd_putThree :
    Function.update (putThree v i x y z) i.succ.succ x' = putThree v i x y x' := by
  funext j
  simp only [putThree, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> rfl

end PutThree

omit [FiniteDimensional k V] in
theorem ext_putThree {a b : centralizerAlgebra B (n + 3)} (i : Fin (n + 1))
    (h : ∀ v x y z, a.1 (PiTensorProduct.tprod k (putThree v i x y z)) =
      b.1 (PiTensorProduct.tprod k (putThree v i x y z))) : a = b :=
  ext_tprod fun v => by rw [← putThree_self v i]; exact h _ _ _ _

variable {e' : Fin (Module.finrank k V) → V}
    (h : ∀ i j, B (Module.finBasis k V i) (e' j) = if i = j then 1 else 0)
    (v : Fin (n + 3) → V) (i : Fin (n + 1)) (x y z : V)
include h

theorem hook_castSucc_tprod :
    (hook B i.castSucc).1 (PiTensorProduct.tprod k (putThree v i x y z)) =
      B y x • ∑ a, PiTensorProduct.tprod k (putThree v i (Module.finBasis k V a) (e' a) z) := by
  simp only [hook_tprod h, put_castSucc_putThree, putThree_fst, putThree_snd]

theorem hook_succ_tprod :
    (hook B i.succ).1 (PiTensorProduct.tprod k (putThree v i x y z)) =
      B z y • ∑ a, PiTensorProduct.tprod k (putThree v i x (Module.finBasis k V a) (e' a)) := by
  simp only [hook_tprod h, put_succ_putThree, putThree_thd, putThree_snd']

theorem hook_succ_hook_castSucc_tprod :
    (hook B i.succ).1 ((hook B i.castSucc).1 (PiTensorProduct.tprod k (putThree v i x y z))) =
      B y x • ∑ a, PiTensorProduct.tprod k (putThree v i z (Module.finBasis k V a) (e' a)) := by
  simp only [hook_castSucc_tprod h, map_smul, map_sum, hook_succ_tprod h]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sum_left_tprod h (putThree v i z (Module.finBasis k V c) (e' c)) i.castSucc.castSucc z
  simpa only [update_fst_putThree] using h1

theorem hook_castSucc_hook_succ_tprod (hB : B.Nondegenerate) :
    (hook B i.castSucc).1 ((hook B i.succ).1 (PiTensorProduct.tprod k (putThree v i x y z))) =
      B z y • ∑ a, PiTensorProduct.tprod k (putThree v i (Module.finBasis k V a) (e' a) x) := by
  simp only [hook_succ_tprod h, map_smul, map_sum, hook_castSucc_tprod h]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sum_right_tprod h hB (putThree v i (Module.finBasis k V c) (e' c) x) i.succ.succ x
  simpa only [update_thd_putThree] using h1

omit h in
/-- The zigzag relation `Eᵢ Eᵢ₊₁ Eᵢ = Eᵢ`. -/
theorem hook_mul_hook_succ_mul_hook (hB : B.Nondegenerate) (i : Fin (n + 1)) :
    hook B i.castSucc * hook B i.succ * hook B i.castSucc = hook B i.castSucc := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_putThree i fun v x y z => ?_
  rw [mul_val_apply, mul_val_apply, hook_castSucc_tprod h, map_smul, map_smul]
  congr 1
  simp only [map_sum, hook_castSucc_hook_succ_tprod h _ _ _ _ _ hB, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sum_left_tprod h (putThree v i (Module.finBasis k V c) (e' c) z) i.succ.succ z
  simpa only [update_thd_putThree] using h1

omit h in
/-- The zigzag relation `Eᵢ₊₁ Eᵢ Eᵢ₊₁ = Eᵢ₊₁`. -/
theorem hook_succ_mul_hook_mul_hook_succ (hB : B.Nondegenerate) (i : Fin (n + 1)) :
    hook B i.succ * hook B i.castSucc * hook B i.succ = hook B i.succ := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_putThree i fun v x y z => ?_
  rw [mul_val_apply, mul_val_apply, hook_castSucc_hook_succ_tprod h _ _ _ _ _ hB, map_smul,
    map_sum, hook_succ_tprod h]
  congr 1
  simp only [hook_succ_tprod h, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sum_left_tprod h (putThree v i x (Module.finBasis k V c) (e' c)) i.castSucc.castSucc x
  simpa only [update_fst_putThree] using h1

omit h [FiniteDimensional k V] in
theorem crossing_castSucc_tprod :
    (crossing B i.castSucc).1 (PiTensorProduct.tprod k (putThree v i x y z)) =
      sign B • PiTensorProduct.tprod k (putThree v i y x z) := by
  rw [crossing_tprod, put_castSucc_putThree, putThree_fst, putThree_snd]

omit h [FiniteDimensional k V] in
theorem crossing_succ_tprod :
    (crossing B i.succ).1 (PiTensorProduct.tprod k (putThree v i x y z)) =
      sign B • PiTensorProduct.tprod k (putThree v i x z y) := by
  rw [crossing_tprod, put_succ_putThree, putThree_thd, putThree_snd']

omit h [FiniteDimensional k V] in
/-- The braid relation of the crossings. -/
theorem crossing_braid (i : Fin (n + 1)) :
    crossing B i.castSucc * crossing B i.succ * crossing B i.castSucc =
      crossing B i.succ * crossing B i.castSucc * crossing B i.succ :=
  ext_putThree i fun v x y z => by
    simp only [mul_val_apply, crossing_castSucc_tprod, crossing_succ_tprod, map_smul]

omit h in
/-- The relation `Eᵢ Tᵢ₊₁ Eᵢ = Eᵢ`. -/
theorem hook_mul_crossing_succ_mul_hook (hB : B.Nondegenerate) (hs : B.IsSymm ∨ B.IsAlt)
    (i : Fin (n + 1)) :
    hook B i.castSucc * crossing B i.succ * hook B i.castSucc = hook B i.castSucc := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_putThree i fun v x y z => ?_
  rw [mul_val_apply, mul_val_apply, hook_castSucc_tprod h, map_smul, map_smul]
  congr 1
  simp only [map_smul, map_sum, crossing_succ_tprod, hook_castSucc_tprod h, smul_smul, sign_mul hs,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := sum_right_tprod h hB (putThree v i (Module.finBasis k V c) (e' c) z) i.succ.succ z
  simpa only [update_thd_putThree] using h1

omit h in
/-- The relation `Tᵢ Eᵢ₊₁ Eᵢ = Tᵢ₊₁ Eᵢ`. -/
theorem crossing_mul_hook_succ_mul_hook (hB : B.Nondegenerate) (i : Fin (n + 1)) :
    crossing B i.castSucc * hook B i.succ * hook B i.castSucc =
      crossing B i.succ * hook B i.castSucc := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_putThree i fun v x y z => ?_
  rw [mul_val_apply, mul_val_apply, mul_val_apply, hook_succ_hook_castSucc_tprod h,
    hook_castSucc_tprod h]
  simp only [map_smul, map_sum, crossing_succ_tprod, crossing_castSucc_tprod]

end Neighbours

/-- The inclusion sends hooks to hooks, with the same number. -/
theorem incl_hook (hB : B.Nondegenerate) (i : Fin (n + 1)) :
    incl B (n + 2) (hook B i) = hook B i.castSucc := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_tprod fun v => ?_
  rw [← Fin.snoc_init_self v, ← append_tprod, incl_append, hook_tprod h, append_smul, append_sum,
    append_tprod, hook_tprod h, Fin.succ_castSucc, Fin.snoc_castSucc (α := fun _ => V),
    Fin.snoc_castSucc (α := fun _ => V)]
  simp only [append_tprod_put]

/-- The last hook on `t ⊗ v ⊗ w`. -/
theorem hook_append_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : Module.Basis ι k V} {e' : ι → V}
    (h : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0) (t : ⨂[k]^n V) (v w : V) :
    (hook B (Fin.last n)).1 (append (append t v) w) =
      B w v • ∑ a, append (append t (e a)) (e' a) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    simp only [append_smul, map_smul, append_tprod, hook_tprod h, put_snoc_snoc, ← Finset.smul_sum]
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc (α := fun _ => V), Fin.snoc_last, smul_comm]
  | add x y hx hy => simp only [append_add, map_add, hx, hy, Finset.sum_add_distrib, smul_add]

/-- `a ⊗ 1 ⊗ 1` commutes with the last hook. -/
theorem commute_incl_incl_hook (hB : B.Nondegenerate) (a : centralizerAlgebra B n) :
    Commute (incl B (n + 1) (incl B n a)) (hook B (Fin.last n)) := by
  obtain ⟨e', h⟩ := exists_dual hB (Module.finBasis k V)
  refine ext_append_append fun t v w => ?_
  simp only [mul_val_apply, incl_append, hook_append_append h, map_smul, map_sum]

end Hook

section SecondAlgebra

variable {k : Type*} [Field k] {N : ℕ}

/-- The basis of the second tensor power made of the products of the standard basis vectors. -/
noncomputable abbrev basisTwo (k : Type*) [Field k] (N : ℕ) :
    Module.Basis (Fin 2 → Fin N) k (⨂[k]^2 (Fin N → k)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun k (Fin N)

/-- A diagonal matrix multiplies a coordinate of the tensor square with the two entries. -/
theorem repr_map_diagonal (s : Fin N → k) (t : ⨂[k]^2 (Fin N → k)) (f : Fin 2 → Fin N) :
    (basisTwo k N).repr (PiTensorProduct.map (fun _ => Matrix.toLin' (Matrix.diagonal s)) t) f =
      s (f 0) * s (f 1) * (basisTwo k N).repr t f := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp [Matrix.mulVec_diagonal, Fin.prod_univ_two]
    ring
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]

/-- A permutation matrix permutes the coordinates of the tensor square. -/
theorem repr_map_permMatrix (σ : Equiv.Perm (Fin N)) (t : ⨂[k]^2 (Fin N → k)) (f : Fin 2 → Fin N) :
    (basisTwo k N).repr (PiTensorProduct.map (fun _ => Matrix.toLin' (σ.permMatrix k)) t) f =
      (basisTwo k N).repr t (σ ∘ f) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp [Matrix.permMatrix_mulVec]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

variable (a : centralizerAlgebra (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2)

/-- The matrix entries of an element of the second algebra. -/
noncomputable def entry (f g : Fin 2 → Fin N) : k :=
  (basisTwo k N).repr (a.1 (basisTwo k N g)) f

/-- The entries do not change under a permutation of the basis vectors. -/
theorem entry_comp (σ : Equiv.Perm (Fin N)) (f g : Fin 2 → Fin N) :
    entry a (σ ∘ f) (σ ∘ g) = entry a f g := by
  have h1 := mem_orthogonal_iff.1 a.2 ⟨σ.permMatrix k, (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one])⟩ (basisTwo k N (σ ∘ g))
  have h2 : PiTensorProduct.map (fun _ => Matrix.toLin' (σ.permMatrix k)) (basisTwo k N (σ ∘ g)) =
      basisTwo k N g := by
    refine (basisTwo k N).ext_elem fun f => ?_
    rw [repr_map_permMatrix, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    simp only [σ.injective.comp_left.eq_iff]
  rw [h2] at h1
  rw [entry, entry, ← h1, repr_map_permMatrix]

/-- An entry vanishes when some standard basis vector occurs in it an odd number of times. -/
theorem entry_eq_zero (h2 : (2 : k) ≠ 0) (x : Fin N) {f g : Fin 2 → Fin N}
    (hfg : (if f 0 = x then -1 else 1 : k) * (if f 1 = x then -1 else 1) =
      -((if g 0 = x then -1 else 1) * (if g 1 = x then -1 else 1))) : entry a f g = 0 := by
  let s : Fin N → k := fun i => if i = x then -1 else 1
  have hs : ∀ i, s i * s i = 1 := fun i => by dsimp only [s]; split_ifs <;> ring
  have h1 := congrArg (fun t => (basisTwo k N).repr t f)
    (mem_orthogonal_iff.1 a.2 ⟨Matrix.diagonal s, (Matrix.mem_orthogonalGroup_iff _ _).2 (by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      simp only [hs, Matrix.diagonal_one])⟩ (basisTwo k N g))
  have h3 : PiTensorProduct.map (fun _ => Matrix.toLin' (Matrix.diagonal s)) (basisTwo k N g) =
      (s (g 0) * s (g 1)) • basisTwo k N g := by
    refine (basisTwo k N).ext_elem fun f => ?_
    rw [repr_map_diagonal, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h, smul_eq_mul]
    · rw [mul_zero, smul_zero]
  simp only [h3, repr_map_diagonal, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  change _ * entry a f g = _ * entry a f g at h1
  rw [show s (f 0) * s (f 1) = -(s (g 0) * s (g 1)) from hfg, neg_mul, neg_eq_iff_add_eq_zero,
    ← two_mul] at h1
  have h4 : s (g 0) * s (g 1) ≠ 0 := fun h => by
    have h5 : (s (g 0) * s (g 1)) * (s (g 0) * s (g 1)) = 1 := by
      rw [mul_mul_mul_comm, hs, hs, one_mul]
    rw [h, zero_mul] at h5
    exact zero_ne_one h5
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)).resolve_left h4

theorem entry_one (f g : Fin 2 → Fin N) : entry (1 : centralizerAlgebra
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2) f g = if g = f then 1 else 0 := by
  change (basisTwo k N).repr (basisTwo k N g) f = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

theorem entry_crossing (f g : Fin 2 → Fin N) : entry (crossing
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 0) f g =
      if g 0 = f 1 ∧ g 1 = f 0 then 1 else 0 := by
  have h : ∀ v : Fin 2 → Fin N → k, (crossing (dotProductBilin k k) 0).1
      (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (put v 0 (v 1) (v 0)) :=
    crossing_apply_of_isSymm (nondegenerate_dotProduct N) ⟨fun x y => dotProduct_comm x y⟩ 0
  rw [entry, Basis.piTensorProduct_apply, h, Basis.piTensorProduct_repr_tprod_apply,
    Fin.prod_univ_two]
  have h0 : ∀ x y : Fin N → k, put (fun i => Pi.basisFun k (Fin N) (g i)) 0 x y 0 = x :=
    fun x y => put_castSucc _ _ x y
  have h1 : ∀ x y : Fin N → k, put (fun i => Pi.basisFun k (Fin N) (g i)) 0 x y 1 = y :=
    fun x y => put_succ _ _ x y
  rw [h0, h1]
  simp [Pi.single_apply, ite_and, eq_comm (a := f 1), eq_comm (a := f 0)]

theorem entry_hook (f g : Fin 2 → Fin N) : entry (hook
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 0) f g =
      if g 0 = g 1 ∧ f 0 = f 1 then 1 else 0 := by
  have h : ∀ i j, dotProductBilin k k (Pi.basisFun k (Fin N) i) (Pi.basisFun k (Fin N) j) =
      if i = j then 1 else 0 := fun i j => by simp [Pi.single_apply, eq_comm]
  have h0 : ∀ x y : Fin N → k, put (fun i => Pi.basisFun k (Fin N) (g i)) 0 x y 0 = x :=
    fun x y => put_castSucc _ _ x y
  have h1 : ∀ x y : Fin N → k, put (fun i => Pi.basisFun k (Fin N) (g i)) 0 x y 1 = y :=
    fun x y => put_succ _ _ x y
  rw [entry, Basis.piTensorProduct_apply, hook_tprod h, map_smul, map_sum, Finsupp.smul_apply,
    Finsupp.finsetSum_apply]
  simp only [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_two, h0, h1]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, Pi.single_apply, dotProductBilin_apply_apply,
    single_dotProduct, one_mul, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, smul_eq_mul]
  change (if g 1 = g 0 then if f 1 = f 0 then (1 : k) else 0 else 0) = _
  simp only [eq_comm (a := f 0), eq_comm (a := g 0)]

theorem ext_entry {a b : centralizerAlgebra
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2}
    (h : ∀ f g, entry a f g = entry b f g) : a = b :=
  Subtype.ext ((basisTwo k N).ext fun g => (basisTwo k N).ext_elem fun f => h f g)

/-- If there are two basis vectors, an element of the second algebra is zero as soon as it has no
entries besides those at `(e ⊗ e, e ⊗ e)`. -/
theorem eq_zero_of_entry [CharZero k] {i j : Fin N} (hij : i ≠ j)
    (h : ∀ f g, ¬(f 0 = f 1 ∧ f = g) → entry a f g = 0) : a = 0 := by
  have hc : ∀ f, f 0 ≠ f 1 → (basisTwo k N).coord f ∘ₗ a.1 = 0 := fun f hf =>
    (basisTwo k N).ext fun g => h f g fun hg => hf hg.1
  have hp : ∀ p : Fin N, a.1 (basisTwo k N ![p, p]) =
      entry a ![p, p] ![p, p] • basisTwo k N ![p, p] := fun p => by
    refine (basisTwo k N).ext_elem fun f => ?_
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hf
    · rw [← hf, smul_eq_mul, mul_one, entry]
    · rw [smul_zero]
      exact h f _ fun hg => hf hg.2.symm
  have hz : entry a ![i, i] ![i, i] = 0 := by
    let v : Fin N → k := Pi.single i 1 + Pi.single j 2
    have hv : v ⬝ᵥ v = 5 := by
      simp [v, hij, hij.symm]
      norm_num
    let R : Matrix (Fin N) (Fin N) k := 1 - (2 / 5 : k) • Matrix.vecMulVec v v
    have hR : ∀ x, R.mulVec x = x - (2 / 5 * (v ⬝ᵥ x)) • v := fun x => by
      simp [R, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, smul_smul]
    have hi : R.mulVec (Pi.single i 1) = Pi.single i (3 / 5) + Pi.single j (-4 / 5) := by
      have h3 : v ⬝ᵥ Pi.single i 1 = 1 := by simp [v, hij]
      rw [hR, h3]
      ext l
      by_cases h4 : l = i
      · subst h4
        simp [v, hij]
        norm_num
      by_cases h5 : l = j
      · subst h5
        simp [v, hij.symm]
        norm_num
      · simp [v, h4, h5]
    have h1 := mem_orthogonal_iff.1 a.2 ⟨R, mem_orthogonalGroup_iff_dotProduct.2 fun x y => by
      rw [hR, hR, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, dotProduct_comm x v]
      simp only [smul_eq_mul]
      ring⟩ (basisTwo k N ![i, i])
    have h2 : (basisTwo k N).coord ![i, j] (PiTensorProduct.map (fun _ => Matrix.toLin' R)
        (a.1 (basisTwo k N ![i, i]))) = 0 :=
      (congrArg _ h1).trans (LinearMap.congr_fun (hc ![i, j] hij) _)
    rw [hp, map_smul, map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_two] at h2
    simpa [hi, hij, hij.symm] using h2
  refine ext_entry fun f g => ?_
  rw [show entry (0 : centralizerAlgebra
    (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2) f g = 0 by simp [entry]]
  by_cases hf : f 0 = f 1 ∧ f = g
  · have h1 := entry_comp a (Equiv.swap i (f 0)) ![i, i] ![i, i]
    have h2 : Equiv.swap i (f 0) ∘ ![i, i] = f := by
      funext l
      fin_cases l
      · simp
      · simpa using hf.1
    rw [← hf.2]
    rwa [h2, hz] at h1
  · exact h f g hf

/-- Two different indices can be moved to two different indices. -/
theorem exists_perm {i j p q : Fin N} (hij : i ≠ j) (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin N), σ i = p ∧ σ j = q := by
  refine ⟨(Equiv.swap i p).trans (Equiv.swap (Equiv.swap i p j) q), ?_, by simp⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hpq]
  exact fun h => hij ((Equiv.swap i p).injective ((Equiv.swap_apply_left i p).trans h))

/-- The entries of a combination of `1`, the crossing and the hook. -/
theorem entry_sum (x y z : k) (f g : Fin 2 → Fin N) :
    entry (x • 1 + y • crossing (dotProductBilin k k) 0 + z • hook (dotProductBilin k k) 0) f g =
      x * (if g = f then 1 else 0) + y * (if g 0 = f 1 ∧ g 1 = f 0 then 1 else 0) +
        z * if g 0 = g 1 ∧ f 0 = f 1 then 1 else 0 := by
  rw [← entry_one, ← entry_crossing, ← entry_hook]
  simp [entry]

/-- The second algebra of the orthogonal group is spanned by `1`, the crossing and the hook. -/
theorem exists_eq_sum [CharZero k] :
    ∃ x y z : k,
      x • 1 + y • crossing (dotProductBilin k k) 0 + z • hook (dotProductBilin k k) 0 = a := by
  by_cases hN : ∃ i j : Fin N, i ≠ j
  · obtain ⟨i, j, hij⟩ := hN
    refine ⟨entry a ![i, j] ![i, j], entry a ![j, i] ![i, j], entry a ![j, j] ![i, i], ?_⟩
    generalize hb : entry a ![i, j] ![i, j] • (1 : centralizerAlgebra
      (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2) +
        entry a ![j, i] ![i, j] • crossing (dotProductBilin k k) 0 +
          entry a ![j, j] ![i, i] • hook (dotProductBilin k k) 0 = b
    have h1 : a + (-1 : k) • b = 0 := eq_zero_of_entry _ hij fun f g hfg => by
      rw [show entry (a + (-1 : k) • b) f g = entry a f g - entry b f g by
        simp [entry, sub_eq_add_neg], ← hb, entry_sum, sub_eq_zero]
      obtain ⟨p, q, rfl⟩ : ∃ p q, f = ![p, q] := ⟨f 0, f 1, by ext l; fin_cases l <;> rfl⟩
      obtain ⟨r, s, rfl⟩ : ∃ r s, g = ![r, s] := ⟨g 0, g 1, by ext l; fin_cases l <;> rfl⟩
      have hσ : ∀ (σ : Equiv.Perm (Fin N)) (l m l' m' : Fin N),
          entry a ![σ l, σ m] ![σ l', σ m'] = entry a ![l, m] ![l', m'] := fun σ l m l' m' => by
        rw [← entry_comp a σ ![l, m] ![l', m']]
        congr 1 <;> (ext t; fin_cases t <;> rfl)
      have hv : ∀ l m l' m' : Fin N, ![l, m] = ![l', m'] ↔ l = l' ∧ m = m' := fun l m l' m' => by
        simp
      simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one] at hfg ⊢
      by_cases hrs : r = s
      · subst hrs
        by_cases hpq : p = q
        · subst hpq
          have hpr : p ≠ r := by tauto
          obtain ⟨σ, rfl, rfl⟩ := exists_perm hij hpr.symm
          simp [hσ, hij]
        · rw [entry_eq_zero a two_ne_zero p]
          · have h2 : ¬(r = p ∧ r = q) := fun h => hpq (h.1.symm.trans h.2)
            have h3 : ¬(r = q ∧ r = p) := fun h => hpq (h.2.symm.trans h.1)
            simp [h2, h3, hpq]
          · by_cases h2 : r = p <;> simp [h2, Ne.symm hpq]
      · by_cases h1 : r = p ∧ s = q
        · obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨σ, rfl, rfl⟩ := exists_perm hij hrs
          simp [hσ, hij]
        by_cases h2 : r = q ∧ s = p
        · obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨σ, rfl, rfl⟩ := exists_perm hij hrs
          simp [hσ, hij, hij.symm]
        have h3 : entry a ![p, q] ![r, s] = 0 := by
          by_cases h4 : p = r ∨ q = r
          · refine entry_eq_zero a two_ne_zero s ?_
            have h5 : p ≠ s := fun h => by
              subst h
              exact h4.elim (fun h => hrs h.symm) fun h => h2 ⟨h.symm, rfl⟩
            have h6 : q ≠ s := fun h => by
              subst h
              exact h4.elim (fun h => h1 ⟨h.symm, rfl⟩) fun h => hrs h.symm
            simp [h5, h6, hrs]
          · rw [not_or] at h4
            refine entry_eq_zero a two_ne_zero r ?_
            simp [h4, Ne.symm hrs]
        simp [h1, h2, h3, hrs]
    calc b = a + (-1 : k) • b + (1 : k) • b := by rw [h1, one_smul, zero_add]
      _ = a := by rw [add_assoc, ← add_smul]; simp
  · rw [not_exists] at hN
    simp only [not_exists, not_ne_iff] at hN
    rcases isEmpty_or_nonempty (Fin N) with h | ⟨⟨i⟩⟩
    · exact ⟨0, 0, 0, ext_entry fun f => (h.false (f 0)).elim⟩
    · have h1 : ∀ f : Fin 2 → Fin N, f = fun _ => i := fun f => funext fun l => hN _ _
      refine ⟨entry a (fun _ => i) fun _ => i, 0, 0, ext_entry fun f g => ?_⟩
      rw [entry_sum, h1 f, h1 g]
      simp

/-- **The dimension of the second algebra** of the orthogonal group is `1 · 3`. -/
theorem finrank_orthogonal_two [CharZero k] (hN : 2 ≤ N) :
    Module.finrank k (centralizerAlgebra
      (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) 2) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let F : k × k × k →ₗ[k] centralizerAlgebra
      (dotProductBilin k k : LinearMap.BilinForm k (Fin (m + 2) → k)) 2 :=
    (LinearMap.toSpanSingleton k _ 1).coprod
      ((LinearMap.toSpanSingleton k _ (crossing _ 0)).coprod
        (LinearMap.toSpanSingleton k _ (hook _ 0)))
  have hF : ∀ x y z, F (x, y, z) = x • 1 + y • crossing (dotProductBilin k k) 0 +
      z • hook (dotProductBilin k k) 0 := fun x y z => (add_assoc _ _ _).symm
  have h1 : Function.Bijective F := by
    refine ⟨fun ⟨x, y, z⟩ ⟨x', y', z'⟩ h => ?_, fun a => ?_⟩
    · rw [hF, hF] at h
      have h2 := fun f g => congrArg (fun b => entry b f g) h
      simp only [entry_sum] at h2
      have h3 := h2 ![0, 1] ![0, 1]
      have h4 := h2 ![1, 0] ![0, 1]
      have h5 := h2 ![1, 1] ![0, 0]
      simp at h3 h4 h5
      simp [h3, h4, h5]
    · obtain ⟨x, y, z, h⟩ := exists_eq_sum a
      exact ⟨(x, y, z), (hF x y z).trans h⟩
  rw [← (LinearEquiv.ofBijective F h1).finrank_eq]
  simp

end SecondAlgebra

section Examples

/-- The parameter of the orthogonal group in dimension `N` is `N`. -/
theorem hook_mul_self_orthogonal (N : ℕ) (i : Fin (n + 1)) :
    hook (dotProductBilin k k : LinearMap.BilinForm k (Fin N → k)) i * hook _ i =
      (N : k) • hook _ i := by
  rw [hook_mul_self_of_isSymm (nondegenerate_dotProduct N) ⟨fun x y => dotProduct_comm x y⟩,
    Module.finrank_fin_fun]

/-- The parameter of the symplectic group in dimension `2 N` is `-2 N`. -/
theorem hook_mul_self_symplectic (N : ℕ) (i : Fin (n + 1)) :
    hook (SymplecticGroup.symplecticForm (Fin N) k) i * hook _ i = (-(2 * N) : k) • hook _ i := by
  rw [hook_mul_self_of_isAlt (nondegenerate_symplecticForm (Fin N)) fun x => by
    rw [SymplecticGroup.symplecticForm_eq_sum]
    simp]
  simp [two_mul]

/-- The convention for degenerate forms: the hook is zero. -/
theorem hook_of_not_nondegenerate [FiniteDimensional k V] (hB : ¬B.Nondegenerate)
    (i : Fin (n + 1)) : hook B i = 0 := by
  refine Subtype.ext (LinearMap.ext fun x => (splitPair k V i).injective ?_)
  have h : LieAlgebra.casimirTensor B = 0 :=
    dif_neg fun h => hB ((LieAlgebra.bijective_iff_nondegenerate B).1 h)
  change splitPair k V i ((splitPair k V i).symm _) = splitPair k V i 0
  rw [LinearEquiv.apply_symm_apply, h, LinearMap.smulRight_zero]
  simp

/-- In a plane an alternating form satisfies Plücker's relation. -/
theorem alt_plane (h2 : Module.finrank k V = 2) (hB : B.IsAlt) (x y z : V) :
    B x y • z + B y z • x + B z x • y = 0 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ h2
  let b := Module.finBasisOfFinrankEq k V h2
  have h1 : ∀ v, ∃ p q : k, v = p • b 0 + q • b 1 := fun v =>
    ⟨b.repr v 0, b.repr v 1, by conv_lhs => rw [← b.sum_repr v, Fin.sum_univ_two]⟩
  obtain ⟨p, q, rfl⟩ := h1 x
  obtain ⟨r, s, rfl⟩ := h1 y
  obtain ⟨t, u, rfl⟩ := h1 z
  have h0 : B (b 1) (b 0) = -B (b 0) (b 1) := (hB.neg_eq _ _).symm
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.self_eq_zero, h0]
  module

/-- In the symplectic plane, where the parameter is `-2`, the sum of the crossing, the hook and the
identity is zero. -/
theorem one_add_crossing_add_hook (h2 : Module.finrank k V = 2) [FiniteDimensional k V]
    (hB : B.IsAlt) (hB' : B.Nondegenerate) (i : Fin (n + 1)) :
    1 + crossing B i + hook B i = 0 := by
  obtain ⟨e', h⟩ := exists_dual hB' (Module.finBasis k V)
  refine ext_tprod fun v => (splitPair k V i).injective ?_
  change splitPair k V i (PiTensorProduct.tprod k v + (crossing B i).1 (PiTensorProduct.tprod k v) +
    (hook B i).1 (PiTensorProduct.tprod k v)) = splitPair k V i 0
  rw [crossing_tprod, hook_tprod h, sign, if_pos hB, neg_one_smul]
  conv_lhs => enter [2, 1, 1]; rw [← put_self v i]
  simp only [map_smul, map_add, map_neg, map_zero, map_sum, splitPair_tprod_put]
  generalize v i.castSucc = x
  generalize v i.succ = y
  rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_neg,
    ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
  refine (congrArg _ ?_).trans (TensorProduct.tmul_zero _ _)
  have h3 : ∀ a, B x y • (Module.finBasis k V a ⊗ₜ[k] e' a) =
      B (Module.finBasis k V a) y • (x ⊗ₜ[k] e' a) - B (Module.finBasis k V a) x • (y ⊗ₜ e' a) :=
    fun a => by
      have h4 := alt_plane h2 hB x y (Module.finBasis k V a)
      rw [← hB.neg_eq (Module.finBasis k V a) y] at h4
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        ← TensorProduct.sub_tmul]
      congr 1
      rw [← sub_eq_zero, ← h4]
      module
  rw [← hB.neg_eq x y, neg_smul, Finset.smul_sum, Finset.sum_congr rfl fun a _ => h3 a,
    Finset.sum_sub_distrib]
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, sum_right h hB']
  abel

end Examples

end Published5.CentralizerTowerSanity
