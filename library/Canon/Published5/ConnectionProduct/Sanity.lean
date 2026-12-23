import Canon.Lemmas.Links5.Connection.Fusion
import Canon.Published5.ConnectionProduct
import Canon.Published5.StringAlgebra.Sanity

/-!
# Tests for the bimodule of a product of connections

* Values on tensors of open strings, and that they determine the isomorphism.
* The isomorphism is isometric.
* The standard form of a string algebra: strings act by multiplication from both sides, the
  involution is the modular conjugation, and the cone contains the positive combinations of strings.
-/

namespace Published5.ConnectionProductSanity

open Connection OpenStringsSanity PathSystem StringAlgebraSanity VonNeumannAlgebra
open scoped ComplexOrder InnerProductSpace

variable {K L M : PointedGraph} {α : Connection K L} {β : Connection L M}

/-- Value. The tensor of combinations of open strings is sent to their product. -/
theorem prodIso_tmul_vector (x : L.paths.intertwiners α.paths) (y : M.paths.intertwiners β.paths) :
    (prodIso α β).hom.toCLM ((BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
      (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
        α.toBimodule β.toBimodule).tmul (bounded x) (vector y)) = vector (comp (mulOpen β x) y) :=
  (prodIso_tmul x _).trans (toCLM_vector _ y)

/-- Value. The tensor of the open strings `(ξ m, η)` and `(η' n, θ)` is sent to `(ξ m n, θ)` if `η =
η'`, and otherwise to `0`. -/
theorem prodIso_tmul_openString {n : ℕ} {v : K.Vertex} {w : L.Vertex} {u : M.Vertex}
    {ξ : K.Path n v}
    {m : α.Edge v w} {η η' : L.Path n w} {m' : β.Edge w u} {θ : M.Path n u}
    {x : L.paths.intertwiners α.paths} {y : M.paths.intertwiners β.paths}
    {z : M.paths.intertwiners (α.prod β).paths} (hx : IsOpenString (R := α.paths) x ⟨v, ξ, m⟩ η)
    (hy : IsOpenString (R := β.paths) y ⟨w, η', m'⟩ θ)
    (hz : IsOpenString (R := (α.prod β).paths) z ⟨v, ξ, w, m, m'⟩ θ) :
    (prodIso α β).hom.toCLM ((BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
      (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
        α.toBimodule β.toBimodule).tmul (bounded x) (vector y)) = if η = η' then vector z
        else 0 := by
  have h1 : Links5.StartsAt n (mulOpen β x) := fun k hk u => by
    have h2 : x.1 (k + 1) = fun w => exchange (K.Path k) α.matrix w * amplify L.Edge (x.1 k) w :=
      funext fun w => hx.2 k hk w
    have h3 := mulOpen_step α β (x.1 k) u
    rw [← h2] at h3
    exact h3
  have h2 : (comp (mulOpen β x) y).1 n = if η = η' then z.1 n else 0 := by
    funext u'
    refine (submatrix_mul_right (amplify β.Edge (x.1 n) u') (y.1 n u') prolongAssoc.symm).trans ?_
    rw [hx.1, hy.1, hz.1, Links5.amplify_single, Matrix.sum_mul]
    obtain rfl | hu := eq_or_ne u' u
    · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem m' (Finset.mem_univ m') fun e _ he =>
        Matrix.single_mul_single_of_ne _ _ _ _
        (fun h => he (show η = η' ∧ e = m' by simpa using h).2) _]
      split_ifs with h3
      · rw [h3, Matrix.single_mul_single_same, one_mul, Pi.single_eq_same]
        exact Matrix.submatrix_single_equiv prolongAssoc.symm (Equiv.refl _) _ θ 1
      · rw [Matrix.single_mul_single_of_ne _ _ _ _ (fun h =>
          h3 (show η = η' ∧ m' = m' by simpa using h).1)]
        rfl
    · simp only [Pi.single_eq_of_ne hu, Matrix.mul_zero, Finset.sum_const_zero]
      split_ifs
      · rw [Pi.single_eq_of_ne hu]
        rfl
      · rfl
  rw [prodIso_tmul_vector, ← Links5.ofLevel_eq_vector (h1.comp hy.startsAt), h2]
  split_ifs
  · exact Links5.ofLevel_eq_vector hz.startsAt
  · exact map_zero _

/-- The values on open strings determine the isomorphism. -/
theorem prodIso_unique {f : (BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
      (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
        α.toBimodule β.toBimodule).toBimodule ⟶ (α.prod β).toBimodule}
    (h : ∀ (x : L.paths.intertwiners α.paths) (y : M.paths.intertwiners β.paths),
      f.toCLM ((BimoduleBicategory.fusion _ _).tmul (bounded x) (vector y)) =
        vector (comp (mulOpen β x) y)) : f = (prodIso α β).hom :=
  Links5.hom_ext_open fun x η => Eq.trans (DFunLike.congr_fun (f := f.toCLM ∘L
    (Links5.fusion α.toBimodule β.toBimodule).creation (bounded x)) (g := toCLM (mulOpen β x))
      (ext_vector fun y => (h x y).trans (toCLM_vector _ y).symm) η) (prodIso_tmul x η).symm

/-- The choice of the tensor product does not matter: for every other tensor product `F` exactly one
isomorphism has the same values on the tensors of open strings. -/
theorem existsUnique_iso_tmul_eq
    (F : RelativeTensorProduct L.standardForm α.toBimodule β.toBimodule) :
    ∃! i : F.toBimodule ≅ (α.prod β).toBimodule,
      ∀ (x : L.paths.intertwiners α.paths) (y : M.paths.intertwiners β.paths),
        i.hom.toCLM (F.tmul (bounded x) (vector y)) =
          (prodIso α β).hom.toCLM
          ((BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
            (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
              α.toBimodule β.toBimodule).tmul (bounded x) (vector y)) := by
  obtain ⟨i, hi, h⟩ := existsUnique_iso_prod F
  refine ⟨i, fun x y => (hi x _).trans (prodIso_tmul x _).symm, fun j hj => h j fun x η => ?_⟩
  exact DFunLike.congr_fun (f := j.hom.toCLM ∘L F.creation (bounded x)) (g := toCLM (mulOpen β x))
    (ext_vector fun y => (hj x y).trans (prodIso_tmul x _)) η

/-- The isomorphism is isometric. -/
theorem norm_prodIso (α : Connection K L) (β : Connection L M) (v) :
    ‖(prodIso α β).hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis α.exists_nonempty_path
  have h1 := transfer_toCLM_one hb
  obtain ⟨Φ, hΦ⟩ := (Links5.fusion α.toBimodule β.toBimodule).exists_unitary (ξ := bounded) (b := b)
    (T := fun x => toCLM (mulOpen β x)) h1
    (transfer_toCLM_one (sum_mulOpen_mul_conjTranspose β hb)) adjoint_mulOpen_comp
  have h2 : (prodIso α β).hom.toCLM = Φ.toContinuousLinearEquiv.toContinuousLinearMap :=
    (Links5.fusion α.toBimodule β.toBimodule).ext_of_basis (ξ := bounded) (b := b) h1 fun x η =>
      (prodIso_tmul x η).trans (hΦ x η).symm
  rw [h2]
  exact Φ.norm_map v

/-- Value. In the standard form of the string algebra, strings act by multiplication from the
left. -/
theorem standardForm_rep_vector (a b : L.Strings) :
    L.standardForm.rep (string a) (vector b) = vector (comp a b) :=
  toCLM_vector a b

/-- Value. In the standard form of the string algebra, strings act by multiplication from the
right. -/
theorem standardForm_right_vector (a b : L.Strings) :
    (L.standardForm.right (string b)).unop (vector a) = vector (comp a b) :=
  (rightMul_vector (string b) a).trans
    ((congrArg (toCLM a) (PointedGraph.toCLM_vacuum b)).trans (toCLM_vector a b))

/-- The involution of the standard form is the modular conjugation. -/
theorem standardForm_J (L : PointedGraph) : L.standardForm.J =
    L.isCyclicSeparating.subspace.conjugation :=
  L.involution_eq

/-- The cone of the standard form contains the positive combinations `a a*` of strings. -/
theorem vector_mem_cone (a : L.Strings) : vector (comp a (dagger a)) ∈ L.standardForm.cone :=
  subset_closure ⟨toCLM a * star (toCLM a), mul_mem (toCLM_mem a) (star_mem (toCLM_mem a)),
    mul_star_self_nonneg _, by
      rw [ContinuousLinearMap.star_eq_adjoint, adjoint_toCLM, ContinuousLinearMap.mul_def,
        ← toCLM_comp, PointedGraph.toCLM_vacuum]⟩

/-- The cone of the standard form does not contain the negative of the unit. -/
theorem neg_vacuum_notMem_cone (L : PointedGraph) : -L.vacuum ∉ L.standardForm.cone := fun h => by
  have h0 : L.vacuum ∈ L.standardForm.cone :=
    subset_closure ⟨1, one_mem _, zero_le_one, rfl⟩
  rw [L.standardForm.cone_eq] at h
  have h1 : 0 ≤ ⟪-L.vacuum, L.vacuum⟫_ℂ := h _ h0
  have h2 : ‖L.vacuum‖ = 1 := OpenStringsSanity.norm_vector_id
  rw [inner_neg_left, inner_self_eq_norm_sq_to_K, h2] at h1
  norm_num at h1

end Published5.ConnectionProductSanity
