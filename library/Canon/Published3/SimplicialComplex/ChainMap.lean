/-
The chain map induced by a simplicial map.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Lemmas.Links3.SimplicialComplex.SortSign
import Canon.SimplicialComplex.SimplicialMap

/-!
# The chain map induced by a simplicial map

The simplicial chains of a complex `K` with ordered vertices have the simplices
`⟨v₀, …, v_q⟩`, `v₀ < ⋯ < v_q`, as a basis.  For vertices in another order the oriented simplex
`[v₀, …, v_q]` is this basis element up to the sign of the permutation that puts them in order.  A
simplicial map `f : K → L` carries `[v₀, …, v_q]` to `[f v₀, …, f v_q]`.

## Main definitions

* `Published3.orientedSimplex`: the oriented simplex `[w₀, …, w_q]` as a chain.
* `Published3.simplicialChainMap`: the chain map of a simplicial map.
* `Published3.simplicialChainIso`: the isomorphism of chain complexes of a simplicial isomorphism.
-/

universe u v

open CategoryTheory Finset

namespace Published3

variable {V W : Type u} [LinearOrder V] [LinearOrder W] (K : AbstractSimplicialComplex V)
  (L : AbstractSimplicialComplex W) (R : Type v) [Ring R]

/-- The oriented simplex `[w₀, …, w_q]` of the complex `L` as a simplicial chain, for vertices
`w₀, …, w_q` of a simplex of `L`: the simplex `{w₀, …, w_q}` with the sign of the permutation that
puts its vertices in increasing order, and zero when two of them are equal. -/
noncomputable def orientedSimplex {q : ℕ} (w : Fin (q + 1) → W) (hw : univ.image w ∈ L) :
    L.Simplex q →₀ R :=
  open scoped Classical in
  if h : Function.Injective w then
    Finsupp.single
      ⟨univ.image w, hw, by rw [card_image_of_injective _ h, card_univ, Fintype.card_fin]⟩
      ((Equiv.Perm.sign (Tuple.sort w) : ℤ) : R)
  else 0

variable {L}

/-- Sorting distinct vertices of a simplex gives its vertices in increasing order. -/
theorem comp_sort_eq_vertex {q : ℕ} {w : Fin (q + 1) → W} (h : Function.Injective w)
    (t : L.Simplex q) (ht : univ.image w = t.vertices) : w ∘ Tuple.sort w = t.vertex :=
  orderEmbOfFin_unique t.card_eq
    (fun i => ht ▸ mem_image_of_mem w (mem_univ (Tuple.sort w i))) (strictMono_comp_sort h)

/-- The coefficient of a simplex in an oriented simplex is a determinant. -/
theorem orientedSimplex_apply {q : ℕ} (w : Fin (q + 1) → W) (hw : univ.image w ∈ L)
    (t : L.Simplex q) :
    orientedSimplex L R w hw t =
      ((Matrix.of fun i j => if w i = t.vertex j then (1 : ℤ) else 0).det : R) := by
  classical
  unfold orientedSimplex
  split_ifs with h
  · rw [Finsupp.single_apply]
    split_ifs with ht
    · subst ht
      rw [det_eq_sign_sort h (comp_sort_eq_vertex h _ rfl)]
    · obtain ⟨i, hi⟩ : ∃ i, w i ∉ t.vertices := by
        by_contra! hi
        refine ht (AbstractSimplicialComplex.Simplex.ext (eq_of_subset_of_card_le
          (image_subset_iff.2 fun i _ => hi i) ?_))
        rw [t.card_eq, card_image_of_injective _ h, card_univ, Fintype.card_fin]
      rw [Matrix.det_eq_zero_of_row_eq_zero i fun j =>
        if_neg fun e : w i = t.vertex j => hi (e ▸ t.vertex_mem j), Int.cast_zero]
  · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 h
    rw [Matrix.det_zero_of_row_eq hij (funext fun k => by simp [e]), Int.cast_zero]
    rfl

/-- A face of an oriented simplex of `L` is a simplex of `L`. -/
theorem image_comp_succAbove_mem {q : ℕ} {w : Fin (q + 2) → W} (hw : univ.image w ∈ L)
    (m : Fin (q + 2)) : univ.image (w ∘ m.succAbove) ∈ L :=
  (L.isRelLowerSet_faces hw).2 (image_subset_iff.2 fun _ _ => mem_image_of_mem w (mem_univ _))
    (univ_nonempty.image _)

/-- The boundary of an oriented simplex is the alternating sum of its faces. -/
theorem simplicialBoundaryMap_orientedSimplex {q : ℕ} (w : Fin (q + 2) → W)
    (hw : univ.image w ∈ L) :
    L.simplicialBoundaryMap R q (orientedSimplex L R w hw) =
      ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) •
        orientedSimplex L R (w ∘ m.succAbove) (image_comp_succAbove_mem hw m) := by
  classical
  by_cases h : Function.Injective w
  · have hs := comp_sort_eq_vertex h
      (⟨univ.image w, hw, by rw [card_image_of_injective _ h, card_univ, Fintype.card_fin]⟩ :
        L.Simplex (q + 1)) rfl
    rw [← (Equiv.sum_comp (Tuple.sort w) _), orientedSimplex, dif_pos h,
      AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_single,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [orientedSimplex, dif_pos (h.comp Fin.succAbove_right_injective),
      sign_sort_comp_succAbove h k, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, zsmul_eq_mul, ← Int.cast_mul,
      ← Int.cast_mul]
    refine congrArg₂ Finsupp.single (AbstractSimplicialComplex.Simplex.ext ?_)
      (congrArg Int.cast ?_)
    · change (univ.image w).erase _ = univ.image (w ∘ (Tuple.sort w k).succAbove)
      rw [← hs, ← image_image, Fin.image_succAbove_univ, Function.comp_apply, ← image_erase h,
        compl_eq_univ_sdiff, sdiff_singleton_eq_erase]
    · rw [← mul_assoc, ← pow_add, add_comm, add_assoc, pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  · have h0 : orientedSimplex L R w hw = 0 := dif_neg h
    rw [h0, map_zero]
    ext t
    obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 h
    have hB := Matrix.det_succ_column_zero (Matrix.of fun i : Fin (q + 2) =>
      (Fin.cons 1 fun j => if w i = t.vertex j then 1 else 0 : Fin (q + 2) → ℤ))
    rw [Matrix.det_zero_of_row_eq hij (funext fun k => by simp [e])] at hB
    rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
    simp only [Finsupp.smul_apply, orientedSimplex_apply, zsmul_eq_mul, ← Int.cast_mul,
      ← Int.cast_sum]
    refine Int.cast_zero.symm.trans (congrArg _ (hB.trans (Finset.sum_congr rfl fun m _ => ?_)))
    rw [Matrix.of_apply, Fin.cons_zero, mul_one]
    rfl

/-- A permutation of the vertices multiplies an oriented simplex by its sign. -/
theorem orientedSimplex_comp_perm {q : ℕ} (w : Fin (q + 1) → W) (hw : univ.image w ∈ L)
    (σ : Equiv.Perm (Fin (q + 1))) (hσ : univ.image (w ∘ σ) ∈ L) :
    orientedSimplex L R (w ∘ σ) hσ =
      (Equiv.Perm.sign σ : ℤ) • orientedSimplex L R w hw := by
  ext t
  rw [Finsupp.smul_apply, orientedSimplex_apply, orientedSimplex_apply, zsmul_eq_mul,
    ← Int.cast_mul, ← Int.cast_id (n := (Equiv.Perm.sign σ : ℤ)), ← Matrix.det_permute]
  rfl

/-- The vertices of a simplex in increasing order give the simplex with the sign `1`. -/
theorem orientedSimplex_vertex {q : ℕ} (s : L.Simplex q) (hs : univ.image s.vertex ∈ L) :
    orientedSimplex L R s.vertex hs = Finsupp.single s 1 := by
  rw [orientedSimplex, dif_pos s.vertex.injective, Tuple.sort_eq_refl_iff_monotone.2
    s.vertex.monotone, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one]
  exact congrArg (Finsupp.single · 1)
    (AbstractSimplicialComplex.Simplex.ext (image_orderEmbOfFin_univ _ s.card_eq))

/-- The differential of the simplicial chain complex is the boundary map. -/
theorem simplicialChainComplex_d (q : ℕ) :
    (L.simplicialChainComplex R).d (q + 1) q = ModuleCat.ofHom (L.simplicialBoundaryMap R q) :=
  ChainComplex.of_d (fun q => ModuleCat.of R (L.Simplex q →₀ R))
    (fun q => ModuleCat.ofHom (L.simplicialBoundaryMap R q)) q

/-- The image of the vertices of a simplex under a simplicial map is a simplex. -/
theorem image_comp_vertex_mem {K : AbstractSimplicialComplex V} {f : V → W}
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) {q : ℕ} (s : K.Simplex q) :
    univ.image (f ∘ s.vertex) ∈ L := by
  rw [← image_image]
  exact hf _ ((image_orderEmbOfFin_univ _ s.card_eq).symm ▸ s.mem)

variable {K}

/-- The chain map induced by a simplicial map `f`, on `q`-chains: the simplex `⟨v₀, …, v_q⟩` goes to
`[f v₀, …, f v_q]`. -/
noncomputable def simplicialChainMapAt (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) (q : ℕ) :
    (K.Simplex q →₀ R) →ₗ[R] (L.Simplex q →₀ R) :=
  Finsupp.linearCombination R fun s =>
    orientedSimplex L R (f ∘ s.vertex) (image_comp_vertex_mem hf s)

/-- The induced maps commute with the boundary maps. -/
theorem simplicialBoundaryMap_comp_simplicialChainMapAt (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) (q : ℕ) :
    L.simplicialBoundaryMap R q ∘ₗ simplicialChainMapAt R f hf (q + 1) =
      simplicialChainMapAt R f hf q ∘ₗ K.simplicialBoundaryMap R q := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  have hv (m : Fin (q + 2)) : (s.deleteVertex m).vertex = s.vertex ∘ m.succAbove :=
    funext (orderEmbOfFin_erase s.vertices s.card_eq m _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, simplicialChainMapAt, Finsupp.linearCombination_single, one_smul,
    simplicialBoundaryMap_orientedSimplex, AbstractSimplicialComplex.simplicialBoundaryMap,
    Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, simplicialChainMapAt, Finsupp.linearCombination_single, one_smul]
  simp only [hv]
  rfl

/-- The map induced by `f` carries every oriented simplex `[w₀, …, w_q]` to `[f w₀, …, f w_q]`. -/
theorem simplicialChainMapAt_orientedSimplex (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) {q : ℕ} (w : Fin (q + 1) → V)
    (hw : univ.image w ∈ K) (hfw : univ.image (f ∘ w) ∈ L) :
    simplicialChainMapAt R f hf q (orientedSimplex K R w hw) =
      orientedSimplex L R (f ∘ w) hfw := by
  by_cases h : Function.Injective w
  · have hs := comp_sort_eq_vertex h
      (⟨univ.image w, hw, by rw [card_image_of_injective _ h, card_univ, Fintype.card_fin]⟩ :
        K.Simplex q) rfl
    rw [orientedSimplex, dif_pos h, simplicialChainMapAt, Finsupp.linearCombination_single,
      Int.cast_smul_eq_zsmul]
    simp only [← hs, ← Function.comp_assoc]
    rw [orientedSimplex_comp_perm R (f ∘ w) hfw, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  · rw [orientedSimplex, dif_neg h, map_zero, orientedSimplex, dif_neg fun h' => h h'.of_comp]

/-- The **chain map induced by a simplicial map** `f : K → L`, on simplicial chains with
coefficients in `R`.  It carries the oriented simplex `⟨v₀, …, v_q⟩` of `K` to the oriented simplex
`[f v₀, …, f v_q]` of `L`, which is zero when two of these vertices are equal and which has a sign
when they are not in increasing order.

See more: standard textbooks
Convention: the vertices of both complexes are totally ordered, and the chains have the simplices with their vertices in increasing order as a basis. -/
noncomputable def simplicialChainMap (f : V → W)
    (hf : K.IsCombinatorial L.toPreAbstractSimplicialComplex f) :
    K.simplicialChainComplex R ⟶ L.simplicialChainComplex R :=
  ChainComplex.ofHom (fun q => ModuleCat.ofHom (simplicialChainMapAt R f hf q)) fun q => by
    rw [simplicialChainComplex_d, simplicialChainComplex_d]
    exact ModuleCat.hom_ext (simplicialBoundaryMap_comp_simplicialChainMapAt R f hf q)

/-- The chain maps of a simplicial isomorphism and of its inverse are inverse to each other. -/
theorem simplicialChainMap_comp_symm (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) :
    simplicialChainMap R e he ≫ simplicialChainMap R e.symm he' = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun q =>
    ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_)
  change simplicialChainMapAt R e.symm he' q (simplicialChainMapAt R e he q (Finsupp.single s 1)) =
    Finsupp.single s 1
  have hs : univ.image s.vertex ∈ K := (image_orderEmbOfFin_univ _ s.card_eq).symm ▸ s.mem
  have hse : e.symm ∘ e ∘ s.vertex = s.vertex := funext fun i => e.symm_apply_apply _
  rw [← orientedSimplex_vertex R s hs, simplicialChainMapAt_orientedSimplex R e he _ _
    (image_comp_vertex_mem he s), simplicialChainMapAt_orientedSimplex R e.symm he' _ _
    (hse.symm ▸ hs)]
  simp only [hse]

/-- The **isomorphism of simplicial chain complexes induced by a simplicial isomorphism** `e` from
`K` to `L`, a bijection of the vertices which is a simplicial map in both directions.  It is the
chain map of `e`, and its inverse is the chain map of the inverse bijection.

See more: standard textbooks
Convention: a simplicial complex contains all its vertices as simplices, so `e` is a bijection between the types of the vertices. -/
noncomputable def simplicialChainIso (e : V ≃ W)
    (he : K.IsCombinatorial L.toPreAbstractSimplicialComplex e)
    (he' : L.IsCombinatorial K.toPreAbstractSimplicialComplex e.symm) :
    K.simplicialChainComplex R ≅ L.simplicialChainComplex R where
  hom := simplicialChainMap R e he
  inv := simplicialChainMap R e.symm he'
  hom_inv_id := simplicialChainMap_comp_symm R e he he'
  inv_hom_id := simplicialChainMap_comp_symm R e.symm he' he

end Published3
