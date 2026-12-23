/-
Tests for the formal characters of endomorphisms.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Published3.QuantumGroup.CharacterLine
import Canon.Published3.QuantumGroup.EndCharacter

/-!
# Tests for `Canon.Published3.QuantumGroup.EndCharacter`

The coefficients are the traces on the weight spaces, for the identity the dimensions of the weight
spaces; the formal character is linear and has the symmetry of a trace.  It is computed for lines
and for the vector representation of `SL₂`.
-/

namespace Published3.QuantumGroup.EndCharacterSanity

universe u

open _root_.QuantumGroup
open CategoryTheory TensorProduct

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ} {K : Type*} [Field K] [Algebra k K]
  {V W : FreeLusztigRep G k q}

/-- Only finitely many weight spaces are not zero. -/
theorem finite_weight (V : FreeLusztigRep G k q) : {x | V.obj.weight x ≠ ⊥}.Finite := by
  have := V.property.1
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  refine S.finite_toSet.subset fun x hx => ?_
  by_contra h
  refine hx (disjoint_top.1 ?_)
  rw [← hS]
  refine (V.obj.iSupIndep_weight x).mono_right (iSup₂_le fun y hy => ?_)
  exact le_iSup₂_of_le y (fun hyx => h (by rw [← hyx]; exact hy)) le_rfl

/-- The coefficient at `x` is the trace on the weight space of `x`. -/
theorem coeff_endCharacter (f : V ⟶ V) (x : Λ) :
    (endCharacter K f).coeff x = LinearMap.trace K (K ⊗[k] V.obj.weight x)
      ((f.hom.1.restrict (f.hom.2.2 x)).baseChange K) := by
  have h (y : Λ) (hy : V.obj.weight y = ⊥) : LinearMap.trace K (K ⊗[k] V.obj.weight y)
      ((f.hom.1.restrict (f.hom.2.2 y)).baseChange K) = 0 := by
    have : Subsingleton (V.obj.weight y) := (Submodule.subsingleton_iff_eq_bot).2 hy
    rw [Subsingleton.elim (f.hom.1.restrict (f.hom.2.2 y)) 0, LinearMap.baseChange_zero, map_zero]
  have h₁ := AddMonoidHom.map_finsum
    ((Finsupp.applyAddHom x).comp (AddMonoidAlgebra.coeffAddEquiv (R := K)).toAddMonoidHom)
    (f := fun y => AddMonoidAlgebra.single y (LinearMap.trace K (K ⊗[k] V.obj.weight y)
      ((f.hom.1.restrict (f.hom.2.2 y)).baseChange K)))
    ((finite_weight V).subset fun y hy hy' => hy (by
      change AddMonoidAlgebra.single y _ = 0
      rw [h y hy', AddMonoidAlgebra.single_zero]))
  refine h₁.trans ((finsum_eq_single _ x fun y hy => ?_).trans ?_)
  · exact Finsupp.single_eq_of_ne hy.symm
  · exact Finsupp.single_eq_same

/-- The projection onto the weight space of `x`. -/
noncomputable def toWeight (V : FreeLusztigRep G k q) (x : Λ) : V.obj.V →ₗ[k] V.obj.weight x :=
  (V.obj.proj x).codRestrict _ (V.obj.proj_mem x)

/-- The weight spaces are finitely generated. -/
instance (x : Λ) : Module.Finite k (V.obj.weight x) :=
  have := V.property.1
  .of_surjective (toWeight V x) fun v => ⟨v, Subtype.ext (V.obj.proj_of_mem v.2)⟩

/-- The coefficient at `x` is the trace on the whole module of the endomorphism followed by the
projection onto the weight space of `x`.  So it lies in the image of `k`. -/
theorem coeff_endCharacter_eq_algebraMap (f : V ⟶ V) (x : Λ) : (endCharacter K f).coeff x =
    algebraMap k K (LinearMap.trace k V.obj.V (V.obj.proj x ∘ₗ f.hom.1)) := by
  have := V.property.1
  have := V.property.2
  have h₁ : f.hom.1.restrict (f.hom.2.2 x) =
      toWeight V x ∘ₗ f.hom.1 ∘ₗ (V.obj.weight x).subtype :=
    LinearMap.ext fun v => Subtype.ext (V.obj.proj_of_mem (f.hom.2.2 x v v.2)).symm
  have h₂ : V.obj.proj x ∘ₗ f.hom.1 =
      (f.hom.1 ∘ₗ (V.obj.weight x).subtype) ∘ₗ toWeight V x :=
    V.obj.linearMap_ext fun y v hv => by
      change V.obj.proj x (f.hom.1 v) = f.hom.1 (V.obj.proj x v)
      have hv' := f.hom.2.2 y v hv
      by_cases hy : y = x
      · subst hy
        rw [V.obj.proj_of_mem hv, V.obj.proj_of_mem hv']
      · rw [V.obj.proj_of_mem_of_ne hv hy, V.obj.proj_of_mem_of_ne hv' hy, map_zero]
  rw [coeff_endCharacter, h₁, LinearMap.baseChange_comp, LinearMap.trace_comp_comm', h₂,
    ← LinearMap.baseChange_comp, LinearMap.trace_baseChange]

/-- The coefficients of the identity are the dimensions of the weight spaces. -/
theorem coeff_endCharacter_id (x : Λ) :
    (endCharacter K (𝟙 V)).coeff x = Module.finrank K (K ⊗[k] V.obj.weight x) := by
  rw [coeff_endCharacter, ← LinearMap.trace_id]
  congr 1
  exact LinearMap.baseChange_id

/-- The coefficients add up to the trace on the whole module. -/
theorem sum_coeff_endCharacter (f : V ⟶ V) :
    ((endCharacter K f).coeff.sum fun _ c => c) =
      algebraMap k K (LinearMap.trace k V.obj.V f.hom.1) := by
  have := V.property.1
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have h : f.hom.1 = ∑ x ∈ S, V.obj.proj x ∘ₗ f.hom.1 := LinearMap.ext fun v => by
    have := LinearMap.congr_fun (V.obj.sum_proj hS) (f.hom.1 v)
    simpa [LinearMap.sum_apply] using this.symm
  rw [Finsupp.sum_of_support_subset (s := S) _ (fun x hx => ?_) _ fun _ _ => rfl]
  · simp only [coeff_endCharacter_eq_algebraMap]
    rw [← map_sum, ← map_sum, ← h]
  · by_contra hxS
    refine Finsupp.mem_support_iff.1 hx ?_
    have h₀ : V.obj.proj x = 0 := V.obj.linearMap_ext_of_finset hS fun y hy v hv =>
      V.obj.proj_of_mem_of_ne hv fun hyx => hxS (hyx ▸ hy)
    rw [coeff_endCharacter_eq_algebraMap, h₀, LinearMap.zero_comp, map_zero, map_zero]

/-- The formal character is additive. -/
theorem endCharacter_add (f g : V ⟶ V) :
    endCharacter K (f + g) = endCharacter K f + endCharacter K g := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [coeff_endCharacter_eq_algebraMap]
  rw [← map_add, ← map_add, ← LinearMap.comp_add]
  rfl

/-- The formal character has the symmetry of a trace. -/
theorem endCharacter_comp (f : V ⟶ W) (g : W ⟶ V) :
    endCharacter K (f ≫ g) = endCharacter K (g ≫ f) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_endCharacter, coeff_endCharacter]
  have h₁ : (f ≫ g).hom.1.restrict ((f ≫ g).hom.2.2 x) =
    g.hom.1.restrict (g.hom.2.2 x) ∘ₗ f.hom.1.restrict (f.hom.2.2 x) := rfl
  have h₂ : (g ≫ f).hom.1.restrict ((g ≫ f).hom.2.2 x) =
    f.hom.1.restrict (f.hom.2.2 x) ∘ₗ g.hom.1.restrict (g.hom.2.2 x) := rfl
  rw [h₁, h₂, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.trace_comp_comm']

/-- The formal character in a basis of weight vectors: the sum of the diagonal coefficients, each at
the weight of its basis vector. -/
theorem endCharacter_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k V.obj.V) (w : ι → Λ)
    (hb : ∀ j, b j ∈ V.obj.weight (w j)) (f : V ⟶ V) : endCharacter K f =
      ∑ j, AddMonoidAlgebra.single (w j) (algebraMap k K (b.repr (f.hom.1 (b j)) j)) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_endCharacter_eq_algebraMap, LinearMap.trace_eq_matrix_trace k b, Matrix.trace, map_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := f.hom.2.2 _ _ (hb j)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [V.obj.proj_of_mem (h ▸ hj)]
  · rw [V.obj.proj_of_mem_of_ne hj h, map_zero, Finsupp.zero_apply, map_zero]

/-- The formal character of the identity counts the weights of a basis of weight vectors. -/
theorem endCharacter_id {ι : Type*} [Fintype ι] (b : Module.Basis ι k V.obj.V) (w : ι → Λ)
    (hb : ∀ j, b j ∈ V.obj.weight (w j)) :
    endCharacter K (𝟙 V) = ∑ j, AddMonoidAlgebra.single (w j) 1 := by
  rw [endCharacter_eq_sum b w hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  change AddMonoidAlgebra.single (w j) (algebraMap k K (b.repr (b j) j)) = _
  rw [b.repr_self, Finsupp.single_eq_same, map_one]

/-- On the line of weight `x` the multiplication by `c` has the formal character `c e^x`. -/
theorem endCharacter_characterLine {x : Λ} (hx : ∀ i, G.coroot i x = 0) (c : k) :
    endCharacter K (c • 𝟙 (characterLine G k q hx)) =
      AddMonoidAlgebra.single x (algebraMap k K c) := by
  rw [endCharacter_eq_sum (Module.Basis.singleton Unit k) (fun _ => x) fun _ => by
    change _ ∈ singleDegree k k x x
    rw [singleDegree_self]
    exact Submodule.mem_top]
  rw [Fintype.sum_unique]
  have h : (Module.Basis.singleton Unit k).repr (c • Module.Basis.singleton Unit k ()) () = c := by
    simp
  exact congrArg (fun a => AddMonoidAlgebra.single x (algebraMap k K a)) h

end General

/-- The vector representation of `SL₂`, with its two weights `1` and `-1`. -/
noncomputable def vector : FreeLusztigRep ReductiveDatum.sl2 ℚ 1 :=
  ⟨LusztigRep.weyl ReductiveDatum.sl2 ℚ 1 1 1 rfl, inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ)),
    inferInstanceAs (Module.Free ℚ (Fin 2 → ℚ))⟩

/-- The formal character of the identity of the vector representation of `SL₂` is `e^1 + e^(-1)`. -/
theorem endCharacter_vector : endCharacter ℚ (𝟙 vector) =
    AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1 := by
  refine (endCharacter_id (Pi.basisFun ℚ (Fin 2)) ![1, -1] fun j => ?_).trans
    (Fin.sum_univ_two _)
  have h := ReductiveDatum.sl2.single_mem_weylDegree ℚ 1 1 j 1
  rw [← Pi.basisFun_apply] at h
  fin_cases j <;> exact h

/-- The determinant of `GL₂` has the formal character `e^(1, 1)`. -/
theorem endCharacter_det :
    endCharacter ℚ (𝟙 (characterLine ReductiveDatum.gl2 ℚ 1 (x := (1, 1)) (by decide))) =
      AddMonoidAlgebra.single (1, 1) 1 := by
  rw [← one_smul ℚ (𝟙 (characterLine ReductiveDatum.gl2 ℚ 1 (x := (1, 1)) (by decide))),
    endCharacter_characterLine, map_one]

end Published3.QuantumGroup.EndCharacterSanity
