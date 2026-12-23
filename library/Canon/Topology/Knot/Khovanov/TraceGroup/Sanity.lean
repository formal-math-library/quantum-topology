import Canon.Topology.Knot.Khovanov.TraceGroup
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace.Sanity
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Tests for the dimension of an object relative to a trace

The dimension `dim_τ X = τ(𝟙 X)`: invariance under isomorphism, the value `0` on zero objects,
additivity on direct sums and on formal direct sums, the dimension of a retract, and the values
for the trace of integer matrices (`n` for the object with `n` points) and for the trace on
finite-dimensional vector spaces (the dimension of the space).
-/

namespace PreadditiveTraceDimSanity

open CategoryTheory CategoryTheory.Preadditive PreadditiveTraceSanity

section General

variable {C : Type*} [Category C] [Preadditive C] {A : Type*} [AddCommGroup A]

/-- An object of `C`, as a formal direct sum with one summand, has the dimension `τ (𝟙 X)`. -/
theorem dim_obj (τ : Trace C A) (X : C) : τ.dim ((Mat_.embedding C).obj X) = τ.toFun X (𝟙 X) := by
  have h := Fintype.sum_unique fun i : PUnit =>
    τ.toFun (((Mat_.embedding C).obj X).X i) ((Mat_.embedding C).map (𝟙 X) i i)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg (τ.toFun X) ?_)
  exact Mat_.id_apply_self _ _

/-- The dimension of a formal direct sum is the sum of the values of the trace on the identities
of its summands: the extension of the trace sums over the diagonal. -/
theorem dim_eq_sum (τ : Trace C A) (M : Mat_ C) : τ.dim M = ∑ i, τ.toFun (M.X i) (𝟙 (M.X i)) := by
  change ∑ i, τ.toFun (M.X i) ((𝟙 M : M ⟶ M) i i) = _
  exact Finset.sum_congr rfl fun i _ => congrArg (τ.toFun (M.X i)) (Mat_.id_apply_self M i)

/-- The dimension of a formal direct sum is the sum of the dimensions of its summands. -/
theorem dim_eq_sum_dim (τ : Trace C A) (M : Mat_ C) :
    τ.dim M = ∑ i, τ.dim ((Mat_.embedding C).obj (M.X i)) := by
  rw [dim_eq_sum]
  exact Finset.sum_congr rfl fun i _ => (dim_obj τ (M.X i)).symm

/-- Isomorphic objects have the same dimension. -/
theorem dim_eq_of_iso (τ : Trace C A) {M N : Mat_ C} (e : M ≅ N) : τ.dim M = τ.dim N :=
  trace_id_eq_of_iso τ.mat e

/-- A zero object has dimension zero. -/
theorem dim_of_isZero (τ : Trace C A) {M : Mat_ C} (h : Limits.IsZero M) : τ.dim M = 0 := by
  have h0 : 𝟙 M = 0 := h.eq_of_src _ _
  rw [Trace.dim, h0, map_zero]

/-- The dimension of a direct sum in `Mat_ C` is the sum of the dimensions. -/
theorem dim_biprod (τ : Trace C A) (M N : Mat_ C) [Limits.HasBinaryBiproduct M N] :
    τ.dim (M ⊞ N) = τ.dim M + τ.dim N := by
  rw [Trace.dim, ← Limits.biprod.total, map_add,
    τ.mat.comp_comm Limits.biprod.fst Limits.biprod.inl,
    τ.mat.comp_comm Limits.biprod.snd Limits.biprod.inr, Limits.biprod.inl_fst,
    Limits.biprod.inr_snd]
  rfl

/-- A direct sum that exists in `C` has, as an object of `C`, the sum of the two dimensions. -/
theorem dim_biprod_obj [Limits.HasBinaryBiproducts C] (τ : Trace C A) (X Y : C) :
    τ.dim ((Mat_.embedding C).obj (X ⊞ Y)) =
      τ.dim ((Mat_.embedding C).obj X) + τ.dim ((Mat_.embedding C).obj Y) := by
  simp only [dim_obj]
  rw [← Limits.biprod.total, map_add, τ.comp_comm Limits.biprod.fst Limits.biprod.inl,
    τ.comp_comm Limits.biprod.snd Limits.biprod.inr, Limits.biprod.inl_fst, Limits.biprod.inr_snd]

/-- The trace of an idempotent that splits through `Y` is the dimension of `Y`. -/
theorem trace_retract_eq_dim (τ : Trace C A) {X Y : C} (s : Y ⟶ X) (r : X ⟶ Y) (h : s ≫ r = 𝟙 Y) :
    τ.toFun X (r ≫ s) = τ.dim ((Mat_.embedding C).obj Y) :=
  (trace_retract τ s r h).trans (dim_obj τ Y).symm

/-- The dimension for a trace followed by an additive map is the image of the dimension. -/
theorem dim_postcomp {B : Type*} [AddCommGroup B] (τ : Trace C A) (φ : A →+ B) (M : Mat_ C) :
    (postcomp τ φ).dim M = φ (τ.dim M) := by
  rw [dim_eq_sum, dim_eq_sum, map_sum]
  rfl

open scoped Classical in
/-- For the universal trace the dimension of an object is the class of its identity. -/
theorem dim_universalTrace (X : C) :
    (universalTrace C).dim ((Mat_.embedding C).obj X) =
      QuotientAddGroup.mk (DirectSum.of (fun X : C => X ⟶ X) X (𝟙 X)) :=
  dim_obj _ X

end General

section Values

/-- For the trace of integer matrices the object with `n` points has dimension `n`. -/
theorem dim_matTrace (n : ℕ) : (matTrace ℤ).dim ((Mat_.embedding (Mat ℤ)).obj (pt n)) = n :=
  (dim_obj _ _).trans (matTrace_id n)

/-- There is a trace on the integer matrices for which the object with `n` points has dimension
`n`, for every `n`. -/
theorem exists_trace_dim_eq :
    ∃ τ : Trace (Mat ℤ) ℤ, ∀ n : ℕ,
      τ.dim ((Mat_.embedding (Mat ℤ)).obj (FintypeCat.of (Fin n) : Mat ℤ)) = n :=
  ⟨matTrace ℤ, dim_matTrace⟩

/-- The formal direct sum of the objects with `2` and with `3` points has dimension `5`. -/
theorem dim_formal_sum : (matTrace ℤ).dim ⟨Fin 2, ![pt 2, pt 3]⟩ = 5 := by
  rw [dim_eq_sum]
  erw [Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) (matTrace_id 2) (matTrace_id 3)).trans (by norm_num)

/-- There is a trace on the integer matrices for which the formal direct sum of the objects with
`2` and with `3` points has dimension `5`. -/
theorem exists_trace_dim_formal_sum :
    ∃ τ : Trace (Mat ℤ) ℤ,
      τ.dim ⟨Fin 2, ![(FintypeCat.of (Fin 2) : Mat ℤ), (FintypeCat.of (Fin 3) : Mat ℤ)]⟩ = 5 :=
  ⟨matTrace ℤ, dim_formal_sum⟩

/-- For the trace on finite-dimensional vector spaces the dimension of a space is its dimension
as a vector space, read in the field. -/
theorem dim_fgTrace (F : Type) [Field F] (V : FGModuleCat F) :
    (fgTrace F).dim ((Mat_.embedding (FGModuleCat F)).obj V) = (Module.finrank F V : F) :=
  (dim_obj _ _).trans (fgTrace_id F V)

/-- Invariance of dimension for integer matrices: the objects with two points and with one point
are not isomorphic, since their dimensions for the matrix trace differ. -/
theorem isEmpty_iso_pt : IsEmpty (pt 2 ≅ pt 1) := by
  refine ⟨fun e => ?_⟩
  have h := dim_eq_of_iso (matTrace ℤ) ((Mat_.embedding (Mat ℤ)).mapIso e)
  rw [dim_matTrace, dim_matTrace] at h
  norm_num at h

end Values

end PreadditiveTraceDimSanity
