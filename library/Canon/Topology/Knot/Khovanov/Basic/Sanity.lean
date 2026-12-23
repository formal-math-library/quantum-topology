import Canon.Topology.Knot.Khovanov.Basic
import Canon.Topology.Knot.Khovanov.Basic.Widening.FurtherChecks
import Canon.Topology.Knot.Khovanov.Diagram.Sanity
import Canon.Lemmas.Khovanov.KinkFarCircle
import Canon.Lemmas.Khovanov.OneCrossingCube
import Canon.Lemmas.Khovanov.PlaneCrossing
import Canon.Lemmas.Khovanov.PointCube
import Canon.Lemmas.Khovanov.RaisedCircle
import Canon.Lemmas.Khovanov.RaisedCircleCube
import Canon.Lemmas.Khovanov.SaddleDegree
import Canon.Lemmas.Khovanov.SignAssignments
import Canon.Lemmas.Khovanov.SplitSection
import Canon.Lemmas.Knot.KinkPlaneDiagram
import Canon.Models.CableModels.TorusKnot
import Canon.Models.KinkedUnknotCubes
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for Khovanov's Frobenius algebra and the cube complex

The comultiplication `Δ` of the algebra `A = R[X]/(X²)`, with `X` the generator `DualNumber.eps`:
its values on the basis `1`, `X`, the counit laws, coassociativity, cocommutativity, the
Frobenius relation with the multiplication, the composite of splitting and merging, the
duality between `Δ(1)` and the Frobenius form, and the split `Δ₁₃` on an edge of the cube of the
trefoil, where the first of two circles splits into the first and a third one.

The internal grading `p` of `V = A`, with `v₊ = 1` in degree `1` and `v₋ = X` in degree `-1`,
and of the tensor powers of `V`: the degrees of the basis states, the decomposition into
degrees, the dimensions of the degrees of `V ⊗ V`, and the maps of the merge and split saddles,
which lower the degree by one.

The differential: signs that anticommute on the squares make a complex of a commuting cube and
any two such choices give isomorphic complexes; on the curl it is the split, of quantum degree
zero.  The relation "meets off the disc" gives back the source's edge maps: on the two curls it
leaves one saddle map, and next to a spare circle it rejects a merge with the wrong circle.
-/

namespace Khovanov.Sanity

open scoped TensorProduct

section Comul

variable (R : Type*) [CommRing R]

/-- The comultiplication on the unit: `Δ(1) = 1 ⊗ X + X ⊗ 1`. -/
theorem comul_one :
    comul R 1 = (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] (1 : DualNumber R) := by
  simp [comul]

/-- The comultiplication on the generator: `Δ(X) = X ⊗ X`. -/
theorem comul_eps :
    comul R DualNumber.eps = DualNumber.eps ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp [comul]

/-- The comultiplication on a general element `a + bX`. -/
theorem comul_apply (a : DualNumber R) :
    comul R a = a.fst • ((1 : DualNumber R) ⊗ₜ[R] DualNumber.eps +
      DualNumber.eps ⊗ₜ[R] (1 : DualNumber R)) +
      a.snd • (DualNumber.eps ⊗ₜ[R] (DualNumber.eps : DualNumber R)) := by
  simp [comul]

/-- Left counit law: applying the counit to the first factor of `Δ(a)` gives `a` back. -/
theorem counit_rTensor_comul (a : DualNumber R) :
    TensorProduct.lid R (DualNumber R) ((counit R).rTensor (DualNumber R) (comul R a)) = a := by
  rw [comul_apply]
  ext <;> simp [counit]

/-- Right counit law: applying the counit to the second factor of `Δ(a)` gives `a` back. -/
theorem counit_lTensor_comul (a : DualNumber R) :
    TensorProduct.rid R (DualNumber R) ((counit R).lTensor (DualNumber R) (comul R a)) = a := by
  rw [comul_apply]
  ext <;> simp [counit]

/-- Coassociativity: splitting the first or the second of the two circles again gives the same
map to three circles. -/
theorem comul_coassoc (a : DualNumber R) :
    TensorProduct.assoc R (DualNumber R) (DualNumber R) (DualNumber R)
        ((comul R).rTensor (DualNumber R) (comul R a)) =
      (comul R).lTensor (DualNumber R) (comul R a) := by
  rw [comul_apply]
  simp [comul_one, comul_eps, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- The comultiplication is cocommutative. -/
theorem comm_comul (a : DualNumber R) :
    TensorProduct.comm R (DualNumber R) (DualNumber R) (comul R a) = comul R a := by
  rw [comul_apply]
  simp [add_comm]

/-- The Frobenius relation: the comultiplication is linear over the algebra acting on the first
factor, `Δ(ab) = (a ⊗ 1) Δ(b)`. -/
theorem comul_mul (a b : DualNumber R) :
    comul R (a * b) = (a ⊗ₜ[R] (1 : DualNumber R)) * comul R b := by
  have ha : a = a.fst • (1 : DualNumber R) + a.snd • DualNumber.eps := by ext <;> simp
  have haε : a * DualNumber.eps = a.fst • DualNumber.eps := by ext <;> simp
  have h1 : a ⊗ₜ[R] (DualNumber.eps : DualNumber R) =
      a.fst • ((1 : DualNumber R) ⊗ₜ[R] (DualNumber.eps : DualNumber R)) +
        a.snd • (DualNumber.eps ⊗ₜ[R] (DualNumber.eps : DualNumber R)) := by
    conv_lhs => rw [ha]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  rw [comul_apply, comul_apply]
  rw [← LinearMap.mulLeft_apply (R := R) (a ⊗ₜ[R] (1 : DualNumber R)), map_add, map_smul, map_smul, map_add,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, haε, h1]
  simp only [← TensorProduct.smul_tmul', TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
  module

/-- Merging after splitting, the map of the torus with two discs removed, is multiplication by
`2X`: it sends `1` to `2X` and `X` to `0`. -/
theorem mul'_comul (a : DualNumber R) :
    LinearMap.mul' R (DualNumber R) (comul R a) = (2 * DualNumber.eps) * a := by
  rw [comul_apply]
  ext <;> simp [two_mul]

/-- The comultiplication is injective, since the counit undoes it. -/
theorem comul_injective : Function.Injective (comul R) :=
  Function.LeftInverse.injective (g := fun t =>
    TensorProduct.lid R (DualNumber R) ((counit R).rTensor (DualNumber R) t)) (counit_rTensor_comul R)

/-- `Δ(1)` is the copairing dual to the Frobenius form `(a, b) ↦ ε(ab)`: contracting `Δ(1)` against
`a ⊗ b` with the counit on both factors returns `ε(ab)`. -/
theorem counit_counit_mul_comul_one (a b : DualNumber R) :
    TensorProduct.lid R R (TensorProduct.map (counit R) (counit R)
      (LinearMap.mulLeft R (a ⊗ₜ[R] b) (comul R 1))) = counit R (a * b) := by
  rw [comul_one, map_add, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp [counit, mul_comm]
  ring

/-- The unit is not group-like: over the integers `Δ(1)` differs from `1 ⊗ 1`. -/
theorem comul_one_ne : comul ℤ 1 ≠ (1 : DualNumber ℤ) ⊗ₜ[ℤ] (1 : DualNumber ℤ) := by
  intro h
  have h1 := congrArg (fun t => (LinearMap.mul' ℤ (DualNumber ℤ) t).fst) h
  simp [comul_one] at h1

/-- Over the integers `Δ(X)` is not zero. -/
theorem comul_eps_ne_zero : comul ℤ DualNumber.eps ≠ 0 := by
  intro h
  have h1 := congrArg (fun t => TensorProduct.lid ℤ ℤ
    (TensorProduct.map (counit ℤ) (counit ℤ) t)) h
  simp [comul_eps, counit] at h1

/-- The split `Δ₁₃` on the edge `0*1` of the cube of the right-handed trefoil, where the first of
two circles splits into the first and a third one and the second circle `w` is left alone:
`1 ⊗ w ↦ 1 ⊗ w ⊗ X + X ⊗ w ⊗ 1` and `X ⊗ w ↦ X ⊗ w ⊗ X`. -/
theorem comulAlong_trefoil_edge (w : DualNumber R) :
    comulAlong R ![0, 1, 0] ![0, 1] (⨂ₜ[R] i, (![1, w] : Fin 2 → DualNumber R) i) =
        (⨂ₜ[R] k, (![1, w, DualNumber.eps] : Fin 3 → DualNumber R) k) +
          (⨂ₜ[R] k, (![DualNumber.eps, w, 1] : Fin 3 → DualNumber R) k) ∧
      comulAlong R ![0, 1, 0] ![0, 1]
          (⨂ₜ[R] i, (![DualNumber.eps, w] : Fin 2 → DualNumber R) i) =
        (⨂ₜ[R] k, (![DualNumber.eps, w, DualNumber.eps] : Fin 3 → DualNumber R) k) := by
  have hfilter : (Finset.univ.filter fun k : Fin 3 =>
      (![0, 1] : Fin 2 → Fin 3) ((![0, 1, 0] : Fin 3 → Fin 2) k) ≠ k) = {2} := by decide
  have key : ∀ a : DualNumber R,
      comulAlong R ![0, 1, 0] ![0, 1] (⨂ₜ[R] i, (![a, w] : Fin 2 → DualNumber R) i) =
        (⨂ₜ[R] k, (![a, w, DualNumber.eps] : Fin 3 → DualNumber R) k) +
          ⨂ₜ[R] k, (![DualNumber.eps * a, w, 1] : Fin 3 → DualNumber R) k := by
    intro a
    rw [comulAlong, LinearMap.comp_apply, hfilter, Finset.sum_singleton,
      Khovanov.mulAlong_tprod_w, Khovanov.comul_one, map_add, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply]
    rw [PiTensorProduct.mul_tprod_tprod, PiTensorProduct.mul_tprod_tprod, map_add,
      LinearMap.add_apply, PiTensorProduct.mul_tprod_tprod, PiTensorProduct.mul_tprod_tprod]
    congr 1 <;>
    · congr 1
      funext k
      fin_cases k <;>
        simp [Finset.prod_filter, Fin.prod_univ_two, MonoidHom.mulSingle_apply]
  refine ⟨by simpa using key 1, ?_⟩
  have h0 : (⨂ₜ[R] k, (![0, w, 1] : Fin 3 → DualNumber R) k) = 0 :=
    (PiTensorProduct.tprod R).map_coord_zero (0 : Fin 3) rfl
  rw [key, DualNumber.eps_mul_eps, h0, add_zero]

end Comul

section Grading

variable (R : Type*) [CommRing R]

/-- `v₊ = 1` is homogeneous of degree `p(v₊) = 1`. -/
theorem one_mem_grading_one : (1 : DualNumber R) ∈ grading R 1 :=
  Khovanov.one_mem_grading_one R

/-- `v₋ = X` is homogeneous of degree `p(v₋) = -1`. -/
theorem eps_mem_grading_neg_one : (DualNumber.eps : DualNumber R) ∈ grading R (-1) :=
  Khovanov.eps_mem_grading_neg_one R

/-- The elements of degree `1` are the multiples of `v₊`: those `a + bX` with `b = 0`. -/
theorem mem_grading_one_iff (a : DualNumber R) : a ∈ grading R 1 ↔ a.snd = 0 := by
  rw [Khovanov.grading_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    exact ⟨a.fst, by ext <;> simp [h]⟩

/-- The elements of degree `-1` are the multiples of `v₋`: those `a + bX` with `a = 0`. -/
theorem mem_grading_neg_one_iff (a : DualNumber R) : a ∈ grading R (-1) ↔ a.fst = 0 := by
  rw [Khovanov.grading_neg_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    exact ⟨a.snd, by ext <;> simp [h]⟩

/-- There is nothing in the degrees other than `1` and `-1`. -/
theorem grading_eq_bot {j : ℤ} (h₁ : j ≠ 1) (h₂ : j ≠ -1) : grading R j = ⊥ :=
  Khovanov.grading_eq_bot R h₁ h₂

/-- `V` is the direct sum of its two degrees. -/
theorem grading_isInternal : DirectSum.IsInternal (grading R) :=
  Khovanov.grading_isInternal R

/-- Over the integers `v₋` is not of degree `1`. -/
theorem eps_notMem_grading_one : (DualNumber.eps : DualNumber ℤ) ∉ grading ℤ 1 := by
  rw [mem_grading_one_iff]
  simp

/-- Over the integers `v₊` is not of degree `-1`. -/
theorem one_notMem_grading_neg_one : (1 : DualNumber ℤ) ∉ grading ℤ (-1) := by
  rw [mem_grading_neg_one_iff]
  simp

/-- The multiplication of `V` lowers the degree by one: the product of elements of degrees `a`
and `b` has degree `a + b - 1`. -/
theorem mul_mem_grading {x y : DualNumber R} {a b : ℤ} (hx : x ∈ grading R a)
    (hy : y ∈ grading R b) : x * y ∈ grading R (a + b - 1) :=
  Khovanov.mul_mem_grading R hx hy

/-- A pure tensor of homogeneous elements is homogeneous, of degree the sum of the degrees of
its factors. -/
theorem tprod_mem_tensorGrading {ι : Type*} [Fintype ι] (w : ι → DualNumber R) (d : ι → ℤ)
    (hw : ∀ i, w i ∈ grading R (d i)) : (⨂ₜ[R] i, w i) ∈ tensorGrading R ι (∑ i, d i) :=
  Submodule.subset_span ⟨w, d, hw, rfl, rfl⟩

/-- The state with `v₋` on each of `k` circles has degree `-k`. -/
theorem tprod_eps_mem_tensorGrading (k : ℕ) :
    (⨂ₜ[R] _ : Fin k, (DualNumber.eps : DualNumber R)) ∈ tensorGrading R (Fin k) (-(k : ℤ)) := by
  have h := tprod_mem_tensorGrading R (fun _ : Fin k => (DualNumber.eps : DualNumber R))
    (fun _ => -1) fun _ => eps_mem_grading_neg_one R
  simpa using h

/-- The state with `v₊` on each of `k` circles has degree `k`. -/
theorem tprod_one_mem_tensorGrading (k : ℕ) :
    (⨂ₜ[R] _ : Fin k, (1 : DualNumber R)) ∈ tensorGrading R (Fin k) k := by
  have h := tprod_mem_tensorGrading R (fun _ : Fin k => (1 : DualNumber R))
    (fun _ => 1) fun _ => one_mem_grading_one R
  simpa using h

/-- `V^{⊗n}` is the direct sum of its degrees. -/
theorem tensorGrading_isInternal (ι : Type*) [Fintype ι] :
    DirectSum.IsInternal (tensorGrading R ι) :=
  Khovanov.tensorGrading_isInternal R ι

/-- On `n` factors there is nothing in a degree of absolute value greater than `n`. -/
theorem tensorGrading_eq_bot_of_card_lt (ι : Type*) [Fintype ι] {j : ℤ}
    (h : (Fintype.card ι : ℤ) < |j|) : tensorGrading R ι j = ⊥ := by
  rw [tensorGrading_eq_span_basis]
  have hS : {p : ι → Fin 2 | ∑ i, signOfIndex (p i) = j} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    have h1 : |∑ i, signOfIndex (p i)| ≤ ∑ i : ι, (1 : ℤ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        unfold signOfIndex
        split_ifs <;> simp)
    simp at h1
    omega
  rw [hS, Set.image_empty, Submodule.span_empty]

/-- Over the integers `v₋ ⊗ v₋`, of degree `-2`, is not of degree `2`. -/
theorem tprod_eps_notMem_tensorGrading_two :
    (⨂ₜ[ℤ] _ : Fin 2, (DualNumber.eps : DualNumber ℤ)) ∉ tensorGrading ℤ (Fin 2) 2 := by
  intro h
  have hd : Disjoint (tensorGrading ℤ (Fin 2) (-2)) (tensorGrading ℤ (Fin 2) 2) :=
    (tensorGrading_isInternal ℤ (Fin 2)).submodule_iSupIndep.pairwiseDisjoint (by decide)
  have h0 : (⨂ₜ[ℤ] _ : Fin 2, (DualNumber.eps : DualNumber ℤ)) = 0 :=
    Submodule.disjoint_def.1 hd _ (by simpa using tprod_eps_mem_tensorGrading ℤ 2) h
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
    fun _ => (TrivSqZeroExt.sndHom ℤ ℤ))) h0
  simp at h1

/-- The map of a merge saddle (along `f : ι → κ`, with one circle less) lowers the degree by
one: `p(S_e(v)) = p(v) - 1`. -/
theorem map_mulAlong_tensorGrading_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (hcard : Fintype.card ι = Fintype.card κ + 1) (j : ℤ) :
    (tensorGrading R ι j).map (mulAlong R f) ≤ tensorGrading R κ (j - 1) :=
  Khovanov.map_mulAlong_tensorGrading_le_sub_one R f hcard j

/-- The map of a split saddle (along `f : κ → ι` with a section `σ`, with one circle more)
lowers the degree by one: `p(S_e(v)) = p(v) - 1`. -/
theorem map_comulAlong_tensorGrading_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (σ : ι → κ) (hcard : Fintype.card κ = Fintype.card ι + 1) (j : ℤ) :
    (tensorGrading R ι j).map (comulAlong R f σ) ≤ tensorGrading R κ (j - 1) :=
  Khovanov.map_comulAlong_tensorGrading_le R f σ hcard j

/-- Over a field `V ⊗ V` has dimensions `1`, `2`, `1` in the degrees `2`, `0`, `-2`: the graded
dimension `(q + q⁻¹)²`. -/
theorem finrank_tensorGrading_two_values (K : Type*) [Field K] :
    Module.finrank K (tensorGrading K (Fin 2) 2) = 1 ∧
      Module.finrank K (tensorGrading K (Fin 2) 0) = 2 ∧
      Module.finrank K (tensorGrading K (Fin 2) (-2)) = 1 := by
  have h : ∀ j : ℤ, Module.finrank K (tensorGrading K (Fin 2) j) =
      Fintype.card {p : Fin 2 → Fin 2 // ∑ i, signOfIndex (p i) = j} := fun j => by
    rw [tensorGrading_eq_span_basis, Set.image_eq_range]
    exact finrank_span_eq_card
      ((Basis.piTensorProduct fun _ : Fin 2 => dualNumberBasis K).linearIndependent.comp _
        Subtype.val_injective)
  simp only [h]
  decide

end Grading

end Khovanov.Sanity

/-!
## Saddle maps, vertices, and resolved crossings
-/

namespace Khovanov.Sanity

open scoped TensorProduct

section Saddle

variable (R : Type*) [CommRing R]

/-- The merge of two circles into one, and the split of one into two, are saddle maps. -/
theorem isSaddleMap_merge_split :
    IsSaddleMap R (mulAlong R (fun _ : Bool => ())) ∧
      IsSaddleMap R (comulAlong R (fun _ : Bool => ()) fun _ => false) :=
  ⟨Or.inl ⟨_, fun _ => ⟨true, rfl⟩, by simp, rfl⟩,
    Or.inr ⟨_, _, fun _ => rfl, by simp, rfl⟩⟩

/-- No map between powers with equally many factors is a saddle map. -/
theorem not_isSaddleMap_of_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : ι, DualNumber R) : ¬ IsSaddleMap R g := by
  rintro (⟨f, -, h, -⟩ | ⟨f, σ, -, h, -⟩) <;> omega

/-- A saddle map that follows a relation is a saddle map, and no saddle map follows the empty
relation. -/
theorem isSaddleMapAlong_examples :
    IsSaddleMapAlong R (fun (_ : Bool) (_ : Unit) => True) (mulAlong R fun _ : Bool => ()) ∧
      ¬ IsSaddleMapAlong R (fun (_ : Bool) (_ : Unit) => False) (mulAlong R fun _ : Bool => ()) := by
  refine ⟨Or.inl ⟨_, fun _ => trivial, fun _ => ⟨true, rfl⟩, by simp, rfl⟩, ?_⟩
  rintro (⟨f, h, -⟩ | ⟨f, σ, h, -⟩)
  · exact h true
  · exact h ()

/-- Following a relation is stronger than being a saddle map. -/
theorem IsSaddleMapAlong.isSaddleMap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {r : ι → κ → Prop} {g : (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : κ, DualNumber R}
    (h : IsSaddleMapAlong R r g) : IsSaddleMap R g := by
  rcases h with ⟨f, -, h⟩ | ⟨f, σ, -, h⟩
  · exact Or.inl ⟨f, h⟩
  · exact Or.inr ⟨f, σ, h⟩

/-- The square on two crossings has one, two and one vertices in the degrees `0`, `1`, `2`, and
the offset lowers the degree. -/
theorem card_vertex_square :
    Fintype.card (Vertex (Fin 2) 0 0) = 1 ∧ Fintype.card (Vertex (Fin 2) 0 1) = 2 ∧
      Fintype.card (Vertex (Fin 2) 0 2) = 1 ∧ Fintype.card (Vertex (Fin 2) 1 (-1)) = 1 := by
  decide

/-- On two crossings one of which is negative the degrees run from `-1` to `1`, with one, two
and one vertices. -/
theorem natCard_vertex_offset_one :
    Nat.card (Vertex (Fin 2) 1 (-1)) = 1 ∧ Nat.card (Vertex (Fin 2) 1 0) = 2 ∧
      Nat.card (Vertex (Fin 2) 1 1) = 1 := by
  simp only [Nat.card_eq_fintype_card]
  decide

end Saddle

section Resolved

variable (D : PlaneDiagram)

/-- A crossing is resolved by `1` at `J` exactly when `J` is `true` there. -/
theorem mem_oneResolved (J : D.crossingFinset → Bool) (x : D.crossingFinset) :
    x.1 ∈ D.oneResolved J ↔ J x = true := by
  simp [PlaneDiagram.oneResolved]

/-- At the two extreme vertices no crossing, and every crossing, is resolved by `1`. -/
theorem oneResolved_extreme :
    D.oneResolved (fun _ => false) = ∅ ∧ D.oneResolved (fun _ => true) = D.crossingFinset := by
  refine ⟨by simp [PlaneDiagram.oneResolved], ?_⟩
  ext p
  simp [PlaneDiagram.oneResolved]

/-- The sign `-1` marks exactly the negative crossings, and the only other value is `1`. -/
theorem crossingUnit_eq_neg_one_iff (x : D.crossingFinset) :
    (D.crossingUnit x = -1 ↔ D.HasSign x.1 (-1)) ∧
      (¬ D.HasSign x.1 (-1) → D.crossingUnit x = 1) := by
  unfold PlaneDiagram.crossingUnit
  split_ifs with h <;> simp [h]

open PlaneDiagram.CableModelsLift in
/-- Every crossing of the right-handed trefoil has the unit `1`. -/
theorem crossingUnit_posTrefoil (x : posTrefoil.crossingFinset) : posTrefoil.crossingUnit x = 1 := by
  refine (crossingUnit_eq_neg_one_iff _ x).2 fun h => ?_
  have h0 := posTrefoil_numNeg
  simp only [PlaneDiagram.numNeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 x.2 h

end Resolved

section Kink

open Real PlaneDiagram

/-- The crossing of the kink of height factor `1` is negative. -/
theorem hasSign_kink : (kink 1 one_ne_zero).HasSign ((0 : ℝ), (0 : ℝ)) (-1) := by
  obtain ⟨h0, h1⟩ := kinkMap_zero_half 1
  refine ⟨(0 : Fin 1), 0, (0 : Fin 1), 1 / 2,
    ⟨congrArg Prod.fst h0, congrArg Prod.fst h1, ?_⟩, ?_⟩
  · show (kinkMap 1 (1 / 2)).2 < (kinkMap 1 0).2
    rw [h0, h1]; norm_num
  · show SignType.sign ((deriv (fun t => (kinkMap 1 t).1) 0).1 *
      (deriv (fun t => (kinkMap 1 t).1) (1 / 2)).2 - (deriv (fun t => (kinkMap 1 t).1) 0).2 *
      (deriv (fun t => (kinkMap 1 t).1) (1 / 2)).1) = -1
    have hh : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [deriv_kinkMap_fst, deriv_kinkMap_fst, hh]
    apply sign_neg
    simp only [mul_zero, sin_zero, cos_zero, sin_pi, cos_pi]
    nlinarith [pi_pos]

/-- The crossing of that kink has the unit `-1`. -/
theorem crossingUnit_kink :
    ∀ x : (kink 1 one_ne_zero).crossingFinset, (kink 1 one_ne_zero).crossingUnit x = -1 := fun x => by
  have hx : x.1 = ((0 : ℝ), (0 : ℝ)) := by
    have h : x.1 ∈ (kink 1 one_ne_zero).crossings := (Set.Finite.mem_toFinset _).1 x.2
    rw [kink_crossings] at h
    exact h
  rw [crossingUnit, if_pos (hx ▸ hasSign_kink)]

/-- No signed cube has the zero map on an edge: with no circles, no edge is a merge or a split. -/
theorem not_cubeComplex_zero_edge :
    ∀ [Fintype (ConnectedComponents (∅ : Set (ℝ × ℝ)))],
      IsEmpty (CubeComplex ℤ (fun _ : Unit → Bool => (∅ : Set (ℝ × ℝ))) fun _ _ _ => 0) :=
  fun {inst} => ⟨fun C => by
    have : IsEmpty (ConnectedComponents (∅ : Set (ℝ × ℝ))) :=
      ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact x.2⟩
    rcases C.isSaddleMap (fun _ => false) () rfl with ⟨_, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;>
      simp [Fintype.card_eq_zero] at hc⟩

end Kink

end Khovanov.Sanity

/-!
## The differential, the complex and the cubes of a diagram
-/

namespace Khovanov.Sanity

open Set
open scoped TensorProduct DirectSum

section Complex

universe u

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)}

omit [DecidableEq X] in
/-- Below the number of negative crossings the chain group is zero. -/
theorem chainGroup_subsingleton {o i : ℤ} (h : i + o < 0) :
    Subsingleton (ChainGroup R res o i) := by
  have : IsEmpty (Vertex X o i) := ⟨fun J => by
    have := J.2; have := Int.natCast_nonneg ((Finset.univ.filter fun x => J.1 x = true).card)
    omega⟩
  exact ⟨fun a b => DFinsupp.ext fun J => isEmptyElim J⟩

variable {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}

/-- The differential vanishes on the top vertex, where every coordinate is `1`. -/
theorem differential_lof_top (s : (X → Bool) → X → ℤˣ) {o i : ℤ} (J : Vertex X o i)
    (hJ : ∀ x, J.1 x = true) (v : CubeModule R res J.1) :
    differential R edge s o i (DirectSum.lof R _ (fun J => CubeModule R res J.1) J v) = 0 := by
  rw [differential, DirectSum.toModule_lof]
  simp [hJ]

/-- Out of a vertex with one coordinate at `0`, the differential is the signed edge map. -/
theorem differential_lof_single (s : (X → Bool) → X → ℤˣ) {o i : ℤ} (J : Vertex X o i) {x : X}
    (hx : J.1 x = false) (hJ : ∀ y, y ≠ x → J.1 y = true) (v : CubeModule R res J.1) :
    differential R edge s o i (DirectSum.lof R _ (fun J => CubeModule R res J.1) J v) =
      (s J.1 x : ℤ) • DirectSum.lof R _ (fun J' : Vertex X o (i + 1) => CubeModule R res J'.1)
        ⟨Function.update J.1 x true, Vertex.update_mem J hx⟩ (edge J.1 x hx v) := by
  rw [differential, DirectSum.toModule_lof, Finset.sum_eq_single x]
  · rw [dif_pos hx]; rfl
  · intro y _ hy; rw [dif_neg (by simp [hJ y hy])]
  · simp

variable [∀ J, Fintype (ConnectedComponents (res J))]

/-- The groups of the oriented complex are lowered by the number of negative crossings, and its
differential is the signed one. -/
theorem orientedComplex_negative (C : CubeComplex R res edge) (i : ℤ) :
    (C.orientedComplex fun _ => -1).X i = ModuleCat.of R (ChainGroup R res (Fintype.card X) i) ∧
      ∀ cs, (C.orientedComplex cs).d i (i + 1) = ModuleCat.ofHom (differential R edge C.sign
        ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i) := by
  refine ⟨congrArg (fun n : ℕ => ModuleCat.of R (ChainGroup R res (n : ℤ) i))
    (show (Finset.univ.filter fun _ : X => (-1 : ℤˣ) = -1).card = Fintype.card X by simp),
    fun cs => ?_⟩
  simp only [CubeComplex.orientedComplex]
  rw [CochainComplex.of_d]

omit [DecidableEq X] in
/-- With no circles at any vertex, only the quantum degree `i + n₊ - n₋` is nonzero. -/
theorem qGrading_eq_bot_of_isEmpty [∀ J, IsEmpty (ConnectedComponents (res J))] (cs : X → ℤˣ)
    (i j : ℤ) (h : j ≠ i + (Finset.univ.filter fun x => cs x = 1).card -
      (Finset.univ.filter fun x => cs x = -1).card) : qGrading R res cs i j = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun J => ?_)
  rw [tensorGrading_eq_bot_of_card_lt, Submodule.map_bot]
  rw [Fintype.card_eq_zero]
  simp only [Nat.cast_zero]
  exact abs_pos.2 fun e => h (by linarith)

end Complex

/-- A component meets itself off a disc that does not cover it. -/
theorem componentsMeetOff_self {K C : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ C) (hK : p ∉ interior K) :
    ComponentsMeetOff K (ConnectedComponents.mk (⟨p, hp⟩ : C))
      (ConnectedComponents.mk (⟨p, hp⟩ : C)) :=
  ⟨p, hp, hp, hK, rfl, rfl⟩

/-- No component of a set inside the disc meets another off the disc. -/
theorem not_componentsMeetOff_of_subset {K C C' : Set (ℝ × ℝ)} (h : C ⊆ interior K)
    (c : ConnectedComponents C) (c' : ConnectedComponents C') : ¬ ComponentsMeetOff K c c' :=
  fun ⟨_, hp, _, hK, _⟩ => hK (h hp)

/-- The two ends of an edge of a cube of smoothings have the same points outside the disc. -/
theorem resolutionCube_mem_iff {D : PlaneDiagram} (Q : D.ResolutionCube)
    (J : D.crossingFinset → Bool) (x : D.crossingFinset) {p : ℝ × ℝ}
    (hp : p ∉ interior (Q.disc x.1)) : p ∈ Q.res (Function.update J x true) ↔ p ∈ Q.res J := by
  have h := Set.ext_iff.1 (Q.eq_off J x true) p
  simp only [Set.mem_sdiff, hp, not_false_eq_true, and_true] at h
  exact h

open PlaneDiagram in
/-- The circle with no crossing has a cube of smoothings, with one circle at its one vertex. -/
theorem exists_resolutionCube_raisedCircle : ∃ Q : raisedCircle.ResolutionCube,
    ∀ J, Q.res J = raisedCircle.image ∧ Subsingleton (ConnectedComponents (Q.res J)) :=
  Khovanov.exists_resolutionCube_raisedCircle

open PlaneDiagram in
/-- The circle with no crossing has a Khovanov cube over every ring. -/
theorem nonempty_khovanovCube_raisedCircle (R : Type) [CommRing R] :
    Nonempty (raisedCircle.KhovanovCube R) :=
  Khovanov.nonempty_khovanovCube_raisedCircle R

end Khovanov.Sanity

/-!
## Birth, the choice in a split, and further non-examples
-/

namespace Khovanov.Sanity

open scoped TensorProduct

section SplitMerge

variable (R : Type*) [CommRing R]

/-- Birth: along the inclusion of the old circles the map is `x ↦ x ⊗ ι(1)`, with `ι(1) = 1` on
the new circle. -/
theorem mulAlong_birth (n : ℕ) (w : Fin n → DualNumber R) :
    mulAlong R (Fin.castSucc : Fin n → Fin (n + 1)) (⨂ₜ[R] i, w i) =
      ⨂ₜ[R] k, (Fin.snoc w 1 : Fin (n + 1) → DualNumber R) k := by
  rw [Khovanov.mulAlong_tprod_w]
  congr 1
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [Fin.castSucc_ne_last]
  · simp [Finset.prod_filter, Fin.castSucc_inj]

/-- Merge: on two circles becoming one the map is the multiplication `m`. -/
theorem mulAlong_merge (a b : DualNumber R) :
    mulAlong R (fun _ : Fin 2 => (0 : Fin 1)) (⨂ₜ[R] i, (![a, b] : Fin 2 → DualNumber R) i) =
      ⨂ₜ[R] _k : Fin 1, a * b := by
  rw [Khovanov.mulAlong_tprod_w]
  congr 1
  funext k
  simp [Fin.prod_univ_two, Subsingleton.elim k 0]

/-- The element that a split puts in, for a single split `{a, b}`. -/
theorem comulAlong_eq_mul_of_split {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : κ → ι} {σ : ι → κ} (hσ : Function.LeftInverse f σ)
    (hc : Fintype.card κ = Fintype.card ι + 1) :
    ∃ b : κ, b ∉ Set.range σ ∧ (∀ k, k ≠ b → k ∈ Set.range σ) ∧ ∀ t, comulAlong R f σ t =
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) (σ (f b))
          DualNumber.eps +
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) b DualNumber.eps) *
        mulAlong R σ t := by
  classical
  have hiff : ∀ k, σ (f k) ≠ k ↔ k ∉ Set.range σ := fun k =>
    ⟨fun h ⟨i, hi⟩ => h (by rw [← hi, hσ i]), fun h e => h ⟨f k, e⟩⟩
  have hcard : (Finset.univ.filter fun k => σ (f k) ≠ k).card = 1 := by
    have h : (Finset.univ.filter fun k => σ (f k) ≠ k) = (Finset.univ.image σ)ᶜ := by
      ext k; simp [hiff]
    rw [h, Finset.card_compl, Finset.card_image_of_injective _ hσ.injective, Finset.card_univ]
    omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
  have hb' : ∀ k, k ∉ Set.range σ ↔ k = b := fun k => by
    rw [← hiff]; simpa using Finset.ext_iff.1 hb k
  refine ⟨b, (hb' b).2 rfl, fun k hk => by_contra fun h => hk ((hb' k).1 h), fun t => ?_⟩
  rw [comulAlong, LinearMap.comp_apply, hb, Finset.sum_singleton, Khovanov.comul_one, map_add,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply]
  simp only [← PiTensorProduct.mul_def]
  rw [map_one, map_one, one_mul, mul_one, add_comm]

/-- **The choice in a split is harmless**: for one circle becoming two, the two successors that
`σ` may pick give the same map. -/
theorem comulAlong_eq_of_leftInverse {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : κ → ι} {σ σ' : ι → κ} (hσ : Function.LeftInverse f σ) (hσ' : Function.LeftInverse f σ')
    (hc : Fintype.card κ = Fintype.card ι + 1) : comulAlong R f σ = comulAlong R f σ' :=
  Khovanov.comulAlong_eq_of_leftInverse f hσ hσ' hc

/-- One circle splitting into two: `1 ↦ X ⊗ 1 + 1 ⊗ X` and `X ↦ X ⊗ X`. -/
theorem comulAlong_split_values :
    comulAlong R (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0) (⨂ₜ[R] _i : Fin 1, (1 : DualNumber R)) =
        (⨂ₜ[R] k, (![DualNumber.eps, 1] : Fin 2 → DualNumber R) k) +
          (⨂ₜ[R] k, (![1, DualNumber.eps] : Fin 2 → DualNumber R) k) ∧
      comulAlong R (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0)
          (⨂ₜ[R] _i : Fin 1, (DualNumber.eps : DualNumber R)) =
        ⨂ₜ[R] _k : Fin 2, DualNumber.eps := by
  have hσ : Function.LeftInverse (fun _ : Fin 2 => (0 : Fin 1)) fun _ : Fin 1 => (0 : Fin 2) :=
    fun i => Subsingleton.elim _ _
  obtain ⟨b, hb, -, h⟩ := comulAlong_eq_mul_of_split R hσ (by simp)
  obtain rfl : b = 1 := by
    fin_cases b
    · exact absurd ⟨0, rfl⟩ hb
    · rfl
  constructor <;>
  · rw [h, add_mul, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      Khovanov.mulAlong_tprod_w]
    simp only [PiTensorProduct.mul_def, PiTensorProduct.mul_tprod_tprod]
    first
    | (congr 1 <;> · congr 1; funext k; fin_cases k <;>
        simp [MonoidHom.mulSingle_apply])
    | (have h0 : (⨂ₜ[R] k, (![0, 1] : Fin 2 → DualNumber R) k) = 0 :=
          (PiTensorProduct.tprod R).map_coord_zero (0 : Fin 2) rfl
       rw [← zero_add (⨂ₜ[R] _k : Fin 2, DualNumber.eps), ← h0]
       congr 1 <;> · congr 1; funext k; fin_cases k <;>
        simp [MonoidHom.mulSingle_apply])

/-- A split follows the empty relation no more than a merge does. -/
theorem not_isSaddleMapAlong_split_false :
    ¬ IsSaddleMapAlong R (fun (_ : Fin 1) (_ : Fin 2) => False)
      (comulAlong R (fun _ : Fin 2 => (0 : Fin 1)) fun _ => 0) := by
  rintro (⟨f, h, -⟩ | ⟨f, σ, h, -⟩)
  · exact h 0
  · exact h 0

end SplitMerge

/-- The functional reading off the coefficient of `ε` in the slot `k`, `1` in the others. -/
def coeffEpsAt {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    (⨂[ℤ] _ : κ, DualNumber ℤ) →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ κ ℤ).compLinearMap fun j =>
    if j = k then TrivSqZeroExt.sndHom ℤ ℤ else (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap)

/-- On the element with `ε` in the slot `a` and `1` elsewhere it is `1` at `a`, `0` elsewhere. -/
theorem coeffEpsAt_single {κ : Type*} [Fintype κ] [DecidableEq κ] (k a : κ) :
    coeffEpsAt k (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) a
      DualNumber.eps) = if a = k then 1 else 0 := by
  rw [coeffEpsAt, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = a <;> simp [hj, MonoidHom.mulSingle_apply]
  · exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [h, MonoidHom.mulSingle_apply])

/-- Putting three circles on one of two is no saddle: a merge must reach every circle. -/
theorem not_isSaddleMap_not_surjective :
    ¬ IsSaddleMap ℤ (mulAlong ℤ fun _ : Fin 3 => (0 : Fin 2)) := by
  rintro (⟨f, hf, -, h⟩ | ⟨f, σ, -, h, -⟩)
  swap
  · simp at h
  obtain ⟨i, hi⟩ := hf 1
  have ht : ∀ g : Fin 3 → Fin 2, mulAlong ℤ g (PiTensorProduct.singleAlgHom (R := ℤ)
      (A := fun _ : Fin 3 => DualNumber ℤ) i DualNumber.eps) =
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin 2 => DualNumber ℤ) (g i)
        DualNumber.eps := fun g => by
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      Khovanov.mulAlong_tprod_w]
    congr 1
    funext k
    rw [Finset.prod_filter, Finset.prod_eq_single i (fun j _ hj => by
      simp [hj, MonoidHom.mulSingle_apply]) (by simp)]
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]
  have e := congrArg (coeffEpsAt (1 : Fin 2)) (LinearMap.congr_fun h
    (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin 3 => DualNumber ℤ) i DualNumber.eps))
  rw [ht, ht, coeffEpsAt_single, coeffEpsAt_single, hi] at e
  simp at e

/-- The value at `1` of a split of one circle has two distinct terms, so a map putting two extra
copies of `ε` on one circle is no saddle: `σ` must be a section. -/
theorem not_isSaddleMap_not_section :
    ¬ IsSaddleMap ℤ (comulAlong ℤ (fun _ : Fin 3 => (0 : Fin 2)) ![0, 1]) := by
  rintro (⟨f, -, h, -⟩ | ⟨f, σ, hσ, hc, h⟩)
  · simp at h
  obtain ⟨b, hb, -, hsplit⟩ := comulAlong_eq_mul_of_split ℤ hσ hc
  have e := congrArg (coeffEpsAt (0 : Fin 3)) (LinearMap.congr_fun h 1)
  have hone : ∀ τ : Fin 2 → Fin 3, mulAlong ℤ τ 1 = 1 := fun τ => by
    rw [show (1 : ⨂[ℤ] _ : Fin 2, DualNumber ℤ) = ⨂ₜ[ℤ] _i, (1 : DualNumber ℤ) from rfl,
      Khovanov.mulAlong_tprod_w]
    simp only [Finset.prod_const_one]
    rfl
  have hfilter : (Finset.univ.filter fun k : Fin 3 =>
      (![0, 1] : Fin 2 → Fin 3) ((fun _ => 0 : Fin 3 → Fin 2) k) ≠ k) = {1, 2} := by decide
  rw [hsplit, hone, mul_one, map_add, coeffEpsAt_single, coeffEpsAt_single] at e
  rw [comulAlong, LinearMap.comp_apply, hone, hfilter, Finset.sum_pair (by decide),
    Khovanov.comul_one] at e
  have hm : ∀ u v : ⨂[ℤ] _ : Fin 3, DualNumber ℤ, PiTensorProduct.mul u v = u * v :=
    fun _ _ => rfl
  simp only [map_add, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    AlgHom.toLinearMap_apply, LinearMap.add_apply, hm] at e
  simp only [map_one, one_mul, mul_one, coeffEpsAt_single] at e
  have hbne : σ (f b) ≠ b := fun e' => hb ⟨_, e'⟩
  simp at e
  split_ifs at e <;> omega

/-- The crossing units count the negative crossings. -/
theorem card_crossingUnit_eq_neg_one (D : PlaneDiagram) :
    (Finset.univ.filter fun x => D.crossingUnit x = -1).card = D.numNeg := by
  classical
  rw [PlaneDiagram.numNeg]
  refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    fun p hp => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨x.2, (crossingUnit_eq_neg_one_iff D x).1.1 hx⟩
  · simp only [Finset.mem_filter] at hp
    exact ⟨⟨p, hp.1⟩, by simp [(crossingUnit_eq_neg_one_iff D ⟨p, hp.1⟩).1.2 hp.2], rfl⟩

/-- **The crossing unit is the local writhe** of the marked plane curves read off from the
diagram. -/
theorem crossingUnit_eq_localWrithe (D : PlaneDiagram) (x : D.crossingFinset) :
    (DiagramSanity.planeDiagram D).localWrithe (DiagramSanity.toEuclidean x.1) =
      (D.crossingUnit x : ℤ) := by
  have hx : x.1 ∈ D.crossings := by
    have := x.2
    exact (Set.Finite.mem_toFinset _).1 this
  obtain ⟨i, p, j, q, hc⟩ := (DiagramSanity.mem_crossings_iff_exists_isCrossing D x.1).1 hx
  rcases PlaneDiagram.crossingSign_eq_one_or_neg_one hc with h | h
  · have hp : D.HasSign x.1 1 := ⟨i, p, j, q, hc, h⟩
    rw [(DiagramSanity.planeDiagram_localWrithe D x.1).1 hp, (crossingUnit_eq_neg_one_iff D x).2 fun hn =>
      absurd (DiagramSanity.hasSign_unique D hp hn) (by decide)]
    rfl
  · have hn : D.HasSign x.1 (-1) := ⟨i, p, j, q, hc, h⟩
    rw [(DiagramSanity.planeDiagram_localWrithe D x.1).2 hn, (crossingUnit_eq_neg_one_iff D x).1.2 hn]
    rfl

open KinkedUnknotModel in
/-- **The one-crossing curl.** The negative curl has a cube with one circle at `D(∅)` and two at
`D({a})`, whose edge is `Δ`. -/
theorem exists_khovanovCube_negCurl (R : Type) [CommRing R] : ∃ K : negKink.KhovanovCube R,
    (∀ J, (∀ x, J x = false) → Nat.card (ConnectedComponents (K.cube.res J)) = 1) ∧
      ∀ J, (∀ x, J x = true) → Nat.card (ConnectedComponents (K.cube.res J)) = 2 :=
  exists_khovanovCube_negKink R

open KinkedUnknotModel in
open scoped Classical in
/-- **The one-crossing curl `A ⊗ A → A` by `m`.** The positive curl has a cube with two circles at
`D(∅)`, one at `D({a})`, and the merge `m` on its edge. -/
theorem exists_khovanovCube_posCurl (R : Type) [CommRing R] : ∃ K : posKink.KhovanovCube R,
    ∀ J x h, Nat.card (ConnectedComponents (K.cube.res J)) = 2 ∧
      ∃ c, (∀ c', c' = c) ∧ K.edge J x h = mulAlong R fun _ => c := by
  obtain ⟨K, h0, h1⟩ := exists_khovanovCube_posKink R
  refine ⟨K, fun J x h => ?_⟩
  have hx : ∀ y : posKink.crossingFinset, y = x := fun y => by
    have key : ∀ z : posKink.crossingFinset, z.1 = ((0 : ℝ), (0 : ℝ)) := fun z => by
      have hz : z.1 ∈ posKink.crossings := (Set.Finite.mem_toFinset _).1 z.2
      exact (kinkDiagram_crossings (-1) (by norm_num)).le hz
    exact Subtype.ext ((key y).trans (key x).symm)
  have c0 := h0 J fun y => hx y ▸ h
  have c1 := h1 (Function.update J x true) fun y => by rw [hx y, Function.update_self]
  refine ⟨c0, ?_⟩
  obtain ⟨hs, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 c1
  refine ⟨c, fun c' => Subsingleton.elim _ _, ?_⟩
  rcases K.isSaddleMapAlong J x h with ⟨f, -, -, -, e⟩ | ⟨f, σ, -, -, hc, -⟩
  · rw [e, show f = fun _ => c from funext fun _ => Subsingleton.elim _ _]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, c0, c1] at hc
    omega

/-- A merge of a cube of a diagram follows the circles: the label `ε` of a circle goes to a
circle that meets it outside the disc of the crossing that changes. -/
theorem edge_merge_follows_circles : ∀ {D : PlaneDiagram} {R : Type} [CommRing R]
    (K : D.KhovanovCube R) (J : D.crossingFinset → Bool) (x : D.crossingFinset) (h : J x = false),
    Nat.card (ConnectedComponents (K.cube.res J)) =
      Nat.card (ConnectedComponents (K.cube.res (Function.update J x true))) + 1 →
    open scoped Classical in ∀ i : ConnectedComponents (K.cube.res J),
      ∃ k : ConnectedComponents (K.cube.res (Function.update J x true)),
        ComponentsMeetOff (K.cube.disc x.1) i k ∧
          K.edge J x h (PiTensorProduct.singleAlgHom (R := R)
              (A := fun _ => DualNumber R) i DualNumber.eps) =
            PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) k DualNumber.eps := by
  classical
  intro D R _ K J x h hc i
  rcases K.isSaddleMapAlong J x h with ⟨f, hf, -, -, e⟩ | ⟨f, σ, -, -, hc', -⟩
  · refine ⟨f i, hf i, ?_⟩
    rw [e, PiTensorProduct.singleAlgHom_apply, Khovanov.mulAlong_tprod_w]
    rw [PiTensorProduct.singleAlgHom_apply]
    refine congrArg _ (funext fun k => ?_)
    simp only [MonoidHom.mulSingle_apply, Finset.prod_pi_mulSingle', Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hk : f i = k
    · subst hk; simp
    · simp [hk]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc'
    omega

end Khovanov.Sanity

/-!
## The differential at any vertex, the groups of small cubes and their quantum degrees
-/

namespace Khovanov.Sanity

open scoped TensorProduct DirectSum

section SmallCubes

universe u

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)}

/-- At every vertex and every coordinate at `0` there, whatever the other coordinates, the
differential has the signed edge map as its component along that edge. -/
theorem differential_component (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) {o i : ℤ} (J : Vertex X o i) {x : X} (h : J.1 x = false)
    (v : CubeModule R res J.1) :
    DirectSum.component R _ (fun J' : Vertex X o (i + 1) => CubeModule R res J'.1)
        ⟨Function.update J.1 x true, Vertex.update_mem J h⟩
        (differential R edge s o i (DirectSum.lof R _ (fun J => CubeModule R res J.1) J v)) =
      (s J.1 x : ℤ) • edge J.1 x h v := by
  classical
  rw [Khovanov.differential_lof, map_sum, Finset.sum_eq_single x]
  · rw [dif_pos h, map_zsmul]
    exact congrArg ((s J.1 x : ℤ) • ·) (DirectSum.component.lof_self R _ _)
  · intro y _ hy
    split_ifs with hy'
    · rw [map_zsmul, DirectSum.component.of, dif_neg ?_]
      · exact zsmul_zero _
      · intro e
        have := congrFun (congrArg Subtype.val e) y
        simp [Function.update_of_ne hy, hy'] at this
    · exact map_zero _
  · simp

/-- Over a field the group in degree `i` has dimension the sum over its vertices of
`2 ^ (number of circles)`. -/
theorem finrank_chainGroup (K : Type) [Field K] {Y : Type} [Fintype Y] [DecidableEq Y]
    (res : (Y → Bool) → Set (ℝ × ℝ)) [∀ J, Fintype (ConnectedComponents (res J))] (o i : ℤ) :
    Module.finrank K (ChainGroup K res o i) =
      ∑ J : Vertex Y o i, 2 ^ Fintype.card (ConnectedComponents (res J.1)) := by
  classical
  have h : ∀ J : Vertex Y o i, Module.finrank K (CubeModule K res J.1) =
      2 ^ Fintype.card (ConnectedComponents (res J.1)) := fun J => by
    rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun _ => dualNumberBasis K)]
    simp
  have : ∀ J : Vertex Y o i, Module.Finite K (CubeModule K res J.1) := fun J =>
    Module.Finite.of_basis (Basis.piTensorProduct fun _ => dualNumberBasis K)
  rw [Module.finrank_directSum]
  exact Finset.sum_congr rfl fun J _ => h J

/-- The positive curl over a field: `A ⊗ A`, of dimension `4`, in degree `0` and `A`, of dimension
`2`, in degree `1`. -/
theorem exists_finrank_chainGroup_posCurl (K : Type) [Field K] :
    ∃ Q : KinkedUnknotModel.posKink.KhovanovCube K,
      Module.finrank K (ChainGroup K Q.cube.res 0 0) = 4 ∧
        Module.finrank K (ChainGroup K Q.cube.res 0 1) = 2 := by
  classical
  obtain ⟨Q, h0, h1⟩ := KinkedUnknotModel.exists_khovanovCube_posKink K
  have hone : Fintype.card KinkedUnknotModel.posKink.crossingFinset = 1 := by
    rw [Fintype.card_coe]
    exact (congrArg Finset.card (KinkedUnknotModel.kinkDiagram_crossingFinset (-1)
      (by norm_num))).trans (Finset.card_singleton _)
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hone
  have hJ : ∀ (b : Bool) (i : ℤ), ((if b then 1 else 0 : ℕ) : ℤ) = i →
      ∃ J : Vertex KinkedUnknotModel.posKink.crossingFinset 0 i,
        (∀ y, J.1 y = b) ∧ ∀ J', J' = J := by
    intro b i hi
    refine ⟨⟨fun _ => b, by cases b <;> simp_all⟩, fun _ => rfl, fun J' => Subtype.ext ?_⟩
    funext y
    show J'.1 y = b
    rw [hx y]
    obtain ⟨f, h⟩ := J'
    show f x = b
    have hu : (Finset.univ : Finset KinkedUnknotModel.posKink.crossingFinset) = {x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ x, fun z _ => hx z⟩
    rw [hu, Finset.filter_singleton] at h
    cases hb : f x <;> cases b <;> simp [hb] at h hi ⊢ <;> omega
  obtain ⟨J₀, hJ₀, hu₀⟩ := hJ false 0 (by simp)
  obtain ⟨J₁, hJ₁, hu₁⟩ := hJ true 1 (by simp)
  refine ⟨Q, ?_, ?_⟩ <;> rw [finrank_chainGroup]
  · rw [Finset.sum_eq_single J₀ (fun J' _ h => (h (hu₀ J')).elim) (by simp),
      ← Nat.card_eq_fintype_card, h0 _ hJ₀]
    norm_num
  · rw [Finset.sum_eq_single J₁ (fun J' _ h => (h (hu₁ J')).elim) (by simp),
      ← Nat.card_eq_fintype_card, h1 _ hJ₁]
    norm_num

variable [∀ J, Fintype (ConnectedComponents (res J))]

/-- With every coordinate marked positive nothing lies below degree `0`; with every coordinate
marked negative nothing lies below minus their number. -/
theorem orientedComplex_subsingleton {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    (C : CubeComplex R res edge) {i : ℤ} :
    (i < 0 → Subsingleton ((C.orientedComplex fun _ => 1).X i)) ∧
      (i + Fintype.card X < 0 → Subsingleton ((C.orientedComplex fun _ => -1).X i)) :=
  ⟨fun h => chainGroup_subsingleton (by simpa using h),
    fun h => chainGroup_subsingleton (by simpa using h)⟩

omit [DecidableEq X] in
/-- The state with `X` on all circles of a vertex of degree `i` has quantum degree
`-k + i + n₊ - n₋`. -/
theorem tprod_eps_mem_cubeQGrading (cs : X → ℤˣ) {i : ℤ}
    (J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i) :
    DirectSum.lof R _ (fun J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i =>
        CubeModule R res J.1) J (⨂ₜ[R] _c, DualNumber.eps) ∈
      qGrading R res cs i (-(Fintype.card (ConnectedComponents (res J.1)) : ℤ) + i +
        (Finset.univ.filter fun x => cs x = 1).card -
        (Finset.univ.filter fun x => cs x = -1).card) := by
  refine Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem ?_)
  refine Submodule.subset_span ⟨_, fun _ => -1, fun _ => eps_mem_grading_neg_one R, ?_, rfl⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end SmallCubes

/-- Of two separate circles each continues itself only: two points are two components, and
neither meets the other. -/
theorem not_componentsMeetOff_two :
    ¬ ComponentsMeetOff (∅ : Set (ℝ × ℝ))
      (ConnectedComponents.mk (⟨(0, 0), Or.inl rfl⟩ : ({(0, 0), (1, 0)} : Set (ℝ × ℝ))))
      (ConnectedComponents.mk (⟨(1, 0), Or.inr rfl⟩ : ({(0, 0), (1, 0)} : Set (ℝ × ℝ)))) := by
  rintro ⟨p, hp, hp', -, h, h'⟩
  have : DiscreteTopology ({(0, 0), (1, 0)} : Set (ℝ × ℝ)) :=
    Finite.instDiscreteTopology
  rw [ConnectedComponents.coe_eq_coe', connectedComponent_eq_singleton] at h h'
  exact zero_ne_one (congrArg (fun q => q.1.1) (h.symm.trans h'))

/-- The cube of one point splitting into two. -/
def pointCube (J : Unit → Bool) : Set (ℝ × ℝ) :=
  if J () then {(0, 0), (1, 0)} else {(0, 0)}

/-- A one-coordinate cube is a signed complex: the edge splits one point circle into two. -/
theorem nonempty_cubeComplex_pointCube :
    ∀ [∀ J, Fintype (ConnectedComponents (pointCube J))],
      ∃ edge, Nonempty (CubeComplex ℤ pointCube edge) :=
  fun {inst} => Khovanov.nonempty_cubeComplex_of_split
    (fun J h => by
      rw [show pointCube J = {(0, 0)} by simp [pointCube, h]]
      rw [Khovanov.card_connectedComponents_finite]; simp)
    (fun J h => by
      rw [show pointCube J = {(0, 0), (1, 0)} by simp [pointCube, h]]
      rw [Khovanov.card_connectedComponents_finite, Nat.card_coe_set_eq,
        Set.ncard_pair (fun e => zero_ne_one (congrArg Prod.fst e))])

end Khovanov.Sanity

/-!
## The quantum degree
-/

namespace Khovanov.Sanity

open Set
open scoped TensorProduct DirectSum

section QuantumDegree

universe u

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]

/-- The defining property: the differential of a cube of merges and splits keeps the quantum
degree, `q(d x) = q(x)`. -/
theorem differential_preserves_qGrading {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    (C : CubeComplex R res edge) (cs : X → ℤˣ) (i j : ℤ) :
    (qGrading R res cs i j).map
        (differential R edge C.sign ((Finset.univ.filter fun x => cs x = -1).card) i) ≤
      qGrading R res cs (i + 1) j :=
  C.map_differential_qGrading_le cs i j

omit [DecidableEq X] in
/-- A state in one summand has the quantum degree `j` exactly when its internal degree is
`j - i - n₊ + n₋`. -/
theorem lof_mem_qGrading_iff (cs : X → ℤˣ) {i j : ℤ}
    (J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i)
    (v : CubeModule R res J.1) :
    DirectSum.lof R _ (fun J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i =>
        CubeModule R res J.1) J v ∈ qGrading R res cs i j ↔
      v ∈ tensorGrading R _ (j - i - (Finset.univ.filter fun x => cs x = 1).card +
        (Finset.univ.filter fun x => cs x = -1).card) := by
  have e : j + -(i + ((Finset.univ.filter fun x => cs x = 1).card : ℤ) -
      (Finset.univ.filter fun x => cs x = -1).card) =
      j - i - (Finset.univ.filter fun x => cs x = 1).card +
        (Finset.univ.filter fun x => cs x = -1).card := by ring
  constructor
  · intro h
    have h' : (qGrading R res cs i j).map (DirectSum.component R _
        (fun J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i =>
          CubeModule R res J.1) J) ≤ tensorGrading R _ (j - i -
        (Finset.univ.filter fun x => cs x = 1).card +
        (Finset.univ.filter fun x => cs x = -1).card) := by
      rw [qGrading, Submodule.map_iSup]
      refine iSup_le fun K => ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rcases eq_or_ne K J with rfl | hne
      · rw [DirectSum.component.lof_self, ← e]
        exact hw
      · rw [DirectSum.component.of, dif_neg hne]
        exact Submodule.zero_mem _
    have h'' := h' (Submodule.mem_map_of_mem h)
    rwa [DirectSum.component.lof_self] at h''
  · intro h
    exact Submodule.mem_iSup_of_mem J (Submodule.mem_map_of_mem (by rw [e]; exact h))

omit [DecidableEq X] in
/-- A homogeneous tensor has one internal degree only. -/
theorem degree_eq_of_mem_tensorGrading {ι : Type*} [Fintype ι] {a b : ℤ}
    {v : ⨂[R] _ : ι, DualNumber R} (hv : v ≠ 0) (ha : v ∈ tensorGrading R ι a)
    (hb : v ∈ tensorGrading R ι b) : a = b :=
  by_contra fun hne => hv (Submodule.disjoint_def.1
    ((tensorGrading_isInternal R ι).submodule_iSupIndep.pairwiseDisjoint hne) v ha hb)

omit [DecidableEq X] in
/-- Value, the unknot: with no crossing and one circle the complex is `R ⊕ R` in degree `0`; the
state `v₊` has the quantum degree `1` and no other, the state `v₋` the quantum degree `-1` and
no other. -/
theorem qGrading_unknot [Nontrivial R] [IsEmpty X]
    [∀ J, Unique (ConnectedComponents (res J))] (cs : X → ℤˣ)
    (J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) 0) (j : ℤ) :
    (DirectSum.lof R _ (fun J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) 0 =>
        CubeModule R res J.1) J (⨂ₜ[R] _c, (1 : DualNumber R)) ∈ qGrading R res cs 0 j ↔ j = 1) ∧
      (DirectSum.lof R _ (fun J : Vertex X ((Finset.univ.filter fun x => cs x = -1).card : ℤ) 0 =>
        CubeModule R res J.1) J (⨂ₜ[R] _c, DualNumber.eps) ∈ qGrading R res cs 0 j ↔ j = -1) := by
  have h1 : (⨂ₜ[R] _c : ConnectedComponents (res J.1), (1 : DualNumber R)) ≠ 0 := fun h => by
    have h' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R
      (ConnectedComponents (res J.1)) R).compLinearMap fun _ =>
        (TrivSqZeroExt.fstHom R R R).toLinearMap)) h
    simp at h'
  have h2 : (⨂ₜ[R] _c : ConnectedComponents (res J.1), (DualNumber.eps : DualNumber R)) ≠ 0 :=
    fun h => by
      have h' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R
        (ConnectedComponents (res J.1)) R).compLinearMap fun _ => TrivSqZeroExt.sndHom R R)) h
      simp at h'
  have m1 : (⨂ₜ[R] _c : ConnectedComponents (res J.1), (1 : DualNumber R)) ∈
      tensorGrading R _ 1 :=
    Submodule.subset_span ⟨_, fun _ => 1, fun _ => one_mem_grading_one R, by simp, rfl⟩
  have m2 : (⨂ₜ[R] _c : ConnectedComponents (res J.1), (DualNumber.eps : DualNumber R)) ∈
      tensorGrading R _ (-1) :=
    Submodule.subset_span ⟨_, fun _ => -1, fun _ => eps_mem_grading_neg_one R, by simp, rfl⟩
  simp only [lof_mem_qGrading_iff, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
    Nat.cast_zero, sub_zero, add_zero]
  exact ⟨⟨fun h => degree_eq_of_mem_tensorGrading h1 h m1, fun h => by rw [h]; exact m1⟩,
    ⟨fun h => degree_eq_of_mem_tensorGrading h2 h m2, fun h => by rw [h]; exact m2⟩⟩

/-- Value, one negative crossing, as in the kinked unknot: the state `v₊ ⊗ ⋯ ⊗ v₊` of `k`
circles at the `0`-smoothing, of degree `-1`, has the quantum degree `k - 2` and no other. -/
theorem qGrading_negative_crossing {Y : (Unit → Bool) → Set (ℝ × ℝ)}
    [∀ J, Fintype (ConnectedComponents (Y J))]
    (J : Vertex Unit ((Finset.univ.filter fun _ : Unit => (-1 : ℤˣ) = -1).card : ℤ) (-1)) (j : ℤ) :
    DirectSum.lof ℚ _ (fun J : Vertex Unit
        ((Finset.univ.filter fun _ : Unit => (-1 : ℤˣ) = -1).card : ℤ) (-1) =>
          CubeModule ℚ Y J.1) J (⨂ₜ[ℚ] _c, (1 : DualNumber ℚ)) ∈
        qGrading ℚ Y (fun _ => -1) (-1) j ↔
      j = (Fintype.card (ConnectedComponents (Y J.1)) : ℤ) - 2 := by
  have h1 : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (1 : DualNumber ℚ)) ≠ 0 := fun h => by
    have h' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ
      (ConnectedComponents (Y J.1)) ℚ).compLinearMap fun _ =>
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)) h
    simp at h'
  have m : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (1 : DualNumber ℚ)) ∈
      tensorGrading ℚ _ (Fintype.card (ConnectedComponents (Y J.1))) :=
    Submodule.subset_span ⟨_, fun _ => 1, fun _ => one_mem_grading_one ℚ, by simp, rfl⟩
  rw [lof_mem_qGrading_iff]
  simp only [show (-1 : ℤˣ) ≠ 1 by decide, Finset.filter_false, Finset.filter_true,
    Finset.card_empty, Finset.card_univ, Fintype.card_unit, Nat.cast_zero, Nat.cast_one, sub_zero]
  constructor
  · intro h
    linarith [degree_eq_of_mem_tensorGrading h1 h m]
  · rintro rfl
    convert m using 2
    ring

/-- What fails: Lee's split sends `v₋` to `v₋ ⊗ v₋ + v₊ ⊗ v₊`, which lies in no quantum degree,
so a differential built from it keeps no quantum degree. -/
theorem lee_split_not_homogeneous {Y : (Unit → Bool) → Set (ℝ × ℝ)}
    [∀ J, Fintype (ConnectedComponents (Y J))] (cs : Unit → ℤˣ) {i : ℤ}
    (J : Vertex Unit ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i)
    (hJ : Fintype.card (ConnectedComponents (Y J.1)) = 2) (j : ℤ) :
    DirectSum.lof ℚ _ (fun J : Vertex Unit ((Finset.univ.filter fun x => cs x = -1).card : ℤ) i =>
        CubeModule ℚ Y J.1) J
          ((⨂ₜ[ℚ] _c, DualNumber.eps) + ⨂ₜ[ℚ] _c, (1 : DualNumber ℚ)) ∉
      qGrading ℚ Y cs i j := by
  rw [lof_mem_qGrading_iff]
  intro h
  set d := j - i - ((Finset.univ.filter fun x => cs x = 1).card : ℤ) +
    (Finset.univ.filter fun x => cs x = -1).card
  have h1 : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (1 : DualNumber ℚ)) ≠ 0 := fun h => by
    have h' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ
      (ConnectedComponents (Y J.1)) ℚ).compLinearMap fun _ =>
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)) h
    simp at h'
  have m1 : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (1 : DualNumber ℚ)) ∈
      tensorGrading ℚ _ 2 :=
    Submodule.subset_span ⟨_, fun _ => 1, fun _ => one_mem_grading_one ℚ, by simp [hJ], rfl⟩
  have m2 : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (DualNumber.eps : DualNumber ℚ)) ∈
      tensorGrading ℚ _ (-2) :=
    Submodule.subset_span ⟨_, fun _ => -1, fun _ => eps_mem_grading_neg_one ℚ, by simp [hJ], rfl⟩
  have hind := (tensorGrading_isInternal ℚ (ConnectedComponents (Y J.1))).submodule_iSupIndep
  by_cases hd : d = 2
  · rw [hd] at h
    have h3 := Submodule.sub_mem _ h m1
    rw [add_sub_cancel_right] at h3
    have h4 := Submodule.disjoint_def.1 (hind.pairwiseDisjoint (by decide : (2 : ℤ) ≠ -2)) _ h3 m2
    have h' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ
      (ConnectedComponents (Y J.1)) ℚ).compLinearMap fun _ => TrivSqZeroExt.sndHom ℚ ℚ)) h4
    simp at h'
  · refine h1 (Submodule.disjoint_def.1 (hind 2) _ m1 ?_)
    have h5 : (⨂ₜ[ℚ] _c : ConnectedComponents (Y J.1), (1 : DualNumber ℚ)) =
        ((⨂ₜ[ℚ] _c, DualNumber.eps) + ⨂ₜ[ℚ] _c, (1 : DualNumber ℚ)) -
          ⨂ₜ[ℚ] _c, DualNumber.eps := by abel
    rw [h5]
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd h)
    · exact Submodule.mem_iSup_of_mem (-2) (Submodule.mem_iSup_of_mem (by decide) m2)

end QuantumDegree

end Khovanov.Sanity

/-!
## The signs, the curls and a spare circle
-/

namespace Khovanov.Sanity

open scoped TensorProduct DirectSum

universe u

/-- `d ∘ d = 0`: commuting edge maps, with signs whose two products around every square are
opposite, make a complex. -/
theorem differential_sq_eq_zero {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
    {res : (X → Bool) → Set (ℝ × ℝ)}
    (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ)
    (hs : ∀ J x y, x ≠ y → J x = false → J y = false →
      s J x * s (Function.update J x true) y = -(s J y * s (Function.update J y true) x))
    (he : ∀ J x y (hxy : x ≠ y) (hx : J x = false) (hy : J y = false) (v : CubeModule R res J),
      (⟨_, edge (Function.update J x true) y (by simp [hxy.symm, hy]) (edge J x hx v)⟩ :
        Σ J' : X → Bool, CubeModule R res J') =
      ⟨_, edge (Function.update J y true) x (by simp [hxy, hx]) (edge J y hy v)⟩) (o i : ℤ) :
    differential R edge s o (i + 1) ∘ₗ differential R edge s o i = 0 :=
  differential_comp_differential_eq_zero hs he o i

/-- Such signs exist on every cube. -/
theorem exists_anticommuting_signs (X : Type u) [Fintype X] [DecidableEq X] :
    ∃ s : (X → Bool) → X → ℤˣ, IsSignAssignment s :=
  exists_isSignAssignment

/-- **The choice of signs is harmless**: all admissible choices give isomorphic complexes. -/
theorem nonempty_orientedComplex_iso {R : Type u} [CommRing R] {X : Type u} [Fintype X]
    [DecidableEq X] {res : (X → Bool) → Set (ℝ × ℝ)}
    [∀ J, Fintype (ConnectedComponents (res J))]
    {edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}
    (C C' : CubeComplex R res edge) (hC : IsSignAssignment C.sign)
    (hC' : IsSignAssignment C'.sign) (cs : X → ℤˣ) :
    Nonempty (C.orientedComplex cs ≅ C'.orientedComplex cs) := by
  obtain ⟨Φ, hΦ⟩ := hC.exists_differential_equiv (edge := edge) hC'
    ((Finset.univ.filter fun x => cs x = -1).card : ℤ)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => (Φ i).toModuleIso) fun i j h => ?_⟩
  obtain rfl : i + 1 = j := h
  simp only [CubeComplex.orientedComplex]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (hΦ i v).symm

open scoped Classical in
/-- The edge of the negative curl splits the circle `i` into two circles:
`v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋ ↦ v₋ ⊗ v₋`. -/
theorem exists_edge_negCurl (R : Type) [CommRing R] :
    ∃ K : KinkedUnknotModel.negKink.KhovanovCube R, ∀ J x h,
      Nat.card (ConnectedComponents (K.cube.res J)) = 1 ∧
      Nat.card (ConnectedComponents (K.cube.res (Function.update J x true))) = 2 ∧
      K.edge J x h (⨂ₜ[R] _i, (1 : DualNumber R)) =
        ∑ k, PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) k
          DualNumber.eps ∧
      K.edge J x h (⨂ₜ[R] _i, DualNumber.eps) = ⨂ₜ[R] _k, DualNumber.eps := by
  obtain ⟨K, h0, h1⟩ := KinkedUnknotModel.exists_khovanovCube_negKink R
  refine ⟨K, fun J x h => ?_⟩
  have hx : ∀ y : KinkedUnknotModel.negKink.crossingFinset, y = x := fun y => by
    have key : ∀ z : KinkedUnknotModel.negKink.crossingFinset, z.1 = ((0 : ℝ), (0 : ℝ)) :=
      fun z => by
        have hz : z.1 ∈ KinkedUnknotModel.negKink.crossings := (Set.Finite.mem_toFinset _).1 z.2
        exact (KinkedUnknotModel.kinkDiagram_crossings 1 one_ne_zero).le hz
    exact Subtype.ext ((key y).trans (key x).symm)
  have c0 := h0 J fun y => hx y ▸ h
  have c1 := h1 (Function.update J x true) fun y => by rw [hx y, Function.update_self]
  refine ⟨c0, c1, ?_⟩
  rcases K.isSaddleMapAlong J x h with ⟨f, -, -, hc, -⟩ | ⟨f, σ, -, hσ, hc, e⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, c0, c1] at hc
    omega
  obtain ⟨b, hb, hb', hsplit⟩ := comulAlong_eq_mul_of_split R hσ hc
  obtain ⟨hs, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.1 c0
  have huniv : (Finset.univ : Finset (ConnectedComponents (K.cube.res
      (Function.update J x true)))) = {σ i, b} := by
    ext k
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ k⟩
    rcases eq_or_ne k b with rfl | hk
    · simp
    · obtain ⟨j, rfl⟩ := hb' k hk
      simp [Subsingleton.elim j i]
  have hne : σ i ≠ b := fun e => hb ⟨i, e⟩
  have hfb : σ (f b) = σ i := congrArg σ (Subsingleton.elim _ _)
  have hsingle : ∀ a : DualNumber R, mulAlong R σ (⨂ₜ[R] _i, a) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) (σ i) a := fun a => by
    rw [Khovanov.mulAlong_tprod_w, PiTensorProduct.singleAlgHom_apply]
    congr 1
    funext k
    rw [Finset.prod_filter, Fintype.prod_subsingleton _ i]
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]
  have hval : ∀ a : DualNumber R, K.edge J x h (⨂ₜ[R] _i, a) =
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) (σ i) DualNumber.eps +
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) b DualNumber.eps) *
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) (σ i) a := fun a => by
    rw [e, hsplit, hfb, hsingle]
  refine ⟨by rw [hval, map_one, mul_one, huniv, Finset.sum_pair hne], ?_⟩
  rw [hval, add_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, zero_add,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext k
  have hk : k ∈ ({σ i, b} : Finset _) := huniv ▸ Finset.mem_univ k
  rcases Finset.mem_insert.1 hk with rfl | hk
  · simp [MonoidHom.mulSingle_apply, hne]
  · rw [Finset.mem_singleton.1 hk]
    simp [MonoidHom.mulSingle_apply, hne.symm]

/-- **The differential of the negative curl.** From degree `-1`, one circle, to degree `0`, two
circles: `d v₊ = ± (v₊ ⊗ v₋ + v₋ ⊗ v₊)`, both of quantum degree `-1`, and
`d v₋ = ± v₋ ⊗ v₋`. -/
theorem exists_differential_negCurl (R : Type) [CommRing R] :
    ∃ K : KinkedUnknotModel.negKink.KhovanovCube R,
      ∀ (J : Vertex KinkedUnknotModel.negKink.crossingFinset
          ((Finset.univ.filter fun x =>
            KinkedUnknotModel.negKink.crossingUnit x = -1).card : ℤ) (-1))
        x (h : J.1 x = false), (∀ y, y ≠ x → J.1 y = true) →
      differential R K.edge K.cubeComplex.sign _ (-1)
          (DirectSum.lof R _ (fun J => CubeModule R K.cube.res J.1) J
            (⨂ₜ[R] _i, (1 : DualNumber R))) =
        (K.cubeComplex.sign J.1 x : ℤ) • DirectSum.lof R (Vertex _ _ (-1 + 1))
          (fun J' => CubeModule R K.cube.res J'.1)
          ⟨Function.update J.1 x true, Vertex.update_mem J h⟩
          (open scoped Classical in
            ∑ k, PiTensorProduct.singleAlgHom (R := R) (A := fun _ => DualNumber R) k
              DualNumber.eps) ∧
      differential R K.edge K.cubeComplex.sign _ (-1)
          (DirectSum.lof R _ (fun J => CubeModule R K.cube.res J.1) J
            (⨂ₜ[R] _i, DualNumber.eps)) =
        (K.cubeComplex.sign J.1 x : ℤ) • DirectSum.lof R (Vertex _ _ (-1 + 1))
          (fun J' => CubeModule R K.cube.res J'.1)
          ⟨Function.update J.1 x true, Vertex.update_mem J h⟩
          (⨂ₜ[R] _k, DualNumber.eps) ∧
      differential R K.edge K.cubeComplex.sign _ (-1)
          (DirectSum.lof R _ (fun J => CubeModule R K.cube.res J.1) J
            (⨂ₜ[R] _i, (1 : DualNumber R))) ∈
        qGrading R K.cube.res KinkedUnknotModel.negKink.crossingUnit (-1 + 1) (-1) := by
  obtain ⟨K, hK⟩ := exists_edge_negCurl R
  refine ⟨K, fun J x h hJ => ⟨?_, ?_, ?_⟩⟩
  · rw [differential_lof_single _ J h hJ, (hK J.1 x h).2.2.1]
  · rw [differential_lof_single _ J h hJ, (hK J.1 x h).2.2.2]
  · refine differential_preserves_qGrading K.cubeComplex
      KinkedUnknotModel.negKink.crossingUnit (-1) (-1) (Submodule.mem_map_of_mem ?_)
    rw [lof_mem_qGrading_iff]
    have hall : ∀ y, KinkedUnknotModel.negKink.crossingUnit y = -1 := fun y => by
      have hy : y.1 = ((0 : ℝ), (0 : ℝ)) := by
        have hz : y.1 ∈ KinkedUnknotModel.negKink.crossings := (Set.Finite.mem_toFinset _).1 y.2
        exact (KinkedUnknotModel.kinkDiagram_crossings 1 one_ne_zero).le hz
      exact (crossingUnit_eq_neg_one_iff _ y).1.2 (hy ▸
        (KinkedUnknotModel.kinkDiagram_hasSign_iff 1 one_ne_zero _).2 (by simp))
    have hcard : Fintype.card KinkedUnknotModel.negKink.crossingFinset = 1 := by
      rw [Fintype.card_coe]
      exact (congrArg Finset.card (KinkedUnknotModel.kinkDiagram_crossingFinset 1
        one_ne_zero)).trans (Finset.card_singleton _)
    have h1 : (Finset.univ.filter fun y =>
        KinkedUnknotModel.negKink.crossingUnit y = 1).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun y _ => by rw [hall y]; decide)
    have h2 : (Finset.univ.filter fun y =>
        KinkedUnknotModel.negKink.crossingUnit y = -1).card = 1 := by
      rw [Finset.filter_true_of_mem fun y _ => hall y, Finset.card_univ, hcard]
    refine Submodule.subset_span ⟨_, fun _ => 1, fun _ => one_mem_grading_one R, ?_, rfl⟩
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, (hK J.1 x h).1, h1, h2]
    norm_num

open scoped Classical in
/-- **The source's edge maps.** On an edge of the cube of either curl the saddle maps along
"meets off the disc" are the one map of the cube, `Δ` or `m`. -/
theorem isSaddleMapAlong_curl_iff (R : Type) [CommRing R] {D : PlaneDiagram}
    (K : D.KhovanovCube R) (J : D.crossingFinset → Bool) (x : D.crossingFinset) (h : J x = false)
    (hc : Nat.card (ConnectedComponents (K.cube.res J)) = 1 ∧
          Nat.card (ConnectedComponents (K.cube.res (Function.update J x true))) = 2 ∨
        Nat.card (ConnectedComponents (K.cube.res J)) = 2 ∧
          Nat.card (ConnectedComponents (K.cube.res (Function.update J x true))) = 1) (g) :
    IsSaddleMapAlong R (ComponentsMeetOff (K.cube.disc x.1)) g ↔ g = K.edge J x h := by
  refine ⟨fun hg => ?_, fun e => e ▸ K.isSaddleMapAlong J x h⟩
  simp only [Nat.card_eq_fintype_card] at hc
  rcases hg with ⟨f, -, -, c, rfl⟩ | ⟨f, σ, -, hσ, c, rfl⟩ <;>
    rcases K.isSaddleMapAlong J x h with ⟨f', -, -, c', e⟩ | ⟨f', σ', -, hσ', c', e⟩ <;>
    try omega
  · have : Subsingleton (ConnectedComponents (K.cube.res (Function.update J x true))) :=
      Fintype.card_le_one_iff_subsingleton.1 (by omega)
    rw [e, show f = f' from funext fun _ => Subsingleton.elim _ _]
  · have : Subsingleton (ConnectedComponents (K.cube.res J)) :=
      Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain rfl : f = f' := funext fun _ => Subsingleton.elim _ _
    rw [e]
    exact Khovanov.comulAlong_eq_of_leftInverse f hσ hσ' c

open scoped Classical in
/-- Next to a spare circle the relation matters: of the merges of the three circles to two, one
follows the circles and one does not. -/
theorem exists_isSaddleMap_not_along :
    ∃ (K C C' : Set (ℝ × ℝ)) (_ : Fintype (ConnectedComponents C))
      (_ : Fintype (ConnectedComponents C'))
      (g : (⨂[ℤ] _ : ConnectedComponents C, DualNumber ℤ) →ₗ[ℤ]
        ⨂[ℤ] _ : ConnectedComponents C', DualNumber ℤ),
      IsSaddleMap ℤ g ∧ ¬ IsSaddleMapAlong ℤ (ComponentsMeetOff K) g := by
  obtain ⟨D, x₀, K, C, -, -, -, h3, h2, i, k, hik⟩ := KinkFarCircle.exists_smoothings
  have : Finite (ConnectedComponents (C false)) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (ConnectedComponents (C true)) := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype (ConnectedComponents (C false)) := Fintype.ofFinite _
  have : Fintype (ConnectedComponents (C true)) := Fintype.ofFinite _
  obtain ⟨k', hk'⟩ : ∃ k', k' ≠ k :=
    Fintype.exists_ne_of_one_lt_card (by rw [← Nat.card_eq_fintype_card]; omega) k
  refine ⟨K, C false, C true, inferInstance, inferInstance,
    mulAlong ℤ fun j => if j = i then k' else k, ?_, ?_⟩
  · refine Or.inl ⟨_, fun m => ?_, by simp only [← Nat.card_eq_fintype_card]; omega, rfl⟩
    by_cases hm : m = k'
    · exact ⟨i, by simp [hm]⟩
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i :=
      Fintype.exists_ne_of_one_lt_card (by rw [← Nat.card_eq_fintype_card]; omega) i
    refine ⟨j, ?_⟩
    have hk : m = k := by
      have hu : ({k', k} : Finset (ConnectedComponents (C true))) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_pair hk', ← Nat.card_eq_fintype_card, h2])
      have := hu ▸ Finset.mem_univ m
      simpa [hm] using this
    simp [hj, hk]
  · rintro (⟨f, hf, -, -, e⟩ | ⟨f, σ, -, -, hc, -⟩)
    · obtain ⟨p, hp, hp', -, hpi, hpk⟩ := hf i
      have hfi : f i = k := hpk.symm.trans (hik p hp hp' hpi)
      have := congrArg (coeffEpsAt k) (LinearMap.congr_fun e
        (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ => DualNumber ℤ) i DualNumber.eps))
      have hs : ∀ g : ConnectedComponents (C false) → ConnectedComponents (C true),
          mulAlong ℤ g (PiTensorProduct.singleAlgHom (R := ℤ)
            (A := fun _ => DualNumber ℤ) i DualNumber.eps) =
          PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ => DualNumber ℤ) (g i)
            DualNumber.eps := fun g => by
        rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
          Khovanov.mulAlong_tprod_w]
        congr 1
        funext m
        rw [Finset.prod_filter, Finset.prod_eq_single i (fun j _ hj => by
          simp [hj, MonoidHom.mulSingle_apply]) (by simp)]
        simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]
      rw [hs, hs, coeffEpsAt_single, coeffEpsAt_single, hfi] at this
      simp [hk'] at this
    · simp only [← Nat.card_eq_fintype_card] at hc
      omega

end Khovanov.Sanity
