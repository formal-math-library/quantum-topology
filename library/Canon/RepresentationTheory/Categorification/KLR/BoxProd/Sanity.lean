import Canon.RepresentationTheory.Categorification.KLR.BoxProd
import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Product
import Canon.RepresentationTheory.Categorification.KLR.EmptyModule
import Canon.RepresentationTheory.Categorification.KLR.GradedDirectSum
import Mathlib.Algebra.DualNumber

noncomputable section

universe v

namespace SimpleGraph.GradedKlrModule.BoxProdTests

open CategoryTheory TensorProduct QuiverHecke

section General

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' μ : I →₀ ℕ}
variable (M : G.GradedKlrModule.{v} k ν) (N : G.GradedKlrModule.{v} k ν')

/-- The underlying module of `M ⊠ N` is `M ⊗[k] N`. -/
theorem boxProd_carrier_eq : (M.boxProd N).carrier = (M.carrier ⊗[k] N.carrier) := rfl

/-- `M ⊠ N` is the input of graded induction along `R(ν) ⊗ R(ν′) → R(ν + ν′)`. -/
def indBoxProd {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h) :
    G.GradedKlrModule k μ :=
  ι.gradedInd (M.boxProd N)

/-- The action on pure tensors: `(a ⊗ b) • (m ⊗ n) = am ⊗ bn`, with no sign. -/
theorem boxProd_tmul_smul_tmul (a : G.KlrHull k ν.degree) (b : G.KlrHull k ν'.degree)
    (m : M.carrier) (n : N.carrier) :
    (show (M.boxProd N).carrier from (a ⊗ₜ[k] b) • (show (M.boxProd N).carrier from m ⊗ₜ[k] n)) =
      (a • m) ⊗ₜ[k] (b • n) :=
  boxProd_smul_tmul M N a b m n

/-- `a ⊗ 1_ν′` acts on the left factor alone. -/
theorem boxProd_left_smul (a : G.KlrHull k ν.degree) (m : M.carrier) (n : N.carrier) :
    (show (M.boxProd N).carrier from
      (a ⊗ₜ[k] G.klrUnit k ν') • (show (M.boxProd N).carrier from m ⊗ₜ[k] n)) =
      (a • m) ⊗ₜ[k] n := by
  rw [boxProd_smul_tmul, N.klrUnit_smul]

/-- `1_ν ⊗ b` acts on the right factor alone. -/
theorem boxProd_right_smul (b : G.KlrHull k ν'.degree) (m : M.carrier) (n : N.carrier) :
    (show (M.boxProd N).carrier from
      (G.klrUnit k ν ⊗ₜ[k] b) • (show (M.boxProd N).carrier from m ⊗ₜ[k] n)) =
      m ⊗ₜ[k] (b • n) := by
  rw [boxProd_smul_tmul, M.klrUnit_smul]

/-- `1_ν ⊗ 1_ν′` acts on `M ⊠ N` as the identity. -/
theorem boxProd_unit_smul (x : (M.boxProd N).carrier) :
    (G.klrUnit k ν ⊗ₜ[k] G.klrUnit k ν') • x = x :=
  (M.boxProd N).unit_smul x

/-- Degrees add: `M_a ⊗ N_b` lies in `(M ⊠ N)_{a+b}`. -/
theorem tmul_mem_grading_add {a b : ℤ} {m : M.carrier} {n : N.carrier} (hm : m ∈ M.grading a)
    (hn : n ∈ N.grading b) :
    (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ (M.boxProd N).grading (a + b) :=
  tmul_mem_boxProd_grading M N hm hn

/-- A property of the vectors of `M ⊗[k] N` that holds for `0`, for sums, and for the tensors
of homogeneous vectors holds for all. -/
theorem tensor_induction {P : M.carrier ⊗[k] N.carrier → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hhom : ∀ (a b : ℤ) (m : M.carrier) (n : N.carrier), m ∈ M.grading a → n ∈ N.grading b →
      P (m ⊗ₜ[k] n)) (x : M.carrier ⊗[k] N.carrier) : P x := by
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul m n =>
    have hm : m ∈ ⨆ a, M.grading a := M.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
    have hn : n ∈ ⨆ b, N.grading b := N.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | mem a m hm =>
      induction hn using Submodule.iSup_induction' with
      | mem b n hn => exact hhom a b m n hm hn
      | zero => rw [tmul_zero]; exact h0
      | add n n' _ _ h h' => rw [tmul_add]; exact hadd _ _ h h'
    | zero => rw [zero_tmul]; exact h0
    | add m m' _ _ h h' => rw [add_tmul]; exact hadd _ _ h h'
  | add x y hx hy => exact hadd _ _ hx hy

/-- The grading of `M ⊠ N` decomposes it: every vector is a sum of homogeneous ones, in one
way. -/
theorem boxProd_isInternal : DirectSum.IsInternal (M.boxProd N).grading :=
  (M.boxProd N).isInternal

/-- The projection onto degree `a + b` fixes `m ⊗ n` for `m ∈ M_a`, `n ∈ N_b`. -/
theorem boxProj_tmul_of_mem {a b : ℤ} {m : M.carrier} {n : N.carrier} (hm : m ∈ M.grading a)
    (hn : n ∈ N.grading b) : boxProj M N (a + b) (m ⊗ₜ[k] n) = m ⊗ₜ[k] n := by
  rw [boxProj_tmul M N _ hm hn, if_pos rfl]

/-- The projection onto a degree `d ≠ a + b` kills `m ⊗ n` for `m ∈ M_a`, `n ∈ N_b`. -/
theorem boxProj_tmul_of_ne {a b d : ℤ} {m : M.carrier} {n : N.carrier} (hm : m ∈ M.grading a)
    (hn : n ∈ N.grading b) (h : a + b ≠ d) : boxProj M N d (m ⊗ₜ[k] n) = 0 := by
  rw [boxProj_tmul M N _ hm hn, if_neg h]

/-- The projection onto degree `d` has its values in `(M ⊠ N)_d`. -/
theorem boxProj_mem (d : ℤ) (x : M.carrier ⊗[k] N.carrier) :
    boxProj M N d x ∈ (M.boxProd N).grading d := by
  refine tensor_induction M N (P := fun x => boxProj M N d x ∈ (M.boxProd N).grading d) ?_ ?_ ?_ x
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  · intro a b m n hm hn
    by_cases h : a + b = d
    · subst h
      rw [boxProj_tmul_of_mem M N hm hn]
      exact tmul_mem_boxProd_grading M N hm hn
    · rw [boxProj_tmul_of_ne M N hm hn h]
      exact Submodule.zero_mem _

/-- The projection onto degree `d` fixes the vectors of degree `d`. -/
theorem boxProj_apply_of_mem {d : ℤ} {x : M.carrier ⊗[k] N.carrier}
    (hx : x ∈ (M.boxProd N).grading d) : boxProj M N d x = x :=
  boxGrading_le_eqLocus M N d (boxProj M N d) LinearMap.id
    (fun a b m n hm hn hab => by rw [boxProj_tmul M N d hm hn, if_pos hab]; rfl) hx

/-- The projection onto degree `d` kills the vectors of any other degree `e`. -/
theorem boxProj_apply_of_mem_of_ne {d e : ℤ} (h : e ≠ d) {x : M.carrier ⊗[k] N.carrier}
    (hx : x ∈ (M.boxProd N).grading e) : boxProj M N d x = 0 :=
  boxGrading_le_eqLocus M N e (boxProj M N d) 0
    (fun a b m n hm hn hab => by rw [boxProj_tmul M N d hm hn, if_neg (by omega)]; rfl) hx

/-- The image of the projection onto degree `d` is `(M ⊠ N)_d`. -/
theorem range_boxProj (d : ℤ) : LinearMap.range (boxProj M N d) = (M.boxProd N).grading d :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact boxProj_mem M N d x)
    fun x hx => ⟨x, boxProj_apply_of_mem M N hx⟩

/-- The projection onto degree `d` is idempotent. -/
theorem boxProj_comp_self (d : ℤ) : boxProj M N d ∘ₗ boxProj M N d = boxProj M N d :=
  LinearMap.ext fun x => boxProj_apply_of_mem M N (boxProj_mem M N d x)

/-- The projections onto two different degrees compose to zero. -/
theorem boxProj_comp_of_ne {d e : ℤ} (h : e ≠ d) : boxProj M N d ∘ₗ boxProj M N e = 0 :=
  LinearMap.ext fun x => boxProj_apply_of_mem_of_ne M N h (boxProj_mem M N e x)

/-- A vector has degree `d` exactly when the projection onto degree `d` fixes it. -/
theorem mem_grading_iff_boxProj_eq (d : ℤ) (x : M.carrier ⊗[k] N.carrier) :
    x ∈ (M.boxProd N).grading d ↔ boxProj M N d x = x :=
  ⟨boxProj_apply_of_mem M N, fun h => h ▸ boxProj_mem M N d x⟩

/-- Shifting the left factor up by `s` shifts `M ⊠ N` up by `s`. -/
theorem boxProd_shift_left_grading (s d : ℤ) :
    ((M.shift s).boxProd N).grading d = (M.boxProd N).grading (d - s) := by
  show boxGrading (M.shift s) N d = boxGrading M N (d - s)
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n => exact tmul_mem_boxGrading M N (a := p.1 - s) (by omega) m.2 n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      exact tmul_mem_boxGrading (M.shift s) N (a := p.1 + s) (by omega)
        (show m.1 ∈ M.grading (p.1 + s - s) by simp [m.2]) n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Shifting the right factor up by `s` shifts `M ⊠ N` up by `s`. -/
theorem boxProd_shift_right_grading (s d : ℤ) :
    (M.boxProd (N.shift s)).grading d = (M.boxProd N).grading (d - s) := by
  show boxGrading M (N.shift s) d = boxGrading M N (d - s)
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n => exact tmul_mem_boxGrading M N (b := p.2 - s) (by omega) m.2 n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      exact tmul_mem_boxGrading M (N.shift s) (b := p.2 + s) (by omega) m.2
        (show n.1 ∈ N.grading (p.2 + s - s) by simp [n.2])
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- A vector of `M ⊠ N` that has two different degrees is zero. -/
theorem eq_zero_of_mem_grading_of_mem_grading {d e : ℤ} (h : d ≠ e)
    {x : M.carrier ⊗[k] N.carrier} (hd : x ∈ (M.boxProd N).grading d)
    (he : x ∈ (M.boxProd N).grading e) : x = 0 :=
  Submodule.disjoint_def.1
    (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (M.boxProd N).isInternal).1.pairwiseDisjoint h) x hd he

end General

section Empty

/-- The graph with one vertex and no edge. -/
abbrev G₁ : SimpleGraph (Fin 1) := ⊥

/-- `E = ℚ`, the one-dimensional module over `R(∅)`, in degree `0`. -/
abbrev E : G₁.GradedKlrModule.{0} ℚ 0 := G₁.klrEmptyModule ℚ

/-- The vector `1` of `E`. -/
abbrev o : E.carrier := (1 : ℚ)

/-- The vector `1` of `E` has degree `0`. -/
theorem one_mem_E_zero : o ∈ E.grading 0 := by
  show (1 : ℚ) ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule ℚ ℚ)
  rw [if_pos rfl]; trivial

/-- `1 ⊗ 1` is not zero in `E ⊗ E`. -/
theorem one_tmul_one_ne_zero : (o ⊗ₜ[ℚ] o : E.carrier ⊗[ℚ] E.carrier) ≠ 0 := by
  intro h
  change ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) = 0 at h
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) h
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h2
  exact one_ne_zero h2

/-- In `E{1} ⊠ E{2}` the vector `1 ⊗ 1` has degree `3 = 1 + 2`, the total degree. -/
theorem one_tmul_one_mem_three :
    (o ⊗ₜ[ℚ] o : E.carrier ⊗[ℚ] E.carrier) ∈ ((E.shift 1).boxProd (E.shift 2)).grading 3 :=
  tmul_mem_boxProd_grading (E.shift 1) (E.shift 2) (a := 1) (b := 2)
    (show o ∈ E.grading (1 - 1) from one_mem_E_zero)
    (show o ∈ E.grading (2 - 2) from one_mem_E_zero)

/-- In `E{1} ⊠ E{2}` the vector `1 ⊗ 1` has no degree other than `3`: not `1`, the degree of the
left factor, not `2`, that of the right one, not `-1` or `2 = 1 · 2`. -/
theorem one_tmul_one_not_mem {d : ℤ} (hd : d ≠ 3) :
    (o ⊗ₜ[ℚ] o : E.carrier ⊗[ℚ] E.carrier) ∉ ((E.shift 1).boxProd (E.shift 2)).grading d :=
  fun h => one_tmul_one_ne_zero
    (eq_zero_of_mem_grading_of_mem_grading (E.shift 1) (E.shift 2) hd h one_tmul_one_mem_three)

/-- `E ⊠ E` is one-dimensional over `ℚ`. -/
theorem finrank_boxProd_E : Module.finrank ℚ (E.boxProd E).carrier = 1 := by
  change Module.finrank ℚ (ℚ ⊗[ℚ] ℚ) = 1
  rw [Module.finrank_tensorProduct, Module.finrank_self]

/-- A value of the action on `E ⊠ E`: `(5 · 1_∅ ⊗ 3 · 1_∅) • (1 ⊗ 1) = 15 · (1 ⊗ 1)`, read
through `ℚ ⊗ ℚ ≅ ℚ`. -/
theorem boxProd_smul_value :
    TensorProduct.lid ℚ ℚ (show ℚ ⊗[ℚ] ℚ from
      ((algebraMap ℚ (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) 5 * G₁.klrEmptyIdem ℚ) ⊗ₜ[ℚ]
        (algebraMap ℚ (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) 3 * G₁.klrEmptyIdem ℚ)) •
        (show (E.boxProd E).carrier from o ⊗ₜ[ℚ] o)) = 15 := by
  rw [boxProd_smul_tmul, GradedKlrModule.smul_eq_klrEmptyAug_smul,
    GradedKlrModule.smul_eq_klrEmptyAug_smul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    klrEmptyIdem, klrEmptyAug_gen]
  change TensorProduct.lid ℚ ℚ (((5 * 1 : ℚ) * 1) ⊗ₜ[ℚ] ((3 * 1 : ℚ) * 1)) = 15
  rw [TensorProduct.lid_tmul, smul_eq_mul]
  norm_num

/-- The projection of `E{1} ⊠ E{2}` onto degree `3` fixes `1 ⊗ 1`. -/
theorem boxProj_three_value :
    boxProj (E.shift 1) (E.shift 2) 3 (o ⊗ₜ[ℚ] o) = o ⊗ₜ[ℚ] o :=
  boxProj_apply_of_mem (E.shift 1) (E.shift 2) one_tmul_one_mem_three

/-- The projection of `E{1} ⊠ E{2}` onto degree `2` kills `1 ⊗ 1`, and so is not the
identity. -/
theorem boxProj_two_value : boxProj (E.shift 1) (E.shift 2) 2 (o ⊗ₜ[ℚ] o) = 0 :=
  boxProj_apply_of_mem_of_ne (E.shift 1) (E.shift 2) (by norm_num) one_tmul_one_mem_three

/-- The projection of `E{1} ⊠ E{2}` onto degree `3` is not zero. -/
theorem boxProj_three_ne_zero : boxProj (E.shift 1) (E.shift 2) 3 ≠ 0 := fun h =>
  one_tmul_one_ne_zero (by rw [← boxProj_three_value, h]; rfl)

/-- `S = E ⊕ E{1}`, one-dimensional in each of the degrees `0` and `1`. -/
abbrev S : G₁.GradedKlrModule.{0} ℚ 0 := directSum ![E, E.shift 1]

/-- The generator of the summand of degree `0` of `S`. -/
abbrev s₀ : S.carrier := DirectSum.of (fun j => (![E, E.shift 1] j).carrier) 0 o

/-- The generator of the summand of degree `1` of `S`. -/
abbrev s₁ : S.carrier := DirectSum.of (fun j => (![E, E.shift 1] j).carrier) 1 o

/-- The generator `s₀` has degree `0`. -/
theorem s₀_mem : s₀ ∈ S.grading 0 :=
  of_mem_directSumGrading ![E, E.shift 1] (j := 0) one_mem_E_zero

/-- The generator `s₁` has degree `1`. -/
theorem s₁_mem : s₁ ∈ S.grading 1 :=
  of_mem_directSumGrading ![E, E.shift 1] (j := 1)
    (show o ∈ E.grading (1 - 1) from one_mem_E_zero)

/-- The functional on `S ⊗ E` that reads the coefficient of `s₀ ⊗ 1`. -/
def coeffZero : S.carrier ⊗[ℚ] E.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ LinearMap.rTensor ℚ
    (DirectSum.component ℚ (Fin 2) (fun j => (![E, E.shift 1] j).carrier) 0)

/-- Through `ℚ ⊗ ℚ ≅ ℚ` the tensor `a ⊗ b` is the product `a b`. -/
theorem lid_tmul_rat (a b : ℚ) : TensorProduct.lid ℚ ℚ (a ⊗ₜ[ℚ] b) = a * b := by
  rw [TensorProduct.lid_tmul, smul_eq_mul]

/-- The coefficient of `s₀ ⊗ 1` in `s₀ ⊗ 1` is `1`. -/
theorem coeffZero_s₀ : coeffZero (s₀ ⊗ₜ[ℚ] o) = 1 :=
  have h : (show ℚ from DirectSum.of (fun j => (![E, E.shift 1] j).carrier) 0 o 0) = (1 : ℚ) :=
    DirectSum.of_eq_same _ _
  (lid_tmul_rat _ 1).trans ((congrArg (· * (1 : ℚ)) h).trans (mul_one 1))

/-- The coefficient of `s₀ ⊗ 1` in `s₁ ⊗ 1` is `0`. -/
theorem coeffZero_s₁ : coeffZero (s₁ ⊗ₜ[ℚ] o) = 0 :=
  have h : (show ℚ from DirectSum.of (fun j => (![E, E.shift 1] j).carrier) 1 o 0) = (0 : ℚ) :=
    DirectSum.of_eq_of_ne _ _ _ (by decide)
  (lid_tmul_rat _ 1).trans ((congrArg (· * (1 : ℚ)) h).trans (zero_mul 1))

/-- A vector with parts in two degrees: the projection of `S ⊠ E` onto degree `0` takes
`(s₀ + s₁) ⊗ 1` to its part `s₀ ⊗ 1`. -/
theorem boxProj_zero_value : boxProj S E 0 ((s₀ + s₁) ⊗ₜ[ℚ] o) = s₀ ⊗ₜ[ℚ] o := by
  rw [add_tmul, map_add, boxProj_tmul S E 0 s₀_mem one_mem_E_zero,
    boxProj_tmul S E 0 s₁_mem one_mem_E_zero, if_pos (by norm_num), if_neg (by norm_num),
    add_zero]

/-- The projection of `S ⊠ E` onto degree `1` takes `(s₀ + s₁) ⊗ 1` to its part `s₁ ⊗ 1`. -/
theorem boxProj_one_value : boxProj S E 1 ((s₀ + s₁) ⊗ₜ[ℚ] o) = s₁ ⊗ₜ[ℚ] o := by
  rw [add_tmul, map_add, boxProj_tmul S E 1 s₀_mem one_mem_E_zero,
    boxProj_tmul S E 1 s₁_mem one_mem_E_zero, if_neg (by norm_num), if_pos (by norm_num),
    zero_add]

/-- The projection of `S ⊠ E` onto degree `2` kills `(s₀ + s₁) ⊗ 1`. -/
theorem boxProj_two_value' : boxProj S E 2 ((s₀ + s₁) ⊗ₜ[ℚ] o) = 0 := by
  rw [add_tmul, map_add, boxProj_tmul S E 2 s₀_mem one_mem_E_zero,
    boxProj_tmul S E 2 s₁_mem one_mem_E_zero, if_neg (by norm_num), if_neg (by norm_num),
    add_zero]

/-- The two parts of `(s₀ + s₁) ⊗ 1` differ, so the projections onto the degrees `0` and `1`
are different maps, and neither is the identity: the coefficient of `s₀ ⊗ 1` is `1` in the part
of degree `0`, `0` in the part of degree `1`, and `1` in the vector itself. -/
theorem coeffZero_boxProj :
    coeffZero (boxProj S E 0 ((s₀ + s₁) ⊗ₜ[ℚ] o)) = 1 ∧
      coeffZero (boxProj S E 1 ((s₀ + s₁) ⊗ₜ[ℚ] o)) = 0 ∧
      coeffZero ((s₀ + s₁) ⊗ₜ[ℚ] o) = 1 := by
  rw [boxProj_zero_value, boxProj_one_value, add_tmul, map_add, coeffZero_s₀, coeffZero_s₁,
    add_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- The vector `(s₀ + s₁) ⊗ 1` of `S ⊠ E` is not homogeneous of degree `1`: its part of degree
`0` is not zero. -/
theorem add_tmul_not_mem_one :
    ((s₀ + s₁) ⊗ₜ[ℚ] o : S.carrier ⊗[ℚ] E.carrier) ∉ (S.boxProd E).grading 1 := by
  intro h
  have h1 := boxProj_apply_of_mem_of_ne S E (d := 0) (e := 1) (by norm_num) h
  have h2 := coeffZero_boxProj.1
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

end Empty

section Dot

/-- One strand, coloured by the vertex of `G₁`. -/
abbrev ν₁ : Fin 1 →₀ ℕ := Finsupp.single 0 1

open scoped DualNumber

/-- `R(i) → ℚ[ε]/(ε²)`: the idempotent `↦ 1`, the dot `↦ ε`. -/
def dotHom : G₁.KlrHull ℚ ν₁.degree →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun g => match g with
      | .idem _ => 1
      | .dot _ _ => ε
      | .cross _ _ => 0, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem j j' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [if_pos (Subsingleton.elim j j'), FreeAlgebra.lift_ι_apply, mul_one]
      | dot a j => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_one, one_mul]
      | dot_comm a b j => simp only [map_mul, FreeAlgebra.lift_ι_apply]
      | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | quad c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | far c _ _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | braid c _ _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | mixed c _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
    · exact absurd h (Set.notMem_empty _)⟩

/-- `dotHom` sends the idempotent to `1`. -/
theorem dotHom_idem (j : Fin ν₁.degree → Fin 1) : dotHom (Hull.gen _ _ ∅ (.idem j)) = 1 := by
  simp only [Hull.gen, dotHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `dotHom` sends the dot to `ε`. -/
theorem dotHom_dot (a : Fin ν₁.degree) (j : Fin ν₁.degree → Fin 1) :
    dotHom (Hull.gen _ _ ∅ (.dot a j)) = ε := by
  simp only [Hull.gen, dotHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `dotHom` sends `1_ν` to `1`. -/
theorem dotHom_klrUnit : dotHom (G₁.klrUnit ℚ ν₁) = 1 := by
  have hs : KLR.seq ν₁.degree ν₁ = {fun _ => 0} := by
    refine Set.ext fun j => ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    rintro rfl
    show Finset.univ.val.map (fun _ => (0 : Fin 1)) = Finsupp.toMultiset ν₁
    rw [Finsupp.toMultiset_single, one_nsmul, Multiset.map_const', Finset.card_val,
      Finset.card_univ, Fintype.card_fin, Finsupp.degree_single, Multiset.replicate_one]
  rw [SimpleGraph.klrUnit, hs, finsum_mem_singleton, dotHom_idem]

/-- The part of degree `d` of `ℚ[ε]/(ε²)`: `ℚ` in degree `0`, `ℚ ε` in degree `2`. -/
def dotGrading (d : ℤ) : Submodule ℚ (DualNumber ℚ) :=
  if d = 0 then LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ)
  else if d = 2 then LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap else ⊥

/-- The scalars `r` lie in degree `0`. -/
theorem inl_mem_dotGrading (r : ℚ) : (TrivSqZeroExt.inl r : DualNumber ℚ) ∈ dotGrading 0 := by
  rw [dotGrading, if_pos rfl]
  exact TrivSqZeroExt.snd_inl ℚ r

/-- The multiples `r ε` lie in degree `2`. -/
theorem inr_mem_dotGrading (r : ℚ) : (TrivSqZeroExt.inr r : DualNumber ℚ) ∈ dotGrading 2 := by
  rw [dotGrading, if_neg (by norm_num), if_pos rfl]
  exact TrivSqZeroExt.fst_inr ℚ r

/-- `ε` times a vector of degree `d` has degree `d + 2`. -/
theorem eps_mul_mem_dotGrading (d : ℤ) (x : DualNumber ℚ) (hx : x ∈ dotGrading d) :
    ε * x ∈ dotGrading (d + 2) := by
  have h0 : (ε * x).fst = 0 := by
    rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
  by_cases hd : d = 0
  · subst hd
    rw [dotGrading, if_neg (by norm_num), if_pos (by norm_num)]
    exact h0
  · have hx0 : x.fst = 0 := by
      rw [dotGrading, if_neg hd] at hx
      split_ifs at hx
      · exact hx
      · rw [(Submodule.mem_bot ℚ).1 hx]; rfl
    have h1 : ε * x = 0 := by
      refine TrivSqZeroExt.ext h0 ?_
      rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, hx0, zero_smul]
      simp
    rw [h1]
    exact Submodule.zero_mem _

/-- The grading of `ℚ[ε]/(ε²)` decomposes it. -/
theorem dotGrading_isInternal : DirectSum.IsInternal dotGrading := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_)
    (eq_top_iff.2 fun x _ => ?_)
  · by_cases hd : d = 0
    · subst hd
      have hle : (⨆ (e : ℤ) (_ : e ≠ 0), dotGrading e) ≤
          LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap := by
        refine iSup₂_le fun e he => ?_
        rw [dotGrading, if_neg he]
        split_ifs
        · exact le_rfl
        · exact bot_le
      rw [dotGrading, if_pos rfl] at hx
      exact TrivSqZeroExt.ext (hle hx') hx
    · by_cases hd2 : d = 2
      · subst hd2
        have hle : (⨆ (e : ℤ) (_ : e ≠ 2), dotGrading e) ≤
            LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ) := by
          refine iSup₂_le fun e he => ?_
          rw [dotGrading]
          split_ifs
          · exact le_rfl
          · exact bot_le
        rw [dotGrading, if_neg hd, if_pos rfl] at hx
        exact TrivSqZeroExt.ext hx (hle hx')
      · rw [dotGrading, if_neg hd, if_neg hd2] at hx
        exact (Submodule.mem_bot ℚ).1 hx
  · rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (inl_mem_dotGrading _))
      (Submodule.mem_iSup_of_mem 2 (inr_mem_dotGrading _))

/-- `D = ℚ[ε]/(ε²)` over `R(i)`, one strand: the dot acts by `ε`; `1` has degree `0` and `ε`
degree `2`. -/
def D : G₁.GradedKlrModule.{0} ℚ ν₁ :=
  letI : Module (G₁.KlrHull ℚ ν₁.degree) (DualNumber ℚ) := Module.compHom _ dotHom.toRingHom
  { carrier := DualNumber ℚ
    instModule := this
    instModuleK := inferInstance
    instTower := ⟨fun c a x => by
      show dotHom (c • a) * x = c • (dotHom a * x)
      rw [map_smul, smul_mul_assoc]⟩
    grading := dotGrading
    isInternal := dotGrading_isInternal
    gen_smul_mem := fun g d x hx => by
      cases g with
      | idem j =>
        show dotHom _ * x ∈ _
        rw [dotHom_idem, one_mul, show G₁.klrDegree (Gen.idem j) = 0 from rfl, add_zero]
        exact hx
      | dot a j =>
        show dotHom _ * x ∈ _
        rw [dotHom_dot, klrDegree_dot]
        exact eps_mul_mem_dotGrading d x hx
      | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
    klrUnit_smul := fun x => show dotHom (G₁.klrUnit ℚ ν₁) * x = x by
      rw [dotHom_klrUnit, one_mul] }

/-- The dot of the strand, the generator `x` of `R(i)`. -/
abbrev x₁ : G₁.KlrHull ℚ ν₁.degree :=
  Hull.gen _ _ ∅ (.dot ⟨0, by simp [Finsupp.degree_single]⟩ fun _ => 0)

/-- The vector `1` of `D`. -/
abbrev d₀ : D.carrier := (1 : DualNumber ℚ)

/-- The vector `ε` of `D`. -/
abbrev d₁ : D.carrier := (ε : DualNumber ℚ)

/-- In `D` the dot takes `1` to `ε`. -/
theorem dot_smul_d₀ : x₁ • d₀ = d₁ := by
  show dotHom x₁ * (1 : DualNumber ℚ) = ε
  rw [dotHom_dot, mul_one]

/-- In `D` the dot kills `ε`: it is nilpotent, and not zero. -/
theorem dot_smul_d₁ : x₁ • d₁ = 0 := by
  show dotHom x₁ * (ε : DualNumber ℚ) = 0
  rw [dotHom_dot, DualNumber.eps_mul_eps]

/-- The vector `1` of `D` has degree `0`. -/
theorem d₀_mem : d₀ ∈ D.grading 0 := inl_mem_dotGrading 1

/-- The vector `ε` of `D` has degree `2`, the degree of the dot. -/
theorem d₁_mem : d₁ ∈ D.grading 2 := inr_mem_dotGrading 1

/-- The dot of the left strand acts on the left factor of `D ⊠ D`:
`(x ⊗ 1_ν) • (1 ⊗ 1) = ε ⊗ 1`. -/
theorem dot_tmul_unit_smul :
    (show (D.boxProd D).carrier from
      (x₁ ⊗ₜ[ℚ] G₁.klrUnit ℚ ν₁) • (show (D.boxProd D).carrier from d₀ ⊗ₜ[ℚ] d₀)) =
      d₁ ⊗ₜ[ℚ] d₀ := by
  rw [boxProd_smul_tmul, D.klrUnit_smul, dot_smul_d₀]

/-- The dot of the right strand acts on the right factor of `D ⊠ D`:
`(1_ν ⊗ x) • (1 ⊗ 1) = 1 ⊗ ε`. -/
theorem unit_tmul_dot_smul :
    (show (D.boxProd D).carrier from
      (G₁.klrUnit ℚ ν₁ ⊗ₜ[ℚ] x₁) • (show (D.boxProd D).carrier from d₀ ⊗ₜ[ℚ] d₀)) =
      d₀ ⊗ₜ[ℚ] d₁ := by
  rw [boxProd_smul_tmul, D.klrUnit_smul, dot_smul_d₀]

/-- Both dots at once: `(x ⊗ x) • (1 ⊗ 1) = ε ⊗ ε`, with no sign. -/
theorem dot_tmul_dot_smul :
    (show (D.boxProd D).carrier from
      (x₁ ⊗ₜ[ℚ] x₁) • (show (D.boxProd D).carrier from d₀ ⊗ₜ[ℚ] d₀)) = d₁ ⊗ₜ[ℚ] d₁ := by
  rw [boxProd_smul_tmul, dot_smul_d₀]

/-- `(x ⊗ x)` kills `ε ⊗ 1`: the left dot is nilpotent on `D ⊠ D`. -/
theorem dot_tmul_dot_smul_d₁ :
    (show (D.boxProd D).carrier from
      (x₁ ⊗ₜ[ℚ] x₁) • (show (D.boxProd D).carrier from d₁ ⊗ₜ[ℚ] d₀)) = 0 := by
  rw [boxProd_smul_tmul, dot_smul_d₁, zero_tmul]
  rfl

/-- The functional on `D ⊗ D` that reads the coefficient of `ε ⊗ 1`. -/
def coeffDotLeft : D.carrier ⊗[ℚ] D.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ) (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap

/-- The functional on `D ⊗ D` that reads the coefficient of `ε ⊗ ε`. -/
def coeffDotBoth : D.carrier ⊗[ℚ] D.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ) (TrivSqZeroExt.sndHom ℚ ℚ)

/-- The functional on `D ⊗ D` that reads the coefficient of `1 ⊗ 1`. -/
def coeffOne : D.carrier ⊗[ℚ] D.carrier →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
      (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap

/-- The coefficient of `ε ⊗ 1` is `1` in `ε ⊗ 1` and `0` in `1 ⊗ ε`. -/
theorem coeffDotLeft_values :
    coeffDotLeft (d₁ ⊗ₜ[ℚ] d₀) = 1 ∧ coeffDotLeft (d₀ ⊗ₜ[ℚ] d₁) = 0 := by
  constructor
  · show TensorProduct.lid ℚ ℚ (((ε : DualNumber ℚ).snd) ⊗ₜ[ℚ] ((1 : DualNumber ℚ).fst)) = 1
    rw [DualNumber.snd_eps, TrivSqZeroExt.fst_one, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  · show TensorProduct.lid ℚ ℚ (((1 : DualNumber ℚ).snd) ⊗ₜ[ℚ] ((ε : DualNumber ℚ).fst)) = 0
    rw [DualNumber.fst_eps, TrivSqZeroExt.snd_one, TensorProduct.lid_tmul, smul_eq_mul, mul_zero]

/-- The two dots act differently on `D ⊠ D`: `ε ⊗ 1 ≠ 1 ⊗ ε`. -/
theorem d₁_tmul_d₀_ne : (d₁ ⊗ₜ[ℚ] d₀ : D.carrier ⊗[ℚ] D.carrier) ≠ d₀ ⊗ₜ[ℚ] d₁ := by
  intro h
  have h1 := coeffDotLeft_values.1
  rw [h, coeffDotLeft_values.2] at h1
  exact zero_ne_one h1

/-- `ε ⊗ ε` is not zero in `D ⊗ D`. -/
theorem d₁_tmul_d₁_ne_zero : (d₁ ⊗ₜ[ℚ] d₁ : D.carrier ⊗[ℚ] D.carrier) ≠ 0 := by
  intro h
  have h1 : coeffDotBoth (d₁ ⊗ₜ[ℚ] d₁) = 1 := by
    show TensorProduct.lid ℚ ℚ (((ε : DualNumber ℚ).snd) ⊗ₜ[ℚ] ((ε : DualNumber ℚ).snd)) = 1
    rw [DualNumber.snd_eps, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- `1 ⊗ 1` is not zero in `D ⊗ D`. -/
theorem d₀_tmul_d₀_ne_zero : (d₀ ⊗ₜ[ℚ] d₀ : D.carrier ⊗[ℚ] D.carrier) ≠ 0 := by
  intro h
  have h1 : coeffOne (d₀ ⊗ₜ[ℚ] d₀) = 1 := by
    show TensorProduct.lid ℚ ℚ (((1 : DualNumber ℚ).fst) ⊗ₜ[ℚ] ((1 : DualNumber ℚ).fst)) = 1
    rw [TrivSqZeroExt.fst_one, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Over `R(i) ⊗ R(i)` the vector `1 ⊗ 1` of `D ⊠ D` has degree `0 = 0 + 0`: the two strands
bring no shift of the grading. -/
theorem d₀_tmul_d₀_mem_zero :
    (d₀ ⊗ₜ[ℚ] d₀ : D.carrier ⊗[ℚ] D.carrier) ∈ (D.boxProd D).grading 0 :=
  tmul_mem_boxProd_grading D D (a := 0) (b := 0) d₀_mem d₀_mem

/-- The vector `ε ⊗ 1 = (x ⊗ 1_ν) • (1 ⊗ 1)` of `D ⊠ D` has degree `2`: the left dot raises the
degree by `2`. -/
theorem d₁_tmul_d₀_mem_two :
    (d₁ ⊗ₜ[ℚ] d₀ : D.carrier ⊗[ℚ] D.carrier) ∈ (D.boxProd D).grading 2 :=
  tmul_mem_boxProd_grading D D (a := 2) (b := 0) d₁_mem d₀_mem

/-- The vector `ε ⊗ ε = (x ⊗ x) • (1 ⊗ 1)` of `D ⊠ D` has degree `4 = 2 + 2`. -/
theorem d₁_tmul_d₁_mem_four :
    (d₁ ⊗ₜ[ℚ] d₁ : D.carrier ⊗[ℚ] D.carrier) ∈ (D.boxProd D).grading 4 :=
  tmul_mem_boxProd_grading D D (a := 2) (b := 2) d₁_mem d₁_mem

/-- The vector `ε ⊗ ε` of `D ⊠ D` has no degree other than `4`: not `2`, the degree of one
dot, and not `5`. -/
theorem d₁_tmul_d₁_not_mem {d : ℤ} (hd : d ≠ 4) :
    (d₁ ⊗ₜ[ℚ] d₁ : D.carrier ⊗[ℚ] D.carrier) ∉ (D.boxProd D).grading d :=
  fun h => d₁_tmul_d₁_ne_zero
    (Submodule.disjoint_def.1
      (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
        (D.boxProd D).isInternal).1.pairwiseDisjoint hd) _ h d₁_tmul_d₁_mem_four)

/-- `D ⊠ D` has dimension `4 = 2 · 2` over `ℚ`. -/
theorem finrank_boxProd_D : Module.finrank ℚ (D.boxProd D).carrier = 4 := by
  change Module.finrank ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = 4
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self]

end Dot

section Projective

universe uI uk

variable {I : Type uI} {G : SimpleGraph I} {k : Type uk} {ν ν' : I →₀ ℕ}

/-- The case of the source: over a field `k`, for finitely generated graded projective modules
`P` over `R(ν)` and `Q` over `R(ν′)`, the module `P ⊠ Q` is finitely generated over
`R(ν) ⊗ R(ν′)` and projective among the finitely generated graded modules. -/
theorem boxProd_finite_projective [Field k] (P : G.KlrPMod.{max uI uk} k ν)
    (Q : G.KlrPMod.{max uI uk} k ν') :
    Module.Finite (G.KlrPairHull k ν ν') (P.obj.obj.boxProd Q.obj.obj).carrier ∧
      Projective (boxProdMod P.obj Q.obj) :=
  ⟨boxProd_finite P.obj.property Q.obj.property, boxProd_projective P Q⟩

/-- `R(ν) ⊠ R(ν′)`, the product of the regular modules, is finitely generated and projective:
it is the regular module of `R(ν) ⊗ R(ν′)`. -/
theorem boxProd_regular_finite_projective [CommRing k] (ν ν' : I →₀ ℕ) :
    Module.Finite (G.KlrPairHull k ν ν')
        ((klrRegularModule G k ν).boxProd (klrRegularModule G k ν')).carrier ∧
      Projective (boxProdMod (klrRegularMod G k ν 0) (klrRegularMod G k ν' 0)) :=
  ⟨boxProd_finite (klrRegularModule_finite ν) (klrRegularModule_finite ν'),
    projective_boxProd_klrRegularMod ν ν' 0 0⟩

/-- Dots and crossings act on `R(ν) ⊠ R(ν′)`: for generators `g` of `R(ν)` and `g′` of `R(ν′)`
the element `g ⊗ g′` takes `1_ν ⊗ 1_ν′` to `g 1_ν ⊗ g′ 1_ν′`. -/
theorem gen_tmul_gen_smul_regular [CommRing k] (g : Gen I ν.degree) (g' : Gen I ν'.degree) :
    (show ((klrRegularModule G k ν).boxProd (klrRegularModule G k ν')).carrier from
      ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ[k]
        (Hull.gen _ _ ∅ g' : G.KlrHull k ν'.degree)) •
        (show ((klrRegularModule G k ν).boxProd (klrRegularModule G k ν')).carrier from
          (klrRegularGen G k ν : (klrRegularModule G k ν).carrier) ⊗ₜ[k]
            (klrRegularGen G k ν' : (klrRegularModule G k ν').carrier))) =
      ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) •
          (klrRegularGen G k ν : (klrRegularModule G k ν).carrier)) ⊗ₜ[k]
        ((Hull.gen _ _ ∅ g' : G.KlrHull k ν'.degree) •
          (klrRegularGen G k ν' : (klrRegularModule G k ν').carrier)) :=
  boxProd_smul_tmul _ _ _ _ _ _

/-- The vector `g 1_ν ⊗ g′ 1_ν′` of `R(ν) ⊠ R(ν′)` has the degree `deg g + deg g′`: a dot on
either side raises the degree by `2`. -/
theorem gen_tmul_gen_regular_mem [CommRing k] (g : Gen I ν.degree) (g' : Gen I ν'.degree) :
    (((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) •
          (klrRegularGen G k ν : (klrRegularModule G k ν).carrier)) ⊗ₜ[k]
        ((Hull.gen _ _ ∅ g' : G.KlrHull k ν'.degree) •
          (klrRegularGen G k ν' : (klrRegularModule G k ν').carrier)) :
      (klrRegularModule G k ν).carrier ⊗[k] (klrRegularModule G k ν').carrier) ∈
      ((klrRegularModule G k ν).boxProd (klrRegularModule G k ν')).grading
        (G.klrDegree g + G.klrDegree g') := by
  have hu : ∀ μ : I →₀ ℕ, (klrRegularGen G k μ : (klrRegularModule G k μ).carrier) ∈
      (klrRegularModule G k μ).grading 0 := fun μ =>
    mem_klrRegularPart.2 klrUnit_mem_klrGradedPart
  have h := tmul_mem_boxProd_grading (klrRegularModule G k ν) (klrRegularModule G k ν')
    ((klrRegularModule G k ν).gen_smul_mem g 0 _ (hu ν))
    ((klrRegularModule G k ν').gen_smul_mem g' 0 _ (hu ν'))
  rwa [zero_add, zero_add] at h

end Projective

end SimpleGraph.GradedKlrModule.BoxProdTests

end
