import Canon.Skein.Planar.GroupIndexed
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Group

noncomputable section

namespace PlanarAlgebra.GroupIndexedSanity

open PlanarAlgebra

/-- The generator `x = ofAdd 1` of `Multiplicative ℤ`. -/
abbrev x : Multiplicative ℤ := Multiplicative.ofAdd 1

/-- The labels `0 ↦ 1`, `1 ↦ x`. -/
def tilde₂ : Fin 2 → Multiplicative ℤ := ![1, x]

/-- The constant labels `0 ↦ x` on one letter. -/
def tilde₁ : Fin 1 → Multiplicative ℤ := fun _ => x

lemma x_ne_one : x ≠ 1 := by simp [x]

/-- `φ ∘ alt` on a word is the alternating product of its letters' images. -/
lemma lift_alternatingProd {Δ G : Type*} [Group G] (ψ : Δ → G) : ∀ l : List Δ,
    FreeGroup.lift ψ (FreeMonoid.ofList l).alternatingProd = (l.map ψ).alternatingProd
  | [] => by simp [FreeMonoid.alternatingProd]
  | [a] => by simp [FreeMonoid.alternatingProd]
  | a :: b :: l => by
    have h := lift_alternatingProd ψ l
    simp only [FreeMonoid.alternatingProd, FreeMonoid.toList_ofList, List.map_cons,
      List.alternatingProd_cons_cons', map_mul, map_inv, FreeGroup.lift_apply_of] at h ⊢
    rw [h]

/-- Right multiplication of every letter by `g` does not change an even alternating product. -/
lemma alternatingProd_map_mul_right {Δ G : Type*} [Group G] (ψ : Δ → G) (g : G) :
    ∀ l : List Δ, Even l.length →
      (l.map fun a => ψ a * g).alternatingProd = (l.map ψ).alternatingProd
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: l, h => by
    have h' : Even l.length := by
      rw [List.length_cons, List.length_cons] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m - 1, by omega⟩
    simp only [List.map_cons, List.alternatingProd_cons_cons',
      alternatingProd_map_mul_right ψ g l h']
    group

/-- The basic tensor of the symbol `(0 / 1)` (top `0`, bottom `1`) has entry `1` at that symbol
and `0` at the transposed symbol `(1 / 0)`.
Catalogue: qt-not-basic-tensors-and-boundary-words. -/
theorem basicTensor_boxLabelling :
    basicTensor ℚ (boxLabelling ![(0 : Fin 2)] ![1]) (boxLabelling ![0] ![1]) = 1 ∧
      basicTensor ℚ (boxLabelling ![(0 : Fin 2)] ![1]) (boxLabelling ![1] ![0]) = 0 := by
  refine ⟨by simp [basicTensor], ?_⟩
  simp only [basicTensor, Pi.single_apply]
  rw [if_neg]
  intro h
  have := congrFun h 0
  simp [boxLabelling] at this

/-- Jones's boundary word: the symbol with top row `0 1` and bottom row `2 3` has
`∂T = γ₁γ₂δ₂δ₁ = 0 1 3 2`.
Catalogue: qt-not-basic-tensors-and-boundary-words. -/
theorem boundaryWord_boxLabelling :
    boundaryWord (boxLabelling ![(0 : Fin 4), 1] ![2, 3]) = FreeMonoid.ofList [0, 1, 3, 2] :=
  rfl

/-- `∂⁺T` of the symbol with top row `0 1` and bottom row `2 3` is the top row `0 1`.
Catalogue: qt-not-basic-tensors-and-boundary-words. -/
theorem topWord_boxLabelling :
    topWord (boxLabelling ![(0 : Fin 4), 1] ![2, 3]) = FreeMonoid.ofList [0, 1] :=
  rfl

/-- The degenerate `0`-box: its boundary word is the empty word `1`, and its basic tensor is the
unit `1` of `P_0^⊗ = K` (the constant function `1` on the one labelling of no marks).
Catalogue: qt-not-basic-tensors-and-boundary-words. -/
theorem boundaryWord_basicTensor_zero (K : Type*) [Field K] {Δ : Type*} [DecidableEq Δ] :
    boundaryWord (k := 0) (Fin.elim0 : Fin 0 → Δ) = 1 ∧
      basicTensor K (k := 0) (Fin.elim0 : Fin 0 → Δ) = fun _ => 1 := by
  refine ⟨rfl, funext fun g => ?_⟩
  rw [basicTensor, show g = Fin.elim0 from funext fun i => absurd i.isLt (by simp),
    Pi.single_eq_same]

/-- `alt(abc) = a b⁻¹ c` (odd length: last sign `+`).
Catalogue: qt-def-the-alternating-product-map-alt-s-f. -/
theorem alternatingProd_three {α : Type*} (a b c : α) :
    (FreeMonoid.ofList [a, b, c]).alternatingProd =
      FreeGroup.of a * (FreeGroup.of b)⁻¹ * FreeGroup.of c := by
  simp [FreeMonoid.alternatingProd, List.alternatingProd_cons_cons']

/-- `alt(abcd) = a b⁻¹ c d⁻¹` (even length: last sign `-`), and `alt` of the empty word is `1`.
Catalogue: qt-def-the-alternating-product-map-alt-s-f. -/
theorem alternatingProd_four {α : Type*} (a b c d : α) :
    (FreeMonoid.ofList [a, b, c, d]).alternatingProd =
      FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of c * (FreeGroup.of d)⁻¹) ∧
    (FreeMonoid.ofList ([] : List α)).alternatingProd = 1 := by
  simp [FreeMonoid.alternatingProd, List.alternatingProd_cons_cons']

/-- A basic tensor lies in `P_k^{Γ,Δ}` exactly when `φ(alt(∂T)) = 1`.
Catalogue: qt-def-the-group-indexed-planar-algebra-p. -/
theorem basicTensor_mem_groupIndexed_iff (K : Type*) [Field K] {Δ Γ : Type*} [Group Γ]
    [DecidableEq Δ] (tilde : Δ → Γ) {k : ℕ} (f : Fin (2 * k) → Δ) :
    basicTensor K f ∈ groupIndexed K tilde k ↔
      FreeGroup.lift tilde (boundaryWord f).alternatingProd = 1 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨f, h, rfl⟩⟩
  by_contra hf
  have hle : groupIndexed K tilde k ≤
      LinearMap.ker (LinearMap.proj f : Tensor K Δ k →ₗ[K] K) := by
    rw [groupIndexed, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hfg : f ≠ g := by rintro rfl; exact hf hg
    simp [basicTensor, hfg]
  have := hle h
  simp [basicTensor] at this

/-- For the trivial group, `P_k^{Γ,Δ} = P_k^⊗` (`Δ` finite).
Catalogue: qt-def-the-group-indexed-planar-algebra-p. -/
theorem groupIndexed_subsingleton (K : Type*) [Field K] {Δ Γ : Type*} [Group Γ] [Subsingleton Γ]
    [Fintype Δ] [DecidableEq Δ] (tilde : Δ → Γ) (k : ℕ) : groupIndexed K tilde k = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K (Fin (2 * k) → Δ)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨f, Subsingleton.elim _ _, by rw [Pi.basisFun_apply]; rfl⟩

/-- For `δ̃ = (1, x)`: `(1 / 1)` is in `P_1^{Γ,Δ}` (`alt = x x⁻¹`), `(1 / 0)` is not (`alt = x`).
Catalogue: qt-def-the-group-indexed-planar-algebra-p. -/
theorem groupIndexed_tilde₂ :
    basicTensor ℚ (boxLabelling ![(1 : Fin 2)] ![1]) ∈ groupIndexed ℚ tilde₂ 1 ∧
      basicTensor ℚ (boxLabelling ![(1 : Fin 2)] ![0]) ∉ groupIndexed ℚ tilde₂ 1 := by
  rw [basicTensor_mem_groupIndexed_iff, basicTensor_mem_groupIndexed_iff,
    show boundaryWord (boxLabelling ![(1 : Fin 2)] ![1]) = FreeMonoid.ofList [1, 1] from rfl,
    show boundaryWord (boxLabelling ![(1 : Fin 2)] ![0]) = FreeMonoid.ofList [1, 0] from rfl,
    lift_alternatingProd, lift_alternatingProd]
  simp [tilde₂]

/-- `x ∈ G` for `δ̃ = (1, x)`: the `2`-box `(1 0 / 1 0)` has `∂T = 1 0 0 1`, `φ(alt ∂T) = 1`,
and `φ(alt ∂⁺T) = x`.
Catalogue: qt-def-the-groups-g-and-g-of-alt-images-of-boundary-words. -/
theorem x_mem_evenTopImages : x ∈ evenTopImages tilde₂ := by
  refine ⟨1, boxLabelling ![(1 : Fin 2), 0] ![1, 0], ?_, ?_⟩
  · rw [show boundaryWord (boxLabelling ![(1 : Fin 2), 0] ![1, 0]) =
      FreeMonoid.ofList [1, 0, 0, 1] from rfl, lift_alternatingProd]
    simp [tilde₂]
  · rw [show topWord (boxLabelling ![(1 : Fin 2), 0] ![1, 0]) =
      FreeMonoid.ofList [1, 0] from rfl, lift_alternatingProd]
    simp [tilde₂]

lemma alternatingProd_replicate {G : Type*} [Group G] (g : G) (k : ℕ) :
    (List.replicate (2 * k) g).alternatingProd = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.alternatingProd_cons_cons', ih]
    simp

/-- `G ≠ G′` without `e`: for the constant labels `δ̃ = x` on one letter, `x ∉ G` (every even
alternating word is `1`) but `x ∈ G′` (the `1`-box `(0 / 0)`).
Catalogue: qt-def-the-groups-g-and-g-of-alt-images-of-boundary-words. -/
theorem x_not_mem_evenTopImages : x ∉ evenTopImages tilde₁ ∧ x ∈ topImages tilde₁ := by
  refine ⟨?_, 1, fun _ => 0, ?_, ?_⟩
  · rintro ⟨k, f, -, hf⟩
    rw [topWord, lift_alternatingProd, List.map_ofFn] at hf
    have : (tilde₁ ∘ fun i : Fin (2 * k) => f ⟨i, by omega⟩) = fun _ => x := rfl
    rw [this, List.ofFn_const, alternatingProd_replicate] at hf
    exact x_ne_one hf.symm
  · rw [boundaryWord, lift_alternatingProd]
    simp [tilde₁]
  · rw [topWord, lift_alternatingProd]
    simp [tilde₁]

/-- `G ⊆ G′`: a `2k`-box is a box.
Catalogue: qt-def-the-groups-g-and-g-of-alt-images-of-boundary-words. -/
theorem evenTopImages_subset {Δ Γ : Type*} [Group Γ] (tilde : Δ → Γ) :
    evenTopImages tilde ⊆ topImages tilde := by
  rintro g ⟨k, f, h₁, h₂⟩
  exact ⟨2 * k, f, h₁, h₂⟩

/-- After normalisation `e ↦ 1`.
Catalogue: qt-not-the-convention-e. -/
theorem normalizeLabels_self {Δ Γ : Type*} [Group Γ] (tilde : Δ → Γ) (e : Δ) :
    normalizeLabels tilde e e = 1 :=
  mul_inv_cancel _

/-- Normalisation does not change `φ(alt(∂T))` of any basic tensor (Γ need not be abelian).
Catalogue: qt-not-the-convention-e. -/
theorem lift_normalizeLabels {Δ Γ : Type*} [Group Γ] (tilde : Δ → Γ) (e : Δ) {k : ℕ}
    (f : Fin (2 * k) → Δ) :
    FreeGroup.lift (normalizeLabels tilde e) (boundaryWord f).alternatingProd =
      FreeGroup.lift tilde (boundaryWord f).alternatingProd := by
  rw [boundaryWord, lift_alternatingProd, lift_alternatingProd]
  exact alternatingProd_map_mul_right tilde _ _ (by rw [List.length_ofFn]; exact even_two_mul k)

/-- Jones: the basic tensors of `P^{Γ,Δ}` are unchanged by the normalisation.
Catalogue: qt-not-the-convention-e. -/
theorem groupIndexed_normalizeLabels (K : Type*) [Field K] {Δ Γ : Type*} [Group Γ]
    [DecidableEq Δ] (tilde : Δ → Γ) (e : Δ) (k : ℕ) :
    groupIndexed K (normalizeLabels tilde e) k = groupIndexed K tilde k := by
  simp only [groupIndexed, lift_normalizeLabels]

/-- `μ(e) = 1` and `μ(δ) = δ` for `δ ≠ e`.
Catalogue: qt-con-the-map-f-f-e. -/
theorem deleteGenerator_of {α : Type*} [DecidableEq α] (e a : α) (h : a ≠ e) :
    FreeGroup.deleteGenerator e (FreeGroup.of e) = 1 ∧
      FreeGroup.deleteGenerator e (FreeGroup.of a) = FreeGroup.of ⟨a, h⟩ := by
  simp [FreeGroup.deleteGenerator, h]

/-- `μ` retracts the inclusion `F(Δ \ {e}) → F(Δ)`: `μ(w) = w` for every word `w` avoiding `e`.
Catalogue: qt-con-the-map-f-f-e. -/
theorem deleteGenerator_map_val {α : Type*} [DecidableEq α] (e : α)
    (w : FreeGroup {a // a ≠ e}) :
    FreeGroup.deleteGenerator e (FreeGroup.map Subtype.val w) = w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a => simp [FreeGroup.deleteGenerator, a.2]
  | inv_of a _ => simp [FreeGroup.deleteGenerator, a.2]
  | mul x y hx hy => simp [hx, hy]

/-- `γ = 1` in `F(Fin 3 \ {0})`. -/
abbrev γ : FreeGroup {a : Fin 3 // a ≠ 0} := FreeGroup.of ⟨1, by decide⟩
/-- `δ = 2` in `F(Fin 3 \ {0})`. -/
abbrev δ : FreeGroup {a : Fin 3 // a ≠ 0} := FreeGroup.of ⟨2, by decide⟩

/-- Jones's example: the `4`-box `(γ e δ e / e δ γ δ)` represents `γδ²γ⁻¹δ` (`e = 0`).
Catalogue: qt-con-a-box-representing-a-relator. -/
theorem jones_relatorBox : Nonempty (RelatorBox (0 : Fin 3) (γ * δ ^ 2 * γ⁻¹ * δ)) := by
  refine ⟨⟨4, boxLabelling ![1, 0, 2, 0] ![0, 2, 1, 2], ?_⟩⟩
  rw [show boundaryWord (boxLabelling ![(1 : Fin 3), 0, 2, 0] ![0, 2, 1, 2]) =
    FreeMonoid.ofList [1, 0, 2, 0, 2, 1, 2, 0] from rfl, FreeGroup.deleteGenerator,
    lift_alternatingProd]
  simp [γ, δ, List.alternatingProd_cons_cons']
  simp only [sq, mul_assoc]

/-- The empty `0`-box represents the trivial word.
Catalogue: qt-con-a-box-representing-a-relator. -/
theorem relatorBox_one {Δ : Type*} [DecidableEq Δ] (e : Δ) : Nonempty (RelatorBox e 1) :=
  ⟨⟨0, Fin.elim0, by simp [boundaryWord, FreeMonoid.alternatingProd]⟩⟩

section Generated

variable (K : Type*) [Field K] {Δ : Type*} [Fintype Δ]

/-- The generators lie in the planar subalgebra they generate.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem mem_tensorGenerated_of_mem (S : Set (Σ j, Tensor K Δ j)) {v : Σ j, Tensor K Δ j}
    (hv : v ∈ S) : v.2 ∈ tensorGenerated K S v.1 := by
  simp only [tensorGenerated, Submodule.mem_iInf]
  exact fun C hS _ => hS v hv

/-- The generated subalgebra is closed under every planar contraction.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem tensorContraction_mem_tensorGenerated (S : Set (Σ j, Tensor K Δ j)) (T : PlanarTangle)
    (x : ∀ i : Fin T.diagram.n, Tensor K Δ (T.diagram.colour i.succ))
    (hx : ∀ i, x i ∈ tensorGenerated K S _) :
    tensorContraction T x ∈ tensorGenerated K S _ := by
  simp only [tensorGenerated, Submodule.mem_iInf] at hx ⊢
  exact fun C hS hT => hT T x fun i => hx i C hS hT

/-- It is the least such family.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem tensorGenerated_le (S : Set (Σ j, Tensor K Δ j)) (C : ∀ j, Submodule K (Tensor K Δ j))
    (hS : ∀ v ∈ S, v.2 ∈ C v.1)
    (hT : ∀ (T : PlanarTangle) (x : ∀ i : Fin T.diagram.n, Tensor K Δ (T.diagram.colour i.succ)),
      (∀ i, x i ∈ C _) → tensorContraction T x ∈ C _) (k : ℕ) :
    tensorGenerated K S k ≤ C k := by
  intro v hv
  simp only [tensorGenerated, Submodule.mem_iInf] at hv
  exact hv C hS hT

variable [DecidableEq Δ] (e : Δ) {ι : Type*} (r : ι → FreeGroup {δ // δ ≠ e})
  (box : ∀ i, RelatorBox e (r i)) (boxInv : ∀ i, RelatorBox e (r i)⁻¹)

/-- The diagonal boxes and the boxes of `rᵢ` and `rᵢ⁻¹` lie in `R`.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem generators_mem_relatorSubalgebra (d : Δ) (i : ι) :
    basicTensor K (fun _ : Fin (2 * 1) => d) ∈ relatorSubalgebra K e r box boxInv 1 ∧
      basicTensor K (box i).labels ∈ relatorSubalgebra K e r box boxInv (box i).k ∧
      basicTensor K (boxInv i).labels ∈ relatorSubalgebra K e r box boxInv (boxInv i).k :=
  ⟨mem_tensorGenerated_of_mem K _ (v := ⟨1, _⟩) (Or.inl (Or.inl ⟨d, rfl⟩)),
    mem_tensorGenerated_of_mem K _ (v := ⟨_, _⟩) (Or.inl (Or.inr ⟨i, rfl⟩)),
    mem_tensorGenerated_of_mem K _ (v := ⟨_, _⟩) (Or.inr ⟨i, rfl⟩)⟩

/-- `H` contains every relator and its inverse.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem relator_mem_relatorWords (i : ι) :
    r i ∈ relatorWords K e r box boxInv ∧ (r i)⁻¹ ∈ relatorWords K e r box boxInv :=
  ⟨⟨_, _, (generators_mem_relatorSubalgebra K e r box boxInv e i).2.1, (box i).represents⟩,
    ⟨_, _, (generators_mem_relatorSubalgebra K e r box boxInv e i).2.2,
      (boxInv i).represents⟩⟩

/-- `1 ∈ H`: the diagonal box `δ` has `μ(alt(δδ)) = 1`.
Catalogue: qt-def-the-planar-subalgebra-r-and-the-subgroup-h. -/
theorem one_mem_relatorWords (d : Δ) : 1 ∈ relatorWords K e r box boxInv := by
  refine ⟨1, fun _ => d, mem_tensorGenerated_of_mem K _ (v := ⟨1, _⟩)
    (Or.inl (Or.inl ⟨d, rfl⟩)), ?_⟩
  rw [show boundaryWord (fun _ : Fin (2 * 1) => d) = FreeMonoid.ofList [d, d] from rfl]
  simp [FreeMonoid.alternatingProd, List.alternatingProd_cons_cons']

end Generated

end PlanarAlgebra.GroupIndexedSanity
