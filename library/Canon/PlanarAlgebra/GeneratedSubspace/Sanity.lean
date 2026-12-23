/-
Tests for generated planar subalgebras.
-/
import Canon.PlanarAlgebra.GeneratedSubspace
import Canon.PlanarAlgebra.Basic.Sanity
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.GeneratedSubspace
import Canon.Lemmas.PlanarAlgebra.ColourPermutation
import Canon.Lemmas.PlanarAlgebra.TensorPresentation

/-!
# Tests for generated planar subalgebras

The generated subspaces are the least family with the generators that is closed under all
tangles, so that generating twice adds nothing and a larger set generates more; all elements
generate everything, and when boxes present their labels the subspaces are closed under products
and under adding a string.  In the planar algebra of tensors on two colours the empty set
generates the cup above a cap, which is not zero, but no element that distinguishes the colours,
while a set with such an element generates it.
-/

namespace PlanarAlgebraB.GeneratedSubspaceSanity

open WordCalc

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The generators are generated. -/
theorem subset_generated (Φ : Presentation K L P incl) (S : ∀ j, Set (P j)) (k : ℕ) :
    S k ⊆ Φ.generatedSubspace S k :=
  fun _ hx => (Submodule.mem_iInf _).2 fun V => V.2.1 k hx

/-- A larger set of labels generates more. -/
theorem mono (Φ : Presentation K L P incl) {S S' : ∀ j, Set (P j)} (h : ∀ j, S j ⊆ S' j)
    (k : ℕ) : Φ.generatedSubspace S k ≤ Φ.generatedSubspace S' k :=
  fun _ hx => (Submodule.mem_iInf _).2 fun V =>
    (Submodule.mem_iInf _).1 hx ⟨V.1, fun j => (h j).trans (V.2.1 j), V.2.2⟩

/-- The planar operations on elements are one presentation: it exists, and only one gives the box
labelled `x` the value `x` and extends the presentation. -/
theorem exists_unique_operations (Φ : Presentation K L P incl) :
    ∃ Ψ : Presentation K P P incl,
      ((∀ j x, Ψ.toFun j (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
        ∀ j (T : TangleB L false j j), Φ.toFun j (MonoidAlgebra.of K _ T) =
          Ψ.toFun j (MonoidAlgebra.of K _ (TangleB.relabel
            (fun i l => Φ.toFun i (MonoidAlgebra.of K _ (TangleB.box l))) T))) ∧
      ∀ S : ∀ j, Set (P j), ∀ k, Φ.generatedSubspace S k = Ψ.generatedSubspace S k := by
  obtain ⟨Ψ, hbox, hΨ⟩ := Φ.exists_selfLabelled
  refine ⟨Ψ, ⟨hbox, hΨ⟩, fun S k => le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le ⟨fun j => Ψ.generatedSubspace S j,
      (Ψ.isLeast_generatedSubspace hbox S).1.1, fun Ψ' hbox' hΨ' l T => by
        rw [Φ.selfLabelled_unique hbox hΨ hbox' hΨ' l]
        exact (Ψ.isLeast_generatedSubspace hbox S).1.2 l T⟩ le_rfl
  · refine le_iInf fun V => ?_
    exact (Ψ.isLeast_generatedSubspace hbox S).2 ⟨V.2.1, V.2.2 Ψ hbox hΨ⟩ k

/-- In a presentation on any labels the values of the boxes on the labels generate every
level. -/
theorem range_box_eq_top (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.generatedSubspace
      (fun j => Set.range fun l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) k = ⊤ := by
  obtain ⟨Ψ, ⟨hbox, hΨ⟩, h⟩ := exists_unique_operations Φ
  refine eq_top_iff.2 ?_
  rintro x -
  rw [h, Ψ.generatedSubspace_eq_tangleSpan hbox]
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  induction y using MonoidAlgebra.induction_on with
  | of T =>
    rw [hΨ]
    refine Submodule.subset_span ⟨T.relabel fun j l => ⟨_, l, rfl⟩, ?_⟩
    beta_reduce
    rw [TangleB.relabel_relabel]
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The generated subspaces are closed under products. -/
theorem mul_mem (Φ : Presentation K P P incl)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) (S : ∀ j, Set (P j)) {k : ℕ} {x y : P k}
    (hx : x ∈ Φ.generatedSubspace S k) (hy : y ∈ Φ.generatedSubspace S k) :
    x * y ∈ Φ.generatedSubspace S k := by
  rw [Φ.generatedSubspace_eq_tangleSpan hbox] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hx
      obtain ⟨T', rfl⟩ := hy
      refine Submodule.subset_span ⟨T * T', ?_⟩
      simp only [TangleB.relabel_mul, map_mul]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The generated subspaces are closed under adding a string. -/
theorem incl_mem (Φ : Presentation K P P incl)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) (S : ∀ j, Set (P j)) {k : ℕ} {x : P k}
    (hx : x ∈ Φ.generatedSubspace S k) : incl k x ∈ Φ.generatedSubspace S (k + 1) := by
  rw [Φ.generatedSubspace_eq_tangleSpan hbox] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w⟩, rfl⟩ := hx
    exact Submodule.subset_span ⟨(TangleB.ofWord w.1 w.2).addStrand,
      Φ.map_addStrand k (TangleB.relabel (fun _ => Subtype.val) (TangleB.ofWord w.1 w.2))⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- All elements generate every level. -/
theorem univ_eq_top (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.generatedSubspace (fun _ => Set.univ) k = ⊤ :=
  eq_top_iff.2 fun _ _ => subset_generated Φ _ k (Set.mem_univ _)

/-- The generated subspaces are the least family of subspaces that contains the set and is closed
under all tangles labelled by its elements. -/
theorem isLeast_closed (Φ : Presentation K P P incl)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) (S : ∀ j, Set (P j)) :
    IsLeast {V : ∀ j, Submodule K (P j) | (∀ j, S j ⊆ V j) ∧
      ∀ (k : ℕ) (T : TangleB (fun j => V j) false k k),
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Subtype.val) T)) ∈ V k}
      fun j => Φ.generatedSubspace S j :=
  Φ.isLeast_generatedSubspace hbox S

/-- When boxes present their labels the generated subspaces are the spans of the values of the
tangles on the set. -/
theorem eq_span_values (Φ : Presentation K P P incl)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) (S : ∀ j, Set (P j))
    (k : ℕ) : Φ.generatedSubspace S k =
      Submodule.span K (Set.range fun T : TangleB (fun j => S j) false k k =>
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Subtype.val) T))) :=
  Φ.generatedSubspace_eq_tangleSpan hbox S k

/-- Generating twice generates nothing new. -/
theorem generated_generated (Φ : Presentation K L P incl) (S : ∀ j, Set (P j)) (k : ℕ) :
    Φ.generatedSubspace (fun j => (Φ.generatedSubspace S j : Set (P j))) k =
      Φ.generatedSubspace S k :=
  le_antisymm
    (le_iInf fun V => iInf_le_of_le
      ⟨V.1, fun j => SetLike.coe_subset_coe.2 (iInf_le _ V), V.2.2⟩ le_rfl)
    (mono Φ (fun j => subset_generated Φ S j) k)

/-- The matrix unit at the colour `true` on one point. -/
noncomputable abbrev unitTrue : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℚ :=
  Matrix.single (fun _ => true) (fun _ => true) 1

/-- A box of the planar algebra of tensors presents its label. -/
theorem ofTensor_box (k : ℕ) (x : Matrix (Fin k → Bool) (Fin k → Bool) ℚ) :
    (Presentation.ofTensor ℚ Bool).toFun k (MonoidAlgebra.of ℚ _ (TangleB.box x)) = x := by
  rw [Presentation.ofTensor_toFun_of]
  exact Tensor.eval_box (fun _ x => x) x

/-- A cup above a cap in the planar algebra of tensors on two colours is generated by the empty
set, and it is not zero. -/
theorem exists_ne_zero_mem_empty :
    ∃ x ∈ (Presentation.ofTensor ℚ Bool).generatedSubspace (fun _ => ∅) 2,
      x ≠ 0 ∧ x = (Presentation.ofTensor ℚ Bool).toFun 2 (MonoidAlgebra.of ℚ _
        (TangleB.ofWord [Slice.cup 0, Slice.cap 0] (valid_cup_cap false le_rfl))) := by
  refine ⟨_, ?_, ?_, rfl⟩
  · refine Presentation.tangleSpan_le_generatedSubspace _ ofTensor_box _ _ (Submodule.subset_span
      ⟨TangleB.ofWord [Slice.cup 0, Slice.cap 0] (valid_cup_cap false le_rfl), ?_⟩)
    beta_reduce
    rw [TangleB.relabel_ofWord]
    rfl
  intro h
  rw [Presentation.ofTensor_toFun_of, Tensor.eval_ofWord] at h
  have h1 := congrFun (congrFun h fun _ => true) fun _ => true
  simp [toMat_apply, Slice.relabel, wordOp_cons, wordOp_nil, Slice.cup, Slice.cap] at h1
  simp only [sliceOp, WordCalc.kindBot, kindOp] at h1
  simp [locAt_wd, capOp_wd_pair, cupOp, pairElt, wd_nil] at h1
  rw [← wd_nil, locAt_wd] at h1
  simp [cf_wd, cf_add, wd_nil] at h1

/-- The empty set generates no element that tells the two colours apart. -/
theorem unitTrue_not_mem :
    unitTrue ∉ (Presentation.ofTensor ℚ Bool).generatedSubspace (fun _ => ∅) 1 := by
  intro h
  rw [Presentation.generatedSubspace_eq_tangleSpan _ ofTensor_box] at h
  have key : ∀ M ∈ (Presentation.ofTensor ℚ Bool).tangleSpan (fun _ => ∅) 1, ∀ α β,
      M (Equiv.swap false true ∘ α) (Equiv.swap false true ∘ β) = M α β := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨⟨w⟩, rfl⟩ := hM
      intro α β
      show (Presentation.ofTensor ℚ Bool).toFun 1 (MonoidAlgebra.of ℚ _
        (TangleB.relabel (fun _ => Subtype.val) (TangleB.ofWord w.1 w.2))) _ _ =
          (Presentation.ofTensor ℚ Bool).toFun 1 (MonoidAlgebra.of ℚ _
            (TangleB.relabel (fun _ => Subtype.val) (TangleB.ofWord w.1 w.2))) α β
      rw [TangleB.relabel_ofWord, Presentation.ofTensor_toFun_of, Tensor.eval_ofWord]
      refine toMat_wordOp_perm _ _ (fun i k y hy => ?_) α β
      obtain ⟨⟨i', (b | ⟨j, z⟩)⟩, -, he⟩ := List.mem_map.1 hy
      · cases he
      · exact z.2.elim
    | zero => intros; rfl
    | add a b _ _ ha hb => intro α β; simp [ha α β, hb α β]
    | smul c a _ ha => intro α β; simp [ha α β]
  have h1 := key _ h (fun _ => false) (fun _ => false)
  simp [Function.comp_def, unitTrue, funext_iff] at h1

/-- A set that holds the matrix unit at one colour generates it. -/
theorem unitTrue_mem :
    unitTrue ∈ (Presentation.ofTensor ℚ Bool).generatedSubspace (fun _ => Set.univ) 1 :=
  subset_generated _ _ 1 (Set.mem_univ _)

end PlanarAlgebraB.GeneratedSubspaceSanity
