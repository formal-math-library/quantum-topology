/-
Families of systems that are loose at both ends.
-/
import Canon.Trisection.Proofs.Loose.General
import Canon.Trisection.Proofs.Loose.Isotopy
import Canon.Trisection.Proofs.Loose.Value

/-!
# Isotopies of all three colours

Two loose systems joined by a smooth family of curves, disjoint in each colour, have related
markings and one value.  Curves of different colours may meet in any way during the family.

## Main results

* `HandleCalculus.markingsRelated_of_families`.
* `HandleCalculus.HasLooseValue.of_families`.
-/

open Set Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F}

/-- Loose systems, one colour of the second of which is the end of a family moved by an isotopy of
the surface, have related markings. -/
theorem markingsRelated_moved (o : ManifoldOrientation (𝓡 2) F) {c : Fin 3}
    (hl : IsLooseSystem col γ) (hl' : IsLooseSystem col γ') {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hφ : IsCompactlyIsotopicToId (𝓡 2) φ) {B : ℝ → I → SimpleClosedCurve (𝓡 2) F}
    (hB : ∀ i, col i = c → ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => B z.1 i z.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, col i = c → col j = c → i ≠ j →
      Disjoint (B s i).range (B s j).range)
    (h0 : ∀ i, col i = c → B 0 i = γ i)
    (h1 : ∀ i, col i = c → γ' i = (B 1 i).mapDiffeomorph φ)
    (hne : ∀ i, col i ≠ c → γ' i = γ i) : MarkingsRelated o col γ γ' := by
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hφ
  refine markingsRelated_of_family (c := c) o hl hl'
    (B := fun s i => (B s i).mapDiffeomorph (Φ s)) (fun i hi => ?_)
    (fun s hs i j hi hj hij => ?_) hne (fun i hi => ?_) fun i hi => ?_
  · exact hΦ.comp (ContMDiff.prodMk contDiff_fst.contMDiff (hB i hi))
  · simp only [SimpleClosedCurve.range_mapDiffeomorph]
    exact (disjoint_image_iff (Φ s).injective).2 (hd s hs i j hi hj hij)
  · exact SimpleClosedCurve.ext_toFun (funext fun t => (hΦ0 _).trans
      (congrArg (fun g : SimpleClosedCurve (𝓡 2) F => g t) (h0 i hi)))
  · rw [h1 i hi]
    exact SimpleClosedCurve.ext_toFun (funext fun t => congrFun hΦ1 _)

/-- Loose systems joined by a smooth family of curves, disjoint in each colour, have related
markings. -/
theorem markingsRelated_of_families (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    (hl' : IsLooseSystem col γ') {B : ℝ → I → SimpleClosedCurve (𝓡 2) F}
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => B z.1 i z.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, col i = col j → i ≠ j →
      Disjoint (B s i).range (B s j).range)
    (h0 : ∀ i, B 0 i = γ i) (h1 : ∀ i, B 1 i = γ' i) : MarkingsRelated o col γ γ' := by
  classical
  have hdj : ∀ c, Pairwise fun i j : {i // col i = c} =>
      Disjoint (γ' i).range (γ' j).range := fun c i j hij =>
    hl'.disjoint i j (i.2.trans j.2.symm) fun h => hij (Subtype.ext h)
  obtain ⟨φ, hφ, hgen⟩ := exists_isotopy_transverse o (Sum.elim γ γ')
    ((hl.finite_crossingSet o).union (hl'.finite_crossingSet o)) (hdj 0)
  have hfin : ∀ (a : {i // col i = 0}) (j : I ⊕ I),
      (((γ' a).mapDiffeomorph φ).range ∩ (Sum.elim γ γ' j).range).Finite := fun a j =>
    finite_inter_range o ((hgen a).1 j)
  obtain ⟨ψ, hψ, hgen'⟩ := exists_isotopy_transverse o
    (Sum.elim (Sum.elim γ γ') fun a : {i // col i = 0} => (γ' a).mapDiffeomorph φ)
    (finite_iUnion fun p : {i // col i = 0} × (I ⊕ I) => hfin p.1 p.2) (hdj 1)
  let C (δ : I → SimpleClosedCurve (𝓡 2) F) (i : I) : SimpleClosedCurve (𝓡 2) F :=
    if col i = 0 then (γ' i).mapDiffeomorph φ else δ i
  let D (δ : I → SimpleClosedCurve (𝓡 2) F) (i : I) : SimpleClosedCurve (𝓡 2) F :=
    if col i = 1 then (γ' i).mapDiffeomorph ψ else δ i
  have hC : ∀ δ, δ = γ ∨ δ = γ' → IsLooseSystem col δ → IsLooseSystem col (C δ) := by
    intro δ hδ hlδ
    refine hlδ.of_colour (c := 0) (fun j hj => if_neg hj) (fun i j hi hj hij => ?_)
      (fun i j hi _ => ?_) fun i hi => ?_
    · simp only [C, if_pos hi, if_pos hj, SimpleClosedCurve.range_mapDiffeomorph]
      exact (disjoint_image_iff φ.injective).2 (hl'.disjoint i j (hi.trans hj.symm) hij)
    · simp only [C, if_pos hi]
      rcases hδ with rfl | rfl
      exacts [(hgen ⟨i, hi⟩).1 (.inl j), (hgen ⟨i, hi⟩).1 (.inr j)]
    · simp only [C, if_pos hi]
      refine (hgen ⟨i, hi⟩).2.mono_right ?_
      rintro z ⟨k, m, -, -, hkm, hzk, hzm⟩
      rcases hδ with rfl | rfl
      exacts [.inl ⟨k, m, hkm, hzk, hzm⟩, .inr ⟨k, m, hkm, hzk, hzm⟩]
  have hCD : ∀ δ, δ = γ ∨ δ = γ' → IsLooseSystem col δ → IsLooseSystem col (D (C δ)) := by
    intro δ hδ hlδ
    refine (hC δ hδ hlδ).of_colour (c := 1) (fun j hj => if_neg hj) (fun i j hi hj hij => ?_)
      (fun i j hi hj => ?_) fun i hi => ?_
    · simp only [D, if_pos hi, if_pos hj, SimpleClosedCurve.range_mapDiffeomorph]
      exact (disjoint_image_iff ψ.injective).2 (hl'.disjoint i j (hi.trans hj.symm) hij)
    · simp only [D, if_pos hi, C]
      split_ifs with h
      · exact (hgen' ⟨i, hi⟩).1 (.inr ⟨j, h⟩)
      · rcases hδ with rfl | rfl
        exacts [(hgen' ⟨i, hi⟩).1 (.inl (.inl j)), (hgen' ⟨i, hi⟩).1 (.inl (.inr j))]
    · simp only [D, if_pos hi]
      refine (hgen' ⟨i, hi⟩).2.mono_right ?_
      rintro z ⟨k, m, hk, hm, hkm, hzk, hzm⟩
      have key : ∀ k m, col k = 0 → col m ≠ 0 → z ∈ (C δ k).range → z ∈ (C δ m).range →
          z ∈ ⋃ p : {i // col i = 0} × (I ⊕ I),
            ((γ' p.1).mapDiffeomorph φ).range ∩ (Sum.elim γ γ' p.2).range := by
        intro k₀ m₀ hk₀ hm₀ hz₁ hz₂
        simp only [C, if_pos hk₀] at hz₁
        simp only [C, if_neg hm₀] at hz₂
        rcases hδ with rfl | rfl
        · exact mem_iUnion.2 ⟨(⟨k₀, hk₀⟩, .inl m₀), hz₁, hz₂⟩
        · exact mem_iUnion.2 ⟨(⟨k₀, hk₀⟩, .inr m₀), hz₁, hz₂⟩
      by_cases h : col k = 0
      · exact key k m h (fun h' => hkm (h.trans h'.symm)) hzk hzm
      · refine key m k ?_ h hzm hzk
        rw [hi] at hk hm
        revert hkm hk hm h
        generalize col k = a, col m = b
        revert a b
        decide
  have hl1 := hC γ (.inl rfl) hl
  have hl4 := hC γ' (.inr rfl) hl'
  have hl2 := hCD γ (.inl rfl) hl
  have hl3 := hCD γ' (.inr rfl) hl'
  -- a colour of the second system moved from its place
  have hconst : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => γ' i z.2 := fun i =>
    (γ' i).contMDiff_toFun.comp contDiff_snd.contMDiff
  have hd' : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, col i = c → col j = c → i ≠ j →
      Disjoint (γ' i).range (γ' j).range := fun c _ _ i j hi hj =>
    hl'.disjoint i j (hi.trans hj.symm)
  have step₁ : MarkingsRelated o col γ (C γ) :=
    markingsRelated_moved (c := 0) o hl hl1 hφ (fun i _ => hB i)
      (fun s hs i j hi hj => hd s hs i j (hi.trans hj.symm)) (fun i _ => h0 i)
      (fun i hi => by rw [h1 i]; exact if_pos hi) fun i hi => if_neg hi
  have step₂ : MarkingsRelated o col (C γ) (D (C γ)) :=
    markingsRelated_moved (c := 1) o hl1 hl2 hψ (fun i _ => hB i)
      (fun s hs i j hi hj => hd s hs i j (hi.trans hj.symm))
      (fun i hi => by simp [C, hi, h0 i])
      (fun i hi => by rw [h1 i]; exact if_pos hi) fun i hi => if_neg hi
  have step₃ : MarkingsRelated o col (D (C γ)) (D (C γ')) :=
    markingsRelated_of_family (c := 2) o hl2 hl3 (fun i _ => hB i)
      (fun s hs i j hi hj => hd s hs i j (hi.trans hj.symm))
      (fun i hi => by
        simp only [C, D]
        split_ifs <;> first
          | rfl
          | exact absurd ((by decide : ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a = 2) _ ‹_› ‹_›) hi)
      (fun i hi => by simp [C, D, hi, h0 i]) fun i hi => by simp [C, D, hi, h1 i]
  have step₄ : MarkingsRelated o col (D (C γ')) (C γ') :=
    (markingsRelated_moved (c := 1) o hl4 hl3 hψ (B := fun _ => γ') (fun i _ => hconst i) (hd' 1)
      (fun i hi => by simp [C, hi]) (fun i hi => if_pos hi) fun i hi => if_neg hi).symm
  have step₅ : MarkingsRelated o col (C γ') γ' :=
    (markingsRelated_moved (c := 0) o hl' hl4 hφ (B := fun _ => γ') (fun i _ => hconst i) (hd' 0)
      (fun _ _ => rfl) (fun i hi => if_pos hi) fun i hi => if_neg hi).symm
  exact (((step₁.trans hl1 step₂).trans hl2 step₃).trans hl3 step₄).trans hl4 step₅

universe u

variable {k : Type u} {A B' C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B'] [HopfAlgebra k B'] [FiniteDimensional k B'] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B' →ₗ[k] k} {Q : B' →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B'} {ΛC : C} {o : ManifoldOrientation (𝓡 2) F} {z : k}

/-- Loose systems with related markings have one value. -/
theorem HasLooseValue.of_markingsRelated (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hl' : IsLooseSystem col γ') (hr : MarkingsRelated o col γ γ')
    (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o col γ' z := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, _, N, pt', hN, -⟩ := hl'.exists_isMarkingOf o fun _ => 0
  exact ⟨Y, inferInstance, N, pt', hN, Marking.Related.value_eq P Q R ΛA ΛB ΛC hb.isTriplet
    hb.involutoryA hb.involutoryB hb.involutoryC hb.cotraceA hb.cotraceB hb.cotraceC
    (hr M N pt pt' hM hN)⟩

/-- A smooth family of curves, disjoint in each colour, keeps the value. -/
theorem HasLooseValue.of_families (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hl : IsLooseSystem col γ) (hl' : IsLooseSystem col γ')
    {B : ℝ → I → SimpleClosedCurve (𝓡 2) F}
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => B z.1 i z.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, col i = col j → i ≠ j →
      Disjoint (B s i).range (B s j).range)
    (h0 : ∀ i, B 0 i = γ i) (h1 : ∀ i, B 1 i = γ' i)
    (h : HasLooseValue P Q R ΛA ΛB ΛC o col γ z) :
    HasLooseValue P Q R ΛA ΛB ΛC o col γ' z :=
  h.of_markingsRelated hb hl' (markingsRelated_of_families o hl hl' hB hd h0 h1)

end HandleCalculus

end
