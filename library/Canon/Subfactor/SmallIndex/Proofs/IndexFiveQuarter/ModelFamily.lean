/-
Families of inclusions with pairwise different standard invariants.
-/
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Families of models

A family of inclusions with pairwise non-isomorphic standard invariants is built from single
models: two families are put together when every model of the first differs from every model of
the second.

## Main results

* `FarTopology.Subfactor.exists_family_single`
* `FarTopology.Subfactor.exists_family_append`
* `FarTopology.Subfactor.exists_family_pair`
-/

open SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u

variable {P Q R : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  VonNeumannAlgebra H → VonNeumannAlgebra H → Prop}

/-- One model is a family. -/
theorem exists_family_single {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (h : P H N M) :
    ∃ (K : Fin 1 → Type u) (_ : ∀ k, NormedAddCommGroup (K k))
      (_ : ∀ k, InnerProductSpace ℂ (K k)) (_ : ∀ k, CompleteSpace (K k))
      (A B : ∀ k, VonNeumannAlgebra (K k)), (∀ k, P (K k) (A k) (B k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (A k) (B k) (A l) (B l) → k = l :=
  ⟨fun _ => H, fun _ => ‹_›, fun _ => ‹_›, fun _ => ‹_›, fun _ => N, fun _ => M, fun _ => h,
    fun k l _ => Subsingleton.elim k l⟩

/-- **Two families together.** When no model of the first family has the standard invariant of a
model of the second, they form one family. -/
theorem exists_family_append {m n : ℕ}
    (hsep : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (N M : VonNeumannAlgebra H) (A B : VonNeumannAlgebra K), P H N M → Q K A B →
      ¬ HaveIsomorphicStandardInvariants N M A B)
    (hP : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N M : VonNeumannAlgebra H), P H N M → R H N M)
    (hQ : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N M : VonNeumannAlgebra H), Q H N M → R H N M)
    (h₁ : ∃ (H : Fin m → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)), (∀ k, P (H k) (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l)
    (h₂ : ∃ (H : Fin n → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)), (∀ k, Q (H k) (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) :
    ∃ (H : Fin (m + n) → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)), (∀ k, R (H k) (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨H₁, g₁, i₁, c₁, N₁, M₁, hP₁, hne₁⟩ := h₁
  obtain ⟨H₂, g₂, i₂, c₂, N₂, M₂, hQ₂, hne₂⟩ := h₂
  let H : Fin m ⊕ Fin n → Type u := Sum.elim H₁ H₂
  let g : ∀ s, NormedAddCommGroup (H s) :=
    Sum.rec (motive := fun s => NormedAddCommGroup (H s)) g₁ g₂
  let ip : ∀ s, InnerProductSpace ℂ (H s) :=
    Sum.rec (motive := fun s => InnerProductSpace ℂ (H s)) i₁ i₂
  have cs : ∀ s, CompleteSpace (H s) := Sum.rec (motive := fun s => CompleteSpace (H s)) c₁ c₂
  let N : ∀ s, VonNeumannAlgebra (H s) :=
    Sum.rec (motive := fun s => VonNeumannAlgebra (H s)) N₁ N₂
  let M : ∀ s, VonNeumannAlgebra (H s) :=
    Sum.rec (motive := fun s => VonNeumannAlgebra (H s)) M₁ M₂
  have hR : ∀ s, R (H s) (N s) (M s) := by
    rintro (k | l)
    · exact hP _ _ _ (hP₁ k)
    · exact hQ _ _ _ (hQ₂ l)
  have hne : ∀ s t, HaveIsomorphicStandardInvariants (N s) (M s) (N t) (M t) → s = t := by
    rintro (k | k) (l | l) h
    · exact congrArg Sum.inl (hne₁ k l h)
    · exact absurd h (hsep _ _ _ _ _ _ (hP₁ k) (hQ₂ l))
    · exact absurd (haveIsomorphic_symm h) (hsep _ _ _ _ _ _ (hP₁ l) (hQ₂ k))
    · exact congrArg Sum.inr (hne₂ k l h)
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  exact ⟨fun k => H (e.symm k), fun k => g _, fun k => ip _, fun k => cs _, fun k => N _,
    fun k => M _, fun k => hR _, fun k l h => e.symm.injective (hne _ _ h)⟩

/-- **Two models.** Two models with different standard invariants form a family. -/
theorem exists_family_pair {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A B : VonNeumannAlgebra K} (h : P H N M)
    (h' : P K A B) (hne : ¬ HaveIsomorphicStandardInvariants N M A B) :
    ∃ (L : Fin 2 → Type u) (_ : ∀ k, NormedAddCommGroup (L k))
      (_ : ∀ k, InnerProductSpace ℂ (L k)) (_ : ∀ k, CompleteSpace (L k))
      (C D : ∀ k, VonNeumannAlgebra (L k)), (∀ k, P (L k) (C k) (D k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (C k) (D k) (C l) (D l) → k = l := by
  let L : Fin 2 → Type u := ![H, K]
  let g : ∀ k, NormedAddCommGroup (L k) :=
    Fin.cons (α := fun k => NormedAddCommGroup (L k)) ‹_› (Fin.cons ‹_› finZeroElim)
  let ip : ∀ k, InnerProductSpace ℂ (L k) :=
    Fin.cons (α := fun k => InnerProductSpace ℂ (L k)) ‹_› (Fin.cons ‹_› finZeroElim)
  have cs : ∀ k, CompleteSpace (L k) :=
    Fin.cons (α := fun k => CompleteSpace (L k)) ‹_› (Fin.cons ‹_› finZeroElim)
  refine ⟨L, g, ip, cs, Fin.cons (α := fun k => VonNeumannAlgebra (L k)) N (Fin.cons A finZeroElim),
    Fin.cons (α := fun k => VonNeumannAlgebra (L k)) M (Fin.cons B finZeroElim), fun k => ?_,
    fun k l e => ?_⟩
  · fin_cases k
    · exact h
    · exact h'
  · fin_cases k <;> fin_cases l
    · rfl
    · exact absurd e hne
    · exact absurd (haveIsomorphic_symm e) hne
    · rfl

end FarTopology.Subfactor
