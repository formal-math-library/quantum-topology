import Canon.Other.Proofs.Lemmas.Algebra.FGUpToExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.UnionCone
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Half smash products over finite unions of open convex sets

For a convex set `U` the half smash product `U₊ ∧ Y` is based homotopy equivalent to `Y`. By
excision the same induction on the number of sets bounds the stable homotopy of `U₊ ∧ Y` for a
finite union of open convex sets, and so for its retracts: it is finitely generated up to an
exponent when that of `Y` is.

## Main definitions

* `Canon.StableHomotopy.IsFiniteConvexUnion`: a finite union of open convex sets.

## Main results

* `Canon.StableHomotopy.fgUpToExponent_halfSmash`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Spectrum
open CategoryTheory (CategoryStruct)

namespace HalfSmash

/-- The projection to the based space. -/
def collapse (Z : Type) [TopologicalSpace Z] {Y : TopCat.{0}} (y₀ : Y) :
    C(halfSmash Z y₀, Y) :=
  lift ⟨Prod.snd, continuous_snd⟩ y₀ fun _ => rfl

/-- The based space over one point. -/
def atPoint {Z : Type} [TopologicalSpace Z] {Y : TopCat.{0}} (y₀ : Y) (z : Z) :
    C(Y, halfSmash Z y₀) :=
  (mk Z y₀).comp ⟨fun y => (z, y), continuous_const.prodMk continuous_id⟩

end HalfSmash

/-- A union of finitely many open convex sets. -/
def IsFiniteConvexUnion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, IsOpen (C i) ∧ Convex ℝ (C i)) ∧ U = ⋃ i, C i

/-- A union of finitely many open balls is a finite union of open convex sets. -/
theorem isFiniteConvexUnion_iUnion_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (E × ℝ)) : IsFiniteConvexUnion (⋃ b ∈ s, Metric.ball b.1 b.2) := by
  refine ⟨s.card, fun j => Metric.ball (s.equivFin.symm j).1.1 (s.equivFin.symm j).1.2,
    fun j => ⟨Metric.isOpen_ball, convex_ball _ _⟩, Set.ext fun x => ?_⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨b, hb, hx⟩
    exact ⟨s.equivFin ⟨b, hb⟩, by rw [Equiv.symm_apply_apply]; exact hx⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, (s.equivFin.symm j).2, hj⟩

/-- A property of abelian groups in each degree that holds of trivial groups and passes to the
middle of exact pairs, the right group being in the same degree or in the one below. -/
structure IsExactlyClosed (P : ℤ → ∀ (A : Type) [AddCommGroup A], Prop) : Prop where
  /-- It holds of trivial groups. -/
  of_subsingleton : ∀ k (A : Type) [AddCommGroup A] [Subsingleton A], P k A
  /-- It passes to the middle of exact pairs. -/
  of_exact : ∀ k {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C), (∀ b, g b = 0 → b ∈ f.range) →
    P k A → (P k C ∨ P (k - ((1 : ℕ) : ℤ)) C) → P k B

variable {P : ℤ → ∀ (A : Type) [AddCommGroup A], Prop} {Y : TopCat.{0}} {y₀ : Y}

/-- Such a property passes along surjections. -/
theorem IsExactlyClosed.of_surjective (hP : IsExactlyClosed P) {k : ℤ} {A B : Type}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f) (hA : P k A) :
    P k B :=
  hP.of_exact k f (0 : B →+ PUnit.{1}) (fun b _ => hf b) hA (Or.inl (hP.of_subsingleton k _))

/-- Such a property passes to subgroups. -/
theorem IsExactlyClosed.of_injective (hP : IsExactlyClosed P) {k : ℤ} {A B : Type}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Injective f) (hB : P k B) :
    P k A :=
  hP.of_exact k (0 : PUnit.{1} →+ A) f
    (fun _ ha => ⟨0, (map_zero _).trans (hf (ha.trans (map_zero f).symm)).symm⟩)
    (hP.of_subsingleton k _) (Or.inl hB)

/-- The suspension spectrum of a space with one point has trivial stable homotopy. -/
theorem subsingleton_suspensionSpectrum {Z : TopCat.{0}} (z₀ : Z) (h : ∀ z, z = z₀) (k : ℤ) :
    Subsingleton ((suspensionSpectrum Z z₀).StableHomotopyGroup k) := by
  refine subsingleton_stableHomotopyGroup fun a => ⟨0, ?_⟩
  have e : (a.suspendIter 0).loop = GenLoop.const := GenLoop.ext _ _ fun y => by
    induction (a.suspendIter 0).loop y using Quot.ind with
    | mk b => exact (mk_eq_base_iff Z z₀ _ b).2 (Or.inr (h b.2))
  rw [e]

/-- Over a contractible space the half smash product has the stable homotopy of the based space. -/
theorem IsExactlyClosed.of_contractible (hP : IsExactlyClosed P)
    (hY : ∀ k, P k ((suspensionSpectrum Y y₀).StableHomotopyGroup k)) (Z : Type)
    [TopologicalSpace Z] [ContractibleSpace Z] (k : ℤ) :
    P k ((suspensionSpectrum (halfSmash Z y₀) (HalfSmash.base Z y₀)).StableHomotopyGroup k) := by
  obtain ⟨z, hz⟩ := id_nullhomotopic Z
  have h : stableEquivalences
      (suspensionMap (HalfSmash.atPoint y₀ z) (HalfSmash.mk_base (y₀ := y₀) z)) := by
    refine stableEquivalences_suspensionMap _ (HalfSmash.collapse Z y₀) _ rfl ?_ ?_
    · exact ContinuousMap.HomotopicRel.refl _
    · have e := (HalfSmash.map_homotopicRel (y₀ := y₀) hz).symm
      rw [HalfSmash.map_id] at e
      convert e using 1
      refine ContinuousMap.ext fun c => ?_
      induction c using HalfSmash.induction with
      | pair p => rfl
      | point => exact HalfSmash.mk_base z
  exact hP.of_surjective (stableHomotopyHom _ k) (h k).2 (hY k)

/-- Excision: the property passes to the union of two open sets. -/
theorem IsExactlyClosed.of_union (hP : IsExactlyClosed P) {X : Type} [TopologicalSpace X]
    {U V : Set X} [NormalSpace ↥(U ∪ V)] (hUo : IsOpen U) (hVo : IsOpen V)
    (hU : ∀ k, P k ((suspensionSpectrum (halfSmash ↥U y₀)
      (HalfSmash.base ↥U y₀)).StableHomotopyGroup k))
    (hV : ∀ k, P k ((suspensionSpectrum (halfSmash ↥V y₀)
      (HalfSmash.base ↥V y₀)).StableHomotopyGroup k))
    (hUV : ∀ k, P k ((suspensionSpectrum (halfSmash ↥(U ∩ V) y₀)
      (HalfSmash.base ↥(U ∩ V) y₀)).StableHomotopyGroup k)) (k : ℤ) :
    P k ((suspensionSpectrum (halfSmash ↥(U ∪ V) y₀)
      (HalfSmash.base ↥(U ∪ V) y₀)).StableHomotopyGroup k) := by
  let i := HalfSmash.map y₀ (UnionCone.interToRight U V)
  let j := HalfSmash.map y₀ (UnionCone.leftToUnion U V)
  have hi : i (HalfSmash.base _ y₀) = HalfSmash.base _ y₀ := HalfSmash.map_base _
  have hj : j (HalfSmash.base _ y₀) = HalfSmash.base _ y₀ := HalfSmash.map_base _
  have hinter : P k ((suspensionSpectrum (UnionCone.interCone y₀ U V)
      (UnionCone.interVertex y₀ U V)).StableHomotopyGroup k) :=
    hP.of_exact k (stableHomotopyHom (coneInclusion i _ _) k) (coneBoundary i hi k)
      (fun b hb => (exact_coneInclusion_boundary i hi k b).1 hb) (hV k) (Or.inr (hUV _))
  have hcone : P k ((suspensionSpectrum (UnionCone.unionCone y₀ U V)
      (UnionCone.unionVertex y₀ U V)).StableHomotopyGroup k) :=
    hP.of_surjective (stableHomotopyHom _ k)
      (UnionCone.stableEquivalences_excision y₀ hUo hVo k).2 hinter
  exact hP.of_exact k (stableHomotopyHom (suspensionMap j hj) k)
    (stableHomotopyHom (coneInclusion j _ _) k)
    (fun b hb => (exact_suspensionMap_coneInclusion j hj k b).1 hb) (hU k) (Or.inl hcone)

/-- The property passes to finite unions of open convex sets. -/
theorem IsExactlyClosed.of_isFiniteConvexUnion (hP : IsExactlyClosed P)
    (hY : ∀ k, P k ((suspensionSpectrum Y y₀).StableHomotopyGroup k))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsFiniteConvexUnion U) (k : ℤ) :
    P k ((suspensionSpectrum (halfSmash ↥U y₀) (HalfSmash.base ↥U y₀)).StableHomotopyGroup k) := by
  have hempty : ∀ (S : Set E), S = ∅ → ∀ k, P k ((suspensionSpectrum (halfSmash ↥S y₀)
      (HalfSmash.base ↥S y₀)).StableHomotopyGroup k) := fun S hS k => by
    have := subsingleton_suspensionSpectrum (HalfSmash.base ↥S y₀) (fun c => by
      induction c using HalfSmash.induction with
      | pair p => exact ((Set.eq_empty_iff_forall_notMem.1 hS) _ p.1.2).elim
      | point => rfl) k
    exact hP.of_subsingleton k _
  have hconvex : ∀ (S : Set E), Convex ℝ S → ∀ k, P k ((suspensionSpectrum (halfSmash ↥S y₀)
      (HalfSmash.base ↥S y₀)).StableHomotopyGroup k) := fun S hS k => by
    rcases S.eq_empty_or_nonempty with h | h
    · exact hempty S h k
    · have := hS.contractibleSpace h
      exact hP.of_contractible hY ↥S k
  obtain ⟨n, C, hC, rfl⟩ := hU
  induction n generalizing k with
  | zero => exact hempty _ (Set.iUnion_of_empty C) k
  | succ n ih =>
    have e : (⋃ i, C i) = (⋃ i : Fin n, C i.castSucc) ∪ C (Fin.last n) := by
      ext x
      simp [Fin.exists_fin_succ']
    rw [e]
    refine hP.of_union (isOpen_iUnion fun i => (hC i.castSucc).1) (hC _).1
      (fun k => ih k _ fun i => hC i.castSucc) (hconvex _ (hC _).2) (fun k => ?_) k
    rw [Set.iUnion_inter]
    exact ih k _ fun i => ⟨(hC i.castSucc).1.inter (hC _).1, (hC i.castSucc).2.inter (hC _).2⟩

/-- The property passes to retracts. -/
theorem IsExactlyClosed.of_retract (hP : IsExactlyClosed P) {Z U : Type} [TopologicalSpace Z]
    [TopologicalSpace U] (i : C(Z, U)) (r : C(U, Z)) (hri : r.comp i = ContinuousMap.id Z) {k : ℤ}
    (hU : P k ((suspensionSpectrum (halfSmash U y₀)
      (HalfSmash.base U y₀)).StableHomotopyGroup k)) :
    P k ((suspensionSpectrum (halfSmash Z y₀) (HalfSmash.base Z y₀)).StableHomotopyGroup k) := by
  refine hP.of_injective
    (stableHomotopyHom (suspensionMap (HalfSmash.map y₀ i) (HalfSmash.map_base i)) k) ?_ hU
  refine Function.LeftInverse.injective
    (g := stableHomotopyMap (suspensionMap (HalfSmash.map y₀ r) (HalfSmash.map_base r)) k)
    fun c => ?_
  have e : CategoryStruct.comp (suspensionMap (HalfSmash.map y₀ i) (HalfSmash.map_base i))
      (suspensionMap (HalfSmash.map y₀ r) (HalfSmash.map_base r)) = CategoryStruct.id _ := by
    rw [suspensionMap_comp]
    refine Eq.trans ?_ suspensionMap_id
    congr 1
    rw [HalfSmash.map_comp, hri, HalfSmash.map_id]
  show stableHomotopyMap _ k (stableHomotopyMap _ k c) = c
  rw [← Function.comp_apply (f := stableHomotopyMap _ k), ← stableHomotopyMap_comp, e,
    stableHomotopyMap_id]
  rfl

/-- For a retract `Z` of a finite union of open convex sets, the stable homotopy of `Z₊ ∧ Y` is
finitely generated up to an exponent when that of `Y` is. -/
theorem fgUpToExponent_halfSmash {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsFiniteConvexUnion U) {Z : Type} [TopologicalSpace Z] (i : C(Z, U)) (r : C(U, Z))
    (hri : r.comp i = ContinuousMap.id Z)
    (hY : ∀ k, FGUpToExponent ((suspensionSpectrum Y y₀).StableHomotopyGroup k)) (k : ℤ) :
    FGUpToExponent
      ((suspensionSpectrum (halfSmash Z y₀) (HalfSmash.base Z y₀)).StableHomotopyGroup k) := by
  have hP : IsExactlyClosed fun (_ : ℤ) (A : Type) [AddCommGroup A] => FGUpToExponent A :=
    { of_subsingleton := fun _ _ _ _ => FGUpToExponent.of_subsingleton
      of_exact := fun _ _ _ _ _ _ _ f g hfg hA hC => hA.of_exact (hC.elim id id) f g hfg }
  exact hP.of_retract i r hri (hP.of_isFiniteConvexUnion hY hU k)

end StableHomotopy

end Canon

end
