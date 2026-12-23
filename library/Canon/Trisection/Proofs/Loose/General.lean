/-
Disjoint curves moved into general position to given curves and points.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy
import Canon.Trisection.Proofs.Loose.Basic

/-!
# General position of disjoint curves

Finitely many disjoint curves are carried by an isotopy of the surface to curves that are
transverse to finitely many given curves and avoid finitely many given points.

## Main results

* `HandleCalculus.exists_isotopy_transverse`.
-/

open Set Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- An isotopy carries finitely many disjoint curves to curves transverse to given curves and off
given points. -/
theorem exists_isotopy_transverse (o : ManifoldOrientation (𝓡 2) F) {J A : Type*} [Finite J]
    [Finite A] (δ : J → SimpleClosedCurve (𝓡 2) F) {S : Set F} (hS : S.Finite)
    {g : A → SimpleClosedCurve (𝓡 2) F}
    (hd : Pairwise fun i j => Disjoint (g i).range (g j).range) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ ∧ ∀ a,
      (∀ j, ((g a).mapDiffeomorph φ).IsTransverse (δ j)) ∧
        Disjoint ((g a).mapDiffeomorph φ).range S := by
  classical
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨f, hf, hcore, hfd⟩ := exists_disjointBands o (g ∘ σ.symm)
    fun i j hij => hd (σ.symm.injective.ne hij)
  have hr : ∀ a, ∃ r, (∀ j, ((hf a).parallel r).IsTransverse (δ j)) ∧
      Disjoint ((hf a).parallel r).range S := fun a => by
    obtain ⟨r, -, hr₁, hr₂⟩ := (hf a).exists_isTransverse_parallel δ (a := 0) (b := 1) one_pos
      (hS.image (bandHeight (f a)))
    exact ⟨r, hr₂, disjoint_left.2 fun z hz hzc =>
      hr₁ ⟨z, hzc, ((hf a).mem_range_parallel_iff.1 hz).2⟩⟩
  choose r hr₁ hr₂ using hr
  suffices key : ∀ s : Finset (Fin m), ∃ h : F → F, IsIsotopicToIdIn (𝓡 2) univ h ∧
      ∀ a, h '' ((hf a).parallel 0).range =
        ((hf a).parallel (if a ∈ s then r a else 0)).range by
    obtain ⟨h, hh, himg⟩ := key Finset.univ
    obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
    refine ⟨φ, hh.isCompactlyIsotopicToId, fun a => ?_⟩
    obtain ⟨b, rfl⟩ := σ.symm.surjective a
    have hrange : ((g (σ.symm b)).mapDiffeomorph φ).range = ((hf b).parallel (r b)).range := by
      rw [SimpleClosedCurve.range_mapDiffeomorph,
        show g (σ.symm b) = (hf b).parallel 0 from (hcore b).symm, himg b,
        if_pos (Finset.mem_univ b)]
    exact ⟨fun j => (hr₁ b j).of_range_eq hrange rfl, hrange ▸ hr₂ b⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, fun a => by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, hh, himg⟩ := ih
    obtain ⟨k, hk, hmove⟩ :=
      exists_isIsotopicToIdIn_parallel o (hf a).isOpen_range (hf a) subset_rfl 0 (r a)
    refine ⟨k ∘ h, (hk.mono (subset_univ _)).comp hh, fun b => ?_⟩
    rw [image_comp, himg b]
    rcases eq_or_ne b a with rfl | hb
    · rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), SimpleClosedCurve.range,
        SimpleClosedCurve.range, ← range_comp]
      exact congrArg Set.range (funext hmove)
    · simp only [Finset.mem_insert, hb, false_or]
      refine (image_congr fun y hy => hk.apply_of_notMem fun hy' => ?_).trans (image_id _)
      obtain ⟨t, rfl⟩ := hy
      exact disjoint_left.1 (hfd hb) (mem_range_self _) hy'

end HandleCalculus

end
