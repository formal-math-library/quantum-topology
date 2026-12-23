import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LoopRemoval
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.Matched
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants

/-!
# Links with ends in positive position span

Being a link of a marked surface is invariant under isotopy, every link is isotopic to one whose
ends lie at distinct points in positive order, and so such links span the skein algebra.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {α β : StatedTangle S.punctured}

/-- An isotopy carries links to links. -/
lemma IsLink.of_isIsotopic (h : S.IsLink α) (hiso : α.IsIsotopic β) : S.IsLink β := by
  obtain ⟨f, hf⟩ := hiso.exists_endEquiv
  obtain ⟨g, hg, -, -⟩ := hiso.toTangle.exists_endEquiv_isAbove
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [← f.apply_symm_apply q, hf]
    exact h.1 _
  · have := Skein.HasMarkedCircle.of_sameBoundaryEdge (h.2 (g.symm q)) (hg (g.symm q))
    rwa [g.apply_symm_apply] at this

/-- A link is isotopic to one with ends at distinct points in positive order. -/
theorem IsLink.exists_isPositivelyOrdered (h : S.IsLink α) :
    ∃ β, α.IsIsotopic β ∧ β.toTangle.IsPositivelyOrdered ∧
      Function.Injective fun p : β.End => (β.endPoint p).proj.1 := by
  obtain ⟨β, hαβ, hinj, hβ⟩ := exists_isotopic_ordered_ends α
  exact ⟨β, hαβ, fun p q hpq => hβ p q hpq ((h.of_isIsotopic hαβ).2 p), hinj⟩

/-- The monoid of link classes has only classes of links. -/
lemma exists_isLink_of_mem_linkClasses {x : TangleClass S.punctured} (hx : x ∈ S.linkClasses) :
    ∃ α, S.IsLink α ∧ x = TangleClass.mk α := by
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨StatedTangle.empty S.punctured, ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨β, hβ, rfl⟩ := hy
    exact ⟨α.stack β, hα.stack hβ, rfl⟩

namespace MarkedSkeinAlgebra

/-- A submodule with the classes of all positively ordered links with ends at distinct points is
the whole skein algebra. -/
theorem eq_top_of_mk_mem {R : Type*} [CommRing R] {A : Rˣ}
    (M : Submodule R (S.MarkedSkeinAlgebra R A))
    (hM : ∀ α (h : S.IsLink α), α.toTangle.IsPositivelyOrdered →
      Function.Injective (fun p : α.End => (α.endPoint p).proj.1) → mk R A α h ∈ M) : M = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.skeinRelation R A) x
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single m r =>
    obtain ⟨α, hα, e⟩ := exists_isLink_of_mem_linkClasses m.unop.2
    obtain ⟨β, hαβ, hβ, hinj⟩ := hα.exists_isPositivelyOrdered
    rw [show MonoidAlgebra.single m r = r • S.linkVector R α hα by
      rw [linkVector, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact congrArg (MonoidAlgebra.single · r) (MulOpposite.unop_injective (Subtype.ext e)),
      map_smul]
    refine M.smul_mem r ?_
    show mk R A α hα ∈ M
    rw [mk_eq_of_isIsotopic hα (hα.of_isIsotopic hαβ) hαβ]
    exact hM β _ hβ hinj

end MarkedSkeinAlgebra

end Canon.MarkedSurface

end
