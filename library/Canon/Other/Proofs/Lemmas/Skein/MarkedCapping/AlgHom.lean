import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.Parallel

/-!
# The map of reduced skein algebras along a transfer of links

Carrying over the links with their ends in the part and killing the others is a homomorphism of
reduced skein algebras: a stack has its ends in the part exactly when both layers have, and the
two Kauffman relations do not touch ends. Carrying back undoes it where no link was killed.

## Main results

* `Canon.MarkedSurface.LinkTransfer.exists_algHom`
* `Canon.MarkedSurface.LinkTransfer.exists_retraction`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable {S T : MarkedSurface} {U : TopologicalSpace.Opens S.carrier}
  {α β : StatedTangle S.punctured}

/-- Having the ends in the part is read off the signed ends. -/
lemma IsLinkIn.of_statedEnds_eq (h : S.IsLinkIn U α) (e : β.statedEnds = α.statedEnds) :
    S.IsLinkIn U β := by
  refine ⟨h.1.of_statedEnds_eq e, fun p => ?_⟩
  obtain ⟨q, hq⟩ := e.subset ⟨p, rfl⟩
  have e1 : (α.endPoint q).proj = (β.endPoint p).proj := (Prod.ext_iff.1 hq).1
  exact e1 ▸ h.2 q

/-- A stack of links has its ends in the part exactly when both layers have. -/
lemma isLinkIn_stack_iff (hα : S.IsLink α) (hβ : S.IsLink β) :
    S.IsLinkIn U (α.stack β) ↔ S.IsLinkIn U α ∧ S.IsLinkIn U β := by
  constructor
  · refine fun h => ⟨⟨hα, fun p => ?_⟩, ⟨hβ, fun p => ?_⟩⟩
    · have := h.2 (Fin.castAdd _ p.1, p.2)
      simp only [Tangle.endPoint, Fin.append_left] at this
      exact this
    · have := h.2 (Fin.natAdd _ p.1, p.2)
      simp only [Tangle.endPoint, Fin.append_right] at this
      exact this
  · rintro ⟨h₁, h₂⟩
    refine ⟨hα.stack hβ, fun p => ?_⟩
    obtain ⟨i, b⟩ := p
    induction i using Fin.addCases with
    | left i =>
      simp only [Tangle.endPoint, Fin.append_left]
      exact h₁.2 (i, b)
    | right i =>
      simp only [Tangle.endPoint, Fin.append_right]
      exact h₂.2 (i, b)

namespace LinkTransfer

variable (E : LinkTransfer S T) (R : Type*) [CommRing R] (A : Rˣ)

open scoped Classical in
/-- The reduced class of the link carried over, and zero for a tangle that is not carried. -/
def carried (α : StatedTangle S.punctured) : T.ReducedSkeinAlgebra R A :=
  if h : S.IsLinkIn E.source α then
    T.toReducedSkeinAlgebra R A
      (MarkedSkeinAlgebra.mk R A (E.transfer α h) (E.isLinkIn_transfer h).1)
  else 0

variable {E R A}

lemma carried_of_isLinkIn (h : S.IsLinkIn E.source α) :
    E.carried R A α = T.toReducedSkeinAlgebra R A
      (MarkedSkeinAlgebra.mk R A (E.transfer α h) (E.isLinkIn_transfer h).1) :=
  dif_pos h

lemma carried_of_not (h : ¬S.IsLinkIn E.source α) : E.carried R A α = 0 :=
  dif_neg h

lemma carried_eq_of_isIsotopic (h : α.IsIsotopic β) : E.carried R A α = E.carried R A β := by
  by_cases hα : S.IsLinkIn E.source α
  · have hβ := E.carriesLinks_source.isLinkIn_of_isIsotopic hα h
    rw [carried_of_isLinkIn hα, carried_of_isLinkIn hβ,
      MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _ (E.transfer_isIsotopic hα hβ h)]
  · rw [carried_of_not hα, carried_of_not fun hβ =>
      hα (E.carriesLinks_source.isLinkIn_of_isIsotopic hβ (.symm _ _ h))]

lemma carried_stack (hα : S.IsLink α) (hβ : S.IsLink β) :
    E.carried R A (α.stack β) = E.carried R A β * E.carried R A α := by
  by_cases h : S.IsLinkIn E.source (α.stack β)
  · obtain ⟨h₁, h₂⟩ := (isLinkIn_stack_iff hα hβ).1 h
    rw [carried_of_isLinkIn h, carried_of_isLinkIn h₁, carried_of_isLinkIn h₂, ← map_mul,
      MarkedSkeinAlgebra.mk_mul_mk]
    exact congrArg _ (MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _ (E.transfer_stack h₁ h₂ h))
  · rw [carried_of_not h]
    by_cases h₁ : S.IsLinkIn E.source α
    · rw [carried_of_not (α := β) fun h₂ => h ((isLinkIn_stack_iff hα hβ).2 ⟨h₁, h₂⟩), zero_mul]
    · rw [carried_of_not h₁, mul_zero]

lemma carried_empty : E.carried R A (StatedTangle.empty S.punctured) = 1 := by
  have h : S.IsLinkIn E.source (StatedTangle.empty S.punctured) :=
    ⟨isLink_of_numArcs_eq_zero rfl, fun p => p.1.elim0⟩
  rw [carried_of_isLinkIn h, MarkedSkeinAlgebra.mk_eq_of_isIsotopic _
    (isLink_of_numArcs_eq_zero rfl) (E.transfer_empty h)]
  refine Eq.trans ?_ (map_one (T.toReducedSkeinAlgebra R A))
  exact congrArg _ (map_one (RingQuot.mkAlgHom R (T.skeinRelation R A)))

variable (E R A)

/-- Carrying the links with their ends in the part and killing the others is a homomorphism of
reduced skein algebras. -/
theorem exists_algHom : ∃ f : S.ReducedSkeinAlgebra R A →ₐ[R] T.ReducedSkeinAlgebra R A,
    ∀ α (h : S.IsLink α),
      f (S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α h)) = E.carried R A α := by
  classical
  let q : TangleClass S.punctured → T.ReducedSkeinAlgebra R A :=
    Quotient.lift (E.carried R A) fun _ _ h => carried_eq_of_isIsotopic h
  let φ : (S.linkClasses)ᵐᵒᵖ →* T.ReducedSkeinAlgebra R A :=
    { toFun := fun x => q x.unop.1
      map_one' := carried_empty
      map_mul' := fun x y => by
        obtain ⟨α, hα, ex⟩ := exists_isLink_of_mem_linkClasses y.unop.2
        obtain ⟨β, hβ, ey⟩ := exists_isLink_of_mem_linkClasses x.unop.2
        rw [MulOpposite.unop_mul, Submonoid.coe_mul, ex, ey]
        exact carried_stack hα hβ }
  let g := MonoidAlgebra.lift R _ _ φ
  have hg : ∀ α h, g (S.linkVector R α h) = E.carried R A α := fun α h => by
    simp only [g, linkVector, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → g a = g b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · obtain ⟨ψ, c, r, K, e, -, -, h₀, h₁, h₂⟩ := id ht
      rw [map_add, map_smul, map_smul, hg, hg, hg]
      by_cases hin : S.IsLinkIn E.source α
      · have hiA := hin.of_statedEnds_eq (β := αA)
          (h₁.2.trans (by simpa [columnEnds] using h₀.2.symm))
        have hiB := hin.of_statedEnds_eq (β := αB)
          (h₂.2.trans (by simpa [columnEnds] using h₀.2.symm))
        rw [carried_of_isLinkIn hin, carried_of_isLinkIn hiA, carried_of_isLinkIn hiB,
          MarkedSkeinAlgebra.mk_kauffman (E.transfer_kauffman ht hin hiA hiB) _
            (E.isLinkIn_transfer hiA).1 (E.isLinkIn_transfer hiB).1, map_add, map_smul, map_smul]
      · rw [carried_of_not hin,
          carried_of_not fun h' => hin (h'.of_statedEnds_eq
            (h₀.2.trans (by simpa [columnEnds] using h₁.2.symm))),
          carried_of_not fun h' => hin (h'.of_statedEnds_eq
            (h₀.2.trans (by simpa [columnEnds] using h₂.2.symm))),
          smul_zero, smul_zero, add_zero]
    · obtain ⟨ψ, c, r, -, -, h₀⟩ := id ht
      have he : α.statedEnds = β.statedEnds := by simpa [columnEnds] using h₀.2
      rw [map_smul, hg, hg]
      by_cases hin : S.IsLinkIn E.source β
      · have hiα := hin.of_statedEnds_eq he
        rw [carried_of_isLinkIn hin, carried_of_isLinkIn hiα,
          MarkedSkeinAlgebra.mk_trivialLoop (E.transfer_trivialLoop ht hiα hin) _
            (E.isLinkIn_transfer hin).1, map_smul]
      · rw [carried_of_not hin, carried_of_not fun h' => hin (h'.of_statedEnds_eq he.symm),
          smul_zero]
  let f : S.MarkedSkeinAlgebra R A →ₐ[R] T.ReducedSkeinAlgebra R A :=
    RingQuot.liftAlgHom R ⟨g, hrel⟩
  have hf : ∀ α h, f (MarkedSkeinAlgebra.mk R A α h) = E.carried R A α := fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R g hrel _).trans (hg α h)
  have hpar : ∀ ⦃a b⦄, S.reducedRelation R A a b → f a = f b := by
    rintro a b ⟨α, h, hp, rfl, rfl⟩
    rw [hf, map_zero]
    by_cases hin : S.IsLinkIn E.source α
    · rw [carried_of_isLinkIn hin]
      refine (RingQuot.mkAlgHom_rel R (s := T.reducedRelation R A) (y := 0)
        ⟨_, (E.isLinkIn_transfer hin).1, E.transfer_hasBoundaryParallelArc hin hp, rfl, rfl⟩).trans
          (map_zero _)
    · exact carried_of_not hin
  exact ⟨RingQuot.liftAlgHom R ⟨f, hpar⟩, fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R f hpar _).trans (hf α h)⟩

/-- Where all links of the first surface are carried, its reduced skein algebra is a retract of
that of the second. -/
theorem exists_retraction (hall : ∀ α, S.IsLink α → S.IsLinkIn E.source α) :
    ∃ (i : S.ReducedSkeinAlgebra R A →ₐ[R] T.ReducedSkeinAlgebra R A)
      (p : T.ReducedSkeinAlgebra R A →ₐ[R] S.ReducedSkeinAlgebra R A),
      p.comp i = AlgHom.id R _ := by
  obtain ⟨i, hi⟩ := E.exists_algHom R A
  obtain ⟨p, hp⟩ := E.symm.exists_algHom R A
  refine ⟨i, p, RingQuot.ringQuot_ext' R _ _ (RingQuot.ringQuot_ext' R _ _
    (MonoidAlgebra.algHom_ext (fun m => ?_)
      (AlgHom.ext fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm)))⟩
  obtain ⟨α, hα, e⟩ := exists_isLink_of_mem_linkClasses m.unop.2
  have hm : MonoidAlgebra.single m (1 : R) = S.linkVector R α hα := by
    rw [linkVector]
    exact congrArg (MonoidAlgebra.single · 1) (MulOpposite.unop_injective (Subtype.ext e))
  show p (i (S.toReducedSkeinAlgebra R A (RingQuot.mkAlgHom R _ (MonoidAlgebra.single m 1)))) =
    S.toReducedSkeinAlgebra R A (RingQuot.mkAlgHom R _ (MonoidAlgebra.single m 1))
  rw [hm]
  show p (i (S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α hα))) =
    S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α hα)
  have hin := hall α hα
  rw [hi, carried_of_isLinkIn hin, hp,
    carried_of_isLinkIn (E := E.symm) (E.isLinkIn_transfer hin)]
  exact congrArg _ (MarkedSkeinAlgebra.mk_eq_of_isIsotopic _ _ (E.transfer_symm hin))

end LinkTransfer

end Canon.MarkedSurface

end
